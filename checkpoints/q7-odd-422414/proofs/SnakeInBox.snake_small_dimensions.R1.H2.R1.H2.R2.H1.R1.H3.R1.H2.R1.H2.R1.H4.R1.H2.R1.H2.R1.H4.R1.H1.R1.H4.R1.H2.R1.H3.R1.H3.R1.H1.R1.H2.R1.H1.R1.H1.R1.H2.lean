import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3457393) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293661) (lf 98531217785703672605851654) (lf 106993846205060452603936802)) (node (node (lf 17043571204103) (lf 119857237147676) (lf 17043571204103) (lf 17043571204103)) (lf 12416589993) (lf 1712209) (lf 925799)) (node (node (lf 47830836371475) (lf 15369453626) (lf 47830836371475) (lf 47830836371475)) (lf 133602945179827) (lf 122610110882003) (lf 1153058410180837560)) (node (node (lf 120407194820747) (lf 16242221170) (lf 120407194820747) (lf 120407194820747)) (lf 136901614297241) (lf 990912328639266970) (lf 3309863))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (lf 1008894837821472912) (lf 13490512009) (lf 6913024071)) (node (node (lf 114908697059469) (lf 123155906297886) (lf 114908697059469) (lf 114908697059469)) (lf 15772115115) (lf 50033618231379) (lf 1666395641519816754)) (node (node (lf 118209782145171) (lf 16643981376) (lf 118209782145171) (lf 118209782145171)) (lf 3825639445) (lf 53332287348809) (lf 139104664395965)) (node (lf 121506572230797) (lf 103916399583387) (lf 139103322218715) (lf 3506491))) (node (node (node (lf 110511187435657) (lf 123154966773776) (lf 110511187435657) (lf 110511187435657)) (lf 1482915) (lf 129207314768011) (lf 128108608430249)) (node (node (lf 5570224147) (lf 14362632278) (lf 5570224147) (lf 5570224147)) (lf 15906218155) (lf 120410953375891) (lf 112434676543674628493180980)) (node (node (lf 119307280490633) (lf 16643981390) (lf 119307280490633) (lf 119307280490633)) (lf 1499191) (lf 119311441666201) (lf 3285391)) (node (lf 1288047087694594062) (lf 139100906021045) (lf 9298154428528259072156) (lf 3342667))) (node (node (node (lf 13624254603) (lf 123155503644696) (lf 13624254603) (lf 13624254603)) (lf 12282290311) (lf 15906480331) (lf 1062978719843958954)) (node (node (lf 99516071190675) (lf 12214452278) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 14564368595) (lf 2039929)) (node (node (lf 32437673615371) (lf 133055537627226) (lf 32437673615371) (lf 32437673615371)) (lf 35737953558581) (lf 50033349713947) (lf 3244315)) (node (lf 1318945) (lf 614467) (lf 123710025212065) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3506547) (lf 1204363) (lf 1204363)) (lf 53330676293649) (lf 117661167575174) (lf 1089999767986790562)) (node (node (lf 9961593089371192508422) (lf 128653330300956) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 15637881001) (lf 53331750412305) (lf 843855)) (node (node (lf 47832446984199) (lf 133053390143546) (lf 47832446984199) (lf 47832446984199)) (lf 102816619585683) (lf 119311441649815) (lf 2072701)) (node (node (lf 8043492070650799079562) (lf 16913309820) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1116994424628740264) (lf 53332555817037) (lf 3211569))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (lf 352291) (lf 15638143177) (lf 128108608413863)) (node (node (lf 114908697043081) (lf 10604118046) (lf 114908697043081) (lf 114908697043081)) (lf 1417261) (lf 50033618214931) (lf 134706483716275)) (node (node (lf 118209782145159) (lf 15033172035) (lf 118209782145159) (lf 118209782145159)) (lf 7852171285) (lf 66526963769429) (lf 1153060609204125884)) (node (lf 121508719763613) (lf 103366643826842) (lf 139103053766861) (lf 3408193))) (node (node (node (lf 1138699) (lf 133050571571216) (lf 1138699) (lf 1138699)) (lf 1482925) (lf 128657491845258) (lf 1117020815994978472)) (node (node (lf 10403094675) (lf 15033720928) (lf 10403094675) (lf 10403094675)) (lf 12684992653) (lf 981902380739747986) (lf 136905641320629)) (node (node (lf 7969714099905612644488) (lf 14362124374) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396146124410372118) (lf 136903762026649) (lf 3449251)) (node (lf 122606352326807) (lf 139100905971869) (lf 15101321375) (lf 3342675))) (node (node (node (lf 11476885643) (lf 10201464856) (lf 11476885643) (lf 11476885643)) (lf 8486322021408760414342) (lf 14027432077) (lf 68727060930637)) (node (node (lf 117108525703317) (lf 12214640694) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446953) (lf 14832836821) (lf 1693419988130136120)) (node (node (lf 87421711769747) (lf 126458870415456) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023607) (lf 1558295504352788506) (lf 3359007)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 141302345474265) (lf 3490145)))) (node (node (node (node (lf 1105927) (lf 3342709) (lf 1105927) (lf 1105927)) (lf 88521357598865) (lf 5973286983) (lf 958565)) (node (node (lf 9731956871) (lf 138548935098396) (lf 9731956871) (lf 9731956871)) (lf 10994736873683535806474) (lf 101553901283135817486237712) (lf 7584161873)) (node (node (lf 87421443301511) (lf 14362001472) (lf 87421443301511) (lf 87421443301511)) (lf 6863008549520194945170) (lf 122609976533143) (lf 1711436585126035516)) (node (node (lf 8043618172539877081226) (lf 138553901154406) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1531963) (lf 68725718605853) (lf 3359031))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 1400995) (lf 1663051) (lf 1044962122311188646)) (node (node (lf 7674638256168252850312) (lf 12214255651) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094042157) (lf 102158438020455122562727954) (lf 134156727894194)) (node (node (lf 7896026205551422750854) (lf 14630469710) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16443154611) (lf 66526963769369) (lf 2097374)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 123709890928797) (lf 3547567))) (node (node (node (lf 2885804043) (lf 86871619387416) (lf 2885804043) (lf 2885804043)) (lf 1368103) (lf 7315497035) (lf 7181262891)) (node (node (lf 12013723795) (lf 1335408) (lf 12013723795) (lf 12013723795)) (lf 11879669903) (lf 1744981) (lf 139104933028053)) (node (node (lf 7969822190145161560200) (lf 14362214486) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 100617327796375) (lf 136903761928345) (lf 3383707)) (node (lf 122606218076303) (lf 1135011022027194524) (lf 1008928926708973726) (lf 3490135))) (node (node (node (lf 86321394720907) (lf 86871887822876) (lf 86321394720907) (lf 86321394720907)) (lf 3825606697) (lf 8707854109071898132620) (lf 139104127639725)) (node (node (lf 1237015) (lf 136351656640566) (lf 1237015) (lf 1237015)) (lf 11879653521) (lf 14832803989) (lf 136905641238745)) (node (node (lf 102814874558611) (lf 136354475212896) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 121510733439131) (lf 3522847)) (node (lf 35736342749201) (lf 1745101) (lf 141302345441441) (lf 3309923)))) (node (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (lf 123705863938201) (lf 5436416009) (lf 2007269)) (node (node (lf 711647915559436422) (lf 10603724830) (lf 711647915559436422) (lf 711647915559436422)) (lf 102815948431499) (lf 114912656949392) (lf 13577312604388730732592)) (node (node (lf 118207768879239) (lf 15435874368) (lf 118207768879239) (lf 118207768879239)) (lf 8929061901273685835922) (lf 999917878962077846) (lf 141304224653501)) (node (node (lf 85837127663781805736280076) (lf 16241279088) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1414163272302936090) (lf 53332555702301) (lf 3522871))) (node (node (node (lf 110510650499207) (lf 102264245534736) (lf 110510650499207) (lf 110510650499207)) (lf 434221) (lf 99740291179273090748661770) (lf 108807456308923179341512744)) (node (node (lf 1812111379) (lf 1335360) (lf 1812111379) (lf 1812111379)) (lf 7315234829) (lf 133605361361107) (lf 68727597867123)) (node (node (lf 84628054252200188107210772) (lf 15435874382) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685058197) (lf 123709622509769) (lf 141304157634784)) (node (lf 8117414155484147122316) (lf 68723570860061) (lf 139103053717661) (lf 3293509))) (node (node (node (lf 5033517067) (lf 10201071640) (lf 5033517067) (lf 5033517067)) (lf 15503532199) (lf 5436448781) (lf 129207851638955)) (node (node (lf 14161436819) (lf 16912449571) (lf 14161436819) (lf 14161436819)) (lf 11812552870) (lf 7852466261) (lf 9298276040563618513076)) (node (node (lf 32437539397643) (lf 15369715802) (lf 32437539397643) (lf 32437539397643)) (lf 828762948696850582) (lf 9150562459341049888920) (lf 3277077)) (node (lf 999887088878043286) (lf 1441187618913386528) (lf 1585320401323032608) (lf 3440987))) (node (node (node (lf 918828891648401546) (lf 102265050841116) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879653543) (lf 5302214727) (lf 1135037413930598572)) (node (node (lf 30238650343447) (lf 117660227125306) (lf 30238650343447) (lf 30238650343447)) (lf 92487031301390908245950482) (lf 1540279456911474758) (lf 141303956054201)) (node (node (lf 120409073885339) (lf 15705350250) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 999920078253867210) (lf 3260709)) (node (lf 35736342732825) (lf 1630279) (lf 9445746397716005126304) (lf 3342697))))) (node (node (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (lf 35736342700049) (lf 127008023060679) (lf 133606435250403)) (node (node (lf 43432789811215) (lf 123155772080156) (lf 43432789811215) (lf 43432789811215)) (lf 11879653513) (lf 53331750412365) (lf 925775)) (node (node (lf 47832446984211) (lf 126456320278586) (lf 47832446984211) (lf 47832446984211)) (lf 102816485367955) (lf 119311441748167) (lf 1121530463204868280)) (node (node (lf 120409073901723) (lf 16643981413) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 999919527894007962) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (lf 1008894837687255184) (lf 14564335817) (lf 6912794663)) (node (node (lf 88520417992841) (lf 15369224222) (lf 88520417992841) (lf 88520417992841)) (lf 15771984011) (lf 63227757764691) (lf 1666395641519685682)) (node (node (lf 100615985488007) (lf 16912449600) (lf 100615985488007) (lf 100615985488007)) (lf 7852204085) (lf 66526963769431) (lf 139104127525053)) (node (lf 121508719730843) (lf 102816351084699) (lf 123709890977949) (lf 3522875))) (node (node (node (lf 110512261243017) (lf 15369109520) (lf 110512261243017) (lf 110512261243017)) (lf 1417385) (lf 128657491853515) (lf 136904835670185)) (node (node (lf 3422773267) (lf 14630469667) (lf 3422773267) (lf 3422773267)) (lf 12685025453) (lf 133605092909203) (lf 112434676557187076642734132)) (node (node (lf 119309428007061) (lf 16912449614) (lf 119309428007061) (lf 119309428007061)) (lf 1396146674501828646) (lf 136903762043033) (lf 3293443)) (node (lf 1288047087694561294) (lf 103916399599773) (lf 9298167940976408625308) (lf 3359055))) (node (node (node (lf 10403045515) (lf 15369175064) (lf 10403045515) (lf 10403045515)) (lf 15503646887) (lf 13758980237) (lf 129207784521898)) (node (node (lf 117108257235091) (lf 117659958689846) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605713) (lf 14832804051) (lf 66528305946681)) (node (node (lf 50029859659787) (lf 136354072559706) (lf 50029859659787) (lf 50029859659787)) (lf 66524279136309) (lf 1558296054712647754) (lf 3391773)) (node (lf 18144022470681) (lf 680003) (lf 123710025179345) (lf 3408225)))) (node (node (node (node (lf 1335435) (lf 3539315) (lf 1335435) (lf 1335435)) (lf 88521357631641) (lf 126457260597382) (lf 827491)) (node (node (lf 87420906365067) (lf 10469900316) (lf 87420906365067) (lf 87420906365067)) (lf 15637749897) (lf 62127843434513) (lf 7584194665)) (node (node (lf 87421443301523) (lf 136351925076026) (lf 87421443301523) (lf 87421443301523)) (lf 133603213631667) (lf 122609976631495) (lf 1711436585663037532)) (node (node (lf 8043618172539944263826) (lf 128658296356966) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1116994424628740248) (lf 68725987057755) (lf 3162419))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (lf 417827) (lf 14564270217) (lf 127008828350631)) (node (node (lf 6493974569610265067656) (lf 133051511095326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288703019) (lf 63228026183699) (lf 134706483585203)) (node (node (lf 6715326495144419672198) (lf 917571) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416622771) (lf 53332287332377) (lf 1153060608667254972)) (node (lf 121506572181645) (lf 103366643761306) (lf 121510733389981) (lf 3440961))) (node (node (node (lf 1006739467) (lf 136349106503696) (lf 1006739467) (lf 1006739467)) (lf 1876141) (lf 1679437) (lf 1925227)) (node (node (lf 12013707411) (lf 15704342563) (lf 12013707411) (lf 12013707411)) (lf 15906349229) (lf 1089988771796639890) (lf 139104664576213)) (node (node (lf 7969822190145161576596) (lf 15369683030) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107957927) (lf 136904298930377) (lf 3482023)) (node (lf 122606352326799) (lf 139100905906333) (lf 14967070935) (lf 3359063))) (node (node (node (lf 13624369291) (lf 133051108442136) (lf 13624369291) (lf 13624369291)) (lf 1384489) (lf 15906611405) (lf 68727060930605)) (node (node (lf 117110136348821) (lf 15369420854) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446929) (lf 16443449557) (lf 1693419987324829752)) (node (node (lf 87421711769739) (lf 128657893703776) (lf 87421711769739) (lf 87421711769739)) (lf 66524279136297) (lf 122610379350227) (lf 3408159)) (node (lf 18144022437905) (lf 1679561) (lf 123709890961569) (lf 3514795)))) (node (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (lf 123705863954585) (lf 7047028807) (lf 1876195)) (node (node (lf 10671497359) (lf 10940039198) (lf 10671497359) (lf 10671497359)) (lf 12550774955) (lf 123709085556881) (lf 7584161841)) (node (node (lf 100615985504407) (lf 14630469696) (lf 100615985504407) (lf 100615985504407)) (lf 8929061901273753084066) (lf 999917878962176198) (lf 141304224719069)) (node (node (lf 1286173) (lf 15704391786) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 68725987057749) (lf 3408183))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 1466531) (lf 50033081294923) (lf 127558852591782)) (node (node (lf 7674638256168252833928) (lf 12215148598) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288702989) (lf 120410953392339) (lf 134156727763122)) (node (node (lf 1253401) (lf 15033172046) (lf 1253401) (lf 1253401)) (lf 12685090997) (lf 123709622509781) (lf 17249050873)) (node (lf 8117288054694580748428) (lf 35738222026797) (lf 139103322218701) (lf 3178821))) (node (node (node (lf 5033287691) (lf 10939990040) (lf 5033287691) (lf 5033287691)) (lf 10847144904496058220550) (lf 5167996941) (lf 58830516477995)) (node (node (lf 14161207443) (lf 16241680498) (lf 14161207443) (lf 14161207443)) (lf 11879637135) (lf 5973385299) (lf 139104933028021)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 9150593986187843240136) (lf 3244303)) (node (lf 122606218043535) (lf 35738222010417) (lf 1843297) (lf 3539287))) (node (node (node (lf 95117487743115) (lf 10469269532) (lf 95117487743115) (lf 95117487743115)) (lf 3288670217) (lf 5436465227) (lf 130307900154029)) (node (node (lf 17044108140563) (lf 138550679928886) (lf 17044108140563) (lf 17044108140563)) (lf 97318323159184) (lf 16443416725) (lf 136905641238713)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 35737953443865) (lf 122610245066955) (lf 3178789)) (node (lf 53328528793617) (lf 1876173) (lf 9445746397716005191888) (lf 3342691)))) (node (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (lf 123705863938193) (lf 14027399367) (lf 1892455)) (node (node (lf 1187857) (lf 10603839518) (lf 1187857) (lf 1187857)) (lf 129205167038635) (lf 123159329734800) (lf 1990771)) (node (node (lf 118209782161559) (lf 15704342592) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 999917328870719638) (lf 141304224522429)) (node (node (lf 121506840682651) (lf 16643981424) (lf 121506840682651) (lf 121506840682651)) (lf 1414162721943142426) (lf 68725987057693) (lf 3359035))) (node (node (node (lf 92919001325703) (lf 9664200720) (lf 92919001325703) (lf 92919001325703)) (lf 10773348927599370633250) (lf 129207314784459) (lf 108807751456828358694338600)) (node (node (lf 5570207763) (lf 1335363) (lf 5570207763) (lf 5570207763)) (lf 11879686315) (lf 120410819158163) (lf 66528306159669)) (node (node (lf 84628054252200188107210760) (lf 15704342606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443220149) (lf 136904298930391) (lf 3162371)) (node (lf 8117414157133615890572) (lf 68723839311925) (lf 139103053652125) (lf 3342661))) (node (node (node (lf 9597722763) (lf 10201186328) (lf 9597722763) (lf 9597722763)) (lf 100616656707719) (lf 7315496973) (lf 129758144512202)) (node (node (lf 7748434236364146507923) (lf 16912769148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11812552846) (lf 5973385237) (lf 9150688575524852891828)) (node (node (lf 50029725442059) (lf 126458467762266) (lf 50029725442059) (lf 50029725442059)) (lf 101167352037526) (lf 9150593986187843141784) (lf 3293461)) (node (lf 999887088878043278) (lf 1441187618644951072) (lf 1585320401054597152) (lf 3490139))) (node (node (node (lf 918828892453707914) (lf 10469507100) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416524455) (lf 5302214671) (lf 1067481769849749676)) (node (node (lf 47830836387863) (lf 119859250413626) (lf 47830836387863) (lf 47830836387863)) (lf 92487031319405306755432466) (lf 1540279456911474710) (lf 136904835801273)) (node (node (lf 102815008776339) (lf 917605) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297269) (lf 8191345281055680184474) (lf 3309861)) (node (lf 53328528777241) (lf 47834058006599) (lf 9445746397715736690848) (lf 3244397))))) (node (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 118210990497927) (lf 1053968771944571042)) (node (node (lf 43432789794827) (lf 15369207836) (lf 43432789794827) (lf 43432789794827)) (lf 15637815465) (lf 53331750412361) (lf 876647)) (node (node (lf 30238650327047) (lf 128655343566906) (lf 30238650327047) (lf 30238650327047)) (lf 133603213615283) (lf 119311441748119) (lf 1153058409375531192)) (node (node (lf 120409073868947) (lf 16644874360) (lf 120409073868947) (lf 120409073868947)) (lf 136901614182553) (lf 1810525) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (lf 1335331) (lf 15638077641) (lf 128108608643271)) (node (node (lf 114908697059465) (lf 126454441230366) (lf 114908697059465) (lf 114908697059465)) (lf 129205167022219) (lf 63228026200147) (lf 1666395090623021106)) (node (node (lf 118208171532423) (lf 639043) (lf 118208171532423) (lf 118208171532423)) (lf 4094074901) (lf 53332287348761) (lf 1153060609204256988)) (node (lf 103914654638229) (lf 846779546229620890) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 900812294115631238) (lf 128652524994576) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482921) (lf 119860459298954) (lf 1117020816129425608)) (node (node (lf 5570453523) (lf 14631067738) (lf 5570453523) (lf 5570453523)) (lf 11879686285) (lf 133605361344659) (lf 139104933028083)) (node (node (lf 119309428007049) (lf 119861129461846) (lf 119309428007049) (lf 119309428007049)) (lf 1396146674501828630) (lf 136904298930389) (lf 3326211)) (node (lf 1288046537603203086) (lf 139100906021037) (lf 15101321435) (lf 3244369))) (node (node (node (lf 11476787339) (lf 126454038577176) (lf 11476787339) (lf 11476787339)) (lf 15503515783) (lf 14832771277) (lf 1941613)) (node (node (lf 117108525670547) (lf 119858981978166) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446957) (lf 16443416787) (lf 1693419988130267224)) (node (node (lf 50031738740763) (lf 138553095848026) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558569) (lf 1558296054712647706) (lf 3490077)) (node (lf 18144022470673) (lf 811075) (lf 123710025179297) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3277173) (lf 1335443) (lf 1335443)) (lf 88521357631633) (lf 1646665) (lf 860261)) (node (node (lf 9731956875) (lf 133051376877596) (lf 9731956875) (lf 9731956875)) (lf 8560118009301034123400) (lf 62128917192777) (lf 7584194641)) (node (node (lf 100615582834835) (lf 138550948364346) (lf 100615582834835) (lf 100615582834835)) (lf 133602945163411) (lf 122609976631447) (lf 1711436585663037500)) (node (node (lf 8043618172539944263818) (lf 15435956326) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1116994424628641944) (lf 53332555816989) (lf 3277107))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (lf 811043) (lf 15638012041) (lf 127558852821190)) (node (node (lf 7674566190327676371080) (lf 136350046027806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094009387) (lf 102157552558725185994768402) (lf 133605898215603)) (node (node (lf 7895918115861830975622) (lf 16241279043) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685058227) (lf 66526963769417) (lf 1139544861982818492)) (node (lf 121508719730837) (lf 102816283967642) (lf 139103053766813) (lf 3506497))) (node (node (node (lf 5033271307) (lf 138548129792016) (lf 5033271307) (lf 5033271307)) (lf 1876149) (lf 5436448843) (lf 7315742795)) (node (node (lf 14161191059) (lf 15704809578) (lf 14161191059) (lf 14161191059)) (lf 15906218125) (lf 1089990970819895442) (lf 139104664576181)) (node (node (lf 7969822186296669536392) (lf 126458199326806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107957911) (lf 123709622395033) (lf 3514795)) (node (lf 87421577519247) (lf 851282596235411612) (lf 14967070879) (lf 3408215))) (node (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (lf 3288670247) (lf 14832738445) (lf 110016382146554406048989228)) (node (node (lf 954862087250813074) (lf 128655075131446) (lf 954862087250813074) (lf 954862087250813074)) (lf 11216124826914660876304) (lf 14564368533) (lf 141303956283625)) (node (node (lf 102815008792731) (lf 15033303136) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 122610379350219) (lf 3440927)) (node (lf 35736342749209) (lf 1745097) (lf 141302345474257) (lf 3539297)))) (node (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (lf 123705863954577) (lf 5973352521) (lf 1908965)) (node (node (lf 10671480971) (lf 100066161770526) (lf 10671480971) (lf 10671480971)) (lf 11611234443) (lf 123709085524113) (lf 7583965233)) (node (node (lf 118208171548823) (lf 15033172032) (lf 118208171548823) (lf 118208171548823)) (lf 8929043885775664726162) (lf 999917878962176150) (lf 141304224719037)) (node (node (lf 51129237069845) (lf 136355146301546) (lf 51129237069845) (lf 51129237069845)) (lf 1414163272303001642) (lf 53332555767837) (lf 3424567))) (node (node (node (lf 84122371432583) (lf 10939924496) (lf 84122371432583) (lf 84122371432583)) (lf 1859747) (lf 58829979639883) (lf 127008761233574)) (node (node (lf 1204243) (lf 12482723875) (lf 1204243) (lf 1204243)) (lf 7315267629) (lf 133605092925651) (lf 133605831098546)) (node (node (lf 31338296188951) (lf 827470) (lf 31338296188951) (lf 31338296188951)) (lf 12416622741) (lf 136903762043093) (lf 17249050849)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 123709890863261) (lf 3227973))) (node (node (node (lf 2885902347) (lf 100065759117336) (lf 2885902347) (lf 2885902347)) (lf 12282306727) (lf 6241787981) (lf 130307900334251)) (node (node (lf 12013756563) (lf 16643981347) (lf 12013756563) (lf 12013756563)) (lf 11476983951) (lf 7852433491) (lf 136905641074869)) (node (node (lf 32437673631771) (lf 123159932829786) (lf 32437673631771) (lf 32437673631771)) (lf 101167352135846) (lf 8265118743802991411352) (lf 3522833)) (node (lf 720663361889681550) (lf 1441187618913452080) (lf 1585320401323098192) (lf 3359067))) (node (node (node (lf 95118293082253) (lf 10940022812) (lf 95118293082253) (lf 95118293082253)) (lf 7046832169) (lf 5436465223) (lf 139104127393965)) (node (node (lf 30238247673875) (lf 12482773050) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 9003002018649834406036) (lf 141303956185305)) (node (node (lf 102814874558603) (lf 15436914790) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023593) (lf 122610245066907) (lf 3195173)) (node (lf 53330676293663) (lf 1876181) (lf 8302034753247350751392) (lf 3178857)))) (node (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 123705863905425) (lf 14564270279) (lf 7047274567)) (node (node (lf 44533509398543) (lf 117658348077086) (lf 44533509398543) (lf 44533509398543)) (lf 129204227498123) (lf 123159329702032) (lf 64329148424243)) (node (node (lf 100615985488019) (lf 917568) (lf 100615985488019) (lf 100615985488019)) (lf 4094074931) (lf 1777753) (lf 139104664527069)) (node (node (lf 103914386186389) (lf 16912449648) (lf 103914386186389) (lf 103914386186389)) (lf 103916399648939) (lf 123709890978005) (lf 3391803))) (node (node (node (lf 110511187370119) (lf 9664315408) (lf 110511187370119) (lf 110511187370119)) (lf 1384611) (lf 120410282221707) (lf 136904835915977)) (node (node (lf 1812127763) (lf 639011) (lf 1812127763) (lf 1812127763)) (lf 12684992683) (lf 133604958691475) (lf 68727329415253)) (node (node (lf 84122774184073) (lf 917582) (lf 84122774184073) (lf 84122774184073)) (lf 16443154581) (lf 123709622509721) (lf 3187075)) (node (lf 1302559) (lf 68723839311901) (lf 9298167940976811344076) (lf 3342663))) (node (node (node (lf 10403029131) (lf 117657945423896) (lf 10403029131) (lf 10403029131)) (lf 127005875314855) (lf 14027432139) (lf 129758144512170)) (node (node (lf 10182981059645284720658) (lf 102266795671606) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 11812520078) (lf 6241820693) (lf 9298262528114529304756)) (node (node (lf 50031738724379) (lf 128657491050586) (lf 50031738724379) (lf 50031738724379)) (lf 100617260679318) (lf 9150593986187708924056) (lf 3490073)) (node (lf 999887088878010510) (lf 11806208974138999439392) (lf 123710025212121) (lf 3539291))) (node (node (node (lf 1171471) (lf 10469621788) (lf 1171471) (lf 1171471)) (lf 11342766217) (lf 5302181903) (lf 1135037413527748780)) (node (node (lf 47832447000599) (lf 123157785346106) (lf 47832447000599) (lf 47832447000599)) (lf 102816619602099) (lf 1540279456911376406) (lf 1153058410180968664)) (node (node (lf 120407194820755) (lf 1876080) (lf 120407194820755) (lf 120407194820755)) (lf 101717107875993) (lf 999920078253867162) (lf 3326245)) (node (lf 35736342732817) (lf 43435608825863) (lf 9445746396616225063072) (lf 3309933))))) (node (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (lf 53330676293657) (lf 127008023044231) (lf 1089997568963535010)) (node (node (lf 43432789794823) (lf 126454307012636) (lf 43432789794823) (lf 43432789794823)) (lf 12416524425) (lf 62128917192783) (lf 876623)) (node (node (lf 47832447049751) (lf 12483166266) (lf 47832447049751) (lf 47832447049751)) (lf 133602810945683) (lf 122610110881991) (lf 9445854496202495295672)) (node (node (lf 120409073868939) (lf 16912449637) (lf 120409073868939) (lf 120409073868939)) (lf 833265998702641304) (lf 53332555817045) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (lf 319523) (lf 14027399305) (lf 128108608643239)) (node (node (lf 97316510998665) (lf 128653464518686) (lf 97316510998665) (lf 97316510998665)) (lf 8633913990596238000266) (lf 63228026216531) (lf 134706483716307)) (node (node (lf 118209782210711) (lf 14362001475) (lf 118209782210711) (lf 118209782210711)) (lf 7852236853) (lf 66526426882073) (lf 1153060609204256956)) (node (lf 103914654638221) (lf 103366643826858) (lf 121510733455517) (lf 3375425))) (node (node (node (lf 900812294652502150) (lf 9664593936) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876137) (lf 128656552321162) (lf 1049465172316979368)) (node (node (lf 10134659219) (lf 15033172003) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 1089990970954121427) (lf 136905641320661)) (node (node (lf 6789122479188201341064) (lf 123159664394326) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146674501730326) (lf 123709622493337) (lf 3350935)) (node (lf 122606352326811) (lf 139100906021021) (lf 15101321431) (lf 3162451))) (node (node (node (lf 13624270987) (lf 128653061865496) (lf 13624270987) (lf 13624270987)) (lf 127005875298439) (lf 15906513101) (lf 68727060930667)) (node (node (lf 99516339658901) (lf 123157516910646) (lf 99516339658901) (lf 99516339658901)) (lf 35737416572945) (lf 14295916693) (lf 1693419988130267192)) (node (node (lf 85232590957988797898440714) (lf 15369764960) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35737953558553) (lf 1558296054712582170) (lf 3522845)) (node (lf 35736342749213) (lf 630857) (lf 123710025113761) (lf 3473761)))) (node (node (node (node (lf 89070240874630) (lf 3309941) (lf 89070240874630) (lf 89070240874630)) (lf 123705863954589) (lf 5436416071) (lf 893029)) (node (node (lf 87420906365063) (lf 136349911810076) (lf 87420906365063) (lf 87420906365063)) (lf 1400875) (lf 62128917192721) (lf 7584194609)) (node (node (lf 118207768879251) (lf 639040) (lf 118207768879251) (lf 118207768879251)) (lf 133603213598867) (lf 118211661586583) (lf 1711436585662906428)) (node (node (lf 8043618171440365453450) (lf 136354877866086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1116994424494424216) (lf 68725718605901) (lf 3326259))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 1368227) (lf 8560262142083443769480) (lf 127558852821158)) (node (node (lf 7674638256168252850316) (lf 138549069316126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315234859) (lf 102158438002440724053245970) (lf 134156727894226)) (node (node (lf 7896026202252887867526) (lf 14362001486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12148170901) (lf 53332287234073) (lf 2105567)) (node (lf 121508719730829) (lf 1548349) (lf 139103322218709) (lf 3522881))) (node (node (node (lf 1812062219) (lf 85772107743256) (lf 1812062219) (lf 1812062219)) (lf 1026919682631073954) (lf 6241755211) (lf 7181459531)) (node (node (lf 10403111059) (lf 917539) (lf 10403111059) (lf 10403111059)) (lf 11879669927) (lf 1089990970954113170) (lf 134706483601589)) (node (node (lf 7969822190145161576584) (lf 128657222615126) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107859607) (lf 136904298930329) (lf 3547567)) (node (lf 122606218076311) (lf 1135011022429913260) (lf 14967038111) (lf 3424599))) (node (node (node (lf 7453250302387237781643) (lf 138548666662936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3825541159) (lf 15906480269) (lf 139104127639757)) (node (node (lf 954862087519248530) (lf 12214730806) (lf 954862087519248530) (lf 954862087519248530)) (lf 11879686289) (lf 16443482325) (lf 141303956283609)) (node (node (lf 120407194837147) (lf 133055940280416) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 121510733439179) (lf 3490079)) (node (lf 53328528793625) (lf 1876169) (lf 141302345474209) (lf 3162467)))) (node (node (node (node (lf 1543626759) (lf 3424633) (lf 1543626759) (lf 1543626759)) (lf 88521223381137) (lf 7047094345) (lf 1941733)) (node (node (lf 10671480967) (lf 102265185058846) (lf 10671480967) (lf 10671480967)) (lf 15772000427) (lf 123159329734856) (lf 62129722695729)) (node (node (lf 100615582834823) (lf 1876032) (lf 100615582834823) (lf 100615582834823)) (lf 8929061900174174208146) (lf 972895731106496662) (lf 141304224653533)) (node (node (lf 85837127663781805736280084) (lf 138554169589866) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414163272303001626) (lf 68725987057741) (lf 3506487))) (node (node (node (lf 92918464454791) (lf 100065222246416) (lf 92918464454791) (lf 92918464454791)) (lf 434217) (lf 50033081278475) (lf 1908841)) (node (node (lf 1543675923) (lf 12483584058) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 118211795902611) (lf 2007157)) (node (node (lf 48932092846101) (lf 1876046) (lf 48932092846101) (lf 48932092846101)) (lf 16443187381) (lf 119311441764505) (lf 17249018081)) (node (lf 8117414157133615939724) (lf 68723839311931) (lf 139103322218653) (lf 3260741))) (node (node (node (lf 5033385995) (lf 102264782405656) (lf 5033385995) (lf 5033385995)) (lf 11342766215) (lf 7315529805) (lf 130307900137643)) (node (node (lf 14161240211) (lf 16644333688) (lf 14161240211) (lf 14161240211)) (lf 96768433111182) (lf 6241853525) (lf 139104664330421)) (node (node (lf 50029859676187) (lf 14630559834) (lf 50029859676187) (lf 50029859676187)) (lf 101167352135830) (lf 9150593986187843240088) (lf 3178773)) (node (lf 8191075032088930599054) (lf 1441187618913452064) (lf 1585320401323098144) (lf 3391835))) (node (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 7046766601) (lf 5436465167) (lf 1135037413930598604)) (node (node (lf 17044108140551) (lf 12482887738) (lf 17044108140551) (lf 17044108140551)) (lf 63225878470707) (lf 1761367) (lf 141303956185273)) (node (node (lf 120407060603019) (lf 15704342629) (lf 120407060603019) (lf 120407060603019)) (lf 66524816023577) (lf 122610245001371) (lf 3227941)) (node (lf 18143888220177) (lf 125358554317000) (lf 9445746397716005191840) (lf 3211625)))) (node (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 1008894837821505688) (lf 15638012103) (lf 7047274535)) (node (node (lf 82209907429036952849055752) (lf 119857371365406) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550758539) (lf 1728595) (lf 1666395641519816786)) (node (node (lf 118208171532435) (lf 16241279040) (lf 118208171532435) (lf 118208171532435)) (lf 7852171315) (lf 53332287348821) (lf 139104664527037)) (node (node (lf 121506572230805) (lf 138555109113976) (lf 121506572230805) (lf 121506572230805)) (lf 103916399648923) (lf 123709890977997) (lf 3440955))) (node (node (node (lf 92919001391241) (lf 119856431841296) (lf 92919001391241) (lf 92919001391241)) (lf 1417379) (lf 129206375243915) (lf 136904835915945)) (node (node (lf 3422740499) (lf 1335374) (lf 3422740499) (lf 3422740499)) (lf 11611234445) (lf 133605361377491) (lf 112434528969722038816768052)) (node (node (lf 119307817394325) (lf 16241279054) (lf 119307817394325) (lf 119307817394325)) (lf 9002857885867424759956) (lf 136903762043081) (lf 3227907)) (node (lf 1288047087694594070) (lf 103916399665309) (lf 8265136760400524181660) (lf 3162443))) (node (node (node (lf 11476770955) (lf 119856968712216) (lf 11476770955) (lf 11476770955)) (lf 127004935774343) (lf 14832738507) (lf 129758144315562)) (node (node (lf 86321931657363) (lf 12214337590) (lf 86321931657363) (lf 86321931657363)) (lf 11409866894) (lf 7852433429) (lf 9298276040562678857908)) (node (node (lf 32437673615379) (lf 14630649946) (lf 32437673615379) (lf 32437673615379)) (lf 1515577) (lf 1794139) (lf 3522841)) (node (lf 999886538786652302) (lf 581699) (lf 123710025212113) (lf 3318163))) (node (node (node (lf 17043571204107) (lf 117658213859356) (lf 17043571204107) (lf 17043571204107)) (lf 15637749927) (lf 12322785372643846045710) (lf 925803)) (node (node (lf 30238650327059) (lf 12483076154) (lf 30238650327059) (lf 30238650327059)) (lf 100617462112403) (lf 1540278906820018198) (lf 1153058410180968632)) (node (node (lf 102815008776331) (lf 16241279077) (lf 102815008776331) (lf 102815008776331)) (lf 136901614297257) (lf 999920078253801626) (lf 3162407)) (node (lf 53328528777233) (lf 56630687948871) (lf 1859683) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26864cd86831281 0x268e34086831271 0x1da24d2c42307ed 0x26a63d389a7905a) (w 0x20b43d349ab837e 0x6fc4d483d8935b 0x25b42988868935f 0x5940df49b19336)) (q (w 0x1ebe3a787ae9367 0x1dbc1ed874d0f59 0x26de40c8816936b 0x180c31649b98f56) (w 0x26f634089689377 0x1f924dfc54107ed 0x205e40b89c19032 0x176a4e1c6e90bb6))) (q (q (w 0x269c3f049c583ea 0x27264168814938f 0x1f824e5c3770dd1 0x20b43cd49cd905a) (w 0x1dea4e7c7e10f37 0x274611d87b90fbe 0x9ec1ab49d387d2 0x26f44b649d586ba)) (q (w 0x27264e48790937b 0x19224ebc35f06ad 0x11744d249d984fe 0x27763a6881a93b7) (w 0xb7a3b8c74f0ee1 0x9841ad49df8542 0x163444549e1822e 0xed444549e392be)))) (q (q (q (w 0xf5c1da888093cb 0x27a6086835693cf 0x27ae48e86811231 0x26324f6c1190a31) (w 0x15f24f7c67f0d0a 0x7024f8c72f02fa 0x7c442049f382ca 0x99431949f583ea)) (q (w 0x8cc187800e93ef 0x27ee10a81dc93f3 0xbe43b9881f0f15 0x49c0ef478b8476) (w 0x27fe1b4834293fb 0x11a500c3b707a9 0x19c32f4a03804a 0xcac1884a0585b6))) (q (q (w 0xaf41608726940f 0x282e3cd87a69413 0xedc1eb8a0d872a 0x16844914a0f83ea) (w 0x276a508c913122a 0x15f42fb85f909c2 0x18ba509c5c50afe 0x1b143594a1584c6)) (q (w 0xf644d481c2942f 0x286e2a685fa9433 0x287641288270fc5 0x3a50fc11503b1) (w 0x1d444114a219182 0x28963f587e89447 0x28a62ec8a278f5a 0x1da23a4c7490f29))))) (q (q (q (q (w 0x271c2ec47699446 0x209441387a88f2b 0x28b641687d49457 0x1d343d04a2f8fc2) (w 0x28ce413879c9463 0x28c43ed4a358ed6 0x2316462800e9463 0xf6251bca2d1045)) (q (w 0x236c0074a399452 0x22e645c800e91b7 0x3a464c8c9001d 0x1ffc3bc48b7916e) (w 0x1d6606e823b0eb2 0x28ee2d985af07ed 0xb624dfc537137d 0x12fc2894a3d84c6))) (q (q (w 0x290651383d8947f 0x185c30c83cd0e4d 0x62a521c24b049a 0x1e420c5c18d0012) (w 0x2774374418d905a 0x29164dc86e893bb 0x1e9a523c7af07b1 0x292e1a38a49831a)) (q (w 0x1e5a526c2f5072d 0x1dbc1a38a4f8e9a 0x185c30c872494a3 0x295640c87ce94a7) (w 0x296627e8a578eda 0x20543e5c82d0f95 0x29763a4876c94b7 0x297e3b78a4f0691)))) (q (q (q (w 0x3a530c0cf0261 0x27743e848b39166 0x298e14a82da93bb 0xfda532c26306b9) (w 0x148c4784a678b52 0x1f82534c8e711c6 0x209c4124a6b8f96 0x1d363a6876e904b)) (q (w 0x25c23b7c5430e01 0x29b6473891506d2 0x1de417d87410f19 0x252c460824e85f7) (w 0x1de63d983e88e83 0x1e3630b86190e4d 0x230645486831135 0x29be48e8683121d))) (q (q (w 0x1d1e11d87470ef9 0x1df61f4832113a1 0x3c4e8c06305bd 0xeac1d380d50696) (w 0x34c2be4a718526 0x29d604a81da94e7 0x5ec53bc10b03b1 0x29ee362870094f3)) (q (w 0xe9a53ec6190d61 0x232253fc3a900d2 0x8cc1ae4a81853e 0x5ec4624a83845e) (w 0xb62542c18302fe 0x2540ef4a878542 0x197a545c17f1513 0x28cc3c94a8d8542)))))) (q (q (q (q (q (w 0x2a461a48397151f 0x1972549c6c50d61 0x5f40ec4a958c06 0x1f0e41687c2952f) (w 0x1ad254cc8270fad 0x129c2b24a9b8c06 0x2a7e36286fc953b 0x229a550ca590385)) (q (w 0x18ca551c8a90cfe 0x98c16f4aa584c6 0x2294344889a954f 0xedc1da88909553) (w 0x22341da89089557 0x2abe4da81c2955b 0x274614f89d10755 0x3ba541ca83001d))) (q (q (w 0x67e06484f1033e 0x3a558c6891231 0xcbc07748bf917e 0x184c30c86ae9567) (w 0x2ade14f82da956b 0x14dc55cc4b70a29 0x1a1434089929577 0x22940aa88868d0b)) (q (w 0x186437f48879206 0x1d2c4004abd8c2a 0x1ac32f86088e97 0x25cc2c889549003) (w 0xb2c32f4abf9106 0x119c33e4ac1857a 0x9141c54ac38c2e 0x2064403438b871a)))) (q (q (q (w 0x200a403c79f071b 0x20b63d38819905a 0x454562c20b03b1 0x90c1248388958f) (w 0x160c22f84469593 0x28ac1eb4acb8afa 0x28ac3874acd8e1e 0x2b464138792959f)) (q (w 0x288c4014ad3900a 0x10ba56ac70f1447 0xccc1d44ad78512 0x1e9c1eb4ad98656) (w 0xf5c505839695b7 0x2b7e40f873a95bb 0x2b8611d80010ee6 0x2012571c6b91159))) (q (q (w 0x2b4c1a44805904e 0x2b9e0be88b895cb 0x112276c4ed01dd 0x2b8c4574ae98856) (w 0xd4e17a835295c7 0x1cee39e873b0001 0x1cf63a887910689 0x1baa575c17d1191)) (q (w 0xa9a4e4c3471392 0xb7c16e8aed8576 0x8bc11882de95df 0xda44364aef95de) (w 0x282c1cc4af186ce 0x2bd60c1857c95e7 0x1e8a57bc3db1229 0x1ae4387474f8e9e))))) (q (q (q (q (w 0x2be61db890e8f47 0x181e11a86130c0d 0x198a57dc79b1045 0x198a57ec06900d6) (w 0x243a57fc06500ce 0xa3c16f4b01876a 0xa8416d4b0384a2 0x1adc1d78728960b)) (q (w 0x2c261b48898960f 0x7622d2c5a514cd 0x13ac36d4a6781a6 0xf5c52483449617) (w 0x2c3e0c2857c961b 0x2c46395833b0e49 0x2c4e15e82c305b5 0xe5a58ac27905b5))) (q (q (w 0x13942654b1785ee 0x2c6e277872a9633 0x1ecc3e3c81f0f8d 0x1efe40f87be963b) (w 0x1baa58fc6b91285 0xdb44904b218c6e 0x145420e840a9647 0x12fc2c14b258a36)) (q (w 0x17ae2f58514964f 0x21ea594c59f07ed 0x13a41fb4b2b8772 0x17ae2f5857c965b) (w 0xfda597c24905e5 0x17e2598c5330a72 0x106c1fb4b33841e 0x2cd62f9851908ba)))) (q (q (q (w 0x1f5a59bc54b07ed 0x17c40ec4ad195a2 0x2cee121838e9673 0x200e3a888030d3d) (w 0x1bf438283370db9 0x2cfe2ce8b28967b 0x1e763ce88270f99 0x1ae45a0c5270dd1)) (q (w 0x2d162f781da9687 0x191a56acad50d45 0x2d1e37e87010512 0x3a5a4c2a305bd) (w 0x208c388485390a6 0x2b7c3d947518ea2 0x1b7a3d9c3e90002 0x17da56fc7210676))) (q (q (w 0x3a5a5c51509c6 0x186459e423d847a 0x22c0ed4b4d8dfa 0x2d46185835c969f) (w 0x2d4e2fd84650bed 0x2d561f583f10ab2 0x17da5abc30b0759 0x1c925acc5f90846)) (q (w 0x184c3024b5b89d6 0x2d7620e84088c0b 0x176a520ca410bad 0x12fc28a4b5f891e) (w 0x16a421d857e96c3 0x2d8e4df89ec8b53 0x15f45b2c4ef0d5d 0x84c53c4b678972))))))) (q (q (q (q (q (q (w 0xa243804b698b92 0x107428a4b6b8dfa 0x29241ed4b6d8a36 0xbee17d823a96df) (w 0x175a5b8ca5709f5 0x15f25b9c1bf138e 0x6fa5bac58308be 0xc2c35a4b7781f6)) (q (w 0x2dee315860696f3 0x1daa5bec2ff06ad 0x28d40e04b7f904e 0x2e061db81f1072e) (w 0xbdc2b28ad10689 0x10dc3d94ad1894e 0x106c3194b838866 0x28d41cc4b85884a))) (q (q (w 0x2e260aa8b77170f 0x111a5c5c53b0a29 0x2e362be857900d6 0x2e3e1a28a5d0385) (w 0xf5a5c8c3bd07ad 0x86c24c4a45948a 0xfc41f685f30bee 0x158c3a887d49727)) (q (w 0x9c21080468ea3 0x13f453585da972b 0x1f5e5bf87d6972f 0x2dfe0b285671366) (w 0x2e662a6854707ed 0x159a59bc545166d 0x93a5cdc43502ae 0x99412c800f052a)))) (q (q (q (w 0xcc419d83a6973b 0x2e864e385da973f 0x20c2448ba38382 0x2e9e0aa81be974b) (w 0x2ddc07d852514b1 0xfdc25984449753 0x20bc0f2884e9757 0x2bc0108046975b)) (q (w 0x162c2b34baf8166 0x2c5658a82de9763 0x175a5d9c73507a1 0x1f025dac565145e) (w 0x421c87450f4a 0x2ee6337865a976f 0x1ac25ddc21103b9 0x5bc0ed4bbd8616))) (q (q (w 0x2f0610881d4977f 0xeaa527ca4f0fa1 0x29741a24bc3875e 0x175a5e3c1bf178b) (w 0x70a3e7c7cf1382 0x6fa4e0c4fb14ae 0x29640df4ba19742 0x1c40374a59820e)) (q (w 0x2f2e24285da9793 0x2f3612d837d06b5 0x11123ddc7bb07d1 0x27343c84bcf87e2) (w 0x273651587108f23 0x144a3e8c7eb0fa1 0x271c0df4bd18816 0x1fb43d78b9097a7))))) (q (q (q (q (w 0x1e663d8879897ab 0x14525ebc06703b5 0x1c425ecc5130062 0x1fa63f487eb1052) (w 0xd22414c3b9072d 0x2f645e84bdb8f32 0x17644e381c097a3 0x1cdc29d85f2938f)) (q (w 0x2f7e08381be97bb 0x203a3a8c4310ea1 0xfa436087b90fbe 0x2f86140835a8d83) (w 0x198a5f1c0d306ad 0xc41ae4be58862 0x9ec3824be78c6a 0x18ba5f4c63f0c5e))) (q (q (w 0x2fb631f8beb84ba 0x2fbe36483010d61 0x2fc622280030811 0xfa25f9c7370e61) (w 0xcc20447b58f6a 0x2fde3168bf58c5e 0x276631689d90c69 0x1c925fcc7350e61)) (q (w 0x15e25fdc7330d8a 0x191a5fec43b0b3e 0xc043594bff84fe 0x5942b34c018d92) (w 0x301653585d49807 0x1ee41f44c0789fa 0x1ad419886de8f73 0x205c3724c098d5e)))) (q (q (q (w 0x2c7658e83e89817 0x1f523edc7eb0fb5 0x41c1a247d5935a 0x2f565ea85d6935b) (w 0x197432d806d0889 0x303e1db8394981b 0x17ea608c9b907ad 0x1c92609c5f909d2)) (q (w 0x17143984c159476 0x306657d870e982f 0x70260dc3771489 0xbc1aa4c1d8106) (w 0x1ac2224c1f86ae 0x305639a8c149843 0x2aca501c27d1405 0x8d43024ab38196))) (q (q (w 0xc5e11983168c0b 0x1b7236dc6190db5 0x8d430446dd8c32 0xc5611983148c13) (w 0x9a2153c231054d 0x8cc18c4269845e 0x1b6630c86d88633 0xc42189c2330625)) (q (w 0x186436f43118466 0x19ee30b867a8dbf 0x191a322c6150c89 0x185432446478c2a) (w 0x19f630b867c8c93 0x19e233bc6170ced 0x8cc50346798c2e 0x2c9e2e58b26940f)))))) (q (q (q (q (q (w 0x2bb2585c6191615 0x13bc56f4aed8462 0x2f762e38bdc95bf 0x18e2148c2290521) (w 0xf8421c46398c1a 0x18ee306863a8873 0x1afa361c6110d85 0x8ac17c46bf8c22)) (q (w 0x19b6307866c85f3 0x12b2258c3e30961 0xf8c25744ad87c6 0x94e1138252895f) (w 0x1802200c3df0801 0x43c55d422d845a 0x2aee3978b448c03 0x2d2259cc5c91671))) (q (q (w 0x45c5e64b45812a 0x8ae115878a9693 0x2e723c5c5b11725 0xf845db4b938462) (w 0x200611a8800973b 0x2e0a2f5c5cb0bd5 0x8fc5384b8387c2 0x1d0e3a1800094e3)) (q (w 0x23a2c7450001 0x1dcc11d40018e7e 0x1dce3ba823a8e7f 0x8ea3bac7770475) (w 0x1edc1f4423b8ef6 0x1d8e413876287d3 0x1d923aec7eb0eb9 0x1ec43aa47658fd6)))) (q (q (q (w 0x1d7e3d8875e8eab 0x1fba3b3c7b10ecd 0x207c3bf4777903e 0x1dce41087728ef7) (w 0x1dd2000c8130001 0x204c3da47759026 0xfa63ff83e88eff 0x1d0a3adc7df0eb5)) (q (w 0x1f7c3dc47438fbe 0x1e163d287848f63 0x1d123c7c7a50f1d 0x8bc00747458f4a) (w 0x906120800e845f 0x3a11ac235001d 0x8c40074225844a 0x8ce119800e8463))) (q (q (w 0x3a11fc23f001d 0x224c00747a59176 0x1ede469800e8f6b 0x3a3dcc8d1001d) (w 0x235c00747df90ea 0x1fbe466800e8fd7 0x93a007c835001d 0x2c1274007800e)) (q (w 0x36006824e8017 0x8b630583e50459 0x2b7a127c6130c11 0x1a440043e58c32) (w 0x1ffe0f18b888c13 0x2ea2400c1f31749 0x101c264481383de 0x20a240fc0d90466))))) (q (q (q (q (w 0xd34503482182ba 0x2c0038232904f 0x20d61da83d69053 0x70243ac2bd07a1) (w 0x296c27d48938fae 0x55c5ef48bb8dd2 0x23462718b64919b 0x139635884e50d69)) (q (w 0x8d2469c7d70ad1 0x132246bc123023a 0x3642644adf81a6 0x31c19c80ec96cb) (w 0x2e260ec81b3036e 0x17e25d2c7450fe5 0x2ea62da84930436 0x1da638887690381))) (q (q (w 0x26e61ed89b90dd5 0xbd45dbc49f0d65 0x308e002818e979b 0xd52612c15716ed) (w 0x275a613c6ff0c4e 0x101c28d49d785ea 0x30ae08f82309853 0x22ea616ca370ac9)) (q (w 0x171c39848bb81fa 0x30c63eb8564985f 0xee40ae8c2d0e1d 0x208434e8564985b) (w 0xfe427f4c338e1e 0x30de17b8bc6986b 0x19f261cc3c70e51 0x30f63318c3b8582)))) (q (q (q (w 0x8ba61fc0fd09f5 0xdb445d4c418056 0x310e402869e9177 0x1ba2622c0fb09f5) (w 0x1ebc40a83d7160e 0x1cc2623c7d30f96 0x1ec43fe4c498b92 0xade15b8c4b8cda)) (q (w 0x18e2626c0830385 0x8b23fbc7730fee 0x16445674ba5974a 0x23c0ee4c4f9722) (w 0x31460f58b76811f 0x274a616c5911859 0x30ca334c66b0cd2 0x1592335c59102ba))) (q (q (w 0x1b6a619c1570b22 0xe343ec4c538676 0x6dc06480ec98ab 0xb428d4c578376) (w 0x1c94629872a98b3 0x316e1008a4098a7 0x158a58ecb1d095d 0x11d42ea4c5d886a)) (q (w 0x29543f184f918bf 0x13e2630c7d91532 0x11cc23c85d514d6 0x1cc2630cc610ac6) (w 0x129c6304c638b9e 0x173c08a851498c3 0x16e42dd83f698cb 0x314c2748b5a98cf)))))))) (q (q (q (q (q (q (q (w 0x31a610383d696b7 0x146428980d30999 0x1fee3fd866c98d7 0x31b60a9849f0ac9) (w 0x27b2637c4030c59 0x180c60449ed880e 0x31ce301865a98e3 0x31d636584b50d5d)) (q (w 0x1ac263bc4030c65 0x17343984c798d9a 0x1a7c06284ac98f7 0x4a461440c58d42) (w 0x287650e85d6895b 0x289c2eb4c298e1e 0x11042bf4c7d87ae 0x32063c0825298ff))) (q (q (w 0x320e31a841f0c5d 0x303262dc3b518b5 0x32163018c7308be 0xc52643c4070a31) (w 0xeb41d58c89865a 0x32363ca81be9917 0xeaa647c7a707b5 0x324e1528c9182ea)) (q (w 0x32562bf80d70995 0xfc42cf843b17fa 0x3541ab4c978b8a 0x326e0f383d89933) (w 0x198c32d829b0cf9 0xfb42018c6a993b 0x111e223857e993f 0x3ba650c30b06a9)))) (q (q (q (w 0x328e0a78151018e 0x169e2d585a707ed 0x196c331846b1875 0x1dd43c182909877) (w 0x32960928c868f07 0x1cc2653c1250a31 0x101428c4ca98e66 0x1fa63f485d89957)) (q (w 0xc5a656c59b0772 0x32be1ae835b0656 0xf6a658c12304ce 0x14d41fb4cb386be) (w 0x18f463745358a7e 0x32d60948c8698df 0x32de316841d17ed 0x32e62a8854907ed))) (q (q (w 0x269627484651349 0x1caa64acc950af1 0xfda65dc6711582 0xedc1eb4cbd8cde) (w 0x33060b9857c997f 0x2ee2661c3b707b1 0xf143954bb98876 0xf043944cc58ce2)) (q (w 0xc52663c7330da6 0x33261d383ab01aa 0x332e0f780fb172d 0x33361f684251679) (w 0x1c02667c30906b9 0xcec36e4cd186f6 0x19c41e5872a99a7 0x18fc1bf870499ab))))) (q (q (q (q (w 0x336601f814e99af 0x336e32382450db9 0x334266ec03116b9 0xa6c1d34cd18d92) (w 0x131435a4cdf8616 0x289e51385da99c3 0x15e2671c0f9037d 0xfda672c46b08c2)) (q (w 0xc2c1d44ce788ca 0x1b2418286b299d3 0x33b603a80aa99d7 0x2fec39383c70b7d) (w 0x1ac2677c6c50e66 0x31ba5b2c6af16ca 0xee43354cf18c06 0x1ef41f384008cd7))) (q (q (w 0x15c05e8745173a 0x13e42b18565003e 0x1dcc3c4401f89f6 0x1efc21c405785da) (w 0xc7c36140bd8ef2 0x30fa200c69f0d4a 0x3441d447738a4a 0x1ef61af87028f13)) (q (w 0x15fa61fc2830089 0x19bc6294cf38b4e 0x129c00f4c5387ee 0x200e2ff8802803f) (w 0x1a4e375869307b5 0x175a67ac0e301b5 0xfb42df4817902e 0xb94174874699ef)))) (q (q (q (w 0x33ee34e834499f3 0x1afa67ec1070385 0x18ca67fc7b1101e 0x136467f4d018c6e) (w 0x48428a4cff864e 0x1b1c3574d038986 0x1c4467f870a9a0b 0x341e3788b6499ff)) (q (w 0x154a684c4c30a29 0xc422a9c3eb07e2 0xc3c1d64d0b865a 0x159c3eb81c49a1b) (w 0x28b400f4d0f82ca 0x7e2eb87e10f96 0x176a449c8930ac9 0x12ec2be4d118a46))) (q (q (w 0xedc17b8b0c9a27 0x34562628cc0961b 0x18ca68bc4e10999 0x10a44ec4d1984f2) (w 0x302c2ed4d1b8c5a 0x34763e888089817 0x18fc68fc3850e09 0x348e1f8867a9a43)) (q (w 0x13e2692c4a709f5 0x1ae45224d27894e 0x34ae4fc83a89a53 0x34b607d84a71381) (w 0xe62697c11d03b1 0x28ec6294d319462 0x1b4c3804c538e6a 0x34d636987289a67)))))) (q (q (q (q (q (w 0x1c9269bc4ef07ed 0x3e45c74d398cde 0x310e62187cc9a77 0x1b7269ec2c70e4d) (w 0x350637f8d3f89d6 0x19226a1c11303b9 0x1e26a2c429050a 0x5742b24d4788c6)) (q (w 0x352e30189d89a93 0x353601780d3045d 0x353e2ec868d0e21 0x3546477868311c1) (w 0xeaa6a9c68311dd 0x2ec3ac4d55853e 0xacc09b84db0642 0x6640cb856504e2))) (q (q (w 0x1d9c51683d707b2 0xed43f687e10f5e 0x116426d877c826f 0x6640cb82710566) (w 0x136e0b488b28567 0x1cbc3acc53d0a31 0x1df62cd8bd48ecf 0xeb25eac37711e1)) (q (w 0x28a46614d578542 0x180c3314d598b16 0x35765128b5e9ab7 0x330a26dc16b09b5) (w 0xa941d649cd939a 0x14c41bb8c7c9abf 0x57c0b087449ac3 0xdc41dd83d69ac7)))) (q (q (q (w 0xf5c191870e9acb 0x196416f43238776 0xfda1ddc2650c6a 0x316a6b3c5b50b62) (w 0xdbc1eb4c5b8b1a 0xcb41d64d698762 0x22ca6b6c3ab1ad7 0x35be475800d0016)) (q (w 0x35ba6b8c58d1769 0x20c4704d6f800e 0x13ac27086ae9ae7 0x35de04882dc9aeb) (w 0x31826bcc1651001 0xa841d54c618b16 0x35d26bec1531af7 0x2dc44d94d7f8c06))) (q (q (w 0x13842644b71894e 0x2c5413482de9b03 0x361619687289b07 0x30162c58c051a4d) (w 0x2dea6c3ca6b1389 0x13a45944b7b8d36 0x15fc06b85789653 0x2a8607d8aa09b13)) (q (w 0x34a26c5c2590c5d 0x83c0ed4d8d876e 0x2b7a6c7c5c902da 0x28bc2b14adf89c2) (w 0x11842224a2f8bae 0x156a6c8c6630cba 0x35ba2abc55707da 0xc3c1d4455b91d6))))) (q (q (q (q (w 0x2bc1418b9491d7 0x3240dd4d6f815a 0x10b45d74d93836e 0x1caa6cac0b30516) (w 0x9a26cbc2c3058e 0x180c61e4d9984fe 0x1b243584c3d98e6 0x96416c4d9b860a)) (q (w 0xeac06a83a69b3b 0x6d416480789b3f 0x55c0e04da18366 0x36960ff88709b47) (w 0x2d1a6d3c5a50af9 0x1c0a59ecb3d19b6 0x2b4c1a34cdb8d6e 0x1c1435b835f0d3e))) (q (q (w 0x353428c4da98dfa 0x9444e44dab8a26 0x36b631686350c6e 0x36be1fb84e90af9) (w 0xf42579caf307b1 0x36ce1618db1865a 0x1462525ca4b07b5 0x3441194d179a2e)) (q (w 0x15fc2718ce69b6b 0xcc41884ce78b06 0x2bba6dbc6b50d5e 0x47c54b4db980d2) (w 0x36ee2608b24952f 0x1ad26dec4bf0d69 0x36fe25f86af0662 0x12fc6df83110d69)))) (q (q (q (w 0x370614f8c8a9b7f 0xd6a6d7cb751b5d 0x8bc16f4dc384c6 0xd9c5254dc58462) (w 0x371e103885e9497 0x37261da81fd07b1 0x19f2575c18115d5 0x47c0ec4dcb88d6)) (q (w 0xbdc1d688f69b9b 0x10a43194dcf85ea 0x217408f88529ba3 0x375620183f69ba7) (w 0x1ca4393846b0b7d 0x376617b86a29baf 0x376e21886650cbd 0xd0a6eecabd1309))) (q (q (w 0x107c28c4ddf85ee 0x6341a14de18852 0x1c846694de38f4e 0xb04166806e8e43) (w 0x3796165867c99a7 0x379e015802d0c69 0x146c28a84031b5d 0x37a620185189b5f)) (q (w 0x37ae25b84e90a29 0x2886091811d1441 0x4ba6f6c0310c69 0x272a6f7c0030012) (w 0x48c6da49cb8a4e 0x132a6f8c35b06aa 0x34c3594df389c6 0x37de1b389129beb))))))) (q (q (q (q (q (q (w 0xc426fcc6c51779 0x117c1968661073a 0x37ee33787250e4e 0x1c9c2b7839d0cc1) (w 0x15cc3984dfd8e4a 0x1cc42b587289bff 0x281c6ff8663073a 0x14d42148b650dfe)) (q (w 0x1abc06c8dfb07ee 0x35d439986c50d62 0x33bc29e83869c03 0x37741888dfd16ca) (w 0x380412682470c2e 0x3646fd86e11aea 0x1ccc36286b10d5e 0x19c41e2872699df))) (q (q (w 0x281c19586151052 0x1ccc3808b6b0dfa 0x1ac435780d919de 0x11843314cef8d8a) (w 0x1a0c47b44618cba 0x1cc42808b649bbb 0x91415083109bf7 0x1abc06c84290c8e)) (q (w 0x41c27d4dfd8d62 0x22640f9883a9c03 0x37f42304e03922a 0x35d430a842907ee) (w 0x10ec2cf857e9bfb 0xa6c3304e058b8a 0x15541c288290ce6 0xcac1f583f30876)))) (q (q (q (w 0x381c6ff8c9c9c0f 0x35d467784bf182e 0x3646fe86ff140e 0x1abc6fd86b10d5e) (w 0x13e44974c179aea 0x13e63f087cb0d06 0x23dc44d815510f9 0x22a40aa888a9bf7)) (q (w 0x37ec3418dfd920e 0x382634189329c0f 0x166c2eb4e0b92da 0x250c43e84f91c1b) (w 0x295c5ef44f98d06 0x13e44a888a91c02 0x7846a88e071c16 0xfe40188027028e))) (q (q (w 0xa8c11982650c6a 0xcb4182832f0372 0x1bec31f85551052 0x185c237867307d6) (w 0x31cc61e8663196e 0x15d42b585c50b9a 0x1cc42808b650ae6 0x1abc06c849f19de)) (q (w 0x305c6ba851d0d62 0x305e61083aa89f3 0x12e432e82cb0cc6 0x20a414d846107ee) (w 0x1c045038b6b0656 0x1bf430a86b101b2 0x2e3a610c6af09f2 0x37fc5b24e07820e))))) (q (q (q (q (w 0x12fc60b4dff8d5e 0xb2c61083ed1bfe 0xa6c23086630cba 0x1c041958829140e) (w 0x13e437e861516d6 0x13e635886af01b2 0x118432e8de50755 0x2c00387b6982f)) (q (w 0x1c45b47b79302 0x772610c9010016 0x37fe0888de5812e 0xb62707c17d14ed) (w 0x2c0038231045e 0x384e51288089c23 0xb6c16c80631881 0x30860068c209883))) (q (q (w 0x310270ac17f0755 0x347084e179b3e 0x385e70b83aa9c23 0x2c3da4e198526) (w 0x228c00688a3000e 0x1c9c27786da9147 0x2c00688b89c37 0xd7270ec917000e)) (q (w 0x22e270fc261022e 0x5ec0ef4e21812e 0x25c1204e238216 0x2547104e25812a) (w 0x205e40b86e89c43 0x9ec195834b0711 0x38a664184089c4f 0x18ba715c6030c69)))) (q (q (q (w 0xccc1d34e2d8c06 0xa0413d82d89c5f 0x19c470d8cc49c63 0x8440474e1b878a) (w 0x38d61fc86349c67 0x33226dccdb905bd 0x138c2644e37878a 0x2c6e58d86da9c73)) (q (w 0xd7271dc03d0291 0xa5c5774e3d81aa 0x19c432e4e3f85be 0xeaa721c2971c83) (w 0x38ba722c2931626 0x9ec16b4e2f8656 0x2c6c36c4e478502 0x1224247893c9637))) (q (q (w 0x162c2c688909c93 0x23f42c688789c97 0x393e0b48dcc9c9b 0x37362e7817b1b99) (w 0x25c0498095001d 0x394e04b81de9ca3 0x49c5414e55824a 0x3966130835c9caf)) (q (w 0x392c440859b12c9 0x2504244884a9c97 0x2c7e58f893e9cb7 0x349272ec6c50e4d) (w 0x11a403d47cf8f9e 0x51a72fc0ab0162 0x19ea276c14f09da 0x154c0a54e6188d6)))))) (q (q (q (q (q (w 0x398e14181468aa7 0x6c40da846d00f1 0x399e1508d909ccb 0x2fda5dbc6b7176d) (w 0x2afa734c3ef0c2a 0xa847184abf9c96 0x1c9c73087289c97 0x14545ec812a9cc3)) (q (w 0x379c13282dc9cd7 0x95e12b8d769cdb 0x39be249849507ed 0x39c6014802f05b9) (w 0xd6c1aa8e739b6a 0x28ec2d285be9ceb 0x39de2778c6708ca 0x1bfc380842917fd))) (q (q (w 0x11040bb857e9cf3 0x1974036865a9cf7 0x126c1f5849c9cfb 0x2e7c03483a88937) (w 0xb6224ec3310676 0xa9a73fc2c1058e 0x38c4740c2dd00ca 0x3a0e140827b0486)) (q (w 0x1d62742c0410291 0x39dc39547598b8e 0x189c16c4e778e4e 0x2e362e28b8c9d0f) (w 0x3a2636983c10e4d 0x15f2745c4350acd 0xf243944e8d82f2 0x3a4621486489d1f)))) (q (q (q (w 0x26ea749c6fb0512 0x18ba74ac429083a 0xa1416e4e978c7e 0x172c6d74e998c5e) (w 0x102400284c89b5f 0x22ee29388ba9d37 0xfda74ec6f706b5 0x1ac0c84e9f8c7a)) (q (w 0x3a8e2538d489d43 0x2182752c4250c91 0x25c2753c5230a4e 0x3aa6753886d0a4a) (w 0x3aae4a3853110b9 0x38f608e8e3d1a5d 0x2d4c2fb84251a6d 0x126269bc5c90bf6))) (q (q (w 0x254a756c3ed07e2 0x24ba754cea91d56 0xd52757c85b0a4a 0x288c3864eb18662) (w 0x167c21e857a9d67 0x25ac29288668af7 0x3ad603282d88b3f 0xd6c1aa80d1062d)) (q (w 0x3ae621380449d6f 0xb72502c2a31409 0x11bc03c4eb59d6a 0x6d40dd872b00ba) (w 0x349468e86a49d77 0x9fc16e4ebd894e 0x47c6e24ebf850a 0x338e0f18ce29d83))))) (q (q (q (q (w 0xea2761c095156d 0x3b1e0bd8ec58606 0x36d2764c17b045d 0x3b2e1d483ab053e) (w 0x3b362c2857d157d 0x1123c2c7850f81 0x82445047c18842 0x2e7a4fac9f51066)) (q (w 0x18403d4ecf8542 0x3b4e2d18a129da3 0x3b5622e84670cbd 0x11276bcb310bf5) (w 0x39c0a84ed98046 0xed41008a389db7 0x2ca629c8b289dbb 0x1c82282c50515bd))) (q (q (w 0x1846a3472189de 0x2ffe30a8bfe95bf 0x288251fc5cb147d 0x173c4fe4a21824e) (w 0x27d64fa8e0293fb 0x3a226a3cea71d55 0x1ccc72e4e038e66 0x2efe2e68bbe9cbb)) (q (w 0x20a254bc5cf152d 0x4447194829801a 0x383e2e68e0e9c67 0x39622bdc5c50af5) (w 0x184c3044e598252 0x30960f18c248c13 0x302270dc2491c35 0xf8c58e4c09956a)))) (q (q (q (w 0x32c60028cb0963b 0x2f2665c5251995 0x185469b40bd87c2 0x39e655e8e789a6f) (w 0x2ff2334c60f0cd1 0x246e04bfd8b8a 0x35861038d609b83 0x4da59ac5c71669)) (q (w 0x1d4c044413782ba 0x240461040898002 0x139436f86b08ea7 0x31660148c589843) (w 0x2b32744c261195d 0x1ae44ee4ea7877a 0xc431949dd9a4e 0x3b7e2c2857c9d57))) (q (q (w 0x2fd64dd860317e9 0x3662611c0031845 0x2132314c0330c52 0x21f2770c9430912) (w 0x1112771c8310912 0x185c6064ee588ba 0x184c774c3f31dcf 0x102e20585189dd7)) (q (w 0xd72776c1691a5d 0x21ea777c11d061a 0x1a46204ef183f6 0x18bc64186489de7) (w 0x47464c8d2e9deb 0xb6c03481d49933 0x44c0ec4ef7812a 0x37c4130822e9df3))))))))) (q (q (q (q (q (q (q (q (w 0x4740918dc49df7 0x210424589329dfb 0x27ee04989fa8917 0xd5277fc3b90f45) (w 0x118433e4f018602 0x3a8c5084f038cba 0x346e24ea38b0a 0x2c00687ea9e0b)) (q (w 0x18d2783c985000e 0x34944a34e299c52 0x385a4b7c96f12aa 0x33c0c44f098542) (w 0x3ad401480989e17 0x33c0954f0d85ba 0x3c3e14b82d88257 0x28de6198a370e1d))) (q (q (w 0x1ea788c5c50afd 0x18c04c4f1388de 0x3c5e08d83569e2b 0x1cc278cc4a70d3d) (w 0x16d45984f1b8b96 0x260435c89889e3b 0x1ae43db4989930a 0x2c00687eb11b6)) (q (w 0x8d23dbc989000e 0x184c003800b001a 0x3c7e1318ef49313 0x8ba790c2fd1051) (w 0x1ae44cc4f23801a 0x1ac0c44f25933a 0x1d12793cd9f0756 0x97430340f781ee)))) (q (q (q (w 0xeac1e18f209e53 0x24416f4f2b875a 0x3cbe18583a69e5b 0xc2c650802f06ad) (w 0x3cce099838e9e63 0x1c9a79ac0630f69 0x175c4504b1b9636 0x146c20e8b2c9e6f)) (q (w 0x149c6924f398a2a 0x3cf60318aa69e77 0x3cfe19983c51145 0x398458d8d230db5) (w 0x181420386329a47 0x348e19b8d229e83 0x3d0e015802906b5 0x3d1621284230e09))) (q (q (w 0x1b7268ecd1d0d45 0xb7a7a3c30b05fa 0xb0c75a4f4984c2 0x3d3606783569e97) (w 0x277a79ac0291e69 0xb1c32e4f4f95fe 0x4841ab4f519e06 0x3d5613183549ea7)) (q (w 0x3c8276fc49f1dbd 0x3d5e1ab835b04ba 0x1e8a7acc25d1c51 0x2edc3874a239446) (w 0x6146204bb78aca 0x149c07e89c89eb7 0x49c6e149c986da 0x3d7e1318e289ebb))))) (q (q (q (q (w 0x1a827b0c2f70689 0x38c44c44eb39d66 0xdfc4c44f639c5e 0xf041d44f6586f6) (w 0x3da61c387009ecf 0x374e27b81251ba5 0x214a7b5c68310b5 0x1c431800b001a)) (q (w 0x1ccc3944f6d90c6 0x2c00387ee9edf 0xd6a4bcc979001a 0x367a7b8c37d04aa) (w 0x1c1184f738526 0x172c4984f75801a 0x2c00388be9eef 0xd527bcc937001a))) (q (q (w 0x5544404f7b85fe 0x3dfe36286fe9efb 0x3ad27bec1651ef9 0xb627c0c23f04d2) (w 0x21727c1c251051e 0x232242ec10701f2 0x3e16005800d000e 0x3e1e0ae816510e1)) (q (w 0x238a7c4c15710f1 0x217642e885501f6 0x3e12471c00b001d 0x3ce42be496792ce) (w 0x3e162e584bf16ea 0x3e2e20f8429147d 0x3e3620d8423147d 0x338a7c7c107068d)))) (q (q (q (w 0x41c52f4f9182aa 0x3e566da85149f27 0x39027cbc30518f1 0xb0c16c4e418536) (w 0x3e6e01481d89f33 0x3e761b381ed07ad 0x3e7e1868df506ad 0x19f26facdb51be9)) (q (w 0x464118446f88de 0x19fc4b64fa1821e 0x1f5c6194fa392d6 0x6c403b85bc9f4b) (w 0x129c6ec4fa7836a 0x1afc3c788109bb3 0x1c1217cc31f05f2 0x1e3e2a787011a6e))) (q (q (w 0x34de30c86150df9 0x22927d4c0090621 0x28da7d5c86503da 0x3de251bc3bd0b22) (w 0x1aca7d6c383070a 0x34428a4faf8616 0x3ece39780d91f63 0x2cea50dc2131435)) (q (w 0x34c42b34b3b8492 0x3ed61318e7e9a63 0x3ede16682c7015d 0x3ee604b811103a9) (w 0x1ec27ddc7fd0cd9 0xddc6344fbd8b26 0x165c2c987ba98d3 0x2544341892e8b27)))))) (q (q (q (q (q (w 0x3f0622086629f7f 0x3ef25e5c52d1795 0x45c1ad4fbd8b2e 0x1a6c75b4fc384ce) (w 0x3f1e13682529f8b 0x3bd200ec01d04a5 0x1d1a7e4c62f1d7e 0x36d21b1c36b06c6)) (q (w 0x3ad46e18355005a 0x3bd414282891d7e 0x3f2e50a82630c6a 0x29da7e6cc8307ed) (w 0x24c0ed4a7782d2 0x94e3bd82529f9f 0x2bfc7e8c2a305b5 0x2ade0468ab69fa7))) (q (q (w 0x38a27eac08d14c5 0x1cbc53b4fd79bce 0x2d3e0b58b4e94ef 0x3a5a7ecc54f0e01) (w 0x3f6e3018e9784b2 0x17f23bac7750ff5 0x39ba3fdc51d0b0a 0x3f762fd85f70b62)) (q (w 0x16027efcba91732 0x5a40ea4fe182a6 0x13942644fe38216 0x9441a44fe58d6a) (w 0x209454c8bb69fcf 0x3fa603e82dc976f 0x7127f5cfbd0475 0x17ea7f6c399146a)))) (q (q (q (w 0x41439d4fef9cde 0x5c20a87b29fe3 0x116402584df016e 0x6fc2eb85d90e1e) (w 0x208c0cc81970382 0x1e6c3b2874d144a 0x5542cd83970f42 0x28a41ed404b8772)) (q (w 0x9457440b7891e 0xccc19c814b028e 0x123e2338b9888b3 0x1b0a26fc58d1a91) (w 0x1dec39f44d589aa 0x3fce073833e8d87 0x39ba7fac5c50af9 0x3fde2fb85f90a8e))) (q (q (w 0x1ca27fcc2bd0799 0x1e6c58b4ffb8d8a 0x1d3c58b4ffd8f4e 0x3fc7f84fff8fda) (w 0x400659b85fa9fe3 0x17e42fd85b5166d 0x401650683d4a007 0x135635084d50d49)) (q (w 0x1ddc408c811045a 0x33ba803c73f0e8e 0x36418850098c06 0x20463f98810a017) (w 0x1b2e30186cb1f99 0x2d6a7e6c85d1139 0x16842fc85f7091e 0x162c0b28bb6891f))))) (q (q (q (q (w 0x403e3018e28a01b 0x29360b28a4d2019 0x403615d82c70cbd 0x404603e828f154d) (w 0x370c1aa8eb51ce5 0xccc3934e7384c6 0x3ad473a5013866e 0x2fae1448bea9ceb)) (q (w 0x31e280ac0410299 0x1b2a80bc6030602 0xccc1aa46cb8cde 0x95475b5019865a) (w 0x407659b85f6a037 0x40327fbc21d1fed 0x1a1c4a0501f80ce 0x1a144c55021932a))) (q (q (w 0xda41eb468593de 0x27be341891c9317 0x408e48786871235 0xf42812c36910ed) (w 0xf0c2ad50278586 0x12244a05029877e 0x40b625386a2a057 0x3242817c0831281)) (q (w 0x1f450c4c91853e 0x40ce52e8f8ea063 0x1c005822f06b9 0x1eb281acf21001a) (w 0x148c8154d5d9aba 0x222a815c5d70bb2 0x40e644490378cfe 0x21d61d488750759)))) (q (q (q (w 0x6000876102cd 0x59e16582c10755 0xb723b0c9a90381 0x40ee170807d04a2) (w 0xf6a81ec67f12bd 0x41061b2903f85ce 0x2f160838bc517bd 0x1cf63d381070e79)) (q (w 0x250c821c6831339 0x411e2c5870ea08b 0x197a824c60308c1 0xef443e46738ce6) (w 0x4136341888aa097 0x35c6c0504f90fa 0xeac6d883aca0a3 0x11dc2ed4db18542))) (q (q (w 0x3cb61508f2ca0a7 0x1aae35586ad09f1 0x24ec82ac67f1279 0x21c42e68880a0af) (w 0x14842428b96a0b3 0x1d247f3505b87f6 0x4176341896c9fcf 0x212a7f3cfe70ed9)) (q (w 0x40ae81585d70a46 0x344282ac68720a9 0x344282fc88f1dc6 0x417c2cd899f1dc2) (w 0x10b4022502ba056 0x20f42438846a0bf 0x127400550619c92 0x2fdc3448974893b))))))) (q (q (q (q (q (q (w 0x184c1f78615126e 0x2dce0ab8b7292eb 0x1552831c63f0c65 0x1c0437f84e90852) (w 0x419e17782daa0cb 0x2f5442a50698526 0x2c8c42c4bd595e2 0x3f44284af195e2)) (q (w 0x20fa591c4f710ba 0x95416e506b8912 0x1a1c3f7506d85e2 0x9545f082dca0df) (w 0x3dd60058f74a0e3 0x41ce36983830e01 0x1cbc69b50758e5e 0x41e6402902ca0ef))) (q (q (w 0x62283dc6c516c9 0x247a83ec00d0016 0xf044b3507f953a 0xfe46805081878a) (w 0xdf41bc90349a03 0x16345b9508386ae 0x260655a898096e7 0x197a55aca5719f9)) (q (w 0x8bc1aa50858882 0x4226003800b210f 0xfcc1fa85bf14a5 0x13cc077508b8e5e) (w 0x13cc559508d8192 0x222c1de899ca11f 0x424e0318188a123 0x4256445815712bd)))) (q (q (q (w 0x425e4148f750759 0x42667ba907d0759 0x1d142cc85950f75 0x166679090828b2b) (w 0x426e58b88071bb1 0x31f6291836918f9 0x4276498815d10f9 0x1b9284fc25d1d6d)) (q (w 0x3ada850c6110c1a 0x115c15b4f299e52 0x332215bc70b0e1e 0x2f6c3e944578536) (w 0x428e14c83aa97b7 0x622852c075036d 0x1972853c003000a 0x3d9a0b3c1670536))) (q (q (w 0x42627b3c00b1e42 0xafc0d850999052 0x428a854c3c30756 0x37c11f50ab8786) (w 0x1c00688e2a15b 0xf041e2909691c7 0x42be1988828a12f 0x42c600180050321)) (q (w 0x1c02859c0770365 0xf2c85250b58da2 0x11c46c98ea0a14b 0x27a606a89e8a16f) (w 0x51a85cc0e90365 0x19d439550bb81ce 0x19d61e5872f0b76 0x22fa844c8292111))))) (q (q (q (q (w 0x421a85ec17702e6 0xdf47ab50878466 0xdf466c4f578b32 0x420e185908299b3) (w 0x3c5e1bc83011e2d 0x13fa85fc0710159 0x180c7ac479d8f3a 0x43062ff8e349eb3)) (q (w 0x197a861cf470e01 0xa6c33890c5888a 0x18ba863c5cb0cea 0x6da864c28904f6) (w 0x173449850b7a16e 0x44445f50cb9136 0x8041048830a19b 0x420e66f9082a19f))) (q (q (w 0x43461b485230dd5 0x434e1e183bf1145 0x199e49d86671279 0x435643e83bf1ef1) (w 0x2502812d025111d 0x3c1a86bc8e106d2 0x5422adc55b06d2 0x343ef50d981d2)) (q (w 0x1d4a86dc00b000e 0x52a3a9c3cb0792 0x1ee22a4c54901d2 0x43760058007001a) (w 0x1a9286fc20110f9 0x274a870c2f7094e 0x274e467897b1256 0x438e1e782c90365)))) (q (q (q (w 0x281a523ca471015 0x281e35786b101b2 0x402e357900b0d61 0x43961d386a90e4d) (w 0x52a873c2cb0cb9 0x127c2c050e98a3a 0x43b61f58d4aa1d7 0x1caa71ac2511c69)) (q (w 0x7a443d50ef8ada 0x43ce15d8f74a1e3 0x43d6414800d1fc9 0x43de0f481f31061) (w 0x3f9287cc02f0291 0x173c87a50fb9052 0xcec35850fd8b9a 0x262487e50ff865a))) (q (q (w 0x42642e58740a1fb 0x42260069088a203 0x369687b8da51065 0x3dd287bc1e9174d) (w 0x3ba64c48d911dd2 0x8f2881c1e51105 0x1b3473051058882 0x622883c72f0492)) (q (w 0x1ca2884c3a914fe 0x81c48e510ba0ca 0x2162887c869221b 0x2142888c1f503de) (w 0x43ea889c1f5040e 0x231287dc00d1312 0x4456006800b000e 0x250286ec97d21b9)))))) (q (q (q (q (q (w 0x4452298c85b0a62 0xdec699495992b2 0x445e1fc8632a22b 0x24ba421c84311c5) (w 0x166c4a148e39eee 0x166c4454f7790fa 0x121c4d85119933a 0x174c2eb85d90a62)) (q (w 0x21a40fd888aa237 0x3ade80c8eb683f7 0x44760e087d71d15 0x2d4288fc8291525) (w 0x91479451218052 0x24340b289649e53 0x44961f8855ca247 0x449e09081290469))) (q (q (w 0x18b284fc245213d 0x1c79151298c2a 0x34f47304f238016 0x146c20e855c9a7b) (w 0x1b1473c512b8a2a 0x393672688fa9cf3 0x1426018850916b9 0x22025bec10d16f9)) (q (w 0x18ba896cba71366 0x221486d512f850a 0x10ec61d8c94a1b7 0x14944a8513187e2) (w 0x167c4a7513390d2 0x213c292887e8b3f 0x22c0c081daa26b 0x19dc2338fb6a26f)))) (q (q (q (w 0x48c04746778cf2 0x44e60be8d2e8cf3 0x2ac0578427008d 0x3c4e1668f12a277) (w 0x4232237c2cd08dd 0x1ccc7bf508d867a 0x7360e68f349eff 0x3fea6e9c1151ba5)) (q (w 0x1ccc53d4f358e66 0x3f561778fd494f7 0x2c8a53bc20b14ed 0x5d48554b238682) (w 0x1d4e1e387529ff7 0x3f6250dc5c91435 0x82c7f14fd98e6e 0x127630c849c9fc7))) (q (q (w 0x44da5a7c20d169d 0x146fa50ab8b9a 0x116612284589beb 0x3332863cffb218d) (w 0x183c6254ccd87de 0x183e30787749897 0x1b2a3bac7372005 0x85c7ef46cb8c32)) (q (w 0x12e0f4804a9fbf 0x123a7c0c2431f01 0x180c357448f8b8a 0x73606781cca007) (w 0x33324fdc5c913f5 0x1ccc73c4ccd8846 0x2dce0f48b729cf3 0x123a3bec2010ef9))))) (q (q (q (q (w 0x474118448f8e6a 0xfc422351378246 0x111e56584cb09c6 0xf7c4968d27124d) (w 0x25447928b4087bf 0x345a493c8691336 0x3dd2496cc59005a 0x5746b842c18582)) (q (w 0x345e3a7839698b3 0x2e9a89ec5a116c9 0x304c2ac513f81f6 0x15665aa84990bf6) (w 0x2142609c1eb1061 0x78c4454bad975a 0x78c60951419152 0x8bc7144c13975a))) (q (q (w 0x450e003800b001a 0x44f452951459312 0x2a1a89ec61907ea 0xc24119514784aa) (w 0x23e429188fca293 0x2634344893c91f3 0x149c432514b9346 0x344096494d929a)) (q (w 0x22a489f888aa29b 0x1a244a1514f90d2 0x210488188a0a2a3 0x3ae40a84da59b4a) (w 0x453c48351038bf6 0x4504434514f92a2 0x454e2c5895aa283 0x28b41cb8bcd1a91)))) (q (q (q (w 0x91480d4bcd8f36 0x45560aa8396a037 0x2cc45a551578772 0x3bfa5a5c4931cde) (w 0x45444c84eff8b22 0x21c40fb88329323 0xb625d6cc13175a 0x148c4b34c139d02)) (q (w 0x25b23a0c7411e0e 0x259e4cd89510a46 0x227a47cc8f91215 0x3b2a740cf871efa) (w 0x4546738812d019e 0x3d4a8acc2931ee9 0x2347e84f53861a 0x45761188f02a2b7))) (q (q (w 0x457e16d82bf2275 0x444e88891131131 0x3942102c2051075 0x34ba710ce210412) (w 0x46c5415161841a 0x2eee0498bbaa2c7 0x28762c58a1d208d 0x45961ae80d9195d)) (q (w 0x459e1d583c51ecd 0x88a8b4c58d0f9d 0x391c650516b8126 0x61c031907d04aa) (w 0x3cbc1d683c1078a 0x3d9a723c30b053e 0x8c27b3d1670532 0x41f61d583a90612)))))))) (q (q (q (q (q (q (q (w 0x459e0bd816d0fbd 0x51a102c20510b1 0x22628b6c0df042e 0x14547df50f1a1e2) (w 0x2a0a8b7c51d0a46 0x3f02510c17d1442 0x4846674fc18546 0x214e8b18852a2e3)) (q (w 0xeb28b1c2170361 0x1a4a8b9c2a10612 0x1fb43f287af136e 0x1a5434889b88d27) (w 0x3cca348c6930bb6 0x214c843823d0482 0x8040fa88708d27 0x7d444d4853a1e2))) (q (q (w 0x16b42be49b9921e 0x24640fa88a49e67 0x43c61e3907c9233 0x2ba60a58ae9028d) (w 0x45d645c81f50f69 0x27f28bbc32f0371 0xc346705179812a 0x5ec0bf87ea99c3)) (q (w 0x45f61058ef8a2f7 0x13341f684e10815 0xdd481f440b964a 0x240c34488f686eb) (w 0x45fe7a88fd2a07f 0x1a2442d51818546 0x461622f8444a307 0x2b526aacd5520f9)))) (q (q (q (w 0x3645f14ad58d72 0x36161988d8497c7 0x41f620e84210299 0x28828c3c2e11881) (w 0x1ad2510c4f70302 0x43128c4c0d501ae 0x81c41750c5852e 0x3a2c44d518b8412)) (q (w 0x8043ef518d914e 0x464646885bca31f 0x433c43d81ff1075 0x263c3448940a19f) (w 0xf5c4eb8396931f 0x216a4ebc7ad0f42 0xa048ac519383da 0x24b28acc2dd05be))) (q (q (w 0x19bc60a492d800a 0x7f43ef4c1587d6 0x465e333870ca32b 0x1ad28ccc29f0759) (w 0x5228cdc30d0986 0x5f4689519d89ce 0xd74089838e9a27 0x8f41178233210e)) (q (w 0x333424c519f8482 0x36ee0908dbaa343 0x2c3a68dd1291a35 0x2fac84f51298982) (w 0x427e1af8f6097d7 0x201e58b88070d49 0x20ba7e6cb231f99 0x49404751a383fa))))) (q (q (q (q (w 0x2cc425f8bfc811f 0x2ff62998a5318a6 0x216a8d2c1151775 0x80c41851a78a4e) (w 0x47c68451a983f2 0x468e8d1884e9a13 0x46ae423820310d1 0x3bd28aec23f22b9)) (q (w 0x27c28d6c22f047a 0x1ae456649f1898a 0x8d48ae4acd877a 0x31fe0c08c7ea2bb) (w 0x28fa8d7c2c500f5 0x1a0c4834a3f9baa 0x17da8d8c8f71bab 0x5fc3dc51b38426))) (q (q (w 0x20b41ed51b582f6 0x46e657f81daa36f 0x5240a7833501dd 0x257681e895ca377) (w 0x34c281ec67f21b9 0x46a48d14d31876e 0x23dc3438904a347 0x46fe57888dea37b)) (q (w 0x264a837d06f117d 0x14628e0d0550d06 0x250a8e1c02d0052 0x20c28e2c9970d0e) (w 0x22228e3c1f103ce 0x5942b251c98d0e 0x47364d987d72397 0x24ca8e7c3b71ac1)))) (q (q (q (w 0x7d448d49b99372 0x4746343896b92d6 0x24cc48782091079 0x415e8e09056a3a7) (w 0x22024b5c96b114d 0x22628eac89f03ce 0x475e43d885903c6 0x244a8ecc1ed109d)) (q (w 0x1f541ed4dc79b8e 0x476e1b68dac8fab 0x180c23588d10b81 0x1f5c60145c1990a) (w 0x3e44d547d793e6 0x184c7734f9d9f3a 0xfac1f685bc9dcf 0x218410188408b7b))) (q (q (w 0x11ac8c8518ba316 0x30728c8cc850c06 0x1d428eec4890f2a 0x23446048c3b093e) (w 0x452c64286030cca 0x243c1db87518b0a 0x1a0c1db891ca3bf 0x1d4682b91df0ea2)) (q (w 0x477e4af86831261 0x185c6b347518ea2 0x321467885c12322 0x1d468a5875120ae) (w 0x2d1a413c0d1104d 0x173c6524b479a6e 0x29365198a4c994b 0x11b6232846d1b29)))))) (q (q (q (q (q (w 0x365637e86250d5d 0x47623a8c7512089 0x1ce439851d983ce 0x478e341899aa3c3) (w 0x257a62ecc5d114d 0x452a8f2c931090e 0x8742fd5191a322 0x7c441e51e7892a)) (q (w 0x2d8a8f4c90f1136 0x137c43e4b63880a 0x2b6a8f5c9331262 0x79c45051ed876a) (w 0x214e42989151106 0x14546db80d10d69 0x31768e58c5ca3df 0x3ed45048f990e4d))) (q (q (w 0x3c7c4c4835d0d52 0x3c5c08d8f7104c6 0x29440df4f178e5e 0x37c087814894a3) (w 0x321438b87309f33 0x26f45fc8750a3e3 0x47ce3a8905723e2 0x180c2358c750b7d)) (q (w 0x171c70551f5990a 0x452a8f9d1f323ef 0xfac67b51f1a3e2 0x1d448f8905699ef) (w 0x47e61b8873ea3e3 0x452a655c1291955 0x1d442e991fba3ea 0x47fe341895ea3fb)))) (q (q (q (w 0x1f8451691cb23bd 0x20a4197814d2236 0x389c216849f0a1a 0x26ec80186b104fe) (w 0x100c338871d1906 0x161464286031182 0x3b9c2dc83f70b9e 0x47cc8f891fd0b76)) (q (w 0x389e8a5875120ae 0x1c745038edb2015 0x452c64286031e2e 0xfdc8f991130082) (w 0x214c2dd85b91dce 0x47c42e385cf13ea 0xe4482b8e2703c2 0x1d4465485b98ea2))) (q (q (w 0x462c10289149c4f 0xed45e68ada840b 0x255448a88831f0e 0x209c50b4adb90a6) (w 0x282416c450d8a1a 0x375c19983cd0586 0x189c312851709c6 0x145a312c5c7140e)) (q (w 0x317448945179b2a 0x1ebc51683d723d6 0x41842ec87ed0fc2 0xebc1e682c308da) (w 0x127c27185bf1bae 0x33441c0821f0a2e 0x1bf42c28adb0c4a 0x14341af87330d8a))))) (q (q (q (q (w 0x171c429839114f6 0x1b1467b8b470b9e 0xb6210fc5c70e66 0x20a41e58a091a7a) (w 0x1ac4503834b0656 0x87c633863d0c0a 0x29ec5b58d370722 0x16e439986c50dfa)) (q (w 0x2d1a10fce270ea2 0x1ccc3628cf723ea 0x18f48a5446d8b8e 0x87c2368c670a1b) (w 0x1b1469b86fd1c4e 0x87e3a885b90e66 0xe5a236c71d0d65 0x14e451d45179f0e))) (q (q (w 0x189686f890e8b73 0x16e62f48a430b71 0x415a4f2c9e51239 0xe443a885b923f6) (w 0x3a548a545b9843e 0x1a0c4be455d8aba 0x290e4df8a07926e 0x87c27490570aba)) (q (w 0x1d442dc85bb0b6e 0x2b6e5ea83da8abb 0x319a5e6c487221d 0x415c2dc85bb1dce) (w 0x1d4410f855d0a7e 0x21440fc8870843f 0x250a2aed1d723b2 0x17048a545b9a096)))) (q (q (q (w 0x30cc44d45c1a0ae 0xa4c414475190fa 0x3ec47354c5d860a 0x34ae6488d2a99a3) (w 0x46f269ec5cf2349 0x31741d44e27843e 0xf0c86a4c5d8756 0x35de1328d769e2f)) (q (w 0x2d427d8c68712f1 0x8c2825c2670252 0x3cbc674806902e2 0x2b1e2e78ac6a1bf) (w 0x5c411a511b82da 0x27de20389f6a34b 0x418a8ebc3c31311 0x99431a506384b2))) (q (q (w 0x8c41d351d9880e 0x324469589f902e2 0x46960ba91a49a57 0xc2c7b2825d06a9) (w 0x5d40b888bea3d7 0x47ce82590dea3e3 0x39527fdcffb0015 0x27e41d651fd82da)) (q (w 0x480e14f8230a403 0x396486f81a3075a 0x87c8d852058616 0x47f453a9200843f) (w 0xebc70b51fd82da 0x399a900c3d705c2 0x32441d38bd90d5a 0x542903c2a11a56))))))) (q (q (q (q (q (q (w 0x48143568cd10086 0x34341d689891ec6 0xefc0d683c3182e 0x17bc8fe92070346) (w 0x1cc47738b3107ee 0x17042e385b10b6a 0x2a320d1d0570542 0x46420d6c46b08be)) (q (w 0x68e10f90570346 0x170627184ef1f5d 0x13bc6758b6b1ed1 0xa8c8934cd189c6) (w 0x30be39a8c2e9ed3 0x20ca8c8c1a323ea 0x452a8fac87103fa 0xf6a8fed0572322))) (q (q (w 0x18944995201a402 0x222c100896c8c4b 0x1c5c6429056a40b 0x481e8a581a30e62) (w 0x1c1498e7f21c9 0x47647a08641220e 0x1cbc3c68d2b04ca 0x1e346338685078e)) (q (w 0x87c1e392070e5e 0x3cda7a0c1a323fa 0x1eb44d38a250382 0x14742a08adb0f4e) (w 0x27d416f842f00fa 0x9e414282830936 0x54c182882905e2 0xeac1d3840505c2)))) (q (q (q (w 0xf1c1508d2b1c2e 0x3e5c3208ee88937 0x190620186031376 0x16147a090c70935) (w 0x1e3463385cf0b6e 0x87c1e392070e5e 0x27aa24dc1a323fa 0x408c64990c70c82)) (q (w 0x1cbc3c68c670936 0x87c8fe83c7240e 0x1954809449b8346 0x45ac0ef46419f2e) (w 0x32a424d4f3783b2 0x13a46684f418346 0x431e4c4911e99a3 0x141c35790630c09))) (q (q (w 0xf148808b6b0a02 0x13dc6688dd70782 0x422c2e786c50e66 0xb1c70b4cd18b8e) (w 0x42641e282931cba 0x33442a1907516d6 0x3d042e385cf2116 0x126c3628733043e)) (q (w 0x140450b4cd18346 0x197c880839d16d6 0x1c8c1e083c508be 0x1ccc27b8dd70b7e) (w 0x14062e785c70d8a 0x33dc28084e9168d 0x33bc3098f410b8e 0x1ccc10f8cd12322))))) (q (q (q (q (w 0x14060d1849b0d8a 0x16ec29a850d0df9 0xf1c3c68c670d8a 0x87c24d85010e66) (w 0x2abc44d449b8346 0x1a47974501921e 0x449c4ec472399d2 0x98c7238b510a22)) (q (w 0x171c67b908b0b9e 0x33a4391818899a3 0x18148cd8bbd07ca 0x68c39885cf19a2) (w 0x2a0a1f2c49b1c4e 0x181489384c32096 0x1c4c53f8bbd1f5e 0x437a5dec30b0e36))) (q (q (w 0x2ef41f283c71cb2 0x126c0d18e270616 0x1cc439a91fa87cb 0x28625dec3e50346) (w 0xf1466f4cd1875e 0xf1c8f9914a99bf 0x68c24d821f177a 0x17040d685be977b)) (q (w 0xe3a2dfc5c70936 0x2d44841825b0c82 0x437c79781291e62 0x16fc2dd83c71dce) (w 0xf9410f8bbd0e5e 0x262212dc49b0346 0x1c8c1e083c523d6 0x130c6fc904b046a)))) (q (q (q (w 0xd5a1f2c6c51f5e 0x337c7b28a7b0a0a 0xc2c7d783e50c0a 0x96c10f86c51bf2) (w 0x47d20d1c1a30936 0x2c7c4a0421fa38e 0x3bfc57d882084b7 0x359c78e8c9e87cb)) (q (w 0xe5c57d87a28937 0x11ec23989c68b7f 0x70423b85d88b83 0x1f7451687710fc2) (w 0x8c22e0c5c10ace 0x19061ae8e590242 0xd741af82f515b9 0xd5a391c2631b86))) (q (q (w 0x271e81a8f211c5e 0x271c12a8e3106b5 0x8cc01482de938f 0x3d2256ec30906a2) (w 0x3f3444a4afb8052 0x1b2487a485d90ba 0x295c27f4b1f96ca 0x2384703889a977b)) (q (w 0xac1344cdf925e 0x375e5188d4899df 0x1d422f2c5e50e01 0x24bc4a18931094e) (w 0x6fc4d98f888ea3 0xa8479386629bf3 0x24b6014892c9c4f 0x41ca723c0710365)))))) (q (q (q (q (q (w 0x168c24d4e598e66 0x3b9e19b83868937 0x3bfe4f989a9197d 0xd7c793c2e11ce5) (w 0x3d061ec83d71e63 0x3ac61bd8eb10e01 0xb647148297049d 0x37227a4c2ef1aee)) (q (w 0x2ae23b0c1550ec2 0x3c9c1ec4ab98242 0x3f3616681b89f13 0x36ea81ac1550381) (w 0x5e47954dbb8b96 0x41ce140901aa097 0x420e00180090259 0x137626e80b90f65))) (q (q (w 0x3cc09c80b9037d 0x5244d280b28173 0x6be0d780b28f67 0x5220d0c1a10159) (w 0x357a86fc5f7033e 0x1a0c49f4d5f82fe 0xb2c0dd50e59332 0x3bca87ac67d08de)) (q (w 0x5ac0d94ef38012 0x2e642fe510180e2 0xb0c8775107843a 0x43be3978671201a) (w 0x244a88fc7371891 0x33c1d6516b9a4a 0x34c56551918612 0x296c5a0519b830a)))) (q (q (q (w 0x2a52dcf3b0d72 0x471e14f8e45162a 0x22e28f5c2630c69 0xb6a8f9c125023e) (w 0x6142e851f59b66 0x324471351fb82f6 0x32462e285c91cce 0x13fa5f3c26717cd)) (q (w 0x1d2452a83491c6a 0xffc31989689c4f 0x5545e24e3587f2 0x129c2b451fd85ee) (w 0x48261998728a40f 0x1c02905c6d30e02 0x52a906c6d32026 0x1c782520fa11e))) (q (q (w 0x41c8e64f058016 0x484e7178cc8a423 0x48566ec8c551a91 0x233290bc2f7120d) (w 0x1c1a90cc15711a6 0x14204521b8706 0x46fe5ea91bea43b 0x487e10a8e6f0bf1)) (q (w 0x48862db821b0bed 0x3762911c2f70691 0x522751cea318aa 0x83c2fb522581de) (w 0x2422252278b6e 0x1a8c62a8564a453 0x1d1a351c2f502a6 0x16947b7474785c6))))) (q (q (q (q (w 0xfdc2d28d1298ab 0x23f441a88829a27 0x37e447d4f6f922a 0x48c657512da25a) (w 0x1174606522b800a 0x1ccc88a522d8cb6 0x3e40f68a4aa22b 0x48c67178700a45f)) (q (w 0x39d27cec1ed1f39 0x1022919c37f04aa 0x452c91ac6331aee 0xfb4144827b0502) (w 0xb7291bc5c71d5a 0x3ab4178828d014a 0x436443e428da46e 0x43660f681e710b6))) (q (q (w 0x24f414682591345 0x9fc73a90d6851b 0x48dc1468285121e 0x216c0718150a473) (w 0x1db44db86eb0a4e 0x22fc03e88e119fa 0x3ad416e8d771cea 0xa1448790d92472)) (q (w 0x18dc13f828b0c8a 0x178c2f39237051a 0xfb42e4889b125e 0x38e2e389411d5a) (w 0x23dc146c2a12401 0x29440c681650f4e 0x238486b81071f1e 0x94482b914b04c6)))) (q (q (q (w 0x2e1490e8cae8c8b 0x41c4708263154a 0x18b286cc92f01e2 0x277a90ecbf70836) (w 0x18ac20d8409005a 0x6d485490d4a46f 0x216c43e91f101d2 0x47a40f681e71cde)) (q (w 0x18cc132890f0c8a 0x17144988937246e 0x177c2e4889b125e 0x171c752921d0bce) (w 0x2b92854d14b20ae 0x94447090e105ee 0x2b9649f8633154a 0x32bc40290e111c1))) (q (q (w 0x13fc00280310f9a 0xfe4315841b0812 0x42a447b90d915ca 0x17fc301893f094e) (w 0x17144988ea5243a 0x171c2e4889b125e 0xe62572d14b20ae 0x1a7c405874f15f2)) (q (w 0x594253894304b6 0x23dc49f8c53051e 0x2a34639865f0bfe 0x1264233845d245a) (w 0x38c12c8e6f170a 0x24dc82b914b15ca 0x226c49785c51262 0x3dd2071c5c70b92)))))))))) (q (q (q (q (q (q (q (w 0x435c7c74ae5852e 0x2be6128826311c2 0x2382854c10d1ead 0x436612882631f1e) (w 0x1040a28d670bf9 0x2d920a2c0750166 0x171464285af0e3a 0x21f291bc6030b8e)) (q (w 0xebc1e3890f1936 0x48e686b890e9937 0x311291dc1ed121d 0x9640054c458a4e) (w 0x19c7a78b1321fe 0x180c6ad8d911922 0xe9a648c2a10b8a 0x250c4d682f5078e))) (q (q (w 0x1f4c3cc836d14b6 0x70a7a7c0fb1e76 0x2384553807d2476 0x1dc4612887d1e9e) (w 0x309607d8f3b0fa6 0xbc479691f11e55 0x2627a7c2a1126e 0xebc1af8c931e86)) (q (w 0x3d3c8f48a190a02 0xb8403e889b121e 0xe9a649c2a105b2 0x1a9464d8f4f85ea) (w 0x2a6440287a70ea2 0x55c0e2876b134e 0x129c44d8c9310fa 0xb8403e8931125e)))) (q (q (q (w 0x1a92649c2a105b2 0xbd48f4890f236e 0x370c1ae82ef06be 0xb8464980f11eae) (w 0x98c7eb82d90bfe 0x129c1508937154e 0x26b2649c931125e 0x1a9440587992472)) (q (w 0x96a7abc8e1094e 0x20143d3869f1936 0x54c0e2876b134e 0x3d5c17a8dcf074e) (w 0x1f47eb82e10bfe 0x24fc25389df05b2 0x24bc47081070542 0x79c78b887c9937))) (q (q (w 0xa8470b890f0c8a 0x3c5e8a5825920ae 0x191648781e70c89 0x452c12c8b1321aa) (w 0x21f278bcf1705a6 0x3c5c1d591f10c8a 0x216c6498c9b04ca 0xa84648893f184a)) (q (w 0x24bc2e28931126e 0x171c4a085c91136 0x1fea322d14b20ae 0x6fc69291cb03c2) (w 0x5943a687d10fb6 0x3f5c16f4c25894e 0x1a94128828f0bfe 0x1e8440483490736))))) (q (q (q (q (w 0x129c17b8c250f2e 0x171449881650e5e 0x226c2e3892f020e 0x3f5c74c4c938b92) (w 0x2be44874c9b9dea 0x172444d85c7125e 0x13ec3fd91ca95f3 0xe6c1478d908ff7)) (q (w 0x1ad46db82f50012 0x6fc0f087fb093e 0x1d343e887db1466 0x326c57c87970f26) (w 0x41c649893f0c06 0x171c497872f11c2 0x5948a5905701c6 0x172444d864511ee))) (q (q (w 0x3de23fdc5c51262 0x32ec80c86551c62 0x161421887290e4a 0x1c960b291cb0ad2) (w 0x2a9c1be837915c9 0x714622807d10b6 0x1f743ec877114aa 0x96c17a8f550e4a)) (q (w 0x202434f86a50d6e 0x250449b872f184a 0x98c2e4889b02ca 0x180c49f84a70bfe) (w 0x171449885c7125e 0x3d2404c8e3e8e4b 0x14004837d1052 0xd74657885b0656)))) (q (q (q (w 0x1c9407880fb1b86 0x1fec1318c9b0c06 0x415c8a5864511ee 0x171c497893701c6) (w 0xa42071c5c91136 0x16422784390f0a 0xe5c8e58569055a 0x20243a787db0736)) (q (w 0xa460b286a51016 0x420c16f8afb0131 0x3d941c082971e92 0xab6127835d1eaa) (w 0xbd415682f711c1 0x17fc127864b0522 0x24bc49f84a71136 0x48b49058ac2855b))) (q (q (w 0x238464985df0bc6 0xaec5768caf1eea 0xb7400180050062 0x3f5c31a8e2905be) (w 0x172439782ad1d2e 0x17140718931126e 0xab62e3893f11ee 0x104422786530179)) (q (w 0xe6c870805109ae 0x380427f91cb0ad2 0x1f6c5198805038a 0x1e5c3c9874d0fa2) (w 0x238408382f70692 0x24d4156825104c6 0x172444d88f702ca 0x171c497893f094e)))))) (q (q (q (q (q (w 0x24f44d185c51262 0x415c301914a817b 0x104679a8942855b 0x113e1eb8cbf075e) (w 0x2ddc470838110b5 0x16dc43e44d797be 0x32fc22783b51286 0x135c4d387a707ae)) (q (w 0x39fc54a44d786be 0x415c8a58251052e 0x19163b687491f1e 0x415c329c29720cd) (w 0x19140e2807d0e4b 0x216c1c088e1020e 0x243c26b91e903da 0x59407185c7125e))) (q (q (w 0x24c42e4889b11ee 0x191605e835f0b8a 0x216c48781ed09ad 0x171c49786451f5a) (w 0x226c47b816501c6 0x2f42e289310b92 0x180c1db919689af 0x3dfc65b86b71286)) (q (w 0x2382322c7050dfe 0x2d941b386271e02 0x1c042ee8545089e 0x191431f8f790d92) (w 0x269c41287a71346 0x1cbc0f68b770ed6 0x38c2e3892f127a 0x172444d88f702ca)))) (q (q (q (w 0x135c05e85c51262 0x34844d1444f921e 0x3f642a786c91ef2 0x24f4397844f10b6) (w 0x113e26b80bd01c6 0x3e22322c9a31279 0x2ddc47089a70f4e 0x199a3c2c1ed1f3a)) (q (w 0x415a3fdc665152a 0x42da572c28f2092 0xafc43e845d0432 0x16142c88c73057a) (w 0x1c3c33286670ff6 0xe643cd88230e1a 0xedc3c2885b15ca 0x1b14363894307ee))) (q (q (w 0x171c49789370d6e 0x172444d88f702ca 0x135c05e85c51262 0x191431e844f121e) (w 0xedc208444f81c6 0x177442d8785075e 0x191422787011fb2 0x38c2e3892f0e5e)) (q (w 0x172444d88f702ca 0x135c05e85c51262 0x1e144d14411921e 0x153c4a1885b076e) (w 0x243c20887051efe 0x23dc0b280bd09ae 0x1714498893d0e5e 0x172444d85c7125e))))) (q (q (q (q (w 0x7b45bb40bd81c6 0x349407d885a8823 0x36a2227c51d0a9e 0x18b431985ff04a2) (w 0x17fc31744d78e5e 0x20147c7869f04a2 0x13fc3e987cd0f32 0x1adc08384d707f2)) (q (w 0x153c1c086fd11c2 0xd7c2e4889b0e5e 0x171c497893f094e 0x415a26bc5c51262) (w 0xfb47bc86dd1c82 0x199e19b8bf72192 0x1f4427f90d9222d 0x1a7c40588090f32))) (q (q (w 0xd7c35b86670bfe 0x1042333c92f127e 0xbd44878d5702a6 0x1dc440286a50f0b) (w 0x1f4c3e685ff049e 0x199c37e844f196e 0x129c26b885b01f6 0x1714498872f127e)) (q (w 0x172444d85c7125e 0x135e32280bd01c6 0x415a333cbf520ad 0x2b9632287fb8c06) (w 0x24dc576cc9120ad 0x135e32284d7017a 0x2be62538c43089d 0x17fc57c8667127d)))) (q (q (q (w 0x1bfc2a58cb70d6e 0x1cbc32284d70e0a 0x171c49785c51262 0x135e07185c91136) (w 0x341a322c63f1345 0x199e2e385c50a8a 0xa8460b8afd1b21 0x199c53d80bd0b8a)) (q (w 0x415c07184d715ca 0x177469c8b368ccf 0x3de2572c72f0e02 0x390457286d30c8a) (w 0xa8432e4645926e 0x305e05e905715f3 0x2f482b82a108c1 0x111457e8166984b))) (q (q (w 0x305c6128c9d0cfa 0x135c2e290570c8a 0x59e49e80e3017a 0x3ec3b887851d79) (w 0x1474227885b0fa6 0x226c39787011fb2 0x24c405e80e30b92 0x24bc333893f0b8a)) (q (w 0x59c2ff90570b8e 0x3fec5e7900c889f 0x2e7c16c86dd1ef2 0x20243ed87510542) (w 0x172422786b70d3e 0x24fc25380bd126e 0x171449885c7125e 0x38c31f85ff20ae))))))) (q (q (q (q (w 0x135c33386070c4e 0x33147bc444f82ce 0x113c5728a3b0da6 0x59c303863d0c7e) (w 0x24dc397866720ae 0x59e26b80bd01c6 0x21f2227c2a11c5d 0xb84280464583ce)) (q (w 0x1f416c80fb03da 0x2a9c131890f10b6 0x14061af889b0702 0x243c21881e72431) (w 0x33241e18ac110fa 0x24fc253850111c2 0x3de414d914b1922 0x17144988937089e))) (q (q (w 0x172444d85c7125e 0x38c0b38289017a 0x1c1205ed05709ae 0x1cbc31e8c830696) (w 0x59e14b90e681c7 0x1c12227c15719c5 0x42ca26bc35b19ba 0x1a0c05e45b58b6a)) (q (w 0x1e162c585d68ccf 0x6ca572c9b50381 0x13c40774bcf81be 0xfb4211922489e3) (w 0x1bf47738704982f 0x35c2ba84c8984b 0x43fc1d486b509ca 0xb1c7844c43860a)))) (q (q (q (w 0x44bc6ce4c938596 0x33bc16c4c9d84b2 0x36418a4cbb85b6 0x28ec2a691e699bb) (w 0x39749094ce39fee 0x176a677c2bb058e 0x10ec5464d07890e 0x16342b34d398cde)) (q (w 0x3a663698e609b53 0x9d43fb4ee78492 0x1c1e65c870684eb 0x13223fbc1790b01) (w 0x15c6271857101ae 0x3c061d382a10c09 0x3bcc620817b0131 0xefc7084f1785b6))) (q (w 0x1b8c6ec4f578786 0x1e640838e011ec2 0x1f641c68a550fba 0x279c48946e3894e) (w 0x147c29087ba93cf 0x1f13 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,1324114368224616471),(15,1282437145588709876344517400990511179273355296),(37,2535548817783202240660741470543901),(43,277328793864097631546246447120),(68,193138594659002634868287946758),(71,8191322730618527293575),(91,279803768724115271212572344337),(92,708186330525489717430808944659),(94,15101321294),(98,916177787583101432530488442964),(113,616563963369134864528970277043),(123,1012654900665982928595003260938),(149,6715326496793754263686),(155,58654213782778251633642296189116481565),(162,348487031288978056486155110395090308374673),(179,129207784415405),(197,981886983952629915),(198,3383607),(207,121508115734677),(208,547232367410423296172934414472),(209,133605495619799),(214,129207449002171),(215,547232368480420023590592848008),(230,85222285762590),(253,702645112270495777),(258,123155504037921),(271,711654512695713825),(274,80273610948643),(277,282280554095039643588122443794),(278,194620672491619),(279,91819019944070),(280,94018043199622),(281,98416089710726),(282,124804368777350),(285,14905419600110310195234),(286,92918531571846),(287,95117554827398),(288,99515601338502),(295,16242262243),(297,1751956332824813574),(299,96768365830279),(301,1135043461780512846),(308,1035927981128999046),(314,2271889873848535090615370587144226),(326,11806974655895244832800),(328,2332739577330310856690096788619295),(339,1053944578930204810),(342,1990883),(345,212523165492200682788326650029407069528578917757329434),(347,517249969260297448407461202620828797698114),(352,1067478468093370536),(380,36272091640008663909163026),(381,2312442300355490579888528234397714),(392,837769598330101906),(393,1089973376620331187),(394,1089971177462849682),(395,1089973376486105234),(396,1089973376620322962),(401,114859759342597481028821024),(425,828762947891413043),(433,123617129618052973334986786),(442,11806461178465904492561),(453,136351858475160),(454,3449203),(477,8671010157771130781831),(495,12618662935181008764995),(498,37783396492986988307562525),(500,14794739153262386675778),(512,921139219441970303187357958226),(517,599232500440088165882096926854),(520,10551929459065653248025),(540,12175328513094859710474),(547,599233709365912283561411625098),(551,10551947467966604615705),(555,73148682903179255057121453),(556,57128423450335020332531856),(560,129207784546474),(566,9335147006313444819122),(567,16913375373),(581,1008885488952279121),(583,626472622208469602208008372377),(589,599232802892935527474352808093),(590,1103484724587069579),(598,8523395679382683443335),(599,12470512451469814947858),(600,12470512453668838203410),(618,921139219441970303187357696050),(619,633900564306638841349722792102),(621,6715331001493094449206),(622,16617236399593237087901235419493253126),(623,12765583798204147130397),(626,133605831123122),(630,455616342022563348727372857480),(632,995394484165582994),(636,77380440032896890051510454),(640,616563961856321681208038318158),(642,119861331779735),(644,14564253847),(646,16712016073),(651,94906506713487256108621874),(664,1116976276981882958),(666,1121521666105204940),(676,75263491412736369298186390),(681,5030592243528309458705257524805780),(683,1117015867454570648),(684,5192910944804581848718746571702416),(685,74960116241692341310070841),(686,86871888822305),(696,121510397894811),(701,8302021236950171861131),(713,123315045737123898500644930),(714,16617317571321613030285861654378921990),(716,68915671624570731414888598),(719,8634085150470546735193),(722,1139536064883155144),(723,1026942225773822109),(724,9335110969269954388122),(730,68009641239055374371422353),(732,1134992873239355453),(734,1135030266232520905),(735,309521584070553912365539541018),(736,29319845736435318991872026),(754,77380440032886993641210017),(757,68010157995616555272192150),(768,999917329071677587),(770,15705358563),(771,16242229475),(772,1090000867430719627),(775,277331515939561726010775109666),(786,123155771932705),(788,128106460790951),(796,13282160193960348811304),(797,13282196222757367775272),(800,7932924208294927843466),(802,702604427185627167),(803,128108541313192),(804,136355079848104),(809,129204227285134),(819,15101321329),(820,2535581007851665260734022372622370),(821,940939013525403965817992208413),(822,13429734148749316948012),(825,1058458625931321514),(826,1139533315029967005),(827,9298226494914899878030),(828,8191178615430451437703),(829,130307833036972),(830,138554371571884),(834,1917158),(840,36574175444400737622622240),(841,9150553435094935224454),(849,54105149440898290397438034),(853,77380440028388890766655667),(863,13724918087124272185396),(864,2515308503280075497729613917339700),(865,10884029392041627942946),(869,76473598089726430331855014),(876,1135043461982863540),(877,1117027414004367540),(878,1135041812513849524),(879,1135043461982617780),(881,859166961513258265664530341919),(899,633900564749441779856305488025),(912,134706416558269),(913,571983612040409045366091284506),(914,11611021454),(925,14351864145614343323654),(926,11843201539279130345503),(927,14315123789751604543522),(928,74961665921321318558793817),(929,14942159955973048975366),(930,15089733908562725388294),(931,1012665177679242374300435759121),(932,3449143),(933,3481969),(934,3514655),(935,3547451),(936,856730677555863145197710762062),(937,1139514620849135674),(938,3547409),(940,1013428126947156118),(941,3318037),(942,3514649),(943,3547417),(944,160950038533970314825782403086),(945,3416349),(946,3514653),(947,9482639882013656686742),(948,309517654212945806846964482062),(951,9445854496201354182809),(952,3547423),(953,12618009843415447429145),(954,75264044999740253589995677),(955,3187043),(956,14315123807345938333762),(957,3186983),(958,4612122915974116999197),(959,14647165200672710262850),(961,262473513392650549699564290058),(962,12987070831177367224352),(964,846779544618852499),(965,9445746397715736731805),(966,140754468774076),(967,77380439947296056504737945),(968,2892087),(970,1292586425543950368),(972,3547447),(973,3383611),(974,1418681716881014806),(977,14020088512500852293692),(978,80273610948675),(983,3547457),(984,14942313105852063088706),(985,37887480728195765903539943364824760456),(986,711649014735487006),(987,76171477310752275358351477),(988,80273610948720),(989,15052993570294320398402),(990,1121530463204868153),(991,3187019),(992,896308694488260742),(993,3383631),(995,3187027),(997,3383639),(999,284755528881373903497283764246),(1000,3514711),(1002,1562784808583954464),(1003,27808651491856696322809870),(1005,3514715),(1007,702641815480746012),(1012,37782916796576829731733536),(1013,1116972981198831736),(1015,1053922586415644778),(1019,8117553796212875288733),(1021,16309346531),(1023,26296350451642499535708185),(1024,3579064710499651502097),(1025,1860111448459337810),(1026,3416435),(1027,284755830743754298146871984154),(1032,8276139231400080858977336694308914),(1033,3579060201952221806617),(1035,36574286124867380446691360),(1036,3383667),(1039,69823509818040105039192202),(1040,11585118278274758623261),(1042,3416445),(1043,102266997989527),(1044,1026919683100868776),(1046,3039553),(1050,11806208973589243494429),(1057,810742502202146832),(1065,123155906789409),(1070,963870386419859479),(1082,9298001285247925452954),(1091,8486340030308973068315),(1097,27808651527870649867649038),(1105,810742502202261534),(1113,819735405792378934),(1115,837749804301860922),(1116,80273610948672),(1117,4464634531228745654297),(1119,80273610948686),(1120,1294366),(1122,981864992377716826),(1124,1008886590141939808),(1126,86441553801710807428620317),(1128,133605831188693),(1129,1292583126337929242),(1131,1022417731398590602),(1133,1134987379708313724),(1137,122601586999374),(1141,1094478076094660755),(1148,9150593984536695742522),(1164,1035914782559707169),(1171,931007081019916737689854804024),(1174,8929224050653896237191),(1190,8486466127797655748697),(1196,981883686357368922),(1198,15705260122),(1203,1117015867252408409),(1205,1053965468711075873),(1207,846824135148410040490903928854),(1210,1876182),(1212,1053941280395296874),(1216,15369650290),(1220,124806650757288),(1221,11806461178467179749408),(1223,16644882552),(1224,16913318012),(1232,2031736),(1233,1884273),(1234,125359158403281),(1235,3383583),(1236,2629919),(1237,1445673074652561430),(1238,11437373169657520209951),(1239,19647258394216945615585302),(1240,1117015863091658841),(1241,10551947470165694996502),(1242,1292568830941724704),(1243,3449209),(1244,123155906150433),(1245,1094503917638443206),(1246,15436873824),(1247,1026940026482163865),(1248,26599578134303431016497166),(1249,36574286124865180886564896),(1250,12986944725439260139551),(1251,8412557571358731878550),(1252,4464580488031405129753),(1253,13872496542762008059929),(1254,309517654212968340240143351840),(1255,2892091),(1256,103366643728523),(1257,33853022344527157685223464),(1258,100617260703894),(1259,1059731987518848873676346228762),(1260,9150625517433353994438),(1261,1026940026280878283),(1262,309521584070549424160954171448),(1263,129205166981262),(1264,101167351931015),(1265,981870488190722141),(1266,85769423659067),(1267,96722109052197495193927712),(1268,828762947153240211),(1269,1884224),(1270,8523395679932774555783),(1271,647232),(1272,9482720949557137760403),(1273,10551947470165694996494),(1274,123155906691105),(1275,127558852731015),(1276,1094477525801844870),(1277,123705729663121),(1278,968374535870169230),(1279,11437526296992653131814),(1280,11806479192865622130736),(1281,109962371203209),(1282,129758144102539),(1283,229),(1284,1153060609203740843),(1285,2629947),(1286,1445688469694595114),(1287,309514328670813196232205615135),(1288,995363693812990016),(1289,77379665184064755872301210),(1290,127558852821175),(1291,1139547611231568050),(1292,19647258394216945615552526),(1293,9445746390018148262041),(1294,37783211944481459865616416),(1295,8191322730618527367321),(1296,8080642278820653785222),(1297,13688047119174080364604),(1298,3514721),(1299,1445708812606111776),(1300,1445708812874547232),(1301,3121473),(1302,3383643),(1303,29319845736440270149992480),(1304,2842939),(1305,3416379),(1306,2580767),(1307,37783211917454912755327005),(1308,29319845686888028388589600),(1309,1139536065151606984),(1310,127005875372202),(1311,601708682971479263127449272524),(1312,29319845722916825407553568),(1313,119311441690777),(1314,36574286084320138514333728),(1315,1670871199909281824),(1316,2629943),(1317,19647073926779507122053142),(1318,1032515439619671655611281924127),(1319,2810167),(1320,16926990787607296603275286),(1321,140754468774108),(1322,3449175),(1323,2810143),(1324,26599578080272879938953242),(1325,309521584070549423609117614102),(1326,2547999),(1327,1292563332980850710),(1328,7896026205551691227270),(1329,96768634241163),(1330,127005875388566),(1331,8191304716220017885331),(1332,9150593984536427307062),(1333,2892119),(1334,1117015865104793657),(1335,64),(1336,6936818046562217599110),(1337,8191345281051921670291),(1338,999887088878043275),(1339,1157512525945970835),(1340,8191196629828960985235),(1341,1139547611231617208),(1342,133606032556210),(1343,103366643826827),(1344,8264983612170240573536),(1345,824241204979908742),(1346,842260551895662682),(1347,129205167063206),(1348,999886538786652299),(1349,999901932284985483),(1350,129758144315579),(1351,2580791),(1352,18136064257745605194104854),(1353,1139547611231699122),(1354,1094504467595583658),(1355,986406526632845459),(1356,3416411),(1357,1094503917571162290),(1358,12765664863547799822362),(1359,9445872513350522175704),(1360,26599578080260235488075790),(1361,15704768542),(1362,127558852591799),(1363,127005875323022),(1364,15436333086),(1365,1134992872366907451),(1366,8929061886975671803965),(1367,19647110820264355939139598),(1368,15435685952),(1369,116560246309013),(1370,12654858277971051143182),(1371,102816149545099),(1372,8191327264458348617875),(1373,9482639885309574332558),(1374,140754200338616),(1375,1135030266030686301),(1376,129206173802669),(1377,138554371612844),(1378,8191070527389791625366),(1379,968361341596418201),(1380,136351858475181),(1381,8634076146023963771018),(1382,309521584070553915114117136413),(1383,1445724207648047164),(1384,2332704912893443004169322554933270),(1385,3039543),(1386,37783396492987539606962226),(1387,65289669010057027776749704),(1388,102816753819802),(1389,96723215973969593341706272),(1390,6899906540716881535114),(1391,111611974123661),(1392,2028404384168011861222355525255174),(1393,9298275992726473170974),(1394,19647110820264355939172366),(1395,8080390061846948790336),(1396,455612715245090992391564951686),(1397,8265127720761850642528),(1398,8966158076696191557819),(1399,1053944578527314058),(1400,136349642858551),(1401,19647258443765338347929626),(1402,8191345281055680061599),(1403,11806925066270960648224),(1404,129758144512187),(1405,100616723685511),(1406,129207784136843),(1407,129207784038539),(1408,42885047607325),(1409,9529810983),(1410,129205167063182),(1411,1153060607592669245),(1412,711635265403674654),(1413,1117027414004408500),(1414,309519768837001462063827255318),(1415,8191345281055680061587),(1416,1153060608667254965),(1417,12684992654),(1418,11409891470),(1419,11585073225236054728730),(1420,1103514963975757970),(1421,77380587624863328548389044),(1422,282280555275775397087943393298),(1423,5050921699085469258634026959601832),(1424,1693481561116835896),(1425,711652309847171095),(1426,8486502191235264069766),(1427,1094495120404332698),(1428,8412728729038447386839),(1429,702630265642000443),(1430,1026942225639637192),(1431,99517681959056),(1432,1026944424662982860),(1433,77379554490089513994674333),(1434,5192861427202936655546904850555030),(1435,1121521666642092236),(1436,9482639883110551077014),(1437,136351858401432),(1438,5192920855579188991284660154302664),(1439,1026944424931451080),(1440,13872496542762007986201),(1441,113643639274792352479641625),(1442,129203757637771),(1443,9445854496202361077960),(1444,100616656593031),(1445,5192861427203010438016298036412561),(1446,77380550735878780488450260),(1447,999886538987937931),(1448,1094477526070509718),(1449,9445746397715736666272),(1450,633900261816965557705260662936),(1451,1094477526070542490),(1452,9445746397716005068960),(1453,77380587624863328548651225),(1454,119311374540934),(1455,12987016787981636993041),(1456,8966117539351138853014),(1457,68916963040788673559994503),(1458,9003105606939157643476),(1459,8966135555399117086874),(1460,1013412731167121555),(1461,1153058410180837545),(1462,999917328870744214),(1463,1400655221998616608),(1464,284753715345052498618726211606),(1465,3579078226246335963158),(1466,999919527894032538),(1467,10551929440923711389721),(1468,1094498968359362743),(1469,124807925784691),(1470,828762948898070675),(1471,27808651491856696322809878),(1472,309504657042854804172140847118),(1473,2028466290842674116885172300431366),(1474,127007620407462),(1475,1292566082363932698),(1476,4503239689706928515274841466798220),(1477,9187491980683735875734),(1478,8634089657373206134988),(1479,16926990841650492131688462),(1480,11806479192865420607517),(1481,8523422681736376803474),(1482,109412682498185),(1483,29319698144468883111936022),(1484,1026944424662892697),(1485,104576031414278396255133725),(1486,262466865186225991416331452422),(1487,134702725243050),(1488,29319698112917294823981078),(1489,29319698112917294823981070),(1490,262474119589653374185372729350),(1491,10551803340134145040406),(1492,9445746397714998075537),(1493,68916704768357243251392650),(1494,711654513233231905),(1495,515043509127709532471063355532),(1496,12765709902292852490266),(1497,9482639867718797721756),(1498,29319845736440270149648410),(1499,1032515441575152628765896966170),(1500,1139539913509396685),(1501,999886538719543441),(1502,1292580927314640918),(1503,986376289995956366),(1504,5866758253904959512718),(1505,102815746965565),(1506,26296202859679909463449626),(1507,16926990841650492131721238),(1508,61057026490673648194666635),(1509,12987052816778052313120),(1510,684600475110727713),(1511,66496823744058005826723980),(1512,8486502191785355919560),(1513,1589788262728417302),(1514,1116992773347090489),(1515,8191268687422998921355),(1516,999917878962176135),(1517,1544764912113598486),(1518,1121520017039089872),(1519,10551929453568162258970),(1520,824256049930616982),(1521,116010826260627),(1522,129207784259659),(1523,1040455771018903687),(1524,9445854489055267061929),(1525,8929264587446643253417),(1526,1121523315976364201),(1527,1121529913046130869),(1528,8043744298621432561863),(1529,16711950558),(1530,8966176093294126874824),(1531,1044962122311319752),(1532,16980386014),(1533,1139547611231781084),(1534,42540427928836323985015805895933354184),(1535,128108541313191),(1536,1121529911972389045),(1537,12765561280205473407007),(1538,309519770017737215563648335942),(1539,29319845722928921377816598),(1540,9298276039463033012434),(1541,36574286156395326617550880),(1542,1062978719844090060),(1543,11585118263981107462186),(1544,1697892797673570336),(1545,1053944579198648486),(1546,9335151508814030446797),(1547,4239521313466557384883049461858440),(1548,1418702609883824188),(1549,36574286084320138514137113),(1550,10551893412126692425745),(1551,101167352135815),(1552,9298276039463032750258),(1553,981886983818403975),(1554,77380439978838847558844568),(1555,633900564749437275705580118194),(1556,37783211944482009621430304),(1557,7932870154652696526982),(1558,4612208486017445355549),(1559,16980386007),(1560,1292583676697788442),(1561,12765709898993713274909),(1562,1540340479806816278),(1563,284744042757759830836367278102),(1564,9445872510600199233693),(1565,1135036313882042570),(1566,9298253517067185127626),(1567,900817241917956230),(1568,96768433021074),(1569,8966135555948537143477),(1570,12618117929806504124441),(1571,6957500395825312273116320831569952),(1572,17181712543),(1573,277331515939597768003812868140),(1574,10551893412126692392977),(1575,309520072027714081350872203293),(1576,10551929440373620023313),(1577,626472622208501129055070486728),(1578,76473745668177670759317692),(1579,544757697290793403921059741836),(1580,29319808829438023770046493),(1581,29319808829428677921341469),(1582,8966144543904526303386),(1583,12986944727638820380743),(1584,37783175050993312446734415),(1585,17181630623),(1586,972895731106177177),(1587,1139536064882999453),(1588,11806461196059701379097),(1589,73148203422957272563351750),(1590,1558361479949549659),(1591,1121523315976626377),(1592,623996742166823858302160109778),(1593,1094504467595583690),(1594,1139544311555875029),(1595,1044962121573015718),(1596,1139544311555596466),(1597,17181663391),(1598,299610809352780439751368302624),(1599,8670969634721742708875),(1600,1819510327235371014),(1601,127008761258150),(1602,8966180598543021744346),(1603,8523395679932774531207),(1604,1089975025887764626),(1605,8929066404872709161106),(1606,29319845686869884500394006),(1607,1855518784363036704),(1608,73450914551760239202132155),(1609,130307900006573),(1610,73148203431966121018425546),(1611,8929282601297611768013),(1612,8191183131674529751187),(1613,1117019716349247654),(1614,127008761004201),(1615,73148535482366097423524041),(1616,1094477526137757862),(1617,534854176828936409132123234440),(1618,1040450275608092807),(1619,8191327264457341788295),(1620,16980582622),(1621,8191327264457543311495),(1622,37782916796570231252451357),(1623,8929061901822569136274),(1624,8929264565456209174663),(1625,1441253589946597408),(1626,8523395679932774801543),(1627,1044962122311344342),(1628,1121521666105114777),(1629,1035927981665894568),(1630,9335119983616638746824),(1631,11806479192865622130720),(1632,8191345281055679815827),(1633,11806479192865622065184),(1634,9445872505652396908717),(1635,1139547609687875765),(1636,8929070911221921120426),(1637,3579060207452397232153),(1638,9445868009750827507913),(1639,842273746773524627),(1640,57124143269711187126960142),(1641,8744666513181148037259),(1642,9445872505652396794013),(1643,9445854489054595702953),(1644,65288746528717261354746001),(1645,1121523865061097589),(1646,1089987120515678387),(1647,529893348768457662137108791310),(1648,1094498968963309715),(1649,77380587534781989212332177),(1650,1067475172176052429),(1651,68916963058805820916039834),(1652,1094478076094898330),(1653,1121529911972421813),(1654,53199119357155448965939336),(1655,626472922447491476327232839853),(1656,9187573052624927908041),(1657,68916963058801972490772634),(1658,64383048328715367900954771),(1659,1008927827197239452),(1660,123616834470152191827386402),(1661,93696068076206599713513494),(1662,10551929453568162258958),(1663,517249969341432039186687935647780430217282),(1664,127004733939783),(1665,8966117537701804040339),(1666,1121529913046376658),(1667,12987016787981637378080),(1668,8966117537701803843731),(1669,851282596369686674),(1670,1094477525197996179),(1671,27808651491856696255627278),(1672,12987052816778589241376),(1673,626466576841461222170959274131),(1674,8966117539901095518355),(1675,1950091627960090650),(1676,1044962120431968425),(1677,1117019716349272262),(1678,1544798451580682290),(1679,9445854489604351402137),(1680,9445854489054595588249),(1681,5192923331157146841652487100244140),(1682,12618090910408166268950),(1683,12618090910408166268998),(1684,309521584070535900715876286496),(1685,1094478076094685318),(1686,284753715345052483775252078606),(1687,8191178615430451511443),(1688,309512818472836928721450778650),(1689,9445872513348709843125),(1690,9445872513348978311349),(1691,140754200338648),(1692,1139539913039519931),(1693,16926990841650492131713038),(1694,118208171548817),(1695,1135041812513890484),(1696,633901471628318969761451409588),(1697,8191178615430451503246),(1698,136355079987377),(1699,1008923974476701785),(1700,12765561280206010277917),(1701,74962366992199753001402566),(1702,116009685147786),(1703,940940819941210074808477777952),(1704,1490998),(1705,12214460470),(1706,846779546565034118),(1707,129205167079578),(1708,309514329630138468605683433504),(1709,1094503917571096746),(1710,11843318655411644792849),(1711,1058448728715944075),(1712,4464548965583463874585),(1713,123615100291544634567647238),(1714,11806479223652350337056),(1715,1026944424931295389),(1716,11806208973589042167833),(1717,851283146058317978),(1718,102816485294234),(1719,62871485144761566481203340),(1720,29319808829438021958082586),(1721,819684821075894287),(1722,133605831155925),(1723,127005405356167),(1724,29319808829436374502596625),(1725,129205234262170),(1726,129205234262043),(1727,1094503917571219669),(1728,981904030141407378),(1729,1035927981263011974),(1730,1153060607593193651),(1731,12654903332112488210463),(1732,999920078253801619),(1733,127558852821161),(1734,309521584070535900715809177632),(1735,1013412731167154318),(1736,1058470171877130378),(1737,8117414157133615882380),(1738,633900564749491321102279524551),(1739,1153060607593160877),(1740,1049465169229701254),(1741,1121529913046163637),(1742,127005405561001),(1743,103366643761299),(1744,544755278406032920444406988938),(1745,10551947455322220896270),(1746,1008893188419747873),(1747,76472970805842434749694106),(1748,12765583798203610013722),(1749,8191327264457341853834),(1750,571996609764109550677930729494),(1751,69823878784448976383066262),(1752,9298217461877927280794),(1753,1135011021960126620),(1754,98416425255046),(1755,8966135548799832473746),(1756,1053944578527420558),(1757,8486488680434569994374),(1758,1094498968963571890),(1759,73450582456316567458594962),(1760,1089973926375932043),(1761,127005942538390),(1762,80273879416966),(1763,981868288160776225),(1764,11806208973588706598929),(1765,138554371711148),(1766,968376734960574611),(1767,6272586602631016144947),(1768,1040450824424702118),(1769,968361341193633816),(1770,12482895930),(1771,11621863147636018077725),(1772,111829918476942290041921591),(1773,129204025663563),(1774,12483174458),(1775,11437499272096421175334),(1776,1049460773398061206),(1777,1445686270402904102),(1778,999887088878010503),(1779,127008760782983),(1780,8523395679932774949014),(1781,8191349782456485200019),(1782,1040455769877831815),(1783,963870386017198219),(1784,828762947891486858),(1785,1089992620221554834),(1786,1099011909875818634),(1787,981834200615673881),(1788,86445058993852977741291542),(1789,837756402579128347),(1790,837756402579406875),(1791,999887088878035079),(1792,12617969311018801094687),(1793,1139547610761617589),(1794,1058469622188712090),(1795,26296202859679909463449614),(1796,15033311328),(1797,1835104),(1798,12987070831177165439005),(1799,986376289995923603),(1800,1026919682899542184),(1801,3039585),(1802,846779545692659851),(1803,103366643810474),(1804,103366643810477),(1805,77380587624863328481271981),(1806,98967590600768),(1807,100617260572807),(1808,716152614698098721),(1809,8191196629278802469006),(1810,99516473819279),(1811,1042415336882693115867868577814),(1812,1040455773099180166),(1813,1094503917571063974),(1814,1094503917638443174),(1815,102816753819818),(1816,12416532649),(1817,999886538719502471),(1818,70125962426643834552836167),(1819,76473487157030168680571050),(1820,995415378779332754),(1821,65289410570967669760229511),(1822,8191178618729053544595),(1823,837764649587949706),(1824,1139539913509134509),(1825,139103993348269),(1826,102815948292238),(1827,66496823744058005491163275),(1828,6510223377),(1829,129205167136937),(1830,8265123232005697019962),(1831,8191322730618527391891),(1832,87420973473808),(1833,999886538786652295),(1834,999917325447807111),(1835,7932924197847889428614),(1836,1139547609419391129),(1837,1116971880478941265),(1838,1139547611231781052),(1839,435806883542358030672054009992),(1840,9445872510601138765996),(1841,55617118610871343442477204),(1842,465517444485211665817465389194),(1843,1058470171877269642),(1844,127008962789590),(1845,549710667370013839713662861458),(1846,127008761053319),(1847,1026944424327389329),(1848,11812397191),(1849,127005942538416),(1850,101167352119462),(1851,77380587570812434626707644),(1852,9335174031210347692199),(1853,8670969634721742692491),(1854,129758144512139),(1855,15906218150),(1856,981871590654828571),(1857,128655344214185),(1858,65289410570967669760229521),(1859,1049465722005487786),(1860,8929061901821495361671),(1861,12765628834750780792858),(1862,8191345281055680061597),(1863,9445872510600199184541),(1864,136355079987368),(1865,15638143161),(1866,1094503917571219657),(1867,136904701657257),(1868,77380587629362526907965612),(1869,8043744303020015943879),(1870,9482747978299311702166),(1871,9187528014429429596364),(1872,8043694749126906568850),(1873,300830217745088537147859938641096636555293),(1874,136355079921832),(1875,37783211921949165929889821),(1876,1117015867252736089),(1877,1044962118284271751),(1878,14295900304),(1879,963853889651286094),(1880,9445854480806043885734),(1881,37783212025555599678210098),(1882,11812520075),(1883,8929075414271926919334),(1884,941344690761965702),(1885,5192923322692562860233022061576336),(1886,34760233285634986286137366),(1887,15637749902),(1888,7932816107058517590150),(1889,102816149659787),(1890,846779546430816403),(1891,846779546430857363),(1892,6899834472126720589958),(1893,846779544618852486),(1894,76170591776981236353024093),(1895,134705946517685),(1896,918845935957803149),(1897,77379665184064202157039770),(1898,129206643695786),(1899,633894217187867485109344632992),(1900,900812294585450633),(1901,65288783476248604570755208),(1902,29319845686888028321480733),(1903,999919524135018579),(1904,1134986279256858705),(1905,702640713217220636),(1906,119860794843274),(1907,9445872513349917835445),(1908,8670951598329846628490),(1909,15772459226),(1910,8191178615430451536019),(1911,1094475325906346131),(1912,702614872478982169),(1913,11812429963),(1914,1117019716348870822),(1915,792721506018967691),(1916,8191178615430451511449),(1917,828762947421618314),(1918,824246153117810826),(1919,309512515282083774287235506190),(1920,1035952721482965170),(1921,1135036313881641130),(1922,1026919682631073934),(1923,1116991675178483832),(1924,129205234262192),(1925,8043492070650799120522),(1926,792724804486750352),(1927,129204428841126),(1928,1013430877135913114),(1929,130302598029450),(1930,711653962940539014),(1931,6899875010570680926342),(1932,13651113095330339184727),(1933,17181663447),(1934,8412728729038313152669),(1935,1117019716348993704),(1936,8412557571359201657000),(1937,1026919682631073959),(1938,1135040155125457008),(1939,127005942538289),(1940,8929246551057766998185),(1941,68915671624569631903293594),(1942,1058448727910523015),(1943,1094478076094898346),(1944,127005874397233),(1945,9335052420824926757018),(1946,1139547611231649980),(1947,67708036968946073819349142),(1948,68916963067816319242567830),(1949,103367622207080622914215958),(1950,1040432130646302859),(1951,76471531802160003930112030),(1952,11806956639297712128032),(1953,101167351849095),(1954,1153058407831904440),(1955,9298262511619103187123),(1956,8929264580848700932241),(1957,103915460018315),(1958,828762948696760467),(1959,103366643761203),(1960,1135036313881682090),(1961,1094492919300546707),(1962,127005942538418),(1963,8412566580757278294173),(1964,73450914551752539801723014),(1965,986391134543888539),(1966,1040449723772100767),(1967,1040455773099319430),(1968,11437499272096421175318),(1969,1022419932166848682),(1970,1121521114201645228),(1971,76472970648196653763477643),(1972,8670992149968684671127),(1973,10201473048),(1974,810742502202212376),(1975,96722330548270654896406560),(1976,100616656593046),(1977,103366643785875),(1978,1026919682631098536),(1979,1134992874514653262),(1980,98967590600782),(1981,828762948898177171),(1982,981870484633411611),(1983,1139547611231748280),(1984,8486322025807209447558),(1985,11811512359),(1986,8966144560948835467414),(1987,711654509138894875),(1988,123314123386405015691821122),(1989,1094502817254269129),(1990,1094495120404390089),(1991,11437373169657520111647),(1992,10551803352778528759833),(1993,10588822941716789379103),(1994,67103352950441142341681286),(1995,1139544311555645621),(1996,65289927079803932852248712),(1997,8191075032088930541703),(1998,2398346975798534291481),(1999,1099011912090706067),(2000,968367938397724810),(2001,15705309280),(2002,10588994098295986184221),(2003,41875225666782005104206695762565955729),(2004,837769598330101899),(2005,8486213926217247629345),(2006,1121498023584800846),(2007,1099011913835569335),(2008,1053941280395296847),(2009,1157543865919889555),(2010,130307631538349),(2011,8744693534779314937998),(2012,720663361889706119),(2013,14905473674646081077292),(2014,122408351372412926619615298),(2015,1753174),(2016,129207784661131),(2017,1040432681274515591),(2018,6863017558368784269427),(2019,1324114368828596230),(2020,1117019716348854414),(2021,136354945843383),(2022,71636972226331059042861204),(2023,999887088878043281),(2024,129204428587147),(2025,129207784308875),(2026,11611021451),(2027,1040455773099180175),(2028,1121530462734844057),(2029,1121529913650503849),(2030,633894217187867485655878836369),(2031,77379665184065851223122065),(2032,990912328639266843),(2033,716158662683549838),(2034,8966135553199758000274),(2035,1292624905967648790),(2036,11812519951),(2037,20771215915288153484462606280588328994),(2038,18136064199188363872485390),(2039,633894217187867485659368521873),(2040,117570471175457090184601610),(2041,73751411801025943633633433),(2042,1013430877135978650),(2043,77379665184065855450980497),(2044,851282596235403420),(2046,11843327642267988451354),(2047,13023919262985399754778),(2048,633900564159114441001941958816),(2049,1099011915513651410),(2050,19647258443769736931442730),(2051,4125806661722910743014263376384913609589063714),(2052,9335174031210683621558),(2053,9003105606937009897652),(2054,129206173704365),(2055,8966176092743229816966),(2056,127005874282511),(2057,1153060608666968245),(2058,65289410679054060817121425),(2059,9335147005214604058805),(2060,103916131229862),(2061,1089973376754573481),(2062,633900564159114441002747265184),(2063,1058443230822129803),(2064,16644915320),(2065,1916992),(2066,9150404801458388541468),(2067,1135011022027235484),(2068,6973711533059362496566),(2069,871585959133831136440144814112),(2070,13651113095329869389874),(2071,1116958680366063631),(2072,43221496398194943306489878),(2073,10588822942266880737311),(2074,10551803340134145040398),(2075,10469859356),(2076,15704752156),(2077,3288653839),(2078,98967590600811),(2079,15436562490),(2080,11806208971389213605905),(2081,16912449615),(2082,2064508),(2083,14020088509750865256508),(2085,68916852234211894783967389),(2086,10469629980),(2087,1277980),(2088,981904030141407387),(2089,12986944725439192760335),(2090,107),(2091,234),(2092,1004388484850630684),(2093,3579060206902842753046),(2094,15033172047),(2095,1049431081818857606),(2096,9664471121),(2097,136904701427881),(2098,633900564749405747211666915480),(2100,102815948218510),(2101,8043428987816060264527),(2102,100616656527502),(2103,128652659474566),(2104,100616656568462),(2105,1089973376687415465),(2106,9335174020214291865753),(2107,136904567415000),(2108,15385107038258567241778),(2109,76473745663672971553325268),(2110,7416487435122425118868),(2111,104581012035178298371211290),(2112,9335061411529963667552),(2113,963857191877664907),(2114,1062978719373934731),(2115,828762946549137542),(2116,8412544060560386654376),(2117,9335083948771970334876),(2118,134700644655253),(2119,134702188167317),(2120,1134992875521056829),(2121,8043492070650799079567),(2122,981870488190181403),(2123,9335079425928473149594),(2124,564566551271195428713596698780),(2125,287236849089221411937397956634),(2126,981870485908709403),(2127,11437814554856864014358),(2128,206716307021912),(2129,846779545893945483),(2130,76472675437228434505547921),(2131,981871590655615111),(2132,69823878640316193571020947),(2133,986376289995858059),(2134,6383280598767641903238),(2135,1103507265045233832),(2136,981886983952621703),(2137,66498483964537087903039633),(2138,9445872513348710080696),(2140,66498779112442267255906444),(2141,55617266144289887205113992),(2142,986374640459890766),(2143,62870046285209169762017416),(2144,127004733890631),(2145,5192920855578229679505491828859059),(2146,8707921668563799482506),(2147,76473745663674068514472104),(2148,127008761127081),(2149,122601586933790),(2150,5866753749205552021582),(2151,85771571437601),(2152,113643491624268673533354039),(2153,6973711525362110013470),(2154,6973711527561803710492),(2155,1116992768381034553),(2157,810742502202245148),(2158,98967590600816),(2159,42539859956988795637283773789393567880),(2160,111829881506892948957519927),(2161,5111711970866114490478215791067284),(2162,1982578),(2164,6789122479188201341017),(2165,990912328102002771),(2166,74962366992199753001443526),(2167,9335110969819709972653),(2168,76471457997153916479946886),(2169,1026919682966642856),(2170,76171071383316655280201876),(2171,10551974491763392094230),(2172,65288156192370657376403591),(2173,73450656238788712510881960),(2174,73450656261288018413158559),(2175,133605830926517),(2176,66496823753066854013345931),(2177,348486532767652215069849664920518638305414),(2178,8670956114573656211590),(2179,633894217187858474061530341521),(2180,65893393987040002270527634),(2181,5192923331459341321992208565862552),(2182,61579160985625),(2183,83570400698401),(2184,83569393541151),(2185,86871619936289),(2186,1139547609419407541),(2188,1134992875521319005),(2189,968376734893449369),(2190,264946977058585738679398121486),(2191,16711950495),(2192,8965959893569615552647),(2193,9298140900131283918875),(2194,9150593986187239162008),(2195,1022435325195247754),(2196,8191345281056015605907),(2197,614085967522769794793001386134),(2198,86446239720617418101612566),(2200,623994928482905993833992601805),(2201,963853890657984601),(2202,7895909108658951888924),(2203,824252750724522122),(2204,8191340757661487718547),(2205,435805674616520401644369838214),(2206,77380587602338182915170518),(2207,86441406101644783734988825),(2208,711654513232969761),(2209,69823878815973622005727400),(2210,8523422700428678496424),(2211,1058448729051627689),(2212,842273747645841542),(2213,230),(2214,7896012694752607789190),(2215,708166386865487349836332007456),(2216,64684468167424273584160919),(2217,8486484127351483146333),(2218,11584825526706189361181),(2219,11585118260681968443421),(2220,8412557572458780344462),(2221,129204428611723),(2222,1135036308512653446),(2223,435807186068978857755702050950),(2224,67102135213101559642742929),(2225,56825306493165181198278796),(2226,8929174493463661822102),(2227,6899798441129537486876),(2228,284755528844466903997535723542),(2229,103371200875429273300107286),(2230,55616380669045303061651592),(2231,8191300207120281772121),(2232,968376736504135827),(2233,1058448729051447443),(2234,5829828728713110102049),(2235,66497856869826268782346380),(2236,968374535870169227),(2237,9150427321111833264248),(2238,8191178614880561479833),(2239,1135036313881624715),(2240,138554237534347),(2241,10201391128),(2242,121510666264714),(2243,93468891430961),(2244,133605830647955),(2245,1008889889078911009),(2246,104580717184511244448808986),(2247,47153494035810483368894497),(2248,842273747041968275),(2249,684590028676145183),(2250,47153494035810481221148689),(2252,102816283836555),(2253,70730351788215666627207306),(2254,65289853522512868277403784),(2255,9150409306712719835270),(2256,77380550735878778944848016),(2257,702645114417717281),(2258,1022419930287661190),(2259,684613669787197518),(2260,702640711069343769),(2261,684626315714240545),(2262,9150625516328473149574),(2263,918831641232777354),(2264,1523770),(2265,77379554490089514531545241),(2266,842260551895662704),(2268,71032730830567869609361547),(2269,534854175943384603354314457224),(2270,15704997946),(2271,136351656902713),(2272,1917007),(2273,999917878961627271),(2274,16913350780),(2275,8412557569708256247947),(2276,128653330079772),(2277,12765561280206010277919),(2278,27808651527885493341773846),(2279,37783396411922745173434393),(2280,1053965463408877599),(2281,123154966626337),(2282,8043492070646436339745),(2283,8375673092610127626397),(2284,127008761372807),(2285,571996609764109550677863374870),(2286,29319845682366284873023505),(2287,1785946),(2288,138555109933278),(2289,16643981391),(2290,119853277724753),(2292,86871082909729),(2293,127008761233591),(2294,15200409883151800991773),(2295,601707171592830304607492587702),(2296,842259452384034894),(2297,968361341193633856),(2298,9298010291896887509134),(2299,14967038048),(2300,960678044181140015910979174434),(2301,8265145765399077544083),(2302,284752505349182113926925770781),(2303,14630469711),(2304,11806758473767282212896),(2305,102815814008966),(2306,1008892085954682913),(2307,12765664862997775466522),(2308,9445872510600199217333),(2309,9445872513348978540725),(2310,9445872513350052282549),(2311,606655908033303576105819775126),(2312,227808473501008999829354053663),(2313,8929070911222122463402),(2314,2353044268041280957057245622231069),(2315,837732760126152755),(2316,225331384312115152915699851293),(2317,77380440032890841462120601),(2318,1044962122311319761),(2319,633894217187867487858391769233),(2320,77380587521269540660158609),(2321,11437499272096353927190),(2323,77380587521269540660175005),(2324,119860459298963),(2325,8929061901822569209991),(2326,1062978719844090065),(2327,2398324453952576544793),(2328,77380440032882043422941354),(2329,136901480022185),(2330,70126220897290829178388625),(2331,76473524266718039268647133),(2332,136351656296505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34927fdc5250bb5 0x412629285db14d6 0x2b826d4c15d1b51 0x9cc00982b1064a) (w 0x4ec1ed80b90272 0xb9c8fc42738386 0xc961ec83d705c6 0x2ff2570c6031b21)) (q (w 0x7d448e4bfd8a72 0x398285bc96d20cf 0x20d2504c72f1412 0x98c8a550d983ce) (w 0x5c40ba87b8a1cf 0x44be6e1914aa22f 0xb6471882c321b9 0xa7c87391978666))) (q (q (w 0x18c6aa51b7a25e 0xa7c8db800305be 0x54c1d551b7a1ce 0xf6c3d389a7183a) (w 0xd7c16c919705c2 0x25c45481f1127a 0x439c8ac8091108e 0x1ee44be912f05fa)) (q (w 0x44be48e91b70612 0x44bc8dbc2a120ad 0x4372897d0e706ba 0xf5a8f3c37906fa) (w 0x46d48cc427384e6 0x44bc08e81230f72 0x48c76187b8a3f3 0x3ad2761d12f023a)))) (q (q (q (w 0x149c55052258502 0x1f432083f912a2 0x1a148ac8e310c66 0x3b0c45481ed244a) (w 0xa04144891d228e 0xd341a7897d21ba 0x266c8f38869225e 0x1bac68086849d87)) (q (w 0x1f2c4db89df09fa 0x2abc3d387ab00fa 0x149c8a882e107b6 0x7b44cd80f112a2) (w 0xbca680c8691152 0x451e75a82df011a 0x19046805151853e 0xd3c1af82df1dfa))) (q (q (w 0x34028acd12f069a 0xa43dc9171023a 0xd3c1af915122b2 0xccc12291e7225e) (w 0x4372680cec3123a 0x3406680837b06fe 0xe9a4d5c9ab07ad 0xd346808293232e)) (q (w 0x1ee2680d12f069e 0x44bc16f8afb00c6 0x24740f389ae9d87 0x22a41d78c4105c2) (w 0x98488b888b02a6 0x3c48fc83ad1d86 0x28624d7d12f2322 0x211c48e88a903e2))))) (q (q (q (q (w 0x1f404682e1012a 0xd4416f82d915ba 0x44bc07883af135e 0xb7c0318adc935f) (w 0xe9c1d58add86a2 0x1a124d7d12f135e 0xe741508d011eaa 0x3f2c3424ec3935e)) (q (w 0x45664d782a1049e 0x98c6a6860516f1 0x456414f82a11942 0x26be4d7912f1a02) (w 0x1ee26a0cd410e09 0x1ee28acc1210252 0x44bc150919115f6 0xd448fc5171a0ae))) (q (q (w 0xa7c04a82df225e 0x142483151f9a2e2 0x44bc912d14b19ae 0x3d2c790523b935e) (w 0xd548b8897d2476 0x25f68b889d11a02 0xb846aa81f519a1 0x2b744b6891d00fa)) (q (w 0x25f439b82df05b2 0x340489780f106aa 0x45c414f8003135e 0x264a4bed1f91152) (w 0x3b0c1d349af8d0e 0x44bc1a89171053e 0x4754489497d92fa 0x265c2c888889a03)))) (q (q (q (w 0x22046018878932f 0x34044f34ec390e2 0x59448349e791f6 0x444448a4d0192be) (w 0x3e967d2844e9e97 0x3e44888ca3522ad 0x293c7b04f9185ee 0x3f48b8c4fd225f)) (q (w 0x2bda8fcc52723ab 0x63451287a70bb6 0x134c2584af78f2e 0x13f2258c4fd09fe) (w 0x33c3c444d388fa 0x3a1610b8e848f13 0x2d6291dc78b092d 0x83c5ac523d8e6a))) (q (q (w 0xd9c07c8aae96b3 0x16dc10c85f8a47f 0x9e44ef52418e6a 0x3322921c2a105b6) (w 0xeaa922c729173e 0x338a923c3c702da 0x181c7334ce38e6a 0xa84178808d1b3a)) (q (w 0x3548495249a486 0xd9c0f68d3aa127 0x52c2158b2ca497 0x28c0a5442b828e) (w 0x19c77240a3829a 0x49360b881b0965b 0x151e2a3854d18a5 0x68270ac2a51c29)))))) (q (q (q (q (q (w 0x19bc383419b8336 0x1ccc1c18e030da6 0x1c1e1fc8b968343 0x33f2927c2e105b9) (w 0x19f25dec107177a 0x1c0c32f8f4707e2 0x418c31f824f0a12 0xc2c121914b1d2e)) (q (w 0x3d1e033829f069a 0x191c1f684292185 0x430e17e830b1a82 0x355475a82c322a1) (w 0x18c0148f4706a2 0x347668e84fa9aab 0x48b2662ccc520ad 0x7b47a54f479586))) (q (q (w 0x3d2e88988611142 0x251e4a38ebd12a9 0x28ae1ec8a2b208d 0xd44889c9df20ad) (w 0x45468a4834d1e86 0x359c5d4821b2039 0x118c768501d8e6e 0x45ae8b589109da3)) (q (w 0x25b257ac5cd15e9 0xd444e85251a266 0xa1486149d1a2a2 0x35046aa8aa705ae) (w 0xd441a682fd0616 0x3d9a16bd151053e 0x2af44e8839f244a 0xb5e16b9151069a)))) (q (q (q (w 0xe7e48e909107b1 0x42d24e8c43f0cbd 0x355416f45458a8a 0x1ccc8a88351053e) (w 0x4184245896c9a83 0xb5e6a082d68917 0x1ce00180732275 0x35063978f1b0345)) (q (w 0x2344357856b16c9 0x23463e7895e8ad7 0x3aba6aac5cf125d 0xfda243d251090e) (w 0x3fba78dc495126e 0x3dd27b3c7371a6e 0x1c127f7c27b15b2 0x42d61c087370a9e))) (q (q (w 0x38a40018de71c7d 0x3f427e50c384c6 0x2e9a912c52522a3 0x1a748235111a222) (w 0x2a6441283972396 0x27cc0b2876b1466 0xb5c1ad469d8b16 0x301e0788c0685af)) (q (w 0x37d47cf8fef06b9 0x33a45ab82bd0616 0x44826facfaf01ae 0x411e8898f9f8056) (w 0x411e82382672295 0x269c3d3918707b1 0x21f444d81e7037e 0x22fc0a991f102fe))))) (q (q (q (q (w 0x243c1859191075a 0x464c44d512181e2 0x29fc3c488bea30f 0x7b42938a44a323) (w 0x48444d86b7125e 0x24dc45f91371bea 0xc2c8c883af121e 0xa9482b4a459282)) (q (w 0xdf41bf885b148a 0xccc89082bd1ef2 0x32841af9191075e 0x411c18590e716a2) (w 0x3fbc4c48a7c948b 0x9ec1858b57057a 0xd5c1ae8ce90666 0x26d42084a7d8616))) (q (q (w 0x32861248e36936b 0x347a6fac2651905 0x148c2eb46438c86 0xb5e16b83549a3f) (w 0x38de1f684b31b4d 0x2e32823c5c519c5 0x77a5c6ce6f0966 0x185c16051218f12)) (q (w 0x185e31e85a48583 0x21ec44c81e51075 0x173489c421f843e 0x459e0bf9166a273) (w 0x2a7a684c5cf1a11 0x172c8944a9f8e66 0x15ae6a0856aa253 0x44fa78dc4931e35)))) (q (q (q (w 0xde45be41e383c6 0x44fe0b4916096fb 0x489a6ddc0051b75 0x1cd491051618e6a) (w 0x179639785e4a323 0x48328c9c7332415 0x834880520b8e5e 0x2d662e48b58a203)) (q (w 0x34ca2dac21b0b69 0x1cd42a24d338e66 0x44f6309913c8a8b 0x2d8a60ac3f31829) (w 0x248cd4b6387d6 0x48360f6923ea337 0x3b9a57ccc9315f1 0x90c0394c938e66))) (q (q (w 0xfd61fa8e3680e7 0x453a71bc78d1ced 0x2ee48984e77a282 0x44c60f991dc9dcf) (w 0x1e0a8a0c5c9243d 0x171c76b47838452 0x1d860f387609daf 0x47e213ac60d04e9)) (q (w 0x109c60b460d86da 0x2b761d18adc982f 0x682677c2c319dd 0x153c2a341a1849a) (w 0x2d2e2e38b4a8a8f 0x471a5fec73517f9 0x1cbc922514f82fe 0x47761f6923aa38f))))))) (q (q (q (q (q (q (w 0x457a59ecd371679 0x92c0a2515f8486 0x45862e49160828b 0x2d8a89ec7352279) (w 0x172c1fa4b6387de 0x2ff629d8bfc87eb 0x344a8a7c095229d 0xfc48ee4d138b9a)) (q (w 0x457e177915ea3bb 0x2ef20a2c2170289 0x394a1ffc3ff0106 0x5bc5624e538222) (w 0x311c27d51f98b9a 0xf141e08988988f 0x46660c39198a43f 0x1ca244acb091129))) (q (q (w 0x29244ff4b09a43e 0x3fa61708fe8a443 0x228a913c15d1105 0xd7291dc8430106) (w 0x3c8c0038829025a 0x3bac005523f801a 0x209c35952459dd2 0x36563638d94904f)) (q (w 0x1182929c1570b81 0x3f6c1fb9245052e 0x172c7758cf10c06 0x490a678c6c70d92) (w 0x3614414525595fe 0xb6c1638f5124af 0x9641518aff152a 0x1ac48ec86350466)))) (q (q (q (w 0x400c30184c30a16 0x172c7758d410e5e 0x495692a8e6695ff 0x452a48cc91912d1) (w 0xa8c781496995fe 0x1b3463884c30482 0x172c77582490d9e 0x34ea92cc60323b2)) (q (w 0xbd443481ef06da 0x26435a80cb0146 0x1444283850b0f72 0x18d475a807d11de) (w 0x43241428ebf1cea 0x173c4608d8b04b2 0x308273ac68323b2 0x2be47218ae11f52))) (q (q (w 0x180c9228f1f052e 0x3ea473a896c9f53 0x452c30192591336 0x1a0c2e385cb12d2) (w 0x33c66788afe92d3 0x452a73acb6b2489 0x25a682b896919e2 0xfc4678c67d1819)) (q (w 0x3dd42618fdb1812 0x172c57088bf052e 0x180c8ec8969126e 0x180c8c090572296) (w 0x216a92dd0572296 0x3fb406580f9029a 0x1ad46db83af051e 0x1cac54a807d11c2))))) (q (q (q (q (w 0x59428885070a16 0x3afc14582851ce6 0x432447b86350d96 0x491492a82591b16) (w 0x3504397925b1c86 0x25a449885cf1182 0x452c57f86030b96 0x1b2492c450ba0ae)) (q (w 0x415c8a58aff0a16 0x7840da855c8a17 0x62c02e81ba8a23 0x438c0da405d8322) (w 0x215c1bb890a8317 0x2bfe1e38d2a92d3 0x226c498816511ed 0x35062c68d609a57))) (q (q (w 0x36426b0c29715c1 0x9e45f04d8ba2fe 0x2f86031819084f3 0x3fb600280090131) (w 0x3dc2871d0b71151 0x6dc429517f8236 0x2254456525983c2 0x24741b4899a912b)) (q (w 0x6ea92ec8ef24b7 0x1b7a110c0ed0442 0xb2c5fd44eb89d6 0xda465f42cb9e6a) (w 0x49861db8f9ca4bf 0x20ca931c2ef22b5 0x95a932c8a905d6 0x43c8b6526785e2)))) (q (q (q (w 0x26fe4df8f98a2db 0x1c12934c7a70519 0x250a283d0630a0e 0x43c06d526b8b16) (w 0x9401082dca4db 0x21e41de890ca4df 0x1b347474aab9556 0x17602e81b49d1f)) (q (w 0x19e2935d26b1261 0x37cc2c15271841a 0x185c8c94df38afe 0x1cbc12686d30dfa) (w 0x27361db89cc8c2f 0x198a8c9c72f0bf9 0x2b9a939c65b0582 0x28c41cd4ae78302))) (q (q (w 0x49d625382f70ad2 0x187630e86231391 0x188e1a48a4f09fd 0x1a944e4c2f514c9) (w 0x293e34d85ff0c0e 0xde45be89e1210d 0x175c5e685d4a4ef 0x24540fe8840979b)) (q (w 0x1c12867d0cf1106 0x145293ccb370e6e 0x2aac47a527b8a86 0x180c5f49272a4fb) (w 0x1b245f784f8a4ff 0xd41088148a503 0x4a169409272a507 0x451a943c6891319)))))) (q (q (q (q (q (w 0xaac3c151478546 0x1561cb839500aa 0x4a2642883771159 0x4a2e43883b50a2d) (w 0x4072159c4150565 0x493280ec775092a 0xd4676528d81be 0x47747374ced8122)) (q (w 0x2ea65d48ed71662 0x2b428eec0d10631 0x28c458b4ad19f0e 0x4a3e17b83e49463) (w 0x3f62948c4a71175 0x3d142fe52938702 0x365a94ac7370a96 0x92c74f52978e6a))) (q (q (w 0x452c94b85b30b5e 0x238425392149d3f 0x485649888f710fa 0xb0c1638e5d21c9) (w 0x257c6ec88eea533 0x1e9c40c92150d06 0xb84382835f07aa 0x16842db85850e6a)) (q (w 0xed41c88e9f252e 0x237c7518a10a537 0x1adc38485d32536 0xb0c16387350e4e) (w 0x1a0c90a4a11a52e 0x16dc2c28a111116 0x1c9c35b92970b42 0xe4416182c70e6a)))) (q (q (q (w 0x21c407d91cc9423 0x129c88f884f0aba 0x16842db85851102 0x3a7c50890b5252e) (w 0x39dc3418500909f 0x1f748a58771223e 0x16dc2c284a71a92 0x1cd438290b50722)) (q (w 0x447c0f1889e9cef 0x7e441a87a7134e 0x213c73b885f1226 0x284485a870506be) (w 0x4a6439a8e9f0576 0x227a0f1d2970b42 0x54c88f8913136a 0x217c48983ab03f2))) (q (q (w 0x168415d82e111f6 0xd7c85a82c3252e 0x213e39a8e9f0e0a 0x54c0ab83ab112d) (w 0x40b47a788f4936b 0x1f643d7838d07b6 0x15744da85650fba 0xb8442784a7223e)) (q (w 0x1adc2db85850576 0xb0c16392970e4e 0x3a7c382835f216a 0x129c351484f8e6a) (w 0x21e444083ab074e 0x16dc2c282bb109e 0x1cd439386b70b42 0x1a8e16182c7252e))))) (q (q (q (q (w 0x1592427cca110f1 0x1f560ab81e70faa 0xb1c72e82bb1941 0x312444b49b58586) (w 0x23d42c287350faa 0x213c25389b505c2 0x4a5c2db82c71cba 0x1f5635182c30576)) (q (w 0x1cd43ea835f0e09 0x328447d47d59d3e 0x4a640f186a30faa 0xb0c1638e5d0576) (w 0x78e7df92970b42 0x31ac51d84032295 0x92c72e81e30b8e 0x16842d782c3058e))) (q (q (w 0x38488441e3a52e 0x1a8e65181511566 0x5223eac5c523bd 0x197a427c14f066a) (w 0x10c4455828f08da 0x129c8c6839905ea 0xed49458567093e 0x225c44c8d4902ba)) (q (w 0x28b43cd858510e2 0x22ae91b914a88db 0x55c5cd891b20fe 0x171c43d8911121e) (w 0x24463ea85b70b0a 0x24fa4dac5b7209d 0x159c6d184a708f6 0x269c0ab81e70aca)))) (q (q (q (w 0x28462c289b5145a 0x325cdc5b72071 0x213c8dd82c50502 0x3c405680b1029e) (w 0x79c6d181bf00fa 0x22ac5cd4c4982ae 0x171c508913d1892 0x17842ef85af0b6e)) (q (w 0x24444d387d50bba 0x312443f48ab945a 0x171c48888ab1296 0x17842ef85af0b6e) (w 0x28b44d387d50bba 0x4422455c5c91182 0x172446049118f12 0x312632f90569297))) (q (q (w 0x461403d8f13057e 0x16cc2db85c500b6 0x425c87983aa80b7 0x55c7c3887915b2) (w 0xe9a72ec28102a6 0x223273bc3ab2126 0x1c7424f84a70d66 0x222454c865f0aca)) (q (w 0x71421884350ed6 0x436a21ac5851a1e 0x3b0a687c84f05de 0x436c73b900d0862) (w 0xb4421a4e9fa1e6 0xcac53083a910f2 0x3a2c4448e9f06f2 0xa40e2876b1532)))))))) (q (q (q (q (q (q (q (w 0xf541d78d0f01e2 0x161443f887d10f6 0xa04170807d06be 0x1a0c4cc44359cba) (w 0x2a6405e8565094e 0x714069876b0d66 0x3c40148fbf0262 0x213c1bc832b066e)) (q (w 0x17742f085850b8e 0x1f44a587d50b92 0x343e0f383da90ff 0x3872745c0672309) (w 0x10d443f8d0f05de 0x2cc17082811cba 0x16dc2e285c700b6 0x17242ee85e10bbe))) (q (q (w 0x252c45587a70faa 0x4c202dc35f07de 0x2400591bb06f2 0xa0416291af0006) (w 0x172402d80ad0162 0x16cc2d785b70b8e 0xfbc2ee85e10bbe 0x198c7aa860680b7)) (q (w 0xc02f81310cf6 0x924056807b1da2 0xa404682408163 0x1c9c26486b30162) (w 0xce419e8ab301c2 0x16c0a8814f1946 0x16dc2e285c70e6a 0x17842ef85b30b5e)))) (q (q (q (w 0x28ea02dc5c90bba 0x171c02d80b192ea 0x91c12582f280b7 0xed43518dd4886b) (w 0x343c1ec835f075e 0x198e6d189a70f4e 0x20c43fc683108d 0x17742f085af0cc6)) (q (w 0x1f542db821f05c2 0x2f402d85c50b92 0x16dc82780bd13de 0x11b43d38dc88cc7) (w 0x22ae44c8871112e 0x54465183390d45 0x228c67783888d47 0x2444140832b069a))) (q (q (w 0x367a1a6c2811e7e 0xd3442791bb21e6 0x22ac35182811e7e 0x10d4331889d1066) (w 0x17142e385c905c2 0x17742f085af0b6e 0xea21a6c05b0faa 0x5244278ab3033e)) (q (w 0x39c47398130833f 0x53c65180e12296 0x17742f085af02a2 0x171c1a685b70b92) (w 0x198e14b9056886b 0xb7416d827b1e46 0x3fe439a878d066a 0x22762db833505b6))))) (q (q (q (q (w 0x21dc46f883511b9 0xd7c128834f1f1e 0x269c3a487a705ba 0x5240788df90eda) (w 0x171c7df8435113a 0x87c3ea85dd0bc2 0xd342db85c900b6 0x48ec7bc489d9296)) (q (w 0x368c0df80f1109e 0x87c4d38b9b02ae 0xa4c16e827b160a 0x17842ee86a305b6) (w 0x17242e285b70b5e 0x16c1a6894b113a 0x3c2c7f748a38faa 0x67e351878d033e))) (q (q (w 0xebc19983d71c39 0xa7c45187a7033e 0xb7416d827b0526 0xd3444e86a306be) (w 0x17842d785c50e6a 0x172402d821f0bba 0x40f44bc419f8b6e 0xdf4351d245069b)) (q (w 0x403482b489d86f2 0x10d41a7889d05b2 0xa4098809900ca 0x67c7f68e8b2376) (w 0x16dc2e285c700b6 0x17242ee85e10b5e 0x225c23691ec80b7 0x452a0cfc8711132)))) (q (q (q (w 0x41dc1c4434f954a 0x3e1c43c4435849a 0x484443b446d82ae 0x20d446f489d90f2) (w 0x47343ee81070f5e 0x26ec48148a39a92 0x237434383ff120a 0x227445188f71072)) (q (w 0xcac19b86b3093e 0x10b42108a9f0712 0xa1c21a85851476 0xd7c10f819f0bba) (w 0x17242db85c71f7e 0x20c253889287ff 0x227647b88391212 0x247c481ca1123d9))) (q (q (w 0x228e2c288a3094e 0x21dc446810715a1 0x11b41ff889d1146 0x16dc2c2821f033e) (w 0xd7c2e38fbf0b92 0x67c0208a3a833f 0xa1c3ea85dd086a 0x245c51d419f80b6)) (q (w 0x16dc4428a3a87ff 0x240c89e8a3a886b 0x10d42e488c10b8e 0x22764808a3a910b) (w 0x10d444e81e71109 0x3efc2e488c107fe 0x10841a748858b8e 0xd7c0cf8885085a)))))) (q (q (q (q (q (w 0x1d1a0cfc05b0faa 0x1d843dd837506e2 0x25ec467899b106a 0x128460184331116) (w 0x2a6434187a707c6 0x20c3b589a71126 0x21221a7c40d183a 0x2114253914b246e)) (q (w 0x3e1c2c2911d1126 0x20da1b8c5b70b92 0x1f6c078810713ae 0xdc423d856716fe) (w 0x16141a78831076a 0x16dc2e487d51f0e 0xd3e05e805b0082 0xd3c41992651155))) (q (q (w 0x1cd421680410e0a 0x1f542ee85b70b92 0x67c2e38fbf00b6 0x29bc2e380b12362) (w 0xffc0f384348163 0x16dc10f80411182 0x28ec2e38974833f 0x90411f9098869f)) (q (w 0x42641e28f7286e3 0xfbc021803d06e2 0x16c0cf80b1069e 0xf8e2e485c50b6e) (w 0x28443d3828d1411 0xd7c19b85710d66 0x367c7df814b0752 0xf0407083030f12)))) (q (q (q (w 0x17142e3837107c6 0x1f542ee85e10b6e 0xfbc2e4819f0162 0x16c1a7803d0086) (w 0xcac098842a86e3 0xf048848ab31e42 0x386c82b43e38492 0x10ac38281311e5e)) (q (w 0x13c421685dd0e6a 0xf8c84c8299078a 0x16cc2f0803d0012 0x10c2e285c70b5e) (w 0x2c41a783ef0b6e 0xffe2e4805b033e 0x42641e2803d14e1 0xfbc2db80430b8a))) (q (q (w 0x17240cf80b1069e 0x2a7c1c4443580b6 0xa641ff84351942 0xdc400483e32132) (w 0x16bc2db85c50b8e 0x2c42ee85e10b66 0x10c1f785c9033e 0x16c1a7803d085a)) (q (w 0x23ea01eca6f1296 0x311202dcf7d08da 0x30c40df40b194ae 0xa663418868833f) (w 0xdc607d834f90b6 0x266407d84a7033d 0x55c341895110d2 0x16142e389b5017a))))) (q (q (q (q (w 0x16dc01e85c90aba 0xf62e488c10faa 0xf21f1c6c516d5 0xf68a59057246e) (w 0x421a1f7ca652295 0xbd41158c1f016a 0xf6428b82ab2106 0x223c1da87ff13ae)) (q (w 0x46fc4b4898312c6 0x1e9c3b58a330e9a 0x16c7df8b77134e 0xdbc1b3835f0aba) (w 0x8aa1ffc37706e6 0x353405a8a1712fe 0xbd460f8355025a 0xf6428b82ab2106))) (q (q (w 0x1d341da87ff13ae 0x269c3d3876b1466 0x191a096cfbf16ee 0x40642a5827f0c4e) (w 0x29ec7bf907b079a 0x2424115c2cb1e6a 0x151401e85c50b8e 0x4b4115888c886b)) (q (w 0x157402d803d086a 0x15141b9836f06ce 0x17242e385c507fe 0x1414600412d86be) (w 0x3cd453d89d7079a 0x22044b083b50596 0xffc6a88435025a 0x1d3401e835f06ce)))) (q (q (q (w 0x16c2e38fbf16ee 0x4b62e4855d0b8a 0x2d0444790d91215 0x2ab43948f350d6e) (w 0x1cd409683d7075e 0x1e9c3b689b7007a 0x171c7df8b77134e 0x17242ae85c500b6)) (q (w 0x13fc23c80bc825b 0x2392115c4a70ad2 0xd9c4ad83d91e4e 0x279c34483b506be) (w 0x8ac498888111f6 0x1dac54c80fb025a 0x269c3d3876d14aa 0x16c2e38fbf16ee))) (q (q (w 0x4b62e4855d0b8a 0x1dac54c80fb0455 0x3efc5bb876d14aa 0x4b453743ff8b8e) (w 0xdf4794412d869e 0x426c69088ef1936 0x26648a582590a8e 0x1a0c86e905712be)) (q (w 0x171c7df8a530b8a 0x1cd401e87290d6e 0x3d544774435817a 0x257c4cc914b2136) (w 0x361419b80bd0d06 0x171c7df85c5086a 0x1cd401e87290d6e 0x11b634189e4886b))))))) (q (q (q (q (q (q (w 0x11b4250cb0110f9 0x4b42e2805b086a 0x415a096d1b10b92 0x1cac09684358ce2) (w 0x465a096c03d0e6a 0x406475b83cd052e 0x28d446644f184c6 0x79c27888ef162e)) (q (w 0x452c445895f1332 0x3efc05e868320ae 0x17242e2805b0b8e 0x29bc8d8812d075e) (w 0x43fc72183cc825b 0x13c6096914b0c06 0x415a282c07d05b5 0x39bc88344f189e2))) (q (q (w 0x13c421a872a8a2f 0x1b2a21ac735007a 0x43ec33d914b04b2 0xf452985c70b8a) (w 0x415a2a2c6cd0e6a 0x10d439585450cde 0x1cd401e84f10e52 0x326a096c94b025a)) (q (w 0x2cdc1f1443584b2 0x13c639a803d14a6 0x28cc58b8b071bb1 0x8ac8ef4545900a) (w 0x171c7df85c521ca 0x1db452a876b1532 0x34ac3418d008457 0x8ae2e285c90456)))) (q (q (q (w 0xf24394833d0369 0x86c83690a512b2 0x31340e1883f00fa 0x594472891303da) (w 0x171439a81531a56 0x152e09685c9007a 0x1740da8f4d11bd 0xf243948337067a)) (q (w 0x15c652992571c3a 0x20ea2f0ccd52045 0x15c403e88df20da 0x71462881e10bc2) (w 0x8ac2a58411037e 0x3efc01e85c50e6a 0x8ae09685c90b8e 0xd5c02e80cf0369))) (q (q (w 0xf243948337067a 0x152e5298f6d24ae 0x152c85290b122bd 0x7c403e882f20da) (w 0x5944d981c503c2 0x13fa2a5c85910be 0x29542b4857188f2 0x152c3b5876d1532)) (q (w 0x21544358165094e 0x1cd4115885b10be 0x171409685c9007a 0x349a115c5c71f7e) (w 0xdc4115454b88f2 0x172446085c71f7e 0x13c460a90568457 0x294c16586c5218e))))) (q (q (q (q (w 0x10d21b8c735007a 0x3a3c1b8914b0c06 0x1cd42e3803d025a 0x335482b4371a0ae) (w 0x13c61b890fb086b 0x171c11585e19d1e 0x1cd401e8a530b8a 0xdc487d422b825a)) (q (w 0x294c2e285e086e3 0x171c0968735007a 0x191e0f6891c8bc3 0x5947b085450f25) (w 0x258a2a2c85f10d6 0x34ec0b2847d0c1a 0x191c4cc82f7178a 0xffa306c5c50d06))) (q (q (w 0x243c695893f03da 0x1cd42a2860d1262 0x2c8c2f08af1007a 0x171411585c71f7e) (w 0xffe2e488c10b92 0xb748a586551fad 0x9ec1408e831c62 0x32f22a2c341070e)) (q (w 0x1cac1ff86d114a6 0x217a2f0c735007a 0x178482b460d9bee 0xfac28692788bc3) (w 0x294c39585450bc2 0x8ac2e38735007a 0x3e721ffc3ff0da6 0x1a0c48e88691a02)))) (q (q (q (w 0x17142e480bd1182 0x8ac1ff850d875e 0xffc286872887ff 0x46c4115803d0e6a) (w 0x52401f800c8457 0x2406782cd00f2 0x3a402e81b50376 0x1e636d8b0b07e2)) (q (w 0x6ec75d80770a2d 0x86439a803d14a6 0x13c21ffc12d0456 0x86439580790b8e) (w 0x1714529812d0456 0x1cd401e87290b92 0x294c2e2837080f3 0xf2c2e38735007a))) (q (q (w 0x18ca1b8c12d00f2 0x499c0a884090512 0x314c0748ead007e 0x151c12c85fd170a) (w 0x171c82b86a32296 0x1cd401e8a530b8a 0x1e41e5822b0432 0x133a03cc371025a)) (q (w 0x3a40a484f501a6 0x35406581b286e3 0x1b5c1ff44f1862e 0x9241e480e70e52) (w 0x4b4115803d0e6a 0x19ec1c2924487ff 0x294c2e283f7252a 0x153c2fe872b08ce)))))) (q (q (q (q (q (w 0x1b44096822b0432 0x1e439a803d0e52 0x1cd401e843507fe 0x39d433d4435825a) (w 0x181a286c71f08ce 0x415c922922d1a42 0x153c2fe85c50a1a 0x1cd401e83ff00f2)) (q (w 0x10d41e5822b0432 0xf8c863450d825a 0x153c21a83cb0a1a 0x4b411583ff00f2) (w 0x1e639a803d14a6 0x495c7ba8753074d 0x4b61c88a532132 0x486403e84791779))) (q (q (w 0x4b4445924303ce 0x24748e383c1078e 0x25f415084a711de 0x23044a8895f1332) (w 0x1cd405e868320ae 0x1e401e85c70b92 0x272c42f412d8b8a 0x8ae4a2891312c6)) (q (w 0xf45298aed2295 0x4b609680790e6a 0xffe45481e71115 0xf403c8cc50259) (w 0x1e65fc803d8e6a 0x3f0a096d187121d 0xcdc90444358702 0x271228bc72f0a1b)))) (q (q (q (w 0x1db452a84fd08ea 0x175a2a2c9a70fc2 0xf641eb85d90566 0x269c3b187a70fc2) (w 0x212a159c3b50ed6 0x16622f0c9710412 0x33ec27d45999ee2 0x431a33dc7cb031a)) (q (w 0x29ec1f18d370666 0x4622365c7331e6a 0x36ac64146d78c06 0x180c28584031d2a) (w 0x13946ba8f948e3f 0x220a3a3c4b50a16 0x106426e475383f2 0x1f5660c839889bb))) (q (q (w 0x355a3ffcd671665 0xb2c365484593f2 0x2126145905e8d97 0x247442381f11151) (w 0x21ae06f814890ab 0x1b8e25386e32395 0x346a442c6b91bb1 0xfda446c62d0dea)) (q (w 0x330244ecd7f1d2a 0x228e39784bb0b4e 0x299a455c03521f1 0x329a466c72f02d2) (w 0xce40db49018e5e 0x2403880ed1207 0x17347cd8bbe920b 0x1044433490982de))))) (q (q (q (q (w 0xb5a433c94f114e 0x3c644a448a78dee 0x1844305895712fe 0x24463d7828c8c17) (w 0xd6c1ae82891e41 0x7b445649178c2a 0x1044434486d90da 0x26ca48fc8a91a02)) (q (w 0x3a2249fccbf1352 0x448c5bb4945800a 0x24724a4c86f115e 0x253e48a883b16be) (w 0x3f9406b80d314f9 0x306a4adc30b16f2 0x79c3ef49619a8e 0x1a0c43e49799172))) (q (q (w 0x266601e8ce292ff 0x1cbc7a986f91a05 0x26d63cd83948df3 0x453a4e5c245165d) (w 0xa7c00191671ada 0x1c6403583aa93af 0x3efa4f3ca951ab6 0xc1c35a4a0997b2)) (q (w 0x1c4c6044a11898a 0x13145b386af0afa 0x214a389d1890e5e 0x28ee39781e103b2) (w 0x37b2529c4730bb1 0x9947e44a57805e 0xa2477a4a679bce 0xa2c3244a718c5e)))) (q (q (q (w 0x148c504442d885a 0x45ba504c72f0a3a 0x321c8a54aad8e5e 0x21d456c814a9567) (w 0x21d2568c0d7019a 0x38656880db01c2 0x1a5e1ea86970e19 0x77c1ae83a305bd)) (q (w 0x1cbc43ac09704c2 0x2bc608b894495db 0x2c061508af91e05 0x1a3e34786950fd1) (w 0x1a560b581690fd5 0x3b2c8a7829f1ad5 0x1cc437790028fd3 0x1fae07c89b28ddf))) (q (q (w 0xc461888d0b22ed 0x8345a78ec103b9 0x32fc48e4b078126 0x2c8e1af87af1617) (w 0x32c2413c8270e05 0x47ac714803110ea 0x30ac714487584c6 0x18d416f8031053e)) (q (w 0x18b42848c24965f 0x277c04b82329667 0x2cde6ab9173168a 0x2dfe11a809715dd) (w 0x3bb25cdc37714b5 0x3f3a600c20f0b92 0x84c77c4215842a 0x30563ed85629813))))))))) (q (q (q (q (q (q (q (q (w 0x25c0888c2303a9 0x1b5c57e818e9833 0x173c7274c1b8c06 0x2ea610d8ba89847) (w 0x277a615c16b14e9 0xd1a618c02f0052 0x2e7c37f4c5186da 0x2e7e39782a11c5e)) (q (w 0x329e8ab8a352069 0xd5a65ec52722a1 0x1b5427a43578702 0x33161db83989983) (w 0x2992671c72f1a69 0x44c6e14cef8656 0x343e1e38f089a17 0x333a69bc4f31f99))) (q (q (w 0x5b46bd4d4784c6 0xa1468c4d6b877e 0x35d61328f2c9a33 0x12c26bfc2c31ec5) (w 0x1cdc80044b18f92 0x3d546bf83a69b0b 0x451a6bfc26305b2 0x7ac6264da38492)) (q (w 0x37de0ae887a9bdb 0x3d52432d18310c9 0x13347354df985ea 0x393e13182d69c37) (w 0x16f272ec7491ec1 0xefc3c44e758792 0x38ae71590e49d13 0x5a41184e8f87f2)))) (q (q (q (w 0x162c6984e9582d6 0x161c2c487789a63 0x36f66de90e49d3f 0x3982526ca4d21c9) (w 0x142c3984d239a46 0x35ce6b988369d47 0x305a75bd02f1095 0x3f44774ebb8222)) (q (w 0x3f44b74ec190d2 0x278c468496f90c2 0xd3a468c96d1d82 0x18648574ec381f2) (w 0x3b2e2d08ff48c33 0x2cfa35ac6b521c9 0x4392789c1a31f16 0x41c7df4c85990a))) (q (q (w 0x3c9e20e86329e33 0x33f250bca1721c9 0x68c5fd4f2994be 0x3c9e31e8f2697f7) (w 0x4862797c5351a65 0x60453a4f3f894e 0x21b643689209e9b 0x3c1a7a7ca5f1899)) (q (w 0x3d4e6b683ab078a 0x43927bec5cd1595 0x2ab42eb4d0d9a1a 0x79c4bf83fe9f0f) (w 0x3a9490e497f94de 0x30346788fb70486 0x192414481509f17 0x19144874f95885a))))) (q (q (q (q (w 0x25fe4bf88c08c8b 0x1dc43e584d319f9 0x134e08387ed0fc2 0x2f9a7cdc0f11b85) (w 0x3f5c75f90fb0602 0x98c50a90c3201e 0x1714775850b12b6 0x2f9e82b914b0c06)) (q (w 0x3f946db86ab14cd 0x180c285872f000a 0x2d941f689d89f6f 0x180c7758fa90662) (w 0x142c807862904b2 0x3f2614b8d8a93b3 0x1cbc4ec84f90c32 0x142c80782590c06))) (q (q (w 0xcc41608d8a9fdf 0xfac1f68c0d16ca 0x9643018fef17ea 0x33c27f7c50b201e) (w 0xf42858bf507d6 0x33c27fcc6030b8a 0x40063018eeb21da 0x358458f8ff90c52)) (q (w 0x3fbc2728fe50012 0x142c7db900f04b2 0x180c2e28eeb007a 0x17147758c908c53) (w 0x415c8a58be70c52 0x3f5c7f38cfc8c53 0x443a5f3c10700fa 0x42e27f3c90f0d06)))) (q (q (q (w 0x11140308e6f00d6 0xbbc7824fef8926 0x18a45a64ff985e2 0x3ab42f1803d0e5e) (w 0xe0c8798c48a05f 0x119c14285e320ee 0x40bc212849908ba 0x272c31486dca05f)) (q (w 0x40bc7568fd9007a 0x119c6399056a05f 0x452c7a2849908ba 0x3b640a850398e5e) (w 0x40e436e833d0296 0x3f647a2914b1a42 0x179c2f1803d0e5e 0x3c3c1274ed99d5a))) (q (q (w 0x41dc0038e6d04ca 0x3b641c28383205e 0x274482b4e6d8bc6 0x198c16d49d1852a) (w 0x172470889d10132 0x333424c84671cda 0x178c83b803d0e5e 0x3b641c28383205e)) (q (w 0x1bcc3fd8b6493a3 0x4872736c5c70b8a 0x3ab44e88e6d0ff6 0x1fee8a58ed90b8e) (w 0x29424e8c0a50ca5 0x16c48e88ef07fe 0x6cc1d688c10d06 0x29841288db50142)))))) (q (q (q (q (q (w 0x39c47a4915b0ca6 0x52407882ef052e 0x4874127898913a2 0x177c2e485c50de6) (w 0x34843fd80bd0bce 0xd7c39785e32296 0x16e2e383810706 0x340a480a50e49)) (q (w 0x16c27a84cf01a6 0x1fec83b85e70bbe 0x178c8a58d210b8a 0x16e2e383830e5e) (w 0x48b477282c722b5 0x2862e2924524e6 0x491405086271e91 0x16c27986fd20ae))) (q (q (w 0x171c2e2838307ee 0x1fec249849520ee 0x1cbc2f1914b1a42 0x1714329924480b7) (w 0x294397914b1a42 0xf436e84f302a2 0x1fec02d85e31fb2 0x39ba050d0570bce)) (q (w 0x16c7ec80a10daa 0x18a43fd85e320ee 0x28648f891c80b7 0x415a052c5c72289) (w 0x247e2e287fba45a 0x247c12782970ce5 0x1264233845d014a 0x2d3436e8289168e)))) (q (q (q (w 0xf466685e320ee 0xe1a052c6290e5e 0x247e2e385c9247e 0x21f2052cead0149) (w 0x216c47088f71f22 0x1ca44dc89b1286 0x28f24e8cee5165a 0x27449398607052e)) (q (w 0x90c1c3905705de 0x18a402d85e70b8a 0x48d430349d1814a 0x33c482b4a618b8e) (w 0xa2413d828114c2 0x29424989d1123e 0x17143978629199a 0x16c2f19077007a))) (q (q (w 0x23bc7d2888a814b 0x22a44ce886912be 0x35c0da8683123f 0x39bc27a849f099e) (w 0xf42e280bd0c52 0xcd483b85e70bbe 0x16c2e3837b0666 0x178c05283370b92)) (q (w 0x257c77f8906899f 0x1a0c454899d123a 0x189c15082dd00fa 0x2eb482b8f471daa) (w 0x12645a384690376 0xf42e280bd1396 0x9241af85e70bbe 0x172402d8333066a))))) (q (q (q (q (w 0x29419b86fd084a 0x29626785e30e5e 0x3d1416b826317fd 0x1cbc2f180a50e0a) (w 0x415c57c8f46899f 0x332227ac03d0b8a 0xa849228b2d1582 0x189c2e28ecf13be)) (q (w 0x13d412786070c7e 0x2943808705099e 0x183a267c72f0bc6 0xf646b48373056a) (w 0x1e9c2c783d70e1a 0x269c0cf83b7104a 0x3ec0f684a70ed6 0x233c0508d01120e))) (q (q (w 0x267448e886912be 0x3efc82a86831182 0x172401e85c7099e 0x29438086b700b6) (w 0x439405e872f0bc6 0xb0c62b405b8b8a 0x18a402d40a1858a 0x20cc0f6882e80b7)) (q (w 0x80c0f88850814b 0x3d5492e40a5814a 0x3bfc17a914b06be 0x267468089071702) (w 0x21fc04181f10d06 0x16c2e280bd23fe 0x230405e89ef007a 0x15c490344cf8b92)))) (q (q (q (w 0x1dac3b68a9914aa 0x15c643f883c89eb 0x202c3b8885519f9 0x17fc8728f250d3e) (w 0x26344778b011922 0x171c7df8975099e 0x20c82b85c9007a 0x163e34486830ae2)) (q (w 0xb9c3d38d6505f5 0x2abc70389a705c6 0x246c0f8836919fa 0x23b44658977020e) (w 0x3efc1c8803d238a 0x32448a545e38b8e 0x129c25490e50bc6 0x20c7df84cf0b1e))) (q (q (w 0x1a1c2e389750ae2 0x12a602d86831336 0x115e1248ac108ad 0x252c25485c523fd) (w 0x1a0c4be44a9817a 0x133e26780bd0952 0x49a22c7c1571125 0x3f247a345e3934e)) (q (w 0x20be01e85c520ae 0x21fe0b283b7072d 0xa3c4838d011989 0x43d448e865f151a) (w 0x21a44458fef01d2 0x1f443ed8c451866 0x1a7c40588090e9e 0x266c8728f25094e))))))) (q (q (q (q (q (q (w 0x415c4a8895f133a 0x184c7378683055a 0x2f44a5882f0bfe 0x179c02d84cf0926) (w 0xf42e385c50bbe 0x31c4367900280b7 0xbdc1b08054899f 0x11dc5cb45df84e2)) (q (w 0x179e2a281c308fa 0x3132417c0fb0a4a 0x2f223cac4890f2a 0x2a548724893811a) (w 0x23b630192809197 0x439248dca8f0735 0x1a6c18b44bf897e 0xc0618090e4862f))) (q (q (w 0x4392182c30521c9 0x1b248724307860e 0x1b3e36790e48d93 0x4392366c6cd21c9) (w 0x1abc87246b18d62 0x1ace35990e48d5f 0x1b6a301c60321c9 0x1a6c36e46db8d36)) (q (w 0x25d64fc90e48dbb 0x4392127c69b049d 0x1ab487246a98d52 0x1a9e35390e48d5b) (w 0x133218ac69b0629 0x1b1487244cd8d36 0x12d625a90e48d8b 0x439225cc4b921c9)))) (q (q (q (w 0x1a6c26344bd897a 0x132e34d84ca898f 0x4392262c4c521c9 0x1a6c18c44c38986) (w 0xc2e18590e48633 0xc4a36cc69b0db1 0x1b1c87243138d36 0xc3e18790e48d8f)) (q (w 0x1822186c30d21c9 0x2c9c87246098d36 0x274634d8b1892ef 0x2d32303c69b0c0d) (w 0x2de487249ef8d36 0x29865b390e493f3 0x4392547cb5121c9 0x1a6c6354a9598e2))) (q (q (w 0x2c9e63a90e49633 0x43924ddc9bb21c9 0x31cc87244e589ca 0x2d1e34d8c9e965b) (w 0x32525a6c69b1961 0x2d948724b518d36 0x2d9e68190e496cb 0x314a5bcc69b192d)) (q (w 0x1a6c5ad4b818d36 0x2eb66a590e496b7 0x43925e4cd1521c9 0x1a6c6574bff9b7e) (w 0x13e627c90e498a7 0x2cf261ecc3d21c9 0x366c8724b3d8d36 0x31ae34d8dc098af))))) (q (q (q (q (w 0x4392390c69b0e41 0x2a4c87248eb91d6 0x308661090e49527 0x3c925facbf521c9) (w 0x1a6c3db4c718d36 0x31ce63c90e48f6f 0x439258dc69b1635 0x3dfc8724c759f5e)) (q (w 0x325667590e498f3 0x439264bcdb721c9 0x3e148724c9f9f1a 0x32c67cb90e4995f) (w 0x123a662c69b1a7d 0x3cd4872448f8d36 0x29ee53d90e4999b 0x4392675d01721c9))) (q (q (w 0x3f948724bef97de 0x2ede5db90e49a07 0x439268ad00921c9 0x3f6c8724d3f9ab6) (w 0x332634d8cc89a97 0x43926add00b21c9 0x3d648724d65a1fe 0x36de87e90e49b37)) (q (w 0x4392493c69b124d 0x1a6c1ef4dbfa006 0x370673c90e487bf 0x406a736c69b1dcd) (w 0x33848724e798d36 0x3b5634d91a099c3 0x4592496c69b1259 0x1a6c2054ed98d36)))) (q (q (q (w 0x2fae34d8bea8817 0x4392772d18921c9 0x47bc87241a38346 0x317662e90e49dcf) (w 0x4392644c69b1911 0x34248724a3f947e 0x1aae35590e49a13 0x439212dc69b04b5)) (q (w 0x1a6c91549f193e2 0x2d5e5ab90e49dff 0x111a787c69b20e5 0x43ec87244478d36) (w 0x3cd634d92129e4b 0x439258fcb1f21c9 0x1a6c7a44a9f953e 0x310e62190e49e93))) (q (q (w 0x4392570cae121c9 0x1a6c9244c919922 0x3dfe34d91c69eb3 0x4392716ce2d21c9) (w 0x29148724ce999d2 0x15ae2b590e4948b 0x322a53eca7d21c9 0x1a6c2a34c8b8d36)) (q (w 0x3e167cf90e48a8f 0x32826cacd9521c9 0x34148724ca18d36 0x37ce34d8df29a0b) (w 0x4392165c2cb21c9 0x2bfc8724d619ac2 0x3e3634d91dc95ff 0x43927c8d27f21c9)))))) (q (q (q (q (q (w 0xf8c8724f979f52 0x142e28590e487c7 0xdc2278c69b09e1 0x4a1487243718d36) (w 0x279e4f390e49f3f 0x439238fc71f21c9 0x1b5c8724a119422 0x227644e90e48daf)) (q (w 0x182a60dcc1b21c9 0x1a6c4a2460b8d36 0x209e41390e4928b 0x2bc243ac69b10e9) (w 0x1b2c8724af18d36 0x211642290e48d97 0x43923a3c74721c9 0x1a6c66e4b6196c2))) (q (q (w 0x1be637c90e499bb 0x43924adc95b21c9 0x1bbc87247138e26 0x3bbe77790e48ddf) (w 0x439224dc69b0935 0x2a6c8724fa5a01e 0x386e34d8e1a9537 0x4392691c69b1a45)) (q (w 0x1a6c4b74ea39d46 0x3c4e78990e492df 0x43925fdcbfb21c9 0x27648724fa99f6e) (w 0x3ebe80090e493b3 0x4392314c62921c9 0x1a6c22b42ad855a 0x133e26790e488af)))) (q (q (q (w 0x46ca34dc8ed21c9 0x12a42fe48ed8b92 0x464c2fa44a98bee 0x3ede15583d88beb) (w 0x91419b861906a9 0x18543174fdb8492 0x88230ac8291312 0xfc432483810cce)) (q (w 0x2a94745844507d6 0x25c01685770312 0x314c11a8d7b12fa 0x197446582431b86) (w 0xb6416282c305de 0xb7c73f865f00ce 0x2552110c263052e 0x289435285d9094e))) (q (q (w 0xf743d387ad1032 0x6c455590cf157e 0x17340e58fbf0916 0x3540658c630b92) (w 0x17fc1108f731fda 0xb8417782c3058a 0x232c16f82d90cba 0x98c3978e7f052e)) (q (w 0xcac1af82f514de 0x40ac47e42219b86 0x1eb43cd8a25072a 0x368455583d70f4e) (w 0x10248c583eb0b7a 0x318c2e481cb1f7e 0xf76147872f1fda 0x40522dec9e5120d))))) (q (q (q (q (w 0x19c48624fe58aa2 0x38fc00650018cea 0xd6c667837f06f6 0x444a667c11d0012) (w 0x9948a55003812e 0x35144fb5003a006 0x1a1c45f4ca5994a 0x60c733906ea013)) (q (w 0x5fc801817b046a 0x402680190088307 0x1fbc1508c8b1089 0xd040c190032012) (w 0x37ac38d85c28fdf 0x6a45ba87310bd6 0x289c4b645eba252 0xb6417083d90916))) (q (q (w 0x1cc45bd851d1672 0x17ac733851b0a2a 0x37340f0868314de 0xebc2e781df0126) (w 0xd041d68cdd1b3e 0x1fbc08f81831ada 0x1634923904e944f 0x24cc1708a4124d6)) (q (w 0x18ac2f8851d05b2 0x181c398851b0a2a 0x243c2f58e671262 0x37340f085cf144e) (w 0xeb466e8d9f075e 0x47c0c18d6d0682 0x17ae8db90570fde 0x2ecc28a813f0445)))) (q (q (q (w 0x36c3988339034a 0xc3c47584c30526 0x24c6e685eb1a1a 0x173c3f7811f03be) (w 0xda4566413f8306 0x17ae72b88b2834b 0x35446a391730d09 0x400c09f85eb023e)) (q (w 0x26043f445eb8306 0x173c5459003097e 0x60c2f5917918d6 0x26244f391808fdf) (w 0x490c3988d831c8a 0xa7c6b68c6b012a 0x275c1f984429167 0x400c8bc88b30fde))) (q (q (w 0xeac0d3806f0326 0x2540c185cf14ea 0x2548fa85eb053e 0x17ac14f83ab075a) (w 0x35047b6406f8306 0x26148408e1d12b2 0x2ecc8278b150fd2 0x2bfc1e28c630e66)) (q (w 0x35b43f783af00de 0xa7c8018c6b0756 0x4540c19179012a 0x1be2e785eb1516) (w 0x60e17882ef0015 0x69e0be84c11b5d 0x413a1f9cdd71041 0x110e08a834f03f2)))))))) (q (q (q (q (q (q (q (w 0x374c1018b07001d 0x47c09284431856 0x3102101c1e10b9e 0x3a5411f823d05e6) (w 0x25404981e11846 0x46547284443812e 0xd3c29e851501ae 0x25c22190cf2352)) (q (w 0x7640ee8093012a 0x80e2e781e10406 0x415426f89570bbd 0x1454684849f0982) (w 0x2a52221c5cf0a86 0x408434385df0986 0x110c4c290d71306 0x1d3c51683d706d2))) (q (q (w 0x18043f687e10f5e 0x2a2411744438b9e 0x3d822f5c5cf1caa 0x2d123f7c7a7031a) (w 0xb6a410c24f0c4e 0x93c71448b39726 0x265a4acc2a311d7 0x17624c0c591206e)) (q (w 0x223c2c68c59026e 0x260c46a89711242 0x29ac69341379216 0x26162c685231a3e) (w 0x6466c98191036d 0xd3a4cbca5f0389 0x129c05849d7840e 0x1cd43c540b196ee)))) (q (q (q (w 0xa4c65049e7807a 0x101c12f8632944f 0x297e1f5912484bf 0x15e62bc84e116a1) (w 0xfdc535c4691711 0x5060a080ac9517 0x964178809305b9 0x441c02d8ff6959b)) (q (w 0x2ece2da8b989673 0x3a40d58e6f0be9 0x342616183ce98c7 0x17d26a0c3330711) (w 0x359c03b80a91732 0x2e4c7c040a98082 0x3fe467682dd05b6 0x318c0a44ced9e0a))) (q (q (w 0x3f72631c0771732 0xd7c5574dcd8436 0x4904233872a9baf 0x2c026f5c03d078e) (w 0x54c8754e518c06 0x9241e28b1a9cab 0x17862f089209caf 0x23f27b6c5b307ed)) (q (w 0x21e647a88790402 0x244a7c0cffd1069 0x489c4aa4df79bee 0x289458b85d91fbb) (w 0x400e3d387ad0f36 0x21ec2ec815d1ffd 0x400c1eb8f6f1226 0xda40ae89629edf))))) (q (q (q (q (w 0x1d3c58b8df7204a 0x3dbc53685d90fda 0x30443734a6d8682 0x193c26a4c1186d2) (w 0x1d6c3df880f0872 0xda41b380dd0eae 0x13419080bb094a 0x35242b3883508a6)) (q (w 0xe343d38199032e 0x1e7c3cd87650fb6 0x5741da83970f42 0x741a1404d85ee) (w 0x4744551401d868a 0x37620e8dd08177 0x65e2db89d71c15 0x16dc0cb8fe71229))) (q (q (w 0xc861038752832f 0xd3c1908ef11229 0x65e0cb80790643 0x8f220ec17f18d5) (w 0x91c7b68a1b1d76 0x10e62d7873503c2 0x387442181fd21b5 0x5fc77c841c89ab)) (q (w 0x65c0f08b690872 0x1d4e26a90cf007a 0x1d5e1e68b451cc1 0x1d6e08590df03b1) (w 0xe1436d87570872 0x10c651875304f6 0x13541238f6d0a9a 0xf439a819703c2)))) (q (q (q (w 0x3f42021d0cf0b5e 0x350473082479c4a 0x10e6120824505e6 0x3984123c2470481) (w 0x1cd421c91030672 0x10e612282f3007a 0x91419b833d2205 0x44c085843889ab)) (q (w 0x109c427811109aa 0x9347b6854d1436 0x1cd401e80430b5e 0x486c0f08197219e) (w 0x109c427811109aa 0x286c21281e1007a 0x16bc1268f6d0a9a 0x65c86787350086))) (q (q (w 0x9243ad823e8087 0x10e60028eba849b 0x2b240f1809514c5 0x9340048c170226) (w 0x286c2138ca30872 0x9241258f6d0a9a 0x1cd40cb81e10086 0x87c86785af007a)) (q (w 0x65e846814a8087 0x423c07780cd0d69 0x32ba077c4f3067a 0x2ffc6de8ee501a2) (w 0x92e75f8f0483c7 0x6d419780cb0629 0x3884464424d8752 0xc4a21cc095012e)))))) (q (q (q (q (q (w 0xe0c93944d5865a 0x17fc49d870116d6 0x4384218864f0d6e 0x2a6440285631bb2) (w 0x173449884a70e5e 0x52c0e78fa68a9b 0x39c69986d50676 0x1cbc38085c90b9a)) (q (w 0x24c75f8fe319da 0x52a2d7c72f0e0a 0x38dc08586dd01de 0x189c24b83f11726) (w 0x1c043828abd0b92 0x483c1ab44978e5e 0x65c5e047538226 0xcf465141978422))) (q (q (w 0x2ba09ec4f3027a 0xafc1608d99092e 0x3fe458982db05ba 0x1c1475f8abd1e0a) (w 0x54402081110ea6 0x1c040498197027a 0x415a15fc2110e5e 0xa9a160c5cd1e8e)) (q (w 0x3b4402f846f0cb6 0x24c16782c1015e 0xb0478190568583 0x1cbc3828d990c4e) (w 0x38a441082348583 0xcec1d482c1167a 0x1b241988d330daa 0x54402082bf0492)))) (q (q (q (w 0x42c0e78111027a 0x1c143808753032e 0x1cbc10880930b9e 0x22f4492801e827b) (w 0x415446886831262 0x44cc3418eae832f 0x22ea0cbcfbf032e 0x7fc2ec42bf8d72)) (q (w 0x7fe4b9884d1dc2 0x7fc1dc8b171aa1 0x1f74516874f0fc2 0x7fe2538d4902ba) (w 0x239c47e80fd1ec1 0x1f8462f8d268583 0xcee3ec8a2d14aa 0x158c23984791809))) (q (q (w 0x37121dcc4a70676 0x24c6bb915b1fc6 0x32fc50085e105c2 0x40c0848b8288df) (w 0x6345168f610ac6 0x11bc4c187a7094e 0xbdc1f9888f132a 0x148428f8a6911aa)) (q (w 0x17242e783b90a46 0xee2237c4a70d0e 0x11bc49083b98a46 0xbdc1db8ad488df) (w 0x11bc473891512e2 0xd7c2e483790706 0x8841274497894e 0x98c5328e290c2a))))) (q (q (q (q (w 0x173c5a6837d0226 0x1724237905c8443 0x46140db904c88df 0xb0c16281d10396) (w 0xb6416f865f03fe 0x173c5a28e7f1e92 0x7fe2e682970b92 0x13ce6ef8ad321c1)) (q (w 0x17fc0ff82511aa6 0x173492282971b16 0xe1482b85cf1f7e 0xd7c24b822108de) (w 0x8820ffc5cf1f7e 0x162c82e422186f2 0x47fc82185c903fe 0x288c44241ff8b9a))) (q (q (w 0x3d2417788b288df 0x125e2e780931fc6 0x20f465f8e491451 0x3eb41c1849723a6) (w 0xfcc43e846f1282 0x49ac25383b705ee 0x24cc48788e11286 0x8840ff89371262)) (q (w 0x3efc1af85c90b9a 0x7fe8d8834f0b9e 0x16f43388a052001 0x93a110c68320ae) (w 0xb7416c8fd7052e 0x17341108e1088df 0x88639783af0f1a 0x390c279c5ff09e5)))) (q (q (q (w 0x1a0c82b895f11de 0x17862e78fbf0b9a 0x18bc745900d049d 0x1bcc2f0825105be) (w 0x173416387270e56 0xd7c1c0822121e6 0xebc3c683850706 0x24c17945e18e5e)) (q (w 0x1e3411085e11e0a 0xe141c1872f075e 0x17862e686a28443 0x23bc1ea882d1bb1) (w 0x1adc341891d12be 0x178416382c30e4e 0xb1e2e6872f05c2 0x11bc721825109e5))) (q (q (w 0x1a8c82b895f11de 0x173411082c70d06 0xe042e78fbf06be 0x46c414c83850706) (w 0x301c0ea422183fe 0x158c0a9847308f2 0x259c253833b0aca 0x173c341896d12be)) (q (w 0x24c163c5cd0b92 0x145c4e585850422 0x3ed41618b1a8677 0x44c1318a650c2a) (w 0x1cbc140833b0712 0x98c2378e108677 0x2c6a279c37d08e7 0x43246ce8e830caa))))))) (q (q (q (q (w 0x1cbc3c684f30712 0x8c45ae886a8bc3 0x3ad4319809703a6 0xa1c6ce820b05ba) (w 0xe241e6827b0512 0x185213dc5cf1592 0x44c1318a6508de 0x173c2f0827b06fa)) (q (w 0xb6432a8c9a84f7 0x138e27184c68bc3 0x33dc32a864917ed 0x36c0e8816905b6) (w 0x42c2e485cf0b9a 0x39842f08265048e 0x92412285cf0e5e 0xcac809833509c6))) (q (q (w 0x9ec1998517066e 0x3efc2e6872f0676 0x7fc11082990b9e 0xf5c1c986a48443) (w 0x1f8432787af1032 0x2ed400f8a2f0fda 0xcee29184a71a3e 0x458c5e080712199)) (q (w 0x213a1c9c0931fc6 0xe4c0e7819b134a 0x24c49b8333066a 0xcd424b8f04866b) (w 0x24c5668c670082 0xcec0f091d30c4a 0x24dc1af861b0b0a 0x249445e85cd1262)))) (q (q (w 0xcd62e4890f1266 0x44c532820b09e1 0x3de41c4887d058a 0x9ec170828118b6) (w 0x250429183350a2e 0x173449885cf1f7e 0x9ee2e4890f1266 0x1ea466a85850a99)) (w 0x20f417583db20ae 0x19d424b8cb923a6 0x243c49b85c90e5e 0x335927a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,93702598165047054264844328),(15,1282437145588709876344517400990511179273355296),(30,16980386015),(33,9335047882586253582369),(37,2535548817783202240660741470543901),(38,20605366639579089140998808677160058909),(42,6368939089060312379133258705018920),(43,277328793864097631546246447120),(45,15101321425),(46,4462669911486872350414054800654482),(55,14429937823),(57,53199119357152700186869899),(60,2072801),(68,193138594659002634868287946758),(71,8191322730618527293575),(80,544757696995631995089851752600),(81,65288783350142316842197135),(82,711652313672458273),(84,564568665895151981096003018889),(88,299616249482075199291347124249),(91,279803768724115271212572344337),(92,708186330525489717430808944659),(93,1053965468710854689),(94,15101321294),(98,916177787583101432530488442964),(110,127008157278374),(112,41875063330742616552647318617246056595),(113,616563963369134864528970277043),(119,1103506163989913714),(123,1012654900665982928595003260938),(149,6715326496793754263686),(150,86871619780641),(155,5030592235064020652215315697631264),(158,616561545148385082071860846737),(159,968376734893293623),(160,537328847096122236276697055372),(162,5192853994423474757650843264295057),(179,129207784415405),(193,1026919682966429835),(197,623988277582909994478114914452),(198,3383607),(200,4462669911486872350414054800588938),(203,304929226564932314730192919285016281448480),(205,66800826086393288456257672),(207,27808651527870649867649046),(208,76473745627647470988599449),(209,121510666362994),(210,309521584070553915114050027549),(211,69823878784448972960481427),(214,129207449002171),(215,547232368480420023590592848008),(230,85222285762590),(241,68917110632761708053446770),(253,702645112270495777),(255,623991603494000031504645644312),(257,118208170827809),(258,123155504037921),(266,1013431972620615825),(271,86871888756769),(272,571995702627311251349794578456),(274,80273610948643),(277,113648177610738079072419930),(278,194620672491619),(279,91819019944070),(280,94018043199622),(281,98416089710726),(282,124804368777350),(285,14905419600110310195234),(286,92918531571846),(287,95117554827398),(288,99515601338502),(291,8670784962943738069126),(293,1049464069583896718),(294,544750443698991235197847158899),(295,15705333875),(297,1751956332824813574),(299,96768365830279),(301,1135043453391888462),(303,1044962121572753543),(308,1035927981128999046),(313,239478555724302879372056982676053456799775627191435274),(314,277330306866150144393750085666),(316,100617193595030),(317,344406966077647853339928891818228444676155),(326,11806974655895244832800),(328,2332739577330310856690096788619295),(332,10201194520),(339,1053944578930204810),(342,1859698),(345,390660774542806199975480254115423709274138),(347,517249969260297448407461202620828797698114),(351,37783396492984790827851801),(352,6288101630491383426676629151612953),(355,5030589751326035033516505133932623),(357,1139547609687761010),(363,1121499123901980838),(380,36272091640008663909163026),(381,2312442300355490579888528234397714),(384,100617462112370),(386,102816485367922),(387,99517816004722),(389,102816619585650),(390,100617327632498),(391,102816350888050),(392,544749839051600474697813344396),(393,837769598330101875),(394,819754100241612915),(395,837768498751094899),(396,837769598262722675),(400,123155772538913),(401,114859759342597481028821024),(402,7870367244415686452791706793541649),(410,1551071832379936233896482152670476130228722520822865395767),(422,128654941454504),(423,1245208),(425,828762947891413043),(427,1121496924475826326),(433,123617129618052973334986786),(440,332152148306820173905184291267144112472179),(442,11806461178465904492561),(453,136351858475160),(454,3449203),(463,11807051200049633951776),(476,309521584070576447958010224719),(477,8671010157771130781831),(494,849340352497485049274568808926335678647846234282925328346016442155058),(495,12618536779965616816195),(497,9445872513348709720178),(498,37783396492986988307562525),(500,14794739153262386675778),(503,12282380438),(505,37782326473739374294351901),(506,1139531116678127770),(511,711654510548230177),(512,921139219441970303187357958226),(517,569519521498012310903213572211),(520,10551929459065653248025),(526,842273196547858547),(533,564567458592767445992035500180),(534,16644907145),(538,1121523313090437255),(540,1008893737504464929),(545,145228433236881751255268856388550324829858022217219023097909477405),(547,579423041849184339849221587059),(551,10551947467966604615705),(555,8670879544584770527347),(556,57128423450335020332531856),(560,129207784546474),(566,85767209066555),(567,8523359629142704570483),(569,571997214817594442113709572211),(579,8265105198911530410065),(581,15033565265),(583,626472621691947254042764451955),(589,571997215223598474663392682099),(590,1103484724587069579),(592,85767141957691),(596,77379554481080113971855504),(598,8523395679382683443335),(599,12470512451469814947858),(600,1010262439420710375717817466898),(602,118211795902578),(604,120410819158130),(606,117112149532786),(607,120410953375858),(609,118211661160562),(610,120410684416114),(611,981902380739747955),(613,963886882650996851),(614,981901281160478835),(615,623996741871657937073822146674),(617,106690950599804599530684447),(618,851282596369686643),(619,633900564306638841349722792102),(621,6715331001493094449206),(622,136128400686889749762659555718424179056646),(623,12765583798204147130397),(626,124259109585010),(629,1135043461982658740),(630,455616342022563348727372857480),(633,4685801183785807470284802096308339),(634,710612342524821478048868286486),(636,77380440032892491400659058),(640,616563961856321681208038318158),(642,11812552719),(643,633900564306715415739608006825),(644,14564253847),(645,14967038066),(646,1153060607593226421),(648,66497856766229733121884193),(651,1139533316036698293),(664,1116976276981882958),(666,1121521666105204940),(674,710606902247952746125117874198),(675,76473229087284363451900019),(676,75263491412736369298186390),(677,103367400738063698075705419),(681,5030592243528309458705257524805780),(683,1117015867454570648),(684,5192910944804581848718746571702416),(685,74960116241692341310070841),(686,86871888822305),(693,1099002568859426930),(696,1179664),(700,67103500542411981167607923),(701,8302021236950171861131),(711,27808651527870649867673614),(713,123315045737123898500644930),(714,16617317571321613030285861654378921990),(716,8412557571358731739286),(719,8634085150470546735193),(722,1139536064883155144),(723,1026942225773822109),(724,9335110969269954388122),(727,338959124974646767040495694101386991181969),(730,8301958157414907936913),(732,1134992873239355453),(734,102265051283517),(735,309521584070553912365539541018),(736,29319845736435318991872026),(751,52174531574135881825911143057186021425),(753,10589489547030414426144),(754,9187577550726460014753),(755,240186967199484584104573526038),(757,7932852140254388469906),(762,1013430876934635680),(768,999917329071677587),(769,129208120270962),(770,15705358563),(771,15436898419),(772,1062974317032202355),(773,1666451723256750181),(774,981868287690743863),(775,277331515939561726010775109666),(778,8523206508404574322854),(779,76473745609628126824562869),(780,134702188298408),(782,4464575984432851640345),(785,26297162157928486757777430),(786,123155771932705),(788,15101321330),(796,13282160193960348811304),(797,13282196222757367775272),(800,7932924208294927843466),(801,9445854480807251746969),(802,85767141728287),(803,61574866001945),(804,136355079848104),(809,129204227285134),(817,1417387),(819,15101321329),(820,2535581007851665260734022372622370),(821,940939013525403965817992208413),(822,13429734148749316948012),(825,1058458625931321514),(827,9298226494914899878030),(828,8191178615430451437703),(829,1022573837773095336522956595222),(830,138554371571884),(834,1917158),(839,37783101264017565484982304),(840,36574175444400737622622240),(841,9150553435094935224454),(842,9150301219222755262584),(843,7708107968795989421022639869624376),(845,9445854491254625575026),(846,2535585955985303143781221217329166),(849,119858848432296),(851,134705409843314),(852,134705409581170),(853,77380439992346897661976690),(854,124808731189362),(855,134155586912370),(856,134155586650226),(857,134154512908402),(858,124258908258418),(863,13724918087124272185396),(864,2515308503280075497729613917339700),(865,10884029392041627942946),(866,139104933027954),(867,136905641074802),(868,136905640812658),(869,1139547609688113266),(870,139104664068210),(871,134704470073458),(875,1058472916428152946),(876,1135043461982355571),(877,1117027411990839411),(878,1135041810500321395),(879,1135043461982617780),(881,299616249518986732075724759071),(887,75264303281178883892330610),(892,9482747968403706896498),(899,60147638590542702428028950),(905,9482743470853809397874),(911,8671010164368401842290),(912,134705007009907),(913,571983612040409045366091284506),(914,11611021454),(925,14351864145614343323654),(926,11843201539279130345503),(927,14315123789751604543522),(928,74961665921321318558793817),(929,14942159955973048975366),(930,15089733908562725388294),(931,8338896712343852466290),(932,3449143),(933,3481969),(934,3514655),(935,3547451),(936,856730677555863145197710762062),(938,3547409),(940,1013428126947156118),(942,3514649),(943,3547417),(944,19647221500728248306376718),(945,3416349),(947,9482639882013656686742),(948,309517654212945806846964482062),(951,9445854496201354182809),(952,3547423),(953,12618009843415447429145),(954,75264044999740253589995677),(955,3187043),(956,14315123807345938333762),(957,3186983),(958,4612122915974116999197),(959,14647165200672710262850),(961,32040223802813787805122570),(962,12987070831177367224352),(964,103366643605651),(965,9445746397715736731805),(967,77380439947296056504737945),(968,2892087),(970,29319845682366284872990737),(972,3547447),(973,3383611),(974,1418681716881014806),(977,14020088512500852293692),(978,80273610948675),(983,3547457),(984,14942313105852063088706),(985,37887480728195765903539943364824760456),(986,711649014735487006),(987,76171477031524700146016371),(988,80273610948720),(989,15052993570294320398402),(990,1121530463204868153),(992,896308694488260742),(993,3383631),(995,3187027),(997,3383639),(999,284755528881373903497283764246),(1000,3514711),(1002,37783211921946417352228890),(1003,27808651491856696322809870),(1005,3514715),(1007,702641815480746012),(1012,68915671516474443612381318),(1013,86441553675610017862246425),(1015,11843327641718031310870),(1019,8117553796212875288733),(1021,129757540466897),(1023,633894217187867481260516696221),(1024,3579064710499651502097),(1025,1860111448459337810),(1026,3416435),(1027,284755830743754298146871984154),(1032,8276139231400080858977336694308914),(1033,3579060201952221806617),(1035,36574286124867380446691360),(1036,3383667),(1039,69823509818040105039192202),(1042,3416445),(1043,616567892599378012461369319538),(1044,1026919683100868776),(1047,29319661214943689786515481),(1050,11806208973589243494429),(1058,8670811972445465002098),(1060,128102769434758),(1063,7969808679346279465096),(1065,123155906789409),(1066,86871083188257),(1070,963870386419859479),(1074,15436283928),(1075,708172432527603088907829780506),(1078,1116979579208007713),(1082,69823805010982928859258995),(1084,1008908581581832225),(1087,94905288935630121780789279),(1091,8486340030308973068315),(1094,1157552112995606726),(1097,7453250304037310570635),(1098,1116992773749678110),(1101,623978001565770236149292228686),(1102,8671010171516301705330),(1105,77681896611942965835964563),(1107,9482747978299580276902),(1109,65288156192370657376477319),(1115,837749804301860922),(1116,80273610948672),(1117,4464634531228745654297),(1119,80273610948686),(1120,1294366),(1122,981864992377716826),(1124,1008886590141939808),(1125,1062978720179241074),(1126,9482576801379686523027),(1128,37222805897928568520630582733133504544),(1129,1292583126337929242),(1131,1022417731398590602),(1133,1134987379708313724),(1137,122601586999374),(1141,8634116675668878082163),(1142,9445746396616224661657),(1148,9150593984536695742522),(1152,9482599349617010401415),(1153,66497598520821549844570252),(1154,4462655047742850250367179798225035),(1156,986376289995956359),(1160,15975938816553603498016),(1163,8597025012095827361942),(1164,1035951070201561121),(1165,1400651923061030938),(1167,623987672972327153182689853522),(1171,931007081019790602812944941112),(1174,8191336271652905345139),(1183,309512515282083774287235506198),(1186,837770146072289395),(1187,4543799557756877142689200296312854),(1188,5801393134317497642352485331558432),(1189,15101321246),(1190,8486466127797655748697),(1191,12987516713378798632992),(1196,69823362059415187602063475),(1197,8338910223695779127410),(1198,15705260122),(1200,4543789635498434097596882393235481),(1203,1117015867252408409),(1204,9150422813657874776121),(1205,1053965468711075873),(1207,56829040619362911808916063675453464631),(1210,842271545871089778),(1211,986406529451376754),(1212,5756041752418271371295),(1214,12550856816),(1215,10604478497),(1216,9298212941232715047003),(1218,299616249703454172813558284317),(1220,124806650757288),(1221,11806461178467179749408),(1223,16644882552),(1224,16913318012),(1227,16624574865262352122691598),(1228,1139536065151049873),(1232,2031736),(1233,1884273),(1234,125359158403281),(1235,3383583),(1236,2629919),(1237,19647258430245742634549270),(1238,11437373169657520209951),(1239,15704391759),(1240,1117015863091658841),(1241,10551947470165694996502),(1242,1860019635412680746),(1243,3449209),(1244,123155906150433),(1245,1058473471284658290),(1246,15436873824),(1247,564565645203929936007949082760),(1248,26599578134303431016497166),(1249,36574286124865180886564896),(1250,12986944725439260139551),(1251,8412557571358731878550),(1252,127005875159091),(1253,12148154512),(1254,37782916774043986778521632),(1255,2892091),(1256,1103499570611110003),(1257,33853022344527157685223464),(1258,100617260703894),(1259,83569393803297),(1260,41210834812539132203867341071372566642),(1261,1026940026280878283),(1262,309521584070549424160954171448),(1263,129205166981262),(1264,101167351931015),(1265,981870488190722141),(1266,85769423659067),(1267,1139534415280119965),(1268,828762947153240211),(1269,1884224),(1270,8523395679932774555783),(1271,77380550735873281856536691),(1272,9482617366211925794930),(1273,10551947470165694996494),(1274,123155906691105),(1275,127558852731015),(1276,1017928977057505394),(1277,123705729663121),(1278,968374535870169230),(1279,11437526296992653131814),(1281,109962371203209),(1283,229),(1284,9482572284033613176921),(1285,2629947),(1286,1445688469694595114),(1287,309514328670813196232205615135),(1288,1017933924456882290),(1289,77379665184064755872301210),(1290,127558852821175),(1291,1139547609016713330),(1292,19647258394216945615552526),(1294,37783211944481459865616416),(1295,8191322730618527367321),(1296,8080642278820653785222),(1298,3514721),(1299,1139513522277163123),(1300,1445708812874547232),(1301,309520072249192106574746091552),(1302,3383643),(1303,29319845736440270149992480),(1304,12802558334100885135386),(1305,3416379),(1306,2580767),(1307,37783211917454912755327005),(1308,29319845686888028388589600),(1309,9482635345975483482145),(1310,127005875372202),(1311,571997215002210520882378014834),(1312,29319845722916825407553568),(1313,119311441690777),(1314,102816619053134),(1315,1670871199909281824),(1316,2629943),(1317,19647073926779507122053142),(1318,1032479775902164654429017956383),(1319,13651613032275862511698),(1320,16926990787607296603275286),(1321,12986944727638216368160),(1322,3449175),(1323,127008760848519),(1324,26599578080272879938953242),(1325,309521584070549423609117614102),(1326,2547999),(1327,1117015867454496920),(1328,8338928240844812271730),(1330,127005875388566),(1331,136354945843335),(1333,36890539538093969435535748832676757656),(1334,2765597333843794230010981265698049151793029152),(1335,64),(1336,1117019716349010086),(1337,8191345281051921670291),(1338,999887088878043275),(1339,1157512525945970835),(1340,8191196629828960985235),(1341,1139547609419415666),(1342,842273745968218226),(1343,103366643826827),(1344,8264983612170240573536),(1345,824241204979908742),(1346,842260551895662682),(1347,129205167063206),(1348,999886538786652299),(1349,310374409171433972647848710285868190089368),(1350,129758144315579),(1351,842273746773524594),(1352,18136064257745605194104854),(1353,1139547610090455154),(1354,623996741871657937073956601970),(1355,986406526632845459),(1356,3416411),(1357,1058472920119394418),(1358,12765664863547799822362),(1359,1139547610493419634),(1360,26599578080260235488075790),(1361,15704768542),(1362,127558852591799),(1363,127005875323022),(1364,15436333086),(1365,1135009371148263485),(1366,9482572292279950385241),(1367,19647110820264355939139598),(1368,15435685952),(1369,999917878961684615),(1370,12654858277971051143182),(1371,102816149545099),(1372,8191327264458348617875),(1373,9482639885309574332558),(1374,140754200338616),(1375,1135030266030686301),(1376,129206173802669),(1377,138554371612844),(1378,8191070527389791625366),(1379,968361341596418201),(1380,136351858475181),(1381,8634076146023963771018),(1382,127004935708817),(1383,1445724207648047164),(1384,41875063390166459185540506879612076179),(1387,65289669010057027776749704),(1388,102816753819802),(1389,96723215973969593341706272),(1390,842273747645980823),(1391,111611974123661),(1392,8671010166015588909170),(1393,9298275992726473170974),(1394,19647110820264355939172366),(1395,986375739971518528),(1396,455612715245090992391564951686),(1397,8265127720761850642528),(1398,9482468727633013293191),(1399,1053944578527314058),(1400,837770146273615987),(1401,19647258443765338347929626),(1402,990912328639144095),(1403,94002247012743191644733472),(1404,129207784399021),(1405,100616723685511),(1406,129207784136843),(1407,1139513520599122034),(1408,138554237534395),(1409,9529810983),(1410,129205167063182),(1411,8191322730068637261958),(1412,77380587606840682627948712),(1413,11806479218704145383456),(1414,309519768837001462063827255318),(1415,8191345281055680061587),(1416,1153060608667254965),(1417,12684992654),(1418,11409891470),(1419,11585073225236054728730),(1420,67103426741923787801411699),(1421,77380587624860026792214643),(1422,282280555275775397087943393298),(1423,5050884560279532621497785340199026),(1424,1693481561116835896),(1425,15975713602490528653344),(1426,8486502191235264069766),(1427,1139534964968824946),(1428,8412728729038447386839),(1429,702630265642000443),(1430,1062978720179503218),(1431,69823804853330552011546766),(1432,1026944424662982860),(1433,5192913422800612699231524658282647),(1434,5192861427202936655546904850555030),(1435,8670811988390262857882),(1436,77379665184064754865610897),(1437,136351858401432),(1439,1026944424931451080),(1440,13872496542762007986201),(1441,113643639274792352479641625),(1442,129203757637771),(1443,69823657419017042332819571),(1444,100616656593031),(1445,633894217187835956610196488337),(1446,8523233532200489115763),(1447,999886538987937931),(1448,67103500542410331765948531),(1449,9445746397715736666272),(1450,633900261816965557705260662936),(1451,842273747041992818),(1452,9445746396615218028701),(1453,77380587624860028940001395),(1454,119311374540934),(1455,12987016787981636993041),(1456,8191340775807120490610),(1457,999917328266371207),(1458,9003029041347177382002),(1459,8191327264456335057010),(1460,1013412731167121555),(1462,999917328870744214),(1463,1400655221998616608),(1464,284753715345052498618726211606),(1465,3579078226246335963158),(1466,999919527894032538),(1467,10551929440923711389721),(1468,8670983144970533838963),(1469,124807925784691),(1470,100617461899411),(1471,70730536107026071684268170),(1472,626472621950215185175605215347),(1474,127007620407462),(1475,1292566082363932698),(1476,4503239689706928515274841466798220),(1477,9187491980683735875734),(1478,4746648415922599919730864003055761),(1479,16926990841650492131688462),(1480,11806479192865420607517),(1482,109412682498185),(1483,29319698144468883111936022),(1484,1026944424662892697),(1485,309521584070549423609721593878),(1486,262466865186225991416331452422),(1487,9187537022178104402101),(1488,29319698112917294823981078),(1489,29319698112917294823981070),(1490,262474119589653374185372729350),(1491,10551803340134145040406),(1492,77379665184065855115468945),(1493,68916704768357243251392650),(1494,74962071826278523992588402),(1495,515043509127709532471063355532),(1496,12765709902292852490266),(1497,564568667998080806049184645265),(1498,29319845736440270149648410),(1499,1032495794575179479632694444058),(1500,1139539913509396685),(1501,999886538719543441),(1502,26297162157928485549760526),(1503,986376289995956366),(1504,5866758253904959512718),(1505,102815746965565),(1506,26296202859679909463449626),(1507,16926990841650492131721238),(1508,8191345281052122964082),(1509,12987052816778052313120),(1510,12987192428367373336655),(1511,66496823744058005826723980),(1512,8486502191785355919560),(1513,1589788262728417302),(1514,1116992773347090489),(1515,8191268687422998921355),(1516,999917878962176135),(1517,1544764912113598486),(1518,1121520017039089872),(1519,10551929453568162258970),(1520,8043618172539877081231),(1521,116010826260627),(1522,129207784259659),(1523,4685796232024100369847218736463903),(1524,9445854489055267061929),(1525,8523413677836462268531),(1526,1121523315976364201),(1527,1121520564311597170),(1528,8043744298621432561863),(1529,16711950558),(1530,8671014676764995158130),(1532,16980386014),(1533,9335174027361251942514),(1534,76473229073770815925461207),(1536,1013410532143898771),(1537,12765561280205473407007),(1540,8302034732902559989913),(1541,36574286156395326617550880),(1542,1062978719844090060),(1543,11585118263981107462186),(1544,36574286156377732552253472),(1545,1053944579198648486),(1546,1932094823784398922),(1548,65893320078456071998611591),(1549,71032915280008501645238386),(1550,10551893412126692425745),(1551,101167352135815),(1552,9298276030114096889970),(1553,968361891486474387),(1554,77380439978838847558844568),(1555,633900564749437275705580118194),(1556,37783211944482009621430304),(1557,999887088878067851),(1558,4612208486017445355549),(1559,16980386007),(1560,129205166858375),(1561,12765709898993713274909),(1562,1540340479806816278),(1563,284744042757759830836367278102),(1564,9445872510600199233693),(1565,1135036313882042570),(1566,9298217486069330952306),(1567,900817241917956230),(1568,96768433021074),(1569,8338932741693915963506),(1570,12618117929806504124441),(1571,348491185024837405443428870524907521572886),(1572,15839346858),(1573,277331515939597768003812868140),(1574,10551893412126692392977),(1575,309520072027714081350872203293),(1576,11437526291493953937430),(1577,6863013045421294633075),(1578,76473745668177670759317692),(1579,1121520564580032626),(1580,29319808829438023770046493),(1582,8412562077157113938034),(1584,37783175050993312446734415),(1585,4624946511013085029141205778276488),(1586,972895731106177177),(1587,1139536064882999453),(1588,11806461196059701379097),(1589,842273196212314227),(1590,1558361479949549659),(1591,1121523315976626377),(1592,1134973634403524720),(1593,1139534962686836850),(1594,1098993770350174322),(1595,1044962121573015718),(1596,1139547610493157490),(1597,17181663391),(1598,299610809352780439751368302624),(1599,8670969634721742708875),(1600,1819510327235371014),(1601,127008761258150),(1602,8707921675711766282354),(1603,8523395679932774531207),(1604,851280397144834163),(1605,6899902032168378056819),(1606,29319845686869884500394006),(1607,1855518784363036704),(1608,71032915325065942892241010),(1609,1139547610627408053),(1610,1121511768487010418),(1611,8338874179505261527154),(1612,8191183131674529751187),(1613,1117019716349247654),(1614,127008761004201),(1615,986406529921523826),(1616,9334894774494520754291),(1618,9150625510283239743623),(1619,37781108803955435071840270),(1620,16980582622),(1621,8191327264457543311495),(1622,37782916796570231252451357),(1623,8412701704137785655410),(1624,1139534963089514610),(1625,1441253589946597408),(1626,8523395679932774801543),(1627,1044962122311344342),(1628,1121521666105114777),(1629,1035927981665894568),(1630,12618117929805699014681),(1631,11806479192865622130720),(1632,75263749811297729922900116),(1633,11806479192865622065184),(1634,1135041810835865715),(1635,1139547609687875765),(1636,6936818044912748806259),(1637,3579060207452397232153),(1638,1139547609687883890),(1639,75264044810558279626416270),(1640,57124143269711187126960142),(1641,8744666513181148037259),(1642,9445872505652396794013),(1643,9445854489054595702953),(1644,65288746528717261354746001),(1645,1121523865061097589),(1646,950359589014364275),(1647,529893348768457662137108791310),(1648,1017933924591100018),(1649,9335174020214560358581),(1650,1067475172176052429),(1651,68916963058805820916039834),(1652,846779546565034098),(1653,9335110974215340597362),(1655,1040433231030558870),(1656,9298217483321491423404),(1657,68916963058801972490772634),(1658,64383048328715367900954771),(1660,123616834470152191827386402),(1661,93696068076206599713513494),(1662,10551929453568162258958),(1663,517249969341432039186687935647780430217282),(1664,981886980864598043),(1665,8338910223695174844530),(1666,1121520566325100658),(1667,12987016787981637378080),(1668,1135011022429913265),(1669,1040432681274564761),(1670,842266599142613106),(1671,1139539910891798685),(1672,12987052816778589241376),(1673,76472970792323388858949779),(1674,9335174026812368273522),(1675,1950091627960090650),(1676,127006882013353),(1677,1117019716349272262),(1678,35063091916325800731099158),(1679,12987052816778924843040),(1680,9445854489054595588249),(1681,633901773822844332282903625843),(1682,12618090910408166268950),(1683,12618090910408166268998),(1684,309521584070535900715876286496),(1685,981886983951990811),(1686,284753715345052483775252078606),(1687,8191178615430451511443),(1688,309514329630111447007919161370),(1689,1139547609419415733),(1690,9445872513348978311349),(1691,606662256222175263997708968090),(1692,1139539913039519931),(1693,16926990841650492131713038),(1694,118208171548817),(1695,1058472919582457970),(1696,1116996623853338792),(1697,8191178615430451503246),(1698,136355079987377),(1699,1040434330541932691),(1701,1121525515335049330),(1702,116009685147786),(1703,940940819941210074808477777952),(1704,1490998),(1705,12214460470),(1706,122606217510990),(1707,129205167079578),(1708,309514329630138468605683433504),(1709,9003029023752843591794),(1710,11843318655411644792849),(1711,1058448728715944075),(1712,8671010166015790235762),(1713,123615100291544634567647238),(1714,124257498996850),(1715,1026944424931295389),(1716,11806208973589042167833),(1717,1058448728917270685),(1718,102816485294234),(1719,62871485144761566481203340),(1720,29319808829438021958082586),(1721,819734300642762767),(1722,1058472918575620231),(1723,127005405356167),(1724,29319808829436374502596625),(1725,129205234262170),(1726,129205234262043),(1727,8523418181985845526698),(1728,981904030141407378),(1729,1035927981263011974),(1730,75264044999740253590356128),(1731,12654903332112488210463),(1732,999920078253801619),(1733,1135036313882017962),(1734,309521584070535900715809177632),(1735,1013412731167154318),(1736,1058470171877130378),(1737,8117414157133615882380),(1738,633900564269754368099884785778),(1739,1153060607593160877),(1741,71032915261992454740557938),(1742,127005405561001),(1743,103366643761299),(1744,544755278406032920444406988938),(1745,1058445429510029451),(1746,1008893188419747873),(1747,76472970805842434749694106),(1748,12765583798203610259485),(1749,8191327264457341853834),(1750,571996609764109550677930729494),(1751,69823878784448976383066262),(1752,9298217461877927280794),(1753,1135011021960126620),(1754,98416425255046),(1755,68916999776633239620542578),(1756,1053944578527420558),(1757,1035948325248360595),(1759,1099007517198532722),(1760,9335174024060434964594),(1761,127005942538390),(1762,80273879416966),(1763,981868288160776225),(1764,11806208973588706598929),(1765,138554371711148),(1766,77379665184065855182577809),(1767,6272586602631016144947),(1769,968361341193633816),(1770,12482895930),(1771,55915217450096557952253966),(1772,111829918476942290041921591),(1773,129204025663563),(1774,12483174458),(1775,11437499272096421175334),(1776,1049460773398061206),(1777,1445686270402904102),(1778,999887088878010503),(1779,127008760782983),(1780,8523395679932774949014),(1781,633901772974231063843463995545),(1782,10551893411576533925905),(1783,963870386017198219),(1784,828762947891486858),(1785,67103463626397585247453299),(1786,127008761258119),(1788,127005942538291),(1789,837756402579128347),(1790,837756402579406875),(1791,999887088878035079),(1792,12617969311018801094687),(1793,1139547610761617589),(1794,1058469622188712090),(1795,26296202859679909463449614),(1796,15033311328),(1797,1835104),(1798,12987070831177165439005),(1799,986376289995923603),(1800,1026919682899542184),(1801,3039585),(1802,1058449279075737739),(1803,103366643810474),(1804,103366643810477),(1805,36890498983180096093560860754773688435),(1806,98967590600768),(1807,100617260572807),(1809,8191196629278802469006),(1811,1042415336882693115867868577814),(1812,1040455773099180166),(1813,1058472919313989746),(1814,1058473471284396146),(1815,102816753819818),(1816,12416532649),(1817,999886538719502471),(1818,70125962426643834552836167),(1820,995415378779332754),(1821,65289410570967669760229511),(1822,8191178618729053544595),(1823,837764649587949706),(1824,1139539913509134509),(1825,139103993348269),(1826,102815948292238),(1827,66496823744058005491163275),(1828,6510223377),(1829,129205167136937),(1830,8265123232005697019962),(1831,1121523313359126711),(1832,1135036314217308274),(1833,999886538786676871),(1834,990912328101421083),(1835,77380587624860026725048435),(1836,1139547609419391129),(1837,1116971880478941265),(1838,15532676456459941634070),(1839,435806883542358030672054009992),(1841,55617118610871343442477204),(1842,465517444485211665817465389194),(1843,1058470171877269642),(1844,127008962789590),(1845,549710667370013839713662861458),(1846,71032730830600308893786227),(1847,1026944424327389329),(1848,11812397191),(1849,127005942538416),(1850,67708000341195045775777949),(1851,65893393987035604224016527),(1852,837770698042974323),(1853,8670969634721742692491),(1854,129758144512139),(1856,981871590654828571),(1858,65289410557456870878118033),(1859,1049465722005487786),(1860,842272646657925267),(1862,8191345281055680061597),(1863,1058472917166080071),(1864,136355079987368),(1865,15638143161),(1866,770202957992124550),(1867,136904701657257),(1868,77380587629362526907965612),(1869,8043744303020015943879),(1870,9482747978299311702166),(1871,117269494288334069109948482),(1872,8043694749126906568850),(1873,17181630578),(1874,136355079921832),(1875,37783211921949165929889821),(1876,1117015867252736089),(1877,1044962118284271751),(1878,14295900304),(1879,963853889651286094),(1880,9445854480806043885734),(1881,37783212025555599678210098),(1882,11812520075),(1883,1116971880478400527),(1884,941344690761965702),(1886,34760233285634986286137366),(1887,15637749902),(1888,819738702582046743),(1889,83566574952471),(1890,846779546430816403),(1891,846779546430857363),(1892,6899834472126720589958),(1893,1139534415481421978),(1894,76170591776981236353024093),(1895,134705946517685),(1897,77379665184064202157039770),(1898,77380550735860636666953843),(1899,77379665184062006355394720),(1900,7785363769252576936051),(1901,65288783476248604570755208),(1902,29319845686888028321480733),(1903,999919524135018579),(1905,702640713217220636),(1906,124255217016946),(1907,559616001109942325397215953010),(1908,8670951598329846628490),(1909,15772459226),(1910,8191178615430451536019),(1911,824250001945419890),(1913,11812429963),(1914,1117019716348870822),(1915,792721506018967691),(1916,8191178615430451511449),(1917,828762947421618314),(1918,824246153117810826),(1919,6863013045421898522739),(1920,1035952721482965170),(1921,1135036313881641130),(1922,1026919682631073934),(1923,1116991675178483832),(1924,129205234262192),(1925,8043492070650799120522),(1926,792724804486750352),(1927,837770147884507251),(1928,1013430877135913114),(1929,8597209682773582471282),(1930,711653962940539014),(1931,6899875010570680926342),(1932,117651435413527),(1933,1013426478417846350),(1934,8412728729038313152669),(1935,1117019716348993704),(1936,8412557571359201657000),(1937,1026919682631073959),(1938,68916815462319288170643570),(1939,1121523315372531878),(1940,215418191410521430734661664782),(1941,68915671624569631903293594),(1942,1058448727910523015),(1943,76473745596112928889045173),(1944,127005874397233),(1945,9335052420824926757018),(1946,6936818046562150465651),(1947,67708036968946073819349142),(1948,68916963067816319242567830),(1949,103367622207080622914215958),(1950,1040432130646302859),(1951,284753715308100461477128036381),(1952,11806956639297712128032),(1953,101167351849095),(1954,1153058407831904440),(1955,9298217483321491464364),(1956,8523359627492967194739),(1957,123155906756641),(1958,999919524538212491),(1959,195611150781955346336275677201),(1960,1135036313881682090),(1961,76473708517952455319961720),(1962,127005942538418),(1963,8412566580757278294173),(1964,8670951602177935810675),(1965,986391134543888539),(1966,1040449723772100767),(1967,1040455773099319430),(1968,11437499272096421175318),(1969,1022419932166848682),(1970,1121521114201645228),(1971,75263934305761714184126609),(1972,8670992149968684671127),(1973,10201473048),(1976,100616656593046),(1977,103366643785875),(1978,1026919682631098536),(1979,1134992874514653262),(1980,98967590600782),(1981,828762948898177171),(1982,8634062630273856782474),(1983,626465065610260106654147494003),(1984,2332638054761113460441623981957146),(1985,11811512359),(1986,842273745229897842),(1987,871587468889126070882539372576),(1988,123314123386405015691821122),(1989,343045836691113557031786570149865412763790),(1990,837769598262763635),(1991,11437373169657520111647),(1992,633900564417395876332702171250),(1993,10588822941716789379103),(1994,74961997971732838896312468),(1995,74962071826273025092026482),(1996,65289927079803932852248712),(1997,127005942538263),(1998,2398346975798534291481),(1999,77380439992355145341272178),(2000,968367938397724810),(2001,15705309280),(2002,8671010163816297185394),(2004,581901642158441217897450758258),(2005,8486213926217247629345),(2006,1121498023584800846),(2007,623996741871657931575458627698),(2008,1053941280395296847),(2009,1157543865919889555),(2010,130307631538349),(2011,11806208974138261200928),(2012,720663361889706119),(2013,14905473674646081077292),(2014,122408351372412926619615298),(2015,1753174),(2016,129207784661131),(2017,1040432681274515591),(2018,6863017558368784269427),(2019,1324114368828596230),(2020,1135036313882017965),(2021,136354945843383),(2022,71636972226331059042861204),(2023,999887088878043281),(2025,129207784308875),(2026,11611021451),(2027,1040455773099180175),(2028,1121530462734844057),(2029,134702456807590),(2030,8265123215508995792923),(2031,77379665184065851223122065),(2032,990912328639266843),(2033,716158662683549838),(2034,75263048690874751508447377),(2036,11140472847),(2037,20771215915288153484462606280588328994),(2038,86871284777103),(2039,37887561966790435457993549101581672593),(2040,117570471175457090184601610),(2041,73751411801025943633633433),(2042,1013430877135978650),(2043,77379665184065855450980497),(2044,1026919682966429838),(2045,12986944724889504055321),(2046,11843327642267988451354),(2050,19647258443769736931442730),(2051,4125806661722910743014263376384913609589063714),(2054,129206173704365),(2056,127005874282511),(2060,103916131229862),(2062,75264044999740250368745617),(2063,1058443230822129803),(2064,16644915320),(2065,1916992),(2067,1135011022027235484),(2068,6973711533059362496566),(2070,13651113095329869389874),(2072,43221496398194943306489878),(2073,10588822942266880737311),(2074,10551803340134145040398),(2077,3288653839),(2079,15436562490),(2080,11806208971389213605905),(2081,16912449615),(2082,2064508),(2083,9335079445721829810321),(2084,284755528844462396549617623062),(2085,68916852234211894783967389),(2086,10469629980),(2087,1277980),(2088,981904030141407387),(2089,12986944725439192760335),(2090,107),(2091,234),(2092,1004388484850630684),(2093,3579060206902842753046),(2094,15033172047),(2096,9664471121),(2097,136904701427881),(2098,633900564749405747211666915480),(2099,61579160985631),(2100,102815948218510),(2101,8043428987816060264527),(2103,128652659474566),(2104,100616656568462),(2106,9335174020214291865753),(2108,15385107038258567241778),(2110,7416487435122425118868),(2112,9335061411529963667552),(2114,1062978719373934731),(2115,828762946549137542),(2116,8412544060560386654376),(2117,9335083948771970334876),(2120,1134992875521056829),(2122,981870488190181403),(2123,9335079425928473149594),(2125,287236849089221411937397956634),(2126,981870485908709403),(2127,11437814554856864014358),(2128,206716307021912),(2129,846779545893945483),(2131,981871590655615111),(2132,69823878640316193571020947),(2133,986376289995858059),(2134,6383280598767641903238),(2136,981886983952621703),(2137,66498483964537087903039633),(2139,123152818774047),(2141,55617266144289887205113992),(2142,986374640459890766),(2143,62870046285209169762017416),(2144,127004733890631),(2145,8523413693229826498733),(2148,127008761127081),(2149,122601586933790),(2151,123155772473377),(2152,113643491624268673533354039),(2153,6973711525362110013470),(2154,6973711527561803710492),(2155,1116992768381034553),(2156,11806208973589243486237),(2158,98967590600816),(2160,111829881506892948957519927),(2161,123155906428961),(2163,1499303),(2164,6789122479188201341017),(2167,9335110969819709972653),(2168,76471457997153916479946886),(2169,1026919682966642856),(2170,76171071383316655280201876),(2171,10551974491763392094230),(2176,8117283551094550700171),(2178,8670956114573656211590),(2181,5192923331459341321992208565862552),(2182,61579160985625),(2183,83570400698401),(2184,37781108803955435071840278),(2186,1139547609419407541),(2187,842259452384034928),(2188,1134992875521319005),(2189,968376734893449369),(2192,67102319806644185816260750),(2195,1022435325195247754),(2197,614085967522769794793001386134),(2198,86446239720617418101612566),(2199,12654984380961251581974),(2200,3579082724898160984081),(2201,963853890657984601),(2202,7895909108658951888924),(2203,824252750724522122),(2204,986388934446801043),(2205,435805674616520401644369838214),(2207,8191178614880561422481),(2208,77379665184064755402530961),(2209,69823878815973622005727400),(2211,1058440481707704459),(2212,842273747645841542),(2213,230),(2214,7896012694752607789190),(2215,1026923531458568331),(2217,8486484127351483146333),(2218,11584825526706189361181),(2220,968374535333167216),(2222,1135036308512653446),(2223,6383294109016499798150),(2224,1139534415279677597),(2225,56825306493165181198278796),(2227,842260551895662620),(2228,284755528844466903997535723542),(2229,103371201321300479883870230),(2230,64986551913254707258335368),(2231,8191300207120281772121),(2232,284752808613717738307371589654),(2234,5829828728713110102049),(2237,9150427321111833264248),(2238,8191178614880561479833),(2239,118209782292633),(2240,138554237534347),(2242,121510666264714),(2247,47153494035810483368894497),(2248,9335065933273478963345),(2252,120409074057355),(2253,8634076146022420242579),(2254,65289853522512868277403784),(2255,9150409306712719835270),(2257,702645114417717281),(2258,1022419930287661190),(2259,684613669787197518),(2261,684626315714240545),(2262,9150625516328473149574),(2264,1523770),(2266,842260551895662704),(2267,1532075),(2268,71032730830567869609361547),(2269,534854175943384603354314457224),(2270,15704997946),(2271,136351656902713),(2272,1917007),(2273,999917878961627271),(2274,16913350780),(2276,128653330079772),(2278,27808651527885493341773846),(2279,37783396411922745173434393),(2281,123154966626337),(2282,284752808613717738307371589657),(2283,8375673092610127626397),(2284,127008761372807),(2285,571996609764109550677863374870),(2287,1785946),(2288,138555109933278),(2289,16643981391),(2290,119853277724753),(2291,833266547921461360),(2292,86871082909729),(2293,127008761233591),(2296,842259452384034894),(2297,968361341193633856),(2299,14967038048),(2300,986375740105891990),(2301,8265145765399077544083),(2302,284752505349182113926925770781),(2303,14630469711),(2304,11806758473767282212896),(2305,102815814008966),(2306,1008892085954682913),(2307,12765664862997775466522),(2309,9335174027361587495093),(2310,2398324453952106733582),(2315,837732760126152755),(2318,1044962122311319761),(2319,1139535512979595432),(2320,11843354666614263267366),(2321,11437499272096353927190),(2322,12618009843414642122777),(2324,119860459298963),(2326,1062978719844090065),(2327,2398324453952576544793),(2328,77380440032882043422941354),(2329,136901480022185),(2332,136351656296505),(2334,9335065933273747759264),(2336,9335065933272942092441),(2337,129205167005838),(2338,1058465771280498856),(2339,1139513521471742109),(2341,2398324455051618361358),(2342,56826413324833400558870668),(2343,11141234737),(2344,1008923974476628057),(2345,29319845736435318991872029),(2346,1058470171877269673),(2348,67707963312575267686416417),(2349,136346958503991),(2350,136351656575033),(2351,96718677800160054364004384),(2352,37781330205429360616488985),(2353,129204227285131),(2355,11342585991),(2357,1135026959375114318),(2358,64987511238522682488291475),(2359,11812282503),(2360,8191178614880561406087),(2361,1058470170803470504),(2362,284753715308100463677694885914),(2363,100617461899402),(2364,9187523509180333392056),(2365,9187478466036227055766),(2366,1135009371148230714),(2369,65287861012938631364616327),(2371,15435956303),(2372,9150296712868308394014),(2374,56826413324833400894414988),(2375,37783396492986988307603485),(2376,36574286205931623916429337),(2377,1121530462734835865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189443e858d0099 0xe041c188e1066a 0x243c42d827b1f5a 0x1c2411089311266) (w 0x173c7df91b103fe 0x1361af85cd0b92 0x10c41d58ac120ad 0x28b42b2856302a6)) (q (w 0x7fe14992010f4e 0x43246ce82a1049d 0x49ac0ff42218502 0x24c41e183c50c4a) (w 0x2a9a0ffc90f1266 0x7fc66483ab03a2 0x129c2e48f790526 0x7fe6aa85cd1262))) (q (q (w 0x148c3128d7110f9 0x2b644a0815302da 0x129c11081ff0706 0x24c44998d5510b6) (w 0x1341af85cd0b92 0x161428b8abe83ff 0x9243978d2284f7 0xcd671782a10666)) (q (w 0x45ec46d83b91509 0x173c2e491fb1502 0x93c13d833514ce 0x3efc53f816d0542) (w 0xccc1958ad91c5e 0x17242e685cf0706 0x29941d18aa684f7 0xa4c1508fb0866b)))) (q (q (q (w 0xb6c8138f348677 0x289c782433b8676 0x74419a833b2116 0x8842e6816d039e) (w 0x425a19ac27b0b92 0xa344a74393a116 0x1e5c0c68a250f4e 0x27bc28e8d510686)) (q (w 0x115c313844507e2 0x433c12890571cce 0x36cc1e8809308de 0x173439783930676) (w 0xeb417a83ab06be 0x31ac13d82210712 0xcee2e783350b92 0xf0c4c48e690019))) (q (q (w 0x8842e783150676 0xcd41d583ad04f6 0x28f416186148677 0xeb41d5833b04c6) (w 0xcd619a827b0442 0xa4c4c48e691ee9 0x173c110827b066a 0x13602681ff0532)) (q (w 0x28bc3f087cb0a95 0x8b20ffc4a70bae 0x1ddc40684010d0e 0x182c1fd8e9f07d2) (w 0x1f2c40c8d2707be 0x3efc25386e10c36 0x9ee2c485870b16 0x32dc4c48acd0915))))) (q (q (q (q (w 0x1cbc2e485cf0e0a 0xcd431f90dc866b 0x341c2ed899d198e 0x16142c5827b0fc2) (w 0x173c7df85cd03fe 0x1a0c630899c84f7 0x3efc13d82931942 0x25b44af85cf1a16)) (q (w 0x9ee34185c90b9a 0x2af410885af0279 0x289c86e413d8e5e 0x200c6c543358da6) (w 0x176482b87e10542 0x1adc19a899d0b16 0x122c8ff84a70d06 0x17342e78fbf0b92))) (q (q (w 0x1c04690813d20ba 0x1cbc685827b0a3a 0x289c7bc427b8b92 0x3b3c66443358da6) (w 0x28ac82b83af0542 0x25c921433b8d6e 0x418c74b8b5d049e 0xd0e2e7872f1a42)) (q (w 0xbac19d83351285 0x2c249354335927a 0xa8423081ad003e 0x147465c905720aa) (w 0x24c455e83350e02 0x7a19ac925117a 0x22f4498926b20aa 0x19bc74c401f924a)))) (q (q (q (w 0x3de400f83c11c06 0x4f4834851d1972 0xd0c19a883d0126 0x2af413d8933121e) (w 0x3efc2e6872f0c36 0x7e2e785c91a16 0x148c13dc6911279 0x24cc48792391282)) (q (w 0xcd62e78fbf0b92 0x299c13289df049d 0x398c179433b812e 0xb6404981cb0586) (w 0x154a1c9c2a113be 0x2b0472284450396 0x32c1c982591e46 0x42c6cf8d6d075a))) (q (q (w 0xa84733823523f6 0x17242e785cd1dd6 0x7c19d90570727 0x475a00fcd0b083a) (w 0x433c4e58d7b0686 0x25c04981d10726 0xa8400f89df05b2 0x10742e690571cce)) (q (w 0x331200fc5c91a16 0x1bfc3828b9f212e 0x8bc1c991fb1b3e 0x7c12c862704ca) (w 0x415c77582a11cce 0x10742e785cd0e5e 0x22e200fc5c91a16 0x7c1a7433ba31e)))))) (q (q (q (q (q (w 0x40c5d2401f809a 0xe3427f90e10212 0x1e7c21b84790fa2 0x129c1cd92750f42) (w 0x384c870434385ee 0x432c2e691fe8727 0x47fc86543a3837a 0x241c62c888a8773)) (q (w 0xfa6343834287bf 0x24cc47e88e71fba 0x237a200c8c71252 0xe6c1cc82f7076a) (w 0x57426f87dd0e9e 0x129c82791b10733 0x125e200828f1f7e 0x342c2e6861b051e))) (q (q (w 0x3efc1d1804d0b92 0x138e2e78133003e 0x390c6c544f18416 0x1c1417990570c4e) (w 0x11e447b45178e5e 0x26142918c59145e 0x4da2a5c58d094e 0x7fc47b454d9cb6)) (q (w 0x153428b851d18b2 0x163416d84a70a96 0x1342e6854ba09e 0x173c099801f1f7e) (w 0xb7c10581e10746 0x17240e584f1162a 0xed47fe8dc88a9b 0x239c42088831fba)))) (q (q (q (w 0xb842a6891511fa 0x72c10584f105b6 0x1724685801f0b9a 0x382a278c133009a) (w 0x147428b454d8b92 0xd243cb87d11a4a 0x5ac0ea851781e2 0x3f8c1288265045e)) (q (w 0x1342e682df162a 0xe8c2e781331f7e 0x272c189455389e2 0x36c2a484c68b5f) (w 0x173c2e6810b01be 0x131e11a8e2881b7 0x173c04b809505a6 0x75412885168a93))) (q (q (w 0x36c2a482df162a 0xe8c2e78fbf0b9a 0x7c68585af09e2 0x154a06dc133009a) (w 0x152a06dc0db03a2 0x3efc2e682df162a 0x4cc00f804d0b9e 0x1724867854d0746)) (q (w 0x1f6c26f904e8a2f 0x38a42ff90e11012 0x173460c851705a6 0x7c7df83a3094e) (w 0x153427885cf0266 0x51c06e8c3e8a2f 0xb4c2a480df0296 0x2bda2a5c09703a6))))) (q (q (q (q (w 0xda44ff82090912 0x3c45f88b90a46 0x26822a9c16b0d2a 0x1f4469285af8a46) (w 0x75407883490f2e 0x3f8c12882650aa6 0x145c06d854b05be 0xe8c02685c905ee)) (q (w 0x13c42e781331f7e 0x354206dc54d05c2 0x36c099804d1a16 0x36e099801f2362) (w 0x46c228bc9591b89 0x43ca2a5c133003e 0x52c0a780e70076 0x349c86086a48077))) (q (q (w 0xe6c3a787d31016 0x129c28e8d5105ee 0x63c01d85168aa7 0x3bac2a9814b0192) (w 0x7540a98069054e 0x3efc0268d0b0b9a 0xe8c2e78133003e 0xaec16882cf051e)) (q (w 0x42c08885168077 0xb3c168854b0076 0xee27885cf01b6 0x6c40d98e750089) (w 0xa5400580e71db6 0x1342e6822f00be 0x73c08584f10266 0x74c16e82590222)))) (q (q (q (w 0x2f6a02fc5c90076 0x14746a88d2505ee 0xb463098e6881b7 0x21f43ef82a32391) (w 0xa3c25384010732 0x3e8c29190208a97 0xa5c7f992448aa7 0x40b41d786b70aa6)) (q (w 0x28cc4028d25072a 0xd243cb87930fa2 0x4f46a8828f05ee 0x186c06d854b00be) (w 0xe8c7df82d10b9a 0x342c00f8f8d01e2 0x9641288133009a 0x42c0e981110a2e))) (q (q (w 0x46f202fc5c90b9e 0x44402f88b70546 0x17e099801f0216 0xec0a7926f1091) (w 0x1cbc09e870509e2 0x152e099804d1a16 0xec1088035029d 0x13404b826505ba)) (q (w 0x37c24b45538266 0xec0a58ef70462 0x342c2e6861b09e2 0x7c7df804d0b92) (w 0xa3c1d185cf0266 0x8c224bc05f0aa6 0x2f040a580690192 0x154c24b82110126))))))) (q (q (q (q (q (q (w 0x125e02f8133009a 0x22fc11287a507d1 0x21cc1f44225916e 0x49d41cc83e110fa) (w 0x39345da4399894e 0x5a4200839910f2 0x129c0a98069044a 0x21243194399851e)) (q (w 0x37c04982d5028e 0x7fa1f0c20b1fc6 0x23dc47e88791c9a 0xfa60498bc083ff) (w 0x138c77b83e10469 0xec0ea82d51fae 0x2d741cc83e909e2 0x7c7df85cd0c36))) (q (q (w 0x147402f83a30b9e 0x172468584971aa2 0x30621ccc133009a 0x3fe410880352176) (w 0x25c13282dd0076 0xb442e6805f0732 0x4cc00f804d0b9e 0x25c13282de80bf)) (q (w 0x3f8c0b5822e8733 0x16f451884de87c3 0x1006483888b11de 0x18942508a4721c1) (w 0x1a0c48788f711c2 0x415c57e85ff0802 0x316224bc153094e 0x189443e80c921d2)))) (q (q (q (w 0x125c341818f11ee 0x54c1f08e0b0802 0x32610884a71782 0x373c84e84a11521) (w 0x10021f0c8f711c2 0x413224bc4a70d06 0x3efc24b8dd502ba 0x17241f08e0b0b9e)) (q (w 0x36c6ea43e18b9a 0x6cc2c282c681b7 0x36c09e8edb014e 0xb7c12885cf1f7e) (w 0x29e07382db0422 0x1e5c21885851829 0x8bc1a488932202 0x39c05388e11b9e))) (q (q (w 0x3c408581cf07c2 0xb8401d8ff90192 0x173416f82db04a2 0x129c0268d0b05a2) (w 0x4cc00f8fbf0746 0x172402f83990b9e 0x11640738e64814f 0x42b470840c98492)) (q (w 0xb640e880950192 0x24c0e581d315d2 0x413c62c8e0a8193 0x129c28e81ff01b7) (w 0x148c06d413d9f7e 0x122c09b8e0b2362 0x324867813d0a96 0x24c0e9803b1b3a))))) (q (q (q (q (w 0x129c02f8399014e 0x13400f8fbf0746 0xb442e685c90266 0x16340cb401f8b9e) (w 0x129c06d8e0b226a 0xee8d883b91f7e 0x432a026c2050c36 0x17e771916920d6)) (q (w 0x244c306891112b9 0x17c2ed90490fda 0x24443e9405f81fa 0x239c4b78fa306ce) (w 0x29e7df8205122a 0x814053805f1aa1 0x3824928405f9f7e 0x1341a7805f0a4a))) (q (q (w 0x17342e781bd1f7e 0x24ca026c5c9003e 0x4944341805f9d5e 0x36e16884728193) (w 0x3ad4195913706b9 0x4de1318e73147a 0x2a941e68b1b07b9 0xa2411082f50196)) (q (w 0x27548cf824f0caa 0x7447eb81371c22 0x11bc1af9137012e 0x39cc51e8eb505ba) (w 0xb442e6872f04c6 0x134537801f0b9e 0x98c75880da827b 0x173c397813d19ae)))) (q (q (q (w 0x173c7df404d809a 0x173c09b80da827b 0x293c25383b8826f 0x28f475a8c9b226e) (w 0x17342e781bd04c6 0x122c2ed87e11032 0x382c2e4801f040a 0x335c09b41cb8b92)) (q (w 0x1cbc09e80c90396 0x72e2e4801f0b9e 0xa840e9c24f1fad 0x415a0ffc2d905ba) (w 0x9647ab82c79af6 0x134168816d03fe 0x3dac760404d8b9e 0x1f943e58e270ee6))) (q (q (w 0x35442ed82f70fc2 0x3094313848b2362 0xe8e102872f04b2 0x46c46a883930bb5) (w 0xb747eb85ff0916 0x3efc10284a70746 0x3d843c885da8727 0x23ec41f80fd0912)) (q (w 0x2394865885f0c1a 0x17340de804d0726 0x3efc2e4801f040a 0x44ca026c1cb0b9e) (w 0x19ea1c9c05f0d06 0x3efc472822b01fa 0x1f944db87e1237e 0x8ac76090488457)))))) (q (q (q (q (q (w 0x3efc34184890bb6 0x1f3c2c28c468457 0x129c63080fd109a 0x20fc42588371076) (w 0x3efc39782990456 0xe4c0268335237e 0x172400f82050b9a 0xb02026c1cb0b9e)) (q (w 0x25bc3e980a70f32 0x3efc473891506ce 0x1a0c92840a790c2 0x17340268933014e) (w 0x173c0e585c9003e 0x3d8414688fa809b 0x41248b5860d12ba 0x1fb43cc87af01fa))) (q (q (w 0x72e2ed87e10f96 0x3efc6a880a7069e 0x122c28e82050b9a 0x172400f85cf009a) (w 0x39cc1bf8136814f 0x173c0268557014e 0x322026c5c9003e 0x29e00f85cf0b92)) (q (w 0x4de3d78cb31b85 0x41243f680f11d82 0x257c434891d0bb6 0x4dc470422b92da) (w 0x41240e587ed01e2 0x24cc487885b0bb6 0x4f411586831262 0x8142e785cd0916)))) (q (q (q (w 0x13417085c9003e 0x8d4733404d814e 0x299c12040a79aea 0x3b1c053824f1926) (w 0x3fe42e6841d0782 0x13404985cf05a2 0x784106803a826f 0x17242e785cd037a)) (q (w 0xee190803a827b 0x319c5c280390335 0xe6453386551622 0x1cbc82b824104ca) (w 0x5ac04982d11ff2 0x7c026803b02d2 0x186c2e685cf0b92 0x19541cc419b837a))) (q (q (w 0x320c63341cb846a 0x1c9c0e58d91059e 0x66c64986d319c6 0xec1e4816b02d2) (w 0x6f409b813d03aa 0x17242e6872f0c36 0x173c1688ff9003e 0x18d209bc04d0126)) (q (w 0x33c416780771ade 0x4f61778f511e8e 0xd3c3cf80fd1cb9 0x43820cdc2f70736) (w 0xe6c306879f071a 0xa3c6a882f70336 0x17342ff82350732 0x66e2e78fbf003e))))) (q (q (q (q (w 0x66c0e5c13d20ad 0x5b40b581692362 0x173410681d502a6 0x4dc0268093003e) (w 0x2afc0cb8e0a8337 0x186c09b819b0642 0x173c00f85c90b9a 0x2afc0cb8fa2826f)) (q (w 0xf047638240832f 0x41a45828f75032e 0x6f4190803b156e 0xb6c2e485cf0b9a) (w 0x89446241978126 0x54c0b6816909b6 0x173410681d51dee 0xb6c14785cf1f7e))) (q (q (w 0x4dc6bb81970126 0x173c00f82d10c36 0x280a09bc04d159a 0x44ec72f807b07d6) (w 0x1ee6bb82dd22be 0xa840cbc24f165d 0x3fe401d8d6d059e 0x173430d81bd00f6)) (q (w 0x2b3404982d10b92 0x37bc0e781c9009a 0xee00f85cf026e 0x1340498d6b032d) (w 0xbdc75e83b880f7 0x65e7df851d1aa2 0x28946e391e50bb5 0xbdc3cb89471d7a)))) (q (q (q (w 0x3aa48df8d511ec2 0x25920cdd1b11f7e 0x244c6e3860d161a 0x3af4292834e844b) (w 0x382c6a882f7044a 0x19540cb819b2416 0x46c47df81bd0bfe 0x8962e785c90b9a)) (q (w 0x320c1e48c671a69 0xa9c1128c9b027a 0x173439782df00f6 0x4dc6f781c901e2) (w 0xb447fc803b003e 0x13417780930b9e 0x4f60cb8c2480f7 0x319c6c8863d0bfe))) (q (q (w 0xf2436987291926 0x4f20cbc2d10e5e 0x72c39785ff0c4e 0x3fe46f780f1032e) (w 0x364209ec2cf05a2 0x66c82b81978bfe 0xb3c6b691b1027a 0x17240de8ff900f6)) (q (w 0x2b3404982d10b9a 0x73c0e480f1009a 0x7c2e781371bde 0x1c7419f407b8076) (w 0x3e2c32d83c9036a 0x31c0e780f1044a 0x44ec03b844501a2 0x3dd474482a70b9a)))))))) (q (q (q (q (q (q (q (w 0x4bc01d82d1159a 0xb6c0e48d7722be 0x37bc026809300f6 0x7c1c585cf026e) (w 0x18f46338ce2827b 0x4f46788b330792 0x1dc74482a7044a 0x4bc8af913b1eea)) (q (w 0xec03d8d7705b6 0x4dc07881c91bde 0x17343978093159a 0x13400f85cf05a2) (w 0xdec7b291428077 0x145a03dc2d106fe 0x333c03d8efb0006 0xb7c2e78f4905a2))) (q (q (w 0x134049803b04c6 0x37c477e8cee825f 0x4bc78f824f0546 0x2b347a482df1e0a) (w 0x173c16882630126 0x3bea026c03b009a 0x2cdc5a28f6302f6 0x1ccc7e5824f0542)) (q (w 0x4be02682630e62 0x4de1508399098d 0x93c77a8a670479 0x3d8c83e4137826e) (w 0x487c68c8f370812 0xb649238db50196 0x93c1508d571af6 0x4dc002817b1c52)))) (q (q (q (w 0x1ccc39a812f083a 0x1a4209bc04d0e62 0x38742ad90dd0402 0x3d4c82790810e82) (w 0x1cd49238d9f1ada 0x3c1a09ec17b0e66 0x78470e90dd0d22 0x3aa48df83c12102)) (q (w 0xb54711912103b6 0x1ccc39a817b027a 0x4dc12c8265045e 0x4bc20e804d0e62) (w 0x367c16a9120825f 0x175c705413782f6 0x41ba09ec7ad144a 0x19fc928419b82f6))) (q (q (w 0xfb436e87028393 0x83c5ae84090e72 0x26240ec82851a32 0x355c6b68db11b6a) (w 0x8d4398817b1ec6 0x25c0268e29049e 0x72e09782d9012a 0x25c0e582a111d5)) (q (w 0xe94181822e8397 0x25404b8f090336 0x36c2112c2d305aa 0x26048e2422b9e2e) (w 0x8ac0cd8d6c854f 0xb4479182251eae 0x72c12c82d505a6 0x4bc04b80950126))))) (q (q (q (q (w 0x72e58290568337 0x357c6d883991d91 0x89681182a113be 0x5fc1d083991b89) (w 0x466c223422b82f6 0x1e8c153895d2332 0x47141ec87a9104a 0xb841128d572042)) (q (w 0xebc1df832d0396 0x8ac0ed81e103be 0x258443141cb809a 0x38743db8f071e0a) (w 0x8949219056844b 0x72c1e88d8f0416 0xebc11581db03c2 0xe6411741cb809a))) (q (q (w 0xa844ef8e15026e 0x1340e59057026f 0x27ba097c12f0336 0x35b20e5c3ed0c7a) (w 0x490c09b8f230456 0x415c02682a113be 0x248a09bc19b05a2 0x3192112caab1656)) (q (w 0x168c746422b8a7a 0x148c34842a78b8a 0x4a44a242c186d2 0xb4e503899885a3) (w 0x234a196d1751191 0x391a19ac9b302ca 0x89493e438b842e 0xe4e6c384fa844b)))) (q (q (q (w 0x45721d0c1f11171 0x15bc71c43a38e6a 0xee61058c2a874b 0x2d421e0c4cd0345) (w 0xfda1e6c3f10876 0x281c4ed43dd940e 0xfde5038a1287c3 0x2cc2223ca070b49)) (q (w 0x281c59a4473940e 0x125e5038baa8913 0x2a5226dca071731 0x281c00644df940e) (w 0x2e503800a801b 0x14d2003ca07000d 0x281c4d244e3940e 0x145e50385a689e3))) (q (q (w 0x32e2292ca071701 0x281c5d64535940e 0x154e5038c668a97 0x20a22abca0719cd) (w 0x281c6d3455b940e 0x16965038dae8adf 0x3c822d3ca071cdd 0x281c79545e1940e)) (q (w 0x18365038f388c17 0x123a309ca07195d 0x281c7fb448f940e 0x195650387748c2b) (w 0x3dd233aca071fbd 0x281c844467f940e 0x1b4e5038db68d2b 0x33ca379ca071695)))))) (q (q (q (q (q (w 0x281c62e4727940e 0x1d065038a3e8e57 0x3c723a9ca07167d 0x281c6b34757940e) (w 0x1d965038c548eb7 0x1eca3baca07138d 0x281c782478d940e 0x1e965038f248f23)) (q (w 0x2ce23d9ca072281 0x281c58f47b7940e 0x200e503914e8f7f 0x344a404ca072095) (w 0x281c7ab480d940e 0x20a65038c909043 0x3b5a416ca072151 0x281c8794837940e))) (q (q (w 0x10ae503842a907f 0x3c8a420ca071719 0x281c7694843940e 0x213650390469097) (w 0x16622a3ca070a8d 0x281c93c4599940e 0x218e503901c90c3 0x2272435ca071751)) (q (w 0x281c3ff4873940e 0x1fa650387e88fff 0x3c4a43cca071145 0x281c24d4885940e) (w 0x223e5038ff88937 0x3fba44eca071b09 0x281c26748a3940e 0x22ce5038f2e899f)))) (q (q (q (w 0x69a0c1ca070305 0x281c54541a7940e 0x23165038bb2916f 0x318a054ca070151) (w 0x281c6e648c7940e 0x235650389be91a7 0x2ca20f1ca0703c5 0x281c12548db940e)) (q (w 0x13ce50384f28497 0x4ea475c0fd18a1 0x115622a813909ba 0x3c2226ec6970dcd) (w 0x5cc0da46979042 0x177c66146e78a2e 0x3bd2488c3b7197e 0x32c47208c9d1086))) (q (q (w 0x180c72882a11a2a 0x24ac34189249253 0x24ae2e68c7e924b 0x45522eac5850ba9) (w 0x125c2be4931876a 0x3fa40e144978876 0x24de3d7877107b6 0x24ee170807d155d)) (q (w 0x17e24a3c0f11391 0x48f41698deb0932 0x253e39a85b7007a 0x36ac1f684c909bd) (w 0x1cbc39b888d0a96 0x1cc24acce2b0c06 0x144ac89618c52 0x18a42f949598006))))) (q (q (q (q (w 0x256603c895892df 0x1cd444691811b55 0x180c715850b1d46 0xfac2228c3c911b) (w 0x1cdc39a91810c92 0x180c71589bb04fe 0x27624c1c7311303 0x180c64b8d030d56)) (q (w 0x491434d8fae8d57 0x20a435580091ac2 0x22344c08983007a 0x256471589bb04fe) (w 0x30f213fce2b04c6 0x19c426f46ab87d6 0x9741a5861910c2 0x11841ee8c831196))) (q (q (w 0x1c742f948298c06 0x325c5808735007a 0x2468184c91052 0x107c201844516ca) (w 0x34fc46583dd0836 0x9fc301846110e6 0x1c7639b89608993 0x19f4121864917e9)) (q (w 0x34fc25a8bf09053 0x13241f6827f08c2 0x2c0464b48618c06 0x142c28a8ef506a2) (w 0x232c33e88290486 0x13941f6846110e6 0x218438e86030992 0x180c2308d3f2452)))) (q (q (q (w 0xf6447a435180f2 0x269c51987a7072a 0x140c74d44c98ed6 0x2f743788bf489cb) (w 0x180c27286af09be 0x25ba272c07904fe 0x902272c4e50e6e 0x3a6c61084070986)) (q (w 0xfac27284df103e 0x180c9168c0d190a 0x2cb4036807904fe 0xfc4606406d86a2) (w 0x30f2036c60300da 0x1b432b807907e2 0x4604118471d86a2 0x137c74d84070986))) (q (q (w 0xf74235846709ca 0x1b403c827f0c06 0x1aaa13fc71d06a2 0xd44036865700f2) (w 0x1d14258406d84fe 0x21404382270186 0x26b40838dfb08fa 0x23045ef8cfd1f1e)) (q (w 0x147c17c40c3924a 0x166c7538ba7017e 0x239c43b804b1c1a 0x23a445888f311ba) (w 0x289449288c10186 0x1eb44d3818d0f96 0x29bc4bf83d70f4e 0x92a05fcfbf044a))))))) (q (q (q (q (q (q (w 0xaec3978e2d0d36 0x702061c2df05ba 0x3da042c08502c6 0x223a079c92501e6) (w 0x3de03e85051ada 0x22e2113c3bf1d89 0x9fe89f9271169e 0x241a17cc50b0ba1)) (q (w 0x2b745e1435192fa 0x1e9c1aa835b07b2 0x70457289a706be 0x277c16c807d05c2) (w 0x12c61318a6f0542 0x1bac37486bb04e9 0x1aae36a83dc89cb 0x12cc393843b07b9))) (q (q (w 0x32d4256826701ba 0x12b62d385f481bb 0x248a36ac4b307b9 0x35b43c8471d83da) (w 0x207e15092431c8a 0x33d2414c4c30461 0x1f479444b7896e 0xa5c23782db04a2)) (q (w 0x3a045c3912c88df 0x2e1c0df48618722 0x180c65b8be8911b 0x172444f48b18e5e) (w 0x217c6e381ed12aa 0x7ac44c48e99226 0x216605288591076 0x248e55886891f55)))) (q (q (q (w 0x452a4acc1d11089 0x18ca4b0d0571a96 0x1cbc1bf825d09ae 0x1b48a5425d8c7e) (w 0x59444644d7a0ae 0x2de10480b692df 0x24942c485870d81 0x256604b89588d83)) (q (w 0x310c57c92550f49 0x1c7445749818a16 0x260e0fc88348e3b 0x142c5b08bb910e5) (w 0x21cc6f449858c06 0x20a24cac50b07ba 0x20a62858515190e 0x152c37886f509f1))) (q (q (w 0x1c7c4dd8e2b04ce 0x142c0018c87080e 0x96433f454b8c06 0x16347c346f1852e) (w 0x302c40d91e5144a 0x413c70589a10dca 0x78439887150372 0x19fc1458289028e)) (q (w 0x1bc47168637052e 0x36fc18380cb0d6e 0x147477284c30d6a 0x2fec414823114be) (w 0x2cb4231843f08be 0x265403684610cde 0x180c2858b27130a 0x1d1c26f428b8a96))))) (q (q (q (q (w 0x118e30180090986 0x23bc4cd925f120d 0x1452378c99d123a 0x142c4398995096a) (w 0x118c15182308e3f 0x180c38f84610a96 0x1c7c151846088c7 0x130c377481b8c06)) (q (w 0x118c40d82311052 0x1c7c230854b0a16 0x4a1a145c28b0c06 0xada231c93d009a) (w 0x1e1420a851f0d7e 0x269c41287e10bb2 0xade492858b0ed6 0x36fa20ac04d10e9))) (q (q (w 0x1b4a267c4cf0d9a 0x3454301869b1f92 0x1afe2e689610e5e 0x2fa369c04d1379) (w 0xd7c065865d1f9a 0x25d411f829702ce 0x18f46fa86190e0a 0x15dc36383dd0d6a)) (q (w 0x3f0421d856d0ae6 0x34543018f9109f2 0x219a05fc50b0e5e 0x19341de888902da) (w 0x142c0a98bb1176e 0x1fb43b887e30b16 0x31d227cc7e1145a 0x1adc8de8ce918da)))) (q (q (q (w 0x1c4438583af076e 0x1f8c41287e1145a 0xf5c1af8f548d8f 0xc2c27c8ce9075e) (w 0x275c36387ed0f5e 0x330a27cc58b14de 0x13e48de8cbf1e62 0x1fb43d78a6f13ae)) (q (w 0x175c0e4859e89f3 0x142c53789d709f2 0x382a0e4c58b0ba6 0x3c3c27944f98b8a) (w 0x13ce12285cb1cf2 0x1a0c6fe8801108d 0x1b1e34189668b3f 0xc922cfc8c10b3e))) (q (q (w 0x1ebc39d8a6f0942 0x1fb4040807f0202 0x148c5af8ba31742 0x37ec41e8941127a) (w 0x167c49a88bd11ee 0x36942e58fbf1182 0x171424584f90b9a 0x24c44874101924a)) (q (w 0x3c4470835705ea 0x1dc43a790f717be 0x9947f6822e864b 0x43bc84282d905b6) (w 0x415c2cfc2970ce2 0x3ddc30b8d211ef2 0x176c2ec89a30a3a 0xc943f6848b127a)))))) (q (q (q (q (q (w 0x432c47b887d1bf6 0x172c7df855f0e5e 0x13e42e285cd1b4a 0x167c86e43258202) (w 0x452c8e086831a42 0x167e2e6872f20ea 0x14742cf86832231 0x369424585db0bb2)) (q (w 0x40427c85c50b9a 0xbd4498459f864a 0x3c46b983571076 0x55487b903517be) (w 0xd5e41c88331062 0x221c377c3811b85 0x40d434480f111ba 0x20c60e8c4d19fa))) (q (q (w 0x1c2c2e688c08e17 0x1dc43a78357064a 0x13e4080859f0fda 0x172c7df85c51b4a) (w 0x1bbc43b470b8b9a 0x33f4344888701e2 0x41640418c1d189a 0x1dc43a783570e16)) (q (w 0x404192859f0fda 0x172c7df855f09f2 0x4062e285cd1b4a 0xc962ed84d31181) (w 0xd5e7338afd18d5 0x3f1227cc6070d0a 0x54c40f459f9ef6 0x1bbe67e8bdf00fa)))) (q (q (q (w 0x38aa385cde118ed 0x152e2a5802f080e 0x31ac6b683c31dd1 0x172c88b8f590756) (w 0x25f439882a11aea 0x322c15287b88e3f 0x3e64143814a8fc7 0xa1e06f853d0432)) (q (w 0xa6e1e1829b1991 0x3d8c24e86270dfd 0x181c22b924313be 0x1ee457e806b00c6) (w 0x3fb222bc72f0fc6 0x1da224ed2431eb2 0x267445483ff2122 0xc8c22d860e8ed3))) (q (q (w 0x424446787690332 0x9c43b588250ec6 0xe7c445899d1722 0x22a40e089a70f4e) (w 0x1e9c1cf8769056a 0x9c645481c1134e 0x14c15c87431f75 0x1c44060801708a2)) (q (w 0x6fc61985670332 0x269c5168763104a 0x24942c887a70f52 0xe7c1708b048183) (w 0x1644138807d0182 0x192c467899d2122 0x6664af888b1152 0x22a448e85bd1f39))))) (q (q (q (q (w 0x49742e5927a856b 0x1e9c5ef90d912a2 0x24c43d0879b0e9a 0xad4434891d07fe) (w 0x22a406b80cf02a6 0xbdc0b9888b02fa 0x5f64778185120e 0x415a15cc2b31239)) (q (w 0x5f2191d14b0dae 0x452c06a80cf14ca 0xffc48e417d8646 0xdb40f788168647) (w 0x14fc46d899b12da 0x452a1cfc5850a3a 0x13bc1ee839f0e82 0x22a443486b30d6e))) (q (q (w 0x184c08f810f01a2 0x13140be857d16ea 0x26ec376873088b7 0x183e8a590571b7e) (w 0x1f843e584fd07f2 0x161476091330bae 0x2544262817d0afa 0x170a309c8ef08b6)) (q (w 0x107c1f68a9f23f2 0x15f45ba860f0812 0x116c002841f8216 0x25b4309853511de) (w 0x183e262817d16ea 0x22a467e84771279 0x222c6fe82b88e83 0x241c2c2897b119e)))) (q (q (q (w 0x2c2a15cc92512da 0x2674020815106be 0x3ccc28b80df042e 0x15f44d387a70572) (w 0x5f45ba8535120e 0x2c8c0a842b9898a 0x85c3f6899d0082 0x1764799851701be)) (q (w 0xae45ef87411bfa 0x22a429a89070b0a 0x15f422d895112da 0xae6262817d16ea) (w 0xae442387951279 0x184c30788a9020e 0x5f42be858512da 0x23bc22d8951098a))) (q (q (w 0x26ec8a542b997e6 0x227420d84251efa 0x15f45ba80090ea6 0xae40f084c502fa) (w 0x1420f910e8837 0x107e4b684c502fa 0x25b420f8535221d 0x13140be8b750836)) (q (w 0x106e15c88ef08b6 0x22a419185a3216d 0x5f42be82b90836 0x3ccc4ce42b9898a) (w 0x31f479985bc8837 0x1ebc477891d0de2 0x107e4cd8d1f0fda 0x1c4c398445b8b0a))))))))) (q (q (q (q (q (q (q (q (w 0xab4670460f855a 0x184c15c860e8c27 0xae400288448573 0x24565800902fa) (w 0x1ad215cc4c502fa 0x144ba860f855a 0x183a309c4c50012 0xb3432e460f898a)) (q (w 0x59c14b856d0372 0x452c6a590dd1f3e 0x2674025888b2382 0x25ec46786a90d8a) (w 0x25b449e872f02fa 0xae42e688a90b8a 0xc1c17a8613120e 0xb36492860f0196))) (q (q (w 0xb34357c2ad0d5d 0x1fe431c42cd898a 0x1b941b183fb06d6 0x205415484fd0dd2) (w 0x1e5c0c690dd0fa2 0x1adc128834904b2 0x26341568d5b1c52 0xb344cd89670d12)) (q (w 0xc3418388ef020e 0x233c002860f05ea 0x254449e85c512f6 0xae42e688a90b96) (w 0x497437442b98c26 0x11d44e2891c859b 0x1e5c3e88a2509fa 0xbd44b3925b135a)))) (q (q (q (w 0x41c2e2896d127a 0x172c4a885cd1152 0x2044507890686c7 0x186c8e08687103e) (w 0xbb4135823704d2 0x1d1416e828f0f0e 0x1f404385050e76 0xf5c17082b1009e)) (q (w 0xf6c5e28e07189a 0x233c05a800503ea 0x25b449e82b902fa 0x1d3408383410b8a) (w 0x1e9c3c988050f2e 0x173445489ad031a 0x247449285cb12a2 0x171487142378dc2))) (q (q (w 0x189c5f342698b9a 0x18fc86e90691e92 0x1a24192898d0916 0x173445489510606) (w 0x172c49e85c512da 0xbb617a83630572 0x12c445807722c5 0xc943b2848b133a)) (q (w 0x14d4176890709aa 0x9a448e836710d2 0x1c0437f851d0852 0xd041b1823706be) (w 0xae40be897b119e 0x24f439780cb05ea 0x17144b685cb12a2 0x12e49285cd1152))))) (q (q (q (q (w 0x7d44a8882f10d1 0x3fb471f426992da 0x2406d826305de 0x3dc486e82eda296) (w 0x452417f891d04d2 0x24f4454804b11de 0xae42e585c50b9a 0x12e00280091b6a)) (q (w 0x37f41b1c7232295 0x247448383230b7a 0x479c7a4914a86d7 0x62c2d5842b0696) (w 0x36d406582b9042e 0x3ccc17f80050012 0x38fa1a5c0d902fa 0x10a6004914b04c6))) (q (q (w 0x10a486e91e71cf1 0x36d41b5834b1fda 0xbfc15c80050012 0xb8432c82d88697) (w 0x452c76e82631c52 0x160c2be8acb0b0a 0x844445896d0916 0xd2c89c917d1812)) (q (w 0x14004817d123a 0x107a1a5c90701b2 0x107e2be85851952 0x1fb4173874f00a9) (w 0x44642ec8edd0d0e 0x16f44b6848b083e 0x241c4bd8213123a 0x222c0f08847127a)))) (q (q (q (w 0x25b42c29130883f 0x329c4ce8ecb0afa 0x107c4548dfd0106 0x211c49e89071116) (w 0xb9c7f5441f83c2 0x286482d879505c6 0x25b40838083076e 0x864454899d123a)) (q (w 0x78420f820b1e66 0x233c002884715d2 0x24f4483817d12f6 0x222a20fc92511de) (w 0x10a60f082172222 0x1b9c44583232221 0xbd421481470082 0x140048db50196))) (q (q (w 0x116c4b644299152 0xb4c2be8fe50646 0x10a44ce856f1e66 0x107c5dd88a9020e) (w 0x36d406582f502fa 0x241c06c80050012 0xc6c12284d511de 0xd2c15c83130656)) (q (w 0x49445e6434b92a2 0x260c44585a312da 0x15f451287a70b0a 0xd9c1a28797031a) (w 0x5f44778ec1123a 0x24f448380d905ea 0x12c1a5886912a2 0x494409e8cbe868b)))))) (q (q (q (q (q (w 0x32a439b8205133a 0xb6486e838f05de 0xd7c2c286591c62 0x160c2be87311c52) (w 0x47048a58dc304c6 0x5f409ec91d127a 0x36400280091b6a 0xbfc025834b120e)) (q (w 0x16946dd42ff868a 0x36400280091b6a 0x16948a5434582fa 0x36400280091b6a) (w 0xbfe0be82ff083f 0x25b2214c1ed10d1 0x22a419181f5054e 0x107a22dc1e103b2))) (q (q (w 0x378c1eb44d582fa 0x170c274870306be 0x94431387310e6e 0x36cc0d282d91336) (w 0x23bc2c282f51116 0x181c1d7891d133a 0x10ac13488a88a0b 0xa6c0d48f630336)) (q (w 0x2c043038505054e 0x116c5ba881f1af6 0x2c3c06582b9123a 0x2b2c49e83090606) (w 0x36402582ff09aa 0x5f400280091b6a 0x3640048acb0542 0x66e17f804b02fa)))) (q (q (q (w 0x66c6bd871b0e61 0x3640048acb161e 0x12e17f804b02fa 0x22a20cdcd572381) (w 0x18c44c641a9a0ce 0x21242ff862104a2 0x1d240a686a50692 0x1db41fc851d100a)) (q (w 0x33f45de89c10ed6 0x31c44cd445b820e 0x14166fe827089ab 0x15be07c81ed1619) (w 0xae417f83310625 0x183e1b3856e8627 0x183215acdfd0569 0x5f4163460d821e))) (q (q (w 0x24f40be819a858f 0x20c07b88468c27 0x1a842ff8be68c43 0x452c82b8805103e) (w 0x24f43108cfd0ed6 0x2bd487189511152 0x1c8420f88ef1fea 0x12c8a4839d0d6e)) (q (w 0xb1c30982f501b2 0xae40be8009000a 0x3dc417686188097 0xae449e85c504d2) (w 0x140048db51152 0x24741a282ff0662 0x1e2a163c04b0626 0x1b7466283ed10f2))))) (q (q (q (q (w 0xd2c134836b1e66 0xc4c1a2891d058e 0x36d406c82ff0662 0x24f40be8009000a) (w 0xb1e45482b90096 0xfba176c10d07dd 0x249a189c10d058e 0x207476587310e6e)) (q (w 0x98c7aa835f126e 0x21a40f6895101f6 0x452c53280d3123a 0xb1c45482b902fa) (w 0xdae05488c6868b 0x15fa189c3130689 0x6cc164836b15be 0x37c10c85a3036a))) (q (q (w 0x28cc498891c836b 0x222c1918ba70ed6 0x29cc0da42c99152 0x241c0be82c90b46) (w 0x15bc4ce41b58096 0x1cdc39a891d24ba 0xb262d188ef07ee 0x247442380832495)) (q (w 0xbdc49e82c90436 0x6d443482b511de 0xc4c47782f7020e 0xae4025890702fa) (w 0x24720dac9511152 0xb26454893d04d2 0x40ec02a8a3519f9 0xedc661826f06c2)))) (q (q (q (w 0x25ec399899d197e 0xf3425d83dc80ab 0x4372137c5170afa 0xcdc189c5ad19aa) (w 0x18f438289ef0dfa 0xae40be826f07da 0x24c219bd14b20ae 0xcda1a2d0f7146a)) (q (w 0x1a8219bd14b1a42 0x2c3440c835f19b6 0x1ccc02a899d0f4e 0x222c137863d066e) (w 0x17fc48e81f5068a 0x1428e89671c52 0x241c17b896d02fa 0x254408382b90096))) (q (q (w 0x94482b90552296 0x70c23b832480ab 0x9be083854503ea 0x11d423b8ab509f9) (w 0xc960838325073b 0x154137c26f1239 0x25b44a888a9127a 0x15f202ac1b50592)) (q (w 0x13f424f84750baa 0x7d448843cd89f6 0xcdc399891d133a 0x222c1e6851d12ce) (w 0x289451987a721ee 0x1e4c0c6874d0fa2 0x415402a83490f2e 0x5f44bd82f7020e))))))) (q (q (q (q (q (q (w 0x25444548907127a 0x12c0da82c912da 0xbb447740558572 0x6d4164805505db) (w 0x13541cf4055858e 0x145c20185130a7e 0x21a447782b51e66 0x2dd42d2860d22b2)) (q (w 0x154260914b0afa 0x12c15c817d0012 0x9bc49e40559152 0x17144b689511152) (w 0x72a0dac0550b96 0x3ef43ca41cb8e5e 0x85c15488470476 0xf74660818b21ba))) (q (q (w 0x72c28b85810876 0x34844bd88cf133a 0x25b448e81f50e5e 0xc4a137c9250b8a) (w 0x212215ac72f0c2e 0x34c0a6814b042e 0xd941b082b504de 0x8dc1af8705123a)) (q (w 0x14744b38d210a42 0x5f400280df036a 0xb244b6872f127a 0xbdc82b914b0b8a) (w 0x41c15c804b120e 0x22a402a85cb12a2 0x222c1a2891c829b 0x241c17b8107029a)))) (q (q (q (w 0x17144b689511152 0x15415c804b0b96 0x171416482c705da 0x254202ac0550b96) (w 0x1540788ec1034e 0x83c4d8414da296 0xf5c158840d09ca 0x16a44cd8adb101a)) (q (w 0x784586899d1952 0x415c2e6817d119e 0x205402a893d0d12 0x6343d389831116) (w 0xae4099814d1ec2 0x12c48388ef06ce 0x34c586841a836b 0x6d47e781d92356))) (q (q (w 0x6343d389831116 0x4cc1b3814d1ec2 0x12c48382b902fa 0x4ce47780550b9a) (w 0x177a0a6c7ef1069 0x446476e85d9139e 0x24744bd925d1952 0x16520dac88b11de)) (q (w 0x176c2ec81590a42 0x4243cd8a25162e 0x20d40a687a70f5a 0x25444b6848b036a) (w 0x784109888b0b7a 0x383c1f491f9034e 0x23bc09988690216 0x5f44bd88cf016a))))) (q (q (q (q (w 0x173415c804b120e 0x247402a90552296 0xd2c09e4133924a 0x69c76c82ff0662) (w 0x1408e826307de 0x12c48382b902fa 0x12e02a914b0b9a 0x57420041338266)) (q (w 0x82c109888b12da 0x129c08581d90722 0x4f6099895f12a2 0x8042ec8bbb20c1) (w 0x566445891d13c6 0x5644b6821303b1 0x42c562810b0266 0xb545f28da882b3))) (q (q (w 0x21143018fa5120e 0x25b4344898d20ae 0x77c10582131116 0x24002893d03b2) (w 0x28b4085813312be 0x11e449e417d8fc2 0x25b44f18563036b 0x241c53c8b690416)) (q (w 0x5f4253813d09fe 0x5643f087cb145a 0x4f64a8813312be 0x10cc3a28f891a4d) (w 0x2a742b1815b08f2 0x5f43e58a2d094e 0x122c4f185d90fc2 0x82c109888b12da)))) (q (q (q (w 0x2eec49e81d903c2 0x2d44a8813d0212 0x4cc4af897b119e 0x42649288ef0216) (w 0x110c1458ca914d9 0x176476e90572296 0x222c4b6848b13c6 0x2b1c4f281e10426)) (q (w 0x1bc5dd890703b2 0x23bc085891d0266 0xbd468b41098212 0xfbc3f685bd02ba) (w 0x122c2ec897d06a2 0x8444b6888b13c6 0x34bc604917d03c2 0x42c099895f0212))) (q (q (w 0x4f606a83ee8213 0x1b5a0acc10b0212 0x17dc8a590570a8e 0x26744b687350426) (w 0x257c2c2859113c6 0x4240b4888b0266 0xe340cb86a482b7 0x2a74253828f0fb2)) (q (w 0x24f44af88cf0686 0x25420bec92505ee 0x1a2436b817d0456 0x248a5905720aa) (w 0x46d448380d702a6 0x23bc0848133000a 0x5f649e815b02b2 0x65e8a58c1b20ad)))))) (q (q (q (q (q (w 0x1f6c5128a531b51 0x65c100cb170f42 0x24f448e85bd240a 0x23bc0ad817d12da) (w 0x5a4483888b02b2 0x140848153236a 0x452a084c13312be 0x5a40cb8159809a)) (q (w 0x4240998005236a 0x5f61318eee82b7 0x3f8c24f81e107bd 0xb544b384cf03aa) (w 0x2b8435f82590d46 0x5f47d288451ac2 0x56c231914b20ae 0x4242e785c912da))) (q (q (w 0x257c00480050216 0xbd454d41098266 0x1dcc128849f0692 0x21a44a88fa51d82) (w 0x1f2c3f6879911de 0x47c145415b8fc2 0x21a40ad8ffa832f 0x65c4b6910f12a2)) (q (w 0x4cc002905700da 0x266a0adc17d0212 0x1ac43cc86c911d6 0x1e4491283070fa6) (w 0x194c566895104a2 0x11d40cb8e290126 0x24f482b82ad0916 0x23bc0848869000a)))) (q (q (q (w 0x56e2e9815b02fa 0x56c4b6806d20ad 0x175a0add14b0266 0x3f3a0eac9e303f6) (w 0x293c20a4237841a 0x1f840788ec11032 0x8dc2458ffb2092 0x174c25388692296)) (q (w 0x424887895108c6 0x5a4099895f02b6 0x266c63888ba8563 0x3682163c7370e6a) (w 0xafc5aa899d0b6e 0x21a44a882c70dc2 0x3b542328a6a85db 0x266c32a8ca91d5a))) (q (q (w 0x240ec80c705da 0x83c69788ef058e 0xac44b681690b92 0x2544099895f094e) (w 0x854084886902b6 0x5a4158896d0b92 0x8562e48214818f 0xac610a80cf13f5)) (q (w 0x3c4176c30907dd 0x7ec3e783df11a2 0xac44b6925113c6 0x56c4a884a70212) (w 0xac6063813312be 0x23440bd82231a5d 0x25b4928846307be 0x4cc4af8951094e))))) (q (q (q (q (w 0x424434884703ee 0x5741b142239116 0x247417689070b7a 0x7dc099895f023a) (w 0x222c0848869108e 0x1cc208ec0c70562 0x47447784a7058e 0xac406382230b92)) (q (w 0x424434815b12a2 0xe6a063c13312be 0xb8c21b85610f06 0xf6c23f8a4f05ce) (w 0x1d3c3e188191ad2 0x176c3f687e10f5e 0x24744bd896d0916 0x4764238351127a))) (q (q (w 0x149444583e51339 0x2e2c10785331336 0x14741fc8a15023a 0x3a4c03e809303c2) (w 0x2db428a851b06be 0xd446e189fd1a5e 0xfbc17a80d501b2 0x257c8a5905720aa)) (q (w 0x56c08488690266 0x35606385cf023e 0x16f41b3815d1f01 0x784107891d1116) (w 0x4a3c4ce411d920e 0x2e2c299899b0a4a 0x222c06b8b6d0a2a 0x257c08e8c2303b2)))) (q (q (q (w 0x56c08488690266 0x241c82b85cf023e 0x23bc0638009027e 0x16f4100411d81aa) (w 0x278c0fd81530403 0x257c61181d91116 0x47c0ad81090266 0x4fc483893d0b9e)) (q (w 0x35447780c70012 0x8020fdc11d12da 0x257c44589e302ba 0x28a465f4201920e) (w 0xb8c36142238b16 0x1e641ed9041003a 0x176c35d87ed0f5e 0x32a44cd89b11386))) (q (q (w 0x122c1b38223133a 0x804583891d108e 0x4744b681fb03c2 0x1a2409f890705ee) (w 0x233c0048005127a 0x21a4099895f12f6 0x31c2e7815b0212 0x33f2063c0d511de)) (q (w 0x135a06ac98b1352 0x20c49e41098266 0x241c6809260823b 0x248ac8362827f) (w 0x31c4548d01123a 0xd8a0fdc9070266 0x4cc06388a91a02 0x80648e8907076e)))))))) (q (q (q (q (w 0xdbc3d38fb70f05 0x269c02c865106e6 0x25bc4d5833510d2 0x804078810d037e) (w 0x25ec0fd8951094e 0x22a468083b70212 0x257c48e8907018e 0x43c202cc97d0266)) (q (w 0x7ee004800502e2 0x16602c80791339 0xdac06f813d0365 0x7b443481e1021a) (w 0x16442a891d1152 0x17a4742413d818e 0x215433a813d0eb6 0x7b4434810d01be))) (q (q (w 0x247406388a900b2 0x17f4742875a827b 0xf3c16181448403 0x23146c9911713d2) (w 0x16c5be82010bba 0xb4c1b5813d0e5e 0x7b443480df021a 0x247402c81e110aa)) (q (w 0x16606388a9000a 0x31c448388051bb1 0x38044cd91170f9a 0x1428e854f118a) (w 0x16447780c71152 0x42425382d301be 0x241a09ec13312be 0x72c4cd86e30336)))) (q (q (q (w 0x30ec06880cf0c0e 0x8042c2875b230a 0x25444d7813d0bfa 0x1cbc2e380bd00b6) (w 0x31c454895f0012 0x42402c88ef0266 0x516169821901be 0x169a0d7c5ed035d)) (q (w 0xa040d785f506e2 0xf0c86e803f02a2 0xdac92641518432 0x6be10c80df0f12) (w 0x54486e810f050d 0x89c36c81af0786 0x37c084813302e2 0x19d410c886305a6))) (q (w 0x18042564151828a 0x426c2df89510b0a 0x241c68083b705ee 0x22a4099895f02a2) (w 0x267402c88ef018e 0x864431899b18e2 0x51448e810905a6 0x28b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(14,93702598165047054264844328),(15,1040454120140644467),(29,1040454121684197491),(30,16980386015),(33,9335047882586253582369),(37,120408805367920),(38,127008559587443),(42,120407127646320),(43,277328793864097631546246447120),(44,1013410532009599088),(45,15101321425),(46,4462669911486872350414054800654482),(47,1008923974476439630),(54,1058472921126355058),(55,14429937823),(57,53199119357152700186869899),(60,2072801),(61,9187518997881440100524),(66,10551947481160811274251),(68,193138594659002634868287946758),(71,8191322730618527293575),(80,544757696995631995089851752600),(81,65288783350142316842197135),(82,711652313672458273),(83,71032915280009050729881738),(84,68007981018575742002372745),(88,299616249482075199291347124249),(91,34155733486830477442940945),(92,708186330525489717430808944659),(93,1053965468710854689),(94,15101321294),(95,186345389121381449360283387337792064833660122332807258),(96,3579439764158967585178246059538173872339894287),(97,75264303281179430225035378),(98,916177787583101432530488442964),(99,10671513712),(100,123159664853081),(106,299607786041985620508739362830),(109,69823362113466082195210355),(110,4766938252259756026205347163357319),(112,41875063330742616552647318617246056595),(113,616563963369134864528970277043),(119,1103506163989913714),(121,15089589791725851959306),(123,842266599142596623),(128,8228234247457905778832),(132,123704924061808),(142,61574731669519),(149,6715326496793754263686),(150,86871619780641),(151,74961924175742198783139955),(153,14698045552),(155,8523359635189951357043),(158,557138607697101988048956948567),(159,539798076791228337436114542617),(160,537328847096122236276697055372),(162,68010047053911997606404208),(166,284745856257174233466464870422),(172,14966579315),(173,87421040345200),(179,129207784415405),(190,1040432129908039794),(193,98967925956747),(197,623988277582909994478114914452),(198,3383607),(200,4462669911486872350414054800588938),(203,8671010164365583343730),(204,41875448773280088379386084183920345114),(205,102816283836495),(207,27808651527870649867649046),(208,76473745627647470988599449),(209,121510666362994),(210,309521584070553915114050027549),(211,8523382168580378509459),(212,86868935581729),(214,129207449002171),(218,7516807239),(228,4746655842957007361353084870336603),(229,76171514154724469329436787),(230,85222285762590),(233,8634116675668878155891),(234,106393515609148617009143896),(241,8338914727845095194738),(253,1139513522344140947),(255,8523359635190219849843),(257,118208170827809),(258,123155504037921),(266,123705729695889),(271,86871888756769),(272,1040434330676306035),(273,309514329630138468605683499040),(274,138550948626493),(277,1013428127752511641),(278,194620672491619),(279,91819019944070),(280,94018043199622),(281,98416089710726),(282,124804368777350),(283,999886538988011665),(285,14905419600110310195234),(286,92918531571846),(287,95117554827398),(288,99515601338502),(291,8670784962943738069126),(293,128105185640590),(294,544750443698991235197847158899),(295,15705333875),(297,1751956332824813574),(299,96768365830279),(301,1135043453391888462),(302,9187519002831188582569),(303,1044962121572753543),(308,67707741789491502785241119),(311,466930023242927642804212502456654114083279292090798649057361724066460099670171670),(312,41873886874213373051508871978371203086),(313,239478555724302879372056982676053456799775627191435274),(314,277330306866150144393750085666),(316,100617193595030),(317,36573585108052484712497184),(319,8191178614880561406016),(323,68010010214469245141696659),(325,1058472920454709362),(326,11806974655895244832800),(328,2332739577330310856690096788619295),(332,10201194520),(333,71031291804397131225342067),(339,1013430326775996573),(342,1859698),(345,390660774542806199975480254115423709274138),(346,42041886268590915904964199135749316720),(347,33983113395040606185534513631320925081841414078496),(348,120406389178480),(351,37783396492984790827851801),(352,36574175444400187866800160),(355,636369186513294372134948626457),(356,1008923974879608944),(357,1139547609687761010),(358,113648177448557362780438616),(360,968376186748067955),(361,139103321661585),(363,1121499123901980838),(380,1008928926708514930),(381,2312442300355490579888528234397714),(384,100617462112370),(386,102816485367922),(389,102816619585650),(390,100617327632498),(391,102816350888050),(392,544749839051600474697813344396),(394,819754100241612915),(395,837768498751094899),(396,837769598262722675),(400,123155772538913),(401,86871888494625),(402,391218372112324635200472743967),(406,8264852994036614610977),(413,5756041752418271895585),(418,29318849468124207614500886),(422,128654941454504),(423,1245208),(424,12281839674),(425,828762947891413043),(427,8670987648018593267827),(442,11806461178465904492561),(453,66496713050082214595928203),(454,3449203),(457,240186967199498103152007438358),(460,127005002817671),(462,217903744039531901117022855190),(464,5387070839941260107793),(465,9482684923503998746758),(466,995413179554685074),(476,999886538988003467),(477,8671010157771130781831),(480,8154442783510117376146),(494,14228750536),(495,460560846853634004508767567904),(496,119311240405195),(497,9445872513348709720178),(500,716157013416132753),(503,12282380438),(505,37782326473739374294351901),(506,1139531116678127770),(511,711654510548230177),(517,569519521498012310903213572211),(520,10551929459065653248025),(522,8523413693229624975475),(526,842273196547858547),(532,684608720373817375),(533,66800678634040638034854036),(534,16644907145),(538,1121523313090437255),(540,1008893737504464929),(547,139103053766856),(551,10551947467966604615705),(554,209530010150096005081521412084636491548285924710367238),(555,41376988287240146205407743914476986480),(556,57128423450335020332531856),(557,1128031219972784454509560188254083753436376005296475332622),(560,129207784546474),(566,85767209066555),(567,2620652017294802185969442769381593008281214998),(569,123709622509772),(579,8265105198911530410065),(580,633893310309008311802872291478),(581,15033565265),(583,76473708689116178658041971),(587,4766915968734585979564082393727114),(589,69823768117498631878320243),(590,71032435525041651033727091),(592,85767141957691),(596,77379554481080113971855504),(599,12470512451469814947858),(600,71032915140395255606796314),(602,118211795902578),(603,64987621918987124745617555),(604,120410819158130),(606,117112149532786),(607,120410953375858),(609,118211661160562),(610,120410684416114),(611,8523359623643334262918),(612,86747290016388531892863008),(613,963886882650996851),(614,981901281160478835),(615,9150643533480057020530),(617,106690950599804599530684447),(618,1135043453391888496),(619,15101280370),(621,123709622419609),(622,63145956778113885530151118148204986424),(623,76171477279255118197964914),(625,136903762043084),(626,511804786755282129721090455014657052999714),(629,1135043461982658740),(630,455616342022563348727372857480),(632,14832836817),(633,571995703844800877012016373875),(634,710612342524821478048868286486),(636,1035947773613490291),(640,616563961856321681208038318158),(642,41874454786647333860862018646844899342),(643,633900564306715415739608006825),(644,14564253847),(645,14967038066),(646,1153060607593226421),(648,66497856766229733121884193),(651,121510733349021),(658,76473708734155476956676211),(664,1116976276981882958),(666,136903761952921),(674,710606902247952746125117874198),(675,9335110970919087186035),(676,8523400162088167030927),(677,1058472920454586482),(678,14966579296),(681,139103053611165),(683,8191340771957957787802),(684,5192910944804581848718746571702416),(685,98968060395688),(686,86871888822305),(693,1099002568859426930),(696,1179664),(700,67103500542411981167607923),(701,8302021236950171861131),(711,27808651527870649867673614),(713,123315045737123898500644930),(716,842273747176202390),(719,6863017558367844589683),(722,8523382168583801094294),(723,123709286916241),(727,136345952133207),(730,8301958157414907936913),(732,1134992873239355453),(734,102265051283517),(736,29319845736435318991872026),(751,52174531574135881825911143057186021425),(752,842273747646120104),(753,10589489547030414426144),(754,9187577550726460014753),(755,240186967199484584104573526038),(757,7932852140254388469906),(762,1013430876934635680),(768,999917329071677587),(769,129208120270962),(770,15705358563),(771,15436898419),(772,1062974317032202355),(773,6899906535768945041562),(774,67103537417881881115041939),(775,37783174906860529969782809),(778,9445746397716004675729),(782,4464575984432851640345),(785,26297162157928486757777430),(786,123155771932705),(788,15101321330),(797,13282196222757367775272),(800,7932924208294927843466),(801,9445854480807251746969),(802,85767141728287),(803,61574866001945),(804,136355079848104),(809,129204227285134),(810,9187491980683265704093),(817,1417387),(819,15101321329),(820,2535581007851665260734022372622370),(821,940939013525403965817992208413),(822,13429734148749316948012),(825,1058458625931321514),(826,9445746397711776817297),(827,9298226494914899878030),(828,8191178615430451437703),(829,1022573837773095336522956595222),(830,138554371571884),(831,98967590625448),(834,1917158),(839,37783101264017565484982304),(840,36574175444400737622622240),(841,9150553435094935224454),(842,828762948831117480),(843,1058448728581800093),(845,9445854491254625575026),(846,2535585955985303143781221217329166),(849,119858848432296),(851,134705409843314),(852,134705409581170),(853,1121531011081502901),(854,124808731189362),(855,16376283250),(856,134155586650226),(857,134154512908402),(858,124258908258418),(863,75264303281179431298916466),(864,2515308503280075556285756197109812),(865,10884029392041627942946),(866,139104933027954),(867,1117015867252219983),(868,136905640812658),(869,1139547609688113266),(870,139104664068210),(871,134704470073458),(873,1008928922748739680),(874,986406530055766216),(875,1058472916428152946),(877,1117027411990839411),(878,1135041810500321395),(879,1135043461982617780),(887,86446866914381592246091807),(888,96723363845178457974505504),(889,77379554458558266067828881),(892,9482747968403706896498),(899,60147638590542702428028950),(901,8523395679382079324310),(905,9482743470853809397874),(910,1134993975837728793),(911,5192878760176690782215680576872560),(912,134705007009907),(913,571983612040409045366091284506),(914,11611021454),(915,8191340768109532520602),(917,846779545558401138),(925,14351864145614343323654),(926,11843201539279130345503),(927,14315123789751604543522),(929,14942159955973048975366),(930,15089733908562725388294),(931,8338896712343852466290),(932,3449143),(933,3481969),(934,3514655),(935,3547451),(936,856730677555863145197710762062),(937,123709890977992),(938,3547409),(939,1013431426757615773),(940,1013428126947156118),(941,123709890822301),(942,3514649),(943,3547417),(944,19647221500728248306376718),(947,9482639882013656686742),(951,9445854496201354182809),(952,3547423),(954,842273747176341654),(955,3187043),(956,14315123807345938333762),(957,3186983),(958,4612122915974116999197),(959,14647165200672710262850),(961,32040223802813787805122570),(962,12987070831177367224352),(966,4482848325663525781442146834940040),(967,77380439947296056504737945),(968,98967590600846),(970,29319845682366284872990737),(972,3547447),(973,3383611),(974,1418681716881014806),(977,14020088512500852293692),(978,8043744285425212391538),(983,3547457),(984,14942313105852063088706),(985,9445746396615956226193),(986,711649014735487006),(987,9445746396615419306129),(988,80273610948720),(989,15052993570294320398402),(990,1121530463204868153),(991,616562451916671906465533198450),(992,896308694488260742),(993,3383631),(995,3187027),(997,3383639),(1002,37783211921946417352228890),(1003,27808651491856696322809870),(1005,3514715),(1007,702641815480746012),(1012,6899798440580654129286),(1013,86441553675610017862246425),(1019,8117553796212875288733),(1021,129757540466897),(1023,77379554490082916388036765),(1024,3579064710499651502097),(1025,102816418095243),(1026,3416435),(1027,284755830743754298146871984154),(1028,8080516178031825715357),(1030,9335038901779036364947),(1032,8276139231400080858977336694308914),(1033,3579060201952221806617),(1036,3383667),(1039,129205166882958),(1040,851283145722757277),(1042,3416445),(1043,616567892599378012461369319538),(1046,8523238035800989048979),(1047,29319661214943689786515481),(1051,9445746393866909089952),(1055,98967926169768),(1056,579423948580465090505991618705),(1057,98967590600871),(1061,9445746396062710735002),(1062,1139534415480955025),(1063,7969808679346279465096),(1065,123155906789409),(1066,86871083188257),(1068,86871620321313),(1070,963870386419859479),(1072,4421956529798799172582221770121238),(1073,9187491980680044454033),(1074,15436283928),(1077,9445746397715669164177),(1078,1116979579208007713),(1081,1058472920589369458),(1084,9482612859316515086483),(1087,94905288935630121780789279),(1090,1049462423068270706),(1094,18136064199188913963876374),(1095,98967925956750),(1097,7453250304037310570635),(1098,1116992773749678110),(1101,623978001565770236149292228686),(1105,4564086920333080235047883591852177),(1107,9482747978299580276902),(1109,65288156192370657376477319),(1112,616565172516351440688841564274),(1113,9335174015815440072885),(1115,36890539538093969251068308095581241496),(1116,80273610948672),(1119,80273610948686),(1120,1294366),(1124,1008886590141939808),(1125,1062978720179241074),(1126,9482576801379686523027),(1129,9445746397715736273041),(1130,64987289796530653948436616),(1131,1022417731398590602),(1133,1013431426891849943),(1137,122601586999374),(1140,1004422573872332833),(1141,11437526309087280939033),(1142,9445746396616224661657),(1148,9150593984536695742522),(1152,9482599349617010401415),(1153,66497598520821549844570252),(1154,4462655047742850250367179798225035),(1156,986376289995956359),(1163,8597025012095827361942),(1164,1035951070201561121),(1165,1400651923061030938),(1167,623987672972327153182689853522),(1169,1035914785915002913),(1170,67),(1172,1058472918575923314),(1173,1058466873409265803),(1174,8191336271652905345139),(1176,11584848044704326213661),(1179,130872344585080843985477654),(1181,53500243579517186164908054),(1183,309512515282083774287235506198),(1186,837770146072289395),(1187,127005874348055),(1188,5801393134317497642352485331558432),(1189,15101321246),(1190,8486466127797655748697),(1191,9335065914028267380889),(1196,71032619992476889564397682),(1197,8338910223695779127410),(1198,15705260122),(1200,16711491698),(1203,1117015867252408409),(1204,9150422813657874776121),(1205,1053965468711075873),(1207,27505276271257128777539606),(1210,842271545871089778),(1211,986406529451376754),(1212,5756041752418271371295),(1214,12550856816),(1215,10604478497),(1216,8670987650769452753010),(1220,124806650757288),(1221,11806461178467179749408),(1223,16644882552),(1224,16913318012),(1227,16624574865262352122691598),(1232,2031736),(1235,3383583),(1236,2629919),(1237,19647258430245742634549270),(1238,11437373169657520209951),(1239,15704391759),(1240,1117015863091658841),(1241,10551947470165694996502),(1242,1860019635412680746),(1243,3449209),(1244,123155906150433),(1246,15436873824),(1249,36574286124865180886564896),(1253,12148154512),(1254,37782916774043986778521632),(1256,1103499570611110003),(1257,33853022344527157685223464),(1262,309521584070549424160954171448),(1263,129205166981262),(1264,101167351931015),(1265,981870488190722141),(1266,85769423659067),(1267,1139534415280119965),(1269,1884224),(1270,8523395679932774555783),(1272,9482617366211925794930),(1273,10551947470165694996494),(1274,123155906691105),(1275,127558852731015),(1276,1017928977057505394),(1277,123705729663121),(1279,11437526296992653131814),(1281,109962371203209),(1284,9482572284033613176921),(1285,2629947),(1286,1445688469694595114),(1288,1017933924456882290),(1290,127558852821175),(1291,1139547609016713330),(1292,19647258394216945615552526),(1294,37783211944481459865616416),(1295,8191322730618527367321),(1296,8080642278820653785222),(1298,3514721),(1302,3383643),(1305,3416379),(1307,37783211917454912755327005),(1308,29319845686888028388589600),(1309,9482635345975483482145),(1310,127005875372202),(1312,29319845722916825407553568),(1313,119311441690777),(1314,102816619053134),(1316,2629943),(1317,19647073926779507122053142),(1318,1032479775902164654429017956383),(1319,13651613032275862511698),(1320,16926990787607296603275286),(1322,3449175),(1323,127008760848519),(1324,26599578080272879938953242),(1325,309521584070549423609117614102),(1326,2547999),(1328,8338928240844812271730),(1330,127005875388566),(1331,136354945843335),(1335,64),(1336,1117019716349010086),(1338,999887088878043275),(1339,1157512525945970835),(1341,1139547609419415666),(1342,842273745968218226),(1345,824241204979908742),(1347,129205167063206),(1348,999886538786652299),(1350,129758144315579),(1351,842273746773524594),(1353,1139547610090455154),(1355,986406526632845459),(1356,3416411),(1359,1139547610493419634),(1360,26599578080260235488075790),(1361,15704768542),(1362,127558852591799),(1363,127005875323022),(1364,15436333086),(1366,9482572292279950385241),(1367,19647110820264355939139598),(1369,999917878961684615),(1372,8191327264458348617875),(1373,9482639885309574332558),(1375,1135030266030686301),(1376,129206173802669),(1377,138554371612844),(1379,968361341596418201),(1380,136351858475181),(1381,8634076146023963771018),(1382,127004935708817),(1383,1445724207648047164),(1384,41875063390166459185540506879612076179),(1387,65289669010057027776749704),(1390,842273747645980823),(1393,9298275992726473170974),(1394,19647110820264355939172366),(1395,986375739971518528),(1397,8265127720761850642528),(1398,9482468727633013293191),(1399,1053944578527314058),(1400,837770146273615987),(1401,19647258443765338347929626),(1405,100616723685511),(1406,129207784136843),(1407,1139513520599122034),(1408,138554237534395),(1409,9529810983),(1410,129205167063182),(1414,309519768837001462063827255318),(1416,1153060608667254965),(1417,12684992654),(1418,11409891470),(1419,11585073225236054728730),(1420,67103426741923787801411699),(1422,282280555275775397087943393298),(1424,1693481561116835896),(1426,8486502191235264069766),(1437,136351858401432),(1440,13872496542762007986201),(1441,113643639274792352479641625),(1442,129203757637771),(1443,69823657419017042332819571),(1444,100616656593031),(1446,8523233532200489115763),(1447,999886538987937931),(1449,9445746397715736666272),(1451,842273747041992818),(1452,9445746396615218028701),(1453,77380587624860028940001395),(1454,119311374540934),(1457,999917328266371207),(1459,8191327264456335057010),(1460,1013412731167121555),(1463,1400655221998616608),(1464,284753715345052498618726211606),(1465,3579078226246335963158),(1466,999919527894032538),(1467,10551929440923711389721),(1468,8670983144970533838963),(1469,124807925784691),(1471,70730536107026071684268170),(1474,127007620407462),(1476,4503239689706928515274841466798220),(1477,9187491980683735875734),(1479,16926990841650492131688462),(1482,109412682498185),(1483,29319698144468883111936022),(1485,309521584070549423609721593878),(1486,262466865186225991416331452422),(1487,9187537022178104402101),(1488,29319698112917294823981078),(1489,29319698112917294823981070),(1491,10551803340134145040406),(1495,515043509127709532471063355532),(1496,12765709902292852490266),(1498,29319845736440270149648410),(1500,1139539913509396685),(1501,999886538719543441),(1503,986376289995956366),(1506,26296202859679909463449626),(1507,16926990841650492131721238),(1508,8191345281052122964082),(1509,12987052816778052313120),(1511,66496823744058005826723980),(1512,8486502191785355919560),(1513,1589788262728417302),(1514,1116992773347090489),(1515,8191268687422998921355),(1516,999917878962176135),(1518,1121520017039089872),(1519,10551929453568162258970),(1520,8043618172539877081231),(1521,116010826260627),(1525,8523413677836462268531),(1526,1121523315976364201),(1527,1121520564311597170),(1529,16711950558),(1532,16980386014),(1534,76473229073770815925461207),(1536,1013410532143898771),(1537,12765561280205473407007),(1543,11585118263981107462186),(1544,36574286156377732552253472),(1545,1053944579198648486),(1550,10551893412126692425745),(1551,101167352135815),(1552,9298276030114096889970),(1553,968361891486474387),(1555,633900564749437275705580118194),(1556,37783211944482009621430304),(1557,999887088878067851),(1558,4612208486017445355549),(1559,16980386007),(1560,129205166858375),(1561,12765709898993713274909),(1562,1540340479806816278),(1563,284744042757759830836367278102),(1564,9445872510600199233693),(1565,1135036313882042570),(1568,96768433021074),(1569,8338932741693915963506),(1570,12618117929806504124441),(1571,348491185024837405443428870524907521572886),(1572,15839346858),(1573,277331515939597768003812868140),(1575,309520072027714081350872203293),(1577,6863013045421294633075),(1579,1121520564580032626),(1588,11806461196059701379097),(1589,842273196212314227),(1591,1121523315976626377),(1592,1134973634403524720),(1593,1139534962686836850),(1596,1139547610493157490),(1597,17181663391),(1600,1819510327235371014),(1601,127008761258150),(1603,8523395679932774531207),(1604,851280397144834163),(1605,6899902032168378056819),(1606,29319845686869884500394006),(1607,1855518784363036704),(1610,1121511768487010418),(1611,8338874179505261527154),(1612,8191183131674529751187),(1613,1117019716349247654),(1615,986406529921523826),(1616,9334894774494520754291),(1618,9150625510283239743623),(1620,16980582622),(1621,8191327264457543311495),(1622,37782916796570231252451357),(1626,8523395679932774801543),(1629,1035927981665894568),(1630,12618117929805699014681),(1631,11806479192865622130720),(1632,75263749811297729922900116),(1633,11806479192865622065184),(1634,1135041810835865715),(1636,6936818044912748806259),(1637,3579060207452397232153),(1638,1139547609687883890),(1640,57124143269711187126960142),(1641,8744666513181148037259),(1642,9445872505652396794013),(1644,65288746528717261354746001),(1646,950359589014364275),(1647,529893348768457662137108791310),(1648,1017933924591100018),(1649,9335174020214560358581),(1650,1067475172176052429),(1653,9335110974215340597362),(1655,1040433231030558870),(1656,9298217483321491423404),(1660,123616834470152191827386402),(1661,93696068076206599713513494),(1662,10551929453568162258958),(1663,517249969341432039186687935647780430217282),(1664,981886980864598043),(1666,1121520566325100658),(1668,1135011022429913265),(1669,1040432681274564761),(1670,842266599142613106),(1671,1139539910891798685),(1672,12987052816778589241376),(1674,9335174026812368273522),(1676,127006882013353),(1677,1117019716349272262),(1678,35063091916325800731099158),(1679,12987052816778924843040),(1680,9445854489054595588249),(1682,12618090910408166268950),(1683,12618090910408166268998),(1684,309521584070535900715876286496),(1685,981886983951990811),(1686,284753715345052483775252078606),(1688,309514329630111447007919161370),(1689,1139547609419415733),(1691,606662256222175263997708968090),(1692,1139539913039519931),(1693,16926990841650492131713038),(1694,118208171548817),(1695,1058472919582457970),(1696,1116996623853338792),(1697,8191178615430451503246),(1698,136355079987377),(1699,1040434330541932691),(1701,1121525515335049330),(1702,116009685147786),(1703,940940819941210074808477777952),(1704,1490998),(1705,12214460470),(1707,129205167079578),(1708,309514329630138468605683433504),(1709,9003029023752843591794),(1710,11843318655411644792849),(1711,1058448728715944075),(1712,8671010166015790235762),(1713,123615100291544634567647238),(1714,124257498996850),(1716,11806208973589042167833),(1717,1058448728917270685),(1718,102816485294234),(1721,819734300642762767),(1722,1058472918575620231),(1723,127005405356167),(1724,29319808829436374502596625),(1725,129205234262170),(1726,129205234262043),(1727,8523418181985845526698),(1728,981904030141407378),(1729,1035927981263011974),(1732,999920078253801619),(1734,309521584070535900715809177632),(1736,1058470171877130378),(1738,633900564269754368099884785778),(1739,1153060607593160877),(1741,71032915261992454740557938),(1742,127005405561001),(1743,103366643761299),(1745,1058445429510029451),(1750,571996609764109550677930729494),(1753,1135011021960126620),(1754,98416425255046),(1756,1053944578527420558),(1757,1035948325248360595),(1760,9335174024060434964594),(1761,127005942538390),(1762,80273879416966),(1765,138554371711148),(1767,6272586602631016144947),(1769,968361341193633816),(1771,55915217450096557952253966),(1773,129204025663563),(1774,12483174458),(1775,11437499272096421175334),(1777,1445686270402904102),(1778,999887088878010503),(1779,127008760782983),(1782,10551893411576533925905),(1783,963870386017198219),(1785,67103463626397585247453299),(1786,127008761258119),(1788,127005942538291),(1790,837756402579406875),(1791,999887088878035079),(1792,12617969311018801094687),(1794,1058469622188712090),(1797,1835104),(1798,12987070831177165439005),(1799,986376289995923603),(1803,103366643810474),(1804,103366643810477),(1805,36890498983180096093560860754773688435),(1806,98967590600768),(1807,100617260572807),(1812,1040455773099180166),(1813,1058472919313989746),(1814,1058473471284396146),(1815,102816753819818),(1816,12416532649),(1817,999886538719502471),(1818,70125962426643834552836167),(1820,995415378779332754),(1821,65289410570967669760229511),(1822,8191178618729053544595),(1823,837764649587949706),(1825,139103993348269),(1826,102815948292238),(1828,6510223377),(1829,129205167136937),(1831,1121523313359126711),(1833,999886538786676871),(1834,990912328101421083),(1835,77380587624860026725048435),(1836,1139547609419391129),(1843,1058470171877269642),(1845,549710667370013839713662861458),(1846,71032730830600308893786227),(1848,11812397191),(1849,127005942538416),(1851,65893393987035604224016527),(1852,837770698042974323),(1853,8670969634721742692491),(1854,129758144512139),(1858,65289410557456870878118033),(1859,1049465722005487786),(1863,1058472917166080071),(1864,136355079987368),(1866,770202957992124550),(1867,136904701657257),(1870,9482747978299311702166),(1871,117269494288334069109948482),(1872,8043694749126906568850),(1874,136355079921832),(1875,37783211921949165929889821),(1877,1044962118284271751),(1878,14295900304),(1879,963853889651286094),(1880,9445854480806043885734),(1881,37783212025555599678210098),(1882,11812520075),(1883,1116971880478400527),(1884,941344690761965702),(1886,34760233285634986286137366),(1887,15637749902),(1888,819738702582046743),(1889,83566574952471),(1894,76170591776981236353024093),(1895,134705946517685),(1900,7785363769252576936051),(1902,29319845686888028321480733),(1903,999919524135018579),(1907,559616001109942325397215953010),(1910,8191178615430451536019),(1913,11812429963),(1914,1117019716348870822),(1916,8191178615430451511449),(1917,828762947421618314),(1918,824246153117810826),(1919,6863013045421898522739),(1920,1035952721482965170),(1921,1135036313881641130),(1924,129205234262192),(1925,8043492070650799120522),(1926,792724804486750352),(1927,837770147884507251),(1928,1013430877135913114),(1930,711653962940539014),(1932,117651435413527),(1933,1013426478417846350),(1935,1117019716348993704),(1939,1121523315372531878),(1942,1058448727910523015),(1945,9335052420824926757018),(1949,103367622207080622914215958),(1950,1040432130646302859),(1951,284753715308100461477128036381),(1952,11806956639297712128032),(1953,101167351849095),(1954,1153058407831904440),(1956,8523359627492967194739),(1957,123155906756641),(1958,999919524538212491),(1959,195611150781955346336275677201),(1962,127005942538418),(1965,986391134543888539),(1966,1040449723772100767),(1967,1040455773099319430),(1968,11437499272096421175318),(1969,1022419932166848682),(1970,1121521114201645228),(1971,75263934305761714184126609),(1972,8670992149968684671127),(1977,103366643785875),(1979,1134992874514653262),(1980,98967590600782),(1983,626465065610260106654147494003),(1985,11811512359),(1986,842273745229897842),(1988,123314123386405015691821122),(1991,11437373169657520111647),(1993,10588822941716789379103),(1994,74961997971732838896312468),(1995,74962071826273025092026482),(1996,65289927079803932852248712),(1997,127005942538263),(1998,2398346975798534291481),(2000,968367938397724810),(2001,15705309280),(2002,8671010163816297185394),(2004,581901642158441217897450758258),(2007,623996741871657931575458627698),(2009,1157543865919889555),(2010,130307631538349),(2012,720663361889706119),(2014,122408351372412926619615298),(2015,1753174),(2016,129207784661131),(2017,1040432681274515591),(2018,6863017558368784269427),(2019,1324114368828596230),(2021,136354945843383),(2023,999887088878043281),(2025,129207784308875),(2026,11611021451),(2027,1040455773099180175),(2028,1121530462734844057),(2029,134702456807590),(2032,990912328639266843),(2038,86871284777103),(2040,117570471175457090184601610),(2042,1013430877135978650),(2045,12986944724889504055321),(2046,11843327642267988451354),(2050,19647258443769736931442730),(2051,4125806661722910743014263376384913609589063714),(2054,129206173704365),(2056,127005874282511),(2060,103916131229862),(2063,1058443230822129803),(2065,1916992),(2068,6973711533059362496566),(2072,43221496398194943306489878),(2073,10588822942266880737311),(2077,3288653839),(2079,15436562490),(2080,11806208971389213605905),(2081,16912449615),(2082,2064508),(2087,1277980),(2088,981904030141407387),(2089,12986944725439192760335),(2090,107),(2091,234),(2093,3579060206902842753046),(2094,15033172047),(2096,9664471121),(2097,136904701427881),(2098,633900564749405747211666915480),(2099,61579160985631),(2104,100616656568462),(2106,9335174020214291865753),(2108,15385107038258567241778),(2114,1062978719373934731),(2115,828762946549137542),(2120,1134992875521056829),(2122,981870488190181403),(2125,287236849089221411937397956634),(2127,11437814554856864014358),(2128,206716307021912),(2129,846779545893945483),(2131,981871590655615111),(2133,986376289995858059),(2136,981886983952621703),(2137,66498483964537087903039633),(2142,986374640459890766),(2143,62870046285209169762017416),(2145,8523413693229826498733),(2151,123155772473377),(2152,113643491624268673533354039),(2153,6973711525362110013470),(2154,6973711527561803710492),(2155,1116992768381034553),(2158,98967590600816),(2160,111829881506892948957519927),(2163,1499303),(2167,9335110969819709972653),(2170,76171071383316655280201876),(2176,8117283551094550700171),(2178,8670956114573656211590),(2181,5192923331459341321992208565862552),(2182,61579160985625),(2183,83570400698401),(2184,37781108803955435071840278),(2186,1139547609419407541),(2188,1134992875521319005),(2189,968376734893449369),(2195,1022435325195247754),(2197,614085967522769794793001386134),(2198,86446239720617418101612566),(2199,12654984380961251581974),(2207,8191178614880561422481),(2211,1058440481707704459),(2212,842273747645841542),(2213,230),(2214,7896012694752607789190),(2217,8486484127351483146333),(2220,968374535333167216),(2222,1135036308512653446),(2224,1139534415279677597),(2225,56825306493165181198278796),(2227,842260551895662620),(2230,64986551913254707258335368),(2231,8191300207120281772121),(2232,284752808613717738307371589654),(2238,8191178614880561479833),(2239,118209782292633),(2240,138554237534347),(2242,121510666264714),(2248,9335065933273478963345),(2252,120409074057355),(2254,65289853522512868277403784),(2255,9150409306712719835270),(2257,702645114417717281),(2258,1022419930287661190),(2259,684613669787197518),(2261,684626315714240545),(2262,9150625516328473149574),(2264,1523770),(2267,1532075),(2268,71032730830567869609361547),(2269,534854175943384603354314457224),(2270,15704997946),(2271,136351656902713),(2272,1917007),(2273,999917878961627271),(2274,16913350780),(2278,27808651527885493341773846),(2279,37783396411922745173434393),(2281,123154966626337),(2282,284752808613717738307371589657),(2284,127008761372807),(2285,571996609764109550677863374870),(2287,1785946),(2288,138555109933278),(2289,16643981391),(2291,833266547921461360),(2292,86871082909729),(2293,127008761233591),(2296,842259452384034894),(2297,968361341193633856),(2299,14967038048),(2300,986375740105891990),(2301,8265145765399077544083),(2302,284752505349182113926925770781),(2303,14630469711),(2304,11806758473767282212896),(2305,102815814008966),(2306,1008892085954682913),(2307,12765664862997775466522),(2310,2398324453952106733582),(2315,837732760126152755),(2318,1044962122311319761),(2319,1139535512979595432),(2320,11843354666614263267366),(2321,11437499272096353927190),(2322,12618009843414642122777),(2326,1062978719844090065),(2327,2398324453952576544793),(2328,77380440032882043422941354),(2329,136901480022185),(2332,136351656296505),(2334,9335065933273747759264),(2336,9335065933272942092441),(2337,129205167005838),(2338,1058465771280498856),(2341,2398324455051618361358),(2343,11141234737),(2344,1008923974476628057),(2345,29319845736435318991872029),(2348,67707963312575267686416417),(2350,136351656575033),(2351,96718677800160054364004384),(2353,129204227285131),(2355,11342585991),(2357,1135026959375114318),(2358,64987511238522682488291475),(2361,1058470170803470504),(2363,100617461899402),(2369,65287861012938631364616327),(2372,9150296712868308394014),(2374,56826413324833400894414988),(2375,37783396492986988307603485),(2376,36574286205931623916429337),(2377,1121530462734835865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51429e813d12a1 0x1fc3278b9c827b 0x71490380810106 0x233c4838d0121c2) (w 0xb32040c10712be 0x2054040894f18e2 0x1f2c3b88a99100a 0x129c70087d30f9a)) (q (w 0x136c4a8899b0896 0x2d428e853d0a9e 0x31c454813312be 0x864084805911de) (w 0x207a040c13d108e 0x24f406389af1fda 0x54609e8171028b 0x4f42c288552399))) (q (q (w 0x41c4af8109094e 0x544483805911de 0x6be09980c71152 0x497442a8b0d1339) (w 0x12a439b8735123a 0x41c0a88907035e 0x23bc08480c71152 0x20409e821900b2)) (q (w 0x10843b3883682a3 0xa1c02283eb084e 0x254408780459f32 0x86409e808102a2) (w 0x355c82b4081800a 0xebc126413d9f66 0x4f428e87571a52 0x5464ce813f02e2)))) (q (q (q (w 0x1cd448e925d1336 0x23bc08481330e6e 0x20443481eb00b2 0x241a0d7c0c71152) (w 0x34ec4c982f7151a 0x119c49e80830d0e 0x266c2fc836d07c2 0x14ec23985330eae)) (q (w 0x452a0e2c5c703d6 0x6bc0e284a90936 0x16447781090b8e 0x22a40408869108e) (w 0x54c0a241af818e 0x16148e6819f120e 0x7ac02c88ef1d86 0x22a40408869108e))) (q (q (w 0x6bc4a884a7018e 0x516099895f0212 0x12a428e811d1a59 0x254425382c7028a) (w 0x257c42381eb035e 0x20443481090266 0x16447780c71152 0x22a43779056823b)) (q (w 0x191c4548b771a02 0x147469287d30ee2 0x23bc06388a91d86 0x424040886900b2) (w 0x181a0a2c13312be 0xafc61d899b0396 0x17d44ce875b230a 0x24f402d803d135e))))) (q (q (q (q (w 0x129c163814511a6 0x424099895f0012 0x204434805911de 0x7b40a84145823a) (w 0x247492e87351336 0x25442e3886b10c6 0x31c454811d028a 0x42402c88ef0266)) (q (w 0x4f208ec08110d2 0x17c44ce813f02e2 0x247443481330e6a 0x47402c88ef0102) (w 0x30da09ec0c71152 0x1cc209fc9071a02 0x24f209ec5c7027a 0x51606388a91bda))) (q (q (w 0x9441fc824f0c69 0x3e3c27f828d0d0a 0x269c3a48a550f4e 0x129c09f81450eda) (w 0x247410d884706ce 0x23bc761811d03c2 0x31c454810900b2 0x204434813312be)) (q (w 0x13fa02cc13d12a2 0x257c2539207036a 0x1db452a876b1532 0x4cc02c9095037e) (w 0x2542040c0c71152 0x264a040c081185e 0x10c4332864d151a 0x1c44848891c823b)))) (q (q (q (w 0x19ac2b38907023a 0x257c040899d0b22 0x209454c8a331116 0x16484a81bf0ed6) (w 0xc8c06388a90266 0x17ea040c0c700b2 0x87429e85c70de6 0xffc6388ea6823b)) (q (w 0x1cdc48e925d1336 0xb4c4ce8591023a 0x4cc02c888b12be 0x254476180f10682) (w 0x31c4548081020e 0x30cc617899c823b 0x1dac54c8515093e 0x47442381e5183a))) (q (q (w 0x4254445895f127a 0x171c078813300b2 0x3b0c08389510a7a 0x20606388a90102) (w 0x2c9208ecad10a29 0x32fc391835f17c6 0x233c00282710182 0x31c1ff88a9212a)) (q (w 0x26742c8891d2122 0x4564445813312be 0x241c49e86870012 0x23bc02c85c712fa) (w 0x4a4c4cd40c18102 0x3ec35b8c7110d2 0x2544253819f146e 0x257c4ce85910182)))))) (q (q (q (q (q (w 0x4cc45490951116 0x204477891d07fe 0x16603c80c700b2 0x1cd441b85b30bf1) (w 0x16408440c1807a 0x497408389aa80b3 0xfba084c91d11de 0x31e209ec10d061a)) (q (w 0x5166e08a930c4e 0x254492880fb16e5 0x1cc20a8c86912da 0x12bc268912b0df2) (w 0x159c02980f30f92 0x1f843b88a2d0382 0x7545b98bb50fda 0x130c0908b670a3a))) (q (q (w 0x278c0a884f70a16 0x257c46780b51116 0x22a448e81f50266 0x21a402c896d018e) (w 0x4841f740f3827a 0x104c3604121861a 0xddc5a088130dd6 0x1db44db897b1336)) (q (w 0x269c3f087850bae 0x5460fa89510822 0x34c7b2814506b1 0x54450b82cb1526) (w 0x26740fd89071ad2 0x1f842eb87850b0a 0x494420889a70f4e 0x21a4079812112a2)))) (q (q (q (w 0xc3448e81f5027a 0x31c454813312be 0x285a069c05912da 0xe5c70082f5093e) (w 0x30e41d7851d120e 0x1ccc3628ccd0d96 0x16144f1858b133a 0x29543b58a3312be)) (q (w 0x473417d40f38eda 0x285c18e826d093e 0xaa417a83d707b6 0x43747c78bc5123a) (w 0xf8c53d8e5906be 0x41c4bd88cf0e66 0x269c3d3876d0e92 0x8e415b412197be))) (q (q (w 0x19343fe880f0cda 0x2ec42268cff0f62 0x148428f8121133a 0x175c646851d24a2) (w 0x2a6441287e101e6 0x25ec5ef876b134e 0x2544083896d12be 0x2d483389250dc2)) (q (w 0x23bc02c896d0266 0x3ce06388a901a6 0x175c3c2831f0d81 0x103c4db87e10dd2) (w 0x2e845e2876d134e 0x7d40838bdf14b2 0x23bc4bd891d24ba 0x254407989671336))))) (q (q (q (q (w 0x31c454813312be 0x3ce069805912da 0x1e1418f84170d81 0x1f8437486eb0bae) (w 0x2f1c3b689a7136e 0x241a090c1bf1742 0xbd44ba8327072e 0x1adc20b86b30d82)) (q (w 0x1f8437486eb0bb6 0x1db44d38a33136e 0x25ec00480050ed6 0x162c4cd80f30986) (w 0x4cc4af805912da 0x21403f8490827b 0x3a7c3bf8ff10f8a 0x24f20a2c9250b0e))) (q (q (w 0x233c2ed81451796 0x516225895f12f6 0x26dc37486b70d5d 0x4f40e081450fca) (w 0x130c07885151486 0x48407c88690a16 0x257c02c896d1336 0x31c454897b0266)) (q (w 0x4f607980d311de 0x22a44af85c11279 0x4cc02c896d018e 0x51492e813c828b) (w 0x31c454906701a6 0x145209ec05912da 0x14744d88145821e 0x130c2858059027a)))) (q (q (q (w 0x11342b3413d81e6 0x32343b58b1d1532 0x14bc2c581bf033e 0x21a44ce81ef0a56) (w 0x3c4068810f142e 0x25ec05a851d0a2a 0x25b406388a912be 0x130c28584f700b2)) (q (w 0x54609e813301e6 0x33341d78f9d1239 0x175c3c28585133a 0x3e40df89a70fc2) (w 0x150c0a2419f83de 0x4f40a8819f10d2 0x23bc079850b0986 0x22a4099895f01a6))) (q (q (w 0x34e02c896d018e 0x1d0a079c4c324d9 0x24943a2413d924a 0x67e492877882a3) (w 0x1cea0d7c9250f75 0x249433441b5924a 0x7564928d62838b 0x3ef20f2c9251895)) (q (w 0x24942c941eb924a 0x8064928ff083f7 0x9ca000c9250001 0x24947c4421d924a) (w 0x2264928088844f 0x3a7a11cc9250565 0x249422a424d924a 0xac60bf87e884e7))))))) (q (q (q (q (q (q (w 0xace8a5892920ad 0xade28d84072295 0x66645490950331 0x22a20fec1fd1115) (w 0x481488781f52236 0x2e2a15fc96d123a 0xf48c842c78b8e 0xb362858c428597)) (q (w 0x48f2171c03d2481 0x171c43542ed807a 0x23e2e7808e85f7 0x1e5217fc12315d9) (w 0xf0471c41f383e6 0xc2646d8bfc860f 0x1ffa0f4c1e924a5 0x171c24d430d8b92))) (q (q (w 0x28612480a08627 0x1afa0f7c1ef105d 0x92414d431d809a 0xc7e2858d9a8537) (w 0xac2191c50b1dcd 0x1bc09742b18006 0xc9e399910a825f 0x211a198c26718a5)) (q (w 0x2474483888b0ec2 0xcde25f857c866b 0x67a139c36d04e5 0x33ec3744343836a) (w 0x72c355434b86d2 0x1cbc29a83830e02 0xac629862886b3 0x452a015c0050052)))) (q (q (q (w 0x2e6c43443638c66 0x266c1988af101e2 0x1434184d7133a 0x171c7df85c5007a) (w 0x47fc537914b017a 0x27821b5c0bd0b8a 0x1e421b7c36b0702 0x41c44a2835d0602)) (q (w 0xd7600182611c7e 0x89443043718056 0x17428888fb113e 0x177417a832f1d7a) (w 0x3ac460f85e50a3a 0x1b47b290191fb6 0x2bbc71f824b051e 0x18d431985ff05be))) (q (q (w 0xf439780050006 0x3efc2e485c52162 0xdbc1b5802b0b8e 0xdc4017803101e2) (w 0x13248968aa886e7 0xcbc02e8511044a 0x179460f85dd05ea 0x40647ed837b1d62)) (q (w 0x42c401e872f000a 0xdbc1b585c90b8a 0x1c78784d6865f 0x39c414782e1065e) (w 0x171400182df1c7e 0xdcc01780f10056 0x1a0c1a8402b86e2 0xdae1c880bd065f))))) (q (q (q (q (w 0xfac222402b8056 0x245c39b900d0c92 0x181c319873104f2 0x399c1508f8505b2) (w 0xb4130802b0006 0xcc4036436f8052 0xa41b7914b000a 0xdbe715914a8663)) (q (w 0xd4a1b8c02d04c2 0x1e9c1eb839706be 0x7043b589a71466 0xa41308c5286e7) (w 0x2302014c371000a 0xeac30381530962 0x1e4161821f1602 0x25c71880071012))) (q (q (w 0x24419889cb1f0a 0x98401482a105b2 0x277c1ae40299e86 0x2fca198c2610052) (w 0x20745a1435d8056 0xd744b4890b126e 0x98444b8857121a 0x196431a43719f7e)) (q (w 0x54c4b18df3131e 0x3fd21cfc0f1037e 0x224424f83c18b46 0xf365a18c451292) (w 0x34a434486351299 0x37cc1db885b0cb2 0xe7c1e6885f10de 0x26cc0df8ba702a6)))) (q (q (q (w 0x22ba1e6cfbf01e2 0xf3442888ad1686 0x1f2c4db8bf31f7e 0xf6c3d387ab134e) (w 0xdc4018802b000a 0x4a408b82dd05c2 0xb7c19880f10246 0xf36130802913be)) (q (w 0xddc17a8f5510c9 0x269c3cd839f072a 0xedc661896f0f4e 0xe7e1af80f1051e) (w 0xe7c4378377133d 0xdc41e6835d2512 0xc416f802b000a 0x3c40918129022e))) (q (q (w 0x277c16e82e10662 0xa653782610052 0x29bc46086830851 0x45c0918029025a) (w 0xdbc0158bf90662 0xa619882610062 0x82c0b58dff0f71 0x3efc4348ac70b9e)) (q (w 0x22a405a810301ea 0xec439f8201036a 0x233c4bd89070b7a 0x25b433a8868816b) (w 0xffc42a81f503da 0xf7207ac91d1152 0x396436890dd0c86 0x37c01a87b88207)))))) (q (q (q (q (q (w 0x45e10b814b029e 0x1b6c202850b0a31 0x5243dc80e907ba 0x14341c4803f1f32) (w 0x4372094c217022e 0x804073873f04d6 0x4a4004804900ba 0x3c4467897b042e)) (q (w 0x3e443487290206 0x22a447781071f7e 0x4a62e58e7a8207 0xe6c1d883b30f05) (w 0x7043b58a33162e 0xa8c16c433185ee 0x4a478c435d84b2 0x19f41db85ab1432))) (q (q (w 0x116a1b7c8ef133a 0x4c424f84cb01d2 0x16b409485811f7e 0x48340bb886906de) (w 0x24f432f8083066a 0x24740048003220a 0x215442388a90486 0x4a648388ef05ee)) (q (w 0x3404198807d05bd 0xc5c7aa88ef0252 0x24325897b120e 0x91448e82a30092) (w 0xa0417088a904d6 0x38b45a282f110aa 0x4a612c835d050a 0x277c4be80631915)))) (q (q (q (w 0xd741428e2d0252 0x4a6151800904b2 0x266c92e8b6f13fd 0x48bc17a88690342) (w 0x26241288627074e 0x277c170900d243e 0x2bf445483ff0332 0x61c03580631de6)) (q (w 0x24a4645841d02ea 0xa8c004897d11de 0xf62035c129123a 0x21a43d3820b0b7a) (w 0x7841a48a4b031a 0xec5448a7501e2 0x23bc48382f7123a 0x4c67fe83d88077))) (q (q (w 0x24742de8dfd07fe 0x224c17941a1920e 0x1e0c22082a9062f 0xe541b283611a02) (w 0x6343cd8ddf162e 0xa8c024864b12f6 0xcc648382f7123a 0x10fc169835910c5)) (q (w 0x49740c1889312da 0xf540f0885503ea 0xa8c19887a707b2 0x22a491788690252) (w 0xb8401d81a1123a 0x458a01dc06b11de 0x2d2198c18301ce 0x21547a79041020a))))) (q (q (q (q (w 0x18449e8331108e 0xebc0d082f70092 0x48bc43489070766 0x2d6170891d1152) (w 0xc5e151900d062d 0x211c42a89a71839 0x3404198893d0f4e 0xc5c2208061016a)) (q (w 0xec91783af10d2 0x6844548129123a 0xee03588ef05c2 0x1861b380f9027d) (w 0x127c69882c71c15 0x11ec0a885691022 0x5c17b8689010a 0x6fc07f80f10382))) (q (q (w 0x257c46782ab127a 0x262c3cf838d0fb6 0xd0492e8bdf1f7e 0x1e6c3d383d706c2) (w 0x4c458b87a10e9a 0x80205acd01120e 0x2d439f805700fe 0x6fc1eb836506c2)) (q (w 0x1e6c3a687a70382 0x25ec58b81310f42 0x2d66808907119e 0x12403f8117108d) (w 0x3efc07882010a86 0x233c0e08bdf037e 0x401c30d914a822f 0x1cfc08b876b100a)))) (q (q (q (w 0xd7c1b2925d06d2 0xbdc1a088cf12f6 0xec403088691a02 0x2d41db85bd0766) (w 0x175a08bc9070c96 0x1f2c51284fb1dbe 0x20a8c7a70f5a 0x13c09d80b90026)) (q (w 0x4e049883c8003 0x81c48786832219 0x22fc34187b8809f 0x29bc10485708173) (w 0xfa400f86d6858f 0x3712198c10b1776 0x1a0c31243358126 0x3514716435da40a))) (q (q (w 0x35dc941801f0186 0x24c0888dff04ca 0x4463018c968187 0x4404131801f1c72) (w 0x30c05c91471856 0xd745df8d6b01ce 0x194c56683310f22 0x78453780931a7a)) (q (w 0x174c027834f058e 0x30e34181a8803f 0x7c2e982c79372 0x1d41e581ba8663) (w 0xdbe151908486bb 0x240437a8ca505b9 0xdc64fb8097080e 0x372a0d3c11f034d)))))))) (q (q (q (q (q (q (q (w 0x60404a8cd30e2e 0xe36495836f0882 0x2e41b8c26506e1 0x172c39881a7071a) (w 0x96c34184d4873f 0xf5690b88ee879b 0xbd417b864111c1 0x171c2e785cb05f2)) (q (w 0xf962e788c087c7 0xf2467185bb1165 0xa8c195864087d3 0xcae51e82631ce6) (w 0x28748d883b714dd 0x147435b8cc51d9e 0x1c2439787050dfe 0x171c2e785cb05f2))) (q (q (w 0x5942e0890e87db 0x3c248d883f7876e 0x2a1a200d057075e 0x243a206c3570c4e) (w 0x24f4470868f0262 0x10348d881650b82 0x415c73983ed0802 0x171c2e785cb05f2)) (q (w 0x172c8ef914b07ca 0x222c6878d0087db 0x1a0c0f485c1133a 0x46c4687887c8803) (w 0x1dc442d87eb089e 0x150c6a885d70fda 0x477c82b83e50a3a 0x3a1c72144118b96)))) (q (q (q (w 0x1c1431f8f79052e 0x10044a184111a66 0x415c1f683e50e5e 0x452c2e591df1ce6) (w 0x216c1f1924a87db 0x100403e88e1121e 0x392c15182dd2362 0xdfc1c28d9d04b2)) (q (w 0x415c1f283ed2296 0x2f1a1c2c5cb23be 0x216c17b840181f2 0x5942e0841191c2) (w 0xccc1c18f092362 0x104e82b835f06f6 0x477c20983850d45 0x172c17c83e507da))) (q (q (w 0x46c21c2c5c70b9e 0x197c2188ca10fae 0xb6c03e90450ce2 0x452c1c28297147a) (w 0x171c2e782f907ca 0xe162e591df20ae 0x170444586971a01 0x2b9220bc68303d2)) (q (w 0x21f4487868f02ae 0x1f4784829b075e 0x377a20dc29705b6 0x106c8d889f314ba) (w 0x1f420b893d11c2 0xb6451e82db04a2 0x477c82b8243052e 0x1f41fb869c8837))))) (q (q (q (q (w 0x96472582dd2362 0x104c1c2841b0d46 0xd7c8a5905723be 0x173c2e582f907da) (w 0xf8a1c2c3e50b8e 0x28cc1cd83d50d06 0x48cc03e89f30ed6 0x96414782a305ba)) (q (w 0x171c2e782f91b3a 0x46c40b290572296 0xf8e1f285cb23be 0x21f41f4c50d07d1) (w 0x16142e5872f24d6 0x26741f489e287db 0x161439783ed0d06 0x172c8ef858d0b16))) (q (q (w 0x367415083e287d3 0x452c82b83e90d46 0x454a1f1c3850b96 0xfb693589910d12) (w 0x477c2c5904324d5 0x104c66a904e8827 0xf8c82b91df0b1a 0x172c39783850b0a)) (q (w 0xa041428506870b 0x365c35142858e5e 0x1cbc2c283e90826 0xf8e8a582850b96) (w 0x300c2b38d7d2361 0x10c42ec87e1145a 0xb0c177900d20c2 0x3e45e943e9a0ae)))) (q (q (q (w 0x14746a8885b0bae 0x1784380876f0b82 0x35ec1d38e2f02a6 0x415c3978ecf0542) (w 0x477c1f183e90d46 0x452c14285cb07ca 0x9dc31d40f9870a 0x11442298699013e)) (q (w 0x2e7472487f507ce 0x14c2558089036a 0x6fc6018565002e 0x1d54516874b0382) (w 0x1fb43f087e70ee2 0x27e45e893d02ca 0x445483a835f0821 0x243c4e689431a66))) (q (q (w 0x17642eb868d0a3a 0x5942e0893d013e 0x186c82a82e10dc2 0x2904487409fa296) (w 0x1c040a9851d0b82 0x3e47178d6d075e 0x27c8d88ecf0542 0xa141f183e90d46)) (q (w 0x1cbc8a5905723be 0x171c2e785cb05f2 0x27e1c282e107ca 0x3e615d82c30755) (w 0x27e2e3809f1c15 0x370a0dac36d0801 0x2c0c1cd428599de 0x35cc17b82bb93fe)))))) (q (q (q (q (q (w 0x1e6c0e0807d1d6e 0x377a1c2c9a7031a 0x48e447083db1492 0x2bf401d8683121e) (w 0x3bd412882cf1b22 0x415c8a582e105f2 0x144044403b848a 0x1e6c25581050736)) (q (w 0xbdc3d38291178e 0x48e447083db15ca 0x1460b288bd121e 0xecc3378a430205) (w 0x2d45e38b1110d2 0x161420983c900c2 0x23bc1ea891d24ba 0x14434185c113c6))) (q (q (w 0xe4417c872f0136 0x59482b905505c2 0x17fc18d824923be 0xf9404f91f70076) (w 0x272c2e785cb0b8e 0x48e41c28c8e8077 0x20c5724051921e 0x1a0c423891d24ba)) (q (w 0xbbc351405180a2 0xbe401d805105e2 0xb8404f85c70b9e 0xf942e591df02ca) (w 0x2a9c03e8ae48077 0xb847e2883f06be 0x449a028c2631e1e 0x1441248285228e)))) (q (q (q (w 0x3c3c1318f1f14de 0x415c8ef81650076 0x173c2e582f92296 0xe4404f83e50b8e) (w 0x14617b81b48077 0x216c298837704f5 0x156a04dc90f1282 0xfbc51e8285052e)) (q (w 0x46c8bf914b20ae 0x47dc01d809b0207 0xec081409b813e 0xecc6bc80568207) (w 0x26c44bd88cf0762 0x36d41b98ae523be 0x1f4135828904be 0xa8c16e867f0c82))) (q (q (w 0x29bc195835f1676 0x452c7398a3d04c6 0x26c34190570206 0xf9404f91f70076) (w 0x477a04dc5cb0b8e 0xf9404d810382ca 0x282c4c5409b8b96 0x80412641b5962e)) (q (w 0x28940428bcb0403 0x162c46c89870e9a 0x27fc7c1839a84bf 0x802135c7970f42) (w 0x2145e5897b119e 0x2f1c135874d144a 0x1a0c17b891d06d2 0xec08191df0b82))))) (q (q (q (q (w 0x171c2e782f907ca 0x23bc4cd91f70b96 0x21604f809b0d06 0x944147891b1bbd) (w 0x70403e82dd05b6 0x48e4487826b0e9a 0x9ae47082f71282 0x14c252852d0685)) (q (w 0x14e2eb85d9089a 0x26c081808504d5 0x173c2e582f90076 0xee04f83e50b8e) (w 0x435443e91f10751 0x159c0298564810b 0x8c418180850b1a 0xa4c14f91d90d46))) (q (q (w 0xb6c127868504b2 0x41407f8b0505ba 0x28940e081bf00fa 0x172c17c874d0fb6) (w 0x47dc1f285c70b9e 0x250445e893511c6 0x13dc01d88f7013e 0xbe41ab905680a7)) (q (w 0xec47b85c70b9e 0x243a042c5cb0682 0x93c78483af1316 0x173c2e582f9010a) (w 0x23dc04f89410b8e 0x14e02987ad0076 0x2168a591b71b39 0x476435183032405)))) (q (q (q (w 0x1a1470c8e170752 0x21f434b8821049e 0x13dc471815302ae 0x171c2e782f9010a) (w 0x1784320409b8b96 0x28f41318293053e 0x181c7e98e668207 0x238408181058d0a)) (q (w 0xbe4042809b00a6 0xf942e385cf0b96 0x2592029c03b11ee 0x23944408913034a) (w 0xd5c90f8abf082e 0x21478489a10d2e 0x27c1f2810320ae 0xbe4029808523ee))) (q (q (w 0x4142e585c70b9e 0x171c2e785cb05f2 0x3222029c03b2362 0x207c6bd871f1fda) (w 0x452c82b888b0336 0x171c2e782f90e5e 0x1a0c2e5803b2362 0xf942e0815303d2)) (q (w 0xec341835123ee 0x35ec0788cd0810b 0x277c0a9877500fa 0xfa413184b10542) (w 0xb84487914b20ae 0x47dc01d80532362 0x250a04dc08507ca 0x209417887a3243e))))))) (q (q (q (q (q (q (w 0x262c05b87a9107a 0x23844a082e121ae 0xd5c49e890f075e 0x1240444103a0ae) (w 0x2f1c05380ff002e 0x243c4e580b715ca 0x367c0a982f52472 0x40c6bd83a71992)) (q (w 0x452c82b893d0542 0xb842e385cf05f2 0x47dc01d80532362 0x22f42e583e5013e) (w 0x477c042809b11c2 0xf1c7bf40178b96 0x104c4f183510542 0x173c17c868320ae))) (q (q (w 0x47dc01d91b10b8e 0x12600b85850b96 0x35ec7bf81530961 0xf1c8a590570542) (w 0x1634024926b10fa 0x46c400b858523be 0x172c17c91f70076 0x5e1f285c70b9e)) (q (w 0xee489816511e9 0x12613384070c69 0x14e08c8035109d 0x47dc2e785c7058d) (w 0x3a41ee4017802e 0x5c496854a810b 0xa2c2878e2a8137 0x24b4046823c813f)))) (q (q (q (w 0x2ac059845d0aae 0x5c2a08a4300ee 0x467428a40ab807e 0x38ea059c0172376) (w 0xf7207fc5410232 0x10f439341038806 0x78400b8de4820b 0x2d8c28b41a5824a)) (q (w 0x69400b8f4b10a6 0x101408c876684d7 0x236c3a9855d0bf6 0x78400b826b0b46) (w 0x244056426b834a 0x2164239827b80ee 0x17d429e855d0513 0xa7e0d281e104d6))) (q (q (w 0xb3e03b89030b69 0x280c2168b9506c5 0x14e442c829f006e 0x7845ee85f50a7a) (w 0x290a135c26b034a 0xd442981e104f6 0x9ac7a5827b93ea 0x101456b429f834a)) (q (w 0x1dc03a83dd000e 0xcae8e180ac85b7 0x5240a780e905b6 0x46401a829f00a6) (w 0x9ac7a5885313ea 0x9ae0d281e1002e 0x78400b80350655 0x17d45b1875a853f))))) (q (q (q (q (w 0x78400b829f13ea 0xe4195429f834a 0x3d2c42c85f50eb6 0x6940f08017053e) (w 0x10bc70d8884853f 0x1d6c65584050072 0x3d2c42c85f50b62 0x69400281e1002e)) (q (w 0x6ac07f403984d6 0xb6a07fc5f50eb6 0x14c0a7814901d2 0x46407f89f5006a) (w 0x6940f0829f0072 0x46401a80b28073 0x78401c855d043e 0x9ea01cc1a5000a))) (q (q (w 0x2ce0d280390a7a 0x7847a582890071 0x3fe0d280b30aba 0x277c224867708e1) (w 0x28400382cf2162 0xdc5018021175e 0x11cc3ab807701fe 0x216406085330a72)) (q (w 0xe40598f4b0aba 0x69400181e104d6 0x1d9c3ad85f6806f 0x21644fa821f0a7a) (w 0x9c0d281e1002e 0xe601b84270046 0x3d2c2d385330a31 0x9c0118039006a)))) (q (q (q (w 0x8e01b81a5002e 0x3a92013c0171565 0x48b430386331d7e 0x9c018802f20ae) (w 0x12cc25a84e721ea 0x14cc4f38bd92386 0x12542d384930eb6 0x5c2ae885910c6)) (q (w 0x9e01b81a503c2 0xb7416f8281107d 0x14f408c8ab2805f 0x25aa013c017004e) (w 0xcc01740398cbe 0x14c0a791c30a32 0x27d401181e1002e 0x6940138f4b0232))) (q (q (w 0x1c14082568067 0x50c1ae81bb0666 0x11a4278885303c2 0xdc4fa87391486) (w 0x6947a580330a86 0xab43584053804e 0x1c2668b490622 0x1c541e383cb0aae)) (q (w 0x1ce42348005033a 0x214c0f0814701ce 0x1a0415f40a19e96 0x12fc68d81911232) (w 0x28439686db0d4e 0x140c029814701ce 0x8c00181e1002e 0x108c278811910a6)))))) (q (q (q (q (q (w 0x290c233846907c2 0x150c01b85370e72 0x9c0d28f4b0066 0x3d2c08c8017056e) (w 0x3d2011c1a5004e 0x26e401180338d06 0x8e00b81a5004e 0x30c013d05d1371)) (q (w 0x457442040379372 0x14f442685f50926 0x7c40f6800f069e 0x8c0f088b90f6a) (w 0x39ec82b40538b46 0xdc02980170b46 0x413c0f388c080a7 0x14e029897e8143))) (q (q (w 0x5c2ae853d0289 0x5cc7fa40b38982 0x14c26080b30b46 0x5c0ec4053806e) (w 0x3068d18a6e8167 0x17dc2fd859d0b4e 0x22e2061c1e1002e 0x236c3d9857b2346)) (q (w 0x8c061853308e6 0x2cc08a83c1152e 0x19c55d40c383c2 0x160c7fa81f923e6) (w 0xd3c1e080c3209e 0x78400b80b3022a 0x7e4115834e8167 0x6040b78ae70fbe)))) (q (q (q (w 0x78454b80230166 0x8c0c080b88167 0x762061c1e1152e 0x5c3ef81f91ba6) (w 0x3fe0f08a970046 0x468a08cc017143d 0x78407f81192156 0x7dc855883a81ff)) (q (w 0x21ec45c8119069e 0x78454b802301fe 0x2d6445b830c81ff 0x2f5c78841198b46) (w 0x62a0a1c5a3002e 0x168c08c80ed0e6a 0x3b408a91f881db 0x30c07f81430482))) (q (q (w 0x8c00b80b30966 0x2eea059c1e1152e 0x81c007834f1ba6 0x5c46488b90412) (w 0x2cc0f08a970046 0x78461540c380a6 0x30e02980170186 0x75c045833b1191)) (q (w 0x30c19090cf022a 0x78454b8023002e 0x2baa061c0530166 0x30c0c0816f0676) (w 0x7840298a970166 0xa0c02340538046 0x29ba023c0ad015e 0x18243fd40af8406))))) (q (q (q (q (w 0x12d427390f50366 0x14c0f080171cd6 0x2ce057855d0012 0x198481181ed1545) (w 0x12d427390f50c12 0x14c750855d03c2 0x30e0348009015e 0x1a40618aa717a1)) (q (w 0x342403940c3802e 0x6dc0d98339079e 0x157403881e10186 0x1c4059808d015e) (w 0x15741a782cb0b62 0x11cc2d38495015e 0x1a462440738926 0x3a4451838b21ea))) (q (q (w 0x169c02981e10b62 0x25fc03982d30926 0x2bc4bf4073815e 0x218c55c86928167) (w 0x78400b85a708e6 0x62a061c4930046 0x1acc07280cf0d9e 0x14543a38db5046a)) (q (w 0x169c23989e7096a 0x8c0f080170346 0x1cc059849300a6 0x3b604087b881cb) (w 0x2e478d86010259 0x354407280ed0d06 0x5c03980b30186 0x3ae2039c0af0046)))) (q (q (q (w 0x7840878f99050e 0x3a059c53d0046 0x2152007c7b50742 0x1cc061d1e90d06) (w 0x2f3c2664073815e 0x3961f8846508d2 0x3b61e583c90015 0x1332019c7390065)) (q (w 0x1cc2072c0e501ae 0x1cc01b40ff802e 0xcc48114073815e 0x50e48281b28233) (w 0x14541ee80d72165 0x5c08780df0c02 0xaf43438038829f 0x35c0d88333001a))) (q (q (w 0x3e6428a814b007e 0x37c08781e1002e 0xca01cc0af1372 0x150c019c9b9002e) (w 0x1dc235845f0072 0x2bc3ad855307ba 0x3a1201cc0170c02 0x14f401b414b8a82)) (q (w 0x7840a58039029e 0xe606f810f015e 0xe44fa853d0089 0x43c057802303c2) (w 0x25fa01cc0af12fe 0x7842fa81a30626 0x452c03980af00a6 0x26e40fa905c808b))))))))) (q (q (q (q (q (q (q (q (w 0x62e05780450297 0x62c45083311545 0x62e05780452296 0x1140c581191229) (w 0x1a0c4dc4119a296 0x6ec5f081408317 0x27d442981e124b2 0x15042a980328283)) (q (w 0x50429e854310a6 0xcb4038805300e6 0x27d442980230072 0x14e05781190a7a) (w 0x8c01c808d0659 0x2bc08c853d13ea 0xfc07680328283 0x1c40298141015a))) (q (q (w 0x150c42989f5065a 0x78401c81190a7a 0xce03980af0046 0x2e201cc0630285) (w 0xe4029c68300b2 0x1d5c03b8047025a 0x11423985330a72 0xcc7a5855d10b2)) (q (w 0x8c0f080af00e6 0x327c03390be8067 0x183428b832d0082 0x12fc19b897716ea) (w 0x8c0f0801702f2 0xcc4fa88531e96 0x1c40d181b68073 0x11601981e102ea)))) (q (q (q (w 0x25d40b880df01e5 0x3d2c0198023065a 0x224c429404790a6 0x19c921407393ea) (w 0xf0c1df800b00e6 0xa944fa8039008a 0xcc429804702ea 0x6c201cc9b90176)) (q (w 0x428a022c0e7077e 0xf0c946832d02ea 0xcc01181e100ea 0x11e4fa88531e96) (w 0x78408d82790155 0xe47a5885313ea 0x1d60cd89b880e7 0x2401c8073062a))) (q (q (w 0xcc023800b02ea 0x5d403a407390a6 0x2401c831510a6 0x46c66c40398066) (w 0x27d4023800b0072 0x11403981e11e96 0xcc7a5885302ea 0xa043c6400b83c2)) (q (w 0x6cc006803f22da 0x5c408780df008a 0x8c0f0800b065a 0x27d44298f4b0066) (w 0xc0c25b400b808e 0x3a1401f83dd001a 0x23540b8810f01be 0x1c403b832d1486))))) (q (q (q (q (w 0x214c4fa80470016 0xcc01181e11e96 0x2a446a82408017 0x2c01181e100ee) (w 0xe494682408073 0xcc01181e1077e 0x43c181811c8073 0x5c01c82d30482)) (q (w 0x14f4019802303c2 0x1043ad40398016 0x3342fa814901c2 0x14542d380d701b2) (w 0xcc0f0810f0c02 0xfe29e801705a6 0x25e446983a30699 0x5c01f823f0f6a))) (q (q (w 0xe4005853d0046 0xe401f823c8073 0x1d9a01cc00b0046 0x3e6414385fb0f82) (w 0x87c007810f0166 0x78400b853d0072 0x4b2007c00b0046 0x2c007802300a6)) (q (w 0x8e0f688c0801f 0x17d40d984e70b4d 0x168c2d883068073 0x3a42d340398072) (w 0x322a01fc38b0bea 0x10405681a300ca 0x46c01f85ed0eb6 0xbec01c82a70a2a)))) (q (q (q (w 0x78400b817500e2 0x14f400780090066 0x8c1a7400b8016 0x28453780c30016) (w 0x2e019806f14de 0x23c6118b4f0669 0x3472007c20d002e 0x8e25186bd0a3e)) (q (w 0x89c27e840f0bb5 0xd22019c59703f6 0x269c0c68cfd0032 0x11dc5504019820e) (w 0xe62698ffb08ea 0x9dc126861f04a5 0x347c3758419002a 0x1f8440a813b11d6))) (q (q (w 0x1f4c3e5875f0f32 0xdb407e8cbd172e 0x10600b8fbe807f 0x1b2c54f863d088d) (w 0x11e00b80c8808b 0x1044d08527069d 0x1c6155888c80cb 0x1a0c68084f516ed)) (q (w 0x171405e84a701f6 0xdac039c5c523be 0x1d602080471296 0x1cbc1508ecf2461) (w 0x247a050d057011f 0x415c31f92450536 0x2a62e4803d0b8a 0x2a43828221070d)))))) (q (q (q (q (q (w 0x1a0c27c91df094e 0x230403980a10e5e 0x10403a85c50b92 0x2f428e804700ca) (w 0x2302032c34f008e 0x1942e480738c8e 0x199c43480470cce 0x18a40234065808e)) (q (w 0x1724436404780ca 0x1d600b85d080cb 0x1ebc3b8875f0439 0x3fec5d087ed02c2) (w 0xfb48e789908143 0x2ae0ac80748153 0x24844a081ef1159 0xddc34882c8815b))) (q (q (w 0x2ac2e680ad002e 0x38d2057c0470082 0x207427e86eb0c6e 0xddc13189370fa6) (w 0x25c449989bd01f6 0x173453780af1142 0x2ce02380410156 0xee489803b0161)) (q (w 0x2502058d12f1a49 0x2ee47888ad0072 0x2bc46f8039121d 0x5c0598fbf008e) (w 0x2be05585cd1182 0x475417b847d171d 0x1e9c14689148193 0x32447e86ef134e)))) (q (q (q (w 0x239c7d1893306da 0x217405788a112e2 0x2cc7df80ab0b9a 0x3d2a055c017008e) (w 0x2ae055804f0da6 0x210c338829d1195 0x5c6758fa5063e 0x2ac17c40038006)) (q (w 0xc53380b8815f 0x1a440ad914b055a 0xe023905706ee 0x326a054c0a9207d) (w 0x98c059c0170c06 0x25740e491c48193 0x2a600180a90192 0x2a3c53e826122cd))) (q (q (w 0x3361858d5f11ae 0x33434281c912b9 0x256c00190450efa 0x2bc53783770152) (w 0x2ac02380171342 0x2a605689528007 0x1a4402081ef1279 0x29bc46080a906ee)) (q (w 0x11c00b80030b9a 0x26f40648fa28007 0xe00180ab0153 0xc53782070151) (w 0x180c6d640038156 0x476c1fc803e8153 0x35448a582ad12f6 0x3b0434880171f7e))))) (q (q (q (q (w 0x11c34880171f7e 0xc5ea80ab23be 0x26dc850403f9342 0x26cc0b2876d0242) (w 0x175c00a8272815b 0x1e643f0813b068e 0x1f4c3e581610ebe 0x569128a591996)) (q (w 0x1b02057c003237d 0x42845a083290832 0x4e409d85d70f0a 0x1f2c3af87e1102a) (w 0x3f49128b970fa6 0xfe405489ea819b 0x5c7df80fd019a 0x248405788df1226))) (q (q (w 0xfc00180ab008e 0x260201fc03f2046 0x9447d240af8c06 0x1f4c3cc88eb1f52) (w 0x26f405483f9197a 0xdb400b8fbf01fa 0x26f2066cfa311ce 0x25c40668fa3015e)) (q (w 0xc0558047007e 0x2be1288e8e807f 0x3efc47081ef11bd 0x3362e688c1002e) (w 0xfe4054861d1271 0x6542eb40a986da 0x1d7c3f081390002 0x543e987cb0ee2)))) (q (q (q (w 0xdb49128a591542 0x561e1872a8003 0x22f400080a920ad 0x2ec0668039126a) (w 0x3efc05580471182 0xfc2e6885d0abe 0x13c7058003002e 0xec44c40019c16)) (q (w 0xe61bb8a6e8007 0x20746928b4312c9 0x296c47d403b8fa6 0xc1eb8949076e) (w 0xc1468a6e8007 0xe401d87af0ee2 0x172402089a1007a 0xe02380010b8a))) (q (q (w 0xedc3d7828d112d 0x4a245a18d29103a 0xc07d88af1132 0x1042e4803d1342) (w 0x431480470002 0xee03280008007 0x47aa01cc03914b5 0x20541fc8819149e)) (q (w 0x3ec5a189dd114a 0x1c7401c80f1026a 0x23a409684a70d12 0x3efc2e4803d008e) (w 0xec00085c5002e 0x23a401c871c807f 0xec7df803d0b8a 0x172400b803f10ba))))))) (q (q (q (q (q (q (w 0x248c09640398002 0x1724001803900da 0x682b80010b8a 0x414c0e140038532) (w 0x13ea01cc54509a6 0x26dc3a48a550696 0x4001885a8077 0xe8a68f548003)) (q (w 0x1b245f78301184d 0x5c397807b0d2a 0x13e07183dc807f 0x19600b863f1161) (w 0x1d2001c0030509 0x2dc41a840a9837a 0x2a4333804723be 0x2ae00b8fbf01f6))) (q (q (w 0x2ac05dc4d70151 0x2ddc0b1821c8157 0x1ebc3b8875f06ce 0x237447a88b511fe) (w 0x3ec6928b710fa6 0x1d343d3821c819b 0x1e5c0c681610eba 0xd9c17b8f61178e)) (q (w 0x255c48988e511f6 0x2ec07d80cd1186 0x11c00b8fbf0156 0x272c7968456819b) (w 0x2e7c20686270102 0x199c6a882a106ae 0x2c4c3c84081a0ae 0x3324696807d2486)))) (q (q (q (w 0x11c150808123be 0x5c0558fbf019a 0x20600080a920ae 0x415c040860706ad) (w 0x23a040c0cd0156 0x315c3028d5720a2 0x2a600b8305192a 0x2232040c0810175)) (q (w 0xa3c32c83b71fc2 0x1a0c57d84e111ee 0x4114793855523d6 0x415c0019065064e) (w 0x406475885090592 0x98c142837b1fb6 0x6f4000872f14de 0x222001c0170b8a))) (q (q (w 0x5840af8e490036 0xd9c5e280a123aa 0x22f448789332496 0x46c434182f7126a) (w 0x3ec0de82c91aa2 0x11c00180a19f7e 0x3efc07d80810b8a 0x24ec0174003802e)) (q (w 0x9747e280db06be 0x28400b8a6f04c6 0x171400080470006 0x5c7df80fb0102) (w 0x98c28082d68007 0x1bbc4d49200808f 0x243c02388e106ce 0x415c34182a1125e))))) (q (q (q (q (w 0x6f400080170592 0x452c04080030b8a 0x11e34d90568007 0x28600180010e5e) (w 0x341435a804f017d 0x49cc21d857310e6 0x157c37080650c06 0x4027d0570b8a)) (q (w 0xc04080a1037a 0x1344604003a296 0x430a040d14b0006 0x258401f801712b6) (w 0x446085cd055a 0x28618e9056807f 0xc00088c1007e 0x1532000d14b0102))) (q (q (w 0x3d2c0008a6f040e 0x199c03940038002 0x600080030b92 0xe7bc868321b9) (w 0xd3a01fc06520ad 0x3dc6b940018002 0x6fc0e186ef02a6 0xf4c2ef40658542)) (q (w 0x24ba040cf6100e7 0x2ae2d780170d8e 0x417e83791ea9 0x1cbc7da8e568177) (w 0x34642458706817f 0x16e461440cd9ef2 0xf3440490451eee 0x3341218293017e)))) (q (q (q (w 0x1040558a6f065e 0x46c405d826303fe 0x2fe02680170ba2 0x3d24048882d0171) (w 0x7fc000888f0306 0x2e8a066c263002e 0x3e403e848b02a6 0x3c46e18599005e)) (q (w 0x2ac05d80cd017e 0x98c00b91b103fe 0x451c93b40ab8002 0x2ee13180010492) (w 0x3ed4177836f0131 0x3f1406d8989005e 0x2bc4714824f0176 0x400b839109e6))) (q (q (w 0x382a05dc263009a 0x5c2e880bb0156 0x2fe6a880ab809a 0x23e447b803911e9) (w 0xb0449e40cd820e 0x3efc08380391282 0x11d427e40db802e 0x134c3b68d1114aa)) (q (w 0x2484487902300ca 0x2fc08385af01b6 0x36e00b80ab1f7e 0x37e00b85af1f7d) (w 0xf6c688809d0111 0x1f9400d815f02c2 0xec8b88bc70f56 0x22f44a0923919be)))))) (q (q (q (q (q (w 0xbdc7df81070072 0x134c1ce8d108037 0x37c00d8921121e 0x41c02680db019a) (w 0x5c0558fbf017e 0x3efc2f180648037 0x6c705403b802e 0x36d46d191bc8037)) (q (w 0x370c7aa82d71f8a 0xe04131843504ba 0x322a032c001002e 0x332402a82c31882) (w 0x13404782a10006 0x4704000872f1a42 0x373c23740898d06 0xc66482c31eb6))) (q (q (w 0x5c7df808f0542 0x2384000872f1a42 0x1fda044d0570112 0x383427d887d093e) (w 0x269c8228a550fc2 0x34e40d6843b0eda 0xe429a90570dde 0x4044851d1aa2)) (q (w 0x243a047c0171f7e 0x224047851d064a 0x3efc8d88d51020e 0x196026801700ca) (w 0x13400b80bb0ba1 0x274c03881308113 0xd64137844b02a6 0xd841db839101ce)))) (q (q (q (w 0xd7c38089d106ca 0x348415a9045161a 0x24747df81070002 0x13402a80170e5e) (w 0x40342bb826e80e3 0xc36e846f01d2 0xd9438089d100e2 0x4114586835f06c2)) (q (w 0x1541a2888b056a 0x1a0c1c8804d123a 0x41c000872f1a42 0x19417b80171f7e) (w 0x147c29088ef2382 0x1a0c00b8fbf0a3a 0x41c01c891c80e3 0x3efc341807111de))) (q (q (w 0x8b47594039802e 0x67c1b28777038a 0x112c35b83b7161a 0x41d41ac8701208a) (w 0x4397831b0706 0x6e2038c2f70c36 0x10ec2b681cb010a 0xb1480690ef0aee)) (q (w 0xe001846f0586 0x24d4325893d00e2 0x5c7df8107117a 0x43978d2105ee) (w 0x147c2908071a0ae 0xbdc1a2887d0a3a 0x21600b8fbf020e 0x23e5d08e550725))))) (q (q (q (q (w 0x16ac0118071091a 0x41d41ac90450876 0xbdc1a2887d0002 0x21400b8fbf020e) (w 0xd1443e8003127a 0x5c7df810705ee 0x415c000872f1a42 0x1e9c00c81d48007)) (q (w 0xbdc67c8cc30262 0xd840d78071876e 0x19bc8228b0d0046 0x122c246807708e2) (w 0x10ec49e808f0902 0x145c04288bd126a 0xbdc1a2887d0aa2 0x14d42258fbf020e))) (q (q (w 0x13400b85d10006 0x243c47090570002 0x174403280890072 0x382c00d804d002e) (w 0x3c7a001c04d1182 0xb044af401b97d6 0x1d3c0408cc28047 0x393a01cc7af0f32)) (q (w 0xdc00140658702 0x41c9114003809a 0x12e02587b8809b 0x39e2001c0032295) (w 0x22a2040c00106fa 0x226445688950d22 0x72c3ad85f4810b 0xf402d80010a9e)))) (q (q (q (w 0x28f480f914680b7 0xa8c0948263154e 0x199c01580bd00a6 0xec09f40898006) (w 0x23bc083891d0b8a 0xee02080030cce 0x45c0cc821900b5 0x2474477803b24ba)) (q (w 0xf42e280010112 0xee00186670b92 0x22600b802b1ebd 0xee8a5803b20ad) (w 0x23e333803d1339 0x14c9318081228d 0x98c05e885512fa 0xac01d86670b92))) (q (q (w 0x93c044402b8006 0xae8a580030056 0x426a035c06b014d 0x34044838081876e) (w 0xffc02d83cd00d6 0x171402c8855123a 0x10433385c9007a 0x23c0158d5103c2)) (q (w 0xee82b80030076 0x263c3a4909f1fb1 0x2c5c35b86b90f3e 0x40fc0b283b72136) (w 0x1a144c889eb06ae 0x1714000803b0c0e 0x35440838003007a 0x17148ef80410056)))))))) (q (q (q (q (w 0xc2e488c10006 0x1c4218e288007 0xc041aa4007802e 0xc000826306f2) (w 0xee0178dc28057 0xf61db8a4d0ed5 0x1cbc366856b0e51 0x1022020c0031aca)) (q (w 0x1047d78cf107d6 0xc00b86031f52 0xae82b802b0492 0x2dfc75a8549005d) (w 0x98c685817d14e2 0x10600180010192 0x3e5c7d482591f49 0x10482b8003002e))) (q (q (w 0xae8a580750056 0x284020c3811a15 0x452c01580750002 0xc15682cc8057) (w 0x5ec686405b8056 0x1e941498399047e 0x1ae4018003002e 0x1ac12c82ad1935)) (q (w 0xac001801700b6 0xc159405b80ea 0xac02d806500d7 0x3604455405b8002) (w 0x1acc11a84590672 0x73c0e382df074e 0xa84767817b03a2 0xc143028d5f1aae)))) (q (q (w 0xc0008017059a 0x2d5c0bd823480cb 0x5c4ad830b1c3e 0x13b2044c0030002) (w 0x71c6c182df004a 0x3e40bd81d1039e 0xa4c04483891976 0xc00080170f4a)) (w 0x47c0651006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1826968),(1,1826931),(3,8523413698177226080424),(5,1761313),(6,98967590600851),(7,118208171581585),(9,87420771614736),(10,6899861498672421486706),(11,1827031),(12,124824800856404757194203143),(13,9150625516331157872755),(14,93702598165047054264844328),(15,1058472916696178721),(17,539778430713542864487787716640),(19,123155906297889),(20,129207717257351),(21,123160269373626),(23,101716906524814),(25,67797768039999964398932169738355474454),(27,15033679905),(28,71947000857817277339220382600986361878),(29,8523220019752809447566),(30,710615365687965782955581202463),(31,1121523315774922866),(32,1121523313090486425),(33,9335047882586253582369),(34,9335174024612539990130),(35,1153058409308135538),(36,1040455773166428295),(37,986388932970201200),(38,93695994163116321102151711),(39,75264155671195845446058098),(40,299616248301339463385859964953),(41,123704320245839),(42,120407127646320),(43,277328793864097631546246447120),(44,15100698736),(45,127008627220698),(46,4462669911486872350414054800654482),(47,1008923974476439630),(48,4422025842051427991240077463511065),(50,8486506696482615632031),(53,14966808758),(54,1058472921126355058),(55,14429937823),(56,37361029557394780168056576227783341733437218488351),(57,6368961373795884011951493940174897),(58,123160269373598),(60,2072801),(61,9187518997881440100524),(64,2535588437305548024408092587778074),(66,74960116142571912452898846),(68,67405658066205460896407690),(71,614087780948406201936350797980),(77,8671010166018608849031),(79,8671010164369073160306),(81,65288783350142316842197135),(82,711652313672458273),(83,71032915280009050729881738),(84,75264118777707148741091442),(86,164715609056293214607369159134857245483030),(87,1058472913676066855),(88,284753715345052498620337020950),(89,9150643533480929312882),(90,36225235698085299616916780016313040927),(91,34155733486830477442940945),(92,9799024774),(96,85772108693537),(97,10604380193),(98,916177787583101432530488442964),(99,10671513712),(105,80821755969562),(106,299607786041985620508739362830),(110,4766938252259756026205347163357319),(114,4422090243951269800677452645867635),(119,1103506163989913714),(122,1153043561001648161),(127,2097367),(128,8228234247457905778832),(129,1040449725651321031),(130,67103463585864089290883211),(132,614073269742803600643432112154),(136,71032915243979706371031154),(148,1058472917367611504),(149,6715326496793754263686),(150,86871619780641),(151,9150625494889741410419),(152,284745856294081232413839851546),(153,14698045552),(155,8523359635189951357043),(158,1823976541990764550),(159,4422025842051427950707680817176598),(162,8191327264458147045523),(165,1008893182311931935),(166,284745856257174233466464870422),(167,4462664967887481000125215976611985),(168,6511203194343999572902320936321046),(173,87421040345200),(179,129207784415405),(190,1040432129908039794),(197,123155906437153),(198,3383607),(203,8671010164365583343730),(208,56220880485832320147185712),(211,1040451924875534483),(212,86868935581729),(218,299616248522722925113529073690),(230,85222285762590),(233,8634116675668878155891),(234,15089702383366206349318),(241,8338914727845095194738),(242,33853944816845430664527916),(244,3579082731498452017181),(245,14942425704640249831496),(249,3579082724898160951313),(254,702623118883299345),(256,16617317571327355649384538369299767306),(258,123155504037921),(266,123705729695889),(271,86871888756769),(273,309514329630138468605683499040),(274,138550948626493),(278,194620672491619),(279,91819019944070),(280,94018043199622),(281,98416089710726),(282,124804368777350),(283,999886538988011665),(284,47688082829932397421023843468236267546),(285,14905419600110310195234),(286,92918531571846),(287,95117554827398),(288,99515601338502),(291,8670784962943738069126),(293,128105185640590),(295,15705333875),(299,96768365830279),(301,1135043453391888462),(303,583966414772609378673503750622413647503383),(308,67707741789491502785241119),(312,41873886874213373051508871978371203086),(314,277330306866150144393750085666),(316,100617193595030),(319,8191178614880561406016),(322,127005875413142),(325,1058472920454709362),(326,11806974655895244832800),(328,2332739577330310856690096788619295),(332,10201194520),(333,8670811987840976789619),(342,1859698),(344,102815008743563),(345,12550848626),(348,120406389178480),(349,6369444181292312450041462837887002),(352,36574175444400187866800160),(355,123155906306081),(356,1008923974879608944),(358,1017936123883069554),(360,968376186748067955),(361,139103321661585),(363,1121499123901980838),(369,1139534414742790297),(374,1139534415548457120),(383,1157527920853639303),(384,100617462112370),(386,102816485367922),(388,9335110970919221928151),(389,102816619585650),(391,102816350888050),(394,819754100241612915),(395,71031845184194746231505035),(396,837769598262722675),(400,123155772538913),(401,68312278770055771986509938),(408,129208119205921),(410,716152614832652422),(423,1245208),(425,828762947891413043),(439,129758144454795),(440,1157552112256934023),(442,11806461178465904492561),(454,1157554311548625035),(457,240186967199498103152007438358),(460,127005002817671),(463,1058472920723677343),(465,9482684923503998746758),(466,995413179554685074),(476,999886538988003467),(477,8671010157771130781831),(486,138555109056627),(490,837769593967476787),(494,14228750536),(495,460560846853634004508767567904),(505,37782326473739374294351901),(506,1139531116678127770),(507,309514329667081494149980225567),(517,569519521498012310903213572211),(521,138553095626845),(522,8523413693229624975475),(533,66800678634040638034854036),(538,1121523313090437255),(540,1008893737504464929),(560,129207784546474),(566,85767209066555),(579,8265105198911530410065),(580,633893310309008311802872291478),(581,15033565265),(583,76473708689116178658041971),(587,4766915968734585979564082393727114),(590,71032435525041651033727091),(592,85767141957691),(604,120410819158130),(606,117112149532786),(610,120410684416114),(611,8523359623643334262918),(614,981901281160478835),(615,9150643533480057020530),(619,15101280370),(621,123709622419609),(622,63145956778113885530151118148204986424),(623,76171477279255118197964914),(625,136903762043084),(626,511804786755282129721090455014657052999714),(629,1135043461982658740),(642,41874454786647333860862018646844899342),(644,14564253847),(651,121510733349021),(658,76473708734155476956676211),(664,1116976276981882958),(675,9335110970919087186035),(681,139103053611165),(684,5192910944804581848718746571702416),(685,98968060395688),(686,86871888822305),(700,67103500542411981167607923),(711,27808651527870649867673614),(719,6863017558367844589683),(722,8523382168583801094294),(723,123709286916241),(736,29319845736435318991872026),(752,842273747646120104),(755,240186967199484584104573526038),(757,7932852140254388469906),(762,1013430876934635680),(769,129208120270962),(770,15705358563),(772,1062974317032202355),(773,6899906535768945041562),(775,37783174906860529969782809),(778,9445746397716004675729),(785,26297162157928486757777430),(788,15101321330),(802,85767141728287),(809,129204227285134),(810,9187491980683265704093),(817,1417387),(825,1058458625931321514),(828,8191178615430451437703),(829,1022573837773095336522956595222),(830,138554371571884),(831,98967590625448),(839,37783101264017565484982304),(840,36574175444400737622622240),(852,134705409581170),(854,124808731189362),(858,124258908258418),(865,10884029392041627942946),(874,986406530055766216),(875,1058472916428152946),(877,1117027411990839411),(879,1135043461982617780),(887,86446866914381592246091807),(888,96723363845178457974505504),(901,8523395679382079324310),(905,9482743470853809397874),(912,134705007009907),(913,571983612040409045366091284506),(914,11611021454),(915,8191340768109532520602),(926,11843201539279130345503),(927,14315123789751604543522),(932,3449143),(934,3514655),(935,3547451),(936,856730677555863145197710762062),(940,1013428126947156118),(941,123709890822301),(952,3547423),(955,3187043),(957,3186983),(967,77380439947296056504737945),(968,98967590600846),(972,3547447),(973,3383611),(974,1418681716881014806),(978,8043744285425212391538),(983,3547457),(986,711649014735487006),(987,9445746396615419306129),(988,80273610948720),(990,1121530463204868153),(991,616562451916671906465533198450),(993,3383631),(995,3187027),(997,3383639),(1002,37783211921946417352228890),(1024,3579064710499651502097),(1025,102816418095243),(1026,3416435),(1027,284755830743754298146871984154),(1030,9335038901779036364947),(1036,3383667),(1039,129205166882958),(1040,851283145722757277),(1042,3416445),(1043,616567892599378012461369319538),(1055,98967926169768),(1057,98967590600871),(1061,9445746396062710735002),(1065,123155906789409),(1066,86871083188257),(1068,86871620321313),(1073,9187491980680044454033),(1081,1058472920589369458),(1084,9482612859316515086483),(1087,94905288935630121780789279),(1094,18136064199188913963876374),(1098,1116992773749678110),(1101,623978001565770236149292228686),(1107,9482747978299580276902),(1109,65288156192370657376477319),(1120,1294366),(1124,1008886590141939808),(1125,1062978720179241074),(1126,9482576801379686523027),(1131,1022417731398590602),(1142,9445746396616224661657),(1156,986376289995956359),(1176,11584848044704326213661),(1183,309512515282083774287235506198),(1187,127005874348055),(1196,71032619992476889564397682),(1200,16711491698),(1203,1117015867252408409),(1215,10604478497),(1216,8670987650769452753010),(1220,124806650757288),(1221,11806461178467179749408),(1227,16624574865262352122691598),(1232,2031736),(1235,3383583),(1238,11437373169657520209951),(1239,15704391759),(1240,1117015863091658841),(1241,10551947470165694996502),(1242,1860019635412680746),(1243,3449209),(1249,36574286124865180886564896),(1253,12148154512),(1254,37782916774043986778521632),(1257,33853022344527157685223464),(1263,129205166981262),(1266,85769423659067),(1270,8523395679932774555783),(1272,9482617366211925794930),(1273,10551947470165694996494),(1274,123155906691105),(1276,1017928977057505394),(1277,123705729663121),(1279,11437526296992653131814),(1284,9482572284033613176921),(1286,1445688469694595114),(1288,1017933924456882290),(1290,127558852821175),(1292,19647258394216945615552526),(1296,8080642278820653785222),(1298,3514721),(1302,3383643),(1305,3416379),(1308,29319845686888028388589600),(1309,9482635345975483482145),(1312,29319845722916825407553568),(1313,119311441690777),(1314,102816619053134),(1320,16926990787607296603275286),(1323,127008760848519),(1328,8338928240844812271730),(1330,127005875388566),(1331,136354945843335),(1335,64),(1338,999887088878043275),(1339,1157512525945970835),(1342,842273745968218226),(1345,824241204979908742),(1348,999886538786652299),(1350,129758144315579),(1351,842273746773524594),(1362,127558852591799),(1363,127005875323022),(1366,9482572292279950385241),(1367,19647110820264355939139598),(1375,1135030266030686301),(1376,129206173802669),(1377,138554371612844),(1380,136351858475181),(1381,8634076146023963771018),(1383,1445724207648047164),(1390,842273747645980823),(1393,9298275992726473170974),(1394,19647110820264355939172366),(1400,837770146273615987),(1401,19647258443765338347929626),(1406,129207784136843),(1407,1139513520599122034),(1408,138554237534395),(1410,129205167063182),(1414,309519768837001462063827255318),(1418,11409891470),(1419,11585073225236054728730),(1420,67103426741923787801411699),(1424,1693481561116835896),(1442,129203757637771),(1443,69823657419017042332819571),(1446,8523233532200489115763),(1447,999886538987937931),(1449,9445746397715736666272),(1451,842273747041992818),(1453,77380587624860028940001395),(1454,119311374540934),(1460,1013412731167121555),(1464,284753715345052498618726211606),(1466,999919527894032538),(1468,8670983144970533838963),(1469,124807925784691),(1471,70730536107026071684268170),(1474,127007620407462),(1476,4503239689706928515274841466798220),(1488,29319698112917294823981078),(1489,29319698112917294823981070),(1491,10551803340134145040406),(1500,1139539913509396685),(1501,999886538719543441),(1503,986376289995956366),(1506,26296202859679909463449626),(1507,16926990841650492131721238),(1508,8191345281052122964082),(1509,12987052816778052313120),(1519,10551929453568162258970),(1526,1121523315976364201),(1527,1121520564311597170),(1529,16711950558),(1532,16980386014),(1536,1013410532143898771),(1543,11585118263981107462186),(1544,36574286156377732552253472),(1545,1053944579198648486),(1552,9298276030114096889970),(1553,968361891486474387),(1557,999887088878067851),(1558,4612208486017445355549),(1559,16980386007),(1560,129205166858375),(1562,1540340479806816278),(1565,1135036313882042570),(1568,96768433021074),(1571,348491185024837405443428870524907521572886),(1575,309520072027714081350872203293),(1577,6863013045421294633075),(1588,11806461196059701379097),(1589,842273196212314227),(1591,1121523315976626377),(1592,1134973634403524720),(1593,1139534962686836850),(1597,17181663391),(1600,1819510327235371014),(1601,127008761258150),(1603,8523395679932774531207),(1605,6899902032168378056819),(1611,8338874179505261527154),(1612,8191183131674529751187),(1613,1117019716349247654),(1616,9334894774494520754291),(1620,16980582622),(1622,37782916796570231252451357),(1626,8523395679932774801543),(1632,75263749811297729922900116),(1633,11806479192865622065184),(1636,6936818044912748806259),(1646,950359589014364275),(1647,529893348768457662137108791310),(1648,1017933924591100018),(1650,1067475172176052429),(1662,10551929453568162258958),(1664,981886980864598043),(1666,1121520566325100658),(1670,842266599142613106),(1672,12987052816778589241376),(1674,9335174026812368273522),(1676,127006882013353),(1683,12618090910408166268998),(1685,981886983951990811),(1691,606662256222175263997708968090),(1694,118208171548817),(1695,1058472919582457970),(1696,1116996623853338792),(1697,8191178615430451503246),(1699,1040434330541932691),(1701,1121525515335049330),(1702,116009685147786),(1703,940940819941210074808477777952),(1704,1490998),(1705,12214460470),(1707,129205167079578),(1708,309514329630138468605683433504),(1709,9003029023752843591794),(1710,11843318655411644792849),(1712,8671010166015790235762),(1718,102816485294234),(1722,1058472918575620231),(1724,29319808829436374502596625),(1725,129205234262170),(1727,8523418181985845526698),(1732,999920078253801619),(1734,309521584070535900715809177632),(1738,633900564269754368099884785778),(1742,127005405561001),(1745,1058445429510029451),(1750,571996609764109550677930729494),(1753,1135011021960126620),(1754,98416425255046),(1756,1053944578527420558),(1757,1035948325248360595),(1761,127005942538390),(1762,80273879416966),(1765,138554371711148),(1771,55915217450096557952253966),(1773,129204025663563),(1774,12483174458),(1775,11437499272096421175334),(1777,1445686270402904102),(1778,999887088878010503),(1779,127008760782983),(1783,963870386017198219),(1785,67103463626397585247453299),(1786,127008761258119),(1788,127005942538291),(1790,837756402579406875),(1791,999887088878035079),(1794,1058469622188712090),(1797,1835104),(1798,12987070831177165439005),(1799,986376289995923603),(1806,98967590600768),(1807,100617260572807),(1812,1040455773099180166),(1813,1058472919313989746),(1814,1058473471284396146),(1816,12416532649),(1817,999886538719502471),(1822,8191178618729053544595),(1825,139103993348269),(1826,102815948292238),(1833,999886538786676871),(1843,1058470171877269642),(1846,71032730830600308893786227),(1848,11812397191),(1849,127005942538416),(1851,65893393987035604224016527),(1852,837770698042974323),(1853,8670969634721742692491),(1854,129758144512139),(1864,136355079987368),(1866,770202957992124550),(1867,136904701657257),(1870,9482747978299311702166),(1877,1044962118284271751),(1878,14295900304),(1879,963853889651286094),(1881,37783212025555599678210098),(1882,11812520075),(1888,819738702582046743),(1889,83566574952471),(1894,76170591776981236353024093),(1900,7785363769252576936051),(1902,29319845686888028321480733),(1910,8191178615430451536019),(1916,8191178615430451511449),(1917,828762947421618314),(1918,824246153117810826),(1919,6863013045421898522739),(1920,1035952721482965170),(1921,1135036313881641130),(1925,8043492070650799120522),(1926,792724804486750352),(1927,837770147884507251),(1928,1013430877135913114),(1930,711653962940539014),(1945,9335052420824926757018),(1949,103367622207080622914215958),(1950,1040432130646302859),(1951,284753715308100461477128036381),(1952,11806956639297712128032),(1953,101167351849095),(1954,1153058407831904440),(1956,8523359627492967194739),(1957,123155906756641),(1958,999919524538212491),(1962,127005942538418),(1965,986391134543888539),(1966,1040449723772100767),(1968,11437499272096421175318),(1969,1022419932166848682),(1970,1121521114201645228),(1971,75263934305761714184126609),(1972,8670992149968684671127),(1977,103366643785875),(1980,98967590600782),(1991,11437373169657520111647),(1993,10588822941716789379103),(1994,74961997971732838896312468),(1997,127005942538263),(2000,968367938397724810),(2002,8671010163816297185394),(2012,720663361889706119),(2015,1753174),(2016,129207784661131),(2017,1040432681274515591),(2018,6863017558368784269427),(2019,1324114368828596230),(2021,136354945843383),(2023,999887088878043281),(2026,11611021451),(2027,1040455773099180175),(2038,86871284777103),(2042,1013430877135978650),(2050,19647258443769736931442730),(2054,129206173704365),(2056,127005874282511),(2065,1916992),(2068,6973711533059362496566),(2072,43221496398194943306489878),(2073,10588822942266880737311),(2077,3288653839),(2081,16912449615),(2082,2064508),(2087,1277980),(2090,107),(2091,234),(2093,3579060206902842753046),(2094,15033172047),(2096,9664471121),(2097,136904701427881),(2108,15385107038258567241778),(2115,828762946549137542),(2125,287236849089221411937397956634),(2131,981871590655615111),(2133,986376289995858059),(2142,986374640459890766),(2145,8523413693229826498733),(2151,123155772473377),(2152,113643491624268673533354039),(2153,6973711525362110013470),(2163,1499303),(2184,37781108803955435071840278),(2188,1134992875521319005),(2195,1022435325195247754),(2199,12654984380961251581974),(2207,8191178614880561422481),(2211,1058440481707704459),(2212,842273747645841542),(2213,230),(2220,968374535333167216),(2222,1135036308512653446),(2224,1139534415279677597),(2231,8191300207120281772121),(2238,8191178614880561479833),(2240,138554237534347),(2252,120409074057355),(2255,9150409306712719835270),(2257,702645114417717281),(2258,1022419930287661190),(2259,684613669787197518),(2261,684626315714240545),(2262,9150625516328473149574),(2264,1523770),(2268,71032730830567869609361547),(2271,136351656902713),(2272,1917007),(2281,123154966626337),(2284,127008761372807),(2287,1785946),(2288,138555109933278),(2289,16643981391),(2291,833266547921461360),(2292,86871082909729),(2301,8265145765399077544083),(2302,284752505349182113926925770781),(2318,1044962122311319761),(2319,1139535512979595432),(2320,11843354666614263267366),(2332,136351656296505),(2337,129205167005838),(2343,11141234737),(2350,136351656575033),(2351,96718677800160054364004384),(2355,11342585991),(2361,1058470170803470504),(2375,37783396492986988307603485),(2376,36574286205931623916429337),(2377,1121530462734835865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457769 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc30289592485 0x2744c09056813b 0x19404780031006 0x196015805b00ea) (w 0x1d440180890565 0x258405487a50526 0xac001801700ca 0xefc780406580b6)) (q (w 0x22600182cd060a 0x23e1878aff1841 0xc00b80150f49 0x2867dc8000802b) (w 0x274050808f0479 0x5b4401801512c2 0x19404480750416 0xac000800300b6))) (q (q (w 0x34fc5338230802b 0x133c7e08573098a 0x415c00a80030c06 0xae001872f008e) (w 0x8bc35a80d10145 0x2b2472180ef09d6 0x326c53385730ca6 0x1c8618d5b1f82)) (q (w 0xc00b860324e6 0x11e00a80010202 0x415a003c989000d 0x39ca023c02b008e) (w 0x13c023405b8702 0x542e680030056 0x499c7d28c12808f 0x5c121825905e2)))) (q (q (q (w 0x408080470006 0x34dc36f4047802a 0x390c32e85770ada 0xa5c8618d5b02ce) (w 0xc00b860324e6 0xac82b8015000e 0x17340274007808e 0x1c00a802b0006)) (q (w 0x96400180b2800f 0x1c01f800720ae 0x3542003d14b0006 0x148c2f3402b820e) (w 0x27e42ba8b56807f 0x11e00182350462 0x11c08691fb14f9 0x5c18591991c3e))) (q (q (w 0x1ac00a80010006 0x1b0c00e4001800e 0x568198cfc800f 0x600186290001) (w 0xe13182850075 0x1c8a00bc0f100fa 0x3fb4629403b81e2 0x3b648b740478006)) (q (w 0xd7c6fc404f8236 0x1dac519893f10fe 0x9b400340659366 0x1eb43cb83db1bbe) (w 0x2f1c1d983b104be 0x23cc17b8369036a 0x17042c588d9130e 0xedc0da400782ca))))) (q (q (q (q (w 0x1c4b988e700d7 0xec032400782ca 0x3efa01dc165076e 0x19607881070516) (w 0x2504470925f1285 0x14c203ac90f11ee 0x2260008941009e 0x26c2047c0f10509)) (q (w 0x1a0c4238d79009e 0x13e000826323c6 0x1a0c42389671af1 0x5c5d1404f809e) (w 0x5e13180891742 0x148c14889470725 0x3f2c7df85ff094e 0x5940278941002e))) (q (q (w 0x382c82b864b0916 0xc7b48aa6802f 0x2f2c2728ae4809f 0x1f841d9835f155a) (w 0x1c8c6e18ed9136e 0x27cc8ac876d134e 0x186c027807d011a 0x233c127826302ca)) (q (w 0x179c8f38f9a813b 0x3efc7a489670592 0x1cc4341899b013a 0x40de82630036) (w 0xd7c8938dc2813b 0x2240278691011a 0x28612782631282 0x148c148894716e1)))) (q (q (q (w 0x41540508fbf094e 0x250449e801b0bfe 0x477c00b8e0b013a 0xb9c4e94017a362) (w 0x20c4008ae50a5a 0x1334273805c8107 0x85c28a8b47029e 0xcf436d405d8002)) (q (w 0x19bc03b872d0376 0x85c02e8a430a6e 0x161c2c48083108e 0x3c47df85c10b0a) (w 0xebc4f283b30762 0x415c09f8bc510d2 0x49741ea8061036a 0x478c0b281bd11de))) (q (q (w 0x186c8f180070d06 0x2dc03f8200800f 0x17441e82eb15ca 0x14b40788b470aa6) (w 0x12847df89430a3a 0x1a445e3885b075e 0x1440da82c100d6 0x2504470923905ee)) (q (w 0x1c49e8935117a 0x5c8d88165037a 0x1e8ef8e0b0002 0xec3418bf91339) (w 0x2fe44a140178002 0x1c8d880170076 0x3ab407240178002 0xb4c5a385150932)))))) (q (q (q (q (q (w 0x3efc17185470432 0x21a44f2899d01e2 0x1ac82b813f178a 0x49741ea8061036a) (w 0x5c8d8816511de 0x478c3418001000e 0x14f439a85f680bb 0x250c7df85b70432)) (q (w 0x1ac5e284a110b6 0x48e417b81b500a2 0x59402e894111c2 0x400380172362) (w 0x4a48a34007a3be 0x98c5788f4900a6 0x26bc1db909b1aa2 0x21a439a899d18e2))) (q (q (w 0x34044af88551336 0x3d44b6893d120e 0x7b40fa8fbf037a 0x5e00080070016) (w 0x5c00381bd0315 0x208c1af84dc80bb 0x20647aa87af102a 0x1a7c1db82f51016)) (q (w 0x17fc12d89430522 0x4b48f4801b05a6 0x377434190551282 0x2c7df81bd094e) (w 0x477c02e8017000e 0x96c040894280c3 0x1a0c09691e905a6 0x3efc0de8ddd02ca)))) (q (q (q (w 0x1846a891df0016 0x29bc003801700ba 0x5e1568fca800f 0x29444b38251013d) (w 0x415c0328111015a 0x25b400b88ef24ba 0x34c4cd895f120e 0x1c26b80071a02)) (q (w 0x38aa030c68300bb 0xc8c528850f04a2 0x415c15680650516 0xb043488fbf0a3a) (w 0x250449988e12472 0x5c0de80611a56 0x1c26b800700ba 0x1861608fbe80bb))) (q (q (w 0x9a02ec05d14dd 0x415c0fa81bd00da 0x1e537805d000e 0x1762013c263008d) (w 0x11fa023c4830b2e 0x7ac043848507fa 0x1a9411687f1027a 0x15f42bf849f0862)) (q (w 0x176000864b0b0a 0x1364157848503c9 0x290438789cd0bb2 0x28941ca804700ba) (w 0x1e6c3e18819104a 0x1eb40a9816102be 0x330c09887a70f52 0x11e1db82f70c96))))) (q (q (q (q (w 0x473d84970e4d 0x1ae201851700bb 0x1ee406e8af104d1 0x54c6fe85ad1cf6) (w 0x40038133037a 0x421c7e1886880ef 0xd7c1bb85ad1cf6 0x1e9c1ec83db13ca)) (q (w 0x314c07881bf134e 0x4cc8d8807704c6 0x8c203bc001000e 0x314c16c8eb51ce2) (w 0x4cc03b82e104c6 0x1de8f18683000e 0x101c28e8b210c65 0x26b40788fbf190e))) (q (q (w 0x6344db82651ec2 0x39ec3d387ab0f72 0x6f40d083db0b5a 0x27fa03fc0010266) (w 0x1a9440587991f8e 0x4f43f98781045a 0x127c3dc801103aa 0x37f479985ad1cf6)) (q (w 0x6f40a9816102be 0x409988cf0c96 0x200412b88468023 0x321c319851d1d22) (w 0x39ec3dc8265080e 0x27947df80f10b5a 0x440da8bc5178e 0x23bc92e807f05c2)))) (q (q (q (w 0x478c003813307aa 0x1dc34180010c36 0x2bc442d4077a362 0xd7c1bb859f210e) (w 0x148c0448fbe8103 0x39e46d140839282 0x1a441af80811f8a 0x250449e82630106)) (q (w 0x16b485e805c8107 0x3c443e8c870e16 0x377c7b0893104a2 0x417b818d0f36) (w 0x15f450490bc810f 0x1a9435b849f0e52 0x743c98805018a 0x1ddc3bd87c7045a))) (q (q (w 0xec4250873f0b5a 0x262c17282e9075e 0x14a404387a707b6 0xb043488fbf0a3a) (w 0x20c470923905ee 0x24f449a88bd1282 0x192c2af861b00ee 0x1de00091b1000e)) (q (w 0x382c03b800123c1 0x478a043c01700ef 0x78c7df802b007e 0x1dc3018007010e) (w 0x54c579403fa0ba 0x23840f180608113 0x2504499893d010e 0x1c03b8603007e))))))) (q (q (q (q (q (q (w 0x1860838b0c807f 0x1f5201fc03f14dd 0xf34138899d2022 0x413c0aa81bd0d06) (w 0x250c5678f4080ef 0x1684112807704b6 0x1de00385850b46 0xa411a80691e79)) (q (w 0x1dc7888d890036 0x1c01f864b2362 0xa402940698002 0x1c0348441007e) (w 0x2abc0478f7880ef 0x3fb41708f0f05de 0x8d455382d900fa 0x98c01486590102))) (q (q (w 0x110403b81bd0036 0x1c01f89a100d2 0x11046a68b8480d3 0x15fc7fa84890a4a) (w 0x1cd418485f307ea 0x6d46a840778002 0x1684827822502aa 0x6d2040c0070b46)) (q (w 0xd3a043cd5308da 0x1466a8821900a2 0x21c47084a10369 0x1dc2fb815300a2) (w 0x14600087350612 0x8940aa81b51aa5 0x2c348214077a09e 0x1454260915c810f)))) (q (q (q (w 0x3b0c3ac853d080e 0x39ec1b4808701e2 0x1c01f80771aa2 0x1a2c38640778002) (w 0x1ea41db88251822 0x238403a825b1286 0x2040288077127a 0x2684003803f2362)) (q (w 0x4403f405180d2 0xda417b8bc50d06 0x1447df91b11aa6 0x1c034861b1342) (w 0x86c175883c8023 0x54c3d3884b07b6 0x3d845e2887d031a 0x48e408382f723fa))) (q (q (w 0x1cd4008893d11c2 0x1a40288fbf2362 0x21a008c007007e 0x1de6a8810706d2) (w 0x238491c80611285 0x3efc8d8801100ee 0x4603489a100a2 0x167461d83a509bd)) (q (w 0x4400b40518c06 0x12e436b811080c3 0x1a6000860314c2 0xf742f984252439) (w 0x168439a8bb910e6 0x42203bc0010c06 0x6f411286831bfa 0x38ac3e58c3480ff))))) (q (q (q (q (w 0x1a0c37882650f4e 0x14403f8e7b22ba 0x1dc26f849f098a 0x78c7df802b00d2) (w 0x1c00880610c06 0x13fa028c001007e 0x6343e58f8f015e 0x238491c80750f4e)) (q (w 0x1dc26f849f00a2 0x78c7df802b00d2 0xfc008860300c2 0x52a008ca6f000e) (w 0x4b2015c011037a 0x1cd424780f50d06 0x52201fc00103c2 0x457401a88ab1d56))) (q (q (w 0x169c07488791f2a 0x136c3db85f5092a 0xd600085a31cf6 0xfc01a82990259) (w 0x413c0f681e10186 0x2c5bc81bd03ce 0xd601580070022 0x1a403b8a6722b9)) (q (w 0x2f2473d800b002e 0x79c015904f0b46 0xd430180070022 0x1b52003ca6f0002) (w 0x40bb857d020a 0x8e40788ba68023 0xedc0aa859b0e46 0x98c2cf90868057)))) (q (q (q (w 0x4f4640804c806b 0x1e9c0b0818d0032 0x6617b83d90262 0xfe14781531119) (w 0xaea028c00720ad 0x2da030c18d0f36 0x1448a5407585d6 0x159c6ed871080a3)) (q (w 0x1f46eb8fc480ef 0x3c3402782e11396 0x98c0138a1501e2 0x93c50a407f837a) (w 0x4398407f80fe 0x21e1a983968103 0x1412047c0011951 0x9c204ec5850a2e))) (q (q (w 0x21a04fcdfd2232 0x7043b58a330df6 0x12c8ac8153196a 0x27404f801100ba) (w 0xedc31e864b037a 0x13a008c001133a 0x46313801100fa 0x2bf4025cc3b0afd)) (q (w 0x44024915d0882 0x3f12008c0010266 0x1cc437b80351b46 0x126000863f05a2) (w 0x28543dc808d009d 0x13e099807f05a2 0xf7474e84b91b29 0x38b47158c830062)))))) (q (q (q (q (q (w 0x21cc022915d04ce 0x2fbc939843b0882 0xc63018bed19c2 0x15f2022c37f1cf1) (w 0x1760008c970dae 0x145428c84b30205 0x469c4a0407f8002 0x23626b8e0a810f)) (q (w 0x12a04ec59107e5 0x4946f2404b8002 0x457e91b8813f 0x28e0008f4c8143) (w 0x240c084411be5 0x13040a240098002 0x44f640a98002 0x27e000809e8157))) (q (q (w 0x452b8de703b9 0x2be000851a815b 0x15fa059c0010bed 0x40ee40b78002) (w 0x2f600081de8177 0x76a05fc00103b1 0x42be40c38002 0x3260008b74818b)) (q (w 0x2c62066c00116a5 0x45c440d38002 0x3760008ce481b7 0x37fa06fc0011b11) (w 0x471940e18002 0x3960008e3c81c7 0x3262073c0011595 0x476640e98002)))) (q (q (q (w 0x3be0008eec81db 0x1952079c0010c29 0x42ac40f78002 0x3ee0008e6c81f3) (w 0x19e2080c001169d 0x453a41038002 0x436000840a820b 0x2a22087c0011df1)) (q (w 0x489f41178002 0x46e000917c8233 0x3d9a08ec0011f9d 0x45dd41218002) (w 0x4a60008e52824b 0x218a096c00117e5 0x461541358002 0x4ee0008d428273))) (q (q (w 0x15e209ec0010771 0x413f413f8002 0x50e00082368283 0x54207ac00101e9) (w 0x46f241458002 0x526070915c8003 0x46b2051c0a31c1e 0x2c7df414b846a)) (q (w 0x54608580be829f 0x383c85580e322b9 0x41844d885da81c7 0x39c405d820b041a) (w 0x1e9c3f083db05c2 0x56621c8dc482ab 0x38a0a8c16902a1 0x54486740e38422))))) (q (q (q (q (w 0x58e10980a282c3 0x4c20b3c0e10f71 0x86c09a41318d1e 0x29dc105814882d3) (w 0xc840498bbe8293 0x28e0f080a3040a 0x33f4026903b1985 0x1e6c3a687490f4e)) (q (w 0x2c320b6c7a10f3e 0xf5a0c0c36701fa 0x148c04241838e7a 0x258a042c8ad1142) (w 0x2302011c9550046 0x52a0c6d14b000e 0x69c63d838d06e2 0x656611814a8323))) (q (q (w 0x82c04f820b027a 0x14c434189b0827b 0xecc36141999c16 0x1e641ba8c69003a) (w 0x233c42388690f5e 0x1a4430886bb0fda 0x6644d089c30bb6 0x3c245813d237e)) (q (w 0x382c17b861b0682 0x760ae81b4801f 0x3c4d0904f076a 0x6340c88a6f23be) (w 0x3b02007d14b2362 0x4cc33d87b90252 0x344416089c30fc2 0x382c4d083690a46)))) (q (q (q (w 0x2140b781430916 0x452c003834114de 0x54c07880bc8253 0x1ee40da814d012e) (w 0xb0409989e51116 0x4a470589a106d2 0x3efc53780850012 0x452c00383412362)) (q (w 0x54c03081548253 0x24c0808143066a 0x31c4d083691c16 0xecc1fd827480c3) (w 0x262c1ed8d2721a2 0x1aec3d787cb136e 0x270c3f687e10fca 0x24f4030848b1a22))) (q (q (w 0xda429182c1119e 0xbdc30d8e0b1342 0x29bc0948023010a 0x452c00391b11f7e) (w 0xb041ef40618682 0x18470589a10a46 0x29bc0948023094e 0x652007c00f1f7e)) (q (w 0x8e107809f0272 0x477c4d0928f2089 0x30bc8d88023209e 0x3c8a5818d0322) (w 0x212c46683a28047 0x168c0b78909018a 0x84c42d4061841e 0x54c07880fd017e)))))))) (q (q (q (q (q (q (q (w 0x128443e81b5029a 0xa3c506408586d2 0x14c4f283991316 0x1844d080850d06) (w 0x27e17b8fbf0012 0x4e407081510171 0x1cd42db8c4681c3 0x216c6c680fd208a)) (q (w 0x3cea043c9a1010e 0x1a0c4348ec1225e 0x477c25380e1010e 0x21e1a0820f1342) (w 0x1a0c4f2801d1115 0x21c4d091df010a 0x741b489a0803b 0x6348d88a6f013e))) (q (q (w 0x8c7df800f2296 0xa3c1709004801f 0x382a00ec2df05ba 0x452c007818d003e) (w 0x2c407889fa803f 0x16dc176851d01f2 0xd3a011c73522c2 0x477c01183cd2522)) (q (w 0x268409c80e100c2 0x2e432b83988047 0x2cc4068b5b027e 0x2439a85a105da) (w 0x7e41a7400996f2 0x2c004904f02c6 0x10c476400983c2 0x10e39a854705a6)))) (q (q (q (w 0x8546f780cf031d 0x18600591a313f6 0xf348228c2d209d 0x477c25380610086) (w 0x26841b480230012 0x63400f91b114de 0x2c0f0914b0682 0x37ba004c00f029e)) (q (w 0x28417981170422 0x364119824715fa 0x96442184cf18e6 0x180c5338e431c52) (w 0x180c0cc8dac801f 0x143c08a91bf01e2 0x1c46081970222 0x452c004828b0682))) (q (q (w 0x230403c800f1342 0x241a0914b000e 0x52c389806c800f 0x2048c08a670e72) (w 0x1c8a580090c06 0x226a004c08f000f 0x4cc08f88790d06 0xf7403f915d1f42)) (q (w 0x3e63784e323b2 0xebc1fc879d0729 0xcfc6f383bb093e 0x3ac18c915d1982) (w 0x1bb437b83dd10f2 0x127c062401f8c7a 0xfe46e2862302e6 0x18b412882d504ca))))) (q (q (q (q (w 0x1bd400f40238c5e 0x20400483410046 0xbdc14780072296 0x28cc607890e803f) (w 0x13409987930d06 0x320c6fa825122ba 0x4444827801f0a2e 0xbdc822828f020e)) (q (w 0x7e004914b2362 0x176424380e30915 0x166c3d08a251c1a 0x8e112904f072a) (w 0x5241a7818114dd 0xa3c00f88c10046 0xd04040800f1f7e 0x46c417b90451c16))) (q (q (w 0x3e004914b000e 0x382c00780a3058d 0x196c73e8e970cfe 0x240038f030cfa) (w 0x4764118400fa296 0x12c61d80df15fa 0x3c21d846101f6 0x8d2007c0092296)) (q (w 0xd3c00fc0a90156 0xe7c4608a6f0c1e 0x3c1b790452362 0x1c27180090cfa) (w 0x1a0c49a4043a296 0x57c00c807312f6 0xe5458b83650452 0x192c0fa816d0306)))) (q (q (q (w 0x457200cc3b705ee 0x3b743478399018e 0x8c245859b051e 0xd3c0a480e3209e) (w 0x6446080a30302 0x46c453782f7076e 0x186c1b78e0b208a 0x3efc8a580810012)) (q (w 0x2433e80430033 0xd3c2a1801e8047 0x46c453788c10c1e 0x452c003839f208a) (w 0x3c1b780190012 0xbdc1db8806803f 0x54c82291b114de 0x374235849f016e))) (q (q (w 0x3c2ff8009003e 0x4c2007c0230876 0x104c1fb80b502ca 0x382c8228a6f1182) (w 0x248d8864b23be 0x8e10580e0803f 0x378a021c3311c15 0xd9c00e83d704a2)) (q (w 0x7669e8093069e 0x1a3c3a7897b00e5 0x17641118d590fda 0x104c1db801d0916) (w 0x29bc8ef8e0b208a 0x8c827401d85ee 0x411404e8181069e 0x3efc53791df094e)))))) (q (q (q (q (q (w 0x46c400f82f7003a 0x10c00ec0090c96 0x1ef2007c00f2296 0x3c3435b8b0d0c4e) (w 0x1fc7598fd501e2 0x17fc80686730cca 0x8fc7e0844106de 0xd3c2a180a90156)) (q (w 0xa5c1cf88c10c1e 0x411453783b705ee 0x1c004800f2362 0xcc6a7401fa296) (w 0x1c43e987ed1056 0x1a0c49a88bd0072 0xedc0c18361020e 0x7ac0f9403385ee))) (q (q (w 0x11c11d905b00ae 0xcc467897b127a 0x41c0c1836106ca 0xce1db82f70c96) (w 0x413c332848b1959 0x2304011801901c6 0x604154834f0066 0x382c822801f1f7e)) (q (w 0x3c30d91b114de 0x2600e914b0012 0x2600480432295 0x26004812d000d) (w 0x12a007c4bd1a09 0x6621d8461007e 0x19944e6868f0571 0x17414b85851196)))) (q (q (q (w 0x45742628a11001a 0xedc00c83dd1bea 0x1a47e08e0b208a 0x46c45378d4b0c06) (w 0x1c68a88c100ca 0x661a0914b0012 0x477c822803d1365 0x34545378019011a)) (q (w 0x46c40328341000e 0x668a580091182 0x493c14780890179 0x99404b839914ae) (w 0x2904011805e803b 0x3242c285c30d1e 0x457436b84c513e2 0x2048c08683003a))) (q (q (w 0x41141db8e0b0c06 0x7c6b087be803f 0x45740cb815b001e 0x29bc82283b7003a) (w 0x34546a591812362 0xd048a580070c06 0x1c09680190012 0x81200cc037001f)) (q (w 0x1b5c08e80bf0216 0x648c080ad02b2 0x452c00386031a2a 0x3c0f080090682) (w 0x1e82b8007025a 0x78421c81610409 0x4e40b340098126 0x1a3476e400f818e))))) (q (q (q (q (w 0xedc2cd868f139a 0x3d1406684988033 0x211c00781fc803b 0x1e3a007c1e12356) (w 0xdec01a401f8e6e 0x2a9c16e82a3107e 0x6a011c263008a 0x4044414033849e)) (q (w 0x7a01bc2051192 0x144460401f8702 0x354201ec08f0073 0x1ac552403f800e) (w 0x98c1688049217a 0xa147a4855a8087 0x9e131802714ca 0x8c0a28af11d5d))) (q (q (w 0x70c0df807d02a6 0x10c7df802701e2 0x3d0482787a7134e 0xedc02286830032) (w 0x46c4460803b23be 0x440274019a296 0x5dc22083168023 0x16c1c08435006a)) (q (w 0xac82780110592 0x477c00c88cf12f6 0x2304705914b0076 0x11453790452362) (w 0x4601e8039007e 0x452c01d803123bd 0x29bc82291b11182 0x4401f80810e72)))) (q (q (q (w 0x20a008d057007a 0x314c06380198d06 0x452c09382630066 0x29bc00c914a804f) (w 0x10548a54019807e 0x2d348a5402b849e 0x31c8738b450f72 0xfc013802b0032)) (q (w 0x1d200cca6f0022 0x3d74209801306be 0x452c1cf86830046 0x23c537801105a2) (w 0x3d02013c019007e 0xedc02f80131aba 0x41145a680410046 0x9c8d8914b0d06))) (q (q (w 0x645378011011e 0x28842f54013807e 0x49200cc1271b76 0x4c82b40238226) (w 0x98c00c810c8027 0x66168812718a6 0x10543dc8b45049d 0x648a58263169a)) (q (w 0x4401f8013018e 0x25454140139c16 0x5f4001c003012e 0x4c01f81272296) (w 0x5c8a540198022 0x1e42013c013007e 0x352c8618bef1fae 0x418a015c2630c06))))))) (q (q (q (q (q (q (w 0x20fc125882716ba 0x3d5418086ad0d52 0x3ad455382951eca 0x48c7148b7f012a) (w 0x98c0be802b0006 0x6401f80272296 0x2008c0130022 0x4e48cf80018246)) (q (w 0x46c2009c20f1802 0x8947a087a7136a 0x38c414780810e6a 0xa1410982f5071e) (w 0xd446b80e514ca 0x6c0198b450296 0x4c53782631dfe 0x4401c803f2296))) (q (q (w 0x5e01f914b002e 0x4600b812d0021 0x4745538e950641 0x78408180090046) (w 0x464080919e802f 0xe400b914a8033 0x5e00380111aa2 0x24c77e8b451b71)) (q (w 0x6e4fd821504c6 0x35448a58039002e 0x1a0c8e94017800e 0xa011c0170022) (w 0x4c07291a30226 0x8c0f0826314de 0x354401c914b002e 0x21a2001c0070022)))) (q (q (q (w 0x22c445813b03f2 0x78408187b90032 0x2474454800f018e 0x446a880510006) (w 0x13bc0904003800e 0x15742a7929301e6 0x72007c737026a 0x1cdc07b854f0702)) (q (w 0x7844fa821f10b2 0x1c0088d510006 0x6a439b896c8027 0xc008818b01ea) (w 0xc0f08013001e 0x3e00380111aa2 0x4ec0748063210d 0xda009c381021e))) (q (q (w 0x64c08c8141040e 0x40c009834f0642 0xe0477d401383c2 0x814077811b02d6) (w 0x35440f08013219e 0x6c8a54013800e 0x3c00980071aa2 0x2ea00bc0110006)) (q (w 0x5ac84381231e86 0x12643ad846901b6 0x300400f87371e8a 0x1ea00cc0f71d5a) (w 0x452c0008139047e 0x4c0058c010032 0x1c6a88003001e 0x304008801703c2))))) (q (q (q (q (w 0x3c0098017003e 0x446a881e10006 0xe1df8001800e 0x2003c2a10001) (w 0x614000400b830e 0x460bc8000801f 0x2009c17f0001 0x5ec000401782ea)) (q (w 0x6e0b880008033 0x200ec3a70001 0xf1c000401f8756 0x9e1d680008047) (w 0x2015c3c50001 0x2da400040318786 0xd654780008067 0x201bca8d0001))) (q (q (w 0x31ac00040399a1a 0xf673380008077 0x201fc9df0001 0x178400040419c8a) (w 0x11630580008087 0x2023cf730001 0x3d6c00040499ec6 0x13686980008097)) (q (w 0x2027d1a50001 0x35ec00040519992 0x16e6ab800080af 0x202ec8030001) (w 0x40a4000405f9042 0x196921800080c3 0x2034c28d0001 0x2914000406b95ba)))) (q (q (q (w 0x1c690f800080db 0x2039cb050001 0x322c000407585ae 0x1ee650800080f3) (w 0x203fce770001 0x2c0400040838562 0x21e4538000810b 0x2044c2ff0001)) (q (w 0x35d4000408b9862 0x2766a38000811b 0x204fcd7f0001 0x29c00040a19ada) (w 0x1be03780008147 0x2053c12f0001 0x452400040a9826e 0x2b640f80008157))) (q (q (w 0x2058c6ef0001 0x127400040b38536 0x61598000816b 0x2840208b150f21) (w 0xdfc12a80748083 0x237c5ef8898816f 0x2e63d7877107b2 0x13a01ecafd0079)) (q (w 0x902027cf0b0116 0x1d2045c0170036 0x198c16a867f06f6 0xac02340bb816e) (w 0xda4034402b801a 0x25c04a80aa808f 0xb62034c0ad00b6 0xf4204ac28304fa)))))) (q (q (q (q (q (w 0x9401f40979396 0xbc442c40218042 0xc40248989028e 0x960f08003033a) (w 0x10e17882ef0085 0x210a055c05b20ad 0x415a05ec0310006 0x51c42c40cd800e)) (q (w 0x36741788fec81b3 0x284056914b0056 0x244a015c0cd00f2 0x354083899702ae) (w 0x3763418cde81b7 0x3142f7842b237e 0x36c6a840df9c0a 0x16406f88c11f7e))) (q (q (w 0x18ac04080af0e72 0xb0c82782d904a2 0xbd46a0800d0166 0xebc056807d1342) (w 0x32c0508cdd00ae 0xac042807901a2 0x368a580ab019a 0x34015c2f11b39)) (q (w 0xec03c80050132 0x36066914b015a 0x16603d80a10ab5 0x214a006c00d20ad) (w 0x2304059864500a6 0xec03c8989000a 0x415c02c80850142 0x14e00680cd0156)))) (q (q (q (w 0xbc406580d101b1 0x36747188095062a 0x340f08053048a 0x406680ab2296) (w 0xb7c8188e1c801b 0x134001810705c2 0x184018805f017a 0x313c4384003875e)) (q (w 0x225444f88af15c6 0xda400a404d9132 0x45740118050802b 0x14e00d80170482) (w 0x452a02cc2c3012d 0x34005800f0296 0x1ec68c82f280bf 0xb4046800d0096))) (q (q (w 0x452c066826505be 0x272c028406180be 0x234030805900f7 0x452c008804b00be) (w 0x192025c0cd001a 0x1666ce82f11e2a 0x26845379221008d 0xfc023c2511aa2)) (q (w 0x17e00e807f05ea 0x14c025803d00e2 0x452c00680cd00b2 0x35444c58a6e80c3) (w 0x26840e089a70f4e 0x2ba032c2df00fa 0x4aa038c0cf01ae 0x133406980af0a7a))))) (q (q (q (q (w 0xb0c304867d07e2 0x2dec0388c410312 0x54c07f873900ca 0x334029803d009a) (w 0x18402583af001a 0x354400a8a6e80ff 0x567df807d1342 0x2e43ee86830ea1)) (q (w 0x94400a807305c2 0x1fc7df810900ca 0x12c0a983af009a 0x18400680cd00a6) (w 0x12c066805300be 0x8c03d4015801a 0x230406a8a6e8047 0x41e2026c3af1aa2))) (q (q (w 0x7043b591df079a 0x13400e82f51182 0x268404d8fbf0046 0x429c62082df00fa) (w 0x54002808d04ca 0x340a9914b0096 0x142002d057019a 0x13c01089cb004a)) (q (w 0x14c01e8c410146 0x452c008801b002e 0x14066800d12fe 0x2302002c00120ae) (w 0x372c2fa81e11432 0xdc38c87391586 0x3c46da850900ce 0x12413c8d191e86)))) (q (q (q (w 0x7c1d782c31312 0xb8403e808114de 0x27c16c80431396 0x3f2c127803f000e) (w 0x368a5800504c6 0x27d400acae51181 0x3c541ad802906be 0x10c006815300d6)) (q (w 0xb6404f807d05c2 0x29bc1278007007e 0x452c0028fcb04c6 0x180c8e0806c800f) (w 0x452c0028fcb000e 0x1c0c1af80dc800b 0x3d242e1862709d2 0x214015855b0006))) (q (q (w 0x1c847df80e70132 0x1f406280c90b4a 0x34402a82f519ba 0xec00f80410e6e) (w 0x2040508079004e 0x3348a58005011e 0x1e7c980b08007 0x1c47284a70b1d)) (q (w 0x1e405a855a800f 0x33482b805b0166 0x1c460400d8006 0x9445bd80af1f7e) (w 0x1f46d98abf05b2 0x33746da8737209e 0x2b402b803b05ea 0x23c042805b0102))))))))) (q (q (q (q (q (w 0x3400180cd000a 0xe06680a120ae 0x2c028823f07a1 0x1e0478011001e) (w 0x1c007800b0481 0x354479f91de800f 0x2dec0388fbf1182 0x2b0416c8c410862)) (q (w 0x1644c4904f0586 0x23c042805300a2 0x33400180072296 0x1da005d057000a) (w 0x1e9c3d48a2d104a 0xef449e868f07b2 0x477c8228e0b03d2 0x2afc0a98a6f1182))) (q (q (w 0x23c0408737209e 0x1c005808b20ae 0xe06680050006 0xbcc4e582c300a1) (w 0xb64048802d20c6 0x156a003c26505be 0x28ec4fa80b30056 0x20403c80d10e6e)) (q (w 0x1c001905700b6 0x2e8a58005019a 0x204029873710a5 0x1406680070006) (w 0x2c82b8003a296 0x33400180a0800f 0xe0009057000e 0x16c02b80451b65)))) (q (q (q (w 0xb6405b808f20ae 0x1d41bd802f0176 0xc8a58263000a 0x2e03e8014800f) (w 0x2c7a581690149 0xb841c0835f14de 0x1c0a980bb05b2 0x1403a837b005e)) (q (w 0x2e8a5800304c6 0x20401680871549 0x2b940e6809d0f6a 0x54c031800b0aba) (w 0xe041af8a6f000e 0x2ec16c82e100fa 0x1403a837b005e 0xe8a5800304c6))) (q (q (w 0x198c002c0a70001 0x415a003c0032296 0x11c16c400b8166 0x14402d82c305ea) (w 0xc003806f0152 0x408a006d0572296 0x8fc02d80332346 0x2fc08290cf1b6a)) (q (w 0x2c00681e1023a 0x1c1cc806f0152 0x52a005c0032296 0xe64005803900ba) (w 0x1e001914b000e 0x452c00382490009 0xe6411f40078006 0x64009914b0cc6))))) (q (q (q (w 0x1c002800b8006 0x28e2002c0032296 0x41145378e0b0d1e 0x24c063848b01da) (w 0x1e439b83af19ba 0x14402d80b3015a 0x924331808f0102 0x1c92003c06f0152)) (q (w 0x1c82b400d8126 0x1bc054800b000a 0x302002d14b0006 0x8fc00480310066) (w 0x78408280c3003e 0x2c1cc800d000a 0x1bc8a580a90cc6 0x74a000c0010006))) (q (w 0x198c0058aa700d2 0x98c001806f0152 0x131a002d14b0002 0x5f401a80890106) (w 0x413180050102 0x8a5800300de 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h87 h95 h96 h97 h103 h120 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3829,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z793,Z1769,Z2511⟩,⟨⟨Z305,Z3951,Z305,Z305⟩,(R u82 Z1007 82),Z2011,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z525,Z4058,Z525,Z525⟩,Z1265,Z2197,(R Z3120 u123 123)⟩,⟨⟨Z659,Z4148,Z659,Z659⟩,Z1430,(R Z2327 u125 125),Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z828 u96 96),(R u98 Z1829 98),(R u55 Z2606 55)⟩,⟨⟨Z383,Z3972,Z383,Z383⟩,(R u87 Z1064 87),Z2065,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z554,(R Z4077 u96 96),Z554,Z554⟩,(R u18 Z1302 18),Z2228,Z3222⟩,⟨Z706,Z1481,Z2358,Z3595⟩⟩,⟨⟨⟨Z185,Z3909,Z185,Z185⟩,(R u82 Z903 82),Z1898,Z2683⟩,⟨⟨(R u1 Z421 1),Z3996,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1109 82),Z2103,Z2990⟩,⟨⟨Z606,(R Z4112 u103 103),Z606,Z606⟩,Z1341,Z2258,Z3324⟩,⟨(R (R Z748 u31 31) u47 47),Z1533,Z2380,Z3670⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3931,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u87 Z960 87),(R u98 Z1937 98),(R Z2751 u125 125)⟩,⟨⟨Z488,(R Z4038 u103 103),Z488,Z488⟩,Z1182,(R u98 Z2145 98),Z3071⟩,⟨⟨Z632,Z4130,Z632,Z632⟩,Z1395,Z2294,Z3445⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),Z2465,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3840,(R u65 Z28 65),(R u65 Z28 65)⟩,Z797,(R (R Z1794 u97 97) u103 103),(R Z2539 u97 97)⟩,⟨⟨(R Z323 u23 23),Z3956,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1011 82),Z2020,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z532,Z4062,Z532,Z532⟩,Z1273,Z2205,Z3177⟩,⟨⟨Z666,Z4152,Z666,Z666⟩,(R Z1442 u96 96),Z2331,Z3546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z2630⟩,⟨⟨Z392,(R Z3977 u120 120),Z392,Z392⟩,Z1076,Z2077,Z2947⟩,⟨⟨Z558,Z4085,Z558,Z558⟩,(R u18 Z1308 18),Z2235,(R Z3226 u125 125)⟩,⟨Z713,(R (R Z1496 u95 95) u125 125),Z2363,Z3615⟩⟩,⟨⟨⟨Z194,Z3915,Z194,Z194⟩,(R u82 Z910 82),(R (R Z1904 u97 97) u103 103),(R Z2699 u120 120)⟩,⟨⟨(R u65 Z437 65),Z4000,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1119 82),(R Z2112 u97 97),Z2995⟩,⟨⟨Z613,Z4116,Z613,Z613⟩,(R (R Z1367 u31 31) u59 59),Z2265,Z3333⟩,⟨Z757,Z1545,(R u127 Z2418 127),Z3706⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3936 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,Z967,(R u98 Z1944 98),Z2767⟩,⟨⟨Z498,Z4042,Z498,Z498⟩,Z1200,(R u98 Z2154 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z645,Z4135,Z645,Z645⟩,Z1401,(R (R Z2302 u47 47) u61 61),Z3460⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),Z2473,Z3762⟩⟩⟩,⟨⟨⟨⟨Z88,Z3849,Z88,Z88⟩,Z808,(R u34 Z1801 34),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨(R u87 Z332 87),Z3960,(R u87 Z332 87),(R u87 Z332 87)⟩,(R Z1046 u23 23),Z2034,(R u55 Z2865 55)⟩,⟨⟨Z543,(R Z4068 u96 96),Z543,Z543⟩,Z1282,Z2214,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z670,Z4157,Z670,Z670⟩,Z1447,Z2339,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z862 65) 82),Z1852,(R Z2643 u119 119)⟩,⟨⟨Z404,Z3983,Z404,Z404⟩,(R u18 Z1087 18),Z2089,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z564,(R Z4104 u103 103),Z564,Z564⟩,(R u82 Z1323 82),Z2242,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨Z718,Z1501,Z2368,Z3620⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3919,(R u1 Z206 1),(R u1 Z206 1)⟩,Z917,(R u34 Z1911 34),(R u55 Z2716 55)⟩,⟨⟨(R u65 Z446 65),(R Z4010 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u87 Z1158 87),Z2117,Z3003⟩,⟨⟨Z617,(R Z4120 u120 120),Z617,Z617⟩,Z1381,Z2269,Z3341⟩,⟨Z765,(R Z1552 u96 96),(R Z2430 u103 103),Z3722⟩⟩,⟨⟨⟨Z275,Z3940,Z275,Z275⟩,(R u18 Z981 18),Z1955,Z2788⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,(R u87 Z1214 87),(R u98 Z2161 98),Z3111⟩,⟨⟨Z650,Z4139,Z650,Z650⟩,Z1407,Z2309,Z3467⟩,⟨Z785,(R u98 Z1739 98),Z2480,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,Z816,(R u34 Z1812 34),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R Z348 u103 103),(R Z3966 u96 96),(R Z348 u103 103),(R Z348 u103 103)⟩,Z1057,(R (R Z2060 u103 103) u120 120),(R Z2885 u64 64)⟩,⟨⟨Z547,(R Z4073 u96 96),Z547,Z547⟩,Z1287,(R Z2221 u123 123),Z3218⟩,⟨⟨Z695,(R Z4162 u120 120),Z695,Z695⟩,(R (R Z1471 u31 31) u61 61),Z2344,Z3579⟩⟩,⟨⟨⟨Z174,Z3902,Z174,Z174⟩,(R u18 Z894 18),Z1875,Z2670⟩,⟨⟨(R u1 Z411 1),(R Z3988 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1095 18),Z2096,Z2966⟩,⟨⟨Z588,(R Z4108 u103 103),Z588,Z588⟩,(R u82 Z1331 82),Z2254,(R (R Z3316 u96 96) u120 120)⟩,⟨Z722,Z1510,Z2374,Z3639⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3925 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u87 Z950 87),(R u34 Z1918 34),Z2745⟩,⟨⟨(R u65 Z452 65),Z4015,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),(R u34 Z2131 34),Z3013⟩,⟨⟨Z626,Z4126,Z626,Z626⟩,(R Z1391 u123 123),Z2273,Z3417⟩,⟨(R Z773 u95 95),(R (R Z1630 u31 31) u64 64),(R (R Z2459 u47 47) u64 64),Z3737⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3945,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z997 82),(R u55 Z1970 55),(R Z2801 u120 120)⟩,⟨⟨Z518,Z4054,Z518,Z518⟩,Z1259,(R (R Z2191 u47 47) u59 59),Z3116⟩,⟨⟨Z654,Z4144,Z654,Z654⟩,Z1423,(R Z2323 u125 125),Z3493⟩,⟨Z789,Z1746,Z2485,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,Z794,Z1780,Z2525⟩,⟨⟨Z309,Z3952,Z309,Z309⟩,(R u82 Z1008 82),Z2013,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z528,Z4059,Z528,Z528⟩,Z1267,Z2198,(R Z3121 u123 123)⟩,⟨⟨Z660,Z4149,Z660,Z660⟩,Z1436,(R Z2328 u125 125),Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z829 u96 96),(R u98 Z1836 98),(R u55 Z2613 55)⟩,⟨⟨Z384,Z3974,Z384,Z384⟩,(R u87 Z1065 87),Z2067,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z555,(R Z4078 u96 96),Z555,Z555⟩,(R u18 Z1303 18),Z2229,Z3223⟩,⟨Z707,Z1490,Z2359,Z3596⟩⟩,⟨⟨⟨Z187,Z3911,Z187,Z187⟩,(R u82 Z906 82),(R (R Z1899 u97 97) u103 103),Z2693⟩,⟨⟨(R u1 Z423 1),Z3997,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1113 82),Z2106,Z2991⟩,⟨⟨Z607,(R Z4113 u103 103),Z607,Z607⟩,(R (R Z1363 u31 31) u59 59),Z2259,Z3325⟩,⟨(R (R Z749 u31 31) u47 47),Z1534,Z2381,Z3680⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3933,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u87 Z961 87),(R u98 Z1938 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z489,Z4039,Z489,Z489⟩,Z1196,(R u98 Z2148 98),Z3087⟩,⟨⟨Z633,Z4131,Z633,Z633⟩,Z1398,(R (R Z2297 u47 47) u61 61),Z3452⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),Z2466,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3841,(R u65 Z29 65),(R u65 Z29 65)⟩,Z804,(R (R Z1795 u97 97) u103 103),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z328,(R Z3957 u120 120),Z328,Z328⟩,(R u82 Z1012 82),Z2021,(R u55 Z2860 55)⟩,⟨⟨Z539,Z4063,Z539,Z539⟩,Z1274,Z2207,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z667,Z4153,Z667,Z667⟩,(R Z1443 u96 96),Z2332,Z3553⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),Z2636⟩,⟨⟨Z400,Z3978,Z400,Z400⟩,(R u18 Z1077 18),Z2083,Z2948⟩,⟨⟨Z559,(R Z4095 u120 120),Z559,Z559⟩,(R u82 Z1316 82),Z2236,(R Z3227 u125 125)⟩,⟨Z715,(R (R Z1497 u95 95) u125 125),Z2364,Z3616⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3916,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z912 82),Z1905,Z2700⟩,⟨⟨(R u65 Z440 65),Z4007,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1120 82),(R Z2114 u97 97),Z2997⟩,⟨⟨Z614,Z4117,Z614,Z614⟩,Z1369,Z2266,Z3335⟩,⟨Z759,Z1546,(R u127 Z2420 127),Z3716⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3937,(R u65 Z238 65),(R u65 Z238 65)⟩,Z970,(R u98 Z1948 98),Z2768⟩,⟨⟨Z504,Z4043,Z504,Z504⟩,Z1202,(R u98 Z2157 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z646,Z4136,Z646,Z646⟩,Z1403,Z2303,Z3462⟩,⟨Z782,(R u98 Z1735 98),Z2474,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,Z810,(R u34 Z1802 34),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R u87 Z334 87),Z3962,(R u87 Z334 87),(R u87 Z334 87)⟩,(R u87 Z1051 87),Z2052,(R u55 Z2866 55)⟩,⟨⟨Z544,(R Z4069 u96 96),Z544,Z544⟩,Z1283,(R Z2217 u123 123),Z3215⟩,⟨⟨Z671,(R Z4158 u120 120),Z671,Z671⟩,Z1453,Z2341,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z864 65) 82),Z1854,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z405,Z3984,Z405,Z405⟩,(R u18 Z1088 18),Z2091,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z565,(R Z4105 u103 103),Z565,Z565⟩,(R u82 Z1325 82),Z2250,(R u127 Z3291 127)⟩,⟨Z719,Z1502,Z2369,Z3632⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3921,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z940 u23 23),(R u34 Z1912 34),Z2719⟩,⟨⟨(R u65 Z447 65),Z4012,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u87 Z1161 87),(R u34 Z2119 34),Z3004⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,(R Z1388 u95 95),Z2270,Z3385⟩,⟨Z768,Z1617,Z2435,Z3724⟩⟩,⟨⟨⟨Z276,Z3941,Z276,Z276⟩,(R u18 Z982 18),(R u55 Z1961 55),Z2789⟩,⟨⟨Z513,Z4049,Z513,Z513⟩,(R (R Z1234 u96 96) u120 120),(R u98 Z2163 98),Z3112⟩,⟨⟨Z651,Z4140,Z651,Z651⟩,Z1411,Z2313,Z3488⟩,⟨Z786,(R u98 Z1740 98),Z2482,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,Z818,(R u98 Z1826 98),Z2594⟩,⟨⟨Z353,(R Z3969 u103 103),Z353,Z353⟩,Z1058,(R (R Z2061 u103 103) u120 120),Z2912⟩,⟨⟨Z548,(R Z4074 u96 96),Z548,Z548⟩,Z1288,(R Z2222 u123 123),Z3219⟩,⟨⟨Z701,(R Z4163 u120 120),Z701,Z701⟩,(R (R Z1473 u31 31) u61 61),Z2345,Z3589⟩⟩,⟨⟨⟨Z175,(R Z3903 u96 96),Z175,Z175⟩,(R u18 (R Z900 u2 2) 18),Z1886,Z2671⟩,⟨⟨(R u1 Z415 1),Z3991,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1103 82),Z2097,Z2969⟩,⟨⟨Z590,(R Z4109 u103 103),Z590,Z590⟩,(R u82 Z1332 82),Z2255,Z3317⟩,⟨Z723,Z1513,Z2375,Z3641⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3928 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,Z951,(R u34 Z1924 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z455,Z4016,Z455,Z455⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),(R u34 Z2132 34),Z3015⟩,⟨⟨Z627,Z4127,Z627,Z627⟩,(R (R Z1392 u95 95) u123 123),Z2274,Z3418⟩,⟨(R Z774 u95 95),(R (R Z1631 u31 31) u64 64),(R (R Z2460 u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3946 u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z998 82),(R u55 Z1974 55),(R Z2802 u120 120)⟩,⟨⟨Z519,Z4055,Z519,Z519⟩,Z1260,(R (R Z2193 u47 47) u59 59),Z3117⟩,⟨⟨Z656,(R Z4145 u120 120),Z656,Z656⟩,Z1424,Z2324,Z3495⟩,⟨Z790,Z1751,Z2486,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,Z1781,(R Z2537 u97 97)⟩,⟨⟨Z315,Z3954,Z315,Z315⟩,(R u82 Z1009 82),Z2016,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z529,Z4060,Z529,Z529⟩,Z1268,Z2200,(R Z3122 u123 123)⟩,⟨⟨Z663,Z4150,Z663,Z663⟩,Z1440,Z2329,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,Z830,(R u98 Z1837 98),Z2623⟩,⟨⟨Z386,Z3975,Z386,Z386⟩,Z1069,Z2070,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z556,(R Z4079 u103 103),Z556,Z556⟩,(R u18 Z1305 18),Z2230,(R Z3224 u125 125)⟩,⟨Z709,(R Z1494 u95 95),Z2361,Z3613⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3913,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z907 82),(R (R Z1900 u97 97) u103 103),(R Z2694 u120 120)⟩,⟨⟨(R u1 Z426 1),Z3998,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1114 82),Z2109,Z2992⟩,⟨⟨Z611,Z4114,Z611,Z611⟩,(R (R Z1364 u31 31) u59 59),Z2261,Z3327⟩,⟨(R (R Z750 u31 31) u47 47),Z1535,(R u127 Z2411 127),Z3691⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u87 Z962 87),(R u98 Z1942 98),Z2753⟩,⟨⟨Z492,Z4040,Z492,Z492⟩,Z1197,(R u98 Z2151 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z634,Z4132,Z634,Z634⟩,Z1399,(R (R Z2299 u47 47) u61 61),Z3456⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),Z2468,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3847,(R u65 Z31 65),(R u65 Z31 65)⟩,Z805,Z1799,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R u87 Z329 87),Z3958,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1021,Z2028,(R u55 Z2862 55)⟩,⟨⟨Z541,Z4064,Z541,Z541⟩,Z1277,Z2209,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z668,(R Z4154 u120 120),Z668,Z668⟩,(R Z1445 u96 96),Z2333,Z3559⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z401,Z3979,Z401,Z401⟩,(R u18 Z1081 18),Z2086,Z2958⟩,⟨⟨Z560,Z4097,Z560,Z560⟩,(R u82 Z1319 82),Z2240,(R Z3228 u125 125)⟩,⟨Z716,(R (R Z1499 u95 95) u125 125),Z2365,Z3618⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3917,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z914 82),(R u34 Z1906 34),(R u55 Z2703 55)⟩,⟨⟨(R u65 Z441 65),Z4008,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1121 82),(R Z2115 u97 97),Z2998⟩,⟨⟨Z615,Z4118,Z615,Z615⟩,Z1370,Z2267,Z3337⟩,⟨Z761,(R Z1547 u96 96),(R u127 Z2424 127),Z3718⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3938,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z971 18),(R u98 Z1949 98),Z2776⟩,⟨⟨(R Z509 u66 66),Z4045,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1205 u23 23),(R u98 Z2158 98),Z3108⟩,⟨⟨Z647,(R Z4137 u120 120),Z647,Z647⟩,Z1404,Z2304,Z3463⟩,⟨Z783,(R u98 Z1736 98),Z2475,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,Z812,(R u34 Z1810 34),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R u87 Z340 87),Z3964,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u87 Z1052 87),Z2055,(R u55 Z2869 55)⟩,⟨⟨Z545,(R Z4070 u96 96),Z545,Z545⟩,Z1285,(R Z2219 u123 123),Z3216⟩,⟨⟨Z678,Z4160,Z678,Z678⟩,(R (R Z1469 u31 31) u61 61),Z2342,Z3575⟩⟩,⟨⟨⟨Z172,Z3899,Z172,Z172⟩,(R u82 (R u65 Z866 65) 82),Z1866,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z406,Z3985,Z406,Z406⟩,(R u18 Z1089 18),Z2093,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z571,(R Z4106 u103 103),Z571,Z571⟩,(R u82 Z1328 82),Z2252,(R u127 Z3293 127)⟩,⟨Z720,Z1503,Z2370,Z3635⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3923,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u87 Z948 87),(R u34 Z1916 34),Z2733⟩,⟨⟨(R u65 Z449 65),Z4013,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u87 Z1167 87),(R u34 Z2125 34),Z3007⟩,⟨⟨Z621,Z4124,Z621,Z621⟩,(R (R Z1389 u95 95) u123 123),Z2271,Z3399⟩,⟨(R Z771 u95 95),(R (R Z1628 u31 31) u64 64),(R (R Z2456 u47 47) u64 64),Z3733⟩⟩,⟨⟨⟨Z287,Z3942,Z287,Z287⟩,(R u18 Z983 18),(R u55 Z1964 55),Z2799⟩,⟨⟨Z515,(R Z4050 u96 96),Z515,Z515⟩,Z1235,Z2166,Z3114⟩,⟨⟨Z652,Z4142,Z652,Z652⟩,Z1412,Z2315,Z3489⟩,⟨Z787,(R u98 Z1742 98),Z2483,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,Z821,(R u98 Z1827 98),(R u55 Z2600 55)⟩,⟨⟨Z363,Z3970,Z363,Z363⟩,Z1059,(R (R Z2062 u103 103) u120 120),Z2922⟩,⟨⟨Z550,(R (R Z4075 u96 96) u120 120),Z550,Z550⟩,(R u18 Z1293 18),Z2223,Z3220⟩,⟨⟨Z703,(R Z4164 u120 120),Z703,Z703⟩,Z1478,Z2356,Z3591⟩⟩,⟨⟨⟨Z176,(R Z3906 u103 103),Z176,Z176⟩,(R u82 Z901 82),Z1887,Z2681⟩,⟨⟨(R u1 Z417 1),(R Z3993 u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1107 82),Z2100,Z2971⟩,⟨⟨Z593,(R (R Z4110 u103 103) u120 120),Z593,Z593⟩,(R u82 Z1334 82),Z2256,Z3318⟩,⟨Z724,Z1516,Z2376,Z3651⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3929,(R u65 Z225 65),(R u65 Z225 65)⟩,Z952,(R u98 Z1932 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R Z483 u2 2),Z4034,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),(R u34 Z2135 34),Z3016⟩,⟨⟨Z628,Z4128,Z628,Z628⟩,(R (R Z1393 u95 95) u123 123),Z2275,Z3437⟩,⟨(R Z775 u95 95),(R Z1632 u64 64),Z2462,Z3741⟩⟩,⟨⟨⟨Z300,(R Z3949 u103 103),Z300,Z300⟩,(R u82 Z999 82),(R u55 Z1977 55),(R Z2805 u120 120)⟩,⟨⟨Z522,Z4056,Z522,Z522⟩,Z1262,(R (R Z2195 u47 47) u59 59),(R Z3118 u123 123)⟩,⟨⟨Z657,(R Z4146 u120 120),Z657,Z657⟩,Z1428,(R Z2325 u125 125),Z3496⟩,⟨Z791,Z1753,Z2487,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,Z796,Z1792,(R Z2538 u97 97)⟩,⟨⟨Z318,Z3955,Z318,Z318⟩,(R u82 Z1010 82),Z2019,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z531,(R Z4061 u120 120),Z531,Z531⟩,Z1271,Z2201,Z3123⟩,⟨⟨Z664,Z4151,Z664,Z664⟩,(R Z1441 u96 96),Z2330,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),Z2624⟩,⟨⟨Z391,Z3976,Z391,Z391⟩,Z1074,Z2076,Z2946⟩,⟨⟨Z557,Z4081,Z557,Z557⟩,(R u18 Z1306 18),Z2233,(R Z3225 u125 125)⟩,⟨Z711,(R (R Z1495 u95 95) u125 125),Z2362,Z3614⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3914 u120 120),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z909 82),(R (R Z1901 u97 97) u103 103),(R Z2696 u120 120)⟩,⟨⟨(R u65 Z434 65),Z3999,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1115 82),(R Z2111 u97 97),Z2994⟩,⟨⟨Z612,Z4115,Z612,Z612⟩,(R (R Z1366 u31 31) u59 59),Z2262,Z3328⟩,⟨Z754,Z1536,(R u127 Z2414 127),Z3697⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3935,(R u65 Z233 65),(R u65 Z233 65)⟩,Z963,(R u98 Z1943 98),Z2755⟩,⟨⟨Z497,Z4041,Z497,Z497⟩,Z1199,(R u98 Z2152 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z643,Z4134,Z643,Z643⟩,Z1400,(R (R Z2300 u47 47) u61 61),Z3458⟩,⟨Z780,(R u34 Z1719 34),Z2470,Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3848,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z807,(R u34 Z1800 34),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z331,Z3959,Z331,Z331⟩,Z1023,Z2031,(R u55 Z2863 55)⟩,⟨⟨Z542,(R (R Z4067 u96 96) u103 103),Z542,Z542⟩,Z1280,Z2211,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z669,Z4156,Z669,Z669⟩,(R Z1446 u96 96),Z2337,Z3561⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z859 65) 82),Z1850,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z403,Z3980,Z403,Z403⟩,(R u18 Z1083 18),Z2088,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z562,(R Z4103 u103 103),Z562,Z562⟩,(R u82 Z1322 82),Z2241,(R u127 Z3251 127)⟩,⟨Z717,Z1500,Z2367,Z3619⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3918,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),(R u55 Z2712 55)⟩,⟨⟨(R u65 Z443 65),(R Z4009 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u87 Z1156 87),(R Z2116 u97 97),Z3001⟩,⟨⟨Z616,Z4119,Z616,Z616⟩,Z1375,Z2268,Z3339⟩,⟨Z763,(R Z1548 u96 96),(R u127 Z2427 127),Z3719⟩⟩,⟨⟨⟨Z244,Z3939,Z244,Z244⟩,(R u18 Z972 18),(R u98 Z1950 98),Z2787⟩,⟨⟨(R Z510 u66 66),(R Z4046 u120 120),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u87 Z1211 87),(R u98 Z2160 98),Z3109⟩,⟨⟨Z648,Z4138,Z648,Z648⟩,Z1406,Z2307,Z3465⟩,⟨Z784,(R u98 Z1737 98),Z2477,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3860,(R u1 Z99 1),(R u1 Z99 1)⟩,Z814,(R u34 Z1811 34),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u87 Z343 87),Z3965,(R u87 Z343 87),(R u87 Z343 87)⟩,(R u87 Z1053 87),(R (R Z2058 u103 103) u120 120),Z2872⟩,⟨⟨Z546,(R Z4072 u96 96),Z546,Z546⟩,Z1286,(R Z2220 u123 123),Z3217⟩,⟨⟨Z694,Z4161,Z694,Z694⟩,(R (R Z1470 u31 31) u61 61),Z2343,Z3578⟩⟩,⟨⟨⟨Z173,Z3901,Z173,Z173⟩,(R u18 Z891 18),Z1867,Z2647⟩,⟨⟨(R u1 Z408 1),Z3986,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1094 18),Z2094,Z2965⟩,⟨⟨Z581,(R Z4107 u103 103),Z581,Z581⟩,(R u82 Z1329 82),Z2253,(R u127 Z3296 127)⟩,⟨Z721,Z1504,Z2371,Z3637⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3924,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u87 Z949 87),(R u34 Z1917 34),Z2736⟩,⟨⟨(R u65 Z450 65),Z4014,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R u87 Z1176 87) u95 95),(R u34 Z2128 34),Z3010⟩,⟨⟨Z622,Z4125,Z622,Z622⟩,(R (R Z1390 u95 95) u123 123),Z2272,Z3412⟩,⟨Z772,(R (R Z1629 u31 31) u64 64),(R (R Z2458 u47 47) u64 64),Z3735⟩⟩,⟨⟨⟨Z288,Z3944,Z288,Z288⟩,(R u18 Z986 18),(R u55 Z1968 55),(R Z2800 u120 120)⟩,⟨⟨Z517,(R Z4053 u103 103),Z517,Z517⟩,Z1248,Z2170,Z3115⟩,⟨⟨Z653,Z4143,Z653,Z653⟩,Z1413,Z2317,Z3491⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2484,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z826 u96 96),(R u98 Z1828 98),(R u55 Z2601 55)⟩,⟨⟨Z379,Z3971,Z379,Z379⟩,(R u87 Z1063 87),Z2064,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z551,(R Z4076 u96 96),Z551,Z551⟩,(R u18 Z1297 18),Z2224,Z3221⟩,⟨⟨Z704,Z4167,Z704,Z704⟩,Z1479,Z2357,Z3593⟩⟩,⟨⟨⟨Z184,Z3908,Z184,Z184⟩,(R u82 Z902 82),Z1888,Z2682⟩,⟨⟨(R u1 Z420 1),(R Z3994 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1108 82),Z2102,Z2989⟩,⟨⟨Z604,(R Z4111 u103 103),Z604,Z604⟩,Z1337,Z2257,Z3321⟩,⟨(R (R Z747 u31 31) u47 47),Z1532,Z2377,Z3661⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3930,(R u65 Z226 65),(R u65 Z226 65)⟩,Z953,(R u98 Z1936 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z486,(R Z4035 u96 96),Z486,Z486⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u34 Z2137 34),Z3017⟩,⟨⟨Z630,(R Z4129 u120 120),Z630,Z630⟩,Z1394,Z2276,Z3439⟩,⟨(R Z776 u95 95),(R u34 (R u1 Z1663 1) 34),Z2463,Z3756⟩⟩,⟨⟨⟨Z302,Z3950,Z302,Z302⟩,(R u82 Z1000 82),(R Z1980 u47 47),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z524,Z4057,Z524,Z524⟩,Z1264,(R (R Z2196 u47 47) u59 59),(R Z3119 u123 123)⟩,⟨⟨Z658,Z4147,Z658,Z658⟩,Z1429,(R Z2326 u125 125),Z3498⟩,⟨Z792,Z1763,Z2488,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
