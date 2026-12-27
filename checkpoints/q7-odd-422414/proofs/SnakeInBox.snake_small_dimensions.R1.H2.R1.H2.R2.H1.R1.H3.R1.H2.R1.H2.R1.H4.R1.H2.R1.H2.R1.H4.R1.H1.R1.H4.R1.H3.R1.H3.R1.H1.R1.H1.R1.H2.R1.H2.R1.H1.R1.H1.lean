import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 102265185058846) (lf 155655) (lf 155655)) (lf 102266259726474) (lf 62128917192721) (lf 8121147507)) (node (node (lf 113809185431691) (lf 126456320278586) (lf 113809185431691) (lf 113809185431691)) (lf 3825639475) (lf 136904298930389) (lf 3514795)) (node (node (lf 119307280507029) (lf 133055940280416) (lf 119307280507029) (lf 119307280507029)) (lf 35738222026797) (lf 15101272273) (lf 3293515)) (node (lf 2080612369) (lf 8486466154191170060422) (lf 129207784521898) (lf 3375485))) (node (node (node (lf 10134610055) (lf 12214255651) (lf 10134610055) (lf 10134610055)) (lf 1360113478899384334) (lf 12470404363979179180050) (lf 113643749955258445950943288)) (node (node (lf 936828446616682632) (lf 133053792796736) (lf 936828446616682632) (lf 936828446616682632)) (lf 11437512781245968695318) (lf 1558296054712582170) (lf 3309861)) (node (node (lf 50031738724379) (lf 133057014022256) (lf 50031738724379) (lf 50031738724379)) (lf 139101174472861) (lf 65427989127267) (lf 3318163)) (node (lf 6510092305) (lf 1663051) (lf 138554371817676) (lf 95667175669776))) (node (node (node (lf 2885804043) (lf 14362722350) (lf 2885804043) (lf 2885804043)) (lf 62126769446929) (lf 14295916693) (lf 14020102025498824900668)) (node (node (lf 14161207443) (lf 16644595832) (lf 14161207443) (lf 14161207443)) (lf 66524816023605) (lf 139103053766813) (lf 3162419)) (node (lf 102815008776331) (lf 12953518256) (lf 127008761233574) (lf 3309929)) (node (lf 15503646887) (lf 7315497035) (lf 64329148555347) (lf 100065759117336))) (node (node (node (lf 112159850864778) (lf 119858981978166) (lf 112159850864778) (lf 112159850864778)) (lf 63225610018867) (lf 972895731106496662) (lf 8658034801)) (node (node (lf 100615582834835) (lf 16107880560) (lf 100615582834835) (lf 100615582834835)) (lf 33539064487963) (lf 1843359) (lf 3309885)) (node (lf 990878240020267148) (lf 1679561) (lf 16712081641) (lf 3506545)) (node (lf 1044936280432230536) (lf 1504246261309063238) (lf 66528306159701) (lf 100066027552796)))) (node (node (node (node (lf 1597575) (lf 113260301500446) (lf 1597575) (lf 1597575)) (lf 4094009387) (lf 123709085556881) (lf 7986896951)) (node (node (lf 113811198713999) (lf 136351925076026) (lf 113811198713999) (lf 113811198713999)) (lf 7852236853) (lf 123709622395033) (lf 3277079)) (node (node (lf 119309428007049) (lf 16107044965) (lf 119309428007049) (lf 119309428007049)) (lf 33539064438813) (lf 106993846205060452603936802) (lf 3457359)) (node (lf 4362330137) (lf 7047028807) (lf 68726792478797) (lf 3506557))) (node (node (node (lf 13355901063) (lf 14630469667) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 133605361377491) (lf 136905641238713)) (node (node (lf 936845489248239752) (lf 1753155) (lf 936845489248239752) (lf 936845489248239752)) (lf 100617327796375) (lf 1810525) (lf 3309867)) (node (node (lf 50029859659787) (lf 138554706460786) (lf 50029859659787) (lf 50029859659787)) (lf 1581121) (lf 57731273252903) (lf 3514795)) (node (lf 811043) (lf 58829174300683) (lf 62129722695729) (lf 113259361976336))) (node (node (node (lf 10403029131) (lf 126455514972206) (lf 10403029131) (lf 10403029131)) (lf 11879702673) (lf 16443482325) (lf 139104664527037)) (node (node (lf 7748434236364146507923) (lf 123159127523406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288719513) (lf 123709890863261) (lf 3424567)) (node (lf 8043618172539877081226) (lf 680003) (lf 66527500755017) (lf 3457387)) (node (lf 127005338427527) (lf 14832738507) (lf 13651122102529593851954) (lf 113259898847256))) (node (node (node (lf 43431850270727) (lf 128655075131446) (lf 43431850270727) (lf 43431850270727)) (lf 63225878437907) (lf 66526426865689) (lf 8657969217)) (node (node (lf 100615582834823) (lf 123159932829786) (lf 100615582834823) (lf 100615582834823)) (lf 1414163272303001626) (lf 1761487) (lf 3473729)) (node (lf 990895282651824268) (lf 1630279) (lf 1925227) (lf 3424627)) (node (lf 58827831877675) (lf 114912858300559) (lf 68727597867061) (lf 14362574876)))) (node (node (node (node (lf 106662426919046) (lf 10604027934) (lf 106662426919046) (lf 106662426919046)) (lf 7315365933) (lf 132505178546321) (lf 66528440393817)) (node (node (lf 7600842271574581174410) (lf 113262583201856) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 65424767508531) (lf 8265118743802991411352) (lf 3440927)) (node (node (lf 7969822186296669536392) (lf 131956831289446) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723839311917) (lf 128658297348290) (lf 3277139)) (node (lf 6510092319) (lf 14564270279) (lf 110016382146554406048989228) (lf 3408255))) (node (node (node (lf 10268778631) (lf 16241279011) (lf 10268778631) (lf 10268778631)) (lf 1450033) (lf 1744981) (lf 136905574121656)) (node (node (lf 3422773267) (lf 15033172035) (lf 3422773267) (lf 3422773267)) (lf 100617260679318) (lf 53332555816989) (lf 3440943)) (node (lf 85231410240267290920763402) (lf 8657575997) (lf 13208400238713586106406) (lf 3359079)) (node (lf 56628540203047) (lf 129207314784459) (lf 13577380161131920359472) (lf 128652524994576))) (node (node (node (lf 11476787339) (lf 136351119769646) (lf 11476787339) (lf 11476787339)) (lf 132503030849681) (lf 14564384979) (lf 139104597278908)) (node (node (lf 116558702747794) (lf 133054732320846) (lf 116558702747794) (lf 116558702747794)) (lf 136901614297241) (lf 9298167940976811344076) (lf 3277113)) (node (lf 121506572230805) (lf 1728707) (lf 13282196226605860028488) (lf 3309933)) (node (lf 1368201) (lf 15906513101) (lf 133605898215603) (lf 126454038577176))) (node (node (node (lf 25840603750411) (lf 138550679928886) (lf 25840603750411) (lf 25840603750411)) (lf 133603213631667) (lf 66526426767385) (lf 3195139)) (node (node (lf 118209782145171) (lf 131956025983066) (lf 118209782145171) (lf 118209782145171)) (lf 103916399648923) (lf 1843297) (lf 3195205)) (node (lf 2080563215) (lf 127007486189767) (lf 1630362445917274154) (lf 3252619)) (node (lf 58827831861259) (lf 62127843434573) (lf 139104933028083) (lf 128653330300956)))) (node (node (node (node (lf 4764917767) (lf 133051511095326) (lf 4764917767) (lf 4764917767)) (lf 26941189316623) (lf 8855378520966094717072) (lf 66528306077785)) (node (node (lf 79724190736521) (lf 12885729344) (lf 79724190736521) (lf 79724190736521)) (lf 65424633258023) (lf 51133398212635) (lf 3178789)) (node (node (lf 32437673631771) (lf 131957099724906) (lf 32437673631771) (lf 32437673631771)) (lf 95509714830349899516968988) (lf 860261) (lf 3391835)) (node (lf 6510092317) (lf 15638077641) (lf 132507057873101) (lf 3539327))) (node (node (node (lf 13490135177) (lf 105564793733166) (lf 13490135177) (lf 13490135177)) (lf 35737416622097) (lf 7852466261) (lf 2072701)) (node (node (lf 10403094675) (lf 15705071722) (lf 10403094675) (lf 10403094675)) (lf 66524279136309) (lf 68725987057741) (lf 3211569)) (node (lf 102814874558611) (lf 106115490054320) (lf 127558852821190) (lf 3506535)) (node (lf 12282355879) (lf 8043708269824413548682) (lf 132506990543024) (lf 138548129792016))) (node (node (node (lf 13624500363) (lf 12214362166) (lf 13624500363) (lf 13624500363)) (lf 132504104607889) (lf 14430134471) (lf 8658067577)) (node (node (lf 30238650327059) (lf 15034138720) (lf 30238650327059) (lf 30238650327059)) (lf 16711622809) (lf 9298154428528259072156) (lf 3473723)) (node (lf 121506572181645) (lf 11953940565911115726914) (lf 136904835915977) (lf 3408241)) (node (lf 1908913) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 136349643374616))) (node (node (node (lf 43433863536647) (lf 14362820666) (lf 43433863536647) (lf 43433863536647)) (lf 133053390700723) (lf 123709622509721) (lf 3326211)) (node (node (lf 6715326495144419672198) (lf 15033213024) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366643761306) (lf 6510288977) (lf 3342661)) (node (lf 10671579279) (lf 127008023109831) (lf 129758144512202) (lf 3449251)) (node (lf 102816082649227) (lf 53331750412305) (lf 138555110105330) (lf 138548935098396))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105563719991326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 128654538793098) (lf 132505178595533) (lf 8121147495)) (node (node (lf 87420906365063) (lf 128655343566906) (lf 87420906365063) (lf 87420906365063)) (lf 4094074931) (lf 123709622493337) (lf 3547567)) (node (node (lf 119307280507017) (lf 136354475212896) (lf 119307280507017) (lf 119307280507017)) (lf 35738222026781) (lf 123709823844560) (lf 3342667)) (node (lf 4362330141) (lf 1646665) (lf 1941613) (lf 3391869))) (node (node (node (lf 11208351879) (lf 12482723875) (lf 11208351879) (lf 11208351879)) (lf 1360112928808026126) (lf 12470512450370236071954) (lf 113643749955258445950812216)) (node (node (lf 7674638247921714299016) (lf 136352327729216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11437512781245968597014) (lf 1558295504352788506) (lf 3326245)) (node (node (lf 32437673615379) (lf 136355548954736) (lf 32437673615379) (lf 32437673615379)) (lf 105565801365660) (lf 57731273482311) (lf 3375457)) (node (lf 319523) (lf 50033081294923) (lf 138554573168844) (lf 100065222246416))) (node (node (node (lf 5033287691) (lf 119858445107246) (lf 5033287691) (lf 5033287691)) (lf 11215908654132681342992) (lf 14832836821) (lf 14020102025498824769596)) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (lf 66524816023577) (lf 139103322218709) (lf 3309875)) (node (lf 8043492070650799079562) (lf 106115490054320) (lf 1908841) (lf 3342697)) (node (lf 15503515783) (lf 6241787981) (lf 13651122103080490647634) (lf 102264782405656))) (node (node (node (lf 1171471) (lf 123157516910646) (lf 1171471) (lf 1171471)) (lf 32439284424723) (lf 1777753) (lf 8658034785)) (node (node (lf 118207768879251) (lf 16242098290) (lf 118207768879251) (lf 118207768879251)) (lf 33539064422427) (lf 1794263) (lf 3350935)) (node (lf 990895282651873428) (lf 1745097) (lf 16175145161) (lf 3539313)) (node (lf 1400875) (lf 1504246261309063182) (lf 66528306159669) (lf 102265050841116)))) (node (node (node (node (lf 1204363) (lf 14362591262) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 132505178579089) (lf 7986798647)) (node (node (lf 96217938911371) (lf 138550948364346) (lf 96217938911371) (lf 96217938911371)) (lf 1499191) (lf 136904298930329) (lf 3293463)) (node (node (lf 828746454143238280) (lf 16241279077) (lf 828746454143238280) (lf 828746454143238280)) (lf 68723570860077) (lf 106994141352965631956762658) (lf 3490127)) (node (lf 6509813785) (lf 7047094345) (lf 68726792478765) (lf 3539325))) (node (node (node (lf 13356032135) (lf 15033172003) (lf 13356032135) (lf 13356032135)) (lf 96768768688270) (lf 133605092909203) (lf 136905641107641)) (node (node (lf 1204243) (lf 1753283) (lf 1204243) (lf 1204243)) (lf 101167352135846) (lf 53332555817045) (lf 3326251)) (node (node (lf 50031738740763) (lf 138555109113976) (lf 50031738740763) (lf 50031738740763)) (lf 35738222010417) (lf 65427854876743) (lf 3162467)) (node (lf 1315106070263595042) (lf 99739700883462732043010058) (lf 13577380161132188991568) (lf 14362476560))) (node (node (node (lf 11476770955) (lf 128654538260526) (lf 11476770955) (lf 11476770955)) (lf 16174686383) (lf 14832803989) (lf 139104664395965)) (node (node (lf 86321931657363) (lf 126457662455886) (lf 86321931657363) (lf 86321931657363)) (lf 136902151184567) (lf 139103322218653) (lf 3473719)) (node (lf 1286173) (lf 811075) (lf 66528037642313) (lf 3506539)) (node (lf 127005875298439) (lf 15906480331) (lf 134706483716307) (lf 14362542104))) (node (node (node (lf 25840603766799) (lf 131953610063926) (lf 25840603766799) (lf 25840603766799)) (lf 92487031301390908245950482) (lf 66526963769417) (lf 8657838145)) (node (node (lf 118207768879239) (lf 14630559834) (lf 118207768879239) (lf 118207768879239)) (lf 1414163272302936090) (lf 1761439) (lf 3522881)) (node (lf 1302559) (lf 56630151028807) (lf 59930564976683) (lf 3277173)) (node (lf 32438747488267) (lf 936862535504150670) (lf 112434528969722038816768052) (lf 119857237147676)))) (node (node (node (node (lf 1105927) (lf 126454441230366) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 132506252353681) (lf 66528440393785)) (node (node (lf 7600842271574581174406) (lf 14362869824) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 31339772698647) (lf 9150593986187708924056) (lf 3473695)) (node (node (lf 972878684850667656) (lf 133056342933606) (lf 972878684850667656) (lf 972878684850667656)) (lf 68723839311901) (lf 133056343859394) (lf 3293523)) (node (lf 4362313753) (lf 15638012103) (lf 110016824868412175078228012) (lf 3441023))) (node (node (node (lf 10268844169) (lf 16643981347) (lf 10268844169) (lf 10268844169)) (lf 35737416622125) (lf 5973385299) (lf 136905573990584)) (node (node (lf 5570256915) (lf 15033983072) (lf 5570256915) (lf 5570256915)) (lf 1515577) (lf 68725718605909) (lf 3457327)) (node (lf 87421711769747) (lf 4362543153) (lf 13208400238163494748198) (lf 3408231)) (node (lf 56628003266567) (lf 129206375243915) (lf 132507057660081) (lf 131951059927056))) (node (node (node (lf 13624270987) (lf 138550143057966) (lf 13624270987) (lf 13624270987)) (lf 12953460881) (lf 119311441748167) (lf 139104060407996)) (node (node (lf 1237015) (lf 136353267253326) (lf 1237015) (lf 1237015)) (lf 12953526425) (lf 8265136760400524181660) (lf 3359035)) (node (lf 103914386186381) (lf 1859779) (lf 136905372803303) (lf 3342701)) (node (lf 1908903) (lf 15906611405) (lf 134156727894226) (lf 128653061865496))) (node (node (node (lf 43433863536651) (lf 105565599039546) (lf 43433863536651) (lf 43433863536651)) (lf 133602945163411) (lf 136903762043093) (lf 3227907)) (node (node (lf 100615985488007) (lf 133055537627226) (lf 100615985488007) (lf 100615985488007)) (lf 102816351084699) (lf 53332555800657) (lf 3227973)) (node (lf 17044242358287) (lf 127008023060679) (lf 1630361895557480490) (lf 3375481)) (node (lf 90067113590792198824411146) (lf 53331750412361) (lf 136905641320661) (lf 131951865233436)))) (node (node (node (node (lf 10134560903) (lf 136350046027806) (lf 10134560903) (lf 10134560903)) (lf 25841409253391) (lf 1728595) (lf 66528306077753)) (node (node (lf 114908697059465) (lf 126456722931776) (lf 114908697059465) (lf 114908697059465)) (lf 65424633258007) (lf 50033349713947) (lf 3195173)) (node (node (lf 50029859676187) (lf 133056611369066) (lf 50029859676187) (lf 50029859676187)) (lf 106115557187741) (lf 893029) (lf 3473755)) (node (lf 4362280977) (lf 15638143177) (lf 139104127639757) (lf 83572547584016))) (node (node (node (lf 900803498022609030) (lf 11677491246) (lf 900803498022609030) (lf 900803498022609030)) (lf 62126769446959) (lf 14564368595) (lf 70926889558125)) (node (node (lf 12013707411) (lf 16107044931) (lf 12013707411) (lf 12013707411)) (lf 35737953558553) (lf 68725987057693) (lf 3244337)) (node (lf 102814874558603) (lf 106115490054320) (lf 127558852821158) (lf 3539303)) (node (lf 11745419399) (lf 1679437) (lf 132506722107568) (lf 85772107743256))) (node (node (node (lf 86321394720907) (lf 13087719478) (lf 86321394720907) (lf 86321394720907)) (lf 1080969475564880016) (lf 14430134423) (lf 8658067569)) (node (node (lf 30238650327047) (lf 1753189) (lf 30238650327047) (lf 30238650327047)) (lf 1116998273120780440) (lf 1843419) (lf 3506491)) (node (lf 121508719730837) (lf 1646787) (lf 16712016103) (lf 3441009)) (node (lf 1515657) (lf 1695823) (lf 133605831098546) (lf 138548666662936))) (node (node (node (lf 43433863667727) (lf 119859250413626) (lf 43433863667727) (lf 43433863667727)) (lf 133053122240658) (lf 136903762043081) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 126458870415456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 102816283967642) (lf 12987084341976316444752) (lf 3211591)) (node (lf 10671546511) (lf 127008023044231) (lf 129758144512170) (lf 3506553)) (node (lf 129205167055019) (lf 62127843434513) (lf 136355885498580) (lf 10603487262))))) (node (node (node (node (node (lf 1138823) (lf 10603749406) (lf 1138823) (lf 1138823)) (lf 128655344099466) (lf 132505178595473) (lf 8121147447)) (node (node (lf 96216999387271) (lf 131953878499386) (lf 96216999387271) (lf 96216999387271)) (lf 4094107701) (lf 136903762026649) (lf 3383707)) (node (node (lf 119307280490633) (lf 138553498501216) (lf 119307280490633) (lf 119307280490633)) (lf 68723839311931) (lf 1859683) (lf 3359055)) (node (lf 6509813789) (lf 5436416071) (lf 68727060930667) (lf 3416479))) (node (node (node (lf 13355835527) (lf 12885426211) (lf 13355835527) (lf 13355835527)) (lf 97318524510375) (lf 133605092925651) (lf 113643749955258445145505848)) (node (node (lf 936845489248256140) (lf 138551351017536) (lf 936845489248256140) (lf 936845489248256140)) (lf 11437512780695877238806) (lf 14832853203) (lf 3211559)) (node (node (lf 50029859659795) (lf 138554572243056) (lf 50029859659795) (lf 50029859659795)) (lf 138551351550138) (lf 57731273482279) (lf 3408225)) (node (lf 352291) (lf 58829979639883) (lf 1974385) (lf 102264245534736))) (node (node (node (lf 2885902347) (lf 123156980039726) (lf 2885902347) (lf 2885902347)) (lf 11216124835161333661712) (lf 16443449557) (lf 14020102025498287898684)) (node (node (lf 14161240211) (lf 14362984526) (lf 14161240211) (lf 14161240211)) (lf 11511308769138242387992) (lf 123709890928797) (lf 3359031)) (node (lf 8043618172539944263826) (lf 581699) (lf 66528037642343) (lf 3359083)) (node (lf 100617059360903) (lf 7315628109) (lf 13651122103080490647602) (lf 105563317338136))) (node (node (node (lf 25839664226315) (lf 12214640694) (lf 25839664226315) (lf 25839664226315)) (lf 63225878470707) (lf 66526963769429) (lf 8658034753)) (node (node (lf 87421443301511) (lf 16644751480) (lf 87421443301511) (lf 87421443301511)) (lf 32439015923739) (lf 1794255) (lf 3375425)) (node (lf 990895282651873420) (lf 1745101) (lf 16712016073) (lf 3359091)) (node (lf 32438747504683) (lf 1504246261309030414) (lf 68727329415221) (lf 105563585773596)))) (node (node (node (node (lf 1597579) (lf 119857371365406) (lf 1597579) (lf 1597579)) (lf 4094042157) (lf 132506252353737) (lf 2039929)) (node (node (lf 6420178585566483398790) (lf 12885450816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 31339772796967) (lf 136903761928345) (lf 3244315)) (node (node (lf 972861642219094152) (lf 16643981413) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723570860061) (lf 106994141370980030466244642) (lf 3539279)) (node (lf 4362330129) (lf 7047159881) (lf 68727060930637) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 15704342563) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96768768655502) (lf 133605361344659) (lf 136904835801273)) (node (node (lf 1812127763) (lf 14630469699) (lf 1812127763) (lf 1812127763)) (lf 101167352135830) (lf 53332555817037) (lf 3359023)) (node (lf 50031738707987) (lf 4362575929) (lf 13208400238713586335814) (lf 3309923)) (node (lf 1368103) (lf 99740291233316286277107722) (lf 13577380161132188991536) (lf 119856431841296))) (node (node (node (lf 13624254603) (lf 131953073193006) (lf 13624254603) (lf 13624254603)) (lf 106114751783057) (lf 16443416725) (lf 139104597410012)) (node (node (lf 117108525703317) (lf 128656685744206) (lf 117108525703317) (lf 117108525703317)) (lf 12416639129) (lf 139103053717661) (lf 3506487)) (node (lf 86322065875085) (lf 1630403) (lf 13282160193960349040712) (lf 3539307)) (node (lf 1450151) (lf 13758980237) (lf 134706483716275) (lf 119856968712216))) (node (node (node (lf 43432789811215) (lf 133053121708086) (lf 43432789811215) (lf 43432789811215)) (lf 92487031319405306755432466) (lf 53332287234073) (lf 3162371)) (node (node (lf 118209782161559) (lf 126458467762266) (lf 118209782161559) (lf 118209782161559)) (lf 1414162721943142426) (lf 1695903) (lf 3547567)) (node (lf 2080595991) (lf 56630151012359) (lf 1630362445917470794) (lf 3309941)) (node (lf 58827831894059) (lf 1712209) (lf 112434676543674628493180980) (lf 123155772080156)))) (node (node (node (node (lf 1543626759) (lf 128653464518686) (lf 1543626759) (lf 1543626759)) (lf 26941189349415) (lf 8855446076609906966728) (lf 66528440295513)) (node (node (lf 7600842271574514024582) (lf 119859653066816) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 65424767508519) (lf 1794139) (lf 3490079)) (node (node (lf 972878684850651272) (lf 136354877866086) (lf 972878684850651272) (lf 972878684850651272)) (lf 68723570810909) (lf 133056612294850) (lf 3342675)) (node (lf 6509797401) (lf 13490512009) (lf 110016824881924623227781164) (lf 3473791))) (node (node (node (lf 110511187435657) (lf 100067235512366) (lf 110511187435657) (lf 110511187435657)) (lf 26941189365777) (lf 6241820755) (lf 136904768684216)) (node (node (lf 5570453523) (lf 15436636262) (lf 5570453523) (lf 5570453523)) (lf 35737953558581) (lf 68725718605901) (lf 3506479)) (node (lf 87421711769739) (lf 8657575993) (lf 128108608643239) (lf 3424615)) (node (lf 10846928735012479320070) (lf 129207314800843) (lf 132506990739664) (lf 133050571571216))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (lf 16174817457) (lf 14564384967) (lf 1056887)) (node (node (lf 30238247673875) (lf 138552290541646) (lf 30238247673875) (lf 30238247673875)) (lf 16711688377) (lf 9298167940976811344028) (lf 3391803)) (node (lf 121506572230797) (lf 630857) (lf 132506789404873) (lf 3285391)) (node (lf 1515697) (lf 14832738445) (lf 134156727894194) (lf 131951596797976))) (node (node (node (lf 25840603750407) (lf 13087752250) (lf 25840603750407) (lf 25840603750407)) (lf 133603213598867) (lf 119311441764505) (lf 3260675)) (node (node (lf 118209782210711) (lf 136354072559706) (lf 118209782210711) (lf 118209782210711)) (lf 103366643826858) (lf 6510321753) (lf 3260741)) (node (lf 1288046537603203086) (lf 118210990497927) (lf 130307900334251) (lf 3408249)) (node (lf 90068884478223274941366282) (lf 62127843434569) (lf 139104664576213) (lf 133051376877596)))) (node (node (node (node (lf 11208302727) (lf 138549069316126) (lf 11208302727) (lf 11208302727)) (lf 1360113478899417126) (lf 63228026200147) (lf 66528305946681)) (node (node (lf 114908697043081) (lf 128655746220096) (lf 114908697043081) (lf 114908697043081)) (lf 65424633159703) (lf 1558296054712647754) (lf 3227941)) (node (node (lf 32437539397651) (lf 136355146301546) (lf 32437539397651) (lf 32437539397651)) (lf 139101174472891) (lf 958565) (lf 3490139)) (node (lf 6509764625) (lf 14564270217) (lf 139104396091597) (lf 85771570872336))) (node (node (node (lf 1138699) (lf 13087653934) (lf 1138699) (lf 1138699)) (lf 62125695688721) (lf 14832804051) (lf 68727329366109)) (node (node (lf 10403111059) (lf 16107724912) (lf 10403111059) (lf 10403111059)) (lf 66524816023607) (lf 139103053766869) (lf 3309873)) (node (lf 120409073885339) (lf 12953551032) (lf 1044962122311188646) (lf 3178857)) (node (lf 15503581351) (lf 5436448843) (lf 1085497268139327664) (lf 86871619387416))) (node (node (node (lf 112710479093899) (lf 113261912113206) (lf 112710479093899) (lf 112710479093899)) (lf 1466419) (lf 118211661586583) (lf 8658067553)) (node (node (lf 10256524826167014998022) (lf 15436791910) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1531963) (lf 1843415) (lf 3522875)) (node (lf 121508719730829) (lf 1679555) (lf 15638257865) (lf 3457393)) (node (lf 1908921) (lf 44535523139655) (lf 2007157) (lf 86871887822876))) (node (node (node (lf 87420906365067) (lf 123157785346106) (lf 87420906365067) (lf 87420906365067)) (lf 133053390676114) (lf 119311441666201) (lf 3449251)) (node (node (lf 7896026205551422750854) (lf 128657893703776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1548349) (lf 15101305049) (lf 3293511)) (node (lf 87421510402190) (lf 7896134315035445444742) (lf 129758144315562) (lf 3187075)) (node (lf 129204361715851) (lf 62128917192781) (lf 138554908754132) (lf 95668115193886))))) (node (node (node (node (node (lf 1204359) (lf 13087522846) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 132506252353741) (lf 7986896999)) (node (node (lf 96217938927759) (lf 133053390143546) (lf 96217938927759) (lf 96217938927759)) (lf 7852204085) (lf 136904298930377) (lf 3162391)) (node (node (lf 119309428007061) (lf 15704342629) (lf 119309428007061) (lf 119309428007061)) (lf 68723570860085) (lf 63229100089443) (lf 3408207)) (node (lf 2080579601) (lf 5973286983) (lf 62129722712109) (lf 3473789))) (node (node (node (lf 11208417415) (lf 1753123) (lf 11208417415) (lf 11208417415)) (lf 792729753094504590) (lf 133605361361107) (lf 136905641238745)) (node (node (lf 936845489248256136) (lf 13826023502) (lf 936845489248256136) (lf 936845489248256136)) (lf 101717107957911) (lf 14698569931) (lf 3244331)) (node (node (lf 32437673615371) (lf 136355683172466) (lf 32437673615371) (lf 32437673615371)) (lf 138551351550108) (lf 65427989127239) (lf 3490145)) (node (lf 417827) (lf 50033081278475) (lf 70926084186217) (lf 105562780467216))) (node (node (node (lf 5033385995) (lf 11677769774) (lf 5033385995) (lf 5033385995)) (lf 12953460911) (lf 14564368533) (lf 139104664527069)) (node (node (lf 14161436819) (lf 119860592590926) (lf 14161436819) (lf 14161436819)) (lf 12953526455) (lf 139103322218701) (lf 3408183)) (node (lf 8043618172539944263818) (lf 614467) (lf 62129454243913) (lf 3391851)) (node (lf 127005875364007) (lf 14027432139) (lf 13651122103080490516530) (lf 13087473688))) (node (node (node (lf 43431850270731) (lf 126456051843126) (lf 43431850270731) (lf 43431850270731)) (lf 63225610002451) (lf 53332287332377) (lf 8657969249)) (node (node (lf 100615985504407) (lf 16913186940) (lf 100615985504407) (lf 100615985504407)) (lf 1414163272303001642) (lf 1794207) (lf 3408193)) (node (lf 8117414155484147122316) (lf 116561924391106) (lf 1117024664621465800) (lf 3391859)) (node (lf 58827026571307) (lf 1504245711217672206) (lf 68727597867093) (lf 113260167282716)))) (node (node (node (node (lf 1597587) (lf 123155906297886) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 123709085524113) (lf 66528440393833)) (node (node (lf 7600770206283894702214) (lf 13087801408) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 31339772796951) (lf 9150593986187843240136) (lf 3408159)) (node (node (lf 972878684850667668) (lf 128658296356966) (lf 972878684850667668) (lf 972878684850667668)) (lf 68723839311925) (lf 133606435250403) (lf 3162451)) (node (lf 6509813777) (lf 14027399367) (lf 68727060930605) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 16107044899) (lf 84122371432583) (lf 84122371432583)) (lf 96218677297294) (lf 8043744303020015894674) (lf 136905574121688)) (node (node (lf 5570224147) (lf 14631329882) (lf 5570224147) (lf 5570224147)) (lf 101167352037526) (lf 68725987057755) (lf 3408175)) (node (lf 50031738707979) (lf 4362575921) (lf 13208400238713586335782) (lf 3342691)) (node (lf 30239724199943) (lf 129206509478091) (lf 13577380161132188794928) (lf 123154966773776))) (node (node (node (lf 10403045515) (lf 133052584837166) (lf 10403045515) (lf 10403045515)) (lf 132504104607919) (lf 9003002018649834406036) (lf 139104597409980)) (node (node (lf 116558434312338) (lf 131955220676686) (lf 116558434312338) (lf 116558434312338)) (lf 16711622839) (lf 139103053652125) (lf 3522871)) (node (lf 103914386186389) (lf 1663171) (lf 13282196222757368004680) (lf 3244397)) (node (lf 1515687) (lf 14832771277) (lf 134706483585203) (lf 123155503644696))) (node (node (node (lf 43433863553039) (lf 136351656640566) (lf 43433863553039) (lf 43433863553039)) (lf 102816619585683) (lf 66526963769369) (lf 3187075)) (node (node (lf 100615985488019) (lf 128657491050586) (lf 100615985488019) (lf 100615985488019)) (lf 103916399648939) (lf 1008926177661403294) (lf 3178821)) (node (lf 2080595983) (lf 12027736542807803314182) (lf 1630362445917470762) (lf 3342709)) (node (lf 58827026554891) (lf 53331750412365) (lf 112434676557187076642734132) (lf 126454307012636)))) (node (node (node (node (lf 4764852231) (lf 131951999451166) (lf 4764852231) (lf 4764852231)) (lf 26941189349391) (lf 8265082710607389065360) (lf 66528440295481)) (node (node (lf 3288473615) (lf 123158187999296) (lf 3288473615) (lf 3288473615)) (lf 30239992635415) (lf 51133398278219) (lf 3522847)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 95509714816837451367415836) (lf 827491) (lf 3359067)) (node (lf 6509797393) (lf 14564335817) (lf 139104396091627) (lf 3506559))) (node (node (node (lf 13490069641) (lf 102266258800686) (lf 13490069641) (lf 13490069641)) (lf 62125695688749) (lf 7852433491) (lf 1121530463204868280)) (node (node (lf 10134659219) (lf 15704342595) (lf 10134659219) (lf 10134659219)) (lf 31339772813337) (lf 68725718605853) (lf 3522863)) (node (lf 102815008792731) (lf 11806492703664571351088) (lf 128108608413863) (lf 3457383)) (node (lf 10847144912192639614982) (lf 129207314768011) (lf 132506990739632) (lf 136349106503696))) (node (node (node (lf 13624369291) (lf 105565330604086) (lf 13624369291) (lf 13624369291)) (lf 16174686353) (lf 14564384919) (lf 25636634742)) (node (node (lf 30238650343447) (lf 14631485530) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184537) (lf 9298167940976811278492) (lf 3440955)) (node (lf 121508719730843) (lf 696393) (lf 16175145191) (lf 3375473)) (node (lf 1450121) (lf 15906480269) (lf 134156727763122) (lf 133051108442136))) (node (node (node (lf 43432789794823) (lf 113262180548666) (lf 43432789794823) (lf 43432789794823)) (lf 102266796662930) (lf 136904298930391) (lf 3293443)) (node (node (lf 118209782145159) (lf 138553095848026) (lf 118209782145159) (lf 118209782145159)) (lf 103366643826842) (lf 6510321745) (lf 3293509)) (node (lf 10671579287) (lf 127007083520135) (lf 130307900137643) (lf 3424633)) (node (lf 90068884532266470469812234) (lf 62128917192783) (lf 139104933028053) (lf 136349911810076)))) (node (node (node (node (lf 13355786375) (lf 11677319203) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417102) (lf 63228026183699) (lf 113643749955258445950943320)) (node (node (lf 792713258540826760) (lf 131954281152576) (lf 792713258540826760) (lf 792713258540826760)) (lf 11437512781245968695334) (lf 1558296054712647706) (lf 3260709)) (node (node (lf 32437539397643) (lf 138554169589866) (lf 32437539397643) (lf 32437539397643)) (lf 139100906021021) (lf 1892455) (lf 3539291)) (node (lf 6510092313) (lf 8560262142083443769480) (lf 131957302051020) (lf 86871082516496))) (node (node (node (lf 1812062219) (lf 113261375242286) (lf 1812062219) (lf 1812062219)) (lf 62126769446957) (lf 16443416787) (lf 14020102025498824900700)) (node (node (lf 12013723795) (lf 16241942642) (lf 12013723795) (lf 12013723795)) (lf 66524279136281) (lf 139103053766861) (lf 3326257)) (node (lf 102815008776339) (lf 12953551024) (lf 127558852591782) (lf 3211625)) (node (lf 12282290311) (lf 6241755211) (lf 1990771) (lf 95667712540696))) (node (node (node (lf 112710479126669) (lf 14362787894) (lf 112710479126669) (lf 112710479126669)) (lf 32439284441139) (lf 14430036119) (lf 8658067521)) (node (node (lf 87421443301523) (lf 15705227370) (lf 87421443301523) (lf 87421443301523)) (lf 33539064487979) (lf 1843407) (lf 3277117)) (node (lf 846763051944411276) (lf 1745091) (lf 136905372803273) (lf 3482023)) (node (lf 1908873) (lf 44535523139599) (lf 68727597867123) (lf 95667980976156))) (node (node (node (lf 96216999387275) (lf 12483076154) (lf 96216999387275) (lf 96216999387275)) (lf 1089973376620322962) (lf 136903762043033) (lf 3482023)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 35738222026805) (lf 15101305041) (lf 3342663)) (node (lf 2080612377) (lf 8486430125394151096454) (lf 1062978719843958954) (lf 3219847)) (node (lf 129205167022219) (lf 62128917192777) (lf 138555110105300) (lf 100066161770526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b63d7823d1089 0x20e2497c51b0b25 0x1e9a498c23d0482 0x24c649887a10476) (w 0xd9a499c3f707c1 0x180c2964935872e 0x24e60c88816926f 0x644409493b91fe)) (q (w 0x24fe3bc86b0927b 0x151448149418e6a 0x64440d494391f6 0x251e028808c928b) (w 0x1dda375c6830dd5 0x1de43ad49498ef2 0x624407475b8eee 0x252e28785388eef))) (q (q (w 0x1ab24a6c47d06cd 0x180c30f46ad8f1e 0x1e3432b494f8a8a 0x1e3c39149518d0a) (w 0x25563c7878c92a7 0x1c8c4abc78f0da5 0x256e33f873692b3 0x73c156495d8a66)) (q (w 0x25860cf87d492bf 0x195c4aac9550ee5 0x180c4b2c94f12c7 0x25a6159811292cf) (w 0x1f2a4b5c1911015 0xd4c2bc496d833e 0x64440a496f869e 0x25ce3c7875692e3)))) (q (q (q (w 0x1d3a4bac6830d2d 0xd642c986f30ee2 0x25de0fd822e8b27 0x1d5a4bcc1b10439) (w 0x12c43f9497b8d5a 0x1e5c32b497d91e2 0x195c341879892ff 0x1a4a34bc6971303)) (q (w 0xab24c1c6b30ebe 0x180c46e498581a6 0x217a4c4c8e5130f 0x219a4c5c8e50c0a) (w 0x24524c6c6030c0a 0x26364c6886f0c16 0x20044c7c1ed043d 0x6343d749918ffa))) (q (q (w 0x9d400849938322 0x1a643be86c0932b 0xa7a135c1ab04d6 0xc1419b46c1857a) (w 0x17a41838640932f 0x25cc39849998cb2 0xdfc20183668e63 0x14c2be4403871e)) (q (w 0x165c2da499b8456 0x267e23f8634933b 0x2686452831b1115 0x2684190831f10e5) (w 0x268e2af862e9343 0x1e024d2c8ab0021 0xc8440e49a78d0a 0x1ca439349a99006))))) (q (q (q (q (w 0x1c263af87089357 0x9541a049ad8f2a 0x1c2e394870a935f 0x19f436449b18d6a) (w 0x1e0c3c286e68cfb 0x26d63c787169367 0x1a0436d49b78e46 0x26ee3c286d49373)) (q (w 0x26e438e49bd8d1e 0x21f418f89049373 0x270632f8904937f 0x424e1c9b50f01) (w 0x22cc00849c5911e 0x272643a8010938f 0x1a8c1ac867b0df1 0x1e4e3c986569397))) (q (q (w 0xd9a4c0c9810d9d 0x2532263c4c70986 0x137c462494d88ea 0x273e33f86b2939b) (w 0x5124e8c6e90442 0x1b120a2c1470016 0x97417441478f1e 0x234c302885c8d8b)) (q (w 0x275605e80fc93a7 0x1e5242dc85b0021 0x195c35989d78ebe 0x1ada4ecc2210d67) (w 0x276e11086b78d06 0x224c42f82bd11c9 0x12fe25f836693bb 0x1a524efc7850f05)))) (q (q (q (w 0x11fc31946818d02 0x225c15e89028d2b 0x1bbc1ac49e190c6 0x11e4245898a93c7) (w 0x1ffc302881a93cb 0x6ac33d86a293cf 0x1a8e027822e8cf7 0x122c4f4c5f10c65)) (q (w 0x27b60e9863493d7 0x27be17b805505e9 0x271a4f8c31d0679 0x8a24f9c84503f2) (w 0x7ec2be49f583f6 0x215c30288a293ef 0x218c302890293f3 0x27f6127833a93f7))) (q (q (w 0x17524ffc9bb0d8d 0x143c2bd4a018be2 0x28163c787049407 0x10342634a078e46) (w 0x282e3c287189413 0x2836472865911cd 0x205a507c6591039 0x228a504c81d1412)) (q (w 0x2492508c65f0cb2 0x18ba509c9170aa6 0x154c46e4a158be2 0x19644814a1791c2) (w 0x198c40d4a198cba 0x199c4814a1b901e 0x16742dc4a1d8cc2 0x225c33188a2943f)))))) (q (q (q (q (q (w 0x19ac33289029443 0x155c29f4a219442 0x198c4374a23837a 0x24fc3644a2590c6) (w 0x18d249fc2210d93 0xd042458a2783b2 0x151444f4a298592 0xd4c2a04a2b9146)) (q (w 0x1a8c17c4a2d869a 0x20f400846a383f2 0x112c0a880d0945f 0x141c40a4a318172) (w 0x141c47e4a339032 0x23ec3318914946b 0x28e60fc822a946f 0x16ea201c4030b75))) (q (q (w 0x91c1164a3b83a6 0x28fe30388e2947b 0x287447f86631245 0x38413782ac943b) (w 0xe5c1cd85ba9483 0x19fe33f875c9487 0x1fb448284b711d1 0x291e1e885a2948b)) (q (w 0x292616d81d5067d 0x16b2525c78f0e89 0x1de43b44a4d92f6 0x1d12527c6d70ed3) (w 0x160c2db474592e6 0x16dc1e885a094a3 0x29560ee8a538b76 0x1eaa52bc1990fd1)))) (q (q (q (w 0x97417a4a598342 0x269c3b24a5b83c6 0x1dd64ef87748ecb 0x19b24d3c6c90445) (w 0xc34c8a5d8efa 0x79c0f78a5f8356 0x29862a1862083cf 0x188a531c1810f5d)) (q (w 0x177c40d4a6588de 0x29a63c2876694cf 0x342535c1ed0445 0x299c40e4a6d888e) (w 0x19bc336800294cf 0x19be118821c8cdb 0x1902537c9df0eb1 0x1e143574a718bba))) (q (q (w 0x1f6236ac6d514e7 0x214253ac2bb057a 0x20e253bc88903da 0x1f3a53cc835057a) (w 0x6543ee4a7b82fe 0x29fe15f87bc94fb 0x1b72540c1b10445 0x160c32246838d06)) (q (w 0x299615f8a648dbb 0x18fa541c3051121 0xbec43e4a858976 0x1602543c25d04ca) (w 0x15ea544c05500ae 0x14c2c04a8b8b06 0xed44624a8d80a2 0x2a462cb857a951f))))) (q (q (q (q (w 0x1c12549c5dd0b89 0x75c089470592e6 0x2a564ff829e92e7 0x200a54bc5970c99) (w 0x18c10f4a99857a 0x223c15e88c09537 0x12fe25e84be953b 0x1fb2526ca4d043d)) (q (w 0x65c3cf4a9f82fe 0x1df434c4aa18fba 0x1eba551c1ab0e1e 0x29cc3b34aa5830e) (w 0x1e7c0d088028ecf 0x2a96552880e954f 0x1d22554c9ff05cd 0x2ab636c8aab8ebe))) (q (q (w 0xba2557c1cd0455 0x7b42b84ab184ca 0x15c455682ea9567 0x2ad63c28746955b) (w 0x16cc2cf4ab78d8e 0x2aee2c186529573 0xe740f04abd85fa 0x2b0634182e6957f)) (q (w 0x87a561c5550b69 0x6743d5497b92f6 0x14f60d6853c958b 0xa7a3a3ca730e8d) (w 0x11243294a738362 0x1c3e3be870e958f 0xc743284ac98dde 0x2b3611885ae9597)))) (q (q (q (w 0x2b3e1ca839303c1 0x24c442682390f65 0x2b4e2c2864495a3 0x16ba56ac2bf1145) (w 0x1de439a4ad78b0a 0x1de622183668e6b 0x2b662da81d90b71 0x2b6e222839d06cd)) (q (w 0xd9a56ec6c90439 0x9741584adf890e 0x2b8e21e836695c3 0xbea572c5fd0c5d) (w 0x51c3ab4ae784ba 0x18bc0ee8632828f 0x2bae0fe822e95d3 0xac2576caab0ae1))) (q (q (w 0x1f1c0084aef92be 0x2bce118834095e3 0x1a1457ac7810c89 0xc52e86ee8d0b) (w 0x98c52f46ef86b2 0x192c2ff4a5d84be 0xcfc0ea833c95ef 0x1036206836695f3)) (q (w 0x18c257dc2710561 0x9c417d4afd8a86 0x272e4e581aa95ff 0x1932513ca270681) (w 0x6c446e4b01888a 0x235c09087e89607 0xde01b8366960b 0x2c1e32e866b1149))))))) (q (q (q (q (q (q (w 0x135a584c39106f9 0x1e8226ac4d506ca 0x1ca43b044d78342 0x2c2e22485d28ec3) (w 0x2c362b2847b0c5d 0x42587c65110a5 0x2992588c0f101ee 0x9c42ed4a658c0a)) (q (w 0x2c563c2868e9627 0x188e32b89550c45 0x1e4258bc6010bbe 0x2c6632b849d1416) (w 0x1bba58dc65d095e 0x14fa58ec3a3074e 0x168258fc399071e 0x19a432b4b2187a6))) (q (q (w 0x127434287169647 0x2c962ee861e8d0b 0x16da593c4eb10bd 0x281c27d4b2984aa) (w 0x15b2503c3f707c6 0x154c2dd4b2b8b0a 0x2c5658a8718965b 0x120e244848306cd)) (q (w 0x1032244c48115bd 0x46c250440d880e 0x2c842da4adf874a 0x1d243af871a965f) (w 0x1d261d28573093a 0x8ba598c4af0941 0x166c2bc4aaf955e 0x1d863b087269667)))) (q (q (q (w 0x191259ac2710ba9 0xffc2d54b37865e 0xcc3df43ff8a8e 0x1ff40c7818b0f42) (w 0x1f40be4547908a 0x2cee27588409673 0x137442045478a8e 0x21122a3c547167b)) (q (w 0x1ff442084dd0316 0x1f7a59fcb3b0f7e 0x2d060c28115019a 0xb4c5a1c1911071) (w 0x137423a88451682 0x2cfc2a387fd1082 0xb5441c45479676 0x2cfe27188409677))) (q (q (w 0x16aa5a0c4e91081 0x7fc57f4b4587ee 0x2d1e2ab853a95ff 0x94c1a04b498382) (w 0x2d361fb884c9697 0xcf25a7c1850fbd 0x62c3df4b518642 0x11843fe884501da)) (q (w 0x2d4e42084eb09ba 0x11825aac7910cad 0x2d5e2748b1106fe 0x214c5acc31f0fbd) (w 0x2c3c5adc4af0962 0xb341574b0f895e 0x2c3a5afc1bf16bb 0xc6c19e4b0f8952))))) (q (q (q (q (w 0x1e0c3c2879096c3 0x18fc5b1c6570f23 0xd625b3c4af16cb 0x43c3df4b698df2) (w 0x168c0e18b4696d7 0x2dbe015853a96db 0x1cda5b8c18b0ff9 0x24dc39bc65713ae)) (q (w 0x1efa4ebc84d0a8a 0x26cc3224b7381da 0x2dd60cf88389367 0x254e3c6895309f5) (w 0xfdc2d587310a59 0x1e4432247318a8a 0x7fc4ca47918cae 0x9dc005820096ef))) (q (q (w 0x2dee341879896f3 0xd025bec65705da 0x1d6c2d54b7f85a6 0x1b3e37686ce8eb7) (w 0x1bb632b82a10f32 0x1d862d5876109f5 0xd025c0c2b30681 0x1c142d54b8383ba)) (q (w 0x18d25c2c3f71266 0x16ac27d854308c6 0x1e825c3c83f07ee 0x18c04b8231014a) (w 0x2e261678634812f 0x2d925c5c3f70b5d 0x214c32d85d30bba 0x1e5c5918b3a971b)))) (q (q (q (w 0x1c9c2a187290c62 0x2ba423184fb0ec2 0x212441a860b109a 0x1e563ca86568f2f) (w 0x16ac3aec75d0ebe 0x2c8e42885450ebf 0x2d0441f83f70f2e 0x20d43058b8d0b9a)) (q (w 0x12bc424884d0cb6 0xe041f5479790a6 0x1c943ac8b8709d2 0x1402887830f0a) (w 0x17fc100863f059e 0x20f42e985810bba 0x1d821c0c8530cb6 0xb3c31884630a86))) (q (q (w 0x118c5a943eb95d2 0x1514398876106d2 0xfdc1f588510c06 0x14142e68b41107e) (w 0x160c3cb82710702 0x213432d83d10796 0x214c25785991092 0x20f42a383670b36)) (q (w 0xb5405489308703 0x8c4428863503b6 0x16bc23185430a8a 0x20fc1fb84fb0b56) (w 0x1e1439287591682 0x175c2ee863f0f06 0xf442c184af0702 0x2124426865b07ae)))))) (q (q (q (q (q (w 0xd9c2cd88530b32 0x21121c0c83d0a8e 0xe061c083eb967a 0xe04398cb3f1085) (w 0x7045bb8b788703 0x156c29c853b0056 0x174c2ed85810bfe 0xf2c2cd83810a1e)) (q (w 0xe0641e854706ce 0x21022a3c1910ff9 0x1d662cc8367084a 0x2ba42e782cf0559) (w 0x214441a845b08a2 0xe04301860b1082 0x2ba459147839092 0x12bc5b1863f0bba))) (q (q (w 0xd9c1fb859b10a6 0x1094228883f1086 0x160c41e84e909c6 0x199c3c188490702) (w 0xcfc41c4783909a 0x1c843b647978322 0xa1c1ac85ed0dee 0x16ac30f862507fa)) (q (w 0x199c3ab877307fe 0x1e0c42043ff8a8a 0x24c62a289368f07 0xfaa591c1d5055d) (w 0x9645bf47838f06 0x62c41c87a10f7e 0x1e0a59dc191031e 0x1d661c0883d0eb2)))) (q (q (q (w 0x156c29d81cf0c69 0x2d4e0e0853a8f07 0x1bcc1ac4b878ab6 0x16ac537863e8de7) (w 0x2e3e30a8611171b 0x14e429d802b06f9 0x2e4e0e985409723 0x11644204b958a72)) (q (w 0x1d642878b950702 0x1d662a9862e8703 0x19325cbc1d90681 0xe842be4b998be2) (w 0x18ac1564b9b83c6 0x4ac1764b9d8bae 0x9745bb8837173f 0x20f41bf8461173a))) (q (q (w 0x210c27587fd09d2 0x2124305883509c6 0xac2304ba183c6 0x2e8e1388afb173a) (w 0xc1415682cb1071 0x4ac17682eb04ba 0x1ff45d08ba3106e 0x20d4271884309d6)) (q (w 0x2e860f188490c16 0xac5d2c2d1055d 0x62c23087bf06fe 0x1e3c39184fb08c6) (w 0x13a441e8ba10da6 0x182c41a84eb0ffa 0x137442284af1092 0xaaa369c4e31086))))) (q (q (q (q (w 0x2ba42e682cf13da 0x15e42be86d308ae 0x13a441f83f70702 0x20d442684dd108a) (w 0x2e72369c8490c16 0x2c445ab801104e6 0x118c1b4846096af 0x1c8c38384fb1266)) (q (w 0x1c5c38c878f0f0a 0x2e8c41b812b0942 0xe841d98b1116ae 0x1ff441e84af0da6) (w 0xfdc271884309d6 0x137442284e9107e 0x21243058835109a 0x78c4ac82e68da7))) (q (q (w 0x118c2be883709f6 0xf2417e825d04e2 0x193c2eb8ae90952 0x1b4c42985f11732) (w 0x21241c0860b106a 0x2114274883f07ee 0x289a369c84d09ba 0x6443df883905ae)) (q (w 0x1c8c27d84630316 0x12bc32b878d0f1e 0x2e642678b4e8e2f 0xfdc369871710a6) (w 0x21143fe883f1086 0x137427584e909c6 0x213441e83670702 0x21142638b988da7)))) (q (q (q (w 0x20f432d866710a6 0x1e1601780a08e33 0x21024acc12b0941 0x21341c087190da6) (w 0x1c6637b83588da7 0x1a8449b872106d6 0x17a42e981ab0a0a 0x1ce44a785dd0bce)) (q (w 0x163c39387290ef6 0x1514330876109f6 0x2554312472787ee 0x255615f877b8cae) (w 0x174a588c5050ba5 0x17743264b578bfe 0x1dcc27d894f0952 0x90a5cec6610e46))) (q (q (w 0x16c40c8818f0b1e 0x1e343c787570b56 0x1c8435e86571743 0x11ac23283590dee) (w 0x207c41d84af0e4e 0x15143018661108e 0x1af61fb87fd10a2 0x11ac232820f0b25)) (q (w 0x1d5c5ce85ab0b62 0x151433088471076 0x198432b46f790a6 0x1bdc3c7878d0c06) (w 0x21241dd884d07ee 0x20fc42186bd0ad2 0x13ac27484e3108a 0x213442883bb09ba)))))))) (q (q (q (q (q (q (q (w 0xe0436988411092 0x16e235ec83d06ce 0x254c32b46d38816 0x1ff459d86bc92a7) (w 0x2cf4422884109d6 0x46c5ac88368d7b 0x2b241ac4b598256 0x20e412c87a09593)) (q (w 0x1c725cec191031e 0x2dec32b471d8e52 0x17cc2398ae88e53 0x21325bdc8410d7a) (w 0x180c4eb496592ca 0x180c4b249d79092 0x16343b049659092 0x2e9e066844e9747))) (q (q (w 0xee225ec4bd0c99 0x2ea62bd857900b2 0x2e8a5d5c72905d1 0x1c9e2a2872707ee) (w 0x20e453c82c316e5 0x2e8e0cf87be96e7 0x130c3264bad929a 0x214c42284c38bea)) (q (w 0x214a5d7c6590cc6 0x12a42578bb18c9a 0x1be42c683589767 0x1afc3ab86e30b56) (w 0x1e345d083870f1e 0x12bc32b89d70e4e 0x180c423881f1076 0x21341fb88490a8a)))) (q (q (q (w 0xda406984608d7f 0x19342668b4e8df3 0x2ebc21886bf10a6 0x1c9e3fe88511676) (w 0x214c59d86bf0ff9 0x2ea428287270bea 0x21143fe883f1086 0x137427584e909c6)) (q (w 0x2dec4288baf1082 0x20f435e83650862 0x97417346bd8702 0x1c9e0ee833a8d7f) (w 0x8023c6c4c70c99 0x2cfc1dc478f85de 0x2d041b28059107a 0xe0428785791406))) (q (q (w 0x11543c14b3f8d7a 0x2d5c2ad85391722 0x176c02c878f0ca6 0xd9c1d783c91406) (w 0x143c2bc883d167e 0x16d235ec6bd0702 0x26b432b478f8aa6 0xab401382aa935b)) (q (w 0x2dee1658632967f 0x342289c3530a25 0xd442174ba18176 0xdf61a6837c885f) (w 0xdfa1dcc34f0771 0xca4568437f869a 0x2c261a68b0895a3 0x7d257bc44915ed))))) (q (q (q (q (w 0x19844a741f5834a 0x153628c854c929f 0xdba2f6c51d0bd9 0xd1c1d6436f868a) (w 0xeae1a383aa875b 0x153a0fbc1a503ed 0x14642a8454f8a32 0x17be28e85ee8aa3)) (q (w 0x9b22f5c51d0bd5 0x68c0da426d834e 0x165628d8594836b 0x10822c8c51b0b21) (w 0xd2421144218692 0x7ce0d281f28847 0x142a0dbc1a3036d 0x6a4284450b8352))) (q (q (w 0x14360d4850c8a13 0x2baa532c66314c9 0x3a45af4aeb8116 0x28264038a0896bf) (w 0x281a135c1a704d5 0x199c5c24a078cce 0x79e0d281e6970b 0x1d8258ec3471639)) (q (w 0xd3420147618cce 0x19de33b80028807 0xa33cc6790005 0x19cc00146718ce2) (w 0xe33a80028ce7 0x6aa33ac6990355 0x1a740d546998d36 0x1a7634f81aa8d37)))) (q (q (q (w 0xd620d5c6a10355 0x1bd41ac469f8de2 0x195e3cc865686b3 0x1a1a350c77d0e55) (w 0x1dfc33846878efa 0x1a663bf86988ce3 0x19ca34fc77f0d3d 0x1dc434d46738ee2)) (q (w 0x1bc63b886f28d37 0x1a72001c7550005 0x1d541ac469d8eaa 0x1a2e390868a86b3) (w 0x1c02379c7210df9 0x1c8438946f58e42 0x19de39086768dfb 0x1aaa380c7210e31))) (q (q (w 0x1b8c33c46ab8dc6 0x142e1a5850a8cf3 0x1432284c34b0a11 0x145c285450d8696) (w 0x142628b85088a17 0x1442286c5170a19 0xd4c00846e386a6 0x1c661e88ab88e27)) (q (w 0x42390c8070021 0x22fc008472b916a 0x1dc645e80108eab 0x423bec8c10021) (w 0x197c4cb477f9172 0x1b0630286c08f33 0x1c1a45ec661171d 0x11dc42049979416)))))) (q (q (q (q (q (w 0x2e3e1e985b89573 0x80a5d7c5491395 0x3045774bb580aa 0xbdc02a814295df) (w 0x2ee64a886e4976f 0x15c25ddc75d0b5d 0x19dc3614bbd85c6 0x2efe2ce8ad88d87)) (q (w 0x176a585c43d1615 0x16d25e0c5d5087e 0xc4433d4bc38b42 0x2f1e1b48b94978b) (w 0x272a5e4c5f30eb1 0x282c5aa4bcb8a96 0x2f3e25b8ade979b 0x15b25e8c41b1621))) (q (q (w 0x31c2174bd38a0a 0x142c33c872e97ab 0x2f66537864097af 0x175a5edc6790e29) (w 0x70457d4bdd8836 0x2f862c2879097bf 0x2f8e13980ef0559 0x15b25f2c553165d)) (q (w 0xc743294be7956a 0x2eee2c28bba97d3 0x2fae07880f7145d 0x2f22517c37b145d) (w 0xbf419f4bed8902 0x277c3214bef8462 0x1a41b683e497e3 0x2fce20f8b1c80d3)))) (q (q (q (w 0x190a5fac5830c7d 0xacc19e4bf78f02 0x1c1e5f3870697f3 0x1a162c283a50d09) (w 0x2e025f3c5830b71 0x1c141f04bfb8462 0xb4c19e4bfd8b56 0x1f7c226816297ff)) (q (w 0x45c5ac811b0ca2 0x2b362c18acc9803 0x15e2601c0cd02c5 0x168c2bc4c058b06) (w 0x2dcc1618b6a980f 0xcea5b5c8390566 0x8c0084c098566 0x261612e89849817))) (q (q (w 0x1d423a0c7010e81 0x272a606c5910e02 0x16c2607c58f0b1a 0xbf419e4c118462) (w 0x30562c285aa9827 0x2ec62ee85df1761 0xbda577c0c715dd 0xb2419e4c1784ba)) (q (w 0x306e118833e9833 0x167a60ec5fb0c99 0xd9c2fa8bb30702 0x5c5ed4c1f907a) (w 0xf8c0f880b30846 0xf8441b849d0942 0x141413883a50ae6 0x1af42e985d71096))))) (q (q (q (q (w 0x18144208835084a 0x28144da8a4b12a2 0x17d460f84fb0e46 0x20ec41e83670862) (w 0xfdc4278851103e 0x1bec1b741f1909a 0xf8c2a580170d3e 0x2524385861f1266)) (q (w 0x2f6e1fb879312fe 0x20e43df83211831 0x1ff4610c1910316 0x181441a8c2389d6) (w 0x12ac25887df17b6 0xeec426883b108e 0xe9442889650a3e 0xd5c2114c259086))) (q (q (w 0x19e437f871506de 0x128400b803f0166 0x26d4613c933093a 0x13ec5038723140a) (w 0x207c41d83a5184a 0x210c0f8884d07ee 0x309642889650a3e 0x15e45ca83b3145d)) (q (w 0xe0435e850f0856 0x25944208c251096 0x210c0f8884f10a2 0x18c1f14a2f907e) (w 0x8c456883a5014a 0xc842d7884b1072 0x160c1eb859b07a2 0x12c45d986510fbe)))) (q (q (q (w 0x26ac3ab84fb0952 0xfdc4bf89510e16 0x308c3ef4c25909a 0x13ac3fe4c238962) (w 0x30ae2508b591853 0x1c8c2c189b50c9e 0xe9461184fb0ec2 0x15e2611c84d07ee)) (q (w 0xe04287864d0792 0x212441a8c231096 0x180c30288410c1e 0x7c451785dd184a) (w 0x213c421883f10a2 0x16d420584d683e3 0x2d6c100857a89af 0x12a45d986530b96))) (q (q (w 0x15b41058594945f 0x135c41c4c238ae6 0x12a42ce86530642 0x2f4a616c4b10fbe) (w 0x10945d985d30b06 0x20f461683670bea 0x14142fa85d297a7 0x160c2ce856d06ce)) (q (w 0x13ec20d83ed0b6a 0x187c2a18bd3093a 0x25245058ab51356 0x20f43c98b5512fe) (w 0x155c26b4bd3874a 0x167432983211072 0x135e25887df0952 0x3345d1cba31071))))))) (q (q (q (q (q (q (w 0x1094328844f0642 0x1f7c26b83670bea 0x113e41e84a90962 0xf3c616c5570b69) (w 0x1c8c4da8c2a985f 0xfb46164c2b89f6 0x30bc3294c2b9856 0x30be1d2859d1856)) (q (w 0x108a615cc2b0c9d 0xfcc1f78ac99592 0x127425084fb0166 0x15b43a5871d1356) (w 0x1414615cc2b0b06 0x10c42fa84250ba6 0x21242278c2f06ce 0x20f41d28bd30c06))) (q (q (w 0x2f4e427883b108e 0x28bc2e583b30af1 0xf3c54b4a2f9766 0x2b62617c5cb15b2) (w 0x30bc618c579078e 0xe0435e842506ce 0x214441e8bd31096 0x14442e94bd3909e)) (q (w 0x16741b38425089e 0x20f42548bb3152e 0x19341e78ad8952f 0xe946154c2f8b3a) (w 0x174c42585050a22 0xd9c21884250d7a 0x2f4c2ee8a97185e 0x211c41e81f11082)))) (q (q (q (w 0x214c421883f1076 0x2d6c32941f1909e 0xe9458c4a978952 0x2d6e00b836e9633) (w 0x2f4e1fb83e31266 0x20dc17e820705d5 0x178c58786510356 0x12a440f88470bba)) (q (w 0x2c3c24b85c2961f 0x2f4c1d284990a12 0x1a7c38086fb0e5a 0x16ac2d785450a96) (w 0x12ac256883b108e 0x1da432b868307ee 0x1d5c4bf870b0f26 0x2daa24bc60112a2))) (q (q (w 0x194c22686230642 0x2c3e5d98c1d1762 0x18042df84970b06 0x12c43ef84a910a2) (w 0x10403b86ee96d7 0xda41f083e707e6 0x170430f85430a72 0x30a460084a3083e)) (q (w 0x15c41b385071092 0x211c2c1859d0ada 0xe94300881f1076 0x20f42df85690a2a) (w 0x18042df8b0e8ddf 0x12c43ef84a910a2 0x165c377884a961f 0x2ad43858b0f1763))))) (q (q (q (q (w 0x2d544bf89491416 0x12a442886010f26 0x2dac42684ab095a 0x2c3e420883f108a) (w 0x254a5b5c9ab09f5 0x153430f495387ee 0x1e4c4a485070b82 0x1cfc3a78c230c02)) (q (w 0x2c6420e869f0de2 0x18045aa8ab5074a 0x16e45ce8c288a9b 0xfbc2a6884b0b2e) (w 0x26ac27d83ed07e6 0x214c41d884712fe 0x21443008953109a 0x1bc612b87a08a9b))) (q (q (w 0x13ec1f683f90b72 0x2104587854c8e7f 0x7c4429883f108a 0x1bfa0f8c843108a) (w 0x1142a6c0170cf2 0x24cc1f18bd3083e 0xe9458c85710942 0x1c2c5aa8ab51416)) (q (w 0x1532587c3f712fe 0xf8c5e9841f007e 0xfdc24e84a11266 0xf9400c81748a9b) (w 0x2c7427587fd00ee 0x14242e1841f0936 0x15341d187010e5a 0x16ac30c8545161e)))) (q (q (q (w 0x11ac40f883b108e 0x1da432b897508ca 0x1c2c5aa8a0b0f26 0x18044a8875712fe) (w 0x133c1b3407787ee 0x1536329841f899a 0x6443ef88390642 0x2c3e614883d030a)) (q (w 0x1f7a5cec0770b06 0x300656f8c01099a 0xe9425084eb0ffa 0x16742cb83671096) (w 0x2e744268b0f107a 0x18045aa8a0b107e 0x2d642a687de973b 0x2e7208dc83d0236))) (q (q (w 0x2144420884309ea 0x13ac0b787fc973b 0x1c2c611c4a107c6 0xe945aa897f1416) (w 0x118420d849c9857 0x3b43ab8369136a 0x185441a85ab17fa 0x212c1d28c2b0c0a)) (q (w 0x11bc3df85830702 0xe8424e4bfd87ee 0x143c20d8c2f8af2 0x2ff45874c338d7a) (w 0x30042504c359086 0x1ff42b6874b0e3a 0x10942e984eb0a0a 0x212c1b383a50bea)))))) (q (q (q (q (q (w 0x20f42c183810b3a 0x30d4426883f161e 0x21444208843107e 0x2e764298b9d109e) (w 0x2e9e2fa8425174d 0x28be2ce8a2f0d79 0x21140f884f51739 0x2e76300897e83e3)) (q (w 0x5c37f80b30cf1 0x12742508c01808a 0x15c45038bd31266 0x1d84425854b074a) (w 0x207c41d85830702 0x46c6144c3587ee 0x30cc42583a50942 0x180c4208849186a))) (q (q (w 0x292c4da8a0512a6 0x26ac5ce884f0e46 0x211423183f709f6 0x1d4a08dc851109a) (w 0x46c4294c298cf6 0x214424b88448237 0x307261bc83f109a 0x30dc2c18bb3088a)) (q (w 0x30de25488450b7e 0x30941ff85dd17b5 0x214c41d884712a2 0x142c38343ff909a) (w 0x1c0437d872d17a6 0x14145ca47078d3e 0x1d5c1b48a4b0ada 0x1c1c2a585ab170a)))) (q (q (q (w 0xe941ff86031092 0x211c2c183811096 0x21341fb88511076 0x78c50143ff909e) (w 0x126442582eb0e0f 0x195c5ed8683074a 0x12ac256883b108e 0x7045ae44998a3e)) (q (w 0x20d45edc0ed170b 0xbf44b284990c0a 0x2ecc32988370bba 0x124c24783ff152e) (w 0x30dc4278c1f06ca 0x46c25484ad0956 0x20fc4288845109a 0x1bba08dc46310a6))) (q (q (w 0x2ad442084fb07de 0x1c2c38e89ab1292 0x110c5ce879316aa 0x165c1b3884b0862) (w 0x118c429883d0b3a 0x1cfa1ffc8510c02 0x2c0224ccb9d1356 0xffc24c46ef8886)) (q (w 0xffe2318851108a 0x2d5455a8b110ad9 0x115429f4499874a 0x212441a85570382) (w 0x126430186051082 0x212c1b385f50876 0x20f42c183810b3a 0x123c587849990a2))))) (q (q (q (q (w 0xffc42784990dde 0x46c429883f108a 0x21021ffc84303e2 0x1c744a48ab51762) (w 0x2e743c98b550e16 0x1bbc60e44998c02 0x118c42885bf0932 0x210441e8bac8933)) (q (w 0x17d432883211072 0x213c41e859d06ce 0x7a435f473f90a6 0x152438081ab055a) (w 0x29e41608b730c3e 0x188c34189490566 0x212c30186570f26 0x135c51788391092))) (q (q (w 0xd9c24782fd0642 0x1bbc32988370bba 0x213c39f8a971766 0x12ac25887df0932) (w 0x46c1ff84a9095a 0x211c41e81f108c6 0x2144422881f1076 0x46e4298843107e)) (q (w 0x2d920f8c32116e9 0xe0442786010bbe 0x151428443ff8b06 0xa0c14285c50c42) (w 0x1634380872d0356 0x119431f86430b1e 0x1da44a489df08d6 0x177c3c98b5512a6)))) (q (q (q (w 0xae415044998c02 0x2c740d580ad0162 0x14bc2c7836d036a 0x151428685ab13ae) (w 0x1c0442486a50e5a 0xe8c619849f0d3e 0x282c33f846b08ca 0x254c58d86cf0e6a)) (q (w 0x195c3c98b550f2a 0x1af420d83ff07ee 0x12bc4268499109e 0x212c423883b103e) (w 0x152622c8b9487ff 0x180c42088490a1e 0x126442786bd07fe 0x207c41d88471096))) (q (q (w 0xffe42684af10a2 0x177c24c85850c7d 0x18045aa89df095e 0x13c41ed811a8933) (w 0x207c4288499092a 0x193a35fc8471076 0x64441c83210bf6 0x307426984eb0ffa)) (q (w 0x214c2df849509e2 0x160c420836306c2 0x211c41d881f0932 0x254c42080770d7e) (w 0xcfa03bc8510c02 0x160c24b473f8642 0x1afc1b185bf183a 0x126442980770952))))))))) (q (q (q (q (q (q (q (q (w 0x211c41d881f10a2 0x125e3a7859080ef 0x12661b985550a71 0x16462758b3b0ff9) (w 0x151e41c84eb0a8d 0x1dc35fc5911099 0x96419f40779082 0x259628485c48e9f)) (q (w 0x143c517c3730a71 0x150c2a28849152f 0x30ac33f884b0b56 0x1f7a580c3f70f2a) (w 0x13ac3fe81851842 0x2c04587c605106a 0x2c46231858317fa 0x1e5c1d18b590941))) (q (q (w 0x8c427587fd0dee 0x143c42485450b62 0x2d54505895110a6 0x30ac42587950cfe) (w 0xd845d4884d07ee 0x20f4615884b0236 0xfdc24a84f107b6 0x210442688531622)) (q (w 0x2c3c4288077109e 0x1bde428884110a6 0x6ac2f482b90c41 0x15141b6852f036a) (w 0x207c423884913ae 0x21343c989490e6a 0x6d42878ba8836b 0x1c04352872d0a1a)))) (q (q (q (w 0x160c2c7858d0d3e 0x212c1ff83611602 0x20ec423883d1856 0x1194235849507b6) (w 0x214403b884f1082 0x6d637b884d07ee 0xffc3cbc3611751 0x160c2c2884b0a1e)) (q (w 0x6d430188bd1092 0x21441ed883d0dee 0xfdc03b884f092a 0xe9442541b5909a) (w 0x1bde287849887ff 0x2cc44ebc0b30845 0x16440da4b019636 0xe642db41b59082))) (q (q (w 0x1bdc1c04b0f8b72 0x108c37e872c8def 0x12742b680b30a16 0x1e044da8a4b1662) (w 0x275c24e4b118c7e 0x2d6c1f049d79662 0x1c2427c8b5987c6 0x1bec38889d70e36)) (q (w 0x2c442c4869f06b2 0x275e1d2883b108e 0x12844998c0116b1 0xe942b88a07093a) (w 0xdcc2a1894b1096 0x160c61a87610706 0x21241fb881f1076 0x143c3cb8c329623))))) (q (q (q (q (w 0x281a3cbc495107a 0x1e5c42583a5184e 0x28144da8a4b1622 0x180c42087231092) (w 0x20ec1fb895309f6 0x213c42883db103e 0x16ea0dac1b500ee 0x6d435f479784b2)) (q (w 0x164442041b59082 0x108c1ab8b588b23 0xc33887110df6 0x127401f80170166) (w 0x26d41f083e30942 0xd5e27d8723140a 0x6d235fc50f0af1 0x2a5c1c0471189ea))) (q (q (w 0x1bec5ac83a51096 0x16ac2a1854b0d3e 0x212441d88470b06 0xe845e38932940f) (w 0x2d641ff850f0af2 0xfdc4288849140e 0x211c34f86fb109a 0xa1c2f643ff9076)) (q (w 0x15144a785ed8c4a 0xe0c1ac876b07fe 0x2524385867f0236 0x21343c9897f0f2a) (w 0x21441ed883b108e 0x12ac256849509e2 0x1dc42781b5095e 0x10942e943ff8e22)))) (q (q (q (w 0x113c1b384450df7 0xe942b685050932 0x20f42c186f71096 0x113e257885309ae) (w 0x29e41b981c10a7d 0x17d431183670aae 0x194c5d983210bba 0x20f45aa8ab5089e)) (q (w 0x135c25887df0952 0x213c42884af10a6 0x6d41ff871100ee 0x135e2fa86fa889f) (w 0x44a2f6c5ed0c3d 0xb0c3df847d006a 0x11f6159883916e6 0x17b429184f707c1))) (q (q (w 0xd9c1c183590ed6 0x14441d2856d09ae 0x160c2cb859d1096 0x213c41d8847107a) (w 0x12bc42984ab095a 0x2d5455a87931292 0xd66424897f0e16 0x68408d847d0f41)) (q (w 0x188c41c84f110a2 0x194c5d983210bba 0xf6c1ff844f06b2 0x1f7c254849510a2) (w 0x6d425788530962 0x1de420871100ee 0x14fa1acc55d1295 0x21241b981c10aba)))))) (q (q (q (q (q (w 0x1254278811a87ff 0x210441a83ff095e 0x6d403b86030c0a 0x15e203bc85107b6) (w 0xeb208dc5990762 0x6d61f283e10086 0x15b203bc0770e61 0x1d0a1d6c3c5077e)) (q (w 0x13c05043c58cf6 0x113e5a787fc87ff 0x1afc1c083610b45 0x148e2ee85d488fb) (w 0x15762a083930a75 0x2ea22f6c31d05f1 0x1bde28786bf0792 0xbe21acc37306b1))) (q (q (w 0x1c460ff86fb8276 0x10ba3b5c5a90c41 0xbda4a7c3b90016 0x179c6074a07976a) (w 0x19143218a798bd2 0x2c462c685aa952f 0x15545e143f187e2 0x17743114b4f86c2)) (q (w 0x2dce13882aa96b7 0x342291c5050a45 0x2de0898115016e 0x294203bc07707d5) (w 0xf4c2d143eb8462 0x7d25d8c579175b 0x1c142d74bb38d4e 0x2ed6199829e8e0b)))) (q (q (q (w 0x16da5e1c4630c65 0x11cc1b34bfd83aa 0x3006420847388f6 0x28ba60ec5590a71) (w 0xe445c84a2f8ab2 0x12141b34c1f8a72 0xb5c1a04c21891a 0x110c1e78934984b)) (q (w 0x309e16b833c926b 0x1f7c3df88390642 0x30ae0c2818b0322 0x18d261ac59b06cd) (w 0x2b341a14c3785ae 0xec45994acd8ca6 0xbe4061827a9667 0xe645724c3985ea))) (q (q (w 0x150c29c4ae586c6 0x30f616c86349877 0x18d42ee8bf517f9 0x2fd642985530eb2) (w 0x20d25fec3a11809 0x1e044a88609059e 0x12bc2a9863517ea 0x213c398884510a6)) (q (w 0x14dc2304bf580ee 0x18d431982af087e 0x18ca21fc2d101da 0x1efc168843f0bfa) (w 0x1c5c30488350316 0x1ff45fa884d07ee 0x2114429884109d6 0x10fe03b884f0e62))))) (q (q (q (q (w 0x1c5c1fb8b3b1099 0x1ff421f88490c0e 0x213c03b884109d6 0x10fe422873110a6) (w 0x1ff229bc2d91745 0x10fc42084eb1856 0x18d221fc077108a 0x165c2b085b703aa)) (q (w 0x2cee0198112909f 0x15ea29bc2d50a6d 0x2cf421f4bf58a0a 0x30165258b2a887f) (w 0xb445d1c2cb1745 0x2fca61fc8351857 0x1e5c5ba4bf3883a 0x1efc2758b708f2f))) (q (q (w 0x10fc4208b7188fe 0x5f25bac84500ee 0x310e0698c41822e 0x1e4a29cc4550a71) (w 0x2ae45ba4c458ed2 0x210221fc077087e 0x2ae61cd86bd08a2 0xe4460f84530d79)) (q (w 0x114e41e894b0a1e 0x210423d84510d79 0x16c223dc43f00ee 0x1c2433f83e3012e) (w 0x2ea438d83cd078e 0xe0461983f70742 0x154c2ac884d08fa 0x12541ed883d0a1e)))) (q (q (q (w 0x25e2a18853095e 0x11f622d85650d79 0xe4e35e839308c1 0xe4c41b8aff17d5) (w 0x128420d81170256 0xb441a04b75893a 0x62c0c887bf1072 0x1c6c33f85b10462)) (q (w 0x150c27587fd16ea 0xb2c5a14b7587ee 0x1ff41c985d1055a 0xe842bc84eb08fa) (w 0x1584426439396ea 0x168a1c9c39308fb 0xe4c1c083610abe 0x182c41a8853095e))) (q (q (w 0x10fc23d80971092 0x1e0a04bc84100ee 0x182c42483938a1e 0x25c31a8c2b106a) (w 0x1cc423d843f00ee 0x11fc5d14097908a 0x21243058841106a 0xf6c55c84530c62)) (q (w 0x17c44228ae90be2 0x25e03b843f012e 0x21241ab85531699 0x1d821edc81f1076) (w 0x174a229c3f70b0a 0x11ee28f851108a2 0x10fc2df883d07b6 0x118c2578627074a))))))) (q (q (q (q (q (q (w 0xf6e42080771096 0xfe442687970f41 0x20ec1ab83ed07ee 0xd5e21f85bf103e) (w 0x13ec2908c050e45 0x15ca290c3f708a6 0x1284321852b05c6 0x26d452589df07c2)) (q (w 0x13ec3918725140a 0x16ea392c4af074a 0x1c941f683f90de2 0x2c4c2e988370bba) (w 0x182c41a843f08a2 0x1efc1ab8521109a 0x118c257807708fe 0xd5c28f8511074a))) (q (q (w 0x1dc41e847f0f7e 0x12bc231884b074a 0x2114429884107b6 0x156c42443db812e) (w 0x11ee41e847a8a23 0x12c432881f10fbd 0x11ec28883570952 0x212c1d2847f0f7e)) (q (w 0x10fc03b85f108c6 0x25c42283db1082 0x28144da8c2283e3 0xfdc2c285ab0eae) (w 0x1dc23e84af074a 0x1efa1edc5431096 0xe9403b835705b2 0xd5e42984af1096)))) (q (q (q (w 0x16fc236846713ad 0x151a233c4af087e 0xd5c23387bf05ae 0xf6c31785dd0c6a) (w 0xd5e03b884b10a6 0x18d41ab860b187d 0x210442983db00ee 0xf6e2f88ae886af)) (q (w 0x7c41ab8077087e 0x25e3988097108a 0x1da0f8c27105ed 0xd5e420884516e2) (w 0x3052233c4e31085 0x1644426446d87ee 0x25c42284af12a6 0x1dc1ab8ae888f7))) (q (q (w 0xcbc1a1883888fb 0xbf41fb85b10462 0x106c2e58c2e8a23 0x1c5c3fe45218d7a) (w 0x2cc56484eb07e6 0xe9458c8b310866 0xd9c1dd85211096 0x160c288884d0abe)) (q (w 0x17cc314863f0c86 0x211c41e847d0bba 0x1dc21f85bf1076 0x1d5c4208845095e) (w 0x25fc38e89510f02 0x214c23d8543012e 0x25c29b8634812f 0x119c422807706ae))))) (q (q (q (q (w 0xd5c1ed40979082 0x1de03b8097087e 0x25e2e98bd50ba9 0x28ba1abc0ad0ced) (w 0x1a8433a443f8a1e 0x1da23dc50d08cf 0x16641b34077967a 0x14462ce8c2088fb)) (q (w 0x190a290c5f715d1 0x8fc33d45378bbe 0x1c043b685ea847f 0x16461e487788a8f) (w 0x25fc2f5c71d0941 0x1bc6159829e8d7b 0x1c5e14484390a8d 0x1c9621285f30ba5))) (q (q (w 0x1c5e32287170c7d 0x123e1b08365091d 0xbea398c5571651 0x2c540ba476184ea) (w 0x2b8a3b6c12b0942 0x19cc5d947798792 0x1dc5a0883e8f2f 0x1e862ee85c680ef)) (q (w 0x30723dfc55b1879 0x265417b47df86e2 0x20d64dc82ea903f 0x16ea41bc25d0555) (w 0x20fe2b0883b84aa 0x20e2423c59d1801 0x198c428866b107e 0x2ca241fc667109a)))) (q (q (q (w 0x20e441e8561108e 0x213433188510cd6 0x20f632e88530cce 0x18dc423c6490675) (w 0x158459485b305aa 0x19ac41c883f107a 0x199c426866310a2 0x20f6422865d10a6)) (q (w 0xbaa41fc70b0e95 0xb5431a48498d06 0x193431385b49097 0x2cf441e484d8b3a) (w 0x11142fe407780ee 0x127a428c631107b 0x150c2d848538242 0x275e4f086209373))) (q (q (w 0x30601380c10021 0x21ba517c1e3043d 0x9c0084ab98586 0x2c56287858095c7) (w 0x8aa59ecbb90f31 0x49c33c4b4183c6 0x8cc33a4b438246 0x4940948676969b)) (q (w 0x1324262836696e3 0x287e2058a1e96eb 0x25425d1c2330355 0x62c3ff4bb38c0e) (w 0x2c9c3ff4bd589d6 0x30062828c3a97d7 0x301643084e310bd 0x3056222843b0ba5)))))) (q (q (q (q (q (w 0x1ffa60ec0850459 0x6143f04c238322 0x30be128822a9857 0x3052619c19f0f81) (w 0x139442e4c3b8a1e 0x30fe0c587c0987b 0x14ea623c205045d 0xf2c1dc4c49837a)) (q (w 0x2dfa625c5810af6 0x9d417b4c4d84a6 0x59405c8168989f 0x314e0ef80a898a3) (w 0xd9a62ac5a30d7d 0x143c61d8c1f0736 0x316630c863e98af 0x8a262dcbd11655))) (q (q (w 0x30c17a4c5d837a 0xf4c56c4c5f85f2 0x2c605881e698c3 0x318e3f68183101d) (w 0xaec4f0847f0f9d 0x319e17e82ea98cb 0x87a634c2650b89 0x7b44bd4c6b8d6e)) (q (w 0x2cac482497b95ae 0x31be05f801098db 0x297a638c2770bb5 0x71c1574c738412) (w 0x31de633833e98eb 0x23f263cc1ed0439 0x32c0874c7b83da 0x3196632886298fb)))) (q (q (q (w 0x21f20cdc19b0f5d 0x14142b94c7f98f6 0x2a5654a82e89903 0xb9a641c37b0a81) (w 0x8042c04c858daa 0x1d1e3a38570990f 0x194a644c19f0f91 0x6cc52f4c6798ce)) (q (w 0x8f611e87a48367 0x16b2573c1e315cd 0x150c2ee8bd997b2 0x872645c6350c66) (w 0x99414f4c8d8d6e 0xd2c28b8a5e991f 0x324610a82e68697 0x88a649c64b0bf9))) (q (q (w 0x942a04c95990a 0x150c2d64c978046 0x3cc07789a49933 0x32760f58a5e9937) (w 0x20da54dc1e31535 0x8741738837835a 0x31ba64fc6b70d06 0x328615782ab01e6)) (q (w 0x23ea3bac7750c81 0xc1c1734ca38362 0x290c23e4ca584be 0x15fc177827688fb) (w 0x166c326864f0792 0xbbc25286508aff 0x25c13b84a70b02 0x31c2bf835108e6))))) (q (q (q (q (w 0x30542f885d50ba6 0x1602252c5f115d2 0x25a1e5c57b0796 0x174c1d8857f88a2) (w 0x8ec5264ca7982a 0x1e7a526c8930cd2 0x1ea2654c06f00f6 0x32ae654880900d6)) (q (w 0x139c05488e1149a 0xf5c1c0809709ca 0x150c2bc84510b06 0x174c1a88c1506ce) (w 0xe061cd81d903be 0x232440481911121 0xcec6538380949b 0x18b40f181fb05de))) (q (q (w 0x7641a88c1506ce 0x174c063839b04ee 0x328c43143818baa 0x200c0c787a68c5b) (w 0xe041e54ca3912e 0x174c1a8839b06ce 0xb642484381982a 0x129c6034ca786c2)) (q (w 0x129421484db194e 0x174c1c08631182a 0xe0660a85d30afe 0x13942bc83d10829) (w 0x11442808097094e 0xe041cb8c150ba6 0x290c0ea86308703 0x25c08d83670aca)))) (q (q (q (w 0xd4460a838108a2 0x264c651411b8ba6 0x19a449243818152 0x46e08d8ae8882b) (w 0x2242214c3f707c5 0x16ac2d683f70476 0x15fe0cc87dc894f 0x15ea5a2c6671689)) (q (w 0x195a653c3cb0b46 0x32b61828ac19582 0x32be448807b1005 0xe842c187051265) (w 0xfdc33385810af6 0x1ed412688a08e0b 0x8a40278c0a9963 0xbe462f8c0b8456))) (q (q (w 0x32d60d0880e9967 0x193c65bc4490bf5 0x1dd43104cb98ca6 0x17545e085fe8eeb) (w 0x32f627588929977 0x14ea65fc55d06f9 0x73c1144cc18a1e 0xda42a04cc383aa)) (q (w 0x175c21e842e998b 0x17ea663c4eb0ca2 0x13ac4d24ac7958e 0x17e656385f89993) (w 0x10061fc8401119d 0x2b1e25784b10ff1 0x1f8a665c40d0b75 0x16da666c87d0962)))))))) (q (q (q (q (q (q (q (w 0x1cbc2854ccf8b2e 0xf82669c67b19a3 0xe941f143e1874a 0x335e0e282b099ab) (w 0x2b1c3f584bb11ed 0x336e2f8864e99b3 0xc40898a6d0215 0x91c1a04a6d81ca)) (q (w 0xf4c2cf4cdd85a6 0x33862a1853a99bf 0x2aba671c1cd045d 0x37c0be4aaf83f2) (w 0x91c19f413f827e 0x339e18d833899cb 0x1602674c1fb1895 0x17745ee4ceb83f6))) (q (q (w 0x2afe1cd8abe97bb 0x3382522ccd91489 0xb541a04ce18a0a 0x193c66f865099db) (w 0x33c60fd8a5299df 0x44679c1bb1839 0x4267ac80703f2 0x8ac0428cf780fe)) (q (w 0x89a67ac80719ea 0x33e612481bb010a 0x1026204840f06cd 0x33ee01080270459) (w 0xabc1558cfd98de 0x131c25f84d299ff 0x3406224841f079e 0x27b2681c1d30c61)))) (q (q (q (w 0x341668185fd088a 0x812683c365082d 0x330c684c22d00a2 0x16b2685c1d5039e) (w 0x144a686c23b0a8a 0xc7419d4d0f8b9a 0xd6c2068b4e9a23 0x7342dd4b4f86c6)) (q (w 0x73c0e683429a27 0x193c68086528687 0x34562a985b69a03 0x345e3de819f1005) (w 0x16ec32381d50c6d 0x282424385610b6a 0x169431c8807098e 0x34660cf87bc9413))) (q (q (w 0x346e16a82d91a2d 0x282440785610c6a 0x282468d880e9a3b 0x95c12a8aa69a37) (w 0x346c31886470b7a 0x15844038d1d126a 0x3442504ca09101e 0x11cc4054aa785aa)) (q (w 0x201c3268d1b8b3a 0x347e4038d1a9a3b 0x194c690c31f0afd 0x31142e24d1f9a3e) (w 0x347e5048d1e988b 0x347c40182551a21 0x347e5048d1d0c56 0x101e24484071099))))) (q (q (q (q (w 0x28244038d1f101e 0x332c0cf880e9a3f 0xb640ea88030f7a 0x2ba431a85f705aa) (w 0x347e40385611a3e 0x204c1328a331889 0x73c167853b0ffe 0x201c42786350a2a)) (q (w 0x17c440c85dd0ac2 0x1ffa691cd1f1002 0x34963048635059e 0x2ca412a82d5108d) (w 0x3494691866b1006 0x2ba42b085f11032 0x7542908cca908f 0x203c31a8561100e))) (q (q (w 0x15ba423c561108e 0x348e0f68b55156a 0x1ff44018a330cd6 0x9544098a3f101e) (w 0x11cc24485830496 0x16d42dd8d130a76 0x34742f88515109a 0x2004403899d102a)) (q (w 0x1bbc2068cb4909b 0x16cc3cf8803100e 0x16ce426825704aa 0x201c2d98d1b0b6d) (w 0x1bbe0ce87bc8b67 0x15844238d1f0b65 0x29f43de45b39412 0x17662ec8818908f)))) (q (q (q (w 0xd9a426c3a50941 0x154c4094a098822 0x196c2c2875e94fb 0x344e0f6856e8ebf) (w 0x252a68dc4af1019 0x203a68ec39b0722 0xafc49987bd08f2 0x279c3ca86230e12)) (q (w 0xecc39082730ffe 0x19842cd86bf0742 0x30ec231881b16ae 0x143c2ed85d30bba) (w 0x9dc0058c869877 0x14ea68fc1c1037a 0xbf40b34d258ab6 0x347c29d4d278fba))) (q (q (w 0x160462a8b770aae 0x202a62ac50f100e 0x29fc310437986f2 0x254461d87730222) (w 0x20241b484950772 0x143c2e985dd06f2 0x203253fc81b0cc2 0xdf440b8a7f09c6)) (q (w 0x150c2ab81dd03be 0x8040de853b0aba 0x279c02c83790a1e 0x9cc05d80bf0ffe) (w 0x202a53fc007018e 0x29fc3908c3b86f6 0x30ec4ca4a7f80b2 0x29fe02c880714fe)))))) (q (q (q (q (q (w 0x30ee1be8007085d 0x347e1bd842b0e41 0xec61b383b11875 0xddc5d4842d0e41) (w 0x2f0468f83b106c2 0x15dc02c8a7f0bb6 0xec61bc850f100e 0x253c21683b70e41)) (q (w 0x15c17c82768aef 0x8ec382494f8016 0x136c19d880f1006 0x6f43fe894f0772) (w 0x205c0e781cd0382 0x176c5ab85970c92 0xddc2ae85770ba6 0x20241b4836306e6))) (q (q (w 0xec41e5857b06f2 0x138c1be43778a1e 0x2db43904705800e 0x109c2e985f50e0a) (w 0xd9c2bd8379076e 0x201c1d883cb06ee 0x12dc69344278a1e 0x25443c0863f0c82)) (q (w 0x155c29d81c113ce 0x177422686590b46 0x109426b85d3103a 0x14026805706fa) (w 0x2c2c213880d0772 0xf2c2c1837706ce 0x143c40383b10af6 0x315202bc81b06f2)))) (q (q (q (w 0x143c1b28bc109ae 0x14ec0ee82ae86ef 0x17fc2ea82770382 0xd9c2cd8b5708ba) (w 0x2c0ff837d06ee 0x1afc1bc8807000a 0xec628780570b02 0x347c1bb8c3516ad)) (q (w 0x1afc287880706f6 0x15e1d8880b00ae 0x87465582310145 0x16ec40b43778446) (w 0x1e7c65483e507f6 0xdcc40540a38146 0x1e0a02bc0570763 0x15c28784278722))) (q (q (w 0x11742ad8b9088bb 0xde428788071a3e 0x2ddc100445d80ae 0x156c29d802b037a) (w 0xf2c02b850f100e 0x15c2f9880706ce 0x11741d8850f0bb6 0x174c68f880a8763)) (q (w 0x12921d8c50f0762 0x15a22ec50f170e 0xd9a382c50f170e 0x9dc5bb83cb084e) (w 0x1428788070be6 0x1c1402b83b10016 0x15c28787050236 0x28c4d88376884f))))) (q (q (q (q (w 0x291c3fe81cd03a2 0x20240f181fd0096 0xdcc2bb40a3835a 0x201c2c083cb06ce) (w 0x176c1d8800506f2 0xdde28784271782 0x2a341bc83690145 0x156c29d80590d7e)) (q (w 0x15c22e83b106ee 0x290c3c140a38a1e 0x734051859906ce 0x16435f855b0a76) (w 0xec42138bc106ee 0x15e287880700ae 0x28e2cc855506cd 0x143c02b8b931295))) (q (q (w 0x2414331892a80af 0x270444b43779432 0x25743ca4379960e 0x48435e43b18a0e) (w 0x11761658634884f 0x15de46c846f0f95 0xd0235ec46f0f79 0x253e1238705858e)) (q (w 0x25762e780c704f9 0x247a2bbc57711c9 0x1d5c2d549c1874a 0x1d963b286409433) (w 0x9f2523c0510451 0x29fe15782ab017e 0x2c1e01880eb0225 0x8b24cdc1fd1335)))) (q (q (q (w 0x2e6c40a4a47948e 0xfe44c8821f07c6 0x1ff43cf88091956 0x279c3058a7c8ffb) (w 0x15c40c4a7d8ffe 0x180c3008b6d9026 0x18c4222847c970f 0x8b2222c63514a6)) (q (w 0x294a23ec1d903a6 0x22c51c4b938ac2 0x2e6e0de86e28117 0xbdc17c81f918dd) (w 0x30d616b8b609753 0x264e4c98cb50f3d 0x2d54311832d17e1 0x2aec2d74bf1895e))) (q (q (w 0x25444a987570952 0x39442d4c3b87ee 0xd4c28a4c5581be 0x3061a880c08a2b) (w 0x326a637c4491925 0x264c6514c9381ea 0x16461a785909937 0x31523bcc3510ef1)) (q (w 0x17d425e4c5581ce 0x2b5e32d8ad6897b 0x2b4a29bc6590a6d 0x3dc66b4ad38cb6) (w 0x11d623a8ba69947 0xd2a5d3c32918c9 0x1984686434b8352 0x2b261a48ac898cb))))))) (q (q (q (q (q (q (w 0x11b22a3c51d0a8d 0x5ac1c0446d8cce 0x259e33089668703 0x2e3258bc659162d) (w 0x199c4a94b8d8cb6 0x303e28d8c0e92a7 0x129a53cc51b14f1 0x68c0d944a78cce)) (q (w 0x2ebe28c8bae8367 0x322a4aac60512a9 0x140494c8b8cb6 0x1641dc40918122) (w 0x11d2049c5790af6 0x196c1f84475899a 0x29b60038a6c87e3 0xec2654c65f1959))) (q (q (w 0x139c66343b18c0e 0x255632c8954995b 0x30ea4bdc65b12f5 0xc742ff4c3b8cce) (w 0x331e2a2852c996b 0x252c2878b6f06f9 0x335e283852e96df 0x343646a83f90f71)) (q (w 0xee2684cd090451 0x6743e24d1f878e 0x34a602a8c0a9a4f 0x25a695c4e111b1) (w 0x1641004d2d9616 0x34be2bd857900b3 0x16650180590d7d 0x421e2c3c50a9d)))) (q (q (q (w 0x2322650cca1038a 0x1502698c7af07f6 0x246644cbf997e 0x34ce1d284a29993) (w 0x239a69ac19d1a55 0x32fa69bc8e30bbe 0x15ca69cc51509da 0x2f40a14d3b874a)) (q (w 0x34fe05e82f69a7b 0x32ea6a0c0ed0559 0x1d6c3104d4384e2 0x351634e86de8eb7) (w 0xb546a3c2470675 0x352e2a286209a93 0x301a6a6c1fb1965 0x301e1a9834f06ba))) (q (q (w 0x1e7c0cc8b4b1005 0x29bc56b4d4f832e 0xc6c19f4a6f95a6 0x354e13882f49aa3) (w 0x9c45b980270559 0x64e0c987dc9aab 0x355e371837b0a7d 0x35660118021055d)) (q (w 0x356e1cc83970c69 0x17f26aec48b01f5 0x7641144d5f84e2 0x358e07882ac9ac3) (w 0x32fa6b2c1c1055d 0x117c2a04d678382 0x19645b185369ad3 0x2f765ee86429ad7))))) (q (q (q (q (w 0x1c743c08d6d893e 0x19026b7c97f12a2 0x214422e4be797ce 0x35c63008d6a88bb) (w 0x6546a782d30f79 0x353e407831b0fba 0x20525fbc95117ed 0x20f431a4d7380ae)) (q (w 0xb542ad8d758c62 0x35e616a86309aef 0x17126bdc2650541 0x182418282650eca) (w 0x13741be47658cbe 0x277c54b4d7d89be 0xcda6bfc65916aa 0x6e415749d193a2))) (q (q (w 0x13a44634d81859a 0x6c442e4d8389c6 0x1d1c4c74d859196 0x1d9c10e474783da) (w 0x17c431847678b8a 0x2ab60f68aac9b0f 0x362646483a511d1 0x33b26c5c40b06cd)) (q (w 0x157c3c64d8d84aa 0x344c55b829e9b1f 0x99430485070362 0x364618e82f4956f) (w 0x15441e084370e81 0x15cc2e485c50712 0x7b455b852f0a66 0x1b2c555895b0a0e)))) (q (q (q (w 0x99414f86c714d2 0x8a23a0c60b0362 0x244a55bc1ad03c6 0x35c3e54d938c16) (w 0xa844ff82ec9b2b 0x58c02480609b2f 0x814115406182d2 0x1f726ccc0050046)) (q (w 0x217a6cdc1210256 0x35c3e84d959b2a 0x335442e4d9d8362 0x62c3d74cd590d2) (w 0x6c46474d9f830e 0x323c30d852e9b43 0x29a433e87350b8a 0x6c410e86af0d62))) (q (q (w 0x23b40f682650a0e 0x23cc43d886111ea 0xf8a6d1c98d11de 0x195a4d8c21f1362) (w 0x6c448a4c8d991a 0x63c40a4da590de 0x10142dd4da78f62 0x36ae32d87949b53)) (q (w 0x88410e804118e5 0x19f4604829e8083 0x326a639c2fd0f26 0x6243e74dad810a) (w 0xa926d8c80f1b5f 0x7d26d9c0ad04c6 0x36d617382e9008a 0x36de28e82870355)))))) (q (q (q (q (q (w 0x36e607180eb0021 0x2362425c55b1095 0x138c46c4dbb89d6 0x203a6dfc8e91b7b) (w 0x14946474dc19b76 0x195c3b986cf0c42 0x13043284dc392a2 0x371647388d70fd2)) (q (w 0x2f0a6e3c60911c5 0x6c44874bc38bba 0x3726110898f10d2 0x26ce3cc865f1365) (w 0x344a59ec65f1679 0x22ac2414dcb8b0a 0x11e623c87e90992 0x373605281d70141))) (q (q (w 0x2d5a6e7c24d067d 0x37461a9835106be 0x30ba6e9c2710bad 0x20d42504dd5810e) (w 0x3766072817c9baf 0x83c2ef85e908f5 0x277c27a86430c8a 0xc3c5e2447b96aa)) (q (w 0x2c461fe8b10978b 0x254225cc4b9175d 0x13dc5694ddb947e 0x1d5c56b8781060a) (w 0x190c25788d69bbb 0x3786642821c9bbf 0x334a6f1c5bf14fd 0x1cba669c5df0bd2)))) (q (q (q (w 0x82c4974de5847e 0x82e2d885ad07fa 0xff63d5818f1015 0x19ea497cc5909f5) (w 0xedc4d24c598572 0x7a42f38bca876f 0xeb432089990b5a 0x292c4ef867f0ade)) (q (w 0x26cc37286e70dd2 0x7a62c283050f32 0x2f621d6c1391349 0xd9a309c6170c26) (w 0x6c429746178aba 0x26ce27288d68dd3 0x2f2e4718d3718d1 0x23725ecc4e51189))) (q (q (w 0x31a63058dc70a1e 0x2624300850f11c5 0x184c0f44de791ca 0x14ba0f4c3050b0a) (w 0xe9446b46138e6e 0x37a609584208e6f 0x235a383c5830e0d 0xf0c2d54deb8256)) (q (w 0x8fc53c8a9716d2 0x18942f485e7070e 0x277c4a48cc70c42 0x2d543c9867f12b6) (w 0xe1e2a283051b56 0x28e2663c1fd0455 0x325c65f4a3980fe 0x2a8e5518420992f))))) (q (q (q (q (w 0x6c446e850f168d 0x49c3364b47835a 0x37be0c888929bdb 0x18ca6f8c5530c61) (w 0x11e40874df38916 0x23626fac14b02c2 0x6f46924df78322 0x125a6fdc50f1bf3)) (q (w 0x6243e544978d36 0x195c09588489bfb 0x197c6ffc4db11ae 0x380e0f18e01860a) (w 0x23640f18e011125 0x2372700c80b1bde 0x38164c5860b1bf6 0x381e46f885f1c02))) (q (q (w 0x381c6e38e031015 0x224c42f8def11b2 0x285c5294def9016 0x381e28f8e0391c2) (w 0x14fa424c8490cad 0x81411280051afa 0x238450b8e07169e 0x136c46b42258a3e)) (q (w 0x1a0c1758b4f8256 0x8942c2856f0e9a 0x38044c5819111b2 0x18e42ea85050dc6) (w 0x78c4058893060a 0x89643c8def0ad2 0x35f6470824b1c0d 0x1902700ce0110f1)))) (q (q (w 0x37943cc4e0996c6 0x32942b782910a16 0x1bac3418a4b05ce 0x1614320878b0f02) (w 0x262c30588dd1afa 0x236c11285dd1c02 0x197c31c885f104e 0x15a40f18893060a)) (q (w 0x8962df88791bde 0x371c449865f0cad 0x994173868310be 0x217c0f1822511c6) (w 0x89643c8893060a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(27,954875284208885897),(32,411077715929231053555777641851216659103750),(43,1094503917570736158),(44,8966180598543021457582),(48,8117486230120816607376),(52,12322888955985366491143),(59,1425454),(69,842269899086880907),(72,927837191354318991),(73,8707921672962785788108),(75,9003105606939157643476),(81,72846525446946367144100034),(88,2170465435547780526151805293518854),(91,7969948304129068834952),(96,116009685147786),(141,9187577560622870315190),(159,842260551761551502),(162,981886983952629915),(163,3023159),(201,711654507393826841),(205,1008885487811174425),(213,1819509228529090594),(217,2089335797133173826439968242941962),(218,827043686533867342118183862342),(219,1324114369164140550),(243,264949393987766175309473398790),(244,11693407059938571657924576191812237569196810436642),(248,1094478076094898330),(249,10994520702001000833034),(250,10994736874783114616842),(251,10994736881380184383498),(261,61151870920151990288516444850930188331),(274,4340911080378309085410312355823741),(286,6862837375892594237487),(287,123616834470152191827386402),(309,34458075451054643992690706),(310,11289920815357093109778),(417,12953551015),(421,3652689537965578338310),(427,122406174359336165880971270),(428,1094503917571203273),(439,1468229558448218118),(443,138555109933185),(444,138553499058305),(446,963883583378350214),(447,1035941177416278150),(448,67707520608741791831752735),(451,95792390635015417892169314771057389986734755555975202),(457,1121529913650503896),(469,12175256455500821782538),(470,7896048723000072159366),(472,4722884455657577693222),(475,8670956120623251865734),(476,981897982156300426),(482,297137347494842340577020051490),(485,129207784546474),(493,139104933011672),(496,12322906976431257542726),(501,132506721296433),(504,13577366650333038239821),(510,117658348552289),(511,7674543672329405292680),(512,1080977166776803345),(513,72846340956976084891861126),(515,76473745654665222677012674),(516,1013426478418247825),(518,1085491219483205826),(522,1135039056150757441),(527,1139532215182966941),(528,1522266157712302098),(529,1522279351851835410),(531,38689980073650727508467741),(532,12322934001327489499150),(535,981902380739747986),(543,9187573052624927908041),(546,623997044324500793411344203952),(551,783713207050838062),(553,309519165923820841466545766479),(558,76171514204269011489194167),(563,1598832846787936290),(566,111225787599529900205940815),(569,1121515618656944322),(570,9335146994218279608473),(572,1013431426757107740),(573,1427417853996387373343616258416527281502953506),(574,15637799054),(577,1013429226861772953),(580,1121520016837673154),(583,1117015867454570701),(587,277331515939669825596508438562),(588,1085494518957662409),(594,9335174031210683580598),(595,911186135677808726171221499951),(604,170161290163813531935665755039884986646562),(606,1139544312226996437),(607,1139532216458084546),(609,1139544312227045589),(611,1139534415615557826),(618,1135030266232520860),(619,1139544311555875029),(644,194620672491619),(645,194621209362531),(646,194621209395299),(648,76473745654671819545264281),(649,16242229475),(650,16242262243),(656,139104932790485),(657,133602609111139),(667,14020088512500852293692),(668,1044962122311344343),(670,1044962122311188519),(675,297140974714950986839901093940),(676,127008761372883),(678,9335115460773275992221),(679,1621361843598311496),(680,1621361844068098120),(686,127008761258150),(699,1117015867252736089),(703,711654509541597214),(712,121510599155912),(713,2515288693821595292415957181939756),(714,13429788193594314162220),(729,1139547611096924190),(748,73752813870667485261217822),(757,1932094823784333338),(758,1139516821147566234),(759,13724936103172250435636),(764,1117027414004564156),(777,4722897964807192592422),(779,8523413692131522920614),(785,4722911483303528431672),(790,8486511180284925698087),(811,28992077942),(822,14351864145614343323654),(823,1360184397399408678),(824,14499438098204019736582),(825,14647012050793696149510),(826,1747451634491162658),(827,14942159955973048975366),(828,15089733908562725388294),(829,1842027226665943074),(830,3449143),(831,3481969),(832,3514655),(833,3547451),(834,2596457948433337581060219975884860),(835,3186967),(837,3318039),(842,1121530462063755417),(843,19261292662),(844,1769969632628015138),(845,1787984031137497122),(846,1805998429646979106),(847,14499591248083033849922),(848,3187043),(849,846779546028261515),(853,3350827),(854,3383599),(857,20335034486),(859,3547439),(862,5829855740962542395422),(863,1094504467595583690),(864,11437526296992653131814),(865,11326598117525976858630),(866,1414228693312036890),(868,2548015),(871,3547447),(873,1085497266327126161),(874,2580783),(878,14020592919508079575100),(881,15705358563),(884,108203214755541699262865455),(885,3547457),(886,4722897938415691907094),(887,711652310518054929),(888,11437814556505862979622),(889,3318087),(890,3318091),(891,601710194387062244390360170690),(892,972895731105456151),(893,846779545692643467),(894,3318099),(896,14942313105852063088706),(898,12953510064),(899,1094503917570334763),(900,3481935),(901,3514703),(903,3187027),(904,1058449279075721355),(905,124804368777350),(907,4237315833064303522959802078134545244209348674),(908,130307833077937),(910,3514715),(912,711649014735487006),(914,1121529913046393045),(915,128106058186928),(916,21140340854),(917,1035908187906162790),(920,132506990731457),(922,3449191),(923,981902373692235851),(927,139101174366365),(928,163354646046384696539016463816118745096239),(930,3023211),(931,32644945066125572801159182),(932,32342381650910976496230442),(935,132504104698001),(938,1089951383434608754),(940,1121530463808970968),(941,2596448046424512708514573523222584),(942,24764219510),(943,4612217505313006092368),(944,1094477525197996179),(946,309520072913351472564232740919),(947,2393611570080244419214960895541286),(948,3449203),(949,7626502960197445134178155145658417),(950,27808651491856696255627278),(952,1080944184179867760),(954,2596457950851595156754838317400120),(955,1008893184392568857),(956,121510196502728),(957,4722911483302723125304),(958,1116972981198831736),(959,1053922586415644778),(961,136904701657304),(962,7674534665130284777607),(966,9335151509363584729282),(967,1121528814205984976),(968,4722929497701501075516),(969,28186771574),(970,28455207030),(971,2150098839976533167854894153023494),(972,11806479192865622130736),(976,13651694061332678197298),(991,136904701575321),(1007,1121523315976560841),(1022,454667425350373421740721181635997675683870),(1039,73449401725068866288173190),(1050,1562782060006162458),(1051,101167351095335),(1053,132506722107585),(1054,138554908754137),(1055,2974031),(1059,711654513232846878),(1060,4722897940614983532570),(1061,136904701575361),(1062,12765628834750780792858),(1063,1139547611097555160),(1064,9298280542513307263160),(1065,12765561280206010277917),(1069,819735405792378934),(1118,309521584218222466937884713040),(1174,8264925050529462878257),(1175,63145469524914422804438884659992690768),(1176,13208413754460270772294),(1177,12322934001327489499206),(1178,121510599205058),(1179,13208413749512468447302),(1180,1080950779504500801),(1181,1080987066475348033),(1182,1035914782559707201),(1183,1400645875545718798),(1184,2941231),(1185,9150621011627119288416),(1186,1116979577060335681),(1187,6420237140058287759494),(1188,3449209),(1189,1094503917638443206),(1190,977399330331181209),(1191,12953510063),(1192,27717009526),(1193,4353940561485835731023),(1194,4612231011162810408985),(1195,3383611),(1196,12765561280205473407007),(1197,3481959),(1198,134704335896755),(1199,100617260687510),(1200,1080947480969617473),(1201,25301090422),(1202,916182623360171380288575553586),(1203,544999334170386520),(1204,972861642218995769),(1205,117658348167233),(1206,117657945514049),(1207,15839617219),(1208,1053929181337624641),(1209,972878686461304982),(1210,3547423),(1211,1058448728514674830),(1212,11142297321521979711530),(1213,309519165923712734181814820878),(1214,8855419025868775497821),(1215,28723642486),(1216,20871905398),(1217,2482463),(1218,101167351095319),(1219,126458199482487),(1220,136354878636151),(1221,136353804632183),(1222,136354878374007),(1223,11142315338119512449038),(1224,747772005199160331514836926478),(1225,123155906691137),(1226,8965991420966902775942),(1227,2842959),(1228,14020088512500382261301),(1229,1062978716488294539),(1230,1139543212648366288),(1231,1121523864993988761),(1232,851266649557827642),(1233,1121530463808848073),(1234,117657543196806),(1235,1400645325454360590),(1236,6973580914923319853086),(1237,3514721),(1238,22482518134),(1239,16174817464),(1240,24181431311148993462222862),(1241,14362992730),(1242,3383643),(1243,2892123),(1244,13577853047339735449648),(1245,3416379),(1246,2580767),(1247,8264992611671437213754),(1248,9298212923638247186507),(1249,3121499),(1250,864771402066083904),(1251,1008886590141939808),(1252,837749804301860922),(1253,247613398103517356856889933858),(1254,15101247566),(1255,3481903),(1256,316932297315487604913977212942),(1257,1117005969500332110),(1258,7896026205551691227270),(1259,511825890460695956644882892534924610175072),(1260,4722897934017108426766),(1261,1950085030084919310),(1262,1117010368218447929),(1263,3416445),(1264,9150593972441799458873),(1265,14315123807345938333762),(1266,1013429225385042039),(1267,1116992773750186014),(1268,1139547611231617208),(1269,9335174031210012147865),(1270,136903694680231),(1271,103366643826827),(1272,139101174456504),(1273,67706745750898610778406958),(1274,1058448728581857446),(1275,1062978718233223343),(1276,1116998272918937664),(1277,1117015865104982112),(1278,1085473625686343855),(1279,2580791),(1280,1139547611231699122),(1281,1094504467595583658),(1282,3383631),(1283,8633923006042299809963),(1284,8892285521561663324305),(1285,3416411),(1286,138555109851265),(1287,1134993976173994014),(1288,136352327803005),(1289,9298280537558256320614),(1290,1139547611231748312),(1291,1121524414682103910),(1292,15200693639618629533776),(1293,1117015863494451230),(1294,136355549806721),(1295,1139543210634641553),(1296,136354475802753),(1297,132506654916783),(1298,1117015865105063990),(1299,136903694753976),(1300,1121520015226888345),(1301,9150666030030670061632),(1302,15503745190),(1303,1360181098931675150),(1304,14832328853),(1305,8929278060856559296542),(1306,8634085096041432768608),(1307,1117019166458519654),(1308,842269899086766219),(1309,132505111232679),(1310,106114617491598),(1311,133055269232743),(1312,842274297670213779),(1313,132505715417264),(1314,1135030266030686301),(1315,96768768655499),(1316,1116996074097524888),(1317,3383659),(1318,1008919579114848334),(1319,3039547),(1320,132506721845357),(1321,1135039612953886896),(1322,1135039612953501872),(1323,117658213949505),(1324,117657408643137),(1325,103366642786347),(1326,2028404386284037923462672724082694),(1327,247607957051759257103510880262),(1328,113647623803040771750133816),(1329,1008885487810895901),(1330,13872496542762679066649),(1331,9298275992726473170974),(1332,3416435),(1333,11142315338119445266446),(1334,828749753080815751),(1335,37783101309053563100954672),(1336,14020628948305098670140),(1337,93696104915636708130045999),(1338,1116976274834137143),(1339,9150422825756194070571),(1340,309521584144435491191459954722),(1341,1008889885857407005),(1342,8892380082307343507486),(1343,1089973376754573478),(1344,11142297321521912561678),(1345,7600923318221502128187),(1346,114852675792886373586575389),(1347,67706118485021866007650355),(1348,129207784136843),(1349,129207784259693),(1350,129207784038539),(1351,1058466323318267982),(1352,1139543212648317098),(1353,13651694061332678328370),(1354,292171985335611996830599266330),(1355,517250467903359839220105896527952827875362),(1356,7084261359569871495198),(1357,1360181105307025455),(1358,1116999922856960055),(1359,1008892084880662553),(1360,711654512695975966),(1361,247615211787444215878787547154),(1362,1008893187614048281),(1363,1139547607875936432),(1364,1400652473420890154),(1365,3481963),(1366,32644945066126123295170586),(1367,102816082411659),(1368,11585073225236054728730),(1369,13355929156954310008879),(1370,3416427),(1371,96768767647783),(1372,9150404751430072582169),(1373,139102986403949),(1374,139102985756733),(1375,977391632407462054),(1376,4722897940614983598122),(1377,1085497268072218825),(1378,117657408643097),(1379,1134992874514653275),(1380,34458075586179676921987090),(1381,1139544860908855483),(1382,7464553198301734487226637532143696),(1383,905332938857906342),(1384,1080959577744744497),(1385,14020088508102268911676),(1386,9150449786876590481433),(1387,13577366650333239574576),(1388,16175169744),(1389,1103501219409182857),(1390,1400645875545751590),(1391,104576031414278396255133725),(1392,100616455241779),(1393,873790147065430154),(1394,9298280542512233455817),(1395,102814672379947),(1396,16712106200),(1397,1058442130840871051),(1398,1914089222441615402),(1399,14161469587),(1400,684627416971264024),(1401,12953518129),(1402,15200693646215699202108),(1403,136355885326525),(1404,1581244),(1405,1094477526070509718),(1406,136905573728361),(1407,8966176068551893532811),(1408,7018550608113320691773827858464842),(1409,1035945565730758695),(1410,981902376980406299),(1411,972895729361297543),(1412,977398780709625990),(1413,133605831188693),(1414,136905573982409),(1415,132506990485680),(1416,111225898334040836526579789),(1417,1094498968359362743),(1418,1094503917571096746),(1419,563016481593032760),(1420,38689980141205272815878223),(1421,4612217496515839148106),(1422,2028466290842674116885172300431366),(1423,127007620407462),(1424,138554371817693),(1425,100617193570454),(1426,113648066524898540779274328),(1427,12215115830),(1428,132506990739649),(1429,13356005721448725102666),(1430,1121528813870252208),(1431,9298244509318241820880),(1432,12765709902292852490266),(1433,1139539913509396685),(1434,1099011914909311159),(1435,114852675792881974466060337),(1436,716157013214765195),(1437,972878684850667665),(1438,4612217478921505407024),(1439,101167352135815),(1440,96768768458795),(1441,123615100291544634567647238),(1442,13577312604388730871887),(1443,73451135930695814234890279),(1444,132506655146167),(1445,12953518225),(1446,117269494144196338226946082),(1447,1013427567862210587),(1448,139101174431901),(1449,127558852821175),(1450,27918336118),(1451,9298276039463033012434),(1452,100957333674368742474727496),(1453,9039481123398356762680),(1454,100616455266454),(1455,12282175623),(1456,106115422945437),(1457,25569525878),(1458,4722929497702038077532),(1459,38690238445175095931183195),(1460,15052993570294320398402),(1461,15827882929327587393616),(1462,1058432781501906974),(1463,73450914556265487358607560),(1464,122407096840658888262115334),(1465,1094477526137757862),(1466,1013431425616593053),(1467,73450914385104509913620614),(1468,837769598262952107),(1469,1121530462130938039),(1470,4722897940064623738906),(1471,12953452697),(1472,12953452601),(1473,15637946544),(1474,127005875183766),(1475,1058432781971808286),(1476,136904768684215),(1477,111225898279994891749154864),(1478,37783212016548400826384464),(1479,1085489020191482032),(1480,70126220951341723301773506),(1481,1135044011470176432),(1482,15503999174),(1483,15637946552),(1484,1139547611231781084),(1485,128658095595687),(1486,235304079270003),(1487,11584965138294637936671),(1488,116560246309013),(1489,122105197422654854925770786),(1490,1121496923670519958),(1491,67707852753721205614714937),(1492,58639839069350577686372486),(1493,4722897940614983598106),(1494,138554573168861),(1495,2454431560583041301546289728946210),(1496,9298240006267967611082),(1497,227057742012519),(1498,93696104744499372198600742),(1499,539798683541831705747122258066),(1500,21542994038),(1501,38690238445173446596493360),(1502,109411771653769707727052827),(1503,139104395854029),(1504,133605831123122),(1505,136901546647641),(1506,15089999657227778498594),(1507,15503999047),(1508,9187573055923462799573),(1509,7505115548278825726668077567270967),(1510,23287824502),(1511,104576695564619044209549341),(1512,134156726853715),(1513,827042477866356197062320144456),(1514,968373981952786457),(1515,282281160218219458583758716934),(1516,14698594382),(1517,127008022913177),(1518,940907878668048017364253040700),(1519,1094501715594895510),(1520,38690238445173446596591676),(1521,1094475876803010707),(1522,76171514199766513923891408),(1523,940907275312159028905834872892),(1524,1139540462862344379),(1525,12214255646),(1526,9187573055923462873301),(1527,12952510513),(1528,2596457950851595156748790131261505),(1529,2332724719933924086383570313297926),(1530,129758144053347),(1531,4722929497702037946428),(1532,12953550905),(1533,12952477745),(1534,129207783759947),(1535,12953551001),(1536,127006881423459),(1537,8117526762517462991001),(1538,12214550582),(1539,138554573152451),(1540,106115489988665),(1541,7158129430352400441490),(1542,2271899778577775247328590166507564),(1543,309519165997517732023196090402),(1544,13577600845760602898512),(1545,12953518141),(1546,133605831155925),(1547,103366643630131),(1548,106115490046105),(1549,12953550897),(1550,792729752825897095),(1551,70126220951343373106135234),(1552,1121515617918664857),(1553,819742000110116918),(1554,136902151110809),(1555,136902151209113),(1556,1643868843061641250),(1557,819740900598399007),(1558,132506990731472),(1559,1085463728873414798),(1560,1085497268340801741),(1561,819738701575233590),(1562,1121502422637977753),(1563,1121523865061171353),(1564,1089974476467519658),(1565,626454483745864868155735269424),(1566,120408737693750),(1567,819738701575143455),(1568,87421241901083),(1569,87420704088087),(1570,4722897971405067665458),(1571,8633913992245169733770),(1572,127558852821167),(1573,8670987648019868237962),(1574,12953264273),(1575,1094478076094660755),(1576,990895282651816076),(1577,1049453074198962316),(1578,716156463526002742),(1579,601709892007970333899510874306),(1580,123617129618052973334986786),(1581,896342341883292443312474710090),(1582,127005405601962),(1583,103366643761299),(1584,132505983910093),(1585,1008893188419354689),(1586,111225640025577860217970735),(1587,94910011955220149545811994),(1588,1058470721364090935),(1589,1950085030084952078),(1590,896344759033901351275193958474),(1591,134706416558269),(1592,8966135548799832473746),(1593,477898052623117770959219998758),(1594,1040432681274695830),(1595,11585424569778663931930),(1596,11142315338119512449062),(1597,8634085085593119088683),(1598,7969822188495894134931),(1599,8634085135073625366571),(1600,1630427866859126826),(1601,1040455773166289031),(1602,1364623676401926186),(1603,8670987639222433071242),(1604,927825092632232001),(1605,616559428347343398083389521968),(1606,4722897934017108459558),(1607,93696104969681552993083430),(1608,94902890714777104454901799),(1609,100615985488010),(1610,18136064235225958058344462),(1611,8523413693231168536719),(1612,13577853047339735679024),(1613,123158188507280),(1614,16616688732437931827067556343541022726),(1615,1072111691360620170398830813226),(1616,58639691477383589835980938),(1617,968374537145409671),(1618,11585118260682304167978),(1619,1135039063265132714),(1620,4612217478921505357866),(1621,927828394320977935),(1622,76473561196211341052076178),(1623,7600923336362504347663),(1624,8929021365024385925136),(1625,7158183480145401471146),(1626,9150688559029829476539),(1627,136355885498589),(1628,1139547061408858300),(1629,1135043461848514738),(1630,12886204480),(1631,8523413693231168536710),(1632,1094503917638443174),(1633,12416573610),(1634,127008760971335),(1635,1058442681200525451),(1636,107213055213706),(1637,8892375602350840627376),(1638,8264979100320718872634),(1639,1139543212648366256),(1640,224308023312483),(1641,309521584144385946649568313378),(1642,827014676003959742973000204302),(1643,108203214805083494590242854),(1644,1135026963334570077),(1645,1139547611231781052),(1646,12953444505),(1647,131957302051037),(1648,127004733939811),(1649,97318524502158),(1650,12953551023),(1651,869297544769175709),(1652,71032730812578761746538634),(1653,1058470170803527855),(1654,16711688368),(1655,1139544862251368636),(1656,76171219011303095710113963),(1657,96768768483463),(1658,56523776109114665687195678),(1659,7158124910808176648326),(1660,96218677125255),(1661,96768768532615),(1662,7158142941701373878410),(1663,58639691477384140665700490),(1664,9335115465721481019580),(1665,136905573728423),(1666,1135044011536875687),(1667,8265100726655300206736),(1668,1053944579198673062),(1669,128655344214191),(1670,9298086833846011830353),(1671,134705611301043),(1672,1139516821147680944),(1673,13355929156955920621615),(1674,1121528814205984944),(1675,864778000075071518),(1676,711652310518341662),(1677,8043492053604476100638),(1678,1094503917571219657),(1679,981899631557959818),(1680,76471531802145155757645854),(1681,38689980145717119250030639),(1682,136904701657254),(1683,864774697848930321),(1684,7158129430351393734795),(1685,14362599520),(1686,9003105606939359002838),(1687,1062978719843827886),(1688,8265069165717538734161),(1689,12765628834200420999194),(1690,117658414686225),(1691,1135040161366614133),(1692,73148646203360733948010630),(1693,13355924648408021327914),(1694,8043492070650799120522),(1695,846779546229465235),(1696,968375087236792473),(1697,9298276039463032807607),(1698,1427696060947857442),(1699,106115490054319),(1700,136902151209135),(1701,930969599633477189230731780152),(1702,8670843516337842946223),(1703,8265010643666361106462),(1704,106115422879901),(1705,1094478076094898346),(1706,1094477526137757831),(1707,8634121186418619629703),(1708,101167351849095),(1709,136903225057464),(1710,616562149648323484972597002374),(1711,9298262511619103187123),(1712,128104850079910),(1713,968375087236792467),(1714,127005942538390),(1715,8523413693231168675974),(1716,1040455773166289047),(1717,4612231018861204045884),(1718,63145348115199028455494669118218928154),(1719,4929066279031579953558946801221658),(1720,563016481593065532),(1721,1094501713648107550),(1722,1135044011537268920),(1723,1135044011537260737),(1724,136905574121665),(1725,93696104969681552993083414),(1727,20771641897889357481760326579141443618),(1728,100617059246230),(1729,14429143118),(1730,8486430115490425069607),(1731,1139547611231748280),(1732,8265123242997524987979),(1733,8892285521561394888849),(1734,16712081601),(1735,626472924513770035003550081218),(1736,1139516821147631786),(1737,1089997561647743031),(1738,963870386016215063),(1739,292171682993472122382104870934),(1740,8633913992795529732231),(1741,711654509138894875),(1742,69518842685763405895426071),(1743,123154966241305),(1744,767558491911829442152278450223),(1745,41210976791881935428064609663491375151),(1746,9150620988537844391975),(1747,1053929183887835233),(1748,1085495067438088337),(1749,233104854663281),(1750,8265006132368206061703),(1751,1008889885857685535),(1752,1008893188150919233),(1753,93696104717477773628891155),(1754,777516413555760094553181634604),(1755,1819518574713471010),(1756,968380582781444234),(1757,15033688160),(1758,15034179680),(1759,15033172058),(1760,15033171998),(1761,21270102396309608181915841848752406583),(1762,9002974981652933722140),(1763,133055269232695),(1764,747786514375139103323181146126),(1765,109412398870107956040917039),(1766,114358941237388),(1767,106115489980561),(1768,138555110088899),(1769,1099011913835569335),(1770,1085463728873529489),(1771,27808651491857247890653210),(1772,716157013416067207),(1773,1860119701373321319),(1774,1020100375472462402827751743536),(1775,940900324209840999240609570876),(1776,18136064235226508149735462),(1777,837770698042949747),(1779,1117021915439612023),(1780,102157331184271755212709906),(1781,981902370470617115),(1782,963137300016918435382201303046),(1784,1121530463808970936),(1785,1121530462734844057),(1786,557128634059094674256763715724),(1787,123159664140319),(1788,136904701657263),(1789,1121529913650503855),(1790,117657945251871),(1791,557137699932668446980436213791),(1793,76171514168230317724139622),(1794,73450914475173753413099575),(1795,76171514168239666123636848),(1796,4722929497702038077500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed446b812b1661 0x8c43cc4d7d8742 0x1e2c1c786eb0b76 0xd9c05186411296) (w 0x16642ea8bc10bba 0x197c501850f0b06 0x2ebc29740a3860a 0x6b412f84b50966)) (q (w 0x4ac1148bab1ade 0x235c4ad8231040e 0x136c3ca8b3d1bfe 0x209c45485d50a0a) (w 0x64446c88dd11ca 0xc1440588ab0146 0x150c52840a38cbe 0x8c4528c6210c82))) (q (q (w 0x254459e87730f02 0xc1432f80a30bba 0xe1c59e40a391ca 0x141428788dd0cbe) (w 0x277405188e1194e 0x209c46d88a911ca 0x28e449863910be 0x6243e5848b15d1)) (q (w 0xe1e405819111b2 0x2cf43c0823117cd 0x17742f9840d12a2 0x22ac0c888d9070e) (w 0x2f9e40583050cbe 0x18d26f2c48b1bed 0x1f2c6f28def8ac2 0x202c5f382b30576)))) (q (q (q (w 0x1024245850297cf 0x190c3d587cb0952 0x2cf43c082410312 0xe1c2ee85f312a2) (w 0x197c455819111b2 0x906470880b060a 0x1a9c297828d1b69 0x163c2bd869b0a0a)) (q (w 0x1a0c4ad86410b06 0x254432b87950f02 0x150c15a83050cbe 0x379431986350bba) (w 0x90415982bb0f96 0x236c46e8be711c2 0x237c4058213104e 0x224c42f80a31bf6))) (q (q (w 0x237c42f8e0511be 0x1e2c3678c8e8147 0x1dd432087650a4a 0x18e447289dd1a6e) (w 0x238c44983050cbe 0x376a120c85f1b8e 0x177457443878cbe 0x12241c387810c82)) (q (w 0x197c455819111b2 0x9042c188dd060a 0x144c1e5857b0b06 0x906405889311ba) (w 0x5b65d5816d0dd9 0x202c44983050cbe 0x217c47182651b8e 0x17145278db4870f))))) (q (q (q (q (w 0x15ec34d85050d4e 0x1e0432085830b1e 0x18cc50b85dd12a2 0x1f2c6fb848b0c6a) (w 0xacc4ee82b50576 0x236c120851f070e 0x224c182865f104e 0x9946e388df1016)) (q (w 0x84c051885f11c6 0x118c25485028147 0xe1e0958d328483 0x136c2ed88d70836) (w 0x2d5450584df118a 0x202c32f819111b2 0x237430585690dc6 0x2b22353c89310be))) (q (q (w 0xf8c06c8765870a 0x12cc15184a307ce 0x4ac1d28959096a 0x8ac46b81ad00c6) (w 0x137c26d88c50452 0x1b3c3848a0b0462 0x195c3ca8b55167a 0x16fc405865f11b6)) (q (w 0x1f2c4f287be8967 0x37dc259898b0312 0x1cda259c80b10be 0x142c4628b2b09b6) (w 0x1e043978a4b09be 0x16146458641047e 0x18cc31a85dd142e 0xaec3e58df70916)))) (q (q (q (w 0x12cc15989dd056a 0x236c2df86a70a3e 0xc1432f885f104e 0x28e051880b1126) (w 0x136c259cdeb1755 0x197c0c888d9096b 0x238c1328dc7060a 0x28c42f880b1126)) (q (w 0x202a051c879044a 0x307c31a42258966 0x1544d244b3942e 0x5f44cd80c08d4f) (w 0x175c04386e3045a 0x17742c187ab0baa 0x190c32281a1022e 0x1e0411884af1ade))) (q (q (w 0x254459e88d711b2 0xc1432f84e709c2 0x182c43c80a31126 0x14b2060c85f11ba) (w 0x150c58d84fb07ba 0x18c4282841b08c6 0x17742ea85d70c66 0x1e044ad84af0c86)) (q (w 0x1e5446288d90e46 0x13b427088d712a2 0x30415989dd09ce 0x197c42f88dd0c16) (w 0x21e40518893060a 0x37c099817c8183 0x176c5e0842e81bf 0x2c6c3c08bdc8267)))))) (q (q (q (q (q (w 0x238239bc4af12a2 0x15cc59581e3185e 0x2b4c1188e068eeb 0x292c37587810f32) (w 0x1cdc4c587750e9a 0x141428788df074a 0x1fa404380df0266 0x6840cc87cb0f56)) (q (w 0xc1432f8639033e 0x236425784ed118a 0x266e27388d709c2 0xb9c47081e31ba9) (w 0x1d3452586831bba 0xe9439b87750522 0x4cc282850f11be 0x1eac3f4808701be))) (q (q (w 0x1f2c0d081990666 0x231446c899b0576 0x139c27684e111ae 0xc1432f885f0182) (w 0x30643c80a31126 0x8bc06981ad0549 0x6843d5808702fa 0x2364367811703c6)) (q (w 0x138432b8bab1952 0x3044718dc704ca 0x224c182865f10be 0x1a9a051c0a310f2) (w 0x2f605e822b19f6 0x3064ef8a0b1ad9 0x8a2117c0631681 0x262c32b46a7835a)))) (q (q (q (w 0x266e66e87ca8eeb 0x26f40ba4a4f8316 0x28a5a0c2eb137b 0x18c5a04bdd99ba) (w 0x2f9e114822d03c6 0x2f746ca81cf169e 0xd0452788d910f2 0x202c123833f05fa)) (q (w 0x139c46b4bdd8146 0x33ee12380a2985f 0x8b40438d350f55 0x2dfc3e58341039e) (w 0x28e0518cfb17ba 0xd9a5eec0db0cd9 0x102c2088c211792 0x1efc46e4b2d965a))) (q (q (w 0x8944c5860b13ca 0x217c0c888d909b6 0xc1432f80a304ba 0x37f440588791126) (w 0x9da67dc80b1126 0x1f2c3d5808701be 0x6640cf81a10fd2 0x34ac0518cfb1126)) (q (w 0x202c5278cfb99f6 0x36544c582a0949f 0x34d642f8cdd19da 0x5fc6b6cb7f0f95) (w 0x19f469a4db58fd2 0xacc5a782e90dae 0x91c672834105fa 0x21e44058a4f11b2))))) (q (q (q (q (w 0x293e67d80a304ba 0x21c3d5819d1335 0x30c270817d11b2 0x33ec5278277017e) (w 0x155c66740a38146 0x266e2ee8a60833b 0x30840e9859b1a11 0x293e16c8ae91b0e)) (q (w 0x44c08a80cb01f9 0x342c52180391b32 0x16742cb83671a12 0x239c32886530bea) (w 0x157207ec8ab0146 0x298646e81bd0a1e 0x29842a289630c41 0x3396455859b06ce))) (q (q (w 0x7440b289d50225 0x34241eb848f1b32 0x17d4672859f1a16 0x17742f888e51316) (w 0x239c32888e10ca6 0xfb43ad49d58146 0x120c53085030a8a 0x160c455859b06ce)) (q (w 0x188c23185028eb7 0x27543ad859f07a2 0x17c4472898b0bea 0x194447086530bba) (w 0x17c44ee80a311ce 0x19a405188e70ca2 0x23723adc89311c2 0x22ac4c5860b165a)))) (q (q (q (w 0x2e6c68449d590be 0x339617086ec94c3 0x255c4a8829b05d1 0x214e258885299f7) (w 0x18d22f7c4370bdd 0xb642ce85611842 0x140a6ccc8ab1a6b 0x2ec0b14dd58826)) (q (w 0x9fe13f8ddb8186 0x17344ae8ddb18e1 0x2ba213fc27f0ca2 0x17c45cc859d0912) (w 0x332a6edc8e51156 0x8bc0ba455f8abe 0x8be4ab8cfb05d6 0x1e5e1d283a70f2d))) (q (q (w 0xf9c21a83c30ec9 0x1e5c4ac84a307c6 0x1c7434182eb040e 0xa6c4bf86570e16) (w 0x99409580db02e2 0x14d4317417184c6 0x17c450088dd0787 0x2d544c5860b13ca)) (q (w 0x8ac0f182eb1376 0x5c40ba8be700c6 0x22a411786e5066e 0x1f2c109882711b6) (w 0x4ac26f88c50312 0x92412e84db11ae 0x236442f826511c6 0x5c60c687ab0322))))))) (q (q (q (q (q (q (w 0x280446e83c317cd 0x182c14d89e50be2 0x994471825d1316 0x27ac4ee422f90be) (w 0x1a040b843c38566 0x4ac124822f12fe 0x6343d584db11ae 0x64446c81890f96)) (q (w 0x19a46ed88e082e3 0x238c1e181710cca 0x1f2c42f887904ca 0x60c3f484cb0312) (w 0x64446c80a311ce 0xf6a0b8c8931016 0x1f2c5d5898b13ca 0x4ac05188e70312))) (q (q (w 0x64446c84db11ae 0x5c443c880b1126 0x8bc6e3816c845f 0x21e4405817110be) (w 0x17dc204850282e3 0xacc4ee8df30916 0x122c6ea422f9156 0x199433488e511c2)) (q (w 0x92407e875a8a6b 0x8bc29a817105fa 0x1eac0c187e90996 0x23640c487cb031a) (w 0x239c449880b0322 0x9243d540fd8146 0x323a3adc18d02e3 0x2df436781e30d4e)))) (q (q (q (w 0x371c132875b0cae 0x8bc29a80fd11c6 0x136c26588d70256 0x23643e587ab0fd2) (w 0x6440c4818d0306 0x239c42f88791016 0x2e6207ec8930146 0x8be45585f1149e)) (q (w 0x238c05188e70eea 0x14d643c885f04ca 0x262c5008c6914c1 0x1d6e05188e710be) (w 0x34aa3b2c66b1a55 0x67c69547758342 0x1dd40b847978f96 0x2796069817c82e3))) (q (q (w 0x27741758c430545 0x8bc3ad86cf0d06 0x8ac0f1825d0a6a 0x1eac043822d035a) (w 0x224c3b281710eea 0x21e442f80a311ce 0x9dc3ad422f81fa 0x8bc17389bb16aa)) (q (w 0x21c06f822b03c6 0x1d940b887750f56 0x1e5c07e88791126 0x2b02117c89301fa) (w 0x371c132822b03c6 0x21c0b8822f11c6 0x217c43c87750f56 0x8be44980fd0eca))))) (q (q (q (q (w 0x2e6a29ac12f16f9 0x323a3adc1330aea 0x238c6e389eb9302 0x8b411581ad0eb6) (w 0x217c13f80df0ca6 0x21e427380a311ce 0x1eac04381710f2e 0x8bc17e8775065a)) (q (w 0x8be07e88930eca 0x3f444981991a55 0x1942117c22f0fd2 0xb942b8475b8be2) (w 0x1c7455586c10942 0x1e4c4bf87950cfa 0x342446f81ad074a 0x21e458785830b2e))) (q (q (w 0x5544f282a28ecb 0xd4116809f035a 0x19f43ba87ab010e 0x23844a987930aee) (w 0x22ac20f81710eca 0x239446c866b0952 0x217c4c589dd14ae 0x8bc44980a311ce)) (q (w 0x138446c84ed118a 0x1d9607e84e711ae 0xd405382d91ab5 0x67c3d587cb010e) (w 0x295c455841f0eea 0x138446c876502e2 0x239c44980fd045e 0x333c68540fd8146)))) (q (q (q (w 0x6543e5417183ba 0x236419087e916fe 0xcfc1908db4845f 0xcfa3b2c4e11016) (w 0x239c07e8247045e 0x239c12387650146 0x18da051c0fd0146 0x121c32582d50aca)) (q (w 0xb9a07ec8ab098e 0x3452117c21d0532 0x22ac4708a17088a 0x37dc449444591ba) (w 0x90431244c79016 0x16ec2c185430c8a 0x23843d584130b72 0x1e04118823b0472))) (q (q (w 0x197c4a88b3d0ee6 0x7ac3364241860a 0x262c4ee82408c6f 0x344a120c89311ca) (w 0xa3c0ba47658a0a 0x2cf44bf82250d02 0x235c09583050cbe 0x2cbc28147759016)) (q (w 0x238450b84130726 0x2ab21c9c48b11ba 0x237c2c28797874a 0x285c5f68cca949f) (w 0x2ab646e88ab11c2 0x280c08d858314e1 0x2d3406d863694e3 0x97c131817505d6)))))) (q (q (q (q (q (w 0x8943ba86810d06 0x236c454897f0cae 0x4ac182865f104e 0x1e0a112c80b11ae) (w 0x182c46e848b18d2 0x371c1c98a4f10be 0x4ac03d82250c16 0x136c26f88d7118a)) (q (w 0x6240c687cb0f56 0x202c449830510be 0x131c42088e70482 0x1432112c0a310f2) (w 0x64111853303da 0x1a8434380dd002a 0x323c12f8263169a 0x9060d8829f0546))) (q (q (w 0x160c2dc840b0125 0x143c46b84af0c8a 0x11ec58b439389ce 0x13b41c988e31796) (w 0xc1441388db0ad2 0x1da44a8878111b2 0x2cf4118865f0f26 0x235a1c9c8dd11ce)) (q (w 0x139c28588c51a76 0x9945a686a109da 0x237c0f68ca9194a 0x2d5455a86830726) (w 0x67c12082390f56 0x1b3c3c9873511b2 0x5ac32f86570d6e 0x8ec47088db104e)))) (q (q (q (w 0x262c4ee88e7167a 0x2104449822511ca 0xe4e43c885f0146 0x235c131812d1755) (w 0x1e433a84e70cda 0x88415a81eb03ca 0x236c4548b3d043a 0x1adc0d88305104e)) (q (w 0x11ee32f860b0cae 0x67c23d83330481 0x1adc0b5882711b6 0x1e4c39a86570d9e) (w 0x13b4462865f0c16 0xe242a8447b91ba 0x2eaa263c52f0a66 0x195c36782631b66))) (q (q (w 0x1664205878e8aa3 0x238450b86351842 0x6d231bc51f1156 0x1c0c1c484fb095e) (w 0x18d433d83c508c6 0x16bc2a1858f0b1a 0xad431b83f70b62 0x209c46d8b3d0566)) (q (w 0x26ac385851f0c1a 0x197c4a8875712fe 0xb64222458d8ad2 0x23142c682310476) (w 0x1eac0cf87cb09da 0x239c23d851f0342 0x2cf4146821c8b1b 0x32a432f86570d6e))))) (q (q (q (q (w 0x142c2c18d128e07 0x2d3447086a11a2a 0x99438182310476 0x237c0f68ca9194a) (w 0x2d543418ab50b1a 0x197c41388db0cae 0x1636473847b0a3e 0x277c11787070c81)) (q (w 0x1b9437386ad12ae 0xf12373c3050cbe 0x16c427d81e5071a 0x1adc33f89ab043a) (w 0x190c3c587870f12 0x30ba381c3050cbe 0xfdc3818707895e 0x1eac31b84ed118a))) (q (q (w 0xacc15a82950f96 0x1b9c3cc819f0342 0x147c306882711b6 0x1e0a373cdc708f6) (w 0x8c411d84450c56 0x31a408d85dd0dce 0x16346e3847b0a3e 0x18ae42f884111ce)) (q (w 0x1b9e3568957045d 0x1e6414882951bc1 0x1c0e18286e70dca 0x1c0c118823b1c05) (w 0x163431588df03da 0x23641c9847b0a3e 0x28c420885f10f2 0xe4e112889311ce)))) (q (q (q (w 0x16e452183d306cd 0x894270839288f7 0xe4e2878a70844b 0x6ac28485e50b89) (w 0x2b433c86770e5e 0x9946478d7b035e 0x18ae554829e8b1b 0x26ca3bac50f1975)) (q (w 0x36c52f49b38256 0xa94538c0d9149f 0x2e6e12c8da89553 0x12e24d9c9b305d5) (w 0x19144cc852f0bce 0x160c28281b10c82 0x2c542be858111ba 0x35f44d981e303ca))) (q (q (w 0x12e632e88271152 0x9740d8877511b9 0x5d24ccc2e70446 0x293e12f82e5149e) (w 0xa7c06d82b914bd 0x6c42a88a4f054a 0x195c367897f0d02 0x1912527c1e503d6)) (q (w 0xe842c183e309ee 0x293c46e8b151406 0x231403d899903c6 0x209c46d88a90972) (w 0x1c2c472884110be 0x1a0c35b897f0e3a 0x1cd44a887810cae 0x236432e898b0f26)))))))) (q (q (q (q (q (q (q (w 0x306c10e44b991ce 0x217c4ccc8dd0362 0x59a527c0a31082 0x139421784411616) (w 0x2c02a804b18e2 0x28c2878b15190e 0x7ac16f8aa882cf 0x59c46e8a4f0362)) (q (w 0x209c46d88a91afa 0x894051884110be 0x1fa4183830b05fa 0x293e43c88e7061a) (w 0x87c554c23116fd 0x2f9e11280a31082 0xb8c5f6ca7102e9 0x62c3e58be703d6))) (q (q (w 0xc1c52788c500f6 0x236c45484b90616 0x28c420885f104e 0x1adc4bf871d0d02) (w 0x19744c586570d9e 0x12e643c88e711b2 0x8c40b98b810545 0x23740d8821d0446)) (q (w 0x237c0f689b2949f 0x142c1078d129703 0x2d0c336872f0cea 0x1ec4c78223035e) (w 0x293c28f8b81118a 0x22a41758123024e 0x32942df882711b6 0x293e47388df03da)))) (q (q (q (w 0x142c6e5818f0489 0x19ec34d872f0d76 0xca441388db131e 0x32945aa8ab50d6e) (w 0x197432b868303da 0x98c5be4be78616 0x1d452f4c438246 0x310c5f38cfb80e2)) (q (w 0xbf418589990a3e 0x237c0f68ca5149e 0x236c45485bf0972 0x28c420885f104e) (w 0x1a0c36786b7044a 0x262c5aa8ab50cae 0x21e447388d90cba 0x88c0b982a48973))) (q (q (w 0x26640d7834a9333 0x2df417381270616 0x1b3c35b8ca51886 0x1902527c6570d06) (w 0x2f9e4a887811516 0xa9406c80db0695 0x99432b86cf0362 0x34ac23385089a57)) (q (w 0x236c2b48be7060e 0x7ac0f18505104e 0x202c1328a4f03ca 0x119c0f688de88cf) (w 0x34dc5e58265149e 0x1e4c3b484b911c6 0x210442f88e51316 0x197440588790146))))) (q (q (q (q (w 0x2f6225cc8e711b2 0x293e09588d700f6 0x19b433a82370889 0x6c45ecc1af05ae) (w 0x87c11187cb0462 0x22a40938a4f0316 0x88a5f3c82711b6 0x356e0d88d2b99f6)) (q (w 0x59e43c8d7d02cd 0x88c6d9c29702e9 0x59c462807b1b6b 0xc2c3f48d5b11ba) (w 0x2df417582fd061a 0x209c46d88a917ce 0x310c11280a31082 0x1adc4bf871d0d02))) (q (q (w 0x197432b8683194a 0x59e43c88e710be 0x1ae42c2858b0489 0x1ac2ee86710c82) (w 0x87411185d500ea 0x19c628f81b10dc6 0x88c1188bd90f95 0x231403d898f0316)) (q (w 0x49c12e86711702 0x236c45482eb05ce 0x329432e8329104e 0x34aa338c8df11ce) (w 0x2e0641388db1152 0x49c0388db316f9 0x2e040d786750cda 0x32940b386710616)))) (q (q (q (w 0x1a0435b86830f02 0x25fc32b89511886 0x217c41388db1152 0x89443c80a31082) (w 0x23120b3c8e70cba 0x13dc1d08d7d07c6 0x190432185830d7e 0x1ad450589df0e16)) (q (w 0x182c46e865d0d5e 0x88c0d68d2489ef 0x182c46e8c6909ee 0x2c2178c7089ef) (w 0xd9c1d784e5190e 0x13dc03d88c50fbe 0x31a408d85dd0be6 0x28c42088791156))) (q (q (w 0x59c30588dd11ce 0x148c32043af90be 0x964222442f9a26 0x1eac217858511c2) (w 0x9743e582d7031e 0x2ad44ef82e70316 0x239c32e86af1376 0xb5c222442f8c16)) (q (w 0x142c0c58dcb0f96 0x2d0c36c872f1556 0xa7414c8b4105ce 0x87c1118231035e) (w 0x239c41388a9085e 0x36a2217c60b0b7e 0xeaa272c8e1142e 0xefc257872d0dea)))))) (q (q (q (q (q (w 0x372c2b88ad30a16 0x1b644ab8aab0f02 0x161411b8a5d05ce 0x236c454823109ca) (w 0x16b21d5c8c5104e 0x13942c28dcb19c2 0x6b436c8aab04a6 0x231432e821d045e)) (q (w 0x1b9c3ab860b11ba 0x1abc4dd89b2845f 0x23143d583ab045e 0x1c403a807b00d6) (w 0x21041d788df085e 0x89443c88e70146 0x217c0b3860b0b7e 0x8be0918dec82cf))) (q (q (w 0x19d411789bd05d9 0xeae0d7829d0532 0xebe170829b02e9 0xbf40c58c270f95) (w 0x29720b3c22502ce 0xb941dfc17501b6 0x10be41388db1152 0x190429785a9098d)) (q (w 0x19d439682870a1a 0x36c33686770e7a 0x88421782a5053e 0x183441388db1152) (w 0x1a040f281eb03da 0x195c36786b712fe 0x1e4c39a89510f02 0x236432e81b10aa2)))) (q (q (q (w 0x293c52e82e8885f 0xe4c46e842f00ea 0x217c41388db1152 0x7940f581e30b7e) (w 0x195c34181ed11be 0x236432e89510f02 0x236c4548bec885f 0x36402044f7904e)) (q (w 0x85c03a821b054a 0xc1c17182df09ee 0x1a0435b86cf085e 0x236c454897f0cae) (w 0x239c32e885f104e 0x23640b381e503d6 0x85e051884110f2 0xf2c1b38d1d0f05))) (q (q (w 0x31a446e811b0be6 0x7b446f82170c16 0x21e4455816703c6 0x2364051884110be) (w 0x6bc117867482cf 0xb9c65289990616 0x1a0c36786b716fa 0x2aa411042178cae)) (q (w 0x148e32b86b7085f 0x19dc3978db712c9 0x6c40d7858d1686 0x293c0c587cb0a46) (w 0x1a0c3678ab10246 0x7ac3c987690cae 0x99410b81ed03ca 0x236c413880b0cba))))) (q (q (q (q (w 0x2fe464741239152 0xb8c27b821b0a47 0x79409182fd060e 0x1a04367821703d6) (w 0x371c132897f0cae 0x197425c816711c6 0x209c46d88a911b2 0x239c051884110be)) (q (w 0x48e405822510f2 0x262c43c880b1bfe 0x59e47388e50cb2 0x36d4038807514b9) (w 0x195c5be86810d6e 0x209c46d88a912fe 0x2d3c051884110be 0x239432c898b1016))) (q (q (w 0x21e447381670616 0x22a41df41678246 0x7940f5882711b6 0x19645d5897f0d02) (w 0x12e603d89cc877f 0xefe5a7885f077e 0xa9227bc0d917b9 0x19d427b81750436)) (q (w 0x1b3c1df830705be 0x22a44bf86570d02 0x2d3c42f882711b6 0x59c0f281eb0cb2) (w 0x239c42088e51316 0x21e405181231016 0x8c40d88aac82cf 0x12e410dc21f0446)))) (q (q (q (w 0x26ec4e78b550cb6 0x36d21dfc80b0db2 0x25fc32b86810d6e 0x30dc0ec83388b1b) (w 0x5d46ca848b05ae 0x196c10d86b50d02 0xbf425c885f0b1a 0x217c1df82ed05d6)) (q (w 0x88a10dc80b169e 0x2d0436c829d139e 0xebc176429d85d6 0x1abc35a89bb0d02) (w 0xc2c18383ab0446 0x22a410d84b9053a 0x2d3c42f882711b6 0x1434297421b9016))) (q (q (w 0x150c19cc72d053b 0x23742458c370cee 0xe4c6ca80db052e 0x1a043c0873502ea) (w 0x22a44bf89510f26 0x237c2df885f104e 0x1d0c28684c68757 0x8c4556867b0e5e)) (q (w 0x16fc41388db0442 0x6bc52e43af8c1a 0x5d21dfc1e503d6 0x1cec33a897509ee) (w 0x209c46d88a9075e 0x98c1d5865b077e 0x209c46d88a904be 0x7ac0f18b4f10be))))))) (q (q (q (q (q (q (w 0x30da1d7c1ed03ca 0x5d46ca848b0ac2 0x196c36d88e10d02 0x131e5a78bab05d2) (w 0x19dc2a18339142d 0x365406d848b186e 0x196c39a868102ea 0xebc1d586b10d6a)) (q (w 0x22a42638263077e 0x16fc42f882711b6 0x7b40f581e3169e 0xeae6138d948673) (w 0xa9432d8b4711c1 0x1a44340867d12fe 0xbf416f83ab02ea 0x202c5a7885f0672))) (q (q (w 0x59c10d81ed11be 0x21e447382250246 0x1e0a19cc0a31082 0x31a446e83cb0912) (w 0xebe42f88ab0c16 0x237c1d784b90671 0x59c10d81e303da 0x48c40588e71082)) (q (w 0x59e43c80a3044a 0x236c4548659042d 0x371c40588e7104e 0x35ea10dc8e304ca) (w 0x111415982d71b2a 0x87c11182310362 0x1b6436b89cf0cfa 0x2d3c17684b910be)))) (q (q (q (w 0xce642f82651016 0x239419c865b042d 0x209c46d88a90436 0x9946e3880b11ce) (w 0x2f2a10bc85f11c6 0x238c3c984670ed2 0x34dc47386591b8e 0xce625a880a8437)) (q (w 0x43c6f9844d0bf9 0x34c6ca848b05ae 0x2fe46bd43af82ea 0xbf442f83ab088b) (w 0x1a444dd867d05d2 0x371c5a783af0d1e 0x239425c88e304ca 0x7b446f885f0436))) (q (q (w 0x59c420880b042e 0x89405188790246 0x94014817c8247 0x15742a084ed06fa) (w 0x19120b3c1170a1e 0xcfc33a82fd0b16 0x12bc097812d0cda 0x209c46d88a911ae)) (q (w 0x59c46f84e70cba 0x237463b823111b2 0x8c40d681b1035e 0x85e652821f0446) (w 0x2c7410dc46b09f5 0x9742f3873707be 0x25fc4d582e70c86 0x19745aa89df1376))))) (q (q (q (q (w 0xc2c33a43ab895e 0x1e4096866d0756 0x13b427388c511ae 0x209c46d88a9007e) (w 0x19745aa89bb194a 0x10c52e43ab91b2 0x235c0d78b31075f 0xcfc11884e7043a)) (q (w 0xbb417582fd0616 0x236c45482170756 0x26ec4bf871d104e 0x195c35b8b5513be) (w 0x127210bc8d90cba 0x19d41d0870f0846 0x160c2f385e90afa 0x12bc09686450c86))) (q (q (w 0x236c17184e711ae 0x25fc38e85bf104e 0x236432e8b5513be 0x7b446f81e503c6) (w 0x19742578d6e8757 0x19745d5825d185e 0xbf457c43df91b2 0x48c11283df08cf)) (q (w 0xcf21efc87911ce 0xeac1ef44b58de2 0x28c420885f042e 0x239c112812310f2) (w 0x37210bc98b11ca 0x1a1c10e86ed035e 0xcf433a82310566 0xb9c17e830b067e)))) (q (q (q (w 0x1adc5aa89bb194a 0x1c1c6b843ab8cae 0x2cc1d582e3098f 0x19740b5882711b6) (w 0x14221d5c26511b2 0x19d415986a11b86 0x79417e8307067a 0xeac5be8ab103da)) (q (w 0x1dcc5e585c714ca 0x2d544a889bb14d2 0x85c4718d3704ca 0x209c46d88e51316) (w 0x21e4051884110be 0x236432e82250246 0x83c52e421791ce 0x14cc111821d002e))) (q (q (w 0x46c46e85050362 0xe842ee85830d7e 0x4bc39b86430c8a 0x209c46d88a9095e) (w 0x195c35b89df10be 0xb9c12e87930e6a 0x30bc32e8b551376 0x2b4c6c688e08757)) (q (w 0x139c2c6c8d7095e 0x2d544ef83ab11be 0x2b452f43ab8cba 0x87c37681af007e) (w 0xcf411882b3043a 0xbf418582e1067e 0x236c4548ca50756 0x2d544dd885f104e)))))) (q (q (q (q (q (w 0xeae32e86570d6e 0x34c110806302f9 0x6c467682a50462 0xb9446f839311ba) (w 0xeac0f181ed05c6 0x2d544ef885f022e 0x197432b86cf0d6e 0xb5419e43ab91b2)) (q (w 0xf7a2fec2fd0be7 0x85c47388790756 0x28c4208123044a 0x59c0e68cec8757) (w 0xf7e42f860b11ba 0x33b43c082310dcd 0x217c46f84e70b1a 0x8941ef81228b1b))) (q (q (w 0x7b42fe858c87bf 0x210443c83df11be 0x236411281230146 0xf7e1d5821711ce) (w 0x46c27385dd1bbd 0x163642f865d18d2 0x160c47082551a29 0x19c646e864515a6)) (q (w 0x1e042c688df0e0e 0x182c32e82eb12ae 0x26d4598458d90be 0x139c3c083a111ae) (w 0x237c63483930b02 0x21042c681e303da 0x217c30588dd0cba 0x21e41d583df0bfa)))) (q (q (q (w 0x89409188e70146 0x2b021c9c21711b2 0x18c4f243ab83da 0x163611083df854a) (w 0x17942c681af14bd 0x273c4ef86cf0c86 0x23846d58b550cae 0x1ca417381e51b1a)) (q (w 0x4bc0968ced0462 0x236c45488d7095e 0x45c132865d104e 0x23646e388e309ce) (w 0x371c46c865d1756 0xe4c2fe88e304ca 0x210442f8879042e 0x89409188e70146))) (q (q (w 0x48e09184e1042f 0x8960cf8241066d 0x1bac35b86cf0e6a 0x182c33586570f26) (w 0x17960cf82408727 0x236c4ee81910725 0x217c44988d9104e 0x182c33582248727)) (q (w 0x237c12e83aa844b 0x14142fec4a51402 0x17c431885430a5e 0x182c3c987350362) (w 0x333c470468790be 0x8c411d85430d1f 0x5400c82210a62 0x7ac0f281ab0cee))))) (q (q (q (q (w 0xeac17382a511be 0xad434388e304ca 0x1b3c39a82250566 0x15444dd86eb0d6e) (w 0x2d540c886570f26 0x19ac41388db1152 0x217c0d8860b11b2 0x1a464b588d8844b)) (q (w 0x48c44982250725 0x89643c80a31082 0x7b446f85971405 0x37400a822303c6) (w 0x97c47081ab0d16 0x1b04151823b0466 0x1adc367819f066e 0x195c0c885510dd6))) (q (q (w 0x217c43c882711b6 0x19ac09180a31082 0x27ac471439391b2 0x19ac42f88790726) (w 0x4bc617439391b2 0x85417382eb14ba 0x1bac40583370466 0x2d5432b81911376)) (q (w 0x21e441388db1152 0x217c0d788d90cd6 0xcda358c0a31082 0x1ac41c946b5842a) (w 0x23944c589dd11ba 0x23821c9c893044a 0x160c118823b1a2a 0x237c0f6856f043a)))) (q (q (q (w 0x17f435fc5050a1e 0x2d5432b8ab50d6e 0x1b9c37283368bfb 0x10ec2ce83668dcf) (w 0x23843ac8d151486 0x7b437382310476 0x28042eb8c6911be 0x17c4455825d0522)) (q (w 0x217c63484a48523 0x1d642728c1e8877 0x8e44708a170f56 0x87435f82310476) (w 0xb9c36c89cf1556 0xa4421d88df03da 0x237442f88ab0bfa 0x166c50142918be2))) (q (q (w 0xeac0f18c2111be 0xa3417389e90f96 0x1ac44dd82b30576 0xa4442f88ab16aa) (w 0x48c46c866b11ba 0x139643c80a31082 0x1d6468a85110f95 0x8c411d88e1033e)) (q (w 0xa5446f81ed0dce 0x17c414884e50876 0x210442f88791156 0x236433581230146) (w 0x17bc2e4429591ba 0x1dbc28484e58b8a 0x19d433d86a10a23 0xa7a2fec2b50bdf))))))))) (q (q (q (q (q (q (q (w 0xb9c0f285fd0d6a 0x26ec53486eb0d9e 0x9941d58b550cae 0x236c14a88e31b8e) (w 0x210442f8879104e 0x19ac09186390146 0x129214ac60d11b2 0xa541c946b18a1e)) (q (w 0x1792112c893044a 0x87400a8a5d00e2 0x1b0415182df0446 0x1e4c35b86cf0e6a) (w 0xc0433581b10cae 0xb7c197821c852b 0x266c29d43938d82 0x263a2f2c50f0baa))) (q (q (w 0xf0402185950476 0x179446f85730ade 0x22a412e82df14ba 0xc0446d867b0ea6) (w 0x9fa35ac2ff104e 0x143c2f2855d083e 0xbf446c866b1156 0x21e411283030fd2)) (q (w 0x27744c588e51126 0x11c1ab427f8246 0x237c0f6857316fa 0x142c35a86ed04fe) (w 0x6bc0d586750d42 0x1b3c4a48393035a 0x195c3c98ab50d6e 0xc0433585bf16aa)))) (q (q (q (w 0x277414a88dd05fe 0x224c11288e51316 0x2104091863911b2 0x209c43c885f0146) (w 0x14d213fc8a911b6 0x2bc210867703d6 0x29a42e285c90bc2 0x3721abc6fd16aa)) (q (w 0x2df411780ad033e 0x1a841ab850903da 0x6bc0d586750d16 0x195c37686cf191e) (w 0xa5413f88e304ca 0x217c41388db1152 0x236433580a31082 0x21e411282ff0602))) (q (q (w 0x27744c588e51126 0x31940a386c0845f 0x2b7436041478362 0x18bc610896c84ff) (w 0x14142978543052b 0x133426784c1012e 0x236445585f10eb6 0x323a1c9c1b10c16)) (q (w 0x1cd41c988e3065a 0x6c432b87930d9e 0xbf446c866b0c16 0xa521c9c3030fd2) (w 0x1d6c20f84cf0ab2 0x237446c88ab0be2 0xcac63c85fc852b 0xcae1328301053e))))) (q (q (q (q (w 0x235c2b884c11575 0x3712210c12f008e 0x19dc09680b30f42 0x14240f68b7d0842) (w 0x19ec350876f09ca 0xcac0d781ab0cea 0x2ad453486b70d9e 0x371c1328b550cae)) (q (w 0x22a41c9829511c6 0x19ac31c882711b6 0xbfc18082fd11b2 0x8bc30683030fd2) (w 0x217c43c8893044a 0x89609180a31082 0x34c0b9817d1015 0x35b2117c063022e))) (q (q (w 0x8c411782a3057e 0xa56175821d0446 0x1514347432b8362 0x88429882310a86) (w 0x333a1c9c0150032 0x5c47082210462 0x14bc29985430a8a 0xa8c62c872f0a1a)) (q (w 0x7ac0f28a5d0726 0x236c45488df0656 0xa52195c1b1104e 0xe4c52f429583da) (w 0xa940f581e50572 0x236c45482e7053e 0xcaa1c9c1b1104e 0xa5446f839304ca)))) (q (q (q (w 0x26ec35b86cf0e6a 0x2d5432b87930aa2 0x165c398432b8362 0x1306554821c8727) (w 0x235c0e1842d076d 0xe841b384a30aba 0x78c1728b150796 0x177453287cb0982)) (q (w 0x176c2ea8bc10836 0x25fc38e88ab04ba 0x237c28787931292 0x2d544dd86b7052a) (w 0xcac46e86570d9e 0x10bc3e542958cc6 0xede15282bf045e 0x1adc14a8bab053e))) (q (q (w 0xa5633186570d9e 0x2c1408c84e71015 0x2c7c56141198fd2 0x161c32988e1083e) (w 0x1cb42858d130b06 0xc84210867714ba 0x179417588df0232 0x974131828d077e)) (q (w 0x22ac41388db1152 0x6bc0d688dd0b7e 0x150c2d688e08233 0x280c29d8a910b06) (w 0x78c10a83cb8a1e 0x4641d582e711be 0xcac46e8295035a 0x25245aa8ab51376)))))) (q (q (q (q (q (w 0x198c4a887570f26 0x9941db8c8e852b 0x14242f185c4876f 0x2d42217c72d0356) (w 0x1fa437684c18566 0x10bc33b811d015a 0x7ac0f283b7035e 0x99455883ab05ce)) (q (w 0x1adc367829511c6 0x2d5432b89bb14d2 0x209c46d88a90656 0x28c420885f10f2) (w 0x198c4c582250246 0x362a14ac8d911ca 0x165c2dc8b0f097a 0x8dc11a88e10f56))) (q (q (w 0x333a11bc2311156 0x150c2a288e104aa 0x12f600a8a5c876f 0x1e45ca83711189) (w 0x2a3c64343719082 0xdc452e803d00e6 0x22a4111821d046e 0x217c43c882711b6)) (q (w 0x2f041b380a31082 0x143c0918b3304ba 0xb5434342379156 0x14c639f8b0486e3) (w 0xe841da84291189 0x8c42988581076b 0x8bc46f81e30442 0x2ac41d582e7054a)))) (q (q (q (w 0xdc4471851304ca 0x1c2c4dd86b70d9e 0x6c44bf8b550cae 0x199c42f851f0c16) (w 0x35e21b8cd8d11c2 0x17c446e85358ab6 0x17862f885348b0f 0x161a2fec0c704ed)) (q (w 0x48c46c822506e2 0xa5443c80a31082 0xa1c21b8aa28b0f 0x160428285c50b92) (w 0x8c42988495076a 0x1544152822f0442 0x2eac41388db191e 0x1adc534897f0e16))) (q (q (w 0xeac46f86570d9e 0x26ec17381e503c6 0xed6132866716aa 0x1d4410585431af1) (w 0x17242ee80b30cee 0x209c45485050b8a 0x363447086670c72 0x14ec2c18c988417)) (q (w 0x6bc10a820b0af6 0x78c0f583b5035a 0x29a43ab88df05ce 0x25441d58bab1376) (w 0x238c6e3826516aa 0x21e41b888dd0b0e 0x199c051884110be 0x48c14a8d8d11c2))))) (q (q (q (q (w 0x19da105c8d9044a 0x872038c07500e2 0x15da03ac20d03ca 0x2394331862516fe) (w 0x194122429591b2 0x151434d8a5d0d76 0x22a41518015052a 0x182c194882711b6)) (q (w 0x8c412f88e50362 0x88c10e82311812 0x1d44a482fd05be 0xedc14e42458362) (w 0x88a14ac5bf0ad2 0x7b414ecb7d045e 0x3164397829511be 0x1d4122829f054a))) (q (q (w 0x1e4c35b86cf0e6a 0x236c47286630cae 0x6c430588d9104e 0x150c16a8d86848b) (w 0x182c25285050a5e 0x1e4c39a859f10be 0x1d6c47083d30cce 0x21e41228d8d19b6)) (q (w 0xbf411288d90246 0x217c0d8860b0416 0xa72122c0a31082 0x148a14ac6570d6e) (w 0x239433186570d9e 0x354162429d85fa 0x5434e80410da2 0x10614281b10442)))) (q (q (q (w 0xa94020823118e5 0x1adc3678075191e 0x363447086670cae 0x238c132829d0c1a) (w 0x22a430581b1048a 0x217c43c882711b6 0xca446c80a31082 0x128a020c20b044a)) (q (w 0x8dc52e88d70086 0x22a428785db0836 0x25fc38e882711b6 0x1b3c151801504ba) (w 0x28c420822310be 0x8de43c86570d6e 0x372122c3af0ae5 0x1774345807114ca))) (q (q (w 0x141428585d50e5a 0x5411b88df048a 0x8741188c090546 0x98c17082df0446) (w 0x209c46d88a904ba 0x1b3c5aa8ab505fa 0x1adc03a87931292 0x238c47286630cae)) (q (w 0x262c02088dd053a 0x210446c82250416 0x12d443c885f0146 0x82c17e822510be) (w 0x198c4c586570d9e 0x2f5a122c8d911ca 0x263c2b88d130086 0x1daa14ec20d0422))))))) (q (q (q (q (q (q (w 0x193c2ca898f0bba 0x15cc2c183c10086 0x1a843a9850b1a26 0xa7452e86750cf6) (w 0xb7c14685e511be 0x22a412e825f04c6 0xbf431c882711b6 0x16fc0d781ad11ba)) (q (w 0xd9c2fa8650858b 0x4ac46b8b33097e 0x143c0b3855d1016 0x16a42ca41679156) (w 0x19e42ee87530c42 0x160c1e080470c9e 0x11e31c8d130ae6 0x47e08f84210fd1))) (q (q (w 0xa7433c8cd1008d 0xa8411780ad131e 0xbf408f88271152 0x1b7c08e8318808f) (w 0xa761598c12823b 0x2df40b388df008e 0x2d5455a88dd05fa 0x252432b86cf0d6e)) (q (w 0x237a023c5bf0f26 0x78c0f682150796 0x2ad446e82c5008e 0x252432b86b716aa) (w 0x6b44a887570f26 0xa245324047835e 0x49c39780dd0cf6 0x1a2c1ab86770a12)))) (q (q (q (w 0x2b410f820d085e 0x209c46d88a9045e 0x195c35b8b5514d2 0x9945be87931292) (w 0xa7467241278cc6 0x9945be8569024e 0x37a406e41278cc6 0x188c2e38a6508ca)) (q (w 0x1c5434486750512 0x19e4001866d041a 0x35ec11780ad131e 0x29a441388db1152) (w 0x195c36786b716aa 0x99433187931292 0x49c46f811f053a 0x2d5455a82fd16fa))) (q (q (w 0xe47182650cc6 0x171c39785e30cf5 0x10bc1ab80af0a12 0x1bb206ecb5514d2) (w 0x10bc33b80dd17f2 0xc0f681eb03ca 0x6bc02388e304ca 0x198c5aa8a69048a)) (q (w 0x236c45488e51316 0x210442f8879104e 0x89446c81230146 0xe020820b05fa) (w 0x217c13285e111c5 0x336c66f875a824f 0x82c17e86b102cf 0xc11281231b1a))))) (q (q (q (q (w 0x1442122c04111ba 0x30bc40542c58e5e 0xa540f685ee86af 0x1d414f82a5050a) (w 0x2d54534882711b6 0x199c32b86cf0d6e 0x8bc60d821e852b 0xebe5a887e886e3)) (q (w 0x209c46d867b0612 0x16b41c5854e8613 0x84610682110b5e 0x84434e811d0695) (w 0x1dbc16284e5023e 0xacc14283090e86 0x236c5be837119ca 0xca431c885f104e))) (q (q (w 0x3634470860d05fa 0x1d5c32b86b714d2 0x2d5455a812712a2 0x2bc6bd411d91ba) (w 0x14243978679050a 0x17bc14485c50b8e 0x4740f681eb03ca 0x9144718295035e)) (q (w 0x195c53486cf024e 0x209c46d88a916aa 0x82c31c885f10f2 0x2104020860d11ba) (w 0x363447086670146 0x236411281230006 0x371c21d81668083 0x217c0018d8d0082)))) (q (q (q (w 0x82c17e82250246 0x1062cb85b88007 0xbac111803f0979 0x104c02088df03da) (w 0x8e411988e10f56 0x1b0415182310476 0x1bac35b86cf066e 0x22a45aa86571376)) (q (w 0x6c4332882711b6 0x1eac2098040823b 0x8c411d823911c2 0x1ab43ab8c64823f) (w 0x47c2cb821d11c2 0x10c25e41278b06 0x1b3c2b882230546 0x2d5432b8ab50d6e))) (q (q (w 0x194c2c1812711be 0x209c46d88a905be 0xc0417e81b10cca 0x47418187e90996) (w 0x4764c086c08087 0x10e33281b10086 0x16ea093cbb9066d 0x1eac209820b8aae)) (q (w 0x8c411d823911c2 0x10c46e8665024e 0x23944c5889313ba 0x28c42081230006) (w 0x8da108c87910be 0x166c1b3855d035a 0xc0433288ab0a1e 0x10c46e82df05c2)))))) (q (q (q (q (q (w 0x2104472898b13ba 0x19442fa86530146 0x224c18187e90996 0x238c10882fd0006) (w 0x48c43c885f04ca 0x1a842858d22844b 0x160c11288df0cea 0x209c46d82650ca6)) (q (w 0x262c4ee80430cca 0x217c051884111ca 0x132c17f830105fa 0x21e410883030fd2) (w 0x89600181231126 0x8de28785f50c2d 0x142411b8c4511c5 0x9fc0d686750d42))) (q (q (w 0x1994455882711b6 0x9162ee88df11ba 0x8dc33b80dd11c5 0xa840d681af0356) (w 0x9140f589810d82 0x47c32986510b36 0x209c46d88a911be 0x10c46e86651156)) (q (w 0x199408e40438996 0x2b4210867681bb 0x2d543768b7d156a 0x6bc0d588271152) (w 0x89402181ed01ba 0xc0418182ff0fd2 0x2774332821105fa 0x21e441388db1126)))) (q (q (q (w 0x48c051884110be 0x10e4c588e50006 0x1b3c175822f0545 0x3765aa86571376) (w 0x165c02084c30819 0x1acc06e8222823b 0x23744b185e481bb 0x47e47181ad0362)) (q (w 0x280c2ea86490685 0x252446e850f0bca 0x217c47187930656 0x22ac12a811c8423) (w 0x3740f18210823b 0x99412e88df023e 0x7b406e411f90be 0x2ad44a4811881bb))) (q (q (w 0x238c5aa87931376 0x47c06e81b104ca 0x138440540dd90be 0xbac08fcb4f0233) (w 0x202a108c6af1376 0x89611184e10972 0x11ea108c1ed0422 0x1ec5a0422f8886)) (q (w 0x137c40588c5169e 0x84414b823789c2 0x238408e88df03da 0x99447180dd0cc2) (w 0x1adc11240dd90be 0x6c402342118cae 0xb7c4718211008f 0x84642f826501ba))))) (q (q (q (q (w 0x5fc03886e10631 0x1b2c4e780750446 0x22a43e58d950546 0x18e408c885f104e) (w 0xbf45ff83291316 0x132c0bf87e880e3 0xd9c2aa883a80eb 0x19442ce85f5081a)) (q (w 0x462112c8ab0ca6 0x6c446e822500ea 0x23845ff87cb00e2 0xbf416f82110cc2) (w 0x97c4c588e501ba 0x217c13288e304c6 0x202c34b817480e3 0x297403c84e100eb))) (q (q (w 0x8dc0f581e505ca 0xa3c41388db1152 0x238206ec4df118a 0x374108c661135e) (w 0x21e4038829d0566 0x48c051884110be 0x10c4c588e50006 0x7c01c837c80e3)) (q (w 0xb4c2ab81e10a7e 0x46201cc4df04aa 0x198447080391b2a 0x19f446e82a116aa) (w 0x1b5c4dd81ad0362 0xe642f82e70c56 0x198406ec4e10671 0x7b446f811d11c2)))) (w 0x398072 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123159665131702),(27,954875284208885897),(28,23112704487126214857495026877165690985914061701167),(32,1139543212648169648),(33,1117010368218480822),(35,2821375057635534688839983550984148409924313127),(43,1094503917570736158),(44,8966180598543021457582),(48,8117486230120816607376),(52,12322888955985366491143),(56,1117010367815794739),(58,64683361097035578299564046),(59,1425454),(69,842269899086880907),(72,927837191354318991),(73,8707921672962785788108),(75,9003105606939157643476),(81,117660227911855),(88,2170465435547780526151805293518854),(91,7969948304129068834952),(94,7895999193299775840398),(96,8458366497383761163934009743867930),(110,68009973136312066281791538),(111,716158662683549838),(126,76473745582605429212979389),(140,15101247518),(141,9187577560622870315190),(142,76473524293741836056051905),(143,123709419905051),(145,138552827920566),(147,4722897943363829825584),(153,8966135553199758000274),(159,842260551761551502),(162,981886983952629915),(163,299615645646426766220475121711),(179,9335174031211019190460),(182,316948315582611013948007661599),(184,9335137971074227372207),(201,711654507393826841),(205,1008885487811174425),(206,1139543212648358064),(213,1819509228529090594),(217,2089335797133173826439968242941962),(218,827043686533867342118183862342),(219,1324114369164140550),(243,264949393987766175309473398790),(244,11693407059938571657924576191812237569196810436642),(248,1094478076094898330),(249,10994520702001000833034),(250,10994736874783114616842),(251,10994736881380184383498),(261,132506654998704),(264,963876435478454393),(267,1135030265762496694),(269,106390195037559124419805257),(279,8892326058356624605360),(286,6862837375892594237487),(287,123616834470152191827386402),(288,2194765611646989294880787959472469788587567896205199654936),(309,34458075451054643992690706),(310,11289920815357093109778),(328,2821383229231218340384742669057530138143875110),(354,67798132583629462507463341241060982834),(421,3652689537965578338310),(427,14362034206),(428,1094503917571203273),(439,1468229558448218118),(443,138555109933185),(444,138553499058305),(446,963883583378350214),(447,1035941177416278150),(448,67707520608741791831752735),(451,104576031409769848825667615),(457,1139543212648358081),(469,38689980141187678482087983),(470,7896048723000072159366),(471,1139528366422425628),(472,4722884455657577693222),(476,981897982156300426),(479,2028404386284037923464322595741730),(481,626471110423942716876207104057),(482,297137347494842340577020051490),(493,139104933011672),(495,767570884840394081645648723983),(496,12322906976431257542726),(501,132506721296433),(504,13577366650333038239821),(510,117658348552289),(511,7674543672329405292680),(512,1080977166776803345),(513,72846340956976084891861126),(515,76473745654665222677012674),(516,1013426478418247825),(522,1135039056150757441),(527,1139532215182966941),(529,1522279351851835410),(531,38689980073650727508467741),(532,12322934001327489499150),(535,549957784193505359967587120815125121302562),(543,9187573052624927908041),(546,767581161964239435991836188694),(551,783713207050838062),(553,309519165923820841466545766479),(558,76171514204269011489194167),(563,1581117),(566,111225787599529900205940815),(569,1121515618656944322),(570,9335146994218279608473),(572,1013431426757107740),(574,15637799054),(577,1013429226861772953),(580,1121520016837673154),(583,1117015867454570701),(587,277331515939669825596508438562),(588,1085494518957662409),(594,9335174031210683580598),(595,911186135677808726171221499951),(601,5050891987919620723788153239765094),(604,1013427567056904207),(608,139101174210617),(611,64683397977014582077300796),(618,1135030266232520860),(619,1139544311555875029),(635,117570471175457090184601610),(644,194620672491619),(645,194621209362531),(646,194621209395299),(649,16242229475),(650,16242262243),(656,139104932790485),(666,136905574113473),(667,14020088512500852293692),(668,1044962122311344343),(670,1044962122311188519),(675,297140974714950986839901093940),(676,127008761372883),(678,9335115460773275992221),(686,127008761258150),(687,75264524615080672010715312),(703,711654509541597214),(710,51513710518077273369975973162871283750),(712,121510599155912),(713,2515288693821595292415957181939756),(714,13429788193594314162220),(729,1139547611096924190),(748,73752813870667485261217822),(757,1932094823784333338),(758,1139516821147566234),(761,16711688380),(764,1117027414004564156),(766,116010960470195),(777,4722897964807192592422),(785,4722911483303528431672),(790,8486511180284925698087),(795,616565172479381369903186583664),(811,28992077942),(822,14351864145614343323654),(823,1360184397399408678),(824,63143380649671485436735053397175795772),(825,14647012050793696149510),(826,1747451634491162658),(827,14942159955973048975366),(828,15089733908562725388294),(829,1842027226665943074),(830,3449143),(831,3481969),(832,3514655),(833,3547451),(834,2596457948433337581060219975884860),(840,123159664902209),(842,1121530462063755417),(844,1769969632628015138),(847,14499591248083033849922),(848,3187043),(849,846779546028261515),(851,96768768688167),(853,3350827),(854,3383599),(856,9335174031210683621558),(857,20335034486),(859,3547439),(862,5829855740962542395422),(864,11437526296992653131814),(865,11326598117525976858630),(866,1414228693312036890),(868,2548015),(871,3547447),(873,1085497266327126161),(874,2580783),(878,14020592919508079575100),(881,15705358563),(884,108203214755541699262865455),(885,3547457),(886,4722897938415691907094),(887,711652310518054929),(889,3318087),(890,3318091),(891,601710194387062244390360170690),(892,972895731105456151),(893,846779545692643467),(894,3318099),(896,14942313105852063088706),(897,309520977762821076142776508458),(898,12953510064),(899,963857739821097053),(900,3481935),(901,3514703),(904,1058449279075721355),(905,124804368777350),(907,4237315833064303522959802078134545244209348674),(908,130307833077937),(910,3514715),(912,711649014735487006),(914,1121529913046393045),(915,128106058186928),(917,1035908187906162790),(920,132506990731457),(922,3449191),(927,139101174366365),(928,163354646046384696539016463816118745096239),(930,3023211),(931,32644945066125572801159182),(932,32342381650910976496230442),(935,132504104698001),(938,1089951383434608754),(940,1121530463808970968),(941,1139547611231649980),(942,24764219510),(943,4612217505313006092368),(944,1094477525197996179),(946,13356465085861937504303),(947,2393611570080244419214960895541286),(948,3449203),(950,27808651491856696255627278),(952,1080944184179867760),(954,9298276039463637147826),(955,1008893184392568857),(956,121510196502728),(957,4722911483302723125304),(958,1116972981198831736),(959,1053922586415644778),(961,136904701657304),(962,7674534665130284777607),(966,9335151509363584729282),(967,1121528814205984976),(968,4722929497701501075516),(969,28186771574),(970,28455207030),(971,267427390608980069483643527194),(972,11806479192865622130736),(991,136904701575321),(1022,454667425350373421740721181635997675683870),(1039,73449401725068866288173190),(1050,1562782060006162458),(1051,101167351095335),(1054,138554908754137),(1055,2974031),(1059,711654513232846878),(1060,4722897940614983532570),(1061,136904701575361),(1062,12765628834750780792858),(1063,1139547611097555160),(1064,9298280542513307263160),(1065,12765583798204147130397),(1069,819735405792378934),(1118,309521584218222466937884713040),(1174,8264925050529462878257),(1175,63145469524914422804438884659992690768),(1176,13208413754460270772294),(1177,12322934001327489499206),(1178,121510599205058),(1179,13208413749512468447302),(1180,1080950779504500801),(1181,1080987066475348033),(1182,1035914782559707201),(1183,1400645875545718798),(1184,2941231),(1185,9150621011627119288416),(1186,1116979577060335681),(1187,6420237140058287759494),(1188,3449209),(1189,1094503917638443206),(1190,977399330331181209),(1191,12953510063),(1192,27717009526),(1193,4353940561485835731023),(1194,4612231011162810408985),(1195,3383611),(1196,12765561280205473407007),(1197,3481959),(1198,134704335896755),(1199,100617260687510),(1200,1080947480969617473),(1201,25301090422),(1203,544999334170386520),(1204,972861642218995769),(1207,15839617219),(1208,1053929181337624641),(1209,972878686461304982),(1210,3547423),(1211,1058448728514674830),(1212,11142297321521979711530),(1213,309519165923712734181814820878),(1214,8855419025868775497821),(1215,28723642486),(1216,20871905398),(1217,2482463),(1218,101167351095319),(1219,126458199482487),(1220,136354878636151),(1221,136353804632183),(1222,136354878374007),(1223,11142315338119512449038),(1224,747772005199160331514836926478),(1225,123155906691137),(1226,8965991420966902775942),(1227,2842959),(1228,51513710416536266725746101328833404955),(1230,1139543212648366288),(1231,1121523864993988761),(1232,851266649557827642),(1233,1121530463808848073),(1234,117657543196806),(1235,1400645325454360590),(1236,6973580914923319853086),(1237,3514721),(1238,22482518134),(1239,16174817464),(1240,24181431311148993462222862),(1242,3383643),(1243,2892123),(1244,13577853047339735449648),(1245,3416379),(1247,8264992611671437213754),(1248,9298212923638247186507),(1249,3121499),(1250,864771402066083904),(1251,1008886590141939808),(1252,837749804301860922),(1253,247613398103517356856889933858),(1255,3481903),(1256,316932297315487604913977212942),(1257,1117005969500332110),(1258,601711704769352810455912030327),(1259,511825890460695956644882892534924610175072),(1260,4722897934017108426766),(1261,1950085030084919310),(1262,1117010368218447929),(1263,3416445),(1264,9150593972441799458873),(1265,14315123807345938333762),(1267,1116992773750186014),(1268,1139547611231617208),(1270,136903694680231),(1271,103366643826827),(1272,139101174456504),(1273,67706745750898610778406958),(1274,1058448728581857446),(1275,1062978718233223343),(1276,1116998272918937664),(1277,1117015865104982112),(1278,1085473625686343855),(1279,2580791),(1280,1139547611231699122),(1282,3383631),(1283,8633923006042299809963),(1284,8892285521561663324305),(1285,3416411),(1286,138555109851265),(1287,1134993976173994014),(1288,136352327803005),(1289,9298280537558256320614),(1290,1139547611231748312),(1291,1121524414682103910),(1292,15200693639618629533776),(1293,1117015863494451230),(1294,136355549806721),(1295,1139543210634641553),(1296,136354475802753),(1297,132506654916783),(1298,1117015865105063990),(1299,136903694753976),(1300,1121520015226888345),(1301,9150666030030670061632),(1302,15503745190),(1303,1360181098931675150),(1304,14832328853),(1305,8929278060856559296542),(1306,8634085096041432768608),(1307,1117019166458519654),(1308,842269899086766219),(1309,132505111232679),(1310,106114617491598),(1311,133055269232743),(1312,842274297670213779),(1313,132505715417264),(1314,1135030266030686301),(1315,96768768655499),(1316,1116996074097524888),(1317,3383659),(1318,1008919579114848334),(1320,517291676324124863574475366943167770755128),(1321,1135039612953886896),(1322,1135039612953501872),(1323,117658213949505),(1324,117657408643137),(1325,103366642786347),(1326,2028404386284037923462672724082694),(1327,247607957051759257103510880262),(1328,1053967119858139311),(1329,1008885487810895901),(1330,13872496542762679066649),(1331,9298275992726473170974),(1332,3416435),(1333,11142315338119445266446),(1334,828749753080815751),(1335,37783101309053563100954672),(1336,2028404385075001391852906141114378),(1337,93696104915636708130045999),(1338,1116976274834137143),(1339,9150422825756194070571),(1340,309521584144435491191459954722),(1341,1008889885857407005),(1342,8892380082307343507486),(1343,1089973376754573478),(1344,11142297321521912561678),(1345,7600923318221502128187),(1346,114852675792886373586575389),(1347,67706118485021866007650355),(1348,129207784136843),(1349,129207784259693),(1350,129207784038539),(1352,1139543212648317098),(1353,13651694061332678328370),(1354,292171985335611996830599266330),(1355,517250467903359839220105896527952827875362),(1356,7084261359569871495198),(1357,1360181105307025455),(1358,1116999922856960055),(1359,1008892084880662553),(1360,711654512695975966),(1362,1008893187614048281),(1363,1139547607875936432),(1364,12953264177),(1365,3481963),(1367,102816082411659),(1368,11585073225236054728730),(1369,13355929156954310008879),(1370,3416427),(1371,96768767647783),(1372,9150404751430072582169),(1374,139102985756733),(1375,977391632407462054),(1377,1085497268072218825),(1378,117657408643097),(1379,1134992874514653275),(1380,34458075586179676921987090),(1381,1139544860908855483),(1382,7464553198301734487226637532143696),(1383,905332938857906342),(1384,1080959577744744497),(1385,14020088508102268911676),(1386,9150449786876590481433),(1387,13577366650333239574576),(1388,16175169744),(1389,1103501219409182857),(1391,104576031414278396255133725),(1392,100616455241779),(1393,873790147065430154),(1394,9298280542512233455817),(1395,102814672379947),(1396,16712106200),(1397,1058442130840871051),(1398,1914089222441615402),(1399,14161469587),(1400,684627416971264024),(1401,12953518129),(1402,15200693646215699202108),(1403,136355885326525),(1404,1581244),(1405,1094477526070509718),(1406,136905573728361),(1407,8966176068551893532811),(1408,7018550608113320691773827858464842),(1409,1035945565730758695),(1411,972895729361297543),(1412,977398780709625990),(1413,133605831188693),(1414,136905573982409),(1415,132506990485680),(1416,111225898334040836526579789),(1417,1094498968359362743),(1418,1094503917571096746),(1419,563016481593032760),(1420,38689980141205272815878223),(1421,4612217496515839148106),(1422,2028466290842674116885172300431366),(1423,127007620407462),(1424,138554371817693),(1425,100617193570454),(1426,113648066524898540779274328),(1427,12215115830),(1428,132506990739649),(1429,13356005721448725102666),(1430,616567590700032047328494035089),(1431,9298244509318241820880),(1432,12765709902292852490266),(1434,1099011914909311159),(1435,114852675792881974466060337),(1436,716157013214765195),(1437,972878684850667665),(1438,4612217478921505407024),(1439,101167352135815),(1440,18136064199188363872485390),(1442,13577312604388730871887),(1444,132506655146167),(1445,12953518225),(1446,117269494144196338226946082),(1447,1013427567862210587),(1448,139101174431901),(1449,127558852821175),(1450,27918336118),(1451,9298276039463033012434),(1452,100957333674368742474727496),(1453,9039481123398356762680),(1454,100616455266454),(1455,12282175623),(1456,106115422945437),(1457,25569525878),(1458,4722929497702038077532),(1459,38690238445175095931183195),(1460,15052993570294320398402),(1461,15827882929327587393616),(1462,1058432781501906974),(1463,73450914556265487358607560),(1464,122407096840658888262115334),(1465,1094477526137757862),(1466,1013431425616593053),(1467,73450914385104509913620614),(1468,837769598262952107),(1469,1121530462130938039),(1470,4722897940064623738906),(1471,12953452697),(1473,15637946544),(1474,127005875183766),(1475,1058432781971808286),(1476,136904768684215),(1477,111225898279994891749154864),(1478,37783212016548400826384464),(1479,1085489020191482032),(1480,70126220951341723301773506),(1481,1135044011470176432),(1482,15503999174),(1483,15637946552),(1484,1139547611231781084),(1485,1085495067438227601),(1486,235304079270003),(1487,11584965138294637936671),(1488,116560246309013),(1489,122105197422654854925770786),(1490,1121496923670519958),(1491,67707852753721205614714937),(1492,58639839069350577686372486),(1493,4722897940614983598106),(1494,138554573168861),(1495,2454431560583041301546289728946210),(1496,9298240006267967611082),(1497,227057742012519),(1498,93696104744499372198600742),(1499,539798683541831705747122258066),(1501,38690238445173446596493360),(1502,109411771653769707727052827),(1503,139104395854029),(1504,133605831123122),(1505,136901546647641),(1506,15089999657227778498594),(1507,15503999047),(1508,9187573055923462799573),(1510,23287824502),(1511,104576695564619044209549341),(1512,134156726853715),(1513,827042477866356197062320144456),(1514,968373981952786457),(1517,127008022913177),(1519,1094501715594895510),(1520,38690238445173446596591676),(1521,1094475876803010707),(1522,76171514199766513923891408),(1524,1139540462862344379),(1525,12214255646),(1527,12952510513),(1528,2596457950851595156748790131261505),(1529,2332724719933924086383570313297926),(1530,129758144053347),(1531,4722929497702037946428),(1532,12953550905),(1533,12952477745),(1534,129207783759947),(1535,12953551001),(1536,127006881423459),(1537,8117526762517462991001),(1538,12214550582),(1539,138554573152451),(1541,7158129430352400441490),(1542,2271899778577775247328590166507564),(1543,309519165997517732023196090402),(1544,13577600845760602898512),(1545,12953518141),(1546,133605831155925),(1547,103366643630131),(1548,106115490046105),(1549,12953550897),(1550,792729752825897095),(1551,70126220951343373106135234),(1552,1121515617918664857),(1553,819742000110116918),(1554,136902151110809),(1555,136902151209113),(1556,1643868843061641250),(1557,819740900598399007),(1558,132506990731472),(1559,14362599514),(1560,1085497268340801741),(1561,819738701575233590),(1562,1121502422637977753),(1563,1121523865061171353),(1564,1089974476467519658),(1565,626454483745864868155735269424),(1566,120408737693750),(1567,819738701575143455),(1568,87421241901083),(1571,8633913992245169733770),(1572,127558852821167),(1573,8670987648019868237962),(1574,12953264273),(1575,1094478076094660755),(1576,990895282651816076),(1577,1049453074198962316),(1578,716156463526002742),(1579,601709892007970333899510874306),(1581,896342341883292443312474710090),(1582,127005405601962),(1583,103366643761299),(1584,132505983910093),(1585,1008893188419354689),(1587,94910011955220149545811994),(1589,1950085030084952078),(1590,896344759033901351275193958474),(1591,134706416558269),(1592,8966135548799832473746),(1594,1040432681274695830),(1597,8634085085593119088683),(1598,7969822188495894134931),(1599,8634085135073625366571),(1600,1630427866859126826),(1601,1040455773166289031),(1602,1364623676401926186),(1603,8670987639222433071242),(1604,927825092632232001),(1605,616559428347343398083389521968),(1606,4722897934017108459558),(1607,93696104969681552993083430),(1608,94902890714777104454901799),(1609,100615985488010),(1610,18136064235225958058344462),(1611,8523413693231168536719),(1613,123158188507280),(1614,16616688732437931827067556343541022726),(1615,1072111691360620170398830813226),(1616,58639691477383589835980938),(1617,968374537145409671),(1618,11585118260682304167978),(1619,1135039063265132714),(1620,4612217478921505357866),(1621,927828394320977935),(1622,76473561196211341052076178),(1623,7600923336362504347663),(1624,8929021365024385925136),(1625,7158183480145401471146),(1626,9150688559029829476539),(1627,136355885498589),(1628,1139547061408858300),(1629,1135043461848514738),(1630,12886204480),(1631,8523413693231168536710),(1632,1094503917638443174),(1633,12416573610),(1634,127008760971335),(1635,1058442681200525451),(1636,107213055213706),(1637,8892375602350840627376),(1638,8264979100320718872634),(1639,1139543212648366256),(1641,309521584144385946649568313378),(1642,827014676003959742973000204302),(1643,108203214805083494590242854),(1644,1135026963334570077),(1645,1139547611231781052),(1646,12953444505),(1649,97318524502158),(1651,869297544769175709),(1652,71032730812578761746538634),(1653,1058470170803527855),(1654,16711688368),(1655,1139544862251368636),(1656,76171219011303095710113963),(1657,96768768483463),(1658,56523776109114665687195678),(1659,7158124910808176648326),(1660,96218677125255),(1661,2028404384168122559701197164527631),(1662,7158142941701373878410),(1663,58639691477384140665700490),(1664,9335115465721481019580),(1665,136905573728423),(1666,1135044011536875687),(1667,8265100726655300206736),(1668,1053944579198673062),(1669,128655344214191),(1670,9298086833846011830353),(1671,134705611301043),(1672,1139516821147680944),(1673,13355929156955920621615),(1674,1121528814205984944),(1675,864778000075071518),(1676,711652310518341662),(1677,8043492053604476100638),(1679,981899631557959818),(1680,76471531802145155757645854),(1683,864774697848930321),(1684,7158129430351393734795),(1686,9003105606939359002838),(1687,1062978719843827886),(1688,8265069165717538734161),(1689,12765628834200420999194),(1690,9335174030111305908377),(1691,1135040161366614133),(1692,73148646203360733948010630),(1693,13355924648408021327914),(1694,8043492070650799120522),(1695,846779546229465235),(1696,968375087236792473),(1697,9298276039463032807607),(1698,1427696060947857442),(1699,106115490054319),(1700,136902151209135),(1701,930969599633477189230731780152),(1702,8670843516337842946223),(1703,8265010643666361106462),(1704,106115422879901),(1705,1094478076094898346),(1706,1094477526137757831),(1707,8634121186418619629703),(1708,101167351849095),(1710,616562149648323484972597002374),(1711,9298262511619103187123),(1712,128104850079910),(1713,968375087236792467),(1714,127005942538390),(1715,8523413693231168675974),(1716,1040455773166289047),(1717,4612231018861204045884),(1719,4929066279031579953558946801221658),(1720,563016481593065532),(1721,1094501713648107550),(1722,1135044011537268920),(1723,1135044011537260737),(1725,93696104969681552993083414),(1727,20771641897889357481760326579141443618),(1728,100617059246230),(1729,14429143118),(1730,8486430115490425069607),(1731,1139547611231748280),(1732,8265123242997524987979),(1734,16712081601),(1735,626472924513770035003550081218),(1736,1139516821147631786),(1737,1089997561647743031),(1738,963870386016215063),(1739,292171682993472122382104870934),(1740,9335174030111306072217),(1741,711654509138894875),(1742,69518842685763405895426071),(1743,123154966241305),(1744,767558491911829442152278450223),(1745,41210976791881935428064609663491375151),(1746,9150620988537844391975),(1747,1053929183887835233),(1749,233104854663281),(1750,8265006132368206061703),(1751,1008889885857685535),(1752,1008893188150919233),(1756,968380582781444234),(1757,15033688160),(1758,15034179680),(1759,15033172058),(1760,15033171998),(1763,133055269232695),(1764,747786514375139103323181146126),(1766,114358941237388),(1767,106115489980561),(1768,138555110088899),(1769,1099011913835569335),(1771,27808651491857247890653210),(1772,716157013416067207),(1777,837770698042949747),(1779,1117021915439612023),(1783,136905372663992),(1784,1121530463808970936),(1785,1121530462734844057),(1786,557128634059094674256763715724),(1787,123159664140319),(1788,136904701657263),(1790,117657945251871),(1796,4722929497702038077500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4159821101b9 0x217c023829e8073 0x365a023c9810072 0x46442f8b4f1b2a) (w 0x4745ff88df03da 0xbf4023866111c2 0xe417e8bf90072 0x48c051884110f2)) (q (w 0x10c4c588e50006 0x6c4217403980e2 0x7ac0f2829f0cee 0x1b3c06d80d903da) (w 0x195c3768b7d14d2 0x9545bf404796aa 0x4761508d9501bb 0x238455886d70cfa))) (q (q (w 0x202c5a780470cc2 0x209c42f898b11c6 0x84647288a911b6 0x193c112c5051525) (w 0x7b446f85971522 0x26ec53482ed03c6 0x8dc363811c846f 0x1984470821105fa)) (q (w 0x22a44058b4f008e 0x239442f882711b6 0x210427088e31316 0x4760f28a70808f) (w 0x22a45be807503d6 0x202c03d882711b6 0x3744704075918a 0x202c5a780750cc2)))) (q (q (q (w 0xafc3e584df0572 0xe402384e111ca 0x21e44c5804300e2 0x48c051884110be) (w 0x184c14840398006 0x17c4245862f0a86 0x1fa2021c80b1bfa 0xbf4181875b0996)) (q (w 0x10c1df8848808f 0x217c41388db1152 0x1414023880b169e 0xa42021c25d1402) (w 0x217c021860b0532 0x36646c74043808e 0x17c4455848b0c5e 0x19a44708dfd00e3))) (q (q (w 0x1f2a021c80b0086 0x224c42f82bb0786 0x1f2c03888e08423 0x8de19b81890476) (w 0xa8447080711b29 0x1b9411b86550cd2 0xba436b89570cfa 0x2d3c02382110086)) (q (w 0x10e405889310be 0x1d2023c26502d9 0x137c26d88d70256 0x11c17f82651016) (w 0x1d62023c85f1016 0x237450b853b044a 0x1b5c0d681b10ed2 0x122c5a78ab1152a))))) (q (q (q (q (w 0x37f419888e104ca 0x217c40580470cd2 0x371c26f8074808f 0x2d3c42f88e304ca) (w 0x11c15a83351016 0x21e402188e31b8e 0x48c051884110be 0x138444980390006)) (q (w 0x10b413b40438006 0x1b8c50080970ba6 0x12043c6859b0ab6 0x27a46c38489090e) (w 0x48c45585f105aa 0x11e02180390006 0x365446e848b1095 0x99454a8d7b0362))) (q (q (w 0x2d3c55886d70cfa 0x10243d5407190be 0x1fa428185210302 0x122c613832101fa) (w 0x5fc1d740759156 0x1c415980750f96 0x12e40ba40719016 0x365422286cd0d02)) (q (w 0x2d3c03882fd184e 0x323a038c85f1016 0x13840384075927e 0x10c02388e31b8e) (w 0x210442f88790072 0xe600181230146 0x10e257812b0181 0x67c3e580e71b01)))) (q (q (q (w 0xe446c8df71016 0x1c60ef810c808f 0xd9c27d80cd08c6 0x2c3c2db83ed0816) (w 0x1eac3f485830b72 0x8e40cc864511c2 0x1c8c3c082310476 0x19ac4558951167a)) (q (w 0x2364182819f0f96 0x2ce404189a48147 0xe842f540c182fa 0x4d41748c870db6) (w 0x97413980c1022e 0x39c43c8de71976 0x106c3a440fd8072 0x32c65d80c90a0a))) (q (q (w 0x375c08b80c104e6 0x3f446f81ed074a 0x6640d087e90f56 0x67c3e580e70146) (w 0x139c46288d7095e 0x21046fb880b09da 0xc1446c8039008e 0x202a023c87911ce)) (q (w 0x238c0c880a3898e 0x239c18288d9008e 0x2622023c8e510f2 0x4d45d589a50396) (w 0x1fa43d580c1022e 0xabc12e81990342 0x1a445f180e7055a 0xc1446c866b0072)))))) (q (q (q (q (q (w 0x1f2c159887911ce 0x11e47280470586 0x11c4718df70145 0x239c18288d911ca) (w 0x1b14021404790f2 0xe944ac40438256 0x3f62058a088147 0x26920b6c1ed05cd)) (q (w 0x2f8c060813516be 0x1f2c3d582d101ce 0x6640cf81a10fd2 0xe4348804711b2) (w 0x89609a8ca08423 0x31d41558a4719f9 0x8940be4237838e 0x896073808701be))) (q (q (w 0x1e040f18a8b0c89 0x144c51f8bb31952 0xc14335863711ba 0x236438388e310f2) (w 0xb4407382ad04ba 0x12cc46e42458072 0x237c28a83ab147e 0x236433588ab048a)) (q (w 0xab412e8879060a 0x91601c82d101ce 0x88417480631881 0x190a13fc6ad12ae) (w 0x1c8c3c084fb1786 0x19ac11d83f704fe 0x8944208245060a 0xab4157825d035a)))) (q (q (q (w 0xb440738707118a 0x1fa43e587ab09da 0x6640cf81a11016 0x239c02382110322) (w 0x224c01c88791156 0x92c0b8404791b2 0x8465238cfe82e3 0x2692112c60111c5)) (q (w 0xe6c20f424581c2 0x9fe4f48d870eb6 0x2b0a147c1dd16a5 0x30a42ca42918822) (w 0x155420885ba852b 0x32c0a780c0852f 0x39c16680330216 0x714124822c8533))) (q (q (w 0x37c0be8135134a 0x2c3a09ac0e7010e 0x194c0e2c41f04ae 0x16c214ec8ab0b2e) (w 0x262415dc5450eba 0x32da16fc8e511ba 0x22ac32786530dee 0x315c1478b3a85c3)) (q (w 0x25443008de711c6 0x160c2cd85af0eae 0x239401c88ab05c2 0x231414e88e107ee) (w 0x8ec1fb82df09ce 0x39c335829d11c2 0xe409a88410532 0x2b84176428f918a))))) (q (q (q (q (w 0x18c0d6817d022e 0xb7e0f6898f043a 0x3040658aef0191 0xeac175825d022e) (w 0x26ec4e782df065e 0x19ac4c48b550f2a 0x6843d581990fd2 0x202c0cf87cb01ce)) (q (w 0x7b446c80390322 0x1532170c84110f2 0x1a0c16f42918522 0xe0c5e942df8d6e) (w 0xa44379841f11c2 0x142c2c1872d0ca6 0x195c2b985710c02 0x147c455870d0e9a))) (q (q (w 0x107c601836685cb 0xa4414b81170b3a 0x8ec19788e105d6 0xb9434182df0462) (w 0x237c0f682e1074a 0x21e445588e5051e 0x210414c80e70cd6 0x235c27688c5026a)) (q (w 0x1f2c0d087ab09ce 0xe40cc87e9033e 0xa3e46c81911016 0x30ec13e846318f9) (w 0xb4413f88dd147e 0x9f647088ab0072 0xb442ac848d0c69 0x8ec0e0827c85c3)))) (q (q (q (w 0x231401c829d11c2 0xa7655a857284fb 0x28fc28382e596aa 0x8ec16f87628607) (w 0x150c50b8583094e 0xb8420f8b910ca6 0x7b41d2830311ba 0x238c13e88df0a2a)) (q (w 0xb4413f82af055a 0x210427388d7051e 0x39c4628299026a 0x1fa43e587ab09da) (w 0x6640cf81a11016 0xe443c88ab0322 0x11c44988d90cd6 0x4d61b5852c808f))) (q (q (w 0x256213ec56306cd 0x26244a8427f8952 0xa661d28ab2851f 0x11a16fc1b914fd) (w 0x314c2dd42e189be 0x166456c430384a2 0x263c36a82ea8613 0xc2446f831983da)) (q (w 0x17c181884100f6 0x239c18288ab0906 0x21e408f82e1118a 0x6243e581830fd2) (w 0x202c0c687ab0826 0xb86023889309c2 0xa5c2c1828f15e9 0x95c147c55f161e))))))) (q (q (q (q (q (q (w 0x12a426284c906ce 0x1eac20982e10a06 0x202c0c1818d0fd2 0x197c02388ab09c2) (w 0x224c43c88e7060a 0x237c3cb8840852f 0x120c02f85990606 0x136c46b88791156)) (q (w 0x11c20985b90b06 0x1324147836685c3 0xb8428184a9098a 0x1fa43d587cb0826) (w 0x23140c1818d0312 0x138426f811f1016 0x197c18282970462 0x11c43c88ab11ce))) (q (q (w 0x2efc241428f9126 0x1f2c26584130a06 0x6340c487e90f56 0xa3c270880b0306) (w 0xa3e02388931156 0xab46fa80c31349 0xbc081810500fe 0x92405480a50212)) (q (w 0x22ac281848300be 0xb861668038852f 0x26c04e80bd02c1 0x924170810f022a) (w 0xa5c2808409019a 0x60c3f480391156 0x6243e5818d0f56 0x224c02384e11016)))) (q (q (q (w 0x13c19281648137 0x7546e68d59012a 0x2540278df4817b 0x4240178103020a) (w 0x17c05e80a9014a 0x1f2a05ec5030906 0x1384405818905c2 0x452082c0471126)) (q (w 0x33408281098066 0x26c05e85010812 0x1fa426f80391156 0x1f2c0c687ab0306) (w 0x11c270880b0312 0x74c53f409b9126 0x14140f488de817b 0x238c4c480970a1e))) (q (q (w 0x23942ff8d711afe 0x19a441388db1152 0x18d2082c8e7060a 0x41416881e98aca) (w 0xa3c47084db10f2 0x13141b383830952 0x26c27e88ab0992 0x60c3f481890f96)) (q (w 0x224c02384e11016 0xb3408a41058072 0x41411880a902b2 0x13142648367006a) (w 0x1f2c04d84fd09fe 0x6340c487e90f56 0x22ac270880b0306 0x26e02388930072))))) (q (q (q (q (w 0xf645af83b30129 0x41602f859b1b9a 0x1d1c4dd858318cd 0x7b44c783a50d5e) (w 0x210403d810511be 0x22ac28182970906 0x21e446280470072 0x6343d581830fd2)) (q (w 0x224c40581890f96 0x3341668108820b 0x42645585010812 0xa5c420823b0209) (w 0x1fa43d587cb0212 0x235c0c1818d0312 0x136c26f811f1016 0x224c01c887909c2))) (q (q (w 0x26c14788e1008e 0x1fa40c18118820b 0x224c04d81050996 0xe41638047808e) (w 0x1f8204dc0471696 0x1b0c1364105857a 0x47e0fc86fa8213 0x1e8c43083f91879)) (q (w 0x864116807684db 0xa3e1188063035a 0xc5a14bcc6b0cad 0x139c3f542e19a8a) (w 0x308431943038fba 0xc5e1248cf28613 0xcae433855310d5 0x10043d483f70f65)))) (q (q (q (w 0xce628686e88663 0x14fa1a1c6dd1651 0x196c47f43718ab6 0xebe2578bf68717) (w 0x10142b082570b75 0x29d455c87c08767 0x29d456a87c4876b 0x9240dc822c876f)) (q (w 0xcc16c81108787 0x182c0d889d88797 0x100616682ac87b3 0xbd2206c6010cad) (w 0x95c2db4421940e 0x3082217c561085b 0x25c37183530b36 0x2ba46c384850ab6))) (q (q (w 0x10ba04bc5f105b2 0x158c2dd443b9a6a 0x11ee11d8b8a888b 0x2e605c844d01a1) (w 0x12063dc84af0f59 0x2072242c44d1741 0xdfc23044879a36 0x12ce4598d348913)) (q (w 0xd244568b19116d 0x88c36486c0896b 0x3b40e982ae8973 0x224a25ec2d1133e) (w 0x28ec15744bf8cd6 0x205a261c2cd04ae 0x2972262c23b0b66 0x9745d541eb83d6)))))) (q (q (q (q (q (w 0x231c09087e6898f 0x143625589ca89cb 0xaba288c1cd0b6d 0xb12290c1ad0566) (w 0xbfc480867b0c12 0xefc47d82e90d62 0x20ac47c88630362 0x24140f288fd1162)) (q (w 0x3b45d242c58c1a 0x1fda162c1ad058a 0x1c4a1dfc7e10c0a 0x9c46aa813313de) (w 0x243c388872a8a47 0x12345b7883c8a5b 0x14c62a98df10c6a 0x2e821d6c13b0759))) (q (q (w 0x111e089810b088e 0x7842ad85611221 0x26522a6c1ad0362 0x111a2a7c2f70e22) (w 0x3a459f82af003a 0x15462428114803b 0x4522aac05f02c1 0x584019805f1842)) (q (w 0xd4054455f8196 0x18d44f480bc8aef 0x161e53b891c817b 0x88a2cac38506dd) (w 0x10022d4c29f14b6 0xb3459d45ad84e2 0x17861a980928b8f 0x1bfc0fb8a8106dd)))) (q (q (q (w 0x4a45b886790d52 0x42092c345024a 0x271a094c9ef167e 0xbe20fbc13b0272) (w 0x179617e832f145e 0xa922f5c59711f9 0x33ec0ba45ef934e 0x1a040f2826304be)) (q (w 0x197c4bf88491756 0x2cb43d7425f860a 0x8c411d823911fe 0x26140ba46139166) (w 0x185e4bf86811756 0x7b41d588370445 0x359a312c6570d6e 0x16541f3462b8a1e))) (q (q (w 0x5d427b83a707c6 0x19d408b86ff09ef 0xc3c18885e5178a 0x163c0d5459580f6) (w 0x177447f8b710c82 0x267c319855302ea 0x27845d382b50526 0x6bc2ca83370566)) (q (w 0x1bac35b87810442 0x195c4a886810e16 0x22c441588f912fe 0x23ec48284e311d2) (w 0x218c1bc807b07b2 0x1efa15ac4e91192 0x1814481859588fe 0x1ec1ec88fb056a))))) (q (q (q (q (w 0x1dc6fb84e91192 0xad60c8837910c6 0x240c47d86131201 0x184e302860b0c12) (w 0x78c17d814f0795 0x88c2d480d304ba 0x23ec0d882a3053e 0x1b3c35b847f0f7e)) (q (w 0x25321e5c0770cae 0x4341c086378816 0xbec0a9814f0066 0x16a412e80d303c6) (w 0x22cc36082a30446 0x1fb427488c900f6 0x1414662414f8306 0x36242b983e702a7))) (q (q (w 0x2dc427b43819192 0x1ec5d18b4d0de6 0x13dc2f48a5089ef 0x240c0a781af0362) (w 0xcbc19987ed0796 0x1b3c3b987810306 0x2544340870b0d6e 0x1ebc309897f0cae)) (q (w 0x8c411d823911fe 0x23e41bc8905056a 0x138c47488b11056 0x37dc27488c900f6) (w 0xad60c8886300ee 0x1182199cb1f1a01 0x18842e8890308fe 0x824170828904f6)))) (q (q (q (w 0x14fc2a083370a86 0x5d4075837b0526 0x317c17a811703ee 0x8840f181ad05f2) (w 0x1bac35b8773043e 0x195c4a888fb0d02 0x20ac47c83d912fe 0x21f427488c900f6)) (q (w 0x7de3f689bf10c6 0x2884334843b11fd 0x5ac0c1899303ee 0x23ea0fbc6391166) (w 0x181430589030b2a 0x10ea0fbc86303ee 0xe042f542899166 0x8544df88fb0522))) (q (q (w 0x53c3f681ad0362 0x1adc3678aab0306 0x25fc32b87950e16 0xa24510890313c2) (w 0x8e430988ff0f5e 0x18e40fb82310476 0x138c4598863056a 0x37dc27488c900f6)) (q (w 0x53e0c8887d00ee 0xb444cf856111fd 0x2d720fbca210cd2 0xa4e1108291835a) (w 0x11fc2e342b580f6 0x2f7c47d42e181da 0x240c30086031202 0xad44e7879505c2)))))))) (q (q (q (q (q (q (q (w 0x13a4464816b1326 0x7dc076887d00ee 0xad60c88df7029e 0xb861688561133d) (w 0x3b42e386370985 0x8e447f87af0797 0x1dc0a782b50476 0x53e0c88df71166)) (q (w 0xad60ee81cf0a75 0x2cf20e1c1c31905 0x218c48189e10c0a 0x18241328baa8987) (w 0x23ec2ca84c289ef 0x24141bc886307b2 0x53c27488c900f6 0x130e0c880771bee))) (q (q (w 0xc1459e82b30c2d 0x88429087988b53 0x1b644ab89cf0dca 0x240412e87748a43) (w 0x23ec290860105d2 0x12f448185a90c06 0xc1418c88fd01da 0x13a4464807b120a)) (q (w 0x1dc27188e90256 0x6441bc8df70986 0x36c0f544c3829e 0x97c0f5c8491756) (w 0x22c441588f90c26 0x218a12fc233060a 0x1ebc12f85218796 0x130c11d823911fe)))) (q (q (q (w 0x1dc4598379120a 0x138c474814f0256 0x1d1a12fc1911bee 0x336c47e85831b12) (w 0xbfc64e44c38d62 0x87c06c80db0602 0x1bac35b8175066e 0x18144bf86570d02)) (q (w 0x20ac47c890313c2 0x88217fc8631162 0x1a0c3b481ed058a 0x195c3c98b7d0d6e) (w 0x130c480860904ca 0x1ec1ec88fb05fe 0x23a409584e91192 0xb16431863909c6))) (q (q (w 0x1d632a833500e9 0x6c447d83330f1d 0x336c4808075035a 0x288433488ff0966) (w 0x232403d88b3058a 0x240203ac86309d2 0xbfc27b88fb0d62 0xc6447e886307b2)) (q (w 0x11fc42788fe858b 0x23f41628a210cd2 0x1ec03a82fd0632 0x23a409584e91192) (w 0x1adc149407589c6 0x23ec30186570527 0x194a162c90300f6 0x1abc2c18a0b04fe))))) (q (q (q (q (w 0x23a46c4898f0e8e 0x157213fc8c900f6 0x22cc2cd83670382 0xbfc37b865285ff) (w 0x22cc162850f09ae 0x3b427488c909c6 0x2404149840c858b 0x1ec13f88fd058a)) (q (w 0x3b427184e91192 0x180c47d427f9206 0xb3415786170382 0x7dc481827f05fa) (w 0x1ec03a80ed097a 0x4ac03b84e91192 0x37dc27188e9029e 0x7aa03ac25f0322))) (q (q (w 0x25fc3408175065e 0x184c119812b00f6 0x1484458882b11f2 0x13a446482891442) (w 0x8ec47f84e311d2 0x1d445982390f5e 0x6446fb814f04be 0xfdc5dd407580ee)) (q (w 0x7ae60f8782829f 0xd5a0fbc0330215 0x1d4405423380ea 0x19cc346813084bf) (w 0x4dc6ec852c8263 0x32fa13fc13f0fde 0x3942c68713035a 0x1c4417b817d04ba)))) (q (q (q (w 0xa2609f84ed026e 0x2cc4149c0b30261 0x25fc0cc8b190e3a 0xb161d284af0cd6) (w 0x1efc02d810102bd 0x4dc06082f90406 0x237452b82ff827e 0x22a446f82c50c16)) (q (w 0xc0627688c5104e 0x304199c0e51349 0x295c19ac1370e22 0x1e403787ab0602) (w 0x4fc27688c500e6 0x5f2180c8e700c6 0xd5e09b871118aa 0x1dc023830110bd))) (q (q (w 0xc0612f823300ea 0x5f412e80d30dd9 0xaf4259c13705ee 0x130e27688d30fce) (w 0x68c15e82c51239 0x974069858d0dda 0x1b3c35b82f702fa 0x130c25784b50cae)) (q (w 0x68e33584950332 0x2cc4290c3a50fe1 0x1c740d18117026e 0x19ac0cc84c312fe) (w 0xd5c16288688347 0x21743f0807300f2 0x664031882110b2 0x68c19a87aa8a5b)))))) (q (q (q (q (q (w 0x1cc03c806f0fd2 0x19ac0cc852d0986 0x18c276813f1316 0x66425987f88347) (w 0x68c4958871057a 0x11c4c580630cd6 0x1d403b825f0602 0x14843f341a38466)) (q (w 0xbe408b81371662 0x1c7435b821f03c6 0x19ac4bf86570332 0xfe44d8430189da) (w 0xbfc17c87ab03c6 0x295c27688c5026e 0x231446e88df074a 0xbfe33583d909da))) (q (q (w 0x1b3c13f82890fd1 0xf6432b81990d6e 0x153a13fc5690cd6 0xa2609b817d01ca) (w 0x9fc6e388ab14ae 0x30452c42ff85fe 0x273c3ca8dc7189e 0x5ec17c81e3043e)) (q (w 0x5ee33582ff02f2 0x66418083570fc1 0x5ee0bd885e85ff 0x262c17f827f0601) (w 0xbe40f1829684ff 0x5ec4c5827f02f2 0x8cc03b866b04be 0xb120bdc8e70346)))) (q (q (q (w 0x5ec02341a383de 0x9fe1fb85b082f7 0xbfe3ff84e710c1 0x336a180c2d914d9) (w 0x24cc50b4097812e 0x150429d83a506d2 0x6c446288dd11be 0x25fc646870b035a)) (q (w 0xcd6276866b0a2a 0x3940be81370601 0xc060ff813f134a 0xc041abc063052d) (w 0x371c0f1866b066a 0x202c24a80971872 0x25e03a80770466 0x32fa180c13714ad))) (q (q (w 0x247448a83a51902 0x6b40d882bd11a6 0x1e5464686ed1556 0x18c0be80d301ca) (w 0xa5c0f184ed0cd6 0xbdc17c825d03c6 0x43214bc66b0602 0x28c426980310886)) (q (w 0x1734327865107a6 0x4dc0a08c4b0e26 0xbd417c8c5f02ee 0x51c3b842f589da) (w 0x15e439585830b2e 0xd3c460825d172a 0xbdc1a98009069a 0x51e09f81370512))))) (q (q (q (q (w 0xc4269848f0219 0x2e42ba87130ca6 0xbcc65681330bea 0x2e617a81ff02ee) (w 0x51c05c833302f9 0x125417a81ff027e 0x202c04b898b052e 0x2e603a80770466)) (q (w 0x193c32885751a59 0x173464b88dc8267 0x12e40d681b10266 0x5e417b825d11ca) (w 0xbd40f180b900c6 0x202c2768495052e 0x262c03a80770466 0x9ec17b40b9812e))) (q (q (w 0x78c1ab813f0602 0x25c4c580b91872 0x1d403b866b1016 0x2f4458c409790be) (w 0x1d6c2c184a90ada 0x2e61d285f119b6 0x336c2cd8c2115d1 0x25c02341338be2)) (q (w 0x744d2409782f6 0x78c17c81370282 0x39c15781ad191a 0xb44520866b1016) (w 0x28fc6b288dc803b 0x139c0738523027f 0x741688a411016 0xbe454d817c803b)))) (q (q (q (w 0x5de11288e4828f 0x39c32b86b7028d 0x16b40bb866b0602 0x7600e880b01ce) (w 0x1c820a3c1ad1919 0x7fc20080e901c2 0x1da0bccd5304e2 0x88200ec075003a)) (q (w 0x323435b81a300f2 0x87a0bdc66b0cae 0x74023403f807e 0xfc598401d812e) (w 0x1c7435b81a3058a 0x5ec4bf8657035e 0x2e3201fc3a50cd6 0x204a04bc58507ee))) (q (q (w 0x1ffc0d1c60b0b2a 0x207401f89e709d6 0x13a440488050ff6 0x13ac3ff84e3101a) (w 0x6c43df8812807f 0x89661c81e3191a 0x2aac3ff847f0172 0x205427488090f2a)) (q (w 0x2e627584e3101a 0x12a427a8b5b0ca1 0x1cc03c81308467 0x128408b80b30bca) (w 0xcdc0cc82331632 0x1adc05c881b057a 0x25fc32b871d0dd6 0x20143fd88010cd6))))))) (q (q (q (q (q (q (w 0x203440a83a50ffe 0x13ac274880909c6 0x156420f857e8173 0x11fc2f8875b0c5e) (w 0x18244f388131032 0x205401f80b90c16 0xfe27587ff100e 0x323429781e317e9)) (q (w 0x2e63ca895b0362 0x204c2a9827f102d 0x17745b285830172 0x121c4cf86330a86) (w 0x138c40e89510eae 0x11fc27584e91012 0x2e627587ff05b2 0x1b3c3608a5b1919))) (q (q (w 0x2fcc5ac427f8cae 0x2c5c2e1846b09f2 0x1bfc40c85090bbe 0x204c5e280570e5e) (w 0xcdc13f81af0362 0x1da405c881b057a 0x195c3c9870b0dd6 0x20443fd866b12fe)) (q (w 0x15a43ff84e91012 0x13ac271880d103a 0x182c3048b6c8173 0x11fc09982248513) (w 0x13ac3ff8289100e 0x86e1f9821a844b 0xa5e2508bf3093d 0x1cc37680ad0261)))) (q (q (q (w 0x45c17b85e504ba 0x15c40c821b052e 0x6bc0d883371026 0x1bac35b81990466) (w 0x195c13f871d1356 0x1fec400866b12fe 0xaf41448811100a 0xa2405c82251036)) (q (w 0x200433587ff007e 0x13a440484e3101a 0x1e41a5403f89d6 0x1714187831100e6) (w 0x2cc2ef8d6b0bca 0x206c40c825d022e 0xb8457d82b10942 0x6b438e86b70ed2))) (q (q (w 0x25fc32b8793102e 0x19ac0a7817b1632 0x3b440287fb1002 0x13a4404880d074a) (w 0x13ac40e84e3090e 0x141414e86ae815b 0x78c65d81ad043a 0x20646a9827115f6)) (q (w 0x2b425e881b0c02 0x20341d280ed1002 0x13ac274880909c6 0x2bec0f18146815b) (w 0x2d2440940b99aa6 0x11ec2b688171466 0x2e428a8cb90b06 0x25443ca87571556))))) (q (q (q (q (w 0x206205cc8150cd6 0x2e430081478b5a 0xe9405684bd1036 0x138c4068801102a) (w 0x3b427584e91012 0xbe408b8296815b 0x323411081e300f2 0x1adc2358b5d035a)) (q (w 0x2e742068bf10e3a 0x12f4533881b170e 0x1fec3358487103a 0x3b427488091022) (w 0x138c40681791032 0x1d5c23d40b989d6 0x160c2cb8951102e 0x12f440d8cb9170e))) (q (q (w 0xfc05681790172 0x13ac27488011012 0x1d403b866b003a 0xfe16c8dee803b) (w 0x2382056c5990da5 0x160c59b40b98476 0x25443c082310b6e 0x9745da414f8cd6)) (q (w 0x285c08b81b105ee 0x12bc1d2814f0942 0x231442f88df11ce 0x195c38e86cf11ae) (w 0x2e411d866b12fe 0x1eaa0bcc4ed09ce 0x217c0bdcdc713aa 0x8e411880b902f2)))) (q (q (q (w 0x22ac21d87aa82f3 0x8e411d817911c2 0x97c00e804700ee 0xf9c0a988dc82f3) (w 0x85410c81b10ae6 0x108412e86c1035a 0x231446f88e5074a 0x1b3c555885f11ae)) (q (w 0x25fc32b87950e16 0x262c27684e70cd6 0x740bc804700ee 0x12bc0a7417984be) (w 0x5ec0d7c561029f 0x2e446b885f11ce 0x89627382390462 0x2c02119cc21007d))) (q (q (w 0x2e8c37e87010746 0x18842f485df0bce 0x12bc0a7821b0a86 0x209c47388e513ba) (w 0x26ac3b988a911b6 0x23144bf89510e3a 0x2e44c5866b11ae 0x13b403b801d044a)) (q (w 0x1782112c25f09ce 0xe643298d01079e 0x2e466780410b2e 0x741188077044a) (w 0x5e412f84e709da 0x165c1cc8d0082f3 0x302112cccf0082 0x2d7c13780110282)))))) (q (q (q (q (q (w 0x39c45587ab0802 0x5e440580470472 0x30603a8077003a 0xfb41f1828f1769) (w 0x78c2b885830b72 0x45c17b82f904ba 0x1c743678aab1662 0x25fc32b87950e16)) (q (w 0x5061d282310cd6 0x20540a08a7d14a5 0x203427488090462 0x13ac271881d0ffe) (w 0x1a8419c88128283 0x17a440c8b4d00ae 0x206c15e862114ce 0x150c3b9895b0ac2))) (q (q (w 0xa240a789510f2a 0x19ac40e81410ad2 0x8ec40b88110ff6 0x13ac3ff84e3101a) (w 0xf9c0a988128283 0x85410c81b10ae6 0x1b3c555829f035a 0x25fc32b87950e16)) (q (w 0x205421083a504ba 0x206c4f382bd044a 0x19ac3ff8141098a 0x8ec40b88070462) (w 0x138c40684e91012 0x205c3cf83cb09d6 0x3042758801100e 0x1dc00e823b0472)))) (q (q (q (w 0x1614467401d80ea 0x2b9c2c640c1919a 0x195c36786b7191a 0x24d42af80108283) (w 0x27c054807d0106 0x308402f803305b2 0x18bc3ab89b880fb 0x254c2ee895108c6)) (q (w 0x239c25783af07ee 0x19ac46b88c511c2 0x2e427684e705fa 0x95c2a6408380ee) (w 0x54e09b81410066 0x139c17f83030f5a 0x158431841798b4a 0xacc0bc83af0bba))) (q (q (w 0x66437581a1066e 0x5e617e866b0cae 0x1fe43dc82b302a5 0x1bac0cc81a1066e) (w 0x19ac0bc88710cae 0x1fe20a9c5a505fa 0x54c03b41798332 0x6be0d78c2e82a7)) (q (w 0x230c09b807d007d 0x8c40d787b902f2 0x20c03b81530472 0x20e08287f680fb) (w 0x41617f82bd11e9 0x195c37589dd066d 0x54e05c82fd0cd6 0x6643758083066d))))) (q (q (q (q (w 0x10b2041c66b0cae 0xaf46d287b70aae 0x19142c1885f0282 0x68419b8105095e) (w 0x195c4a886eb0f02 0xbf43358083026e 0xaf4093408389ce 0x19ac04188711256)) (q (w 0x33408a408385fa 0xcc0ee8367020b 0x8e445587ab0816 0x13ec0cc84630fd2) (w 0x160c2dc8b0f07da 0x26ac3c08645029e 0x235c257897f12a2 0x239c11882fd0cd6))) (q (q (w 0x1dc03e81530106 0x97c273801d00ea 0x1efc2468b6e80fb 0x29bc46e88df0ab6) (w 0x217c1fb8dc70c16 0x12bc4c588c511c2 0x182c42f408385fa 0xf5c054412791ba)) (q (w 0x95c29885a107a2 0x1e8c16c842f0066 0x5ec12b87aa82a7 0x49c4c581a102a6) (w 0x54c05c808282a7 0x1dc03e88d711ce 0x97c27384ed003a 0xc7c52b407d808e)))) (q (q (q (w 0x1f603e801d008e 0xebc2ee847f15d1 0x13ac271880d103a 0x412041c66b05fa) (w 0xcc0ee8367129a 0x205c2db8b0f0776 0x2a5c3ee82310e02 0x6644c983371746)) (q (w 0xaf42f485e70436 0x19142c180831036 0x25444d586eb0f02 0x121c1d7897f0cae) (w 0x201c17e866b103a 0x1ffc40888050ff6 0x13a440484e3101a 0x1dc2758d2109d6))) (q (q (w 0x68c4f3408380ea 0x13ac40087ff0106 0x1f600e807500fa 0x20e5688b390ee1) (w 0x5f432b806313b5 0xab415782f1035a 0x2e6073866b059a 0x20c5298a8d1895)) (q (w 0xbbc0e9851302fa 0xabc6b2813704e2 0x2d7c19384011482 0x2e4118823b059a) (w 0x202c27684e701ce 0x1f400e807500ee 0xabc0e884468107 0x202c0738401059a))))))))) (q (q (q (q (q (q (q (q (w 0x7403a8083063e 0x51a041c04700fa 0x2074243881b1ae2 0x138c07682fd097a) (w 0x13ac4008d2109d6 0x1f400e80750106 0x20e51f88dc803b 0xb441568271027d)) (q (w 0x2e144c440b981ce 0x2e640580e70172 0x41640d86031025 0x13ac07684bd170a) (w 0x7403e80750172 0x20042758046803b 0x34ea00ec075003a 0x12b4286407d83da))) (q (q (w 0x340a05cc9530a96 0xfbc24b413f9a1e 0x16c20a3c4fb0c8a 0x323205cc3f70172) (w 0x54e0f683ab051a 0x38404f805b0e41 0xcc31282ad00c6 0xeac12e82cd16be)) (q (w 0x166c18440e185fa 0x324464741798c92 0x17f42ea417b84ca 0xb7402341a38ba6) (w 0x99440c41af803a 0x3841b387ff08ea 0x21242c18d9b161e 0x201c0f683ab0532)))) (q (q (q (w 0x138c40687951556 0x13ac17e84e91012 0x5ec5b640e1943e 0x20443fd82bd0482) (w 0x5ec1e587fe82f7 0x206c070881502f7 0x8e426288170f3e 0x201c07f82310476)) (q (w 0x195c34186cf0d6e 0xbf4275879512b6 0x54c64f87fe81c3 0x54e159865703da) (w 0x5e43df85131a5d 0x2e20bcc47f13d2 0x171c40b81e508c6 0x1ffc07683cb193e))) (q (q (w 0x5e440d82bd0582 0x264c1598153102a 0xb7417e80e1066e 0x204440287fb100e) (w 0x25443ab86570dd6 0x13a440484e3101a 0x134a05cc66b09d6 0x194c5878449083e)) (q (w 0xa6440a40e18c9e 0x287c07085830b2e 0x8ec11c88170f3e 0x38640688070462) (w 0x108c40d84650c3d 0x141c292871519b6 0x2cc40986791466 0x107c58c84a10aba))))) (q (q (q (q (w 0x194c28285dd0952 0x160c2b981ad0c9e 0xe94646807300f2 0x20540f689910532) (w 0x20143fd880705ba 0x195c35b897f0e3a 0x1e5455589510ee6 0x1714282809282a7)) (q (w 0x193c32985dd099e 0x16cc40b847b0b06 0x1ffc099881904ca 0x2024403866b097a) (w 0x4ce27584e309d2 0x165c32981c50ff9 0x15c2fc4179900e 0x160c2a2864f1026))) (q (q (w 0x205c1fb847b0b62 0x54c099881b02f2 0x2e407081990fba 0x1adc4bf870b05ba) (w 0x2aac4a887570cae 0x20343c987690f2a 0x13a4404866b09c6 0x14142ec40b989d6)) (q (w 0x15cc20d85c104ba 0x7b41d28b190756 0x3862ee87951556 0x53c2b0817b1035) (w 0x8ec11c88170f3e 0x1b3c35b880701fe 0x1e544ad86570d06 0xc141d780e1102a)))) (q (q (q (w 0x138c4068487103a 0x13ac33584e91012 0x1ffc0f28c9e8267 0x187415e8a97028e) (w 0xa1c34a881b0436 0x3840998b3d0566 0x121c18283af0bba 0x26ac3c080b9103a)) (q (w 0x20344bf865712a2 0x1fec40288111012 0x6bc27584e909c6 0x7403a80770cd6) (w 0x15cc3a285b08173 0x205c282854307ee 0x13143ac81a30c5e 0x1e7a070c66b0be2))) (q (q (w 0x8ec11c8817165a 0x38440e87030462 0x204c40c81ed074a 0x182c304847f102a) (w 0xb743ff89e70512 0x20342748809100e 0x204a070c4eb09c6 0x13ac40d860317b6)) (q (w 0x6bc07084bd01c2 0x1d403b801d0172 0x2e62a981ea803b 0x165c070cc310125) (w 0x1d400e8dc08267 0x1d60e88112803b 0x12c432889a10fc9 0x32f20a3c6390952)))))) (q (q (q (q (q (w 0x13a4449414f803a 0x7b41118caf02f3 0x182c32b86b70362 0x228426b827c82f7) (w 0x160c2ce856d0a0e 0x227c1f685b90b76 0xf6421483e30462 0x22446578895074a)) (q (w 0x223c44984e909c6 0x1e54555897f0e16 0x10dc1d741af8c16 0x19b417c89e305fa) (w 0x7bc059811707de 0xf8c1c2836d03c6 0xf9c1118b1b1662 0x22446578895074a))) (q (q (w 0x229444984e909c6 0x1adc0bd8873035e 0x25fc32b870b0e3a 0x182c44688251132) (w 0x5ee44e88390362 0x22540d7c4e31125 0x226c371817a838b 0xe84214889e82f7)) (q (w 0x28520f2c5811522 0x333c515421588fe 0x144c2978543042a 0x224444d81e50a0a) (w 0xdb4092421589d2 0xf8c1f3895907e6 0x1c5a092c4af1662 0xe241ee84fb125e)))) (q (q (q (w 0x160c29785330b7e 0x16042be85050a26 0x12bc09283a10746 0x78c1038215114a) (w 0x22541ec82230462 0x13a42718891195e 0x1adc3c0895b1126 0x1e54385871d1356)) (q (w 0x22644bf865712a2 0x200c44b888d104a 0x215c44d81b10c16 0x53c44b817b0ad2) (w 0x49600e88571072 0x13bc01fc47f007d 0x199c44f8a21035e 0x53c0928179112e))) (q (q (w 0x16542774125803a 0x7140a78125092a 0x11fc3c1417b803a 0x71424a84ef035f) (w 0x81e00e814f024a 0x71210ccbc707cd 0x25fc3858219074a 0x2244092820713f2)) (q (w 0x7441c814f195e 0xfb42c18c2c840f 0x10a41f1856d113e 0x25fc3ca870b1556) (w 0xe94277859513f2 0x32bc4488897092a 0x53c10381c50a0a 0x7441c889d024a))))) (q (q (q (q (w 0x129a103c01d02f2 0x1c2c3ab821917fa 0x224441c897f12a2 0x8942ab889e844b) (w 0x88c0d6853b0a86 0x8641d0858103c6 0x25fc38588911072 0x326a112c6570d6e)) (q (w 0x4720cec19d04ae 0x171417681750bc6 0x305a08ec2650256 0x126c3f285c91342) (w 0x200c0ba8185022e 0x25fc3408839195e 0x8e643987930ed2 0x86c1c48b25028d))) (q (q (w 0x19e437f836f08d6 0x47411c80d901b6 0x22344128899074e 0x32bc4488803112e) (w 0x25fc4d586811072 0x25443b986570d06 0x71431c87930ed2 0x227c1fb842907ca)) (q (w 0x224428f8897033a 0x1c2c4518839195e 0xa5a06cc8a112fe 0xbdc08b817501b6) (w 0x12bc1d7821b05fa 0x25fc4d5871d0d02 0x99443981c50bbe 0x22942ef85c504ba)))) (q (q (q (w 0x141428788a101b2 0x22643c98769044a 0x200c42b8897104a 0x228c41c8caf1122) (w 0x740a7817b13f2 0x740bc8207024a 0x2e60d780b881b3 0x28843df847f1125)) (q (w 0x36600e812501b2 0x7406c84bd1125 0x47665e8cae81b7 0xf2c3d341259072) (w 0xf8c21483f9113e 0x22541d287950e12 0x2244447889309c6 0x228c44b81250c06))) (q (q (w 0x36444d889d01b6 0x49600e8179003a 0x22942c185df16cd 0x2e7438581e50af6) (w 0x78c1488222828f 0x225420686b7028e 0x13ac27180ed195e 0x181c06d88a31126)) (q (w 0x36444b88a10a26 0x224409288391136 0x179c5b24147803a 0x2bc2be8ac90b06) (w 0x86c24f83a10746 0x85445284af1662 0x4ac11881e302ea 0x6b443982210446))))))) (q (q (q (q (q (q (w 0x22646a082af04e2 0x13ac40180ed0b7e 0x1c8c44984e3112a 0x256c38489cf12a2) (w 0x1a045aa8a0b0f2a 0xb3444d860312fe 0x228c08e88911072 0x20e444b814701b6)) (q (w 0x36e092801d01b2 0x36a08ec1850fc9 0x2e7a06dc01d02f2 0xb84449412583da) (w 0x288444b8667113e 0x36e00e80d901b6 0x36a00ec01d1125 0x36e06c80ed1aca))) (q (q (w 0x36a0a3c4b115bd 0x7606c801d059a 0xe206cc9c30c7d 0x2e5c4cf40db93e2) (w 0x18243ff414f81b6 0x181c43341799032 0x364c436417b8c12 0x994092417b82f6)) (q (w 0x1ec0d88a6a833b 0x21b448988d11236 0x22020e2c8871032 0x32ac66a8dc907b2) (w 0x8c412a82530662 0x195c35b834103cb 0x13ac0bd87950e12 0x32e2103c0db13e2)))) (q (q (q (w 0x7b42c1887d063a 0x362428385730ada 0x81c47e890111f6 0x12545aa8ab5029e) (w 0x53e0bd8077003a 0x23bc17e82650755 0xbfc19e887b11e6 0x3722103c16b09ce)) (q (w 0x6143f1421580f6 0x8e60d88cd6844b 0x23bc43088ed0a86 0xc0e284e3133e) (w 0x1cd435b89f1040e 0x1dc00e87930cae 0xa120c14f02f6 0x8c46d1825f89c6))) (q (q (w 0x7412089f10682 0x4920a7c14f00ee 0x1d3440b82418d06 0xe9406d857309d6) (w 0x9940f68507119e 0x23c213ec66710d6 0x221413e827f84be 0x244448c89f10cce)) (q (w 0x9f63338d8d1242 0x13ac3a682411035 0x234c1d280db0ae6 0x289413285070cc6) (w 0xa3e12f88f4850f 0x198c4448a77050e 0x28dc48e892713e2 0x1dc00e866304fa))))) (q (q (q (q (w 0x27c443e414f829e 0x1d34120880e84fb 0x36c143c57309d6 0x7b428388c9074a) (w 0x9f46df886304ca 0x53c47e890111f6 0xa06dc077003a 0x3684487414f89d6)) (q (w 0x15ca13ec88310d2 0x21fc00c83a503ce 0xd14133826110ee 0xec414f8c8f0546) (w 0x2ad43c9867d0362 0x217200cc50716aa 0x141c00c885500fa 0x219a00ccb55156a))) (q (q (w 0x644408813033a 0x19f40a781c504fa 0x1adc5aa89bb0f26 0xe200cc17b0cae) (w 0x6c4647887b09c6 0x1f412f886080fb 0x1f412f88ec80fb 0x1adc00c814f038a)) (q (w 0x5ec3c986570cfa 0x7416980da8033 0x36e275821680fb 0x141c519807b1199) (w 0x150c118852f07b2 0x36c277899f0682 0x5ec3c98735092a 0x138c10b41c58362)))) (q (q (q (w 0x85a13ec8ef04c3 0x141c2978543133e 0x1cd40d881c504fa 0x21820e2c17b0f26) (w 0x141c2b983a504c2 0x215442e886903da 0x5ec5aa8ab5038a 0x6c45798c8c838b)) (q (w 0x221c436891b03da 0x7160bd81c5042f 0xa461328c130755 0x2204433890f1226) (w 0x304c1d7429d82f6 0x247448f85df04fa 0x15cc24d85c88547 0x1da40f6826516fa))) (q (q (w 0xaf65aa8ab50f26 0xa5c2b980b10b89 0xe9415c861b095e 0x208c444888b06da) (w 0x282c3b482bd10ee 0xe241a28b55156a 0x141c29785190762 0x2c60d887930e6a)) (q (w 0xa942e2817314cd 0x7b4132822316fa 0x1adc3c987690cfa 0x138c09141738cae) (w 0x2c4103817310f6 0x2c60d882a30a0e 0xbfc0d9807b0445 0xe941d4828104d2)))))) (q (q (q (q (q (w 0x15bc2b985c50b16 0x21c40f685070bbe 0x216442e886910de 0x1da4058885510ca) (w 0x1adc5aa8ab50f26 0x71400c82170cae 0x205200cc17b053a 0x1fc446f84eb030a)) (q (w 0x23bc27188de8163 0x6ce4288c3682e7 0x1cd40d88cd70161 0x2f3c43041c58f26) (w 0x217c27584e30ffe 0x217443488710fc2 0x7165aa8a0b038a 0x2f3c40984eb11b9))) (q (q (w 0x23b427188dc842f 0x243c48b87ef042e 0x2d5450581c51196 0x2f3c47941c582f6) (w 0x238c27584e31032 0x24a43fa8b551416 0x150c0e288d11236 0x5ec03b8c350366)) (q (w 0x45c14b88c4842f 0x32340a08017034a 0x13ac1a0823107b2 0x9a60d88b551416) (w 0x353c2c481470ff1 0x7bc33c82f916d2 0x107408b81a503c6 0x12842b9856d0166)))) (q (q (q (w 0x282c1b683a51632 0xd142838b55156a 0x6143f34281958e 0xa0414ec809052f) (w 0xec45b08ac704d2 0x13ac61742698362 0x23841f583d88503 0x239c2a2807b150a)) (q (w 0x239440587e91a6e 0x99c0f342a38a86 0x1ec2e283150446 0x336440685df0c86) (w 0x138c47a88f70fd6 0x1e0428c836d0546 0x1adc3c9876912a2 0xec41a285070cae))) (q (q (w 0x23120f3c2810362 0x9a40f382679b06 0x2d840d883b10712 0xbf421041e78a32) (w 0x12ec2e2864304ba 0x21bc43887e10bbe 0x71410b850703ce 0x1e4c3b489510f02)) (q (w 0x645b080b102f6 0x2c603b801d00fa 0x177c25d8c130c85 0x2c448a89170fde) (w 0x85c0bd89510f02 0x1dc03e801916c2 0x2bcc0a040b1803a 0x2f3c2508819022e))))) (q (q (q (q (w 0x282c5b087f5074a 0x138c471414196aa 0x12ec0a081c591e6 0x246c49487f50362) (w 0x2c4436891311a2 0x1dc00e801916c2 0x74169807d02f6 0x78c18d8c388033)) (q (w 0x2f3c2b9887d0fda 0x203c4748d89057a 0x13ac2718a0b156a 0x241428388d916aa) (w 0x23f4431890111f6 0x1dc00e80191192 0x207200cc07d02f6 0x15cc275874d0482))) (q (q (w 0x7b428383a50246 0x2c6438888b04ca 0x2c6058826111ed 0x51c47384eb1039) (w 0x138c47341418cba 0x1ce438e814111ee 0x6cc3fc85430a5e 0x6c428380b1186a)) (q (w 0x245c49488d5123e 0xb5c0bd865d10e2 0xa1c46c40b186ee 0x9940f68507074a) (w 0x2a1c2e241419b7e 0x21340f1863b022e 0xe9425b85730ada 0x1c7455a8a691b7e)))) (q (q (q (w 0x150c29787390e66 0x21f461a81b30fda 0x24140d885070282 0x23f4431890111f6) (w 0xddc16b80b11192 0x740bd807d0032 0x94c19f401980ee 0x1f60c782fd0f62)) (q (w 0x53c40a812b1756 0x21a4304888304ca 0x2c412f88ee8163 0x58c06685fa8163) (w 0x2d4419082d70ca2 0x6ce1908bfe8283 0x1f7440084b1084d 0x51c0ce87e283cf))) (q (q (w 0xe940a781b303ce 0x282c4dd8077003a 0x6b4647419d96aa 0x2d4420f82b30aba) (w 0x2df408b84e50282 0x21dc45381ed04ca 0x2c400c8515033a 0x1e4c33e8495003a)) (q (w 0x51c3f0414180ee 0x217459387ff0366 0x2c45aa8a0b0282 0x11fc4254141803a) (w 0x1804304803910de 0x50600e80190282 0x34c08b8c9702f9 0x323c6bd8b7d035a)))))))) (q (q (q (w 0x21ec15981ed04ca 0x145427584e7040e 0x20020cec7930cfa 0x85e3f18207830a) (w 0x85c120c2d30521 0x2c400c819d0366 0x2c603b8141003a 0x2c417f81b31855)) (q (w 0x2182058c141003a 0x182401c819d89c6 0x2ac2058c1410162 0x13ac40a812b00fa) (w 0x26ec44188690246 0x90403b407d96aa 0x85e03d82188283 0x200443b8077074a))) (q (q (w 0x1c2400e80db0282 0x25645f540db8f2a 0x217443883a5095e 0x282c03e80db10aa) (w 0x6428a801d16aa 0x25c195407d8162 0x12bc04bc5dd0a86 0x21c416b8695133e)) (w 0x48c437885d10d2 0x7403e86010c12 0x1f605880190a3e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123159665131702),(12,599233709661082702342734069913),(14,123158188638361),(27,954875284208885897),(28,14362820790),(31,136905372655769),(32,1139543212648169648),(33,69292378558581835830669461811630661663),(35,14362869946),(43,1094503917570736158),(44,8966180598543021457582),(48,8117486230120816607376),(52,12322888955985366491143),(56,1049457470702010516),(58,972878685790216342),(59,1425454),(62,2698708710540205917452327474146925359181602907),(65,133056343752823),(69,842269899086880907),(72,927837191354318991),(73,8707921672962785788108),(75,338961949786877708266147800902465089036342),(77,14362820753),(81,104576031414278396255363103),(86,1085496716571312273),(88,2821373699829765942384426116308639181356032097),(91,7969948304129068834952),(92,75264524642109966691877017),(94,9335174016363987927223),(96,8855491110951476633678),(108,12802616916633994494044),(110,16174817433),(111,716158662683549838),(112,8892393622247847968974),(126,1085484072456175761),(130,1117019162029252638),(132,2312358120432819174024336059219974),(140,15101247518),(141,9187577560622870315190),(142,864776896872185887),(143,846779546028187787),(145,138552827920566),(146,94904624852840169098043423),(147,126458199982199),(148,58639839069355527435075730),(152,1338782645162543749576811622776838),(153,9335137998015014060238),(154,108203214755541699263062089),(159,9187514501428571168935),(160,3914935902884579202387905100603447),(162,981886983952629915),(163,104576031436796394391986205),(167,123157786050719),(169,1551060604119029484030397381546161677516670831566013194270),(179,9335174031211019190460),(182,11585037196439035723823),(184,1139543209359646895),(185,15704342618),(187,136355683942519),(188,1089971175985963038),(189,133056343490679),(201,711654507393826841),(205,1008885487811174425),(206,118209714536502),(209,1099011914909302966),(213,1819509228529090594),(215,1121523315976626329),(217,139101174210713),(218,827043686533867342118183862342),(219,1324114369164140550),(225,127008761372807),(226,16241279066),(242,249956060449587949265942858454224758483835962190946351),(243,3772919422484454741952552772386846),(244,136903694819512),(245,75264192600716640456917186),(248,1094478076094898330),(249,10994520702001000833034),(250,10994736874783114616842),(251,828746454143238289),(259,837756398619541533),(261,132506654998704),(264,7158165463547868733606),(266,6125867125761139624501539877806111),(267,100953829351440541362282527),(269,106390195037559124419797065),(274,837755299107913759),(279,8892326058356624605360),(281,1121528812058198169),(283,8523269561548874842287),(284,886400735683243987683269599279),(286,6862837375892594237487),(287,123616834470152191827386402),(290,7896030706402270986374),(303,123160000676022),(304,1135030266098041014),(307,13825163342),(309,34458075451054643992690706),(310,6715263414508972548150),(318,76170960720856717403701338),(319,8855446063963911880794),(324,1058432781837066270),(327,9150593969143264772186),(329,1683603422718953213516427619811334),(330,307042983687564127608225759266),(331,927827291655487519),(332,109411771653779054783848495),(334,927828395126693966),(346,15503999161),(349,38690090871220856651644976),(367,1089973376754573487),(370,4722897966456124293162),(383,100061598367774),(395,11745239175),(396,32340979549718945017839630),(408,1080977169931051089),(417,940907276197679305637558452284),(421,3652689537965578338310),(428,1094503917571203273),(440,136904701427878),(443,138555109933185),(444,138553499058305),(446,963883583378350214),(447,1035941177416278150),(448,492784367256134196807853859012963744432142),(451,104576031409769848825667615),(453,1080987064529297504),(457,1139543212648358081),(469,38689980141187678482087983),(470,963873135131844742),(471,38690238445175095192936508),(473,136905372590225),(474,1116992773347090489),(475,1116998270905163831),(476,981897982156300426),(479,1116992773615968284),(481,100617059180686),(482,297137347494842340577020051490),(492,4722830383871055749134),(493,139104933011672),(495,767570884840394081645648723983),(496,12322906976431257542726),(504,13577366650333038239821),(510,117658348552289),(511,7674543672329405292680),(513,72846340956976084891861126),(515,76473745654665222677012674),(516,1013426478418247825),(518,237503102525555),(522,1135039056150757441),(527,1139532215182966941),(528,1053945679448522926),(532,12322934001327489499150),(535,136905372827793),(543,9187573052624927908041),(546,132505111437488),(551,783713207050838062),(553,309519165923820841466545766479),(558,76171514204269011489194167),(563,1581117),(566,111225787599529900205940815),(569,1121515618656944322),(572,1013431426757107740),(574,15637799054),(576,9298140877039728304144),(577,1013429226861772953),(578,134702188167317),(579,9298140884736309698590),(580,569517707998579937309006938246),(588,1085494518957662409),(594,9335174031210683580598),(602,70730203804397573748940867),(607,117660630130785),(608,139101174210617),(611,6604510904015535955994),(618,1135030266232520860),(619,1139544311555875029),(635,4722884429816101527578),(645,194621209362531),(648,132506990739623),(649,16242229475),(650,16242262243),(666,136905574113473),(667,14020088512500852293692),(668,1044962122311344343),(670,1044962122311188519),(675,297140974714950986839901093940),(676,127008761372883),(680,74054676273596627674144904),(682,8117490716677812420753),(699,7674750854955567030412),(707,9150639005139001606187),(712,121510599155912),(713,2515288693821595292415957181939756),(729,1139547611096924190),(739,972878135094853777),(758,1139516821147566234),(759,292170473846255545673081602062),(761,16711688380),(785,4722911483303528431672),(789,73450914551752541345341574),(790,8486511180284925698087),(811,28992077942),(822,14351864145614343323654),(823,1360184397399408678),(824,63143380649671485436735053397175795772),(828,15089733908562725388294),(829,1842027226665943074),(830,3449143),(831,3481969),(832,3514655),(833,3547451),(834,2596457948433337581060219975884860),(842,1121530462063755417),(844,1769969632628015138),(847,14499591248083033849922),(849,846779546028261515),(851,96768768688167),(853,3350827),(857,20335034486),(859,3547439),(862,5829855740962542395422),(864,11437526296992653131814),(871,3547447),(881,15705358563),(885,3547457),(886,4722897938415691907094),(887,711652310518054929),(890,3318091),(891,601710194387062244390360170690),(892,972895731105456151),(898,12953510064),(900,3481935),(901,3514703),(904,1058449279075721355),(905,124804368777350),(908,130307833077937),(910,3514715),(912,711649014735487006),(914,1121529913046393045),(915,128106058186928),(917,1035908187906162790),(920,132506990731457),(922,3449191),(927,139101174366365),(928,163354646046384696539016463816118745096239),(935,132504104698001),(938,1089951383434608754),(943,4612217505313006092368),(944,1094477525197996179),(946,13356465085861937504303),(947,2393611570080244419214960895541286),(948,3449203),(950,27808651491856696255627278),(955,1008893184392568857),(956,121510196502728),(957,4722911483302723125304),(958,1116972981198831736),(959,1053922586415644778),(961,136904701657304),(962,7674534665130284777607),(968,4722929497701501075516),(969,28186771574),(970,28455207030),(972,11806479192865622130736),(1039,73449401725068866288173190),(1050,1562782060006162458),(1054,138554908754137),(1055,2974031),(1059,711654513232846878),(1061,136904701575361),(1062,12765628834750780792858),(1065,12765583798204147130397),(1069,819735405792378934),(1118,309521584218222466937884713040),(1174,8264925050529462878257),(1175,63145469524914422804438884659992690768),(1176,13208413754460270772294),(1177,12322934001327489499206),(1178,121510599205058),(1179,13208413749512468447302),(1180,1080950779504500801),(1181,1080987066475348033),(1182,1035914782559707201),(1184,2941231),(1185,9150621011627119288416),(1186,1116979577060335681),(1187,6420237140058287759494),(1188,3449209),(1189,1094503917638443206),(1190,977399330331181209),(1191,12953510063),(1192,27717009526),(1193,4353940561485835731023),(1194,4612231011162810408985),(1196,12765561280205473407007),(1198,134704335896755),(1199,100617260687510),(1200,1080947480969617473),(1201,25301090422),(1203,544999334170386520),(1204,972861642218995769),(1207,15839617219),(1208,1053929181337624641),(1209,972878686461304982),(1210,3547423),(1211,1058448728514674830),(1212,11142297321521979711530),(1213,309519165923712734181814820878),(1214,8855419025868775497821),(1215,28723642486),(1217,2482463),(1219,126458199482487),(1221,136353804632183),(1222,136354878374007),(1223,11142315338119512449038),(1224,747772005199160331514836926478),(1225,123155906691137),(1226,8965991420966902775942),(1227,2842959),(1228,51513710416536266725746101328833404955),(1230,1139543212648366288),(1231,1121523864993988761),(1232,851266649557827642),(1233,1121530463808848073),(1234,117657543196806),(1236,6973580914923319853086),(1237,3514721),(1238,22482518134),(1239,16174817464),(1242,3383643),(1243,2892123),(1245,3416379),(1248,9298212923638247186507),(1249,3121499),(1250,864771402066083904),(1251,1008886590141939808),(1252,837749804301860922),(1255,3481903),(1256,316932297315487604913977212942),(1257,1117005969500332110),(1259,511825890460695956644882892534924610175072),(1262,1117010368218447929),(1263,3416445),(1264,9150593972441799458873),(1265,14315123807345938333762),(1267,1116992773750186014),(1270,136903694680231),(1273,67706745750898610778406958),(1274,1058448728581857446),(1275,1062978718233223343),(1276,1116998272918937664),(1277,1117015865104982112),(1278,1085473625686343855),(1279,2580791),(1280,1139547611231699122),(1282,3383631),(1283,8633923006042299809963),(1285,3416411),(1286,138555109851265),(1287,1134993976173994014),(1288,136352327803005),(1289,9298280537558256320614),(1292,15200693639618629533776),(1293,1117015863494451230),(1294,136355549806721),(1296,136354475802753),(1297,132506654916783),(1298,1117015865105063990),(1299,136903694753976),(1300,1121520015226888345),(1302,15503745190),(1306,8634085096041432768608),(1307,1117019166458519654),(1308,842269899086766219),(1310,106114617491598),(1313,132505715417264),(1314,1135030266030686301),(1315,96768768655499),(1316,1116996074097524888),(1317,3383659),(1318,1008919579114848334),(1321,1135039612953886896),(1322,1135039612953501872),(1327,247607957051759257103510880262),(1328,1053967119858139311),(1329,1008885487810895901),(1330,13872496542762679066649),(1331,9298275992726473170974),(1334,828749753080815751),(1335,37783101309053563100954672),(1337,93696104915636708130045999),(1339,9150422825756194070571),(1340,309521584144435491191459954722),(1341,1008889885857407005),(1342,8892380082307343507486),(1343,1089973376754573478),(1345,7600923318221502128187),(1348,129207784136843),(1350,129207784038539),(1353,13651694061332678328370),(1355,517250467903359839220105896527952827875362),(1356,7084261359569871495198),(1358,1116999922856960055),(1359,1008892084880662553),(1360,711654512695975966),(1362,1008893187614048281),(1363,1139547607875936432),(1364,12953264177),(1365,3481963),(1367,102816082411659),(1368,11585073225236054728730),(1370,3416427),(1371,96768767647783),(1374,139102985756733),(1375,977391632407462054),(1378,117657408643097),(1380,34458075586179676921987090),(1381,1139544860908855483),(1382,7464553198301734487226637532143696),(1383,905332938857906342),(1385,14020088508102268911676),(1387,13577366650333239574576),(1388,16175169744),(1389,1103501219409182857),(1391,104576031414278396255133725),(1393,873790147065430154),(1394,9298280542512233455817),(1396,16712106200),(1397,1058442130840871051),(1398,1914089222441615402),(1400,684627416971264024),(1401,12953518129),(1403,136355885326525),(1404,1581244),(1405,1094477526070509718),(1406,136905573728361),(1407,8966176068551893532811),(1409,1035945565730758695),(1411,972895729361297543),(1412,977398780709625990),(1413,133605831188693),(1414,136905573982409),(1415,132506990485680),(1416,111225898334040836526579789),(1417,1094498968359362743),(1418,1094503917571096746),(1419,563016481593032760),(1420,38689980141205272815878223),(1421,4612217496515839148106),(1422,2028466290842674116885172300431366),(1424,138554371817693),(1425,100617193570454),(1429,13356005721448725102666),(1431,9298244509318241820880),(1432,12765709902292852490266),(1434,1099011914909311159),(1440,18136064199188363872485390),(1442,13577312604388730871887),(1444,132506655146167),(1445,12953518225),(1448,139101174431901),(1450,27918336118),(1451,9298276039463033012434),(1455,12282175623),(1456,106115422945437),(1457,25569525878),(1458,4722929497702038077532),(1459,38690238445175095931183195),(1460,15052993570294320398402),(1461,15827882929327587393616),(1465,1094477526137757862),(1466,1013431425616593053),(1467,73450914385104509913620614),(1468,837769598262952107),(1469,1121530462130938039),(1470,4722897940064623738906),(1471,12953452697),(1473,15637946544),(1476,136904768684215),(1479,1085489020191482032),(1481,1135044011470176432),(1482,15503999174),(1484,1139547611231781084),(1485,1085495067438227601),(1492,58639839069350577686372486),(1493,4722897940614983598106),(1494,138554573168861),(1495,2454431560583041301546289728946210),(1496,9298240006267967611082),(1499,539798683541831705747122258066),(1502,109411771653769707727052827),(1503,139104395854029),(1504,133605831123122),(1508,9187573055923462799573),(1510,23287824502),(1511,104576695564619044209549341),(1514,968373981952786457),(1517,127008022913177),(1520,38690238445173446596591676),(1522,76171514199766513923891408),(1524,1139540462862344379),(1525,12214255646),(1527,12952510513),(1533,12952477745),(1535,12953551001),(1536,127006881423459),(1538,12214550582),(1539,138554573152451),(1541,7158129430352400441490),(1542,2271899778577775247328590166507564),(1543,309519165997517732023196090402),(1544,13577600845760602898512),(1546,133605831155925),(1548,106115490046105),(1549,12953550897),(1550,792729752825897095),(1552,1121515617918664857),(1553,819742000110116918),(1554,136902151110809),(1555,136902151209113),(1561,819738701575233590),(1562,1121502422637977753),(1563,1121523865061171353),(1564,1089974476467519658),(1567,819738701575143455),(1571,8633913992245169733770),(1572,127558852821167),(1573,8670987648019868237962),(1574,12953264273),(1576,990895282651816076),(1577,1049453074198962316),(1581,896342341883292443312474710090),(1582,127005405601962),(1584,132505983910093),(1585,1008893188419354689),(1590,896344759033901351275193958474),(1591,134706416558269),(1592,8966135548799832473746),(1594,1040432681274695830),(1597,8634085085593119088683),(1599,8634085135073625366571),(1602,1364623676401926186),(1604,927825092632232001),(1605,616559428347343398083389521968),(1606,4722897934017108459558),(1607,93696104969681552993083430),(1609,100615985488010),(1610,18136064235225958058344462),(1611,8523413693231168536719),(1613,123158188507280),(1617,968374537145409671),(1618,11585118260682304167978),(1619,1135039063265132714),(1621,927828394320977935),(1623,7600923336362504347663),(1624,8929021365024385925136),(1625,7158183480145401471146),(1626,9150688559029829476539),(1629,1135043461848514738),(1630,12886204480),(1631,8523413693231168536710),(1632,1094503917638443174),(1633,12416573610),(1635,1058442681200525451),(1636,107213055213706),(1637,8892375602350840627376),(1638,8264979100320718872634),(1639,1139543212648366256),(1641,309521584144385946649568313378),(1644,1135026963334570077),(1646,12953444505),(1649,97318524502158),(1651,869297544769175709),(1652,71032730812578761746538634),(1653,1058470170803527855),(1654,16711688368),(1655,1139544862251368636),(1656,76171219011303095710113963),(1658,56523776109114665687195678),(1659,7158124910808176648326),(1660,96218677125255),(1664,9335115465721481019580),(1666,1135044011536875687),(1667,8265100726655300206736),(1668,1053944579198673062),(1669,128655344214191),(1670,9298086833846011830353),(1672,1139516821147680944),(1673,13355929156955920621615),(1674,1121528814205984944),(1675,864778000075071518),(1676,711652310518341662),(1679,981899631557959818),(1683,864774697848930321),(1684,7158129430351393734795),(1687,1062978719843827886),(1688,8265069165717538734161),(1689,12765628834200420999194),(1692,73148646203360733948010630),(1694,8043492070650799120522),(1695,846779546229465235),(1696,968375087236792473),(1697,9298276039463032807607),(1699,106115490054319),(1700,136902151209135),(1701,930969599633477189230731780152),(1702,8670843516337842946223),(1703,8265010643666361106462),(1704,106115422879901),(1705,1094478076094898346),(1707,8634121186418619629703),(1708,101167351849095),(1710,616562149648323484972597002374),(1711,9298262511619103187123),(1712,128104850079910),(1713,968375087236792467),(1716,1040455773166289047),(1717,4612231018861204045884),(1719,4929066279031579953558946801221658),(1721,1094501713648107550),(1722,1135044011537268920),(1723,1135044011537260737),(1725,93696104969681552993083414),(1728,100617059246230),(1729,14429143118),(1730,8486430115490425069607),(1731,1139547611231748280),(1732,8265123242997524987979),(1734,16712081601),(1736,1139516821147631786),(1741,711654509138894875),(1742,69518842685763405895426071),(1743,123154966241305),(1747,1053929183887835233),(1749,233104854663281),(1750,8265006132368206061703),(1751,1008889885857685535),(1752,1008893188150919233),(1756,968380582781444234),(1757,15033688160),(1758,15034179680),(1759,15033172058),(1760,15033171998),(1763,133055269232695),(1764,747786514375139103323181146126),(1766,114358941237388),(1767,106115489980561),(1768,138555110088899),(1769,1099011913835569335),(1771,27808651491857247890653210),(1777,837770698042949747),(1785,1121530462734844057),(1788,136904701657263),(1796,4722929497702038077500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x740a0826110f5 0x36e058807d04fa 0xf941f680a704d9 0x32fc64b8369003e) (w 0x88c11881ad0a82 0x7b403d84e3043e 0x215442e82ff10c2 0x1adc384827d01b6)) (q (w 0x145403b86570f2a 0x36e03e80b10032 0x36c304819d0245 0x2ffa03ec0b100fa) (w 0x182460240b1863a 0x1f4058801c81b7 0x35ac6bb891c8283 0x237a0cec91f05fa))) (q (q (w 0x78c61c421989d6 0x1ec19f8231043e 0x12bc0ce8219102a 0x182448f86570d6e) (w 0x5ce466817310d2 0x239c3388d6b11c9 0x125417e831b19b2 0x13ac5ff89510f02)) (q (w 0x85c6a7419d8a3e 0xe9403b801d17fe 0x5cc0ce87950e12 0x145400c807d0282) (w 0x2ffa10bc01d00ee 0x85c14e42198636 0x1dc0a08173033a 0x7400c807d0432)))) (q (q (q (w 0x1a5404b899e833b 0x2174438885f05ae 0x674300860910de 0x5cc28f849519b2) (w 0x1f410c80770282 0x23d204bc01d0032 0x2b4c6b588f10172 0x23dc4578cd905fa)) (q (w 0x67610c84e717fe 0x8840d681d90a75 0x353c03d8b7f0462 0x1adc00e807717fe) (w 0x1e040ce82670cae 0x25c06d801d12a2 0x7403e814102e6 0x1f600c851500ee))) (q (q (w 0x20640d981470fe9 0x246c505801d029e 0x162c33d409796aa 0x1cbc04b8929194a) (w 0xe9414c85730a16 0x20c4485886d0a3e 0x1dc48d888703da 0x25e5aa8ab51376)) (q (w 0x6404b825f11e5 0x249a04bc07d11a2 0x25c6e38605035e 0x1f443680190a2a) (w 0x206427588e2812f 0x2d54505814701b7 0x71410c87f51236 0x13ac0c288188283))))) (q (q (q (q (w 0x8643fa81411b8e 0x1f443688d1012e 0x4946e0407d803a 0x21f46df890104ca) (w 0x1dc47e8b551376 0x1f448088630c12 0x2f3c0588904812f 0x1fb447e8dbb101e)) (q (w 0x282c04b82191b7e 0x218c480860916aa 0x1f600e807d1192 0x25e48c8d8d1239) (w 0x221409081ed1bad 0x50624a87f312fa 0x29dc09084b11bad 0x5046c688890fee))) (q (q (w 0xbf45ff414180ee 0x198c33381b30282 0x284c0f54173803a 0x199c28f88c306ee) (w 0x3634469419d8cba 0x5cc1d281af919e 0x199c00e84eb033a 0x1a0c17641738cc6)) (q (w 0x4ac0a382650e3e 0x21bc44487f714ee 0x50417e8c271436 0x198c04b83a50366) (w 0x5cc0d7801d0cce 0x743338663012e 0x67628a801900fa 0xddc50982d7133d)))) (q (q (q (w 0x12540b984ef033a 0x25c00c851f0a2a 0x1f433386630cba 0x363413f4173803a) (w 0x5cc3338663051e 0x24920b9c01d00fa 0x199c46183770172 0x3634493419d8cba)) (q (w 0x199c33181731242 0xe020b9c07d003a 0x1c245558223035a 0x1ec09286d9139e) (w 0x232424a8dbb101e 0x24041328dbf03da 0x196c05c88fe835f 0x21f205cc90506ee))) (q (q (w 0x5cc47e8863035e 0x6720b9c01900ee 0x640b9807d0162 0x2e20cec01d0a2a) (w 0x5cc0ce88b30162 0x7428a801900fa 0x1f62f881a28033 0x2e640a81850fe1)) (q (w 0x5ce40681850fd5 0x243c48c8d4b1239 0x1dc10a8152833b 0x22146a5888882a7) (w 0x54c40641af9102 0x37246468d8500f6 0x138c0ce81af03da 0xacc2ee82310072)))))) (q (q (q (q (q (w 0xc845a881a3067e 0x195c35b89510ee6 0x1b8c03e898d00ee 0x51c21487f282a7) (w 0xa741d281e700f6 0x1e543848b551416 0x71412f8172838b 0x1f44c681530172)) (q (w 0x640a780dd0dc6 0x19ba0a9c01d00ee 0xbf438f833f0d6e 0x12c409081410942) (w 0x6cc47a87f7074a 0x29dc444807709ce 0x6cc0c287f68283 0x247446981411436))) (q (q (w 0x199c3318a250362 0x1b8c03e8153146e 0x1f600c8077003a 0x2da0a0c0dd0039) (w 0x1814430415383ae 0x156c6c3417391ea 0x8944c841b385ae 0x8c41298cab131e)) (q (w 0xc8405c82d30682 0x195c35b801d029e 0x2e600e8bff00ee 0x279c1908185077d) (w 0x53c0d980b917fe 0x2e603e8019003a 0x7640e2c1cd0a75 0x1e720f3c2d30682)))) (q (q (q (w 0x28720f5c185031e 0x1f405c80dd0366 0x740588019003a 0x2e64d7801c80fb) (w 0x267a0d9c18f0f49 0xb5c612800303b2 0x19744924215803a 0x14fc37142178cce)) (q (w 0x21dc4c788cc844b 0x7946e4887a8483 0x9041f283690a7e 0x195c3ca86b70e12) (w 0x7340ec823109c6 0x79627582531956 0x14fc22f84550225 0xcc40f2825f931a))) (q (q (w 0x94c0eb81d9039a 0x24620f2cb7f042e 0x243a130c88503da 0x15ac2a185290a7e) (w 0xda413085af0b62 0x87c0d683e307ca 0x1adc38482210482 0x254432b87950eae)) (q (w 0xc16981e48443 0x50403b801d042a 0x95419f41e580fa 0x21c4302892a842b) (w 0x1c8c09389508483 0x118c58484fb0a7e 0x7640e68331186e 0x30d45228a6d04a6))))) (q (q (q (q (w 0x139c275821705ae 0x8942e9412796fe 0x11341b1844106fa 0x13ec2318115016e) (w 0x75c0ec81cd0662 0x29141698a6d04a6 0x1c8c5bf84eb0432 0x262c273821712a2)) (q (w 0x7aa112c4eb024e 0x2d8419e8d4f04a6 0x5045bf822505a6 0x7400c807d03ca) (w 0x796231846080fb 0x240c50e86050441 0x1ebc6988d8700de 0x2324169825303b2))) (q (q (w 0x8865bf823111fe 0x1ebc698806f12f5 0x2dfc1188c4d1192 0x37447f8221120a) (w 0x6403b801d10fa 0x6603e886311fa 0xbf45378dbd1489 0x2d8419e8d31125a)) (q (w 0x2c448282d3189a 0x7406e88ff003a 0x6600c807d11fa 0x21e40f68c85131d) (w 0x39c12e8cab11be 0x73415782ab01da 0xd0417e8231189a 0x6403b82c9067a)))) (q (q (q (w 0xb241a0407d803a 0x3760f58aa08163 0xaba0f5cc4d0039 0x39c110c341039a) (w 0x7b464a40e78592 0x8f611e8884844b 0x372133c2c9135d 0x138c476426996c2)) (q (w 0x39c62680dc84db 0x64164807d16c2 0x3134531427d803a 0x39c3f6880f04ff) (w 0xb2413e807d16c2 0x37200cc01d0032 0x745a8814f03d6 0x53c0c0880e80fb))) (q (q (w 0x1f43f68c4d0f5e 0x244203ec01d16a2 0x160c2d7886b07b2 0xda40f1853f0afa) (w 0xf8c1f2821f0742 0x1e5438586b70cfe 0x97c0f5c97f0cae 0x7341988cab133e)) (q (w 0xc62681d703b2 0x1dc1a082310032 0x1f405c8217003a 0x1a0c021425f829e) (w 0x322a13ec65716aa 0x234c02c847f0b06 0x9f430586051196 0x360c09584f711a2))))))) (q (q (q (q (q (q (w 0x235440488cf0246 0x53c12f887710ba 0xcf417e8019042e 0x7405c83410462) (w 0x143c0f3405980fa 0x23a409584f71202 0xf6447d800309c6 0x196c0a7880f00f6)) (q (w 0x218c43e890511fe 0x2e403e80591192 0xcf41a082fd0462 0xe00e80770032) (w 0x1fb202cc2890ffd 0x374407807d94c6 0x20240c787a88173 0x74169800281bb))) (q (q (w 0xcf418e81268007 0x1bc3d5412385a6 0x23144c5821703d6 0x313427583310246) (w 0x2dfc0e681d90462 0x2364169833d063a 0x1dc0a0801909d6 0x9a200cc01d0006)) (q (w 0x2d8403e8c4d05a6 0x646a78c4d05a6 0xb4c19e8003003a 0x260c0ba4003803a) (w 0x13bc07682208033 0x7400180e70592 0x31341fe88d880fb 0xc073807d09c6)))) (q (q (q (w 0x13b41fe4003803a 0xc00e8c4d09d2 0xe00184e911b2 0x763ea819f113d) (w 0x1f60c8818b0f89 0x248a073c1911a31 0x1f42091c86b0c0a 0x1e0a093c7c10c16)) (q (w 0x6143dd41418a72 0x200a0a7c8470316 0x2b143e541e780fa 0x8861298cec83d7) (w 0x7340ec8b7308b9 0x63c377425f858e 0x1e7c0c5879a84d3 0xb1c5a5826984d2))) (q (q (w 0x9f627882130006 0x7aa140c2c7135d 0x9f427582c71696 0x9f627882130006) (w 0xa1e46a80c10c89 0x84c001827d03cd 0x112c067428989e2 0xa22147c15f02ca)) (q (w 0x34ba144c27d197a 0x180c58c42918b2e 0xa8e1e784d0853b 0xae644086031111) (w 0x3c607880f70e25 0xaf630086031225 0xaf448a8607124d 0xb062a2877a857b))))) (q (q (q (q (w 0x2862162cccd10f5 0x259c4a989510c7a 0xb5e1fb86030a8a 0x954170c55714a5) (w 0xaee30182ba85db 0x2d9217ac0cb0215 0x2b4c47842ff8b0a 0xc0e301891c8603)) (q (w 0x323a184c00d1991 0x156c0a043158c12 0xc9e05f8d3e8283 0x2c42195c6091af5) (w 0x198c10d43338cb6 0xcd628c83c48437 0x334a19cc51b1819 0xb3c05e43458352))) (q (q (w 0xa5628d8294817b 0x24ba1abc65d075d 0x19a454b436f8cc6 0xc2600783088703) (w 0xd121c2c39715c9 0x197402143458a3a 0xe5e1fc83e28087 0x1c121ccc3631a0d)) (q (w 0x161447e43a984a6 0xec61a885d2875f 0x34221e2c3a511bd 0x206a1e5c247038e) (w 0xf463ec87f702fe 0x1f621f5c6e31975 0x91c11b43ef8316 0x2c2c5ab4237858e)))) (q (q (q (w 0x1a9400081b6858f 0x60d3869904d6 0x428b851b1a25 0xbac111820d0506) (w 0x60f6898f024a 0x358a0dbc1b9148d 0x1fc663420d84e6 0x27141618af084d7)) (q (w 0xfce03e8d168507 0xfae1388aff07d5 0x9c41fec95f15f5 0x10766e880108803) (w 0x912211c939113d 0x474401424581da 0x9161228af0823b 0x1f72213c4250bad))) (q (q (w 0x47608e81990322 0x2242216c93d1135 0x10de44e88951a66 0x10ee4e281910e41) (w 0xd9a220c99707c1 0x92c0db4447977e 0xe441ca8110836f 0xe561f5841c8723)) (q (w 0xde2b18037073d 0x31606180c50bb5 0x1e6a1f4c3e90771 0x20221f5c1a1033e) (w 0x134220ec815109a 0xef45d7444b9616 0x17a42f384fb1662 0x188c3bd87231416)))))) (q (q (q (q (q (w 0x12bc301895116aa 0x26ec1828042877b 0x11ae0ea822c88bb 0x176a213c5f5084d) (w 0x11ee13984758856 0x2ec21c2c3850831 0x10665858b570ef2 0xd4c1a8800f18e1)) (q (w 0x123e17e89d0891b 0xcae19589ff1561 0x213224ac60510d1 0xedc42b44418882) (w 0x198432c8924876f 0x235442688f6892f 0xc04477449b923e 0x196432d89228603))) (q (q (w 0x202458c8814894f 0x4ac24f44b1901a 0xf8c03687b88967 0x12ee08284b08973) (w 0x12f646986031195 0x1f3a1ccc3990545 0xf62134c269154a 0x21a448784c380f6)) (q (w 0x64444e44c5902a 0x64444a44e591fa 0x1106095844089f3 0x2292284cdaf112d) (w 0x241440e850d8322 0x25644e18ad28a2f 0x23f46c4880f060a 0x148644b88ff11d2)))) (q (q (q (w 0x205227cc4f91019 0x2fbc569452389ca 0x16143ab87810b5e 0x14a60c888008a4b) (w 0x48a296c9b51099 0x282c3c08b5515a6 0x5fc4014531936a 0x1eea29cc7e50f8a)) (q (w 0xb8c569454b8312 0x1c743c08571109a 0x36ac4bf89511556 0xc02171c5850cb6) (w 0x1e22180c895060a 0xc041fb854d96d6 0x64440e454f91e2 0xfdc2a68ad28ab3))) (q (q (w 0x15361828191102e 0xfdc4ac89b709f5 0xe942a6889f1006 0x1536278854f0a46) (w 0x205a24ac4951239 0x21322aec8f10146 0x292c4da83a5177a 0x1a403381308abf)) (q (w 0x35ba033c3f9072e 0x2c2c26c4069898e 0x131e37b850f07a6 0x13661b0836309a1) (w 0x66e1f5819b0f9d 0xfae26e84eb1935 0x6c430586b30445 0x29f42c187908ad7))))) (q (q (q (q (w 0x15ee2548b2f0b72 0x15b410d85891591 0x12c455a89ab025a 0x279c5aa897f00d2) (w 0x2c2c5e485051036 0x15ec1e784d10862 0x204440785bf0952 0x422bdc815074a)) (q (w 0x9ce158808504e6 0x3b40e3822d148e 0x1374128857b0563 0x203c1f9800309d6) (w 0x13ac52683eb06f2 0x13422bdc30509ba 0x16e42eb83cf087a 0x94412e85dd0b06))) (q (q (w 0x1dc17486430c8a 0x26d40f686830f02 0xe944268dd70e3e 0xde425484e50256) (w 0x16e412880028aff 0x2c2c26883cf07a6 0x203c2bd83f30dc6 0x13ac52683eb0afe)) (q (w 0x294a2bdc30509ba 0xac44fc45538aa6 0x2158c2510aa6 0x32bc092876d0536) (w 0x16fc28f82b100ee 0x200c09583f3113a 0x49607685c68003 0x444d860b10ae)))) (q (q (q (w 0x1adc1d2889707e6 0x1c6c555871f0d06 0x4ac4268a0b16aa 0x22742758a4d1006) (w 0x15ec26e83790952 0x13e4474400187d6 0x13ac26e80010537 0x143c1e9844a8003)) (q (w 0x112457442b18dee 0x94405684d107d7 0x154e2b085ba8897 0xcdc1b6820f14bd) (w 0x186430e8505126e 0xfb41e784fb0126 0x17a4322858315b2 0x26ac39a812f025a))) (q (q (w 0x1a41ab86eb13be 0x195c5aa897f0f26 0xc14254881b020a 0x204c3fd88051022) (w 0x112e22580028af7 0xde440783f30af6 0x293464d80010562 0x240a2bdc4dd09d6)) (q (w 0x23ec3e786030896 0x4ac0c8818900d2 0x12a41828c9b0af6 0x4158837909d6) (w 0x7d45be457b89ba 0x2b245b480b50d56 0x94405684d10862 0xe9c1d180030426)))))))) (q (q (q (q (q (q (q (w 0xc2c4ac84b30436 0x25fc0348a0b1356 0x16fc254860316aa 0x2b609584dd0ad2) (w 0x2b445184dd0895 0x200c44d8c9b07e6 0x2264448888d112e 0xac41bc84eb0af6)) (q (w 0x2e3a000c4dd0002 0x414d40ad879e 0x12ca000c4dd09d6 0x1e62225c12b106a) (w 0xdb410789370c36 0x191410d8b1d0672 0x26ac39a812d0bce 0xd5c58d86eb13be))) (q (q (w 0x2d544bf879300d2 0x206c40981050cae 0x204440287fb1012 0xce6182844b101e) (w 0xa8a163c505058d 0x3182151cbe51792 0x15ee268844b879e 0x15fe17686e31616)) (q (w 0x2e0c2db458189ba 0x112416a86328b13 0x162e12a80ad09a2 0x122600380bf0911) (w 0xf3c12c8c530b79 0x9da2c6c3d507a6 0x11242eb85958912 0xa0422584d1087a)))) (q (q (q (w 0x15fc15884d90b37 0x616e84dd0002 0x24122bfc5611711 0x13ac40e84dd0a1a) (w 0x245a2d4c0010a1b 0x282c5aa860305da 0x24ac1bb84a90936 0x16b4158859a8b5b)) (q (w 0x13ac40e812b09b2 0x13742d4800111ee 0x16343dc459b85ba 0x12e22d6c4d1031e) (w 0x2c2c268858d1a1a 0xe9438d86e30e12 0x12a448f849b0546 0xa8e47b88d5120a))) (q (q (w 0x11242eb8b7b0b29 0xac42d6849b887a 0x4ac2d4859b0546 0x448288f7103a) (w 0xb7426e84d909d6 0x224418282868003 0x2134182889c8547 0x12e65aa8a0b00d2)) (q (w 0x2274171c3a505c5 0x12e45414595913e 0x180c44d44b980d2 0x86c1c0459b9146) (w 0x23f44168919123a 0x16a625386450a36 0x16142d6c4eb102d 0x165418286450b52))))) (q (q (q (q (w 0x26ac09582a3096a 0x2d544bf84b913be 0x13ac5264595894e 0x125429880a28b53) (w 0x22f2051c4a713ce 0x205c40d858507ee 0x15340c88531902a 0x129c2d484eb0a42)) (q (w 0x15322e0c4a90b2a 0xfdc2c284eb117a 0x225c44f88a3113a 0x12a42ca85c11122) (w 0x18542364595894e 0x1e043c389510cfe 0xc0447a88ef0a9e 0x165447488c711e2))) (q (q (w 0x425384a909ba 0xc3409080688603 0xc3625984b08243 0x1ea22a7cc1b15ad) (w 0x344c03b818f1b9e 0x12cc20d85d30a0a 0xbf42ee84eb1012 0x304466828716ca)) (q (w 0x277c55a8a0b1192 0x1572060c4a716aa 0x1ec0fa42e385c6 0x2bc3558b7d02ea) (w 0xc2c5648b69016a 0x10c23283a70746 0x86c09589590966 0x246448e881512a6)))) (q (q (q (w 0x13ac17188fd120e 0x282c4d580c1096a 0x2d544bf89750d06 0x2be25385bf0cae) (w 0x9f4060c3cb00ed 0x232425e89d303eb 0x157c3ab854e896b 0x28c1fb858505fa)) (q (w 0x28e4fd8123092a 0xb7447f81f51221 0x1dc555829883eb 0x23ec4ac83cb0e36) (w 0x153e1d282dd101e 0x26ac4ac853109f5 0x129c3c08789136a 0x183c30884528a63))) (q (q (w 0x153c1fb85310c7e 0x129c30181f50b0a 0xb7425a83a50146 0x149c1c4833483eb) (w 0x19fc183830b08da 0x1104298871b15a6 0x20cc49183f712b2 0xe940fa89031036)) (q (w 0x243a0fac2dd096a 0x9f430180770796 0x28c0fa88fd123a 0x137405784b509d6) (w 0xc0400082dd0952 0xbfc30c875e8147 0x23b2057c3f712a6 0x5cc301827d0182)))))) (q (q (q (q (q (w 0x23bc26e88e9015e 0x28c46388f111ea 0x129c16e84a90602 0x141449840a38002) (w 0x1fec10d8a788183 0x13ac404880f100a 0x190c09585ad0256 0x2d544ef80690c8a)) (q (w 0x303a0fac97f1356 0x254c10d8b4508ca 0x227c44d88970a8a 0xc1c4128891111a) (w 0x26ac3ab81f5060a 0x10b20fac97f12a2 0x7d430188fb09d6 0x13ac4a241f5894e))) (q (q (w 0xac40fa89031146 0x28c00084a909ba 0xcfc126800283eb 0xbf43d987d50603) (w 0x205c021818f0316 0x195c3418b5511fe 0x12a423380688713 0xdb433c43cb894e)) (q (w 0xccc2828b691262 0x86c2a2841908ca 0x202440287fb05ae 0x4b440788111026) (w 0x26ac254812f0256 0x1cd44a8875712fe 0x1f22199c4a70f26 0x114e40484198316)))) (q (q (q (w 0xccc1e544679192 0x13640fa84eb0712 0x129c05184dd0562 0xc043ec43338002) (w 0x63c0c582fd0f6e 0x240c275881b0086 0x195c5aa86830666 0x426e81f5094e)) (q (w 0x9f44a780768603 0x240a1c4c8fb0667 0x26341c486030666 0x7d426e82b10602) (w 0xdac0da41f58146 0x1bdc0d588ed0dea 0xfd42c1858f0bd2 0xe04322864306aa))) (q (q (w 0x2d544bf89df0e16 0x23ac45685690952 0x6ae18288c71052 0x180c4768bad0ded) (w 0x23d447884a70356 0x6d626e82b08357 0x303c32182850c41 0x2d1410d846514f2)) (q (w 0x1dcc26e88e905ae 0x25444ef89ab0eae 0x22b42548b5512fe 0x23b42a288c71052) (w 0x23c425380a3036a 0x180c0fa88f50002 0x7d447a81b511da 0xb8c40a40a38146))))) (q (q (q (q (w 0x282c4ef82a309d6 0x12a425c8b550256 0x2dd415841b58002 0x28c0da843f098e) (w 0xa16095806883eb 0xa8e4488809060a 0x2d4564838d0269 0x12cc4a98b7d0866)) (q (w 0x225c28281e30256 0x15f444f88031136 0xc141dd83c90af2 0x190c26885830a36) (w 0x2ba42ee844916ca 0x6d426e84eb0546 0x1e4c50589df0e6a 0x16fc25481f516aa))) (q (q (w 0xcd209ac0a30002 0x1d5c27d846d071a 0x16142af83f70e46 0x224444f889d112e) (w 0xc14183830b104a 0x7d64b8889c836b 0x15b423683691801 0x2814525867f07c2)) (q (w 0x16141fb87810f0e 0x108c151c3a515a6 0x13ac2908a4d03ea 0x147c26e82b1036a) (w 0x28c30680010952 0x243c3058868836b 0x161406c884c85c7 0x15b4295842c81b3)))) (q (q (q (w 0x1e045028a4b07c2 0x24e4569858507ee 0x7d629081f5074a 0xfcc180c2d11a81) (w 0x4ac02c880f066b 0x2ec40f185cd05d6 0xf4c1e486830afa 0x112432184d10f16)) (q (w 0x13ac52681f50bba 0x28c09a81b509ba 0x28c57484a90002 0xba412e833483eb) (w 0x1774321878b0d06 0x182c42b8ae90952 0x200c44d88970256 0x6d409a80a303ea))) (q (q (w 0x151a0fac4dd09d6 0x10e4268836b0776 0x1534585844101b2 0x16fc25486e3113a) (w 0x227c1fb889b111a 0x366401812b112e 0xb744ae830100f9 0xdfc078846085d3)) (q (w 0x1dc2e68ca303fa 0xba4144857d0af2 0x112426883d30792 0x364574889709b2) (w 0x200c44d860b10ae 0x29340fa8305060e 0x4d40da84dd09d6 0x366051860d0002))))))) (q (q (q (q (q (q (w 0x4d632d865f113d 0x10a000c00101b2 0xc13440439376 0x2444305886a81b3) (w 0x7d616a8a26836b 0x13e2000c0a30002 0xba626e88e909d6 0x62c3e640018002)) (q (w 0x28c0fa80008603 0x13ac2ac89048003 0xc1e000850c8147 0x1f6a19ac4971255) (w 0x63c0c587b9189a 0x13742758905103a 0x152a000c001060e 0x153429043078306))) (q (q (w 0xe064a2890286ab 0x322444843899146 0xebc47f43cb9192 0xfd63018910875f) (w 0x23ec40786030509 0x200c5648338850b 0x4b428e85e70436 0x1a41ab89ab0256)) (q (w 0xa14216860312fe 0x14ca034c3790b7e 0x35041ee8857051a 0x1cd412e895909f6) (w 0x2df41598a0b1356 0xef45aa897f0f26 0x200c44d812b0c06 0xc2c412888d112e)))) (q (q (q (w 0x78c1bc8069060a 0x16942bc857d0a0a 0xa12034c3890ad2 0x205a142c897060a) (w 0xb5c5aa889f08ba 0x1a4142842d0c06 0x225a034c3790712 0xa361f982859b62)) (q (w 0x205a16bc58d04d1 0x2032185c7d50316 0x93403b43398316 0x5d4031807b014a) (w 0x35c4bf86811b3e 0x4ac47d88630c16 0xc2e4a9830a849b 0xc2c02c818b024d))) (q (q (w 0x108e19c87cc877b 0xd5411782511935 0x13ac23184a9149a 0x124c0018377126a) (w 0x422184fd09b2 0x1a40d588948867 0x293421982b10896 0x12a4249800319ba)) (q (w 0x13642c884eb08c6 0x13f426883d30776 0x174a034c0010886 0x2f942da86e30c4e) (w 0xde41aa8a4c8357 0xeee110826886ab 0x2caa219c55d1231 0xeec1aa4439874a))))) (q (q (q (q (w 0x110c26883d30356 0x12a42318451126a 0x13f4275806908fe 0x13ac14641ab8002) (w 0x13f4034847f06ab 0x4fc156443f8002 0x93209fc2cb055e 0x1f3c40788ff0cb6)) (q (w 0x114a126c8e91192 0xb5c09f824d077a 0x6ac1588579087e 0xf4c1ea806908fe) (w 0x136426889350b22 0x12a427e84eb08ae 0x1a6000844308c6 0x6ae5ab841b1631))) (q (q (w 0x137403480a31149 0x93666e80028147 0x110c26e84d90926 0x2072051c0a30002) (w 0x11fc3ed84eb0316 0x1a426e89050146 0xc0c48740018002 0x474631889680d3)) (q (w 0x36244ac880e8147 0x2fc2ed42ad91fa 0x6444fc42d798e2 0x3b46c0430393ce) (w 0x110626e8003087f 0x248a156cbcd0559 0x92404f43f587ea 0x3ac21d805b00fe)))) (q (q (q (w 0xc3420d846101c6 0x28c1b98b551416 0xab41f980350006 0x13ac26e8c9b1442) (w 0x11761288b0e88a7 0x125e06580e30219 0x106c24b812518e1 0x1b8c5aa8a0b061a)) (q (w 0xfcc20f803508a6 0xb7400084a9055a 0x13ac0518c9b1442 0x11043e7412589ba) (w 0x27ec44b880f0312 0xc0a156c4dd09d6 0xab41f984eb0882 0x13ac14d84eb024a))) (q (q (w 0x165c587412589ba 0x20241fb88168537 0xc3603f843a8607 0x256410783a30b25) (w 0x1c742328b450b62 0xfdc4a985450eae 0x166c44f895112fe 0x226444688031146)) (q (w 0xe8e2cb845c841f 0xdd404281ad0059 0x7f4008852f1b72 0xd4049857d0a0a) (w 0x174c1ee80c086eb 0xdd42c186470b56 0xe841d188ff1286 0x1cd425989590836)))))) (q (q (q (q (q (w 0xd424b87570e3a 0x25444bf87930006 0xd640c488fb0f9e 0x23a44818897101e) (w 0x293451084a9055a 0x133409283671936 0x137427580a3099e 0x191c0d140c18002)) (q (w 0xab637b850f0882 0x8c41ba826b0771 0x1cd45a285b10b06 0x25443c985450eae) (w 0x206c08288170606 0xab4216820f0322 0xc01a84970746 0xe0c06084f907e6))) (q (q (w 0x28c26784cd06ce 0x13ac5108a4d1936 0x12a4092856909ba 0x306000863905ba) (w 0x496333866b113d 0x83e27584dd0145 0x30600083db0181 0xab648e86611231)) (q (w 0xd66464866311a5 0x7b42c3866311f9 0x23a21bac2dd00ee 0x2e21c1c8f50cc6) (w 0x29ec40743a1989a 0xe821d1c14f0fda 0x13ac1d184dd09d6 0xf6e06083b989ba)))) (q (q (q (w 0x2ffc1eecdcf04d1 0x11761908af888a7 0x30600080c107b6 0xc021edc45d0001) (w 0x13ac1d144658006 0x13ac05144b389ba 0x12e606084fd096b 0x133c4a684fd06a9)) (q (w 0x606080010972 0x1da060c3a904d1 0xee400043a987ba 0xce2000c00107b6) (w 0x1b8a19cc7cd09d6 0x13ac0a743b98a6a 0xd7c26e84d287b7 0x137426843dd86ba))) (q (q (w 0x10ea25cc35d06be 0xc24007800d0012 0x30641d444c79166 0x132c45984c704fa) (w 0xc241ee84b90c96 0xd4c1a8848d0ba6 0x2292000c2dd0002 0xc26508892b0cca)) (q (w 0x22721d4c5ff1669 0x22944fc889f17c2 0x64c3de43dd8612 0xa1a0c9c539060e) (w 0x316a143c9d316c6 0xbfc58c8ab50bba 0xcd217fc3a516aa 0xbfc4044307894e))))) (q (q (q (q (w 0x207219ac815102e 0x23543fc891f15be 0x131e26e84d4894f 0x207a037c06f0ad5) (w 0x13ac40044cd823e 0x133e439887d0322 0x307226ac00109ba 0x4e400844fb8392)) (q (w 0x175a28dc13b0a1b 0x291c17780110856 0x2bdc28ec1bd18ba 0x146c2668b211a2a) (w 0x13ac64d825109f6 0x148626384dd09aa 0x72e0e580f715f5 0x354c0f880550a19))) (q (q (w 0x7c600187ce80ab 0x225c275880f0312 0xc1f9452789ba 0x149e29384eb0a57) (w 0x23ea290c52109ba 0xa7647e8903053a 0x1b8c58584dd0af5 0x130c40745218a42)) (q (w 0x1482261c8fb10c6 0x197446a45218b02 0xd1431f452f9192 0x26d455587810872) (w 0x1a1424e83110e36 0x11b21a2c585074a 0x26ac3ab878106de 0xfdc2c2874b1496)))) (q (q (q (w 0xdbc163843886df 0xd1420d84dd10fa 0x222c43988851112 0x147c25488771106) (w 0x2aac21c42c78612 0x4e438943458e36 0x14ce08f84cd0a63 0x7246ab8dad08f9)) (q (w 0x13ec28e447d8a66 0x11f457b8c9b0492 0x2d5a23ec2c709d6 0x11f623e8b0b0a92) (w 0x23f447f89fb05fd 0xc2452683f3120a 0x2bea28ec00309d6 0x2bdc6e981c108b6))) (q (q (w 0x12a428e81cb00aa 0x148416384dd08fa 0x2b5a02ac001098e 0xfdc5258757065e) (w 0x11429687568397 0x1aac11f81f315ae 0x2cac2b8850b0e5e 0xfdc188830f0396)) (q (w 0x21f41d282a30b0a 0x21fc4458873110a 0x147c41188771106 0x7241b840458426) (w 0x32438941cb86f6 0x1734661845f03f2 0x156c57486350a7e 0x14cc0ab815b037a))))))))) (q (q (q (q (q (q (q (q (w 0x172c57440c98396 0x6f41b840c98192 0x11406484550397 0x11625485bf09ba) (w 0x3261bd81c90a81 0x8fe08f850d0999 0x148400080451bf1 0x14c2022c4c700aa)) (q (w 0xebc48240558276 0xc46001828c858f 0x11626e80450a4d 0x2bc2197c4eb07e5) (w 0x5cc05743718316 0x11602282e8875f 0x222442a860505fd 0x21dc441888b110a))) (q (q (w 0xf40f9447d860e 0x1cbc21586ab1392 0x8245858b570192 0x2cac2b885050a16) (w 0xe942c282a306de 0x222c442888910fa 0x16fc25488771106 0x1c9a01ec2130a3e)) (q (w 0xdec0e4853f048e 0x137401e831b047e 0x1dc13e847c807b 0xc6c57c41c990fa) (w 0x137401e81c903e7 0x148426380010952 0x78c659403d808a 0x324282856f048e)))) (q (q (q (w 0xeba0e4c31b047e 0xdbc0e4884304fa 0x23d42c284dd11d2 0x23dc43d88ef11e2) (w 0x12a4183803d118e 0x11429084c70002 0x20046e781b2807b 0x6ce15184eb05fa)) (q (w 0xbf453782210479 0xfdc0d9807715f2 0x220c445888510fa 0xc6c2f941b390ee) (w 0x137425481b30393 0x23a461a83388367 0xf426e81b310f6 0x14842638001008a))) (q (q (w 0x11b426e887c807b 0x151424e871b0cfe 0x22144448881074a 0x12a443b88831116) (w 0x131411d8918808b 0x326c04287848367 0xfcc14e420989d6 0x82610483cb09d6)) (q (w 0xf7414381910539 0x55c1ca84eb0976 0x12a4104823f05fa 0x106c022842b060e) (w 0x4263852116ae 0x137426883d5079e 0x55e01e86e31616 0x12a40ab83a90a39))))) (q (q (q (q (w 0x2c2c5ab841b008a 0x4290803d0dc6 0xb4c673415789ba 0x127c08b8247051e) (w 0x350c4c68b551416 0x82618d83070dc6 0x8f66c2899910b9 0x1ec487856b10d1)) (q (w 0x78c12e823d1632 0x127c08b82f905ee 0x1e54505867d139e 0x12c403b8b550f26) (w 0x13ac10483a9131a 0x13441ea81570636 0x4254804509ba 0x106c2908307098e))) (q (q (w 0x1b8c5858b570856 0x2bc4744045807a 0x23d4476860309ba 0x231c47b88ef11e2) (w 0x14842548307008a 0x182c17f4045807a 0x133c199865b10aa 0x221444084dd10fa)) (q (w 0x12a443b88831116 0x6ce0d9889c82af 0x4d609a84151149 0x7617f801d11fd) (w 0x82647e82e30615 0xcd447f8191113d 0x27b46b0423d85fe 0x15c40f18cc30c6a)))) (q (q (q (w 0x161431f87811496 0x148c1d2823d036a 0x225a0dacae90bba 0x8f609383f30eee) (w 0x118c23f8209003a 0x4d42758517036a 0xf402284dd0b52 0x1f5200ec4a90a42)) (q (w 0xbfc19a88ff0316 0xc28b81b3047a 0x16a400e807709d6 0x4d401e84dd0952) (w 0x116c200401d8a42 0x740d9cb13026b 0x1b8c000852102ae 0x40ab81c9007a))) (q (q (w 0x11401e8521098e 0x13740c588e8803b 0x13ac61a880d0f9a 0x11400e887b05d2) (w 0x90a00ec4c70002 0xf634f858f0d72 0x3374022c18b0f85 0x137443e84eb1002)) (q (w 0x1120abc00109aa 0x13ac40080458006 0x40ab84dd10fa 0xf4c1e489f682af) (w 0x1fc1cc85ba836b 0x8ac0dd801103a6 0x227a0e4c24b0452 0x1be415042099276)))))) (q (q (q (q (q (w 0x23ec43189e11262 0x304467a423d931a 0x10b40c88c9b0a8a 0x16c2121ca4d07ee) (w 0x63c1f88b45007a 0x200c10d83f70a8a 0x2264448888d1136 0x84c11e8243114a)) (q (w 0x25443ab897f1356 0xc243c987350cfa 0x13ac1048389131a 0x91c18d8cb2807b) (w 0x97413a81c9007a 0x110c6e985d70a0a 0x10c421e84491616 0x137415881b509a2))) (q (q (w 0x7426384a903f6 0x3674409403d82ae 0x19f4376829f0362 0x30cc43141c98f26) (w 0x7264c683b50392 0x226c42b83b714e5 0x26343c9867d0392 0x11242eb825d0393)) (q (w 0xc22584d1087a 0xddc01e807709d6 0x7cc00e84dd0562 0x218a104c157098e) (w 0xe9c084421b9846 0x12840098349016a 0xbdc08b851b093e 0x69c2df82fd061e)))) (q (q (q (w 0xfcc47f401384ba 0xed400983370476 0x4c0f388968027 0x72450586e50a2e) (w 0xddc5aa89510796 0x62c3ed4013931a 0x2414084c81d016b 0x13ac0018012834f)) (q (w 0x131c00084a900ee 0x1374158803d02ae 0x131c0f98209003a 0x11246e9401382ae) (w 0x4d46e9403d887a 0x55c009803d0bfe 0xf607382848027 0x119c1de8c1b0985))) (q (q (w 0xe2c48241358636 0x14a443e4157842e 0x11cc1f541c990e6 0xc440da81e789a2) (w 0x4c26e84eb0392 0x126a0e4c001003a 0x136400984d108e6 0x72426e801d0562)) (q (w 0x1e9403780768413 0x1be056858d049e 0x254c056c46303e9 0x15f40f1806f110a) (w 0x197410483d30792 0x220442a887d0c16 0x425488771116 0x7426e82b10026))))) (q (q (q (q (w 0x954117406f8392 0x4d2104c58b126a 0x79c0da8077015a 0x1bc61a820902ae) (w 0x131c25484eb0392 0x7426e82b10026 0x4fc0fe80f080df 0xf4c1e485790afa)) (q (w 0x21f413e807703ce 0x9c418d8128815b 0x724165820d015a 0x4c26e82b100de) (w 0x4e00e84c70002 0xc6c229401d85d2 0x203426e88e908ca 0x21ec263801d09d6))) (q (q (w 0x112009c0130002 0x20040c787a51b9e 0x81a00ec32109d6 0x21ca022c7e309d6) (w 0x11443e406f8a52 0x135400e800109ba 0x426e887d0026 0x1165238994803b)) (q (w 0x2b618f8317047d 0x2b400180e71b61 0x7427584cb1936 0x326a094c013041e) (w 0x2b429541358492 0x200c44b818f0f4e 0x83c265812909d6 0x3642056c013003a)))) (q (q (q (w 0x2be2094c31d176e 0x74056813f863a 0x27c64d40138026 0x188c06981e4803b) (w 0x1994056c6050dda 0x216c1a6888f153a 0x24006800f1626 0x174c2ee85db04ba)) (q (w 0x6d6460835306a2 0x134c33184c10159 0x23040da84dd1166 0x216c12e85dd0be2) (w 0x12e458985db0ba6 0x34007835d10ea 0x241a8834d06be 0x6000801306a6))) (q (q (w 0x4e3028609124d 0x2e240dac1d9148d 0x137447141c98372 0x79e235807683cb) (w 0xec20fec22b00ed 0x16741b3820786a6 0x17ba104cb990be2 0x268c104420d8362)) (q (w 0x74c11442178be2 0x8f60cf87d6845f 0x11fc145884b02f5 0x582009c0131b8e) (w 0x13ac6e3417b80b6 0x64426e89008487 0x4c450824302f2 0x2402009cdc70516))))))) (q (q (q (q (q (q (w 0x1f5c6e384dd0316 0x13ac14581790026 0x75466540139b8e 0x344416f41798bee) (w 0x4c436827d00ee 0x842121c1e51202 0x22fc12382431a0a 0x794480827d00ee)) (q (w 0x2284009886d0596 0x90c11b82bc8487 0x228413e8077117e 0x794480801310da) (w 0x90e0c88818846f 0xfca143c4e90911 0x20a14ec0f501da 0x4c4368c7509d6))) (q (q (w 0x71c5758d38853f 0x3bc07980830eaa 0x4c436829f01ea 0x8dc0f289010486) (w 0x20c168823c8107 0x21b411b81e51202 0x21c3da40838026 0x8b40c881a11032)) (q (w 0x79448082af03aa 0x20c15e81c7046e 0x5dc14e801310da 0x2404009886d0106) (w 0x4e11b832903ca 0x67c041c0030fad 0x79448082370026 0x43449a80a88027)))) (q (q (q (w 0x40c1ff816081df 0x2c69440f38202 0x8de241850282ef 0x224a11ec3c707d1) (w 0xd145e7424389ba 0xa261448896853b 0x1e9c12580031a4d 0x28842b0842f0b6e)) (q (w 0x66a14fc897024a 0x10bc2db824b0006 0x19ac33488ff0ac2 0x79a0cdca21053e) (w 0x8ca14fc06300f6 0x36ec3bb42a19166 0x23fc2ce82a10f9e 0xde40cd88970cd2))) (q (q (w 0xcbc25f82a19442 0x19ac2ce888f0466 0xde40cd82a1024a 0x5e431a41259442) (w 0x101a0bcc5610c5e 0x4920bcc17909fa 0x22ac0bc419b8486 0x199426e88e509ba)) (q (w 0x66c33484dd11c2 0x16cc40d4243824a 0x197c12188e68543 0x49609284dd0336) (w 0x19540d882650ecd 0x90e1b483e68337 0x3402158c3690a79 0x48215ec59712de))))) (q (q (q (q (w 0x13744624121896e 0x6a42b942df89be 0x73453f41a9834a 0xb8e1a0833d0636) (w 0x144a174c31b1b9d 0x44674851b0ec2 0x92462e826b19f2 0xbfe455809b03f6)) (q (w 0xc26042802f014d 0x269401981dd05e9 0x16ec455811f1752 0xc2e1288309075a) (w 0x60c187c11911b1 0xc2c3f481838332 0x1682185cdcf1126 0x2a411483d703f6))) (q (q (w 0x1fa418f803303a6 0xc2c5bf88930306 0xc2e12885bb0b72 0x2c602380b10071) (w 0x5f2194c25116fd 0x22c06f822d15c6 0x1fa44058137010e 0xca444981990322)) (q (w 0x2c4185841311b2 0xc3a045c2511156 0x33c2058c19f0312 0xc741a08cc303ba) (w 0x94405888930e9e 0xe2045c08b0f96 0x22e04580470502 0x1f2c0ca817f061d)))) (q (q (q (w 0xd0418d87e905a6 0x26c12c874f032b 0x66405888928333 0x94627080028163) (w 0xc20981dd0b75 0xa0605887cb0116 0x6640c1c1831125 0x16c01980a88333)) (q (w 0xd45ba82368617 0xc3e05280a707ae 0x137c128830b0129 0xca64558003061e) (w 0x2a408983d70905 0xc3c194802f0042 0x1fa400184130b72 0x2c43e582810332))) (q (q (w 0x22e12b808b1156 0x26c1298195067d 0x432058c1830137 0x2665d4815f0132) (w 0x78c0c1caed0f29 0xb641668cc31316 0x239c0198585022a 0x23844558099063e)) (q (w 0x26c02381250116 0x120a04cc0b10fd2 0x2620cac4fd0aaa 0x25417f88df074a) (w 0x1f2c4d280cb11ae 0x202c05887e90312 0x155204ac09b1126 0x9242bb40998992)))))) (q (q (q (q (q (w 0x22ac0b08b7509fe 0xd45d4810c8333 0x452140cb7502ba 0x92404e822d039e) (w 0x11c0cc8281046e 0x137c4558195012a 0x32c04c84db05be 0x202c0c487cb134a)) (q (w 0x1fa404d889309c2 0x2c0c42f41998162 0x73c16689d10a7e 0xdf408a82b303ba) (w 0x8dc17e840f013a 0x32c04c88ab02c6 0xd4193810c8133 0x49404c8b7502ba))) (q (q (w 0x32c0ca804709be 0x1fa40c487cb134a 0x238411d88ab0162 0xb7c0cc884100f6) (w 0x26c44984e11016 0x13fc6e640998116 0x65404a809902c2 0x1fa445589a50196)) (q (w 0x137c16f84db0162 0x138440581890f96 0x45204ac09b1126 0x13fc01a830b03aa) (w 0x22ac0ca816116ea 0x1fa402d81890f96 0x224c270880b0162 0xb0446e40998136)))) (q (q (q (w 0x23944c589dd0a7e 0x3cc2458b09055e 0xbe40ad850308c6 0x75c0ea80a100a2) (w 0x102418581cd03b2 0x25402d8099019a 0x49404588e11156 0x137c05887e9008e)) (q (w 0x138440581890f96 0x237204ac09b1126 0x356429f885f07b2 0x140c083809983b2) (w 0x8c0128063024a 0x21442080a90462 0x334204802f0142 0x138440581890f96))) (q (q (w 0x2c43f4809b1126 0x44a04ec0951156 0x8404e847903aa 0x25401780a10152) (w 0x6243e580cd0812 0x26c44984e11016 0x27645580b10fd2 0x27402f8159046d)) (q (w 0x1fa445580cd0812 0x202c0c487cb0162 0x27604d889309c2 0x23740b181b1091d) (w 0x29c29f823b09fe 0x217c0ea81dd1082 0x84074846b053e 0x43415980270052))))) (q (q (q (q (w 0xbc04e8195022a 0x62416f87cb012a 0x238445584e11016 0x26c44981250116) (w 0xf12014c0b10fd2 0xf8c2c181e30afa 0x273c38485af043e 0x1ec0ba86930cfe)) (q (w 0x9c01081e70476 0x347c08a810d01a6 0x49447083ed0a02 0x4f446b813b022e) (w 0xbc26f808b05be 0x4dc40581890f96 0x1fa401483ad1126 0x22e04d80470162))) (q (q (w 0x2a401081d50215 0x22c11b805f0142 0x6243e5802f1156 0xeb444981371016) (w 0x11c05887e90052 0x84050408b8136 0x11e427f8155021a 0x6243e5802f0116)) (q (w 0xeb444981371016 0x11c05887e90052 0x264420408b8136 0x940118231020e) (w 0x2a42818063010a 0x5340a884090142 0x1f2c017808b019a 0xeb409b880b0312)))) (q (q (q (w 0x11c09288ab0052 0x2c43f4809b1126 0x39455789a48047 0x4dc043817d01be) (w 0x6443e5880b04a2 0x1fa401188d9033e 0x26c02388930162 0x7ac12688928047)) (q (w 0x8c3d588d90342 0x2d7c10c80388053 0x1384405818d1126 0xbe01480230f56) (w 0xbc3f481810231 0xbe01480230f56 0xbc3e581870231 0xbe01480230f56))) (q (q (w 0x2372023c1d516c1 0xc6415d88df0c56 0xb8c472866107f6 0xb2451488e105fa) (w 0xe409582671832 0x2104118804710f2 0x1fa43e58cdd16fe 0x23140c0818700da)) (q (w 0x136c26f880b11ae 0xa401187ab09c2 0x63408c402f805e 0x1eac014802f1126) (w 0xc24840298046 0x161432d8e08805f 0x11e2a2875e8073 0x16ea043c3a50305)))))))) (q (q (q (q (q (q (w 0x283c40d408b81fa 0x2665c18cce812b 0x312a04dc4dd11c1 0xba4001409d8a1e) (w 0x1ecc3f987d5113e 0x63c0c2818b0322 0xf0414a40a191fe 0x2a60928b54814f)) (q (w 0x278203ec07d112d 0x2df2058c2b30676 0xd0206fc60904ca 0x4a072c2cb04be) (w 0x7644ce40138c0e 0x64443940e98082 0x8ac0e6897681e7 0x144c674410783f6))) (q (q (w 0x924044807f18ba 0x8f2044c10703f6 0x4e40af405380a6 0x241421488d48217) (w 0x11dc6f980fa822b 0x1c840c889c68233 0x17b209bc07f138a 0x94c4a3808d009e)) (q (w 0x253c01080e5154e 0x9c40da8d74811b 0x91209cc2a9054e 0x2344e287210312) (w 0xba09ec26f1926 0x2692017c4571aba 0xc1b8414d89ba 0x9bc390814d138e)))) (q (q (q (w 0x1da45498630829b 0x494283879303b2 0x33ac51e822d0efe 0x28b43958013029a) (w 0x1c4c15482a704ba 0x441a782710eaa 0xb92009c13d04de 0x324c009413d874a)) (q (w 0x205c333880e8027 0x4c07b8028829b 0x23ec0c587d08027 0x62403e40f79026) (w 0x9a45a5828c80fb 0x55651a88fa82a3 0xcea0acc2a702a1 0x56e123822705de))) (q (q (w 0x326a0aec27d11b1 0x3412b8d8d02f2 0x167420585bc82eb 0xe740818adb0076) (w 0x15fc318817503c2 0x3400282a90ac2 0x3ea01dc2a70026 0x35d2081c4731842)) (q (w 0xa9c138803b0ac2 0x3d607a80288077 0x17b4072403b8076 0x137407a815881cb) (w 0x3d4009800501f6 0x113c42240fb84de 0x2345148c3502b6 0x3ec15380f50552))))) (q (q (q (q (w 0x4e609c8012811b 0x1dc009811f0145 0x28a0acc0f5011a 0x4e40ac815b863e) (w 0x23607a808d00ee 0x122c03b81c90025 0x2da046c0fb011a 0x122c2fb863503be)) (q (w 0x167a07dc1931be6 0x4ec329816507ae 0x4c07d87110996 0xa9c19e80f50076) (w 0x40c1c285028273 0x2dd40b2805d00b6 0x17600680050276 0x64c6f9848b0aa1))) (q (q (w 0x35d42b281df00ba 0x4c13782710272 0xa9c19e803b01ea 0x326c076802280bb) (w 0x3d419e805d02a2 0x7a420f405d854e 0x57c0b2828f0202 0x40e41e81188203)) (q (w 0x18c4221839b005d 0xbe0028c6f0c66 0x234109800302a1 0x8a08cc2a701ea) (w 0xbc281838509ba 0xec046821300ba 0x40c3198d5f06ca 0x4c00280f50232)))) (q (q (q (w 0x8e153827104de 0x8c18e831f01f5 0x3d4153805d0232 0xbe243880e8047) (w 0x28c64d813b02f5 0x77c0ec809e8077 0x1760518c9b00b6 0x77c0ec84df0039)) (q (w 0x8c07a82711aea 0xa9c009804b00a2 0x23607d80a280a3 0xbcc02580510202) (w 0x3d4009800d04de 0x28a025c2a7067a 0x14617c813b09be 0x14207dc4df0045))) (q (q (w 0x3d4009833d0096 0x172025c2a70046 0x35d407d8c9b0102 0x3d400982a704e2) (w 0xc7c04640138046 0x12c15380f50026 0x12c17782f101ca 0x8e0ff8ca68027)) (q (w 0x627184e90001 0x12e301826d130d 0x253c03b84eb02b9 0x17654f87ce80a3) (w 0x253c00180510181 0xdd4331887c80a3 0x36341ac40818b0e 0x30632e881c811b)))))) (q (q (q (q (w 0x1eda072c1b91a11 0xd0207ac7af0cc6 0x4c15740fb849e 0x1c4c1a88b128027) (w 0x4c15541018022 0x40e0df82cf0027 0x174a08cc0510249 0x3fc03e41398be2)) (q (w 0x236046812480fb 0x49207fc00d02ed 0x13ac014413b85aa 0x566063828682a3) (w 0x6720aec60b0419 0xae40d7417580d2 0xde1b1803682ef 0x2ba0bcc65b0a49))) (q (q (w 0x7ec11540af8cc6 0x4ee09d830682f7 0x5d20bec60b0471 0x104401b4175855a) (w 0x60625782a2806f 0x1ffa0c1c3610acd 0x19643db41899532 0x13ac506418d8f72)) (q (w 0x66626e8028832b 0x26c0ab405180a2 0x21d41d588b88137 0x68625787cc833b) (w 0x6be26e80510969 0x203a02ec14f00b9 0x137427581b5829e 0x33a45468106837f)))) (q (q (q (w 0x7262ab8c48820f 0x16744ca842706cd 0xdcc1bd8d09148e 0x288c0de85b705c2) (w 0x33a20ebc5570496 0x168c04941e78046 0x3862cc80e083d3 0x232446a89d316cd)) (q (w 0xddc27184e9118e 0x13404f41eb89ba 0x78c58a809d00a6 0xf9438686b70446) (w 0xfb420b81eb00f6 0x7440e683690416 0x2d24660894b035a 0xd8c0e480770aae))) (q (w 0x177426e84d70e4a 0x24c2c184250ba6 0x15c1b284e909c6 0x24c26b85a309d6) (w 0x1361b284e909c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16309264599),(1,15033811097),(9,1121499123901980838),(12,1364607731268501518),(14,67706930240863943617773704),(17,9298240006267967332491),(20,214),(23,9298167939323516395550),(27,72845750544066088493662353),(28,4612217506962676211772),(29,67707963330605609383002251),(30,1008911880251703361),(31,136905372655769),(32,1139543212648169648),(33,1032515439619671655611281924127),(34,601697498894834647785387901062),(35,37783396506509885039239248),(37,126451958341722),(38,8966176092744035524821),(40,1581239),(42,1022419930287661190),(44,1058445978594369566),(46,1008893188419813407),(48,8117486230120816607376),(51,30509995299703008737437946126565901905083842576401),(52,1117021365884346474),(55,864793393640513594),(56,1049457470702010516),(58,972878685790216342),(59,1425454),(62,123158187466777),(64,74962034901242087692312619),(65,1089994266803847192),(67,38689980145717118780432426),(68,8929282597447173267601),(69,8892375595202806939793),(70,1085490669324083278),(72,927837191354318991),(73,8707921672962785788108),(74,1135043456143466526),(75,1053948423730757738),(76,1139543212648046768),(77,138554572284016),(80,1080987068421505055),(81,123158188507292),(83,37480832969659609914900514),(84,27918860406),(86,4361238059448159983270460796624946),(87,309521584181328978241045364815),(88,74961665804228828026634297),(90,1134990677303369759),(91,7969948304129068834952),(92,123155906789520),(94,1139547609419432119),(96,1134993976173797406),(98,133605830647955),(100,1040455773166362759),(108,123156980547728),(109,16241279006),(110,927828394321387598),(111,4722884429266077171738),(112,8892389113699881304269),(114,1053944579668443311),(115,86871619936321),(116,139104396075216),(119,4482892896340643333590559902236808),(120,1022435325195247754),(121,864793389546553375),(122,1117015862554927120),(123,1035951070201970790),(125,132504104665263),(126,1085484072456175761),(127,96768768565387),(128,8965959893568273334406),(129,136901748514951),(130,1117019162029252638),(131,8670987648019868377263),(132,1134993977717522529),(133,6936818031166705787020),(138,827020116834338899993043746830),(140,15033884801),(141,9187577560622870315190),(142,105563720745057),(143,846779546028187787),(144,73446966471086422723354653),(145,1117024661198004336),(146,1572993),(147,1035927980054863896),(148,626463553456856899838322901138),(152,1338782645162543749576811622776838),(153,9335137998015014060238),(154,1008911881526960286),(155,554655172496263940168741937286),(156,1139547611231699154),(157,138554572742785),(158,38689980141208571350736938),(159,16980123835),(160,136904701657303),(162,981886983952629915),(163,104576031436796394391986205),(166,1080987066475487262),(167,86871888822369),(168,159),(169,7969948304130478145689),(170,8634112177563386011744),(171,138554573062273),(172,8486475169636828995731),(173,9335061413179365482654),(174,31131869222130632009891854),(179,9335174031211019190460),(182,11585037196439035723823),(184,1139543209359646895),(185,1117012566570098778),(186,931005871798913197877985361976),(187,7626800101776549144912080545464376),(188,124526480426531339891343440),(189,1058448728581857422),(190,108203104088588605979025455),(192,571966081251154743316013768764),(193,1117024664621465805),(196,7084369466306188484638),(198,1135043455203942416),(201,105563720745112),(202,138555109400705),(204,225),(205,21436154476303134535663187721095340074),(206,579414880382029502872526667823),(208,8043465032006711877656),(209,1099011914909302966),(211,1135030262004121724),(212,199018785882147),(213,343045836853360450226045864755329495687247),(215,14429905052),(217,1094498968694907063),(218,1008893188419813406),(219,132503433502859),(223,118207970213918),(225,127008761372807),(226,127558852821169),(229,136904701427887),(235,73451135926201571194978479),(242,16242188402),(243,623994324019996184319509356719),(244,76171182131347190468690124),(248,123156980039704),(249,12953542813),(250,16711876801),(251,828746454143238289),(254,96768432914478),(259,16376553667),(260,76473745663681218024734920),(261,132506654998704),(263,14429978780),(264,7158165463547868733606),(266,16174817468),(267,76473745663681218024767700),(268,106115422724249),(269,1008906382692851766),(272,16711688337),(274,32340979549720044529565710),(279,128104917229738),(281,1121528812058198169),(287,73449401725068867697614982),(288,1135043457754038391),(289,1504311682250915854),(294,15033966745),(304,8855491099955487432747),(308,123155906756752),(309,1058442681200550027),(313,4929105909737411996040937256116362),(319,8265010623869043859485),(321,58034047809302028981575737),(322,1008911880251703392),(324,1008911881928704047),(326,123158188507288),(328,9335137998015013798062),(329,1683603422718953213516427619811334),(331,927827291655487519),(332,109411771653779054783848495),(333,1139543212648112304),(334,309519165923793816569373777949),(336,1139543207480066078),(344,1044962122310148135),(346,15503999161),(348,1117019163908300858),(350,9335137998013873062076),(354,8265123232005697019962),(355,9298240005718076661856),(363,8966135548799832473751),(368,1135039612953878704),(370,4722897966456124293162),(374,1135039612953878721),(378,6789108968389319221384),(384,981868288160776223),(385,8855364983771751915550),(387,138555110064257),(388,7674638264415126954119),(390,475421871420022898149662179425),(392,123158188638366),(394,11437499272096421175334),(395,11745239175),(396,32340979549718945017839630),(405,34758831188952601950634006),(408,1080977169931051089),(417,940907276197679305637558452284),(421,3652689537965578338310),(426,123159732289688),(427,4612217506961602338876),(428,1117015866715676750),(440,5608467799828595482655),(443,138555109933185),(447,1035941177416278150),(448,1117015863494377537),(449,1117015867520983130),(451,104576031409769848825667615),(452,1117015865776390264),(456,7416487435122425118868),(457,1139543212648358081),(459,12322861933837510909966),(464,1008912430007550105),(465,123155906789528),(473,136905372590225),(476,1121530463339176129),(477,1121519465470869656),(479,1116992773615968284),(481,100617059180686),(488,1116979579476705400),(492,4722830383871055749134),(493,118207970213985),(495,767570884840394081645648723983),(496,12322906976431257542726),(503,1116976278525452319),(504,13577366650333038239821),(505,105563720712289),(506,1117024664419229808),(510,1094477526070608022),(513,72846340956976084891861126),(518,237503102525555),(524,927825092632231967),(526,856725236946700783730016108570),(528,1053945679448522926),(529,981871590386704474),(532,12322934001327489499150),(534,1035933478015516769),(537,7018308004812538888719964559761467),(539,856725237389638869256136818714),(540,109412398870107956041179215),(541,7084261373319203307617),(543,118209782341785),(544,14429905049),(546,132505111437488),(547,9335137985369422233794),(558,16980123805),(563,1008919576833097806),(565,101716570980494),(569,1121515618656944322),(570,1094498968694833299),(573,1094498968694874259),(576,9298140877039728304144),(578,134702188167317),(582,133603750527158),(586,1117021362663121002),(587,7969961800084342595720),(588,1085494518957662409),(594,9335174031210683580598),(595,7018337715373039016012984512905307),(600,4746623651377128762809837198917662),(601,14429683864),(606,1117019165250478158),(619,1139544311555875029),(626,1053965470992777247),(635,4722884429816101527578),(636,981890282487029850),(637,1040428282691068039),(644,1008911879848591391),(648,132506990739623),(649,16242229475),(650,16242262243),(657,1053965470993203306),(661,1008911881325494369),(663,1135030265225158734),(667,14020088512500852293692),(676,127008761372883),(681,136905372598448),(693,4722830383870988599310),(708,132506990420144),(785,4722911483303528431672),(790,8486511180284925698087),(811,28992077942),(822,14351864145614343323654),(830,3449143),(833,3547451),(849,846779546028261515),(851,96768768688167),(862,5829855740962542395422),(864,11437526296992653131814),(871,3547447),(881,15705358563),(885,3547457),(886,4722897938415691907094),(900,3481935),(901,3514703),(905,124804368777350),(908,130307833077937),(910,3514715),(914,1121529913046393045),(920,132506990731457),(922,3449191),(927,139101174366365),(928,163354646046384696539016463816118745096239),(944,1094477525197996179),(946,13356465085861937504303),(948,3449203),(958,1116972981198831736),(961,136904701657304),(969,28186771574),(970,28455207030),(1055,2974031),(1062,12765628834750780792858),(1065,12765583798204147130397),(1069,819735405792378934),(1174,8264925050529462878257),(1176,13208413754460270772294),(1177,12322934001327489499206),(1184,2941231),(1185,9150621011627119288416),(1188,3449209),(1190,977399330331181209),(1192,27717009526),(1193,4353940561485835731023),(1194,4612231011162810408985),(1196,12765561280205473407007),(1200,1080947480969617473),(1201,25301090422),(1203,544999334170386520),(1204,972861642218995769),(1209,972878686461304982),(1212,11142297321521979711530),(1214,8855419025868775497821),(1215,28723642486),(1222,136354878374007),(1225,123155906691137),(1226,8965991420966902775942),(1231,1121523864993988761),(1232,851266649557827642),(1236,6973580914923319853086),(1238,22482518134),(1245,3416379),(1248,9298212923638247186507),(1251,1008886590141939808),(1255,3481903),(1257,1117005969500332110),(1259,511825890460695956644882892534924610175072),(1265,14315123807345938333762),(1267,1116992773750186014),(1273,67706745750898610778406958),(1274,1058448728581857446),(1276,1116998272918937664),(1277,1117015865104982112),(1278,1085473625686343855),(1280,1139547611231699122),(1283,8633923006042299809963),(1285,3416411),(1293,1117015863494451230),(1294,136355549806721),(1298,1117015865105063990),(1302,15503745190),(1307,1117019166458519654),(1308,842269899086766219),(1313,132505715417264),(1314,1135030266030686301),(1315,96768768655499),(1316,1116996074097524888),(1317,3383659),(1318,1008919579114848334),(1321,1135039612953886896),(1322,1135039612953501872),(1328,1053967119858139311),(1330,13872496542762679066649),(1331,9298275992726473170974),(1348,129207784136843),(1358,1116999922856960055),(1364,12953264177),(1365,3481963),(1370,3416427),(1371,96768767647783),(1374,139102985756733),(1375,977391632407462054),(1380,34458075586179676921987090),(1381,1139544860908855483),(1382,7464553198301734487226637532143696),(1383,905332938857906342),(1396,16712106200),(1401,12953518129),(1404,1581244),(1406,136905573728361),(1407,8966176068551893532811),(1411,972895729361297543),(1414,136905573982409),(1417,1094498968359362743),(1419,563016481593032760),(1420,38689980141205272815878223),(1421,4612217496515839148106),(1422,2028466290842674116885172300431366),(1425,100617193570454),(1434,1099011914909311159),(1440,18136064199188363872485390),(1445,12953518225),(1448,139101174431901),(1450,27918336118),(1451,9298276039463033012434),(1467,73450914385104509913620614),(1468,837769598262952107),(1470,4722897940064623738906),(1471,12953452697),(1481,1135044011470176432),(1482,15503999174),(1484,1139547611231781084),(1485,1085495067438227601),(1493,4722897940614983598106),(1504,133605831123122),(1510,23287824502),(1511,104576695564619044209549341),(1514,968373981952786457),(1517,127008022913177),(1524,1139540462862344379),(1525,12214255646),(1533,12952477745),(1539,138554573152451),(1541,7158129430352400441490),(1546,133605831155925),(1564,1089974476467519658),(1567,819738701575143455),(1571,8633913992245169733770),(1572,127558852821167),(1573,8670987648019868237962),(1574,12953264273),(1576,990895282651816076),(1582,127005405601962),(1590,896344759033901351275193958474),(1592,8966135548799832473746),(1597,8634085085593119088683),(1599,8634085135073625366571),(1613,123158188507280),(1619,1135039063265132714),(1624,8929021365024385925136),(1625,7158183480145401471146),(1626,9150688559029829476539),(1629,1135043461848514738),(1633,12416573610),(1646,12953444505),(1649,97318524502158),(1654,16711688368),(1655,1139544862251368636),(1658,56523776109114665687195678),(1659,7158124910808176648326),(1669,128655344214191),(1672,1139516821147680944),(1694,8043492070650799120522),(1697,9298276039463032807607),(1699,106115490054319),(1700,136902151209135),(1701,930969599633477189230731780152),(1702,8670843516337842946223),(1704,106115422879901),(1707,8634121186418619629703),(1716,1040455773166289047),(1721,1094501713648107550),(1732,8265123242997524987979),(1734,16712081601),(1736,1139516821147631786),(1741,711654509138894875),(1743,123154966241305),(1747,1053929183887835233),(1750,8265006132368206061703),(1756,968380582781444234),(1766,114358941237388),(1777,837770698042949747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138c04984d70b45 0xf2029c36509d2 0x13ac10982890006 0x118201ec05109ba) (w 0x84400882a7004a 0x92c0dc81b7045a 0x10941af803d00ee 0xd8c5e0804d02b2)) (q (w 0x64a01ec053182a 0x24e179805782c6 0x2766258a8905f1 0xc04e82150125) (w 0x3e4230409f820e 0xbbc625800506fe 0x31c40838003013e 0x1340ac8053007a))) (q (q (w 0x137427584e309d2 0x2f0460a83630002 0xf621285d3089a 0x24ac3ed8a6510e1) (w 0x2994430404d920a 0x14e25787cd11ea 0x240c15f80d70dd9 0x11ac088409f8f9e)) (q (w 0x118400f80250056 0x734659401f81d6 0xea0c9c1f90d46 0x129c47b41c98636) (w 0xbf40e48a450c86 0xc00f80110326 0x25443c0815909d2 0x13ac4c6897f0e3a)))) (q (q (q (w 0x72626e837709c6 0x2914029831b0a11 0xddc17e8643005e 0x27c407404d809a) (w 0x27e57c83f280a7 0x13404f805310c5 0x25443b987810392 0x42758c71131a)) (q (w 0x1c941bb825d06be 0x174c22685dd09ba 0x135c271803d084a 0x30541b18bc102b2) (w 0x4ac3018baa809b 0x23ec4818897060a 0x203c48288e910fa 0x14623409f86ee))) (q (q (w 0x11841bf80250056 0x27c1f9800301da 0x13a4026805104e2 0x30541b184dd09d6) (w 0x10945e0825d0e4a 0xae26b84e3007a 0x1c429d404d97b6 0x1c40e7810e80e3)) (q (w 0x30540268c71017e 0x10942e9844d1782 0x1c627583f30056 0x5240a2804902d1) (w 0xad45a582688093 0x1c4275802b09ba 0x91c1028c5c821f 0x31c4005810f0006))))) (q (q (q (q (w 0x109426e807100a2 0x58a038c02b007a 0x4845d587ed05fa 0x14463889fb018a) (w 0x316407887d0256 0x2eac4fd804d0a11 0x4ac0628897060a 0x203c48288e910fa)) (q (w 0x97400084eb00e2 0x137439283771782 0x138c21285d3089a 0xe447f404d89ae) (w 0x1fb411f82fd03ae 0xc38e80c9179e 0x218c4fd805312fe 0x241447e88e91192))) (q (q (w 0x9741af84e9101e 0x177426e872506ee 0x138c01e84250ba6 0x2f0402682710056) (w 0x28a038c4eb09ae 0xbf4659823f048e 0x3164ca81f906ae 0x1fe411f81911341)) (q (w 0x235440e891f028e 0xddc4bf871d018a 0x75c09140c585ba 0x125427489d30302) (w 0xefc18989f8821f 0xbf4659823f048e 0x13a40628241021e 0x7e413884dd09d6)))) (q (q (q (w 0x6f435140c5932a 0xe40eb88f0821f 0x5cc47b810f05fa 0x3244ca80c511de) (w 0x174c2ee872506be 0xac271803d084a 0x135c5e0804d04e2 0x7cc0a7402b80e2)) (q (w 0xac001803d87e6 0x1374275804d00e2 0x136275803c8057 0x31240ec8a2d0089) (w 0xafc3114045837a 0x26b449940718c0a 0x1f043ea83a50c0a 0x1f343e987c90fb2))) (q (q (w 0x1340228002818b 0x76462e404589ba 0x271c00181f91892 0x13613a84dd008a) (w 0x116401d813f16ad 0x426e84eb172a 0x13406781410056 0xac26e8045138e)) (q (w 0x176a01dc1c304ea 0xee01d80458a92 0x2024463812b10ed 0x3260b0814e809b) (w 0x116413b81c10a81 0x43e022803b0856 0xad40e08d69055d 0x218c4fd80528243)))))) (q (q (q (q (q (w 0x14c1a083f280a7 0x77c0888123943a 0x17c412e855703b2 0x150422a81dd0a76) (w 0x2ec26e84eb0a76 0xec0908c71017e 0x44608785d3008a 0xd9c2ce85570a21)) (q (w 0xc09141458932 0x51415a81cd037a 0xac26e85f10222 0x13ac24685d304ba) (w 0x11401d810f0242 0xec0a08b568077 0xfca01dc02b021e 0x33b4142404599da))) (q (q (w 0x1ec2b54045808a 0x203c46488fb10c6 0xc0ec8044821f 0x112088c4eb09ba) (w 0x137427582690492 0x121423a80d08243 0x4846dc811281a3 0x13a427181e7091a)) (q (w 0x7640e981df148e 0x46c31386290222 0xf5c1e685788223 0x46e12482688227) (w 0x482091c99f0241 0x112090c12305b2 0x48e26e84eb03aa 0x9d417980cf0191)))) (q (q (q (w 0x18d422885db16f2 0x78c089810f0246 0x138c2748ca703d2 0x55c01d802b0002) (w 0x48403b84dd0006 0x43a064c11109d6 0x1dc0f18111807a 0x8c0f38c4b0006)) (q (w 0x13a406485ff0346 0xec01584eb09c6 0x17fa064c4dd02ae 0x2cd400881038206) (w 0x15a011c023180e 0x410083251512 0xc06784eb00a2 0x32423d802309ba))) (q (q (w 0x23d2011cca70056 0x2a240a441138096 0x406780568243 0x13ac23d81210056) (w 0x13a427181e7064a 0x10fc06480510046 0x15a011c0c90046 0x40c08040c9864a)) (q (w 0x43a080c47b166a 0xec6c6812507e6 0x13ac03b84dd0006 0x312c100810103c6) (w 0x138c27480230056 0x10ac13a85da8207 0x40c1bb8110821f 0x312c10081e30202))))) (q (q (q (q (w 0x138c274803b0056 0x13ac03b84dd0006 0x14457f80c88203 0x33c54484eb0002) (w 0xac26e80030016 0xdc13440c98202 0x13ac081c45108b2 0x341b384dd0006)) (q (w 0x138c27480e10056 0x100a088c1010046 0x11cc31a846103aa 0x32407c811116ae) (w 0x3400583670ac6 0x13ac0018101000a 0x38401d802b09ba 0x32627184e90046))) (q (q (w 0x68c2ff82330089 0x13ac01584dd091a 0x38406481070496 0x38627484e30046) (w 0x44166808504d1 0x11ec26e84eb0422 0x3840dc822d036e 0x8e01180c90496)) (q (w 0x201c4598191111d 0x13ac07080510046 0x734591402389ba 0x116c0228b568193) (w 0x13ac26e82af01da 0xfcc04f40e18056 0xb3c6a18cbb04ba 0x15a04fc051059a)))) (q (q (q (w 0x138c19280498092 0x137427580030002 0xc06781b300a2 0xac23d84dd0372) (w 0x18d40ec80e08203 0x116c2ed8b57054e 0x386080802b08ae 0x404070809f055d)) (q (w 0xec26e84eb09c6 0x12c02388f0813f 0x23a023c4af11da 0x11d2003c0070016) (w 0x23da025c0cf0176 0x30440740cf9382 0x10743058bcc8183 0x203440987ff005e))) (q (q (w 0x116c0ea897281c3 0x4060158b5708a2 0x4040ec81d5133d 0x11fc16c8b068203) (w 0x23f416380868223 0x4860ab88e91192 0x235449280cf0229 0x23c402380ae822b)) (q (w 0x369c1f183a511ea 0x484198811501ba 0x4444c6897f0e16 0x291c03181e3011e) (w 0x55c080822d0452 0x138c011803b09d2 0x137400184eb013e 0xe940b783e2808f))))))) (q (q (q (q (q (q (w 0x63c24087ad109a 0x25fc3858b551416 0x65c033408f8cba 0x1e7c1d28b190166) (w 0x2034409802f01c2 0x1c2c04788050ff6 0x19e32e8da712fe 0x1e5201fc03f1319)) (q (w 0xe5c5c9870906ee 0x33c3dc806d0496 0x154c0d5406d903a 0xfe424087ad0496) (w 0x1b432e806707da 0x1882036c0dd1b4e 0x2c458c89490c7a 0x21c177841b0f26))) (q (q (w 0x32ec5ab83771206 0x8a45c9854303c6 0x241447e824b14a6 0xfc03688e91192) (w 0xec01584e9008e 0x13ac04f84e30046 0xfe26e800305ba 0x8b4114808513e5)) (q (w 0x10ea023c2130492 0x31341168a47010a 0x137400184eb0492 0x1374001803f008e) (w 0x2141b8403f821e 0x9241168a4719ea 0x1f545c98b56808f 0xe9458d84290836)))) (q (q (q (w 0x1c2c3e487cd0fa6 0x4c2036c65d12fe 0x52c05983e706da 0x3841d281ef0962) (w 0x203440a802f037e 0x1b40c588051012 0xf642b58231034a 0x25fc38584dd09d2)) (q (w 0x1b627184eb0cba 0x1cc258814b0525 0xbc0df80e100f2 0x13a440287fb1012) (w 0x1ce26e84eb09c6 0x1b4039807b0831 0xdda036c4e90cba 0x1ce09281571b1a))) (q (q (w 0x1374084806d01ed 0x30fc3ff406d89d6 0x49a036c4eb00da 0x182c07b407997aa) (w 0x11c03b806d00f2 0x43c16e802b09ba 0xec011809f007e 0x13ac26e826909d6)) (q (w 0x7cc02e4047807e 0x11c40787cf00fa 0xfe27584dd007e 0xc0dd8cf70455) (w 0xd0403e8c9b0f9e 0x73c0e6880f1166 0x182c529812103c6 0x23ec43181d3039a))))) (q (q (q (q (w 0x13ac27184dd09d2 0x74c0e68a52808f 0x1e6050881680db 0x19c67a8b4b0a55) (w 0xc0c30581cd039e 0x202440987ff103a 0x228a033c06d05ba 0x267c257860b015e)) (q (w 0x13e421688a510ae 0xd041f98a4d09ca 0x13a40e981cd039e 0x64427584e309ba) (w 0x11c036807900ce 0x138c274810f007e 0x8c01d84dd09d6 0x267c022403f813e))) (q (q (w 0x13ac0e981cd039e 0x2c1c09b404789ba 0xb6423f822d092e 0x326c05180030066) (w 0x13742758ced008a 0x9a45a583f2808b 0x1140ec81d5133e 0x11602384dd09d6)) (q (w 0xc1403b8d49112d 0x21c01c81ed05fa 0x21f416388ff0c16 0x23ec48288fd10c6) (w 0x55c02288e91192 0xe626e84e309d2 0x2e4c125825701b1 0x68c2ee85ff0072)))) (q (q (q (w 0x13ac011809f007e 0x8e01d802b09ba 0xf841f180170cd9 0x188c1c684f313c6) (w 0x342c5a881890c42 0x1ffc53287bd0006 0x4bc40288110542 0x1c2c0958d9b025a)) (q (w 0x12ac3c9894912fe 0x2d5455a81a9095a 0x2d440794017874a 0x29943e180031a16) (w 0x200442a8889058a 0x282c4a484a3002e 0xe945aa87931632 0x198c12683ee802f))) (q (q (w 0x5e00b81251436 0xc62680070455 0x198c12a818b0fb2 0x1a01cc1251436) (w 0x92c115822f0116 0x5b455e8298800f 0x21545328888807f 0xc03b803f0f86)) (q (w 0x26ec55a8949000e 0x81401c8b550f26 0x176c638825d0016 0x263424680170836) (w 0x6b43608890802f 0x78c17e822913fa 0x293201ccb7d1756 0x106c42987e716a2)))))) (q (q (q (q (q (w 0x92c01c825d0bb6 0x29943e480031a16 0x1e4c50586cf1292 0x21dc4698b550cae) (w 0x5c42e804d06b2 0x2d442724017931a 0x1a01cc8530fe2 0x31c4003c00b040a)) (q (w 0xc68580390836 0x282c4a48a650fa6 0x24743318b550f26 0x5c40a88691106) (w 0x291a00bc98d091a 0x92c685820500ea 0xe403a82288073 0x1c638845108b6))) (q (q (w 0x1f340018d0b0496 0x198c3c9894914ca 0x137400b886111ea 0x13ac27184e90002) (w 0x8ba00bc98d091a 0x192417585b703c6 0x1a0c05489fd05fa 0x106c251871f1416)) (q (w 0x342c125800718e2 0x1e2f8898d091a 0x1ec06b80190445 0x1dc3e7862d03da) (w 0x4ac1d280070006 0x232447e886310fa 0x137400b880f11d2 0x13ac27184e90056)))) (q (q (q (w 0xec01181a30be2 0x67407e8268800f 0x5e03b80030232 0x1ec5a0812b0225) (w 0x12f4034810503da 0x34c12e80170572 0x74c0ee82af0556 0x194c2dc85b705fa)) (q (w 0x40c1b3401780ee 0xc32482070ba6 0xec07280170b3a 0x13ac26e80010056) (w 0x6601184e909c6 0xe61b380fd0889 0x2400682831181 0x6ba01fc0510072))) (q (q (w 0x188a022c00100c2 0x1f1c460846f0c06 0xfc01c88b51166 0x5c2ce8019008a) (w 0x407280030096 0x13a4011803b0056 0x137408c84eb09c6 0x9a200bc00708f6)) (q (w 0x13ac064825701da 0x1e003801709ba 0x1c2f88b0d0411 0x1e011802b0002) (w 0x116c10b80c90031 0x174c0d1865108a2 0xac00080070bba 0x4ac47440078046))))) (q (q (q (q (w 0x8ec03d831907e6 0xae425e8069020a 0xb0c3e7401787ea 0x8ec1f98381066e) (w 0x644b088fe8033 0xa2400b86570dd6 0x39200bc0510232 0x5e00b80770236)) (q (w 0x400b82fd0091 0x1c27184e90076 0x13ac028847b09ba 0x5e01584410096) (w 0x4e400cc4510179 0x28a00bc023002e 0x116c16b403f82ca 0x13ac26e828c808b))) (q (q (w 0x240c4a189d6808f 0x1264c68a1d11fe 0x188c6a584f50865 0x25245aa8a0b02ee) (w 0x13d44ac404d8f26 0x227c43983a512ce 0x1340c4819109ca 0x293421684f90712)) (q (w 0x25240248b551416 0x19e50e898d0f26 0x1a656480ab18e1 0x206a036c1891035) (w 0x234a03ac8131a96 0x19a03cc8cb1a96 0x13ac01d85dd09d2 0x8c00b81a30be2)))) (q (q (q (w 0x19e271800709ba 0x1f647d8d4b1205 0x23b409584f51099 0x2d5450586231a96) (w 0x1a2043c7931292 0x106c21a836b095a 0x4ac1c383e1109a 0x21c48a890d11ea)) (q (w 0x1d403c807d07ee 0x1c2c5aa8a0b0b7e 0x26343c9894912fe 0x2444026892280d3) (w 0x5dc03488ff119e 0x26343c9894902ea 0x2d444be404d943a 0x23fc44288cf0866))) (q (q (w 0x204c0c287ee80d3 0xc8457985b10a8a 0x25443ab83f7159a 0x1e61598a1d131a) (w 0x2d44242839102b1 0x1f3c2ed8c7108c2 0x259c15f841b08c6 0x23f4431887d070e)) (q (w 0x1e440788e911f6 0xacc03480450002 0x26345aa8a0b009a 0x13742ee85f1143a) (w 0x1e627484e309d6 0x934566832107a1 0x403c890307ee 0xacc03489510eae)))))))) (q (q (q (q (q (q (q (w 0x2d545058067009a 0x17c450e803b131a 0x1c00b81a30bba 0x138c27584dd0046) (w 0x2d4414b406989d2 0xacc03488091192 0x17742f88067009a 0x13a400380170346)) (q (w 0xec26e84eb09c6 0x9340a740078046 0x8c5a884eb09ba 0xb4c22e83da802f) (w 0x1d200bc023002e 0x263440b806d12c6 0x352c2318968809b 0x227c4a489670066))) (q (q (w 0xe2421681910f26 0x5c0268c9b07e6 0xec4c6804509d6 0x137450e81a30bba) (w 0x2d4413f87ec802f 0x12415982bf0f9e 0x240c3c989491a96 0x203c47d886311fe)) (q (w 0x8c26e8a1d002e 0x177401d898d09d6 0x14414240178346 0x11626e844107e6) (w 0x4cc00b84eb00a2 0x13a42718023000e 0x4e400c84a4802f 0x1e0118007002e)))) (q (q (q (w 0x17c409c845115d1 0x56c32840178046 0x1c0008acb09d6 0x83a00cc4dd0046) (w 0x338c6054049863e 0x13617d8143009e 0x7e400880310219 0x13ac27180d1009a)) (q (w 0xd44003810f0056 0xc00c85cf08b6 0x2144c9404d89ba 0xc408b802d086e) (w 0xc7c11f82f70376 0x13ac0548a0b009a 0x116c20d83510046 0x1374001810708b2))) (q (q (w 0x173c27484e3000e 0x864094404d8032 0x8c27584e3009a 0x642e78007021e) (w 0x13ac09480a2809b 0x43c271802309ba 0xf4284404f800e 0xd9c01b806080cf)) (q (w 0x19c40740378b3a 0x13c18f8af9007a 0x1374275898d009a 0x5c00380230076) (w 0x173c1fe80190b9e 0x66003845b0032 0x167407e838f082d 0x1361a685b70b76))))) (q (q (q (q (w 0xbbc16d8cc30005 0x272027c65317d2 0xdfc1b0859f03fe 0xcfc16d4061800a) (w 0x2654012846b0006 0x13741a6804d00c2 0x13a4271803b0056 0x1c58985db002e)) (q (w 0x962e980230c92 0x1c58980eb1491 0x174c0118649002e 0x10ea033c02508c2) (w 0x19c07c89c705a6 0x2c4c08784dd09d6 0x19e0128461000e 0x14351800301f1))) (q (q (w 0x1924012846100ce 0x7540e781dd009e 0x8c00084dd09d6 0x174c2ed8017021e) (w 0x9600380191626 0x1a8c523831f02a5 0x32d419d404f8006 0x198c0568a9d048e)) (q (w 0x26543be89c710b6 0x5c087802b09ba 0x176c12e80071626 0x2da033c5d30bba) (w 0x13c0c981d1063e 0xc0758067001a 0x64011802b09ba 0x13e22f8025000e)))) (q (q (q (w 0x34f401b81830b3d 0x27201bc20305f2 0x194c01b80698126 0x344411681e10092) (w 0x13a427180230002 0x9401d80170bb6 0x14015804b08be 0x6c01080270012)) (q (w 0x64589804f01f2 0x162758007021e 0x1c27484e300d1 0x4275802b0096) (w 0xf5c6e6825a804f 0x1c641cf8367088e 0x8c329802b004e 0x2422f8af90002))) (q (q (w 0x13c07c801b0042 0x764003810f1626 0x13ac00c85db000a 0x6e18e80488013) (w 0x46c00380230012 0x1374275804f000a 0xd9c2b1804c800b 0x261a6859d0496)) (q (w 0x8609283f300a5 0x1374275801b15f2 0x2c4c2ed825d0046 0x9e00c8017000e) (w 0x240308b071329 0xc01d80010ca6 0x11841a684dd004e 0x642ed8025000a)))))) (q (q (q (q (q (w 0x13a42718023000e 0x7c1bf40098056 0x2418f80d10722 0x1423080270006) (w 0x137400c85d3004a 0x13a4011803b0056 0x6c0114005800e 0xacc0564009800e)) (q (w 0x43c033877d10b6 0x1c5898455002e 0x174c2ee85db04ba 0x351a00cc12508a2) (w 0x36b4016401b85a6 0x47c00c80310376 0x1374275801b041e 0x24002845508ae))) (q (q (w 0x92c5214019800e 0x6424983610b3e 0x137427184e9020e 0x1400b80070056) (w 0x401180090ca6 0x2be400180568033 0x290c2cf809d05e6 0x194c00384e909c6)) (q (w 0x176c00080230012 0xd8402584eb08a2 0xac00c80030926 0x6e00284dd002e) (w 0xb4048825300ad 0x167c04e8b7705e6 0x8200fc1cd0006 0xe7400d801f04aa)))) (q (q (q (w 0x12c249835b06c2 0x2432980190006 0x11542ed8b1304ba 0x13ac002845108ae) (w 0x8c015800109ba 0x5c00384e909c6 0x15b441f83e2800b 0xf0c0788272800f)) (q (w 0x2600283530372 0x124a00bcacf06fd 0xb6c00b8461157e 0xe2200bc4dd09d2) (w 0xacc23181250c46 0x5c01982f5092e 0x92418b84dd09d6 0x5e32685dd131a))) (q (q (w 0x17d400b80e30519 0x194c5cc864d0646 0x137411481fb0aea 0x2428784eb0002) (w 0xd4c18b80110856 0x26124826b000a 0x28c00bc0e305e9 0x4427584dd051a)) (q (w 0x73c0e88353062e 0x92413580050012 0x7ec02a87608013 0x125c02f894c8033) (w 0xc94023803318a2 0x137427580a30032 0xd4c18b80110002 0x24124826b000a))))) (q (q (q (q (w 0x664a684968013 0x137427580091935 0x2627584dd0622 0x18d200dc4eb0089) (w 0x7e2ad81cb08aa 0xcc52380170021 0x28c146824909f6 0x6f426e84eb1936)) (q (w 0x27ec6c482e48023 0xd4c008402191fa 0x4600280090dc6 0x20346b989e70279) (w 0x125c05140239012 0x14fc6ab84550e26 0x7740ed82db148e 0x13ac26e801103aa))) (q (q (w 0x2437181bd0036 0xb641464011800a 0x44275801f09ba 0xc4400280090dc6) (w 0x1082004c4eb09ba 0x2b2c18e80118b9a 0x7e39f814e8037 0x7c47e8d89000d)) (q (w 0x119c03b858300f6 0x20040f68022800f 0x6c0038a1b1ae6 0x82c001807707da) (w 0x1b8c170873103ae 0x426e84e309d2 0x95427580510a0a 0x2400283531b1a)))) (q (q (q (w 0xa6c19082bc8003 0xd0a003c25501d2 0x254417e81dd0f02 0x2074017833f0682) (w 0x138c50d81bf000e 0x263412a84eb09ba 0x146c680010a1e 0x682003c00900a2)) (q (w 0x175c12e80530316 0x69c32086450bba 0x138c1348039084a 0x25443c0800704aa) (w 0x143c4c684dd00e6 0x2402883531b1a 0x1664002858309d6 0x2412a85890002))) (q (q (w 0x2412a833f05fa 0x400482550132 0x600484dd049a 0x13740018cdd0011) (w 0x6e19084b2800f 0x2be200fc24714c1 0x6e00380090036 0x35cc40b81811039)) (q (w 0x8e404880d101e 0x82012c18b0189 0x8c012887d18f6 0x77417e853f06d2) (w 0x8845a5833f039e 0x7c03b826904a6 0x1c000850509d2 0x1cc275800900a2))))))) (q (q (q (q (q (q (w 0x138c00286e309ba 0x44318401f8036 0x27ec6a4855b05aa 0x2ad43f68b550636) (w 0x23fc4828439053a 0x141447488c911fa 0xf4371807300a2 0x24003800109d2)) (q (w 0x138c26e800509d6 0x5e2008c01f0036 0x207401784391496 0x203c6b98303102e) (w 0x1b8c0088809101a 0x141427584e309d2 0x1400d80010012 0x11bc40d401189ba))) (q (q (w 0xbc134822112a6 0x203c02c88170f7a 0x427184e91012 0x13ac0048051000e) (w 0x7e00884dd0036 0x2d5417e80430f85 0x94c093833f007a 0x14400382690316)) (q (w 0x6c03984eb0012 0x14008850f09ba 0x138c18080b5003e 0x8600f801b000e) (w 0x98c58e8ac90945 0x11c4234836d0256 0x255449883f110fa 0x240c02989430636)))) (q (q (q (w 0x367c1298221067e 0x1c7439a817f0fda 0x25444bf87930eae 0x23fc3e789050c16) (w 0x23a4464886311f6 0x7c01088f91056 0x6c03980110a1e 0x240288001000e)) (q (w 0x13a42df80050a0a 0x626e84eb09c6 0xa2002c3ef1035 0x337464d40078002) (w 0x1ec0fe400984d2 0x554636401180c6 0x25a00dc8ff11fa 0x20a00fc1250cc6))) (q (q (w 0x36c0f289010316 0x8e14d82bc8043 0x1f5c4508cb116fd 0x840c58191031e) (w 0x8606d81e51202 0xb9a011c0230081 0x1f52012c315156e 0x198c33387d91b1a)) (q (w 0x21ac3338862804f 0x9e01387ce8057 0x3634130866718fd 0x7a016c0770102) (w 0x66447e401f8cce 0xb4092402f803e 0x196c3d9402d8426 0x363409240318f72))))) (q (q (q (q (w 0xdc09f8376806f 0x59c61c4039824a 0xe40ab8a1d063a 0x4940288199005a) (w 0x196c40b402d83c6 0x197448b4039903a 0x19643ec403b91f6 0x19743d7403d8fb6)) (q (w 0xc3ed40418f72 0x10c32e81f08087 0x9e01381248087 0x5f200fc01f11f9) (w 0x21c2022c9791282 0x49402888630cba 0x12657e8044808f 0xe2025c2550249))) (q (q (w 0x6640ab403989c2 0x2c101404d8096 0x4940288c3904f6 0x28740b3827902ce) (w 0x84c09280510332 0x492026c04d0096 0x136026804f867e 0x1b8c2dc86490345)) (q (w 0xc7413c804b0416 0x12e026812500a2 0x1ac29783b30081 0x1061bb80c100f6) (w 0x1ac046840501e9 0x36340258a1b00f6 0x1060cc81250082 0x12e43e86631111)))) (q (q (q (w 0x17405c82d303ed 0x9dc50d80bf0176 0x14418e83211b1a 0x14e0cc804d024a) (w 0xec0ae80d70085 0xb4109812505da 0x3040cc804704ba 0xee0cc804100a6)) (q (w 0x31c2f883b90271 0x55c18e827704f2 0x1060928051143a 0x160c32487650345) (w 0x49418e80510e62 0x6c41ef82248087 0x2aac33e8043146e 0x30c17386d90dae))) (q (q (w 0x9dc13c8a250096 0x14432a831d1b1a 0x10e09282fd04ba 0x10c023c03706ed) (w 0x66400f80410076 0xc5201dc02d009a 0x273c33e897917f6 0x99417386d90dae)) (q (w 0x11a020c1b1024a 0x84c06c40438332 0xd0409240478332 0x11c12c8b9b03ba) (w 0x11e0cc808d024a 0x11a026c0070041 0x11e0cc808d09da 0x2892029c2150249)))))) (q (q (q (q (q (w 0x13409280510082 0x12c17e8731146e 0x36340168053063a 0xf92020c1250086) (w 0x286a026c2250562 0xfb4026807b09ce 0xe0c51b85570416 0x2aac2b782990a0e)) (q (w 0x99417386d90e12 0x289417e831d0096 0x49412a80511b1a 0x1c010851500a6) (w 0x11c01680410b06 0x1060cc8043003e 0x21f2021ca071b21 0x2d2a023c8850cce))) (q (q (w 0x492025c1250276 0x1774024404d84a6 0x169c3a0819b0566 0x2ad42b9856f068e) (w 0x141c02286af0a32 0x2442022c60d12f2 0xcf2024c8fb0cce 0x10467740538c52)) (q (w 0x11402481c500a6 0x84118802d008e 0x10c02081670a2a 0x66409282130076) (w 0xbe0178125067e 0x14402081990055 0xbe017802b824a 0x10e50085f10771)))) (q (q (q (w 0x5406a80650695 0x88c2e28235056e 0x177410e8315054a 0x156c29d8631035a) (w 0xb54132802d0caa 0xadc0534015824a 0x1d042b9856f046a 0x540248507008a)) (q (w 0x20bc48488bb0f66 0x7c3068041005a 0x11400a804880a7 0x14c333892d0f5e) (w 0x7c020802d0426 0x1245548044802b 0x7c020802d024a 0x1e0c23f8028803f))) (q (q (w 0x1da400a8027003e 0x1b5c4e78aab0cfa 0x11c13282e70db2 0x10c01085150332) (w 0x18e4020803b005a 0x494017831d05fa 0x88409240158056 0x66450e4015802a)) (q (w 0x49200ac0150082 0x122c0fa401f99da 0x54020809a804f 0x61c01387da8057) (w 0xac32d804b0062 0x540ab8307024a 0x540ab80390082 0x61c04a40158082))))) (q (q (q (q (w 0x60008020804f 0x9a2003c0070a25 0x84c0018199009a 0x172010c4eb0332) (w 0xdc0a681570642 0x8419f8199024a 0x494109800309d6 0x492010c0290332)) (q (w 0x287400a83770726 0x8a015c1990042 0xddc50e812504aa 0x8e00a81990042) (w 0x494011831d0521 0xddc50e80150426 0xac00381990042 0x1dc123804e800f))) (q (q (w 0x287200ac125000e 0xd0400f819902e2 0x5418e800700ee 0x1c03b8247024a) (w 0x3ec1834015824a 0x54092800700ee 0x9c00a81948043 0x7742dd8413031a)) (q (w 0xddc5bf803d0042 0x541838125049e 0x91c00f800700ee 0x1e0038077024a) (w 0x206a00ac4f10775 0x16fc28a401f8d7a 0x8e00389508043 0x25fa013c0070cad)))) (q (q (q (w 0x1c3ca402b800e 0xbe003840c805b 0x222018c00709ed 0x1c06f40378b7e) (w 0xee00382e48073 0x592003c00700e1 0x86a01ecc510292 0xc66e885702a2)) (q (w 0x62c5f540418332 0x66443180410f82 0x6600780188083 0x10e0b5819900b9) (w 0x10c265845d0519 0x132c1aa404382d6 0x6d2022c45d0052 0x10c022819902a2))) (q (q (w 0x9613280248087 0x13ba022c12b0061 0x29943ff40018002 0x1dcc021805114ce) (w 0x18040cf80231006 0x2292021c81b0f7a 0x6443dc87db189a 0x241440e818f0316)) (q (w 0x214186404789ba 0xc2402d843a8093 0x12408e83f3014a 0x378a024c4f11936) (w 0x13a400081c70026 0xb4426e84eb09c6 0x552009c4dd0006 0x23f41d2803b037a))))))))) (q (q (q (q (q (w 0x44116817b03c6 0x218c30488e900c6 0x15041d282428023 0x6f44fa802111fa) (w 0xacc095832a8043 0x35441a082fd10fa 0x10406b8253067e 0xe8c3e7826900a2)) (q (w 0x2025c80f051a 0x23a409584e90062 0x1374275880f09c6 0x78c35383148063) (w 0xcb401380390d9e 0xc407812b0062 0x23a40258b7f112e 0x13ac27184e90002))) (q (q (w 0x840aa402789ba 0xac008803b0e16 0x35340f18523074a 0x232440788b31966) (w 0x4474804b0006 0x8452a801a8063 0x2aac1d280e305ea 0x4429189c70e16)) (q (w 0xcc18b802b005a 0x28e4018831f006e 0x28c64d802710fa 0x2324407828b16fe) (w 0x4474804b0006 0x137427484eb09c6 0x4422088628023 0x138c00088e90096)))) (q (q (q (w 0x4626e84e909d6 0x23ec43180131205 0x12c30386090c02 0x1374271800111d2) (w 0x22009c4e909d6 0xc00980110492 0x13a400088e90096 0x2626e84eb09c6)) (q (w 0x32c085805f0031 0x2be40518c9b0066 0x10ea008c4dd09d6 0x4e0018c9b062e) (w 0x137400484eb15f2 0xe8405140118022 0xc2758011023e 0x337409a401189ba))) (q (q (w 0x6e27584dd0006 0x28c02f80330031 0xc66e80131936 0x6627584dd0012) (w 0x6401e803301dd 0x4c00780e30196 0x337464d80a309c6 0x2427584dd0006)) (q (w 0xd9a007c01b0022 0xfc1e78035019a 0x3fc024801d02be 0x34005805b00fe) (w 0x28c64d801b001e 0xc00484eb19ba 0xcc00e400b89ba 0x28c64d805b00fe))))) (q (q (q (w 0xc2758c9b0492 0x13740018cdd09ba 0x4c0198016801b 0x93464d80a3001a) (w 0x3627584dd0012 0x1bc01284410081 0x28c17e8003063e 0x13a40008009049a)) (q (w 0x6c26e84eb09c6 0x1b3c005800d0566 0x12bc29b40038d06 0x8c3c08003008e) (w 0x13e417e8601005e 0x24000800b049a 0x13a427584e309ba 0xc16c83888007))) (q (q (w 0x1374275824d001a 0xc6c02287c28007 0x108c1d18af905fa 0x138c00080510082) (w 0x13a427584dd051a 0x2e00180090316 0x177453389a90ca1 0xafc0038b170086)) (q (w 0x1400587bd003e 0x5407380510082 0x24001828d0746 0x13ac27184dd0002) (w 0x2909d2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h31 h43 h55 h61 h84 h86 h95 h111 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3965,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1070 u81 81) u86 86),Z2031,(R u63 Z3019 63)⟩,⟨⟨Z330,Z4059,Z330,Z330⟩,(R u18 Z1290 18),Z2261,Z3337⟩,⟨⟨Z595,Z4138,Z595,Z595⟩,Z1502,(R u111 Z2466 111),Z3668⟩,⟨(R u16 Z779 16),Z1796,(R (R Z2752 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3983,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2086 u43 43),Z3093⟩,⟨⟨(R Z401 u80 80),Z4076,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1364 u31 31),(R (R Z2300 u47 47) u61 61),Z3495⟩,⟨⟨Z628,Z4162,Z628,Z628⟩,Z1542,Z2596,Z3756⟩,⟨(R u16 Z797 16),Z1852,(R (R Z2804 u86 86) u114 114),Z3900⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4023 u43 43),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1202,(R u98 Z2152 98),(R Z3199 u61 61)⟩,⟨⟨(R u65 Z447 65),Z4100,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1407,Z2365,Z3553⟩,⟨Z658,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2646 u119 119) u123 123),Z3799⟩,⟨(R u84 Z952 84),(R u34 Z1911 34),Z2920,Z3923⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4040,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1239,(R Z2220 u123 123),(R u63 Z3269 63)⟩,⟨⟨Z541,(R Z4120 u43 43),Z541,Z541⟩,Z1453,(R u127 (R u111 Z2418 111) 127),Z3603⟩,⟨(R Z719 u80 80),(R u98 Z1735 98),(R u84 Z2691 84),Z3831⟩,⟨(R u84 Z1021 84),(R (R Z1979 u47 47) u55 55),Z2968,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3969,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1081 18),Z2052,(R u63 Z3031 63)⟩,⟨⟨Z336,Z4063,Z336,Z336⟩,(R u18 Z1306 18),Z2267,Z3427⟩,⟨⟨Z611,Z4145,Z611,Z611⟩,Z1508,Z2511,Z3684⟩,⟨(R u16 Z783 16),(R u34 Z1802 34),Z2761,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3997,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1177 u95 95) u119 119),Z2102,Z3112⟩,⟨⟨(R Z405 u80 80),(R Z4081 u43 43),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1381,Z2329,Z3524⟩,⟨⟨Z633,Z4166,Z633,Z633⟩,Z1606,Z2604,Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,Z2872,Z3906⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4028,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u84 Z1214 84),(R u98 Z2160 98),Z3221⟩,⟨⟨Z455,Z4105,Z455,Z455⟩,Z1426,Z2370,Z3575⟩,⟨Z670,(R u34 (R u1 Z1668 1) 34),Z2655,Z3806⟩,⟨Z962,(R u98 Z1936 98),(R Z2938 u61 61),Z3928⟩⟩,⟨⟨⟨Z307,Z4045,Z307,Z307⟩,Z1254,Z2239,(R u63 Z3273 63)⟩,⟨⟨Z546,Z4124,Z546,Z546⟩,(R (R Z1470 u31 31) u61 61),(R u127 (R u111 Z2425 111) 127),Z3617⟩,⟨(R Z723 u80 80),Z1746,Z2700,Z3837⟩,⟨Z1032,Z1988,Z2978,(R Z3950 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3973,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u18 Z1094 18),Z2056,Z3074⟩,⟨⟨Z350,Z4067,Z350,Z350⟩,Z1345,Z2271,Z3463⟩,⟨⟨Z615,Z4154,Z615,Z615⟩,Z1515,(R (R Z2537 u81 81) u114 114),Z3703⟩,⟨(R u16 Z787 16),(R u98 Z1827 98),Z2776,Z3882⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4011,(R u84 Z175 84),(R u84 Z175 84)⟩,Z1182,Z2117,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4085,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1393 u95 95) u123 123),Z2333,Z3539⟩,⟨Z639,(R u16 Z1622 16),(R Z2619 u55 55),Z3784⟩,⟨Z935,Z1886,(R Z2884 u55 55),Z3913⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1218,(R u111 Z2197 111),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4111,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1430,Z2376,Z3585⟩,⟨Z704,(R u98 (R u65 Z1694 65) 98),(R Z2673 u20 20),Z3816⟩,⟨(R u84 (R u82 Z999 82) 84),(R u98 Z1943 98),Z2958,Z3934⟩⟩,⟨⟨⟨Z314,Z4049,Z314,Z314⟩,Z1274,Z2243,Z3319⟩,⟨⟨Z554,Z4129,Z554,Z554⟩,Z1479,Z2435,Z3633⟩,⟨(R u16 Z729 16),Z1778,(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨Z1043,Z2014,Z2992,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3978,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1135,Z2060,Z3085⟩,⟨⟨Z380,Z4071,Z380,Z380⟩,Z1356,Z2285,Z3488⟩,⟨⟨Z621,Z4158,Z621,Z621⟩,Z1526,(R u34 (R u18 Z2557 18) 34),Z3735⟩,⟨(R u16 Z793 16),(R u98 Z1837 98),Z2782,Z3886⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4019,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1190,(R u34 Z2131 34),Z3177⟩,⟨⟨(R u65 Z437 65),Z4094,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1398,Z2343,Z3546⟩,⟨Z650,(R (R Z1653 u80 80) u95 95),(R (R Z2641 u119 119) u123 123),Z3791⟩,⟨(R u84 Z948 84),Z1900,(R (R Z2909 u119 119) u128 128),Z3917⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1228,(R u111 Z2207 111),(R u63 Z3265 63)⟩,⟨⟨Z524,(R Z4115 u43 43),Z524,Z524⟩,(R u84 Z1440 84),Z2380,Z3594⟩,⟨Z715,(R u34 (R Z1729 u2 2) 34),Z2681,Z3827⟩,⟨(R u84 (R u82 Z1009 82) 84),Z1955,(R Z2963 u125 125),Z3938⟩⟩,⟨⟨⟨Z319,(R Z4054 u43 43),Z319,Z319⟩,(R (R Z1283 u81 81) u90 90),Z2256,Z3327⟩,⟨⟨Z559,Z4133,Z559,Z559⟩,(R (R Z1497 u95 95) u125 125),(R u16 Z2453 16),Z3641⟩,⟨(R u111 Z765 111),Z1789,(R (R Z2747 u119 119) u125 125),Z3861⟩,⟨Z1063,Z2020,(R (R Z3013 u90 90) u114 114),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3966,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1072 u81 81) u86 86),Z2040,(R u63 Z3023 63)⟩,⟨⟨Z331,Z4060,Z331,Z331⟩,(R u18 Z1293 18),Z2262,Z3339⟩,⟨⟨Z600,Z4139,Z600,Z600⟩,Z1503,(R (R Z2487 u80 80) u128 128),Z3670⟩,⟨(R u16 Z780 16),Z1799,Z2753,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3985,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2088 u43 43),Z3094⟩,⟨⟨Z402,Z4077,Z402,Z402⟩,(R Z1366 u31 31),(R (R Z2302 u47 47) u61 61),Z3496⟩,⟨⟨Z630,Z4163,Z630,Z630⟩,(R (R Z1547 u86 86) u90 90),Z2597,Z3758⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,(R (R Z2805 u86 86) u114 114),Z3901⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4024,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1203 u20 20),(R u98 Z2154 98),(R Z3200 u61 61)⟩,⟨⟨(R u65 Z449 65),Z4102,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1413,Z2367,Z3560⟩,⟨Z666,(R (R Z1658 u80 80) u128 128),Z2647,Z3800⟩,⟨(R u84 Z953 84),(R u34 Z1916 34),(R Z2933 u61 61),Z3924⟩⟩,⟨⟨⟨Z300,Z4041,Z300,Z300⟩,Z1247,Z2223,(R u63 Z3270 63)⟩,⟨⟨Z542,(R Z4121 u43 43),Z542,Z542⟩,Z1455,(R u127 (R u111 Z2420 111) 127),Z3613⟩,⟨(R Z720 u80 80),(R u98 Z1736 98),(R u84 Z2692 84),Z3832⟩,⟨Z1023,(R (R Z1982 u47 47) u55 55),Z2969,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3970 u43 43),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),Z2053,(R u63 Z3036 63)⟩,⟨⟨Z340,Z4064,Z340,Z340⟩,Z1341,Z2268,Z3428⟩,⟨⟨(R Z612 u80 80),Z4147,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1509,Z2512,Z3686⟩,⟨(R u16 Z784 16),(R u34 Z1811 34),Z2762,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3999,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1179 u95 95) u119 119),Z2106,Z3113⟩,⟨⟨Z406,(R Z4082 u43 43),Z406,Z406⟩,(R (R Z1389 u95 95) u123 123),Z2330,Z3525⟩,⟨⟨Z634,Z4167,Z634,Z634⟩,Z1617,Z2608,Z3765⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z1874,(R Z2880 u55 55),(R Z3907 u43 43)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4029,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u84 Z1215 84),(R u98 Z2161 98),Z3222⟩,⟨⟨Z486,Z4108,Z486,Z486⟩,Z1427,Z2371,Z3577⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2664,Z3808⟩,⟨Z963,(R u98 Z1937 98),Z2946,(R Z3929 u43 43)⟩⟩,⟨⟨⟨Z308,Z4046,Z308,Z308⟩,Z1259,Z2240,(R u63 Z3274 63)⟩,⟨⟨Z547,Z4125,Z547,Z547⟩,(R (R Z1471 u31 31) u61 61),(R u127 (R u111 Z2427 111) 127),Z3619⟩,⟨Z724,Z1752,Z2710,Z3847⟩,⟨Z1037,(R Z2007 u119 119),Z2989,Z3951⟩⟩⟩,⟨⟨⟨⟨Z88,Z3975,Z88,Z88⟩,Z1129,Z2057,Z3075⟩,⟨⟨Z351,(R Z4068 u43 43),Z351,Z351⟩,Z1349,Z2275,Z3464⟩,⟨⟨(R Z616 u80 80),Z4155,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1516,(R (R Z2538 u81 81) u114 114),Z3704⟩,⟨(R u16 Z789 16),(R u98 Z1828 98),Z2778,Z3883⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4013,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1184,(R u34 Z2119 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4086,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1394,Z2335,Z3540⟩,⟨Z645,(R u16 Z1623 16),(R Z2620 u55 55),Z3786⟩,⟨Z936,Z1888,Z2901,Z3914⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4033,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u84 Z1225 84),Z2198,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,(R u84 Z1437 84),Z2377,Z3589⟩,⟨Z705,(R u98 (R u65 Z1695 65) 98),Z2678,Z3817⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),Z3935⟩⟩,⟨⟨⟨Z316,Z4050,Z316,Z316⟩,Z1277,Z2252,Z3321⟩,⟨⟨Z555,Z4130,Z555,Z555⟩,Z1490,Z2446,Z3635⟩,⟨Z735,Z1780,(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨Z1044,Z2016,Z2994,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3979,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1141,Z2064,Z3086⟩,⟨⟨Z386,Z4073,Z386,Z386⟩,Z1357,Z2294,Z3489⟩,⟨⟨Z622,Z4159,Z622,Z622⟩,Z1529,(R u34 (R u18 Z2560 18) 34),Z3738⟩,⟨(R u16 Z794 16),(R u98 Z1839 98),Z2787,Z3895⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4020,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1191,(R u98 Z2145 98),Z3188⟩,⟨⟨(R u65 Z440 65),Z4095,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1400,Z2345,Z3547⟩,⟨Z652,(R (R Z1654 u95 95) u128 128),(R (R Z2642 u119 119) u123 123),Z3792⟩,⟨(R u84 Z949 84),Z1905,(R (R Z2910 u119 119) u128 128),Z3918⟩⟩,⟨⟨⟨Z275,Z4037,Z275,Z275⟩,(R Z1232 u86 86),(R u111 Z2209 111),(R u63 Z3266 63)⟩,⟨⟨Z529,(R Z4116 u43 43),Z529,Z529⟩,(R Z1443 u90 90),(R u127 (R u111 Z2411 111) 127),Z3595⟩,⟨Z716,(R u98 Z1730 98),(R u84 Z2682 84),Z3828⟩,⟨(R u84 (R u82 Z1010 82) 84),Z1958,(R (R Z2964 u123 123) u125 125),Z3939⟩⟩,⟨⟨⟨Z320,Z4055,Z320,Z320⟩,(R (R Z1285 u81 81) u90 90),Z2257,Z3328⟩,⟨⟨Z560,Z4135,Z560,Z560⟩,(R (R Z1499 u95 95) u125 125),(R Z2456 u47 47),Z3644⟩,⟨(R u111 Z768 111),Z1792,(R (R Z2748 u119 119) u125 125),Z3863⟩,⟨Z1064,Z2021,(R (R Z3015 u90 90) u114 114),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3967,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1074 u81 81) u86 86),Z2047,(R u63 Z3025 63)⟩,⟨⟨Z332,Z4061,Z332,Z332⟩,(R u18 Z1299 18),Z2265,Z3341⟩,⟨⟨Z606,Z4140,Z606,Z606⟩,Z1504,Z2488,Z3680⟩,⟨(R u16 Z781 16),(R u34 Z1800 34),Z2755,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3987,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1156,Z2093,Z3096⟩,⟨⟨(R Z403 u80 80),Z4078,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1367 u31 31),(R u111 Z2303 111),Z3500⟩,⟨⟨Z631,Z4164,Z631,Z631⟩,(R (R Z1548 u86 86) u90 90),Z2598,Z3759⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,Z2859,Z3902⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4025,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1208 u20 20),(R u98 Z2157 98),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z450 65),(R Z4103 u43 43),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1420 u20 20),Z2368,Z3572⟩,⟨Z667,(R u34 (R u1 Z1663 1) 34),Z2652,Z3801⟩,⟨Z960,(R u34 Z1922 34),(R Z2934 u61 61),Z3925⟩⟩,⟨⟨⟨Z303,Z4042,Z303,Z303⟩,Z1248,Z2235,(R u63 Z3271 63)⟩,⟨⟨Z543,(R Z4122 u43 43),Z543,Z543⟩,Z1464,(R u127 (R u111 Z2422 111) 127),Z3614⟩,⟨(R Z721 u80 80),(R u98 Z1739 98),(R u84 Z2693 84),Z3833⟩,⟨Z1025,(R (R Z1983 u47 47) u55 55),Z2972,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3971,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1087 18),Z2054,Z3071⟩,⟨⟨Z347,Z4065,Z347,Z347⟩,Z1343,Z2269,Z3445⟩,⟨⟨(R Z613 u80 80),Z4149,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1510,Z2513,Z3688⟩,⟨(R u16 Z785 16),(R u34 Z1813 34),Z2767,Z3880⟩⟩,⟨⟨⟨Z139,Z4007,Z139,Z139⟩,(R (R Z1180 u95 95) u119 119),Z2109,Z3117⟩,⟨⟨(R u1 Z417 1),Z4083,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1390 u95 95) u123 123),Z2331,Z3536⟩,⟨Z637,(R u16 Z1618 16),(R Z2615 u55 55),Z3773⟩,⟨Z917,Z1877,(R Z2881 u55 55),Z3908⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1216,(R u98 Z2163 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z498,Z4109,Z498,Z498⟩,(R u84 Z1428 84),Z2374,Z3578⟩,⟨Z702,(R u98 (R u65 Z1689 65) 98),(R Z2670 u20 20),Z3809⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z1938 98),Z2947,Z3930⟩⟩,⟨⟨⟨Z309,Z4047,Z309,Z309⟩,Z1260,Z2241,Z3317⟩,⟨⟨Z548,Z4127,Z548,Z548⟩,(R (R Z1473 u31 31) u61 61),(R u127 (R u111 Z2428 111) 127),Z3620⟩,⟨(R u16 Z725 16),Z1765,(R (R Z2721 u55 55) u61 61),Z3848⟩,⟨Z1038,Z2011,Z2990,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3976,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1130,Z2058,Z3079⟩,⟨⟨Z352,Z4069,Z352,Z352⟩,Z1350,Z2276,Z3465⟩,⟨⟨(R Z617 u80 80),Z4156,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1519,(R (R Z2539 u81 81) u114 114),Z3706⟩,⟨(R u16 Z790 16),(R u98 Z1829 98),Z2779,Z3884⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,Z1185,(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4092,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1395,Z2337,Z3542⟩,⟨Z646,(R u16 Z1625 16),Z2624,Z3787⟩,⟨(R Z938 u20 20),Z1892,(R (R Z2906 u119 119) u128 128),Z3915⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4034,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u84 Z1226 84),(R u111 Z2201 111),(R u63 Z3233 63)⟩,⟨⟨Z515,Z4113,Z515,Z515⟩,(R u84 Z1438 84),Z2378,Z3591⟩,⟨Z706,(R u34 Z1719 34),Z2679,Z3823⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125),Z3936⟩⟩,⟨⟨⟨Z317,Z4052,Z317,Z317⟩,Z1280,Z2253,Z3323⟩,⟨⟨Z557,Z4131,Z557,Z557⟩,(R (R Z1495 u95 95) u125 125),(R u16 Z2448 16),Z3637⟩,⟨(R (R Z750 u31 31) u47 47),Z1781,Z2733,Z3859⟩,⟨Z1046,Z2017,Z2997,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3980,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1151 u31 31) u55 55),Z2070,Z3087⟩,⟨⟨Z392,Z4074,Z392,Z392⟩,Z1361,(R (R Z2297 u47 47) u61 61),Z3491⟩,⟨⟨Z624,Z4160,Z624,Z624⟩,Z1530,(R u34 (R u18 Z2561 18) 34),Z3739⟩,⟨(R u16 Z795 16),(R u98 Z1840 98),Z2793,Z3896⟩⟩,⟨⟨⟨Z194,Z4021,Z194,Z194⟩,Z1192,(R u98 Z2148 98),Z3194⟩,⟨⟨(R u65 Z443 65),Z4096,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1401,Z2361,Z3550⟩,⟨Z654,(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2643 u119 119),Z3793⟩,⟨(R u84 Z950 84),(R u34 Z1906 34),(R Z2911 u128 128),Z3919⟩⟩,⟨⟨⟨Z282,Z4038,Z282,Z282⟩,Z1235,Z2211,(R u63 Z3267 63)⟩,⟨⟨(R Z534 u43 43),(R Z4118 u43 43),(R Z534 u43 43),(R Z534 u43 43)⟩,Z1447,(R u127 (R u111 Z2414 111) 127),Z3596⟩,⟨Z717,(R u98 Z1731 98),(R u84 Z2683 84),Z3829⟩,⟨(R u84 (R u82 Z1011 82) 84),Z1959,Z2965,Z3940⟩⟩,⟨⟨⟨Z328,Z4056,Z328,Z328⟩,(R (R Z1286 u81 81) u90 90),Z2258,Z3333⟩,⟨⟨Z564,Z4136,Z564,Z564⟩,Z1500,(R u111 Z2462 111),Z3649⟩,⟨(R (R Z771 u80 80) u95 95),Z1794,(R (R Z2750 u119 119) u125 125),Z3866⟩,⟨Z1065,Z2025,(R (R Z3016 u90 90) u114 114),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3968,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),Z2051,(R u63 Z3029 63)⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,(R u18 Z1303 18),Z2266,Z3422⟩,⟨⟨Z607,Z4143,Z607,Z607⟩,Z1507,Z2499,Z3682⟩,⟨(R u16 Z782 16),(R u34 Z1801 34),Z2757,Z3877⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3995 u43 43),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1176 u95 95),Z2096,Z3111⟩,⟨⟨(R Z404 u80 80),Z4080,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1370,(R u111 Z2313 111),Z3521⟩,⟨⟨Z632,Z4165,Z632,Z632⟩,(R (R Z1552 u86 86) u90 90),Z2602,Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),Z1867,Z2870,Z3903⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4026,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u84 Z1213 84),(R u98 Z2158 98),Z3220⟩,⟨⟨(R u65 Z452 65),Z4104,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u84 Z1425 84),Z2369,Z3574⟩,⟨Z668,(R u34 (R u1 Z1666 1) 34),Z2653,Z3803⟩,⟨Z961,(R u98 Z1932 98),(R Z2935 u61 61),Z3927⟩⟩,⟨⟨⟨Z304,Z4044,Z304,Z304⟩,Z1251,Z2236,(R u63 Z3272 63)⟩,⟨⟨Z544,(R Z4123 u43 43),Z544,Z544⟩,(R (R Z1469 u31 31) u61 61),(R u127 (R u111 Z2424 111) 127),Z3615⟩,⟨Z722,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2694 u114 114),Z3835⟩,⟨Z1027,(R (R Z1984 u47 47) u55 55),Z2977,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1089 18),Z2055,Z3073⟩,⟨⟨Z348,Z4066,Z348,Z348⟩,Z1344,Z2270,Z3462⟩,⟨⟨(R Z614 u80 80),Z4153,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1513,Z2525,Z3697⟩,⟨(R u16 Z786 16),(R u98 Z1826 98),Z2768,Z3881⟩⟩,⟨⟨⟨Z172,Z4009,Z172,Z172⟩,(R (R Z1181 u95 95) u119 119),Z2112,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4084,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1392 u95 95) u123 123),Z2332,Z3538⟩,⟨Z638,(R u16 Z1620 16),(R Z2616 u55 55),Z3774⟩,⟨Z934,Z1881,(R Z2883 u55 55),Z3909⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4031,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1217,Z2166,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4110,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,(R u84 Z1429 84),Z2375,Z3579⟩,⟨Z703,(R u98 (R u65 Z1692 65) 98),(R Z2671 u20 20),Z3813⟩,⟨(R u84 (R u82 Z998 82) 84),(R u98 Z1942 98),Z2948,Z3931⟩⟩,⟨⟨⟨Z310,Z4048,Z310,Z310⟩,Z1273,Z2242,Z3318⟩,⟨⟨Z550,Z4128,Z550,Z550⟩,Z1478,(R u111 Z2430 111),Z3632⟩,⟨(R u16 Z726 16),(R Z1770 u43 43),(R (R Z2722 u55 55) u61 61),Z3849⟩,⟨Z1039,Z2013,Z2991,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3977,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1132,Z2059,Z3080⟩,⟨⟨(R u16 Z361 16),Z4070,(R u16 Z361 16),(R u16 Z361 16)⟩,Z1355,Z2281,Z3467⟩,⟨⟨Z618,Z4157,Z618,Z618⟩,Z1525,(R u34 (R u18 Z2551 18) 34),Z3733⟩,⟨(R u16 Z792 16),(R u98 Z1836 98),Z2781,Z3885⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4018,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1186,(R u34 Z2125 34),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4093,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1397,Z2339,Z3543⟩,⟨Z647,(R Z1628 u31 31),Z2630,Z3789⟩,⟨(R Z941 u20 20),Z1898,(R (R Z2907 u119 119) u128 128),Z3916⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4035,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u84 Z1227 84),(R u111 Z2203 111),(R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u61 61) 63)⟩,⟨⟨Z518,(R Z4114 u43 43),Z518,Z518⟩,Z1439,Z2379,Z3593⟩,⟨Z707,(R u34 Z1720 34),(R u84 Z2680 84),Z3826⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125),Z3937⟩⟩,⟨⟨⟨Z318,Z4053,Z318,Z318⟩,(R (R Z1282 u81 81) u90 90),Z2255,Z3325⟩,⟨⟨Z558,Z4132,Z558,Z558⟩,(R (R Z1496 u95 95) u125 125),(R u16 Z2450 16),Z3639⟩,⟨(R u111 Z763 111),Z1782,Z2736,Z3860⟩,⟨Z1048,Z2019,Z3003,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3981,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1153 u31 31) u55 55),Z2083,Z3092⟩,⟨⟨(R Z400 u80 80),Z4075,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1363 u31 31),(R (R Z2299 u47 47) u61 61),Z3493⟩,⟨⟨Z626,Z4161,Z626,Z626⟩,Z1536,Z2594,Z3741⟩,⟨(R u16 Z796 16),Z1850,(R (R Z2802 u86 86) u114 114),Z3897⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4022,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1197,(R u98 Z2151 98),(R Z3198 u61 61)⟩,⟨⟨(R u65 Z446 65),Z4098,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1404,Z2363,Z3551⟩,⟨Z656,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2645 u119 119) u123 123),Z3794⟩,⟨(R u84 Z951 84),(R u34 Z1910 34),Z2912,Z3922⟩⟩,⟨⟨⟨Z288,(R Z4039 u43 43),Z288,Z288⟩,Z1236,(R u111 Z2214 111),(R u63 Z3268 63)⟩,⟨⟨Z539,(R Z4119 u43 43),Z539,Z539⟩,Z1452,(R u127 (R u111 Z2416 111) 127),Z3602⟩,⟨(R Z718 u80 80),(R u98 Z1732 98),Z2690,Z3830⟩,⟨(R u84 (R u82 Z1012 82) 84),Z1962,Z2966,Z3943⟩⟩,⟨⟨⟨Z329,Z4057,Z329,Z329⟩,(R Z1287 u81 81),Z2259,Z3335⟩,⟨⟨Z565,Z4137,Z565,Z565⟩,Z1501,(R u111 Z2463 111),Z3651⟩,⟨(R u16 Z778 16),Z1795,(R Z2751 u125 125),Z3868⟩,⟨Z1069,Z2028,(R (R Z3017 u90 90) u114 114),Z3964⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
