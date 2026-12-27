import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119857371365406) (lf 155655) (lf 155655)) (lf 96768768655502) (lf 63228026216531) (lf 7852679253)) (node (node (lf 12013707411) (lf 133057014022256) (lf 12013707411) (lf 12013707411)) (lf 101167352135846) (lf 66526963769369) (lf 3359007)) (node (lf 14832378013) (lf 3825606689) (lf 6376087639) (lf 3457359)) (node (lf 7046897705) (lf 129207314784459) (lf 1117020816129196200) (lf 3449251))) (node (node (node (lf 13355786375) (lf 119858981978166) (lf 13355786375) (lf 13355786375)) (lf 63225610018867) (lf 981902380739747986) (lf 1693419988130267192)) (node (lf 47832447000599) (lf 101717107974297) (lf 136903761928345) (lf 3162411)) (node (lf 2214846493) (lf 56630687883271) (lf 15101305041) (lf 3490139)) (node (lf 58827831894059) (lf 7315628109) (lf 1062978719843958954) (lf 3506559))) (node (node (node (lf 13624270987) (lf 119860592590926) (lf 13624270987) (lf 13624270987)) (lf 837769598330101906) (lf 14295916693) (lf 208914994790460)) (node (lf 972865490711117960) (lf 103366643826858) (lf 120960977617098) (lf 3424567)) (node (lf 160532187676712) (lf 1646665) (lf 57731273482279) (lf 3424615)) (node (lf 4094009387) (lf 114912858300615) (lf 62129722695729) (lf 2031736))) (node (node (node (lf 96217938911371) (lf 128657491050586) (lf 96217938911371) (lf 96217938911371)) (lf 12685090997) (lf 118761685926086) (lf 3350935)) (node (lf 14698143883) (lf 103915929829532) (lf 123709890978005) (lf 3547567)) (node (lf 127005338443943) (lf 14564270217) (lf 62129454243881) (lf 3375473)) (node (lf 8707709976289488486540) (lf 62128917192777) (lf 64329148424243) (lf 100066027552796)))) (node (node (node (node (lf 1204363) (lf 131951999451166) (lf 1204363) (lf 1204363)) (lf 62125695688749) (lf 12470404365078758055954) (lf 13724918087124272185396)) (node (lf 10182981059645284720658) (lf 3825655861) (lf 123709622509781) (lf 3490079)) (node (lf 14832607389) (lf 1441185969377509408) (lf 6376054815) (lf 3162451)) (node (lf 15637749927) (lf 129206509461643) (lf 59930564976683) (lf 3187075))) (node (node (node (lf 891803995215036551) (lf 131953610063926) (lf 891803995215036551) (lf 891803995215036551)) (lf 63225878437907) (lf 1744981) (lf 16712114393)) (node (lf 30238650327047) (lf 136901614297241) (lf 52233044189267) (lf 3359023)) (node (lf 6509830175) (lf 127007486189767) (lf 15101206689) (lf 3318163)) (node (lf 10994736881380184383498) (lf 14832771277) (lf 7315742797) (lf 1294366))) (node (node (node (lf 112711552966797) (lf 131955220676686) (lf 112711552966797) (lf 112711552966797)) (lf 3825639475) (lf 1761367) (lf 25636356158)) (node (lf 10671595667) (lf 4094124061) (lf 6510321755) (lf 3326265)) (node (lf 12081004712) (lf 5973352521) (lf 1612345298024710182) (lf 3211625)) (node (lf 3288702989) (lf 114363102478534) (lf 1657386792527921200) (lf 100065759117336))) (node (node (node (lf 113810124955783) (lf 126458870415456) (lf 113810124955783) (lf 113810124955783)) (lf 9002857885867424759956) (lf 53332287348821) (lf 3547567)) (node (lf 837756402579685514) (lf 516127) (lf 121510733389981) (lf 3260741)) (node (lf 127005875364007) (lf 50033081294923) (lf 66528037642281) (lf 3482023)) (node (lf 26941189316623) (lf 132505178595533) (lf 1666395641519685682) (lf 119857237147676)))) (node (node (node (node (lf 1543626759) (lf 102266258800686) (lf 1543626759) (lf 1543626759)) (lf 7583703085) (lf 133605092925651) (lf 134706416484532)) (node (lf 117108525703317) (lf 66524279136297) (lf 136904298930391) (lf 3195173)) (node (lf 10551960982613844549654) (lf 1745101) (lf 53332555800609) (lf 3424599)) (node (lf 12416524425) (lf 1053962173263995018) (lf 1630362445917274154) (lf 3416479))) (node (node (node (lf 1138699) (lf 119859250413626) (lf 1138699) (lf 1138699)) (lf 102816619602099) (lf 7852466261) (lf 16712016057)) (node (lf 84023517546404981246148614) (lf 1531963) (lf 12765570287955625001034) (lf 3522863)) (node (lf 6509830169) (lf 127007083520135) (lf 194620672491619) (lf 3490145)) (node (lf 102816082649227) (lf 8707854109071898132620) (lf 13429734148749316948012) (lf 1687630))) (node (node (node (lf 43432789794827) (lf 123159664394326) (lf 43432789794827) (lf 43432789794827)) (lf 3825639445) (lf 47834326425623) (lf 16644964576)) (node (lf 12550643859) (lf 4094124061) (lf 6241869853) (lf 3522875)) (node (lf 56628540153895) (lf 14027399367) (lf 127558852821158) (lf 3359083)) (node (lf 12684992683) (lf 113813011087502) (lf 16175177905) (lf 119856968712216))) (node (node (node (lf 927828394254614662) (lf 136354475212896) (lf 927828394254614662) (lf 927828394254614662)) (lf 31339772698647) (lf 53332287348761) (lf 3178773)) (node (lf 981886983818330250) (lf 4228309039) (lf 1008927827197329564) (lf 3211591)) (node (lf 1035923583082487942) (lf 58829174300683) (lf 136905372803303) (lf 3424627)) (node (lf 11142112670088899641358) (lf 1080978823360118984) (lf 134156727894226) (lf 131951865233436)))) (node (node (node (node (lf 4764917767) (lf 136351119769646) (lf 4764917767) (lf 4764917767)) (lf 132503030849705) (lf 133605361377491) (lf 66528306077753)) (node (lf 30238247673875) (lf 3825541145) (lf 136903762043033) (lf 3326245)) (node (lf 10805829775) (lf 56630687899719) (lf 12986944728738600452128) (lf 3342681)) (node (lf 32438747504683) (lf 7315497035) (lf 129758144512202) (lf 3383707))) (node (node (node (lf 5033517067) (lf 131953878499386) (lf 5033517067) (lf 5033517067)) (lf 102816619585683) (lf 7852433429) (lf 7852630109)) (node (lf 84628054252200188107210760) (lf 1414164371881812010) (lf 121510733439179) (lf 3309875)) (node (lf 123705863954585) (lf 127008023044231) (lf 15705358563) (lf 3309923)) (node (lf 837765199746654346) (lf 12322848423588720623686) (lf 132507057627309) (lf 1884262))) (node (node (node (lf 43433863536647) (lf 133055269191766) (lf 43433863536647) (lf 43433863536647)) (lf 12416622771) (lf 12617996332616565440534) (lf 3227907)) (node (lf 14698373277) (lf 499757) (lf 53332555702301) (lf 3440961)) (node (lf 10846928735012546469894) (lf 14564335817) (lf 127008761233574) (lf 3506539)) (node (lf 15906250925) (lf 53331750412361) (lf 132506789224625) (lf 131951596797976))) (node (node (node (lf 3422740499) (lf 136354877866086) (lf 3422740499) (lf 3422740499)) (lf 11437260579116744491030) (lf 53332287332377) (lf 3522841)) (node (lf 10478020867438799912972) (lf 4228358193) (lf 6510338139) (lf 3293515)) (node (lf 3825541159) (lf 12175328519691929477130) (lf 136904835915945) (lf 3252619)) (node (lf 96218744414351) (lf 1728595) (lf 2007157) (lf 100066161770526))))) (node (node (node (node (node (lf 141838208024582) (lf 123155906297886) (lf 141838208024582) (lf 141838208024582)) (lf 96218677297294) (lf 50033618214931) (lf 7852679221)) (node (node (lf 1466515) (lf 136355548954736) (lf 1466515) (lf 1466515)) (lf 12349530278) (lf 66526426767385) (lf 3408159)) (node (lf 12684861589) (lf 1441185969646010416) (lf 6376087631) (lf 3490127)) (node (lf 11879653543) (lf 120410282221707) (lf 1117024664621220008) (lf 3473785))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 32439284424723) (lf 1089988771796639890) (lf 1693419988130136120)) (node (lf 30238650327059) (lf 136901614297269) (lf 9150593986187843240136) (lf 3244331)) (node (lf 53328528793629) (lf 12027664488512367419398) (lf 15101304993) (lf 3539291)) (node (lf 58827026554891) (lf 14027432139) (lf 129207784521898) (lf 3539327))) (node (node (node (lf 1400971) (lf 123159127523406) (lf 1400971) (lf 1400971)) (lf 1089971177462849682) (lf 14832836821) (lf 208914994659388)) (node (lf 972878685320454292) (lf 1548349) (lf 1810525) (lf 3506487)) (node (lf 1417385) (lf 5436416071) (lf 1612345848116297798) (lf 3457383)) (node (lf 3020251149) (lf 114912858300559) (lf 62129722499121) (lf 85772107743256))) (node (node (node (lf 113810124955787) (lf 131956025983066) (lf 113810124955787) (lf 113810124955787)) (lf 12416622741) (lf 14497276102) (lf 3449251)) (node (lf 14698373279) (lf 516155) (lf 123709890977997) (lf 3178821)) (node (lf 100616656707719) (lf 15638012041) (lf 66527500755017) (lf 3408241)) (node (lf 1433647) (lf 12396644407632502292552) (lf 63228563054643) (lf 102265050841116)))) (node (node (node (node (lf 9799024774) (lf 133051511095326) (lf 9799024774) (lf 9799024774)) (lf 3288719401) (lf 12470512451469814947858) (lf 136905641320661)) (node (lf 10182981059645553156114) (lf 3825655849) (lf 136903762043093) (lf 3522847)) (node (lf 8117414157133615890572) (lf 178126521466952) (lf 6375989279) (lf 3293523)) (node (lf 12416589993) (lf 129207314768011) (lf 58830516477995) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 136351656640566) (lf 92919001325703) (lf 92919001325703)) (lf 11289668611578937106450) (lf 5973385299) (lf 16712114361)) (node (lf 47830836371463) (lf 136901614280857) (lf 52233044189259) (lf 3408175)) (node (lf 2214830105) (lf 113812943986823) (lf 1013430876934635680) (lf 3375457)) (node (lf 102816082665643) (lf 15906513101) (lf 7315742765) (lf 1425454))) (node (node (node (lf 94568470126730) (lf 133054732320846) (lf 94568470126730) (lf 94568470126730)) (lf 4094074931) (lf 48934106587207) (lf 2040049)) (node (lf 10671595659) (lf 499771) (lf 53332555816989) (lf 3359035)) (node (lf 1368103) (lf 7047094345) (lf 128108608413863) (lf 3228009)) (node (lf 7315267629) (lf 936862535504150670) (lf 1657386792527724592) (lf 102264782405656))) (node (node (node (lf 113811198697607) (lf 128657893703776) (lf 113811198697607) (lf 113811198697607)) (lf 1499191) (lf 66526426882133) (lf 3383707)) (node (lf 981871590655541386) (lf 4228341815) (lf 123709890928797) (lf 3293509)) (node (lf 127005338427527) (lf 58829979623499) (lf 13282160193960348811304) (lf 3506545)) (node (lf 25841409253391) (lf 123709085573321) (lf 1666395090623021106) (lf 123155772080156)))) (node (node (node (node (lf 2617368583) (lf 113261375242286) (lf 2617368583) (lf 2617368583)) (lf 7583703081) (lf 118211795902611) (lf 136355885252788)) (node (lf 117110136316053) (lf 66524279136281) (lf 123709622509721) (lf 3227941)) (node (lf 10551960982613844549646) (lf 14228750536) (lf 53332555735073) (lf 3490135)) (node (lf 15637881001) (lf 1679437) (lf 1630361895557480490) (lf 3441021))) (node (node (node (lf 1006739467) (lf 123157785346106) (lf 1006739467) (lf 1006739467)) (lf 133602945179827) (lf 5973385237) (lf 16711884985)) (node (lf 1253401) (lf 33539064487979) (lf 1558297154291458130) (lf 3211569)) (node (lf 10625756950164884652056) (lf 127008023109831) (lf 194621209362531) (lf 3514795)) (node (lf 129205167055019) (lf 1695823) (lf 132507057873101) (lf 1753174))) (node (node (node (lf 43433863536651) (lf 126458199326806) (lf 43433863536651) (lf 43433863536651)) (lf 7852204085) (lf 12617996333166656897094) (lf 3162371)) (node (lf 14698127507) (lf 4094074909) (lf 6510321749) (lf 3350935)) (node (lf 30239724199943) (lf 14564270279) (lf 1044962122311188646) (lf 3391851)) (node (lf 11611234445) (lf 1712209) (lf 132507057660081) (lf 123155503644696))) (node (node (node (lf 1204243) (lf 128658296356966) (lf 1204243) (lf 1204243)) (lf 11437260579666835947558) (lf 66526426882121) (lf 3277077)) (node (lf 981886983952547978) (lf 4228309023) (lf 1008927827197264028) (lf 3342663)) (node (lf 1035927981128999046) (lf 58829979607051) (lf 132506789404873) (lf 3539315)) (node (lf 11142112669538808283150) (lf 1080987069898670284) (lf 134156727894194) (lf 133051376877596)))) (node (node (node (node (lf 4765048839) (lf 102266795671606) (lf 4765048839) (lf 4765048839)) (lf 131953275011240) (lf 120410953375891) (lf 66528305946681)) (node (lf 17044108140551) (lf 8120639529) (lf 123709622493337) (lf 3162407)) (node (lf 10738720910) (lf 56630687948871) (lf 12986944728738332016672) (lf 3359067)) (node (lf 58827026571307) (lf 6241787981) (lf 129758144512170) (lf 3408255))) (node (node (node (lf 1155211) (lf 133053390143546) (lf 1155211) (lf 1155211)) (lf 133603213631667) (lf 14564368595) (lf 7852630077)) (node (lf 119309428007061) (lf 1414164371814629418) (lf 14832853203) (lf 3326259)) (node (lf 123705863938201) (lf 963883583378350214) (lf 16242229475) (lf 3342691)) (node (lf 1053944578930204810) (lf 12322848423588720623630) (lf 131957302050988) (lf 1917034))) (node (node (node (lf 43433863667727) (lf 136353804124246) (lf 43433863667727) (lf 43433863667727)) (lf 12685058227) (lf 119311441748167) (lf 3285391)) (node (lf 12550660243) (lf 499741) (lf 6510321693) (lf 3473729)) (node (lf 10847144907794660253702) (lf 15638077641) (lf 1908841) (lf 3244397)) (node (lf 12684992653) (lf 62127843434569) (lf 16174948529) (lf 133051108442136))) (node (node (node (lf 5570224147) (lf 131957099724906) (lf 5570224147) (lf 5570224147)) (lf 101167352135846) (lf 66526426865689) (lf 3375389)) (node (lf 10478164998020239958036) (lf 4094107697) (lf 6510338135) (lf 3342667)) (node (lf 3825606697) (lf 120410416455883) (lf 1117024664621465800) (lf 3375481)) (node (lf 792729753094504590) (lf 50033618231379) (lf 8121131123) (lf 102265185058846))))) (node (node (node (node (node (lf 1138823) (lf 126454441230366) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 63227757748243) (lf 8121131093)) (node (node (lf 1728659) (lf 136355683172466) (lf 1728659) (lf 1728659)) (lf 12282380454) (lf 103972048106303450790821912) (lf 3440927)) (node (lf 14832345237) (lf 1441185969646010400) (lf 6376087583) (lf 3244369)) (node (lf 12416524455) (lf 129207314800843) (lf 1925227) (lf 3506553))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 63225878470707) (lf 1089990970819895442) (lf 1693419987324829752)) (node (lf 47830836371475) (lf 101717107875993) (lf 9150593986187708924056) (lf 3309867)) (node (lf 2214846489) (lf 12027736546106405347334) (lf 15101272273) (lf 3244381)) (node (lf 10994520702001000833034) (lf 14832738507) (lf 1941613) (lf 1245208))) (node (node (node (lf 1663115) (lf 126457662455886) (lf 1663115) (lf 1663115)) (lf 1089973376486105234) (lf 16443449557) (lf 208914457788476)) (node (lf 972878684850651272) (lf 4094124085) (lf 53332555817045) (lf 3522871)) (node (lf 1482921) (lf 5973286983) (lf 1612345848116297766) (lf 3539303)) (node (lf 7315234859) (lf 114912858267791) (lf 62129454063665) (lf 86871619387416))) (node (node (node (lf 113811198697611) (lf 133055537627226) (lf 113811198697611) (lf 113811198697611)) (lf 16443187381) (lf 14430126278) (lf 3482023)) (node (lf 14698373267) (lf 516151) (lf 123709890977949) (lf 3195205)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 66527500754985) (lf 3441009)) (node (lf 26941189349415) (lf 12396716465226540220488) (lf 1666395641519816786) (lf 113260167282716)))) (node (node (node (node (lf 1105927) (lf 136350046027806) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 12470512453668838203410) (lf 136905641320629)) (node (lf 86321931657363) (lf 3825655833) (lf 119311441764505) (lf 3244321)) (node (lf 1302559) (lf 1679561) (lf 1843297) (lf 3342675)) (node (lf 11879653513) (lf 981897982156300426) (lf 1630362445917470794) (lf 3375485))) (node (node (node (lf 110511187370119) (lf 113262180548666) (lf 110511187370119) (lf 110511187370119)) (lf 11289920813158069854226) (lf 6241820755) (lf 136905641107641)) (node (lf 47832447049751) (lf 1116994424628740264) (lf 51133398278219) (lf 3440943)) (node (lf 53328528777241) (lf 127008023060679) (lf 1859683) (lf 3408225)) (node (lf 129204361732267) (lf 15906611405) (lf 7584194637) (lf 1490998))) (node (node (node (lf 1171471) (lf 136353267253326) (lf 1171471) (lf 1171471)) (lf 7852171315) (lf 48934106587159) (lf 2040033)) (node (lf 12550660253) (lf 4094124085) (lf 6241869909) (lf 3391803)) (node (lf 30239724216359) (lf 7047159881) (lf 127008828350631) (lf 3309929)) (node (lf 7315365933) (lf 114363102478478) (lf 1657386792259289136) (lf 113259898847256))) (node (node (node (lf 113811198828687) (lf 131956428636256) (lf 113811198828687) (lf 113811198828687)) (lf 31339772796967) (lf 53332287348809) (lf 3211535)) (node (lf 981886983952629906) (lf 4228341807) (lf 123709890863261) (lf 3342661)) (node (lf 127005875298439) (lf 58829979639883) (lf 13282196222757367775272) (lf 3359091)) (node (lf 11142112670088899674150) (lf 132505178595529) (lf 134706483716307) (lf 126454307012636)))) (node (node (node (node (lf 4764852231) (lf 119858445107246) (lf 4764852231) (lf 4764852231)) (lf 11216124826914795126824) (lf 133605361361107) (lf 2039929)) (node (lf 954862087519248530) (lf 3825639449) (lf 136903762043081) (lf 3260709)) (node (lf 86441664369572614550765582) (lf 1630279) (lf 12986944728738600517712) (lf 3539287)) (node (lf 15637749897) (lf 5436448843) (lf 130307900137643) (lf 3473789))) (node (node (node (lf 2885804043) (lf 126456320278586) (lf 2885804043) (lf 2885804043)) (lf 133603213615283) (lf 7852499029) (lf 136904835801273)) (node (lf 48932092846103) (lf 11584834534455804051498) (lf 1558297154291458122) (lf 3162419)) (node (lf 88521357631641) (lf 118211393151111) (lf 194621209395299) (lf 3539297)) (node (lf 129204361715851) (lf 44535523139599) (lf 132507057873069) (lf 1785946))) (node (node (node (lf 25840603750407) (lf 128657222615126) (lf 25840603750407) (lf 25840603750407)) (lf 4094074901) (lf 12617996333166656897046) (lf 3187075)) (node (lf 12550643851) (lf 499765) (lf 53332555767837) (lf 3375425)) (node (lf 56628540203047) (lf 15638012103) (lf 1044962122311188646) (lf 3441003)) (node (lf 15906218155) (lf 53331750412365) (lf 16175145169) (lf 126454038577176))) (node (node (node (lf 1543675923) (lf 131956831289446) (lf 1543675923) (lf 1543675923)) (lf 11437260579666835947542) (lf 66526426882073) (lf 3211543)) (node (lf 1286173) (lf 4228243487) (lf 995415378645057692) (lf 3162443)) (node (lf 1384489) (lf 12175256455500821782538) (lf 132506789404841) (lf 3309941)) (node (lf 97318524510375) (lf 1080987069898670280) (lf 134156727763122) (lf 136349911810076)))) (node (node (node (node (lf 9597689991) (lf 113261912113206) (lf 9597689991) (lf 9597689991)) (lf 1466419) (lf 133605092909203) (lf 66527500640313)) (node (lf 30238650343447) (lf 8120639513) (lf 136903762026649) (lf 3211559)) (node (lf 1318945) (lf 47834057990151) (lf 15101305049) (lf 3391835)) (node (lf 58827831877675) (lf 7315529805) (lf 1062978719843958954) (lf 3441023))) (node (node (node (lf 1171595) (lf 136351925076026) (lf 1171595) (lf 1171595)) (lf 133602945163411) (lf 14832804051) (lf 7852499005)) (node (lf 119309428072601) (lf 12685107379) (lf 14832853195) (lf 3359031)) (node (lf 123156108132508) (lf 1035941177416278150) (lf 16242262243) (lf 3359079)) (node (lf 1053944579064422538) (lf 12322848423588720590862) (lf 131957301805228) (lf 1966192))) (node (node (node (lf 9961593097067773902854) (lf 123159932829786) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 12148170901) (lf 118761685926086) (lf 3293443)) (node (lf 14698143891) (lf 103916399665309) (lf 6241755165) (lf 3506497)) (node (lf 10847144912192706764806) (lf 14027399305) (lf 66528037642343) (lf 3309933)) (node (lf 15906349229) (lf 62128917192783) (lf 1085497268139327664) (lf 136349643374616))) (node (node (node (lf 5570453523) (lf 133056611369066) (lf 5570453523) (lf 5570453523)) (lf 101167352135846) (lf 66526963769417) (lf 3391773)) (node (lf 10478164998020239958028) (lf 4094107681) (lf 6510338127) (lf 3359055)) (node (lf 3288670217) (lf 129206509478091) (lf 1117024664621465768) (lf 3408249)) (node (lf 96768768688294) (lf 63227757764691) (lf 66528306159701) (lf 113260301500446))))) (node (node (node (node (node (lf 1204359) (lf 128653464518686) (lf 1204359) (lf 1204359)) (lf 3288719405) (lf 63228026183699) (lf 8121131061)) (node (lf 14161436819) (lf 1515577) (lf 103972048137830297449857048) (lf 3473695)) (node (lf 12684861581) (lf 1441185969645944864) (lf 6376054863) (lf 3260753)) (node (lf 11342766217) (lf 120410416439435) (lf 59930565173323) (lf 3539321))) (node (node (node (lf 13356032135) (lf 128655075131446) (lf 13356032135) (lf 13356032135)) (lf 63225610002451) (lf 1089990970954113170) (lf 16712114409)) (node (lf 47832446984211) (lf 136901614297257) (lf 1794139) (lf 3326251)) (node (lf 53328528793625) (lf 118211393167559) (lf 15101272225) (lf 3293533)) (node (lf 10994736874783114616842) (lf 15906480331) (lf 7584194667) (lf 1277980))) (node (node (node (lf 13624500363) (lf 128656685744206) (lf 13624500363) (lf 13624500363)) (lf 1482805) (lf 16443482325) (lf 778303)) (node (lf 972878685320454280) (lf 4094124077) (lf 53332555817037) (lf 3211577)) (node (lf 1482925) (lf 7047028807) (lf 1612345848116068390) (lf 3178857)) (node (lf 4094042157) (lf 113813078204559) (lf 1657386792527921232) (lf 95667712540696))) (node (node (node (lf 96217938911367) (lf 136354072559706) (lf 96217938911367) (lf 96217938911367)) (lf 16443220149) (lf 1777753) (lf 3514795)) (node (lf 14698373259) (lf 516143) (lf 121510733455517) (lf 3227973)) (node (lf 100617059360903) (lf 1663051) (lf 66528037642313) (lf 3457393)) (node (lf 26941189349391) (lf 123709085573325) (lf 1666395641519816754) (lf 117658213859356)))) (node (node (node (node (lf 1006706695) (lf 100067235512366) (lf 1006706695) (lf 1006706695)) (lf 7583703087) (lf 120410953392339) (lf 134706483601589)) (node (lf 99516339658901) (lf 8120639543) (lf 123709622509769) (lf 3178789)) (node (lf 18144022421519) (lf 1745097) (lf 53332555800657) (lf 3359063)) (node (lf 15637815465) (lf 1053955576194228362) (lf 1630362445917470762) (lf 3391869))) (node (node (node (lf 109962438189190) (lf 117660227125306) (lf 109962438189190) (lf 109962438189190)) (lf 11289920815357093109778) (lf 6241853525) (lf 16712016089)) (node (lf 47832446984199) (lf 1116994424494424216) (lf 12765570287955625001034) (lf 3457327)) (node (lf 6509830173) (lf 118210990497927) (lf 63229100089443) (lf 3440993)) (node (lf 129205167038635) (lf 15906480269) (lf 7584194605) (lf 1523770))) (node (node (node (lf 25840603750411) (lf 119861129461846) (lf 25840603750411) (lf 25840603750411)) (lf 4094107701) (lf 48934106488855) (lf 1974497)) (node (lf 14698143901) (lf 4094124077) (lf 6241869901) (lf 3506491)) (node (lf 56628003282983) (lf 7047028745) (lf 127558852821190) (lf 3342697)) (node (lf 11879686315) (lf 114363102445710) (lf 16175177937) (lf 117657945423896))) (node (node (node (lf 783713206178758790) (lf 133055940280416) (lf 783713206178758790) (lf 783713206178758790)) (lf 31339772796951) (lf 66526963769431) (lf 3244303)) (node (lf 981886983952629898) (lf 4228341791) (lf 1008927827197329612) (lf 3162439)) (node (lf 819750800968704134) (lf 50033081278475) (lf 13282196226605859799080) (lf 3391859)) (node (lf 11142112670088899674126) (lf 132506252353743) (lf 133605898215603) (lf 128653330300956)))) (node (node (node (node (lf 2617434119) (lf 131953073193006) (lf 2617434119) (lf 2617434119)) (lf 132503030849709) (lf 133604958691475) (lf 66528306077785)) (node (lf 17044108140563) (lf 8120639541) (lf 119311441666201) (lf 3309861)) (node (lf 10551960982613777367054) (lf 47834058006599) (lf 12986944728738600517664) (lf 3211609)) (node (lf 1400875) (lf 6241755211) (lf 129207851638955) (lf 3359103))) (node (node (node (lf 5033287691) (lf 128655343566906) (lf 5033287691) (lf 5033287691)) (lf 133602810945683) (lf 6241820693) (lf 1121530463204868280)) (node (lf 84628054252200188107210772) (lf 1414164371881812018) (lf 1558297154224275530) (lf 3277107)) (node (lf 123705863954589) (lf 127007486173319) (lf 133606435250403) (lf 3162467)) (node (lf 129205167022219) (lf 43435743043599) (lf 130307900154029) (lf 1835104))) (node (node (node (lf 43432789794823) (lf 131955757547606) (lf 43432789794823) (lf 43432789794823)) (lf 7852236853) (lf 12617996333166656798742) (lf 3195139)) (node (lf 14698127499) (lf 4094009373) (lf 6510321741) (lf 3408193)) (node (lf 56628003266567) (lf 13490512009) (lf 127558852591782) (lf 3457387)) (node (lf 12685025453) (lf 62127843434573) (lf 16175145137) (lf 128653061865496))) (node (node (node (lf 3422724115) (lf 133056342933606) (lf 3422724115) (lf 3422724115)) (lf 11437260579666835849238) (lf 66526963769429) (lf 3375385)) (node (lf 51131384602653) (lf 4228358201) (lf 1008927826794610844) (lf 3244363)) (node (lf 3288670247) (lf 12175328513094859710474) (lf 136904835915977) (lf 3342709)) (node (lf 97318524477583) (lf 1080987069898653896) (lf 133605831098546) (lf 95668115193886)))) (node (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 32439284441139) (lf 133605361344659) (lf 1693419988130267224)) (node (lf 47830836387863) (lf 94300641405253634983526424) (lf 123709622395033) (lf 3309863)) (node (lf 18144022470681) (lf 56630151012359) (lf 123709890961569) (lf 3473755)) (node (lf 32438747488267) (lf 5436448781) (lf 129758144315562) (lf 3473791))) (node (node (node (lf 11476787339) (lf 117661569302606) (lf 11476787339) (lf 11476787339)) (lf 133603213598867) (lf 16443416787) (lf 208914994790492)) (node (lf 828750302635262088) (lf 12550824107) (lf 14698569931) (lf 3408183)) (node (lf 123156108116120) (lf 1035945575462789254) (lf 1892455) (lf 3408231)) (node (lf 3288703019) (lf 12322848423038629232654) (lf 1974385) (lf 1982578))) (node (node (node (lf 9961593105863866925062) (lf 126458467762266) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 16443154611) (lf 14497276114) (lf 3326211)) (node (lf 12550660235) (lf 103916399599773) (lf 105180088500219139439820828) (lf 3522881)) (node (lf 100617059377319) (lf 15638143177) (lf 62129454243913) (lf 3285391)) (node (lf 15906218125) (lf 62128917192781) (lf 1990771) (lf 86871887822876))) (node (node (node (lf 1220755) (lf 136355146301546) (lf 1220755) (lf 1220755)) (lf 12349530290) (lf 53332287234073) (lf 3490077)) (node (lf 10805813397) (lf 4094042145) (lf 6510338079) (lf 3408207)) (node (lf 7046832169) (lf 113813212455051) (lf 1080992019110232232) (lf 3424633)) (node (lf 96768768688270) (lf 63228026200147) (lf 66528306159669) (lf 117658348077086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xee2443c20f0f55 0xc4a444c3dd09fa 0xd441e6488b86b2 0x1e6439e488d87a2) (w 0x1a02447c6d50e7b 0x224636a86818f32 0x1e0435648938222 0x12043ea46ad8e82)) (q (w 0x225e3cc86d4912b 0x1e0a44cc891060d 0x1e0e3a186210cca 0x1e9236fc6690dbd) (w 0x2254434489b8902 0x199c36e489590f2 0x1dfa44ec6890612 0x228636c889f8f02))) (q (q (w 0x1d9244dc89b0f81 0x153a3b2c77f0f02 0x107400548a38a6e 0x125e24b8312914b) (w 0x1dec453c7990d51 0xb9c172880e9153 0x1dfc3c0872e901f 0x22ae311851b0eff)) (q (w 0x22b609484ff0a35 0x1caa457c55d0c3d 0x22ce08a88b18d02 0x199c45ac7a10c91) (w 0x192245bc1150d12 0x1dec45cc66b0f2e 0x22f63cc877a9177 0x1e5a45fc7990e55)))) (q (q (q (w 0x1924460c72b0f32 0x1b2a462c51b1187 0x19943a146cb8f32 0x2a463c5490e87) (w 0x22ec45748c9847a 0x1aa644b86a89197 0x130245ec8bd0d79 0x1e0c2a248cd870a)) (q (w 0x233e143827e8f07 0x160a468c35b0b05 0xe8c44548d38312 0x1d8246bc3cf11ab) (w 0x236e3cb88d98f32 0xcfa46ec23d04fd 0x1a2a46fc3d1111a 0x6cc101468b8cd2))) (q (q (w 0x238e0aa81ec91c3 0xb02472c23b04fd 0x83c18448e78476 0x22ee45d862291d3) (w 0x23ae35787690d0d 0x5ca476c2c90fe1 0x23be0ff82030306 0x23c62a4814b0509)) (q (w 0x23ce17182e51035 0x9f246bc8d707a1 0x23d60b285570326 0x1eda47bc1a103dd) (w 0xb8c40848f98252 0x18742e6481185ce 0x23f60b5855691f7 0x1ad247fc23f0015))))) (q (q (q (q (w 0x8b434786b58f12 0xa3c139422d8282 0x117c22285f09203 0xb2c18149038822) (w 0x241e1328612920b 0x242610685690b91 0x242e1a8835908c5 0x157431287650b91)) (q (w 0x23ac089490d8b4e 0x244636586d4921f 0x4a41658305056a 0x235621d88d49227) (w 0x1c94373c7790dcd 0x1542392c4df0616 0x1e44396491582d2 0xa9405f49178f1e))) (q (q (w 0x246e17183069233 0x1b7448ec7330e61 0x1c02490c519123f 0x1ccc38147018ed2) (w 0x198e33186c08e07 0x1b5a360c8b10a31 0xc1c491c78f0f22 0x249e06b800a924b)) (q (w 0x354005492981a6 0x1e6438d492b81a2 0x1b32497c72b125b 0x24ce34189318f22) (w 0x24d649589291061 0x2a49bc92d0f19 0x24ee06489398196 0x1a6418586610dd9)))) (q (q (q (w 0x24fe1f58312927b 0x24fa4a0c3330791 0x1e74324493f89c6 0x125e24684968f3b) (w 0x213a4a1c41908b9 0x1aba4a2c5030a0e 0x18c42149478cca 0x18c00549498016)) (q (w 0x3bc00480ec9297 0x3be1f3831281db 0x253606e80e10015 0x188a35ec7990d79) (w 0x1af436a494f9142 0xada4a9c27712a3 0x199c3614955843a 0x1c42361c68904ee))) (q (q (w 0x255e34287118f02 0x1a12387c7990e1d 0x1da43cf49598cc6 0x7c4357c6490d5e) (w 0x1ac633486b092b7 0x20aa4aec1690509 0x257e411881f08de 0x1a224b0c7910f1d)) (q (w 0x6240a446898cce 0x208c147887092c7 0x1b1c3c5869092cb 0x1cc428c46c78282) (w 0x1b40ff46678cce 0x8bc32d86b692cf 0x1b8c185465b8d2a 0x50433086988d2b)))))) (q (q (q (q (q (w 0xc2c12886ed0cc3 0x1a6602182c084a3 0x2a4b4c91f060d 0x106c22f496b8362) (w 0x25be06d800a92db 0x6cc2cf497181be 0x25d61c3800a92e7 0x2a4bbc5370b35)) (q (w 0x1e6437e497981ba 0x25f63c8871c92f7 0x1a1a4bfc5370bed 0x10403749818e02) (w 0x1fda4c1c3cf0792 0x1302409c8130a16 0x5a42ab4985870e 0x26260b48202930f))) (q (q (w 0x1e5a4c5c40110bd 0x225e3248307112e 0xb243f6498d85b6 0xb6c3f7498f906a) (w 0xba417387f69323 0x264e2ae85468fef 0x2656406850b1099 0x265e406850910b5)) (q (w 0x2666174889d0229 0x201a363c6c7053d 0x2676405899b8a5e 0x2524cfc52f10d5) (w 0x16dc2ce49a184ba 0x1e824d1c37d035a 0xe8c1fb47a18e66 0x26961e783d106b2)))) (q (q (q (w 0x14f24d3c6650ecd 0x21724d4c0450b3e 0x167a4d5c7eb09a2 0xfda4d6c1d103ba) (w 0x1d424d7c30f0622 0x26c63bd87518f32 0x90a4d9c337079d 0x1dc2121c2c10106)) (q (w 0xe8c1c847718f02 0x26de1e783d1136b 0xab23b6c7990ed9 0xa23ccc143028e) (w 0x13e43da49b9866a 0x26f6034800a9377 0x190c4dfc9230609 0x270e27f87a89383))) (q (q (w 0x1afa4e2c76d0ec1 0x1eda35fc76f0f22 0x1a44a549c39386 0x271e3bd86249297) (w 0x18fc3bec9610ef9 0x73c0a449c98c42 0x273648882b69397 0x62c0a449cf860a)) (q (w 0x80410181ab13a3 0x27563c4865293a7 0x275e0a080030d1e 0x188a4ecc19b0346) (w 0x17ec40649db8902 0x277e3c8876e93bb 0x7ca4f0c76d0ef5 0x52c2a449e38342))))) (q (q (q (q (w 0x1dbc3c8873e93cb 0x1dbe032800a8e7f 0xba4f3c103017d 0xa3c43f436186c2) (w 0x27ae10e827a93d3 0x194c00149ed8296 0x25843b146538caa 0x1d8e2fd85e88cab)) (q (w 0x27be13b88bd0c49 0x1aaa4f8c1cf0375 0x802355c6cd0f22 0x1f72366c20313e2) (w 0xae24f8c28d051e 0x68440c49f39222 0xfb41894819907a 0x19a633486d093eb))) (q (q (w 0x276a368c5fb0c85 0x5542a449db8526 0x27e6034811a93ef 0x27ee02180450b45) (w 0x168a4fec38507a1 0xc224ffc03f0082 0x15743124a01851e 0x1bf646c86fc9407)) (q (w 0x1eda332c6650db5 0xb244e748d99376 0x6344dc4a058c8e 0x19943b3418d8306) (w 0x28123b3c3090ccb 0x19c00549b9844a 0x282602181b8940f 0x282e3d884fd0f6d)))) (q (q (q (w 0xc144a8c95104e9 0x1d5e3b48756941b 0x1da60e881d703fd 0xada507c18303fd) (w 0x1e443a94a11844a 0xfb61f683ce8ea7 0x1c22509c6690569 0x285637187098f12)) (q (w 0x1bd250bc06d0f55 0x138449f46f58f12 0x286628087b4927f 0x1ef250dc20f0f79) (w 0x169c3224a1d910e 0x288630985f2943f 0x117c19384890625 0xd4c19e4a2388ca))) (q (q (w 0x289e232845f144b 0x118a514c0850015 0x28b62478a2b864e 0x1d02517c5a70b95) (w 0x91413f47418f02 0x28c619983d08f03 0xc4a519c3270625 0x9c2324a3589c6)) (q (w 0x28e62218312946f 0x28ee1d4890b08be 0xf2a51ec06d0799 0xc4a51fc023004e) (w 0x51c10d4a4186f6 0x235646a84629487 0x1224522c48f0625 0x292619a8464948f))))))) (q (q (q (q (q (q (w 0x188a525c08501e1 0x50c1574a4d93c2 0x188c4f085e8949f 0x138451a4a518bf6) (w 0xf061e0845c94a7 0x80a52ac0450799 0x1d5c2c84a57836a 0x3be1f580ee94b3)) (q (w 0x5c252dc06d07a1 0x297e13f8a5d830a 0x140c3da4a61850a 0x1e343224a638f62) (w 0x2754371466b8cd6 0x275a371c30b0006 0x184a4eac21f0446 0x140c4334a6584ce))) (q (q (w 0x140c3e84a67909a 0x8ec1424a698f9a 0x2104280883e94d7 0x141c3d84945928a) (w 0x24f649e814094db 0x1912536ca6d0f65 0x145a537c5a709a2 0xc44279496992d2)) (q (w 0x18c08d44f189e2 0x1dae399876a89e7 0x117a538c1850291 0x125c2314a738832) (w 0x29de22385f094eb 0x29e601e80230015 0xf224e6c9cd1235 0xd4c22f4a7b870a)))) (q (q (q (w 0x196c0a04a7d88ca 0x29fe22286128cb7 0x2a0610281ff1439 0x2a0e284809f0221) (w 0x14ea542c23b0bed 0x1e443414a878a9a 0x2a2e2fd88ba9513 0x1e6a546c8c30a2d)) (q (w 0x19242578a8f92fa 0x2a4e27c84c91523 0x2a561b4836f0dc5 0x2a5e1ad83510aad) (w 0xe3e2608045071d 0x2a6613081dd0291 0xc1254dc2db0609 0x19ac38d494f929e))) (q (q (w 0x169c2c6466b895e 0x2a7617781108e37 0x1c1238eca890e39 0xf8e1f1830b0dce) (w 0x1b9e20183fb0dc5 0x1c1624f849b0625 0xb02544c36d0969 0x1192133c25f04ce)) (q (w 0x3240054a9f8666 0x2a8e26484b49543 0x260a507ca0f0405 0xf324c1c3cf0046) (w 0x145a552c045007a 0x1bea553c4b3125e 0xc1bb865f0da6 0x1cc63b587309553))))) (q (q (q (q (w 0x171a3b5c23b0be5 0x9d2555c55f07c2 0x15d42a84aad92b2 0xf6428d4aaf82ca) (w 0x19243d087129563 0x1922559c4570f43 0x7540dc4ab58f36 0x2ae626d8a8c956f)) (q (w 0x2aee0b182a50505 0x1e6a55ec4c91519 0x1e3e324878f0f22 0x24c062479b8c7e) (w 0x1bb6376830a8127 0x168a55fc78d0c81 0x1452560c5bd03aa 0x1c4a3cbc797117e))) (q (q (w 0xbcc55947138e66 0x6dc47f48bf815a 0x90400481b89567 0x2b1633487a29587) (w 0x2a6a563c6490576 0x1b12564c7350dbe 0x9d43d186c58dc2 0x2841498acb8c92)) (q (w 0x2b3e0988a8c959b 0x2b461e680250791 0x2b42569c2d1056d 0x51c2de4ad587de) (w 0x2b66362827895af 0xcfa56dc46708b9 0x172a56ec3c915a2 0x2b40884adf87ba)))) (q (q (q (w 0x236e46d864895c3 0x150a571c2a70291 0x62c1414ae58aba 0x2ba612c814895cf) (w 0x2bae30682330be5 0x19562e386550c7d 0x2bb62a880270675 0x1562577c3370ab1)) (q (w 0xf3a469c54f11a6 0x18b413f4af18046 0x2bd61be8adc95e7 0x130257bc31301de) (w 0x15fa57cc38109c6 0xdc1bc4afb8312 0x1bae375830a86f3 0x192257ec3810981))) (q (q (w 0x14b42f84aff8a0a 0x17dc12f86129603 0x1dfc30f4b038be2 0x1dd63ba8608960b) (w 0x2a523cbc7970c91 0xc2a583c40307f6 0x1ccc3904a15942a 0x2b1656286488e43)) (q (w 0xfc2584c0ad04e9 0x122422f4b0b8622 0x2b265648516961b 0x166c2cc80470719) (w 0x2b1656282b6961f 0x132457f88c10a31 0x192454784b29183 0x2bfe27088cc951f)))))) (q (q (q (q (q (w 0x1172588c31b1111 0xa744a74b138666 0x2c5e1468308962b 0x2992040c0811341) (w 0x141454e49a1888e 0x295e0308a569633 0x2412551c4f91545 0xb94480490585c6)) (q (w 0x2b861798ae09203 0x244a52ac06314a9 0x13e455e491385d2 0x2a9e27c8aa69637) (w 0xa460c4ff1181 0x197c001465d8cba 0x195e32b80028cbf 0x502001c6590005))) (q (q (w 0x1a440a046598d1e 0x1a4634981408d1f 0xc2a0a0c6970281 0x1ba418546938dca) (w 0x1a5e3d186488617 0x19f2324c79f0c91 0x1ccc33f467d8f22 0x19e637086788cff)) (q (w 0x1bba370c7890e6d 0x1e2434d46e58f12 0x1a863c486a08d37 0x1a3a32bc78b0cad) (w 0x1e2c349468f8f16 0x1ba63bc874a8d27 0x1a42001c7790005 0x1d7c38346918ef2)))) (q (q (q (w 0xc2e3af830a8ddf 0x1c2a37cc7290df1 0x1ca439347078e52 0x1976394865c8e17) (w 0x1a9a375c7290dd5 0x1b4c35d46a78da6 0x1b2636986c88d77 0x2b8232fc6d30cbd)) (q (w 0x10c4d446d38a12 0x1ca628488be8e4f 0x1cce239846b0dd5 0x12da39bc2690291) (w 0x5223a5cab512fa 0x9c005475f8c1a 0x1bfe4be86fe8ef3 0x172432082fb0c41))) (q (q (w 0x22e44d389610ef6 0x5c23c4c649156a 0x8c142478b803e 0x1e7e16483048f23) (w 0x24f23d1c3491279 0x133445fc5630aca 0x2b860038a609353 0x172a58ec8b90da9)) (q (w 0xdec56e4b1f91b6 0x29de21e8a769643 0x2c8e2f9843f0bed 0x26061df89810225) (w 0xf3c1e480410721 0x2c9e052865e964b 0xb643304b298156 0x2cb606f800a9657))))) (q (q (q (q (w 0x2cbe18e83170dc5 0x2ad2598c16d0015 0xfe45804b3392fa 0x2cd604384209603) (w 0xc2259bc65f0e75 0x22843124b39963a 0x197c3864b3b8612 0x17d259ec4cd0816)) (q (w 0x1c0784b3f87f2 0x2d0e10e88ce9683 0x2a58fc5a7163d 0x2d1606e84650672) (w 0x11925a3c3a30981 0x1a240884b498672 0x1b7c1824b4b916a 0x24de49b84b2969b))) (q (q (w 0x19aa5a7c78d0c85 0xc12335c5a706da 0x24dc3214b51963a 0x161c31f493785a2) (w 0x161e4b084af0bca 0x190c56985e10965 0x2d4e2f0864295a7 0x16625aac1d50b79)) (q (w 0x87413f4b579582 0x2d6e18b8a9496b3 0x1bac3a64b5d863a 0x16c4375875c8e9b) (w 0x15aa5afc1cd0ebb 0x2d8e3478b618e92 0x14bc45789b10e35 0x2b4400549b18bf6)))) (q (q (q (w 0x2d9e25f8aa516cb 0x8525b4c1390235 0x24da10ac68f0d66 0x16b449e46b389a2) (w 0x236c2e349378b5e 0x2db62d385c696d7 0x117a5abc38516ad 0x13445694b6f87f2)) (q (w 0xc2433285cc95a7 0x2dc618d85428ccb 0x191c16d892514dd 0x29be26884b2924b) (w 0x1192570c08715c1 0x28542054b73804a 0x2a461b68a908817 0x1e5a5bac0570dc5))) (q (q (w 0x197c379479787ba 0x2dde09883048de7 0x11725bcc5a70c7d 0x2224257831507f2) (w 0x16c63ad85b09113 0x2c0a3adc69316c1 0x14dc2cc4b618a6e 0x2df6196855696f7)) (q (w 0x2dfe1cd83970771 0xee401b80110cbd 0x1ec2064b81877a 0x1c325c1c45308ae) (w 0x115c03d840d1702 0x34c0054b8588a6 0x179403e8408970f 0xe042cc44098bce)))))))) (q (q (q (q (q (q (q (w 0xde41dc4b898b66 0xc542314379877a 0xe841cb858c9717 0x2e3e330874e971b) (w 0x190c5c8c9170a2d 0x2e5648f85169727 0x29dc5814b97860a 0x2e6e2fd8b789733)) (q (w 0x15425cec25f0291 0x2c3a5cfc55906aa 0x2e8629b8b7b074a 0xc4a5d1c33908c5) (w 0x1b040884ba5865e 0x2e9e36a83088d83 0x2be4211c0850845 0x20c13f4ba98622))) (q (q (w 0x2eb64aa85f49757 0x2ebe109829b1209 0x2c761658b1d1235 0x114a5d8c0ab1529) (w 0xfe42294bb38636 0x2ede30d8642976b 0x24dc14d82130605 0x191432186070c0a)) (q (w 0xf5c2d685c69773 0x2ef619684629777 0x139e27484e70625 0x16642d183ad16a9) (w 0x1a4435181a696ab 0x1bd434a41a7837e 0xcbc23146a386f2 0x8a611485e8977f)))) (q (q (q (w 0x15b2333c6671169 0x245c322474d8e9a 0x2f0626d82d10a32 0x15442a7802702dd) (w 0xa0c12c82449787 0x2f1e0b68bc5850a 0x11625e4c2870611 0x16625e5c405014a)) (q (w 0x122c1894bcd8b66 0x16dc5044bcf892a 0x153a504c5990b46 0x11a428a4bd18aee) (w 0x12741894bd389a6 0xea4445449d8942 0x108c26044a18886 0x222e16583048847))) (q (q (w 0x1a7a5eac2cb1235 0x3940054bd78cba 0x15c32f86fa97b3 0x2f2c1de837900a2) (w 0x1a840d243798636 0x1dc42f246fb8cb2 0x156c2a74bdb8f3a 0x2f7e11c828497bb)) (q (w 0x1c6a5f0c03d0015 0x8e40054be38ea2 0x2f9e118814897cb 0x10045d94be982ca) (w 0x2bcc2f947a18f42 0x2ece20f85f695e7 0x22264bd892d1111 0x4425a6c2c31699))))) (q (q (q (q (w 0xe9c2604beb813a 0xf745b64bed875a 0x183411a85f496db 0x17c459a85f297df) (w 0x2b4e1688ad2966b 0x2d5c5aa83110845 0x2fce199854e97e3 0x108a5fac43b1199)) (q (w 0xdf41894bf786f6 0x2fee19a846297f3 0x1bd634a86f506ed 0x2ff6223843f1199) (w 0x18da5fbc31117ed 0x2fc25ffc5f9050e 0x8842f34bf1870a 0x641924c018c06))) (q (q (w 0xf32601c45508a6 0x30161c485a3007e 0xf225fac44317e9 0xdf45e64c078652) (w 0x23340428b66979b 0x1dfe3bf851696cf 0x1a4c00d86f10645 0x1a4c3784c098a8a)) (q (w 0x84410986608de3 0x15940a885449817 0x303e0568114981b 0x2a608c2490459) (w 0x5ba609c0e501ce 0x1bac3ba4c158046 0x305e2ad85568eeb 0x10c612b84310ee9)))) (q (q (q (w 0x117a60cc3890799 0x182c2f84c1b883a 0x1914218863e983b 0x307e1be83c88863) (w 0x2bd24fac3e913e9 0xc442514af5861a 0x2b458c44a3861a 0x308e2d285dc9843)) (q (w 0x17a612c3271649 0x2ac001c0030cde 0x19be10e85ea80bf 0x146a613c21d0be5) (w 0xcdc1e84c298e62 0x30b60b68aee9857 0x5b4617c3370aad 0x30ce21d84249863))) (q (q (w 0x2a7a61ac33308c5 0xd7c4694c37810a 0x2c1428d4c398a9e 0x2f461948bd0960b) (w 0xc4a61dc18302dd 0x17141844c3d8756 0x227c36a851b0c4a 0x22d43ce88b9123a)) (q (w 0x30fe19583ce8b8b 0x114a620c40108a9 0x17ec4a74c438802 0x8ac35d86ec988b) (w 0x312633482b8988f 0x312e1af818f0b05 0x31363038605126d 0x184a627c53711a5)))))) (q (q (q (q (q (w 0x5ac29c4ad795ae 0x6a2628c1b30402 0x7fa629c6590d42 0x94262ac59f0ba2) (w 0x5ec0e4839f0866 0x118a0e4c0fd01f6 0x136c56442518926 0xb6c26d89688867)) (q (w 0x315e14e882a9593 0x2f5262cc4811635 0x168a490c4c91242 0x12fc1e84c5b8a6e) (w 0x235a62eca49066a 0xcd462fc4630876 0x1941e64c619492 0x120414e8b9698c7))) (q (q (w 0xa5c16a8304972f 0xc14129864298cb 0x82c32c4c6785aa 0x27cc5ea4c69840e) (w 0x31ae519846293e7 0x31b627684eb0625 0x31be103820b0281 0x31c627682db0fc1)) (q (w 0x7de01181f71875 0x2f7261dc41d153d 0x10ec2f84bdd8a5a 0x174c0ff4c73888a) (w 0x31ce29b8c728ba7 0x80a63ac06507a1 0x177c5434c77804e 0x28d62218a34950f)))) (q (q (q (w 0x154263cc0850981 0x1b41e74c7b82c2 0x145c49784ae98fb 0x166c1d3838c98ff) (w 0x223c2a24c818b46 0x320e17488b4911f 0x83c59dc55d1675 0x2dec29b8ac0990b)) (q (w 0x8d430685f29583 0x32260128462990f 0x2c0438d4c8b8236 0x32360b081fc9603) (w 0x44a647c0830581 0xca41894c918a0a 0x259424c87d29927 0x52c2ac4c95851a))) (q (q (w 0x326616d87de992f 0x24f24e2c9c50b8d 0x1cfc2f24c9b8c02 0x1bde34886f68e7f) (w 0x15642ad814b13dd 0x27842f249ef8a9e 0x1ac40f749e1915e 0x191c1468a0c993b)) (q (w 0xc2264fc2c9141b 0x30cc231495392a6 0x5cc0a181ba9943 0x902651c6cd11de) (w 0x32962fb85f104be 0x328e47780431945 0x26d652d89b5079d 0xf3a52dc1d50291))))) (q (q (q (q (w 0x16ac32048d591aa 0x32a620d8a26994f 0x17da655c4190bed 0x32b620c85f104be) (w 0x17da657c1c113ad 0x32c620c8cad0482 0x23ba659c1690505 0xf3c1e68333008e)) (q (w 0x254e1468952996b 0x153c2ac818902dd 0x317e62f8464996f 0x208a59bcb370a69) (w 0x10ec2314c95992a 0x166265cc3351492 0x155a55bc5a3156e 0xccc2ac4cbb86be))) (q (q (w 0x32fe1998cb6997b 0x270c46c80dd1295 0x46c3db84fd0f62 0xfe42f548d99386) (w 0x5140c287809983 0x26ea3c0cbc502e2 0x330e3db89c3129a 0x53e0ab814f13ad)) (q (w 0x26ea0abc52f0bc9 0x26ee3db8cc318ba 0xfda62ec6a10cb1 0x277c2f44cc38752) (w 0x331e35881ec998b 0x172664c22504e5 0x2c5a02ec6570cda 0x235454f466d841e)))) (q (q (q (w 0x7b246ac3331462 0xd5423146a98d52 0x26ec5054b1786be 0x117c0128a249377) (w 0x8c5e24a0b88ca 0x119c5c54a258f02 0x8c01285589997 0x333e2fd8620999b)) (q (w 0x270c4dd811911b1 0x26ee233846291b3 0x270e186890b1849 0x1eaa612c2cb0f5d) (w 0x23643d94cd183e2 0xad246cc7b709f6 0x1ac433481ed13da 0x1df63be864099a7))) (q (q (w 0xfb266ac15510d1 0x15c42a843ed8656 0x87c16682b48ae3 0x1a44d942cd85d6) (w 0x327e1128c9e85d7 0x191c14e84751675 0x335e29785e69677 0x33662cd83a70b45)) (q (w 0x336e3d8805b0f51 0x7ca66ec31b0779 0x16c45b46af8d5e 0x335666a882299bf) (w 0x2662670c2db0fd5 0x16d42cd4ce3813a 0x284e509869699cb 0x339e0d2865d0d49))))))) (q (q (q (q (q (q (w 0xeea674c0670235 0x29e40fe46ff8dfe 0xbcc3d64a7983fe 0x1845034ceb8f52) (w 0x33b667487aa940f 0x6ac677cc8f14f1 0x12ec21e842499e3 0x33d6370853499e7)) (q (w 0x1ea23bec77d0c41 0x59c1424cf785d2 0x17cc591890699f3 0x117c05e811a99f7) (w 0x1dfe3bf862299fb 0x46c4fc806d02e1 0x34065cf833a99ff 0x155a681c357005d))) (q (q (w 0x1562682c36306ae 0x14dc2a84d078a6e 0x342e13082c09a13 0x34360c5818503f9) (w 0x20c1424d0f8292 0x344e17187ae9a23 0x345610181ad0d99 0x1eb268bc2e70f55)) (q (w 0x9646854d1985ca 0x62c0c281fa9a17 0xb8c06d87ae83f7 0x346c5968d129a37) (w 0x34760d587aa9a37 0x1f0a68fc41901e1 0x1602690c7f50902 0x18b42f84d23962e)))) (q (q (q (w 0x34540a44d2588be 0x34a639d85329a4f 0xdb41dc4d2b8cc2 0x34be20e8a269a5b) (w 0x3282698ca070235 0x80a699ca37004e 0x34d60b38285057e 0x281c06f8d190016)) (q (w 0xb7c0a44d379a26 0x344c06d8d369a73 0x34de2648aa69a27 0x345a209c4130625) (w 0x940054d139a26 0x17a63b685e89a2f 0x34ee26484db0fd1 0x1efa69ec5fb1095))) (q (q (w 0x191c3bf4d3f8bf6 0x272e0c589ca9a83 0x203a6a1c52f1049 0xbcc3d44d4599d2) (w 0x35166a28cea9a8f 0x35166a2897119d5 0x2cfa640c1b31901 0xb944104b3f8bf2)) (q (w 0xc3418784f49a93 0x26ae69d89aa9a97 0x201a6a6c0850be9 0x5ac1004d4f8b4e) (w 0x5226a9cccd1aa3 0x355e10c8d55842e 0x33c60ee81d919e1 0x5ec127839b0f45))))) (q (q (q (q (w 0x190431f85c7038e 0xc341fa47a38b92 0xf7428c43f387e6 0x35662ae85c887eb) (w 0x1140744d5b841e 0x357e1b688009abb 0xcf239fc73f0a85 0x35862128463000e)) (q (w 0x160a5b5c5a716d5 0x18d40c98d6386be 0x35960d0858e8c6b 0x228a6b3c4c91001) (w 0x15421afc35f06a6 0x160c5e14d698af2 0x35b60a181ad1ad7 0x35be19d80070841))) (q (q (w 0xe326b8c6310505 0x15cc1894d738622 0xe141e64d758b66 0x35e663c800a9aef) (w 0x35ee098828d1671 0x231e29788c70c91 0x35f641584750f91 0x35fe23784750fa5)) (q (w 0x35fc3ee847110e1 0x214424087ce9b03 0x2c2e1878b0a90a3 0x36066c0885110b5) (w 0x360e3e68471107d 0x52201fc03f03f9 0xd740174d8582be 0x361e23787fe86bb)))) (q (q (q (w 0x80265ac0651969 0x624100403f807e 0x176c0ff4d89831e 0x22326c5caa50086) (w 0x2faa6c6c30d0722 0xc5c3a64beb823e 0x363e47c87a88e9b 0x364641483dd1039)) (q (w 0x197a6c9c05b1039 0x28d26cac6ed009e 0x2146794a35891e 0x21466bf885099e7) (w 0x3102290c52114a9 0x140c5444a558a02 0x29be2828a6e9513 0x2f2a5e9c4fb17a5))) (q (q (w 0x14246074bcb8a12 0x310627f8c82981f 0x1e825e3c007178d 0x1465a47a18a06) (w 0x19b6172866c9907 0x2b2264fc12b193d 0xc6c3a64ac9825e 0x2c861868b208e9b)) (q (w 0x2c72490c4f91241 0xb944a94b1d85c6 0x2b1e1718ac692a7 0x321265ac2e51af5) (w 0x142c3a54c8585ce 0xbb61768cd28e97 0x32421bcc50b06f1 0x140462142ef85de)))))) (q (q (q (q (q (w 0x28ae24a8a2a8a03 0xfd2607c2f3181d 0x8fc6a643f589fa 0x1e5e27e87969887) (w 0x2e5a548c5031521 0x1b44da4b978262 0x334e1648896936b 0x12f602284bd0721)) (q (w 0x2f12510cb231441 0x1c0744d4d82ce 0xb6c4e040e9800a 0x228c29b8aec9af7) (w 0x35fe6c4814895db 0x2d026cbc52f0a89 0x1cec29a4b41800a 0x366e19e84629b33))) (q (q (w 0xa12571c2a315c5 0x169c2c74d9d847a 0x26d46c6833e9b3f 0x26d60ff87aa867f) (w 0x160a6c6c04314f1 0x2d9a6d0c551173e 0x11c0dc4da387a6 0x5626d2c59b0b32)) (q (w 0x2e3c2b641598d3a 0xa0c0b3800a8adb 0x166c66c85bc9b4f 0x21dc2ae88849b53) (w 0x21cc2ae887e9b57 0x340668085589b5b 0x36be002838911bd 0x21626d8cbab1b4d)))) (q (q (q (w 0xdb42c94db38bf6 0x36de0d681fc9b6b 0x2a6dcc03d00e1 0x8ec67d4dbb81a2) (w 0x36fe2768a469b7b 0x22026e0c43f0c21 0xbcc4104dc38bf6 0x10fc1344dc59002)) (q (w 0x17ec415443f8882 0x323c02280ea9b8f 0x35f66be881e9b93 0x30aa6e5c55d0c41) (w 0x6cc6774c2b80d6 0x373e20c85f09b9b 0x9fa04dc09b0cbd 0x1bb26e8c16317ce))) (q (q (w 0xd4c51c4dd39816 0x262251cc45f08ca 0x8c1414dd5807a 0xb0401e87689baf) (w 0x376e11c82c09bb3 0x179a6eecdd70015 0x7642cd4ddf93be 0x5a413e4de19b52)) (q (w 0x9fc5f482829bc7 0x37963c786d097d3 0x2cfe2598b3f0c85 0x22d445c87210f1a) (w 0x145c48b86d09bcf 0x37a60728a78922f 0x2e126f5c31b0ff9 0x22e45a74b858636))))) (q (q (q (q (w 0x343e6858d0e969f 0xefa6f6c64f11b1 0xf226f7c8b50e06 0x323a22ec45d0972) (w 0x55440e44b98356 0x1ab42a24df1908a 0x37ce0aa87b88d5b 0xdb442e4df58f5a)) (q (w 0x2743e74df79086 0xb8c66447cf815a 0x140c28287fc9993 0x1f2404f881e9bf3) (w 0x1d4c2c8409f8f9e 0x1f3e09387b68b23 0x21e240fccc70d2d 0x250a663c82b02aa))) (q (q (w 0x22ca1acc35106b2 0x2602459c3f500b6 0xb8c32449438a16 0x37ee05682769303) (w 0x7c40f68035195d 0x2b161718ac4995f 0x1d9e10787671ab5 0x1daa447c88f0605)) (q (w 0x239a6adcdbd0c56 0x22443694dfd835e 0x380622289069bff 0x10645b98a3711c1) (w 0x381610783069c07 0x381e14681250609 0x17462cd85d11bc1 0x9e2704cdd10505)))) (q (q (q (w 0xebc2de4e0b8446 0x383602d8842875f 0x2ce2707c5a71ac9 0x8ec2fa4b39851e) (w 0xa344a8866c9c23 0x21e043845e92a3 0x1baa527c147149d 0xa745bb4e1389a6)) (q (w 0x2cae16a8b2a96ef 0x6a270acc0b0eed 0x134c3764e17806a 0x38543044e1989ae) (w 0x17e46134e1584a6 0xe2e1c585a2984f 0x385e0f68e1703e1 0x2ac270dcdbd11c9))) (q (q (w 0x135c7094ab188fa 0x38760b682829c27 0x34aa70fc7390a65 0x2bba695c5fb0c0e) (w 0x6042b64aef82d6 0x7bc009815c8adb 0x64c6594e2183da 0x388e48a81691b42)) (q (w 0x3682712c01702b5 0x3762713c5511b12 0x65c1664dd98362 0x172430c8640859b) (w 0x188431d85c88c33 0x38ae0268d769c53 0x388632c869b1c41 0x27fe4ff81b503fd))))))))) (q (q (q (q (q (q (q (q (w 0x24da716c7570b1d 0xa0a717c47708fa 0x38c62a88da10326 0x802719c06b0d99) (w 0x38de0358e3582ce 0x2b4271acdd71c69 0x8c5354e39870a 0x369a71ec00b1c77)) (q (w 0x57c686820300c2 0x1d760e5875c9c7f 0x14dc6b4c1611ad1 0x16c634885b09c83) (w 0x390e2d38e2d1301 0x2d42624cc490d2d 0x167a722c4ff0252 0x150a723c5b306fa))) (q (q (w 0xe042cf4e49868a 0x2c8c2104e4b8b66 0x162425a4e4d8bee 0x25f459f45898c8a) (w 0x1341004b3f92c2 0x2c861f38b209c9f 0x194a728c14b1201 0xd243714e538152)) (q (w 0xcc21c80750022 0x145c28c8643073e 0x3f407d81130222 0x19fc344891d0f1a) (w 0x136c15b86cf0d96 0xce27f82e305a2 0x22e203ac3df1ba5 0x132c25940fb85c6)))) (q (q (q (w 0x374e34d8658873f 0x24e2044c4370111 0x284221bc0c919d2 0x330c1e6493985c6) (w 0xd1c2b74a11911a 0x24122a4c5450a92 0x2a44eb4cc3841e 0x28c7294e558146)) (q (w 0x395e26486429ca7 0x284e17181a11425 0x179a72cc9f90015 0x1ce40a085310bfe) (w 0x154027865c9cb7 0x397e0cc81ec9cbb 0x7ba730c09f0ffd 0x132459f48eb91d6))) (q (q (w 0x399667d827e9cc7 0x31ba733c0430b45 0x25547314e699c26 0x6b42cf495585c6) (w 0x1a4c38b84849cc7 0x73c0ec859e890b 0x1a4e0d082b483b3 0x164a38bc2e30571)) (q (w 0x39ae2978ab50ea6 0x96c13ec26104f9 0x39b60e585b084b7 0x83c58e4e6f8742) (w 0x73e0e78ae89ce3 0xae2574ce5d18dd 0xae60d088f70d56 0x1d8a355c28f0fc1))))) (q (q (q (q (w 0x13244334e738802 0x1bac1ce86449ceb 0x80273bc28918de 0x35fc3d54e7980d6) (w 0x39ee0d987aa9aff 0x7a473ec2010f55 0x39fe102804d0296 0x1eb26a8c06b1aa1)) (q (w 0x13243da4e81815a 0x327664e86969d07 0x1b4a742c1fd0f55 0x167a556c0ad155a) (w 0xb6c3f245b78b6e 0x3a2618d89f69d0f 0x16da745c2db0f4d 0x1ac1014e8d835e))) (q (q (w 0x3a4636987ac9d1f 0x145c749c46f0f81 0x3a5e26d87a69d2b 0xf743de4e959d2a) (w 0x15e42ab4e998f62 0x8d611a87be9d37 0x1e924b5c96b0f55 0x2d3a74ec7ad051a)) (q (w 0x364c3fc4b4f8992 0x27c462b87c89b27 0x315e05087a48f93 0x112404f80a10f89) (w 0x3a8658d87b49d3f 0x225a751c05b0229 0x11342594ea5841e 0x2fe42cc4ea78e42)))) (q (q (q (w 0x236e46d85cc9d53 0x256a755c3971551 0x1546ca495b82aa 0x3244203842b072a) (w 0xd2434584b3096a 0x199c34b8a8d12fa 0x19d26cac4cb156a 0x1f02058c0b10cae)) (q (w 0x3a9c5a54657851e 0x1eb233aca8d116a 0x3ab63e08ea7851e 0x83c56f4eaf860a) (w 0x2b7c39883f495bf 0x3ac616d87f08e63 0x1bb2759c03d01d5 0x1a5226ac4d909aa))) (q (q (w 0xb6c6f244d988ee 0x3ade74185169d6b 0x1e9a75cc21d1589 0x79c1774ebb8592) (w 0x22d458e8c490d12 0xa1c1414ebd8596 0x7c4184814b1d7f 0x213c05688209d83)) (q (w 0x190c1ce8b5e9d87 0xe5425a4b5f8c7e 0x131c55a866712fa 0x1400380ea9d8b) (w 0x1f9c6ca88589d8f 0x23a47584d95909e 0x2cac70c4ec9860a 0x3b3616d87f49d97)))))) (q (q (q (q (q (w 0x3b3e002800701e5 0x2fa0f0c2c303c1 0x206443f4ed1811e 0xa84119827e9033) (w 0x3b561078b389da7 0x3b5e634869b02b9 0x2b1275ec2e91d79 0x4bc3d34ed9844a)) (q (w 0x3b760c582ac9db7 0x1892598cb310a71 0x212276fc28f08de 0x1fd2770c8470b4e) (w 0xa3c42646ab8d56 0xf644624ee3903a 0x4bc6694ee588da 0x1e2e0c3878a99a7))) (q (q (w 0x1b8a773c04d0795 0x68415d43fd87fa 0x1b8e1b984b68577 0x1ea2774c1551b2d) (w 0x2762775c7ad181e 0x68443f4227844e 0x48c3d34eed907a 0x3bc655c87a69ddf)) (q (w 0x21ea777ceef0f51 0x1fea779c8390342 0x2a7277ac82d00b6 0x14bc6b24a9d8246) (w 0x3bde09887d89acb 0x3be609481310f89 0x48e09381230f85 0x48c3e2812d0fbd)))) (q (q (q (w 0x4b644d85168247 0x226e62d81d516f5 0x1f9277dc4db0fe9 0x136c3f84efd89b6) (w 0x3c0623887d49dff 0x3c0e42d8db30c85 0x289a192c6f10649 0x3c161418465004e)) (q (w 0x2c0a783c3dd1189 0x3a0c0964f099206 0x3c3661c84629e17 0x1fd2787c8a508c9) (w 0x3ada019c83d0066 0xccc78648c39186 0x3c3646883ce9d6f 0x2b845e280270f01))) (q (q (w 0x1ebc2d38d649e23 0x35963dd87bd0f7e 0x15744e3c8b9138d 0x3c5619988d69e27) (w 0x3c5e6fe85391b79 0x20278cced30291 0x9fc22f80c30882 0x3c7601381709e37)) (q (w 0x356246dc55d11b5 0x3c7e3dd87bd0b4e 0x220443d8dc319ad 0x3c862d3879a9103) (w 0xf32487c90f03dd 0x136c6904f2393ea 0x1f6423888569a43 0x3c9e50f88629e4b))))) (q (q (q (q (w 0x3ca608d80cb1bb9 0x2c60cc0631831 0x3ca646e8f289e57 0x377270ece1d0015) (w 0x377608d803d1756 0x12f22aac5ef0aa9 0x741ae44bd874a 0x77e0ef83ae9e5b)) (q (w 0xada1d7c26b1d3d 0xb8c15a42b785c6 0x23de17188f6856b 0x34b266ec50719b9) (w 0x13e41cf4d2d8a06 0x2a7627f8a9c873f 0x2faa371c5050dc5 0xb947034beb85e6))) (q (q (w 0x2ac627e8ab09c0f 0x2ab215cc2e30571 0xbc44ad4aad85e6 0x3a7e1788ed492b7) (w 0x254227fc4ff0d81 0xb9459c46c185e2 0x13f627e88b292a3 0x3122459c50b19bd)) (q (w 0xb8c5694b3985c6 0x31262818dee95a7 0x3a5266fc5090225 0xb8c5d644fb89f6) (w 0x255627c8954975b 0x362a6f7c5370be1 0xbcc6fd4d8b80ca 0x23a617388e89bf7)))) (q (q (q (w 0x1a4a584c2f31611 0xb8c15d469385c6 0x1d9e17387668577 0x391227ec2f509f9) (w 0x13e45a74e4585d2 0x10ce097843289f3 0x2e12459c2f51165 0x34fc31145078a0e)) (q (w 0x220c4408874969f 0x1f045cd87ba9103 0x38c6998970970b 0x2dcc0128ca09a67) (w 0x3a5631187c09943 0x161a76ac5a710d5 0x20122c3c97d13be 0x8f46ae4deb9bd6))) (q (q (w 0x26ca797c5f70982 0x2eac70e4f319bae 0x3cd626887a69e67 0x21c443789ab1bc9) (w 0x1e9408f87a690df 0x35643b288ae9e6f 0x36ae2fd8daa8ecb 0x20ca4f0c52f13c1)) (q (w 0x1882417c82f08de 0x32cc3d54f398f46 0x3cf677787b69e77 0x1f8a79fc0651b5d) (w 0x1eda7a0c8331572 0x47c3f54f4388de 0xbb60d082ec823f 0x117a019c03310e1))))))) (q (q (q (q (q (q (w 0x291c22f4f458822 0x3d2620c8f4795f2 0x13023d1c9370f45 0x347c5b94f4b8832) (w 0xa1268fc03d000e 0x2dba2aac6350aaa 0x2e647974f4d88ce 0x40ae4b998832)) (q (w 0x1a76347822d0d3a 0xc8a797cf370f51 0x11bc43646f38de6 0x20f242bc88310ae) (w 0x132c4334f37905e 0x14bc5c585429e9f 0x2e2e23387db0fae 0x32127a8c3dd19b9))) (q (q (w 0x4c43e54f53853a 0x8ec52f8a6a9eab 0x2eac52e8d1094bf 0x3d6611c8a609eaf) (w 0x384c5958c6f112d 0x31e27adca8d1c32 0x2e4472b4f5d870a 0x2d5463c4b918992)) (q (w 0xb2c41d4e57870a 0x3d7e30d85fb060a 0x1ffa7b0c50d0ca1 0x1aa41834d959b2a) (w 0x30a661485cc8d53 0x1eca7b1c385156d 0x3d96233846f08be 0xf47b3c11d0235)))) (q (q (q (w 0x3dae5148f649ed3 0xe2a7b6c11b1b1d 0x14b43c1438b836a 0x17dc2fc814b050e) (w 0x1e0e2fa828504fe 0x20127b7c1290ff9 0xd8405f4f718252 0x36ec77743618186)) (q (w 0x1e0e2ae87829ee7 0x19827bac1d90435 0x8f45d94f77858e 0x2a347a684b29767) (w 0x237a7a6c8b50e42 0x10ec6cd4f79870a 0x2a326cdc425061e 0xe746234f7b9a76))) (q (q (w 0x161c3cd85e7080e 0x2ad47818db305aa 0x22e43c6879d0ee2 0x34ec7a6458790b2) (w 0x3ad2623c10d0fee 0x2a75ac7e91356 0x161c3334f039eb2 0x216442a84c90a5e)) (q (w 0x2d7c333458790a6 0x344c67b48538992 0x11dc23e858690b3 0x3d6a2c3cb1b08de) (w 0x319430f829b0ac6 0x1e7444f85fb1516 0x1e02689c8b90daa 0x366c5134f5b8012))))) (q (q (q (q (w 0xf342e9859c9b37 0x366c0da838900ca 0x6d42e889fe8b3b 0x27fe2648f4c8ba7) (w 0x35027bec0730015 0x17ec2648b9105ee 0xbde58d82e31076 0x214a445c2e31115)) (q (w 0x7f2429c8b90f1a 0x39a26a0c21902be 0x2c746328de508fa 0x22e436a82cb1a26) (w 0x384c3214f7f85c6 0x31941828c6f0c36 0x1e3436a82cb163a 0x3e0623e82e31172))) (q (q (w 0x13c7c1c0a513ad 0x156c6114f8580aa 0x39a2611c61f0c82 0x3e1e41a8bd518ca) (w 0x20d441d8157106d 0x3e267af86430596 0x17942978f7f106d 0x3dfe7c0883a8bcb)) (q (w 0x3e247bf85e51f0d 0x1e3436a847d1ebe 0x17963ce87711172 0x2f6a7afcae10f01) (w 0x1f5c5c5852f0c2e 0x1d0428688950fb6 0x31244ac4810f3a 0x3e1a5c5c35306ae)))) (q (q (q (w 0xf227bfc7b30636 0x117c6ca4f8193ea 0x1eac546846708de 0x37c06a87f71a76) (w 0x3e1e75a88649b2b 0x1fdc21387a9188e 0x2406f80d51b2a 0x2192623c50d1e06)) (q (w 0x344e58d885f1a26 0x1eac6898f5f1ec9 0x1ea2623cc471022 0x34ec28b891d1882) (w 0x365606f80d51a27 0x3e2600580db19ed 0x161c43289351d69 0x161e158850d1f12))) (q (q (w 0x2c06d80d11a25 0x33dc4c648659b2a 0x81422f846f0fce 0x10c06f80d514f2) (w 0x21942338c470012 0x1f9c22f85868fcf 0x161e432846704d6 0x34ec2868f4d1f0d)) (q (w 0x109c00580d510b2 0x1ed2213c587010a 0x109e21382f785ee 0x11bc3d98d8b1b35) (w 0x3d846238009084e 0x161c7b584268b0f 0x35c67b8ef0884f 0x25e467b458781c2)))))) (q (q (q (q (q (w 0x8b42fd8c228fcf 0x924102817b037e 0x2b1444b8b39060a 0x1dec3c683d30596) (w 0x22e47a088c50daa 0x2c03980d30a1a 0x304c13585870fce 0x8145e48f1a8493)) (q (w 0x17943d58a79027a 0x1b547b283f9112a 0x11bc3d984671172 0x35c67b80430a1a) (w 0x11bc3d9896d01c2 0x1ecc4b6800b08ce 0x304c124846708de 0x7fa124cf61084e))) (q (q (w 0x17442d18465078e 0x2c0d98c81010a 0x3dea213c9fb1e06 0x14ec4fd800b01a2) (w 0x213c6d988528bcb 0x1794237847708fa 0x16142df84271f12 0x14ec1248f6113f6)) (q (w 0x92429d89fb17b2 0x3d6a17bc2f7084f 0x11bc3d9859d084e 0x92429d800905ee) (w 0x6fc11644279ec2 0x109c7b582f68b3b 0x2c0698ef085ef 0x109e29d89fb0fce)))) (q (q (q (w 0x11bc3d9896d0015 0xbdc4fd842708ce 0x237a124c53b0492 0x288217bc045007a) (w 0x214005804304ce 0x92411d8a850ed6 0x346c67b42678a72 0x1ed43d9846f157a)) (q (w 0x1ed440889ff084f 0x2c7441845e584ce 0x7fc102885913fe 0x109c005803d0086) (w 0x17da133c2670bca 0x99c213c083010a 0x2a133c5390492 0x99c3d9846f0b0e))) (q (q (w 0x2c06b8b988b0f 0x161c20c894d150a 0x92429c8267084e 0xb8468588e484cf) (w 0x10c06a8699135a 0x161e11d800b008a 0x161a2f2c8cf1175 0x17bc53048539eb2)) (q (w 0x2c46189fb1eca 0x92413388531022 0x10c62a48539eae 0xe32432c045007a) (w 0x7fc2ee859f0786 0x160410b85b5035a 0x57c18783110292 0xa142fa8265120e))))) (q (q (q (q (w 0x2c041808504fe 0x99c7b0885310ca 0x3dfc5da43c38492 0x130c77e84c11dca) (w 0x1a5c54687110dbe 0x36bc3d9846f0f3a 0x13dc221845e90a7 0x16cc42984190982)) (q (w 0xf402180d70b3e 0x20443d5800b008a 0x99c7b0850d0b0e 0x1792221c3c30492) (w 0x1f9c2fa8f650bf2 0x110c0048083010a 0x17721e1c3c30492 0x85c2da88ab07a6))) (q (q (w 0x57c18781490b02 0x17e41438265120e 0x17d413f82851eca 0x21940058083010a) (w 0x3d8412482670786 0x99e09887a48493 0xf0e4038a890ff9 0x110e77780d51ee5)) (q (w 0x3b6a2c3ca7709dd 0x3da42f2c00b0192 0x926124850d1b1e 0x10141fe47e78f82) (w 0x20465a182b687fb 0x1b3e36e86cf060a 0x2732429c5090f65 0x214c3d448958c8e)))) (q (q (q (w 0x22ae50c87b290a7 0x3b3c461c1370235 0x1c00288d901e2 0x273632688d8935b) (w 0xa14365821d0d25 0x1aa4183814b0daa 0x2102349c1a10c8e 0x1aa66fc88010a16)) (q (w 0x27fe46c85291aed 0x21cc3eb8b3b10f5 0x2cec3e14abd90fe 0x263c16487f50fe2) (w 0x2cec3e546938d26 0x1a4c41e8839106a 0x2da46f68a81157a 0x1eac46c80e30f66))) (q (q (w 0x273400289ff037a 0x38c4fc8137023a 0x6f646c8a6d00d2 0x3454327818b0435) (w 0x140b38da70402 0x1a407188d9000e 0x6f429482ea8d27 0x29b44fc88d90d26)) (q (w 0x1f0459d87a4837b 0x1a4e50e87b90f7a 0x14ea0dec1bd10a5 0xe144fe8ab7066e) (w 0x122430949ff800a 0x23645398cad1b9e 0xf2a55ec1bd139a 0x236259dc37b144a)))))))) (q (q (q (q (q (q (q (w 0xf9c59d4b99948e 0x14e455e80071732 0x6f419a846311b2 0x2ed60b38e329677) (w 0x2e9259dc0051676 0x291c22f8463081e 0x3d4c3e24bc991b2 0x83c3b24c239012)) (q (w 0x211c4248d3d0b4e 0x2112611cc230a16 0x1ec2623c8050a16 0x1d9262ac7a90a16) (w 0x201c2d3820f13ba 0x1f323b2c8091016 0x308c3b2850b024a 0x2cee59d8c548ecb))) (q (q (w 0x1db43df8d3f19ad 0x21f2611ca030ef6 0x1dec3b68c230ec6 0x29344404c239406) (w 0x294443b48819b86 0x8743e088811846 0x28fc6eb8285050e 0x2e641f3837b0796)) (q (w 0x236429c8abd139a 0x118c2338a4907f2 0x204a43bc1bd066a 0x1d9662389950eca) (w 0x202c40389dd19ad 0x212c69e8cd6947f 0x1db451f850b108e 0xa1c4408a030ef6)))) (q (q (q (w 0x59c67c8283043a 0x236423384930eca 0x1d9662389cd132a 0x28fc310850b1a79) (w 0x1b5436c876d113e 0x22064ca855d11d2 0x28fe404850b1091 0x36479780810181)) (q (w 0x204a526c311023a 0x274c51f8c471102 0x8741188287149a 0x9401082850506) (w 0x2f243b28463004e 0x6f44e68b3b10ee 0x2f123b2c539157a 0x21de003816701c6))) (q (q (w 0x236451285270235 0x118a440c877000e 0x2f144408a4d804e 0x6f4003876501c6) (w 0x1fca3b2c539157a 0x20ee528883b140a 0x1d9646c864f0ec9 0xce420c853d0ab1)) (q (w 0x6f43b2816d1692 0x106457c8bc88ecb 0xe04504488191b2 0x1d94440853b1792) (w 0x3bc5684a05837a 0xafc2db4a0991b2 0x36a22dbc27f1ba2 0x29467468285057e))))) (q (q (q (q (w 0x65c31288a903d9 0x118c1438d0b08ce 0x58c01385b70292 0x3a341078a510296) (w 0x28fc4ca88130aba 0xc441c08a09188e 0x27343238a051792 0x6f43b288810a76)) (q (w 0x2f140d98cd88b6f 0x1c2db81671792 0x6f43b288810a76 0x204e16588948b6f) (w 0x20f43e5829d1075 0x227c5a7483b9026 0x287432383090db2 0x87413f82870f82))) (q (q (w 0x46c233811d1076 0x3c44512825108c6 0x2be407180cf07f2 0x16dc43b8a1d1792) (w 0x22044e6800711b2 0x2f222dbc1bd0eca 0x220429d85b71712 0x9122dbc1bd0eca)) (q (w 0x5140a1828117d2 0x123c32785830c6a 0x5b45d183390aae 0x6f43b288810b6e) (w 0x6f64e6800711b2 0x10445d245b79156 0x2364523845f08c6 0x1ea428287b48c6b)))) (q (q (q (w 0x26b23b2c1bd0a0b 0x2734034883b9c36 0x6f44d64877837a 0x218c48688609103) (w 0x211c4868848912b 0x211244ac8950a06 0x2252454c85f0a06 0x118c5348467053a)) (q (w 0x20ec46c802504a2 0x14e42db87ab1436 0x6f445489cd14ce 0x19c53589ac9077) (w 0x6f443b883b02ce 0x292241dc7650a72 0x21de0038cb9084a 0xc2436d89a71e3d))) (q (q (w 0x46c534811d053a 0x299c46c864716d2 0x16dc43b88a9139a 0x22563b28a1d037a) (w 0x522486c0071941 0x293c11882bf03f6 0x220444a8da719f2 0x236441d890d16d2)) (q (w 0x6f44e68007000a 0x28223b2c7650b6e 0x212241dc31106fa 0x26ea281c8630a06) (w 0x29ac14e8c85004e 0x46c4408a69023a 0x299c2db88d916d2 0x22560de86a9139a)))))) (q (q (q (q (q (w 0x17bc52781b91b51 0x2dcc535828504a2 0x22546eb8023004a 0x273400288d90f56) (w 0x16dc31a883b0a06 0x29ac4404895837a 0x22a444a816700ce 0x6f431a883b0d52)) (q (w 0x166a31ac7650b6e 0x1b6c4d38d590b4a 0x287414382bf0612 0x4746408283050a) (w 0x140c08d88811a66 0x243453386a91152 0x1d9431a853b10ee 0x273400380050c8e))) (q (q (w 0x236432785b7037a 0x142aa8e1c8a07 0x1224212833902da 0x1c0de88d91746) (w 0x193c2db85031692 0x232473241bd91b2 0x6f446c82f70c9a 0x6f400545038a72)) (q (w 0x140e2818a6c8aab 0x6f4005823d14c1 0x8f420f87828b6f 0x14240058809100a) (w 0x1b432687b3132e 0x140c0de8f790b6e 0x29b40de82f711b2 0x14263268b028a07)))) (q (q (q (w 0x23644ba84c109c2 0x289c20c8bb3037a 0x1eaa2dbc419037a 0x3d1c29c46358406) (w 0x140c20c88d90b6e 0x16de02083ce8a07 0x1d843bd8e290605 0x1b6e3a2873d0dbe)) (q (w 0x288a3a2c5030a09 0x1d961f380ef0822 0x17da3c1c489120d 0x2a41dc23d083a) (w 0x140c455883b154a 0x14a446c4881837a 0x18c08d8881112b 0x22ac0de883b0016))) (q (q (w 0x17d2440c7450a06 0x107460d88dd0f06 0x193479588d9047a 0x236444085390eca) (w 0x1d1428188ab037a 0x2a0440987ae8e8b 0x1aa408d8043023a 0x399406f821d007a)) (q (w 0x107400588d90c9a 0x1aa40de88ab144e 0x3dd23c1c5030e8a 0x6d471f81ff008a) (w 0x14e42f78a6100c2 0x289c20e800b0f06 0x1d1435481bd1156 0x169c3b345038a06))))) (q (q (q (q (w 0x1d843c68f388d53 0x11ec3aa8751113e 0x169c2ae89b10e36 0x104c51147458a5e) (w 0xfe456d4413945a 0x2b940ab861f062a 0x1e4c39e876d113e 0x1d562ae852f0f1a)) (q (w 0x103c1e0c3c10981 0x1e0e1bd84128ecf 0x1e0c63c84e31731 0x155420d896d144e) (w 0x155642981bd11b2 0x1dec3c1cd3f0c41 0x15562aa85048f27 0x39c7af80ef18c5))) (q (q (w 0x6f446c8985081e 0x15541c388530a06 0x1d563aa8b9a9027 0x138c2708a2d0625) (w 0x204e42988d91026 0x212a1c1c3830981 0x142c423484b8a16 0x212c405450b900e)) (q (w 0x26542fd89e09097 0x220646c84670922 0x26542ae85fb0e7d 0x220423183150c9a) (w 0x6f446c8a2707f2 0x212c2978a3f10a6 0x204c623850b0a06 0x1cfe2fd87548a17)))) (q (q (q (w 0x236460283e716ad 0x155462a85030a76 0x302285c5050a16 0x27140ab45558882) (w 0x6f44bc41578b4e 0x204e285875581c2 0x57c67f484b9156 0x117c53082850a4e)) (q (w 0x6f446c80850106 0x212c28581bd0016 0x1e042948a3c82bf 0x18c4b8811b008a) (w 0x6f446c815f0012 0x280a0afc50b0a06 0x1cf42ae85471996 0x142e36c889f0daa))) (q (q (w 0x251451380851b35 0x6f4281881302be 0x2a946bc415f9bda 0x22ac3aa88528a07) (w 0x1cf6787853c8a8f 0x307c39e864f11a5 0x30d4248848f148e 0x250419983cf0082)) (q (w 0x151c0af81bd11b2 0xe3a39ecc550083 0x253439e43838706 0x1060208a63037a) (w 0x30d20dec40f01dd 0x10439ec3e7148e 0x214c0af8c5511b2 0x291c2088b129027))))))) (q (q (q (q (q (q (w 0x1d54409484b81de 0x57c46c873d14c6 0x1902020c5470082 0x17a20afc647137e) (w 0x188c57c877b07f2 0x151e46c8467148e 0x117c3b683f90ec5 0x14ac08e83050daa)) (q (w 0x191c11282cb0a8e 0x151e14785fb11b2 0x291a1c7cb47071d 0x1cf646c85e986f6) (w 0x1d56260845b0791 0x2a39ecc550e7a 0x140c1bd88d90826 0x1cf462a8aa517f6))) (q (q (w 0x2e641e0473d90a6 0x315446c873d07ce 0x315446c873d037a 0xdf452343c190a6) (w 0xf061e085048e7b 0x11721d7c3af1cc1 0x1384271851d1466 0x11761e08c5511b2)) (q (w 0x3154270c93f11b1 0xf06429845d0782 0x141222ec7050f49 0x34fc4a743c18782) (w 0x1e92282c64709c7 0x1e9c16d85050256 0x236424984671027 0x46a429c3c1019e)))) (q (q (q (w 0x2c07180cf1a3e 0x1f0442984190706 0x27c453183c101ba 0x124c02087ad0a4e) (w 0x74c025438391b2 0x204a429c59f0762 0x2be420c83c1019e 0x291c46c849308ce)) (q (w 0x236402084930f92 0x1fd409589b89027 0x38c0678885107a 0x29143ee8af90832) (w 0x1043e487ad1026 0x236424484930782 0x23621c1ca630706 0xe0e1c18a63146a))) (q (q (w 0x1412409c0411d4d 0x21f2282c11d05b6 0x1c242d385310812 0x157434a815f0dc2) (w 0x185c0af85ad0c2e 0x1db444f87bd0f06 0x2a6c16d86d50db2 0x120c25384490c8e)) (q (w 0x102608e850508f6 0x169c16d85fb02bd 0x1f5c3ec87db08f7 0xf0409c811d0812) (w 0x4dc3d38a7311b2 0xf0446c852b0c9e 0x236452983831026 0x34fc0af44098f82))))) (q (q (q (q (w 0xe044294483823a 0x169418983c101c2 0x4dc40982db0906 0xf04295845f081e) (w 0x120e1c1840911b2 0x1fcc2a380e30fc5 0x4dc02087ad0906 0x102446c852b0782)) (q (w 0xe0c22f84190706 0x298c3e088d914a6 0x1026679845e8707 0x24021c1c38314d9) (w 0x4ac3d344839be6 0x13cc4de83ca8a0b 0x14e4581841d08b6 0x2a6a1e5c3c11282))) (q (q (w 0x191c08e81390f92 0x151e1e0804111b2 0x1fb42d3855d1391 0x270416d8eb10fde) (w 0x328a3c1c6471a7e 0x320c19a800b01b6 0xf04020806d18fa 0x2c64188168fe7)) (q (w 0x17cc10e80870906 0x270436a85f90d7a 0x3ac4431854709a2 0x47432786470fe2) (w 0x1eb409c89f1026e 0x30d429c80410782 0x21e46c852717f6 0x1043d58c830015)))) (q (q (q (w 0x55428588e88907 0x21c3dc80410f5a 0x1eb409c89f1023a 0x149c61a80410782) (w 0x2494441408791b2 0x21c433887f0fea 0x193c60d84831436 0x2fec1e08137023a)) (q (w 0x21e1c188d90a4e 0x218c241c4d10f05 0x3a2c3be450b8fe2 0x1ee42ae85a71a7e) (w 0x142e46c864f0a16 0x142c3f7848310c1 0x1f04241c8d90c9e 0x149c4f88c35010e))) (q (q (w 0xe0c08e81370272 0x236402083c10f5a 0x306c290800a810f 0x23641e0852b17f6) (w 0xbac61b800a8a17 0x27e4452477d8782 0xdfc3be85390a12 0x142c2448a470796)) (q (w 0x21c1e088d90706 0xa3c282848286ff 0xf321e5c0410f5a 0x10242954483897a) (w 0x21e1bf88d9010e 0x370a1e5c3cb0f49 0x193c31186251b56 0x35943d5440991b2)))))) (q (q (q (q (q (w 0xf041e580cd0f72 0xf021e5c8d90c9e 0x1d441e544bd8236 0x193c75b84090ef6) (w 0x1043d689f10a7a 0x124c3f987c111b2 0x14f475b808708ce 0x2364327838306fe)) (q (w 0xdfe60d800a810f 0x191c69f8d7b0f4d 0x2c1be84128797 0x104e20988d88813) (w 0x1426005808508bd 0x142e1e08c1917f6 0xc0c0f88155131d 0x1e0e32386df0d62))) (q (q (w 0x17e43c187871d29 0x36c06480830bea 0x28741e087ab0016 0x2c06d8ab68f07) (w 0x13422d87830a76 0x12f451e8a090792 0x1224233864f0e7a 0x27c460c877d0a4e)) (q (w 0xe0c043850b0926 0x236402083c10f5a 0x103c5208502810f 0x23640438a5308be) (w 0x1d5222dc38317f6 0x21c529845b0bd2 0xf32043c38311b2 0x2a08cc3c10232)))) (q (q (q (w 0x12f629c845b85d6 0x9c07186cd0d25 0x116c0058069079e 0x4e408c838501ba) (w 0x2364070864f023a 0xe0c04387b31432 0x37472c45038782 0xf0407085030d27)) (q (w 0x21c3d98a190706 0xc9c2858b24810f 0xc3446c87b3091e 0xe0e5318a19010e) (w 0x2532247c3cb0f81 0xe0c1e0830d1792 0x142e5368503810e 0x23641e081371d15))) (q (q (w 0x1cf616d8a1e8d9b 0x1b345068c27129d 0x47432380a108ea 0x1d5602087ad0f66) (w 0x1aa41958c7d0f8d 0x1f5c3ec800b0faa 0x1f2408e85030eaa 0xe1425e80410272)) (q (w 0x38406e845b0232 0x236432780870706 0x1aa63e083c10a16 0xca41758c7d196d) (w 0x142c04383c10082 0x11d436684e28eab 0x57a271c11d0c8e 0x11ec3e1415f85b6))))) (q (q (q (q (w 0x138c3eb87db0fb2 0xf0409c8137023a 0x2f8c36a447b91b2 0x21fc44185470a5e) (w 0x11ec44287f510f2 0xe14354853d0eaa 0x193c3d9811906ce 0x4dc281850b0706)) (q (w 0x23641e081390f92 0x37425e41198082 0x29ec3aa83c9070e 0xf0404383290706) (w 0x3741e043c98a16 0x12ec581447b8706 0xe0c043830f0a72 0x3745b243c98792))) (q (q (w 0x236429083c9070a 0xf2628583830782 0x3741a9894b11ad 0xf0446c84bd8a56) (w 0x4642858087061e 0x120a1e4c3c90706 0x14141e54483937a 0x236427284c30792)) (q (w 0x38c41e43cb8706 0x22143fa80a1193e 0x1f241e5885b1056 0xf2428183c10082) (w 0x1e941c188d909ca 0xc3c1e088d9097a 0x4642858383010e 0x14ec5ab84828797)))) (q (q (q (w 0x11ec295852108b6 0x37b41e483cb0e0a 0xc341c1850b0232 0x21e1e088d9010e) (w 0x1f8c41b873d1071 0x21e4e680868233 0x1ef20afc12b02bd 0x21c46c8a6307de)) (q (w 0x1f24282848e8707 0x21c1f3884a8793 0x225404343cb91b2 0xdfc06f8ca488f7) (w 0x10445fd83c10082 0xf9c0778a470826 0xf2c29c88d9010e 0x12ac3a2437f94c6))) (q (q (w 0x1efc69f87b90e7e 0x3adc3e087bb0f6a 0x298c1f7837f0a7a 0xf2e1c1808711b2) (w 0x17ec39f84a902ad 0x1f443eb87db0aba 0x3adc1e987dd0faa 0x21c46c83ef0a7a)) (q (w 0x55e531837f0796 0x55c53a83c516d1 0x298c04383e70706 0x28643d983c111b2) (w 0x23ba0abc8d90c9a 0xe441e8437f8362 0x1064529838e8707 0x55c04388d906b2)))))))))) (q (q (q (q (q (q (w 0xf2e07083c086b3 0xf2c209cc8b0015 0x37b43de448381ba 0x29d41e487a4891f) (w 0xea42728a5306a2 0x21c02088d90986 0x2da2020c35902ae 0x33c3d343c99a2e)) (q (w 0x169c2fd87a502be 0xf24128415f8782 0xf0446c83cb02be 0x1f0440981570f76) (w 0x1041c7841b0f7e 0x123c1ac8157010e 0x57e27080868083 0xf9c1898a470ecd))) (q (q (w 0x57c04388d907d6 0x236432681570082 0x27e41e0404194da 0xf0406e80e10016) (w 0x1060ab804108f6 0x236429285290905 0x298c53680870782 0x2fec279800a82af)) (q (w 0xf0429285291836 0x57e0ab808711b2 0x2b0457b841515fd 0x57c3d98a19070a) (w 0xfac1f783e70082 0x57e04388d902ae 0x14a408d83c508c5 0x21c46c83c10a4a)))) (q (q (q (w 0xd660ab8a190f66 0x2c034833713f9 0x14ec52980e118f2 0x57c1ac838516ae) (w 0xfbc1f380410782 0x21c46c815707d6 0x31c13180948083 0xeac2cc40878182)) (q (w 0x57e28287a482af 0x21821acc0411171 0x25844be84b31e4e 0x4843d3438f8082) (w 0x1eb44f883048783 0x1ff454888068793 0x10425943cb9002 0x1f4c3e7880288f7))) (q (q (w 0x16c4ad44839df2 0x12a67b78842891f 0xe3a255c12910d5 0x4a440044bd96de) (w 0x138e4968a8889c3 0x1fa2279c0411665 0x1fa2281c7d10256 0x2a22282c8010242)) (q (w 0x85c3d5450b8e42 0xb8c75c8de68a43 0x29dc27a45478082 0x191e5d08537075a) (w 0x104703809d1125 0x1b360208b1c8d53 0x1cfe186830f09dd 0x1eda3a2c1011a61))))) (q (q (q (q (w 0xb2c2a3426784ce 0x39144b08bb68eab 0x1d9e0208ab5151a 0x1abe02081550d5d) (w 0x161a3bec4e110b9 0x161e5d08537075a 0x19aa3aac4c30ea9 0x404645466b8082)) (q (w 0xb442a34101867a 0x3c8430b8b6a8a8f 0x185e02083dd0f2e 0x1ed23c1c72d07e9) (w 0xfe425947558eaa 0xfe423d44b388be 0x2db418a8bdc8f0f 0x1d444d38d2d0b1a))) (q (q (w 0xf743c6879512f6 0x1e561b68a1f0b4e 0x9fa080c10108c5 0x10407d47c78552) (w 0x1f3e498895481f7 0x13f6093809d09f9 0x22223edcd4f1011 0x33e43d547f38082)) (q (w 0x205e76a886c9027 0x212e42083dd10c5 0x1e5c3ec81271011 0x1c6a429c041151a) (w 0xcbc53a485b86da 0x1043618110865f 0x220604680c090fb 0x22163fe83dd1011)))) (q (q (q (w 0xc0a444c1b50f55 0x2b944024893841e 0x22964c387aa912b 0x225a454c7c90611) (w 0x2a2443f48978082 0x254449688ab909a 0x1f241848c710daa 0x13c2464c0410986)) (q (w 0x14b442d48d38c9e 0x1e341fc87511606 0x20e416d81190cd6 0x46641688370fc6) (w 0x236602087c916a1 0x3ac46388e9f1d99 0x2cfc36b49258082 0x1f6414e8a9b128b))) (q (q (w 0x252e02088830fe2 0x252c1078945060d 0x33ac54749458082 0x2e8c4b8494b8082) (w 0x169c2c88ab492ab 0x3a1c16d87ef06da 0x8143d58cef032e 0x23244928eb10586)) (q (w 0x16460208d4511b2 0x5a46ec825b05c1 0x1fdc4a2425b8d32 0x1a64161825b0f56) (w 0x306c5d1823b0016 0x46427a89550b22 0x148c261875511a6 0x164212dc4f10a3a)))))) (q (q (q (q (q (w 0x13d412d85391c36 0x130c3aa88d30232 0x96e0af84f10a46 0x124c5b48c8912e1) (w 0x148e29184f08b23 0x12f602084bd1569 0x84c3a98d2b0e35 0x25441b68ab51e42)) (q (w 0xb6c3fa87ef05b2 0x12f46388eb11d0e 0x10427884c31a8a 0x118c2a68e64897b) (w 0x14fc25e823b050a 0x3c6a25ec4f10926 0x117c1fc894b1b7a 0x13d429184bd0a72))) (q (q (w 0x46412d85910926 0x130c27888d30eaa 0x20243c7873c897b 0x148e0208121100e) (w 0x2a443a985f91601 0x1cf61b68ab51e42 0x148c3f287ef0fe2 0x148e020811d1a8a)) (q (w 0x3994013854d0679 0x148c11d828508c6 0x96c2498591097a 0x352c3aa84c30232) (w 0x28e208cc8d309e2 0x46412dc311087a 0x12f63aa87ae8233 0x22a221ec43d1619)))) (q (q (q (w 0x10440786970dbe 0x29ac5268a5e8a47 0x4e450d85230b23 0x24941e44523823a) (w 0xfe42618a8e8793 0xeb41d289730fee 0x25cc3d585230082 0x147c27a83ad074a)) (q (w 0x193c28f845f09e2 0x464323843d097a 0x6dc209451f89e2 0xf22209c0db0b3e) (w 0x1046a286970dbe 0x37c71e811a8793 0x36c20984930792 0xeb41d289730f56))) (q (q (w 0x32721e4c4f109ea 0x167c0cb8cdb1436 0x25cc3fb87ab0c9e 0x13d41d683a5097a) (w 0x10408c84f1087a 0x12f432783c90a47 0x147c2788119087a 0x104c249815e8793)) (q (w 0x12f428f83c90a46 0x10f427a83ad074a 0x381208cc4f10232 0x4643da43c985ce) (w 0x104e020873c8233 0x10f63f28a6f0ff9 0x13d63ec828d1051 0x1aba28fc9230791))))) (q (q (q (q (w 0x193408c452380b6 0x142c620411989e2 0x1edc3d887a90f76 0x193c25e80cd0986) (w 0x102a278c7b50232 0x5b4535450b88ee 0x239c0218dba8c8f 0x1e3e548886a8e7b)) (q (w 0x4043fbc23b15e5 0x208c24788028203 0x31b2247c04110d2 0x194428ec51d177a) (w 0x28ba464c11909e2 0x24743b083f505fe 0x1d461ee87590ea2 0x302c51784e30ec1))) (q (q (w 0x1d4438d85330e76 0xdb43ca83dd05aa 0x20b441b88391066 0x15e439b44e38a7e) (w 0x23f408281ab0c62 0x17bc49582c10672 0x138c22f81090bda 0x41626185df0c9a)) (q (w 0x24ac39bc33911f9 0x193427181050c5e 0x163a082c4c30bbe 0x3a6a3a8c8471dc2) (w 0x5ac2ac475982c2 0x41449587958672 0x1d542ef84c309c6 0x464464864d09e2)))) (w 0x4c45ca866c820b 0x210c424881d0f9a 0x4e38082 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2877899250978160459782),(25,614085966194338458519625531423),(31,96768768655499),(32,95),(46,2877827193384122531846),(47,215425142586378732116673421322),(58,34155733450810477590773809),(64,116560246309013),(67,65289816399338940839116936),(68,10183021592041931055122),(73,7969952807730373927048),(77,15089576277628300705802),(79,963870386016215063),(88,25993897478173524536410118),(116,102265185861767),(118,119859250970780),(119,123709286916303),(125,3383355),(128,2776773569897598983928924676465158682028794013),(130,4929204959449361996516179406348379),(140,8966113035201688486044),(143,8264843959342521901081),(145,711654513232846881),(150,106394622395748403294994464),(160,222104838832168),(167,31131758528153741401669642),(171,1058470171273437386),(172,14462490573459618586630),(175,10470228001),(198,7933032294136094507143),(211,32038452901873012317683722),(222,8302021239699354034383),(228,47189460052425859839010432891090108445),(231,833264349233897640),(236,129206173704365),(239,16108069005),(240,8707655931444491026493),(251,100067437764751),(253,833262149740863630),(266,4132304886632685076520),(275,2332742040212997880927001661210630),(276,13651113095329265180691),(278,34456378341592113233592338),(282,102816485367922),(289,8929070911221921120426),(292,74961887142613322434355294),(296,123709488152729),(301,14832820437),(307,15033630753),(318,851280947035127974),(346,1414163272303001642),(347,172627352576050),(348,3947873480190300905486),(349,1414189110826254383),(358,1414224295198384181),(373,1040445877024710791),(374,1072111691360831840131811246127),(375,10551947470165694996494),(379,1035945575932059782),(389,220457719136328),(402,30830707804499984368852998),(407,968386083560824967),(415,38884584370724171464149310769110007942),(428,3383358),(430,114910240514182),(431,1094503917571219657),(432,6789158511833712328838),(444,465561775549407417097021457150760446427167),(447,69520134529876093897367686),(449,70730204160229230425260170),(453,1058470171944280203),(455,126039372185942637794705468),(463,1558298803491717149),(471,7896026205551489114135),(480,10469253151),(481,104580717400720310513917982),(484,1441214007192444960),(485,579421832443497143635309740062),(497,3542153209056389070920),(502,1085481323139809415),(505,131956429430990),(506,12987016787981905813536),(510,34759827421229969580310534),(516,71032693905580366274576518),(517,34457559077345613054541842),(521,73446412987685124493140030),(529,8929215044004330766538),(531,16309305491),(536,940870701837821535947617566792),(537,3579091737047298670621),(539,96218006151325),(542,104579684166878301086433358),(543,7859263338288086687922),(545,842260000730259489),(557,8523332624586430890122),(558,123709622419480),(573,190221686366290),(577,123155906756641),(578,36271058496239748084465688),(583,569520124632499810040642142255),(587,119311441690777),(590,136903761952921),(592,14832836817),(593,1117015867454570701),(596,1008919576832491553),(597,1053965465220816927),(601,12766119794730330718299),(604,846779546028318867),(606,133605495619770),(618,1837521980522823709),(620,14315218390085811142728),(624,981871586695659553),(625,4868332964280395761704454691864623),(627,121510733349021),(632,73451135926196073838338254),(633,2842686),(634,1080963976328511545),(636,522470889196339260),(637,12987624806367529459744),(638,279803768724178321057532600345),(639,29319845686886377241960470),(640,12618090910408166268998),(641,981870490875019297),(642,981871590655082529),(643,56831271426894235342291427456484769871),(644,118761685336198),(645,2454453841690544221455374980022290),(654,1040455223813529757),(655,1715933584462045216),(656,132503030833198),(657,31132754719893763979034655),(675,1094425293093298205),(676,891425031574052344718489354278),(682,7969952822572371615880),(694,36271648864101102483046444),(696,1121528813870399654),(707,73450914551758039910400206),(708,940939005888312295069405642795),(712,73450730016758358320013486),(718,282266651374322594358569009170),(728,33853944816841031007174696),(731,936862535571259531),(738,299615645240557876847072182304),(744,129207784317098),(745,129207784300683),(754,716148216047607841),(756,8302021240799134081227),(779,36574175489441683510779966),(780,940945655496914586780666634288),(794,93469629595694),(803,1094501715594895495),(804,28454928446),(809,213856219643910),(810,4280153591239116816464),(811,16643465271),(812,213308745809960),(813,34456525915544702910005266),(814,222652312666118),(815,224851335921670),(816,224853617901608),(817,3449143),(818,34155991687202664580775968),(819,3579091739247529934880),(820,3547451),(821,34156102421726247030218812),(823,1666430276136091730),(826,240188780772735502077600727071),(828,3547417),(830,3416349),(831,3514653),(832,3383583),(836,3514655),(837,3547423),(839,216057524879400),(840,218256548134952),(841,986402128586334346),(842,213310893555784),(843,28991799358),(844,103366643826827),(845,3186983),(846,282281158557949450902709796903),(848,3186987),(849,55497418992198156086805039802011418694),(851,3350827),(852,2287666511356344131609),(853,1116992773615460380),(854,1364647868610920486),(855,3800308532600788828174),(856,3547439),(857,4280068013498871275549),(858,3186995),(861,3350835),(862,3383607),(863,3039543),(864,34154183771167204275593238),(865,10588710352276196474902),(866,3547447),(867,36269877760486248263516184),(868,3350841),(869,3383611),(870,3959816224),(871,15791237119916072460320),(872,1711434386572542012),(873,1288077325875019807),(877,108505556931442742800089136),(879,3547457),(880,3187043),(881,12765628834200420605963),(882,3187015),(883,27506272503542194532073478),(884,3252585),(885,222656742391880),(886,224306009833544),(887,3285329),(888,179775788908616),(889,25994783138088232987738118),(890,32039633624114613744893962),(891,181972664418344),(892,3318091),(893,17531343052985563827470346),(894,3023183),(895,12802463769505168965646),(896,3481935),(897,3514703),(898,123709622419609),(899,3318099),(900,3187027),(901,3318109),(903,3383639),(904,3449175),(905,3514711),(907,172627352576042),(909,1630365194696540234),(910,2842911),(912,3514715),(914,29017651170518961222123548),(915,133056746512523),(916,396364600662482975),(920,34156139337732942140399648),(921,1824024375511933004),(923,1044962121572802695),(926,8965964399369407144070),(927,123160135155913),(928,3449191),(929,3481959),(930,995391735587905682),(933,3357676760020258635807),(934,297137346941367964621597106216),(936,109416642166234889975349290),(937,3416427),(938,133605495619643),(939,3481963),(940,1121523314097250473),(941,33853797224878442478633000),(942,33853944816845430664527921),(943,1121531013698519208),(945,1666398390298755122),(946,1094498418939273423),(947,36573585126058086793216031),(948,103915594293390),(949,1099011914909311159),(950,3383667),(951,932341339932188806),(952,3449203),(954,36272091640008665385730100),(956,109412615340170),(958,1008926173902356513),(959,299616551934922590019721297952),(960,73148498426729119146459270),(961,15348200029416728420384),(963,190229672329307),(964,36574286196933771651694654),(965,126455515504777),(967,579423641773645631237808316478),(968,100617260490887),(969,1855616095504629816),(970,1040455773166362759),(971,4169401060405654708286),(972,136351858475181),(973,522476936711864382),(974,28186492990),(975,11806195462790361382941),(976,34760417753075723381891134),(977,517290344560671890502310452308502714417192),(995,136901480038553),(996,136351656902713),(999,15385678985515638423611),(1005,1080992564033462302),(1011,9150620989088540139614),(1017,8377170021389043374715695199281226),(1019,9187573047676185829559),(1031,12215238719),(1032,1414230892335292473),(1033,100617260425262),(1035,1080992568462647392),(1036,9150639005139001606187),(1039,3468267135425726201894),(1047,8265105217604838694970),(1053,1094498968694874259),(1061,8855419053355559501905),(1064,1008923974476701785),(1065,594258977035104407958980255806),(1067,9150666047630171045977),(1068,63),(1069,13355951674954057736271),(1074,132506923163787),(1079,5030636812392517770641665379778620),(1083,1089990971021189255),(1086,18740416487081880051769366),(1088,7969714102104837218440),(1090,8855364983771751915550),(1091,11677868081),(1092,129204093018158),(1093,175925820325920),(1094,113813011112078),(1095,257522661627055268493342933030),(1096,2629919),(1097,11806425148020893351983),(1098,886434587192676242981432901662),(1099,34088887386144),(1100,1292567181942718496),(1101,1094503917571096749),(1102,1292567181674283040),(1103,3449209),(1104,3088705),(1105,1094503917638443206),(1106,1044962120432017454),(1107,3383599),(1108,96723215973969593140379680),(1109,104581234035681554105860187),(1110,1585320401054597151),(1111,13872496542763753201752),(1112,2892063),(1113,355810211233259542),(1114,28723363902),(1115,3468267126628559273998),(1116,27716730942),(1117,4464634535077439062072),(1118,3088695),(1119,36573880323514957748928556),(1120,3579078221850369851423),(1121,123705729720462),(1122,3579091737048506679328),(1123,34760565381074805980643366),(1124,614091710363206884592988119246),(1125,36574286196931022201487422),(1126,1058466873409683663),(1127,12282380345),(1128,1117024664621293736),(1130,127008023109774),(1131,977397681265098894),(1133,36574175471425634928410672),(1134,133603012305043),(1135,8486466158039661658246),(1136,1058448728514674830),(1137,91277699689437103546294314),(1138,133603213639863),(1139,1094478076094898346),(1140,1441214006924009504),(1141,10588710347877613125646),(1142,1080949679992578107),(1143,8486322025257252274310),(1144,13208693013371295645766),(1145,12483739711),(1146,1040440377856114857),(1147,11142315338119512449038),(1148,15032655903),(1149,111225640025567413313937456),(1150,1044962120431952007),(1151,1094477525801844870),(1152,1396182408629731366),(1153,133605831139541),(1154,175925820325936),(1155,136355885252793),(1156,13577348635934796931113),(1157,14430118089),(1158,1089990971020664967),(1159,232751467506954641783738589198),(1160,2629947),(1161,3578934093467349237791),(1162,1044962122311065775),(1163,299616249703467686362427654176),(1164,6752269527285920596104),(1165,1441184870067208224),(1166,3514721),(1167,2892097),(1168,3579078221850168655904),(1169,3121473),(1171,120407060529286),(1172,14698127494),(1173,12550643846),(1174,3383643),(1175,2892123),(1176,3416379),(1177,2580767),(1178,86320656105530),(1179,4169455099202062680104),(1180,1414193508939948087),(1181,10671595654),(1182,3099395317540793450536),(1183,1013431426891784399),(1184,1040449725382910154),(1185,23879015370797896138219534),(1187,3481903),(1188,67705712620638843091812430),(1190,14698143878),(1191,36574286084318489246892064),(1192,544987235649716256),(1193,2029358041783033077782),(1195,2810143),(1196,2547999),(1197,3800452647788931833870),(1198,127005875388591),(1199,9150593984536427307062),(1200,3416445),(1201,128105185640615),(1202,1117015865104793657),(1203,932341891634380959),(1204,240188780772721977534689181728),(1205,842267148361449518),(1207,102815008637062),(1208,12550660230),(1209,1062978718233223343),(1211,1094504467595583658),(1212,120407194681478),(1214,3416411),(1215,1094503917571162290),(1216,28454928443),(1217,7674777888649368625310),(1219,1044962120432017583),(1220,1040432130981970062),(1221,8486484121853924925523),(1222,423372453054775325),(1224,128653330300989),(1225,13208413754460270542886),(1228,28411823012470417455759374),(1229,8633787858466026315806),(1230,8929278060856559296542),(1231,8634085096041432768608),(1232,136355885326525),(1233,8670987641972487217325),(1234,8855446081008020537486),(1235,3481969),(1236,299613227610275074523816951852),(1237,123159933321309),(1239,131956429463761),(1241,1040445877024571527),(1242,96768432914478),(1243,8634058125027579117706),(1245,14430027865),(1248,4280058990355221512224),(1249,1053962174002225353),(1251,4464580491881910616120),(1253,101716906614955),(1255,2287666513556978155552),(1256,101716906614956),(1257,6899915548466227757198),(1258,17833685210871661313736710),(1259,1918659564040838266886),(1260,32340684347767820887670790),(1261,13872496542762679066649),(1262,1116979576859156510),(1263,3416435),(1265,91277847263391892178780174),(1266,1612380482732572742),(1267,6973698010165114249352),(1268,1117021357562339383),(1269,101167352037427),(1270,101167351095335),(1271,4685796227187585439156907138277398),(1273,2287666513556441219104),(1274,132505379938511),(1275,13208332681418425950255),(1276,113810192195719),(1277,15772434571),(1278,1058466322848465038),(1279,599234011486632664189098901639),(1280,11806461176817576706080),(1281,13872496541113814548536),(1283,96217938935951),(1285,1035946125889749135),(1287,96218677321870),(1288,8855446083207043825806),(1289,3948026603128125538351),(1290,186372858675272),(1291,113810124955694),(1293,16106528815),(1294,16107552817),(1295,1711429987989159996),(1296,1117026313418735794),(1298,73148498426729119146459279),(1299,1035946125889749126),(1300,14161100934),(1301,136903627759817),(1302,123709488226505),(1303,1657386792460615728),(1304,1040449725315760270),(1306,1013431426891849943),(1307,118211594215559),(1309,121510464995537),(1310,936862535503962271),(1312,986404880519880904),(1313,131953543487656),(1315,123709622509772),(1316,118211594543239),(1317,981900729727025290),(1319,136351858401432),(1321,123709890977992),(1322,12618090910408166268950),(1323,1058442130840871051),(1324,1914089222441615402),(1325,130304208887976),(1326,1035929630799093894),(1327,8966153550553756844166),(1328,1035928531555958918),(1330,136355885252797),(1333,133603213631654),(1336,101716906573991),(1337,133605361385687),(1338,118211191816345),(1339,133605831188693),(1340,96768768688274),(1341,1058466322915647686),(1342,14430126281),(1343,136355885293748),(1344,131952805003313),(1345,10551929457416452956185),(1346,1094498968359362743),(1347,124807925784691),(1348,1558304301117038671),(1349,4464630031477811691576),(1350,3579091739248066805792),(1351,423388948615282750),(1352,3948017612972844769342),(1353,436899197137535038),(1354,27506161805062804009533446),(1355,127007620407462),(1356,130304812982440),(1357,1441185969377378333),(1358,10551974491763392094230),(1359,127008023134415),(1360,87421711630470),(1361,190222021910602),(1362,13960339595),(1363,3579082731499056414752),(1364,32039412254177976394006534),(1365,13577312604388663763017),(1366,3209985700644520198175),(1367,1085494518957400233),(1368,12987052816778052313120),(1369,8966176068551625236614),(1370,27918057534),(1371,8670987639222433071242),(1372,3579091737047298474013),(1373,100616656593031),(1375,226507180834876),(1376,8966198612941531087050),(1377,56221766037669437796352171),(1378,51681073520690),(1379,51681006338090),(1380,3579091737047298605085),(1381,3468267139824309649430),(1382,36573474423075646063656985),(1383,3579091739248066805785),(1384,114363102478471),(1385,940939013525358918276846411805),(1386,1085491219147604103),(1387,9150688574425945243852),(1388,15975159621249294188566),(1390,8486466158589753508040),(1391,13577312604388260962351),(1392,1035943925054292115),(1393,136901614297260),(1394,13208413754460270772294),(1395,100617193595046),(1396,1918682085888138297359),(1397,1121529913046130869),(1398,73450914556265487358607560),(1399,1040455772629491847),(1400,936862535235461255),(1402,8671005660219488985293),(1403,71032878418060948539039944),(1405,1080992019110232231),(1406,1058466873409683661),(1409,1117026313418997970),(1410,299616552193190518950048956448),(1411,27506272503543844001349638),(1412,11437373169657520209951),(1413,131955691233486),(1415,8707921672962785788108),(1416,100949475365906288218857546),(1417,1040450275608510671),(1418,36574286084318489246695449),(1419,15638126793),(1420,10551947470165694996502),(1421,436899197540089888),(1423,4169446097500903030832),(1424,8486515704233438339277),(1425,133605831123122),(1426,8634058125577939419334),(1427,15089828482505968271366),(1428,1842020078430904330),(1429,27448025128),(1430,102815008702598),(1431,26297235985448724523532298),(1432,8634098644228005576842),(1434,9003105606939157643476),(1435,4206335084793312657414),(1436,51681073520682),(1438,282278439840067519419345092614),(1439,126039482614137331198419004),(1440,119859250954375),(1441,12281389107),(1442,8523382168583801135242),(1444,127008023134343),(1445,423372451981025302),(1446,1950162546661457952),(1449,14020043460559512240179),(1450,1080993118353596618),(1451,8855495625552529318092),(1452,12349530163),(1453,225331384385924658206408327174),(1454,27506272508047443628711954),(1455,940869492838205937824014409800),(1456,9150679564477508780242),(1457,33853797224871843798024232),(1459,1058466873409667279),(1460,123705729687694),(1461,4169446102999400841278),(1463,14497275987),(1464,13208337187768711700559),(1465,118211594018951),(1466,207997805689110650529914150922),(1467,11806461196059500052505),(1468,1711431637659377756),(1469,1094504467595583690),(1470,1044962121573015718),(1471,12322848430735546228806),(1472,1012735900909727103666564030482),(1473,6937420966373282454330931436748870),(1474,14020642517377426006108),(1475,120407060463750),(1476,1085496717980950733),(1477,905332938857717908),(1478,1630361895557636173),(1479,198465338834984),(1480,35062427860562944377454624),(1481,35062427860563494133268512),(1483,36573585135081778856820761),(1485,14020070494803673833564),(1486,134702188298408),(1487,127008761258150),(1489,127008090284167),(1491,1855517135095595040),(1492,8929282601297611768013),(1493,12349530259),(1494,11585654290203432943675),(1495,1441218408795824169),(1496,1845914700889494800027447644577810),(1497,1094498968963309715),(1498,70729798237272470224715911),(1500,940931148387079202435282485308),(1501,1657386792259280973),(1502,127008090284233),(1503,118761685852295),(1504,32644576221327636767703069),(1505,8560329705972183711912),(1506,1089973376687325330),(1507,1089998115900416135),(1509,12618090908207934595091),(1510,1085496717980852429),(1511,136903762043084),(1512,1121523315976560841),(1513,1585320400987529296),(1514,175925820260384),(1515,162179173138438),(1516,120409073729670),(1517,4280162592940142247998),(1519,102816619479187),(1520,9799065734),(1522,842273747645841542),(1523,842273747646120104),(1524,1040434330609311916),(1525,10551960978765486727193),(1526,130306826453197),(1527,1121529911972421813),(1528,73148867582310617599099087),(1529,1044962122311327951),(1530,1058466323519676623),(1531,8929215044004330725581),(1532,1058462474557808840),(1533,118761685901447),(1534,1103511116020621519),(1535,1121523865060548665),(1536,1666395090622799925),(1537,6937391252185562137352696987500616),(1538,1058470171206344843),(1539,1040445877025063113),(1540,59485062437019035034756677438475403335),(1541,224857711607857),(1542,13208413748962376736809),(1543,10551929453568162258958),(1544,34456489031063754745643026),(1545,14698373254),(1546,819750800968704143),(1547,127006881923177),(1549,133605160050835),(1550,1121529913046376658),(1551,1058460275534569670),(1552,86441553801713007995387935),(1554,1523773),(1556,279805884528897659534250999840),(1557,1040445326933483655),(1558,1040455772629557383),(1559,1044962121035858055),(1560,1044962121035997319),(1561,1089990971155439762),(1562,127008090284239),(1563,127008023109779),(1564,9150666051479267909830),(1565,1094501717474140307),(1566,130306356682952),(1567,936862535436583047),(1568,28723388447),(1569,134156727574675),(1570,36574249190830341827788832),(1572,3357663246472329019406),(1573,1117024664621359281),(1574,4464639049123836264488),(1575,74962367014719950362837190),(1576,68613440138143526198296711),(1577,32038674276311596202786826),(1579,83568722632727),(1580,4464548965033506504729),(1581,1094503917571096746),(1582,164380478373928),(1583,118211393142926),(1584,118211392684167),(1586,1441218405373222944),(1587,14020966698481713848352),(1588,213308745850927),(1589,972895731240788172),(1590,123709890822301),(1591,222104838873135),(1593,1094503917571219669),(1594,932356186829086859),(1595,896312544523829383),(1596,120960977551507),(1597,1044962122311000233),(1598,936862535235526815),(1599,240188780772735502628699062304),(1600,71032730812578761746538634),(1603,1121529913046163637),(1604,118761685377159),(1606,1040428282691272873),(1607,103366643761299),(1608,10551947471814962438158),(1609,1040448076048335047),(1610,8265118744350733107257),(1611,127008761233447),(1612,86871888076830),(1613,35365323317178014145806376),(1618,8966135548799832473746),(1619,1711431637256339501),(1620,8486488680436113498246),(1621,1094498968963571890),(1623,50179614501320403205255507223513284614),(1624,73450582456316567458594962),(1625,127005942538415),(1626,436900844592824345),(1627,8523413684433464967302),(1628,118211795869831),(1629,1040450824424702118),(1630,1040455773166624934),(1631,69823804979453883109982342),(1632,1666447868322136114),(1633,1441214007125409839),(1634,1878064824006098994),(1635,9150620988537844391975),(1636,11437499272096421175334),(1637,14429134919),(1638,127008760782983),(1639,1693419988063158328),(1640,11142617080943813640206),(1641,3579091722753446117405),(1642,8486511180284925698087),(1644,129207784546474),(1645,113260301246479),(1646,12322888959833724805134),(1647,10551929457416452956174),(1648,123155772080189),(1649,232749654376484134973912326158),(1650,1085496717980573866),(1651,17531121683048928624328710),(1652,96218006151303),(1653,12215107647),(1654,87971601637422),(1655,846779546095444138),(1656,130304678682797),(1658,213862662881379),(1659,1294399),(1660,100617260753031),(1661,1117026313418776754),(1662,7933045809332352131214),(1664,8523413693231168536710),(1665,109412682375302),(1666,127007083249801),(1667,1094503917571063974),(1668,1094503917638443174),(1669,102816753819818),(1670,101716571013289),(1671,842274846889312426),(1672,12282282131),(1674,6862977020473640075402),(1676,1491007),(1678,102815948431406),(1680,9150287705671201431641),(1681,1117020816129319080),(1682,9187573047676051800249),(1683,56221692228169096970223754),(1684,224308023312483),(1685,4464639043075850993704),(1686,12322906976431257542726),(1687,8966153565948462915718),(1690,842273747377438855),(1691,436899197540253728),(1692,851283145991192733),(1693,119857237205085),(1694,1089984367642452046),(1695,16241336437),(1696,1085468127255675049),(1697,8486321992267675230262),(1699,10603716663),(1700,119858981978175),(1701,121510666248348),(1702,8929061901823173083271),(1704,1040445325188653191),(1705,1040455770549117063),(1706,1085466478122492072),(1707,132503232192687),(1708,13577348635934797389872),(1709,1094498966815842487),(1710,914332989542072466),(1711,8043492043707663343646),(1712,4908912642396202648349303235002568),(1713,1117024664621359272),(1715,981871586695684126),(1716,1121523315976298665),(1717,614090803558139179633424580776),(1718,5030631863957386563715866889134251),(1719,65894353330339971014918343),(1720,136904835522726),(1721,981901830581215370),(1722,8892398125847945208020),(1723,1058466322915647630),(1725,4280058990354952880157),(1726,9150548930945954291766),(1727,1049437680767713326),(1728,1117015867252736089),(1729,7896134288640320413774),(1730,824257699600760999),(1731,7895918098815776399390),(1732,128104850071694),(1733,132505044115595),(1734,96768768491659),(1735,15033679905),(1736,8855364996965891448886),(1737,7600878300365559554063),(1739,13208386729564038815782),(1740,224308023345251),(1741,73148498570861901555843206),(1742,133602945056915),(1743,1630365194696540202),(1744,9150666051479267508390),(1745,1058466873409658961),(1746,8707921672960638042284),(1747,828762948495360138),(1748,1080993118353195178),(1750,9150639029324163661929),(1751,8671005660219421343883),(1752,101167352111242),(1754,13355924648408021327914),(1755,1058442681200779430),(1756,113260302033030),(1759,1013431426757615773),(1760,134706416476340),(1762,981884784928833599),(1763,1116992770998689846),(1764,65893947393870761792094364),(1765,13872496542763753201720),(1766,1058449279075877039),(1769,162181455118376),(1770,1040432130981970059),(1771,101167351849095),(1772,842270998598623371),(1773,846779546565165203),(1774,101167351988383),(1775,1878064824006230066),(1776,1080993118353236138),(1777,1040432681274720431),(1778,4464630031478080127036),(1779,73448811005867911578894396),(1780,986391134543929514),(1781,8486430102296889712670),(1783,1099011915513651410),(1784,8486430115490425069607),(1786,126456051392551),(1787,8265123242997524987979),(1789,11437373169657520111647),(1790,8966176069101918019757),(1791,1445703312832987167),(1792,136355885293753),(1793,73450914497709894297575559),(1796,842274297670369415),(1797,93694038682141518159069203),(1798,8265069139324829949967),(1799,13355951674954057474095),(1800,1099011913835569335),(1801,222657614946376),(1802,36272091640024608841080881),(1803,6126025544605040431963892701560870),(1804,224306882388040),(1805,1117026313418793143),(1806,1040432681274458250),(1807,222109000056931),(1808,50180425800181033961131493015947657256),(1809,9150666051479267631279),(1810,10847144907794660253719),(1811,74962256293718159898493070),(1812,931042135182631542382517485616),(1813,1058466322915647503),(1814,1914089222441812010),(1815,36574175498448882563973160),(1816,9150666051479267631270),(1818,828762948562706567),(1819,932345739992227975),(1820,1058466322915647623),(1821,1094477526070321287),(1824,9187573052624927580329),(1825,4169446099700865785898),(1826,53330340937759),(1827,1085496716705767594),(1828,13208337187768711716937),(1829,1085496717511073962),(1830,8966135553199758000274),(1831,96768768655375),(1832,1396207701826396210),(1833,1751930493697449994),(1834,16624648679265192862998538),(1835,8855495625552529318035),(1837,8195009592078595304595239553302568),(1838,1823983689688825871),(1839,91276187042908412123127846),(1841,1062978718233125037),(1842,1117026313418760370),(1843,129207784521867),(1844,3579087224650907131951),(1845,34760565381074806249078826),(1846,33853944816841031007215656),(1847,33853944816850376856051752),(1848,508958438899179552),(1849,13651135613328006242354),(1850,1117012562409168989),(1851,63140195989465449921002314865865793583),(1852,932341891634348167),(1853,129205167022126),(1854,96768164479022),(1855,3288653839),(1856,100061396852759),(1857,14630527069),(1858,96768433111086),(1859,113260167282749),(1860,108202661326189092844003375),(1861,1278013),(1862,1058458625931436205),(1863,932341341542989959),(1864,1288129554824822815),(1865,136345952133207),(1867,10469777501),(1868,131955220553809),(1870,12215058489),(1871,4464621024276342235168),(1872,981838050986803232),(1873,708130115142863273691581767702),(1874,4169387533112218869792),(1876,8707921672962383143112),(1877,32039965665507386935296006),(1878,16644489273),(1879,11807033199941420285984),(1880,131951865233469),(1881,981871590655541391),(1883,9150666051479267893455),(1885,10469482555),(1886,3468397745862233817119),(1887,12282282041),(1888,792372905793811860984156127246),(1889,8043744286519219970071),(1890,3579091738697572794400),(1891,119857371906183),(1892,96722920708921345050009632),(1893,436900295977967656),(1896,6789217058629136621704),(1897,133602945179801),(1899,252556090431464459462022324230),(1900,517965638221127735),(1901,10469777441),(1902,1116994424628740273),(1903,13872496536165609562167),(1904,1080992567254687822),(1905,1117005969499996217),(1907,936862535504150543),(1908,108203104088588605979025455),(1909,10552357352161302282254),(1910,9150639005135377129515),(1911,86871888371745),(1913,8855491099955487432747),(1914,7600896314764337471503),(1915,1080947480969617441),(1916,86871619936289),(1917,1116978477548707933),(1918,927827291655610446),(1919,1080949679992873053),(1920,8486186877131357364311),(1921,8486344547653704040582),(1922,8486470663288825249975),(1923,34155733495850322625019936),(1924,1117026313419022546),(1925,106394622693016215472554016),(1926,74962256302714915336290446),(1928,73148498539327906729353390),(1929,36574175471425635465281592),(1930,8523373161384681005198),(1931,614091710215439258525422248109),(1932,1094475326309073049),(1934,1035937327380496551),(1937,1085484072322023566),(1938,8855401009271242760281),(1940,8965946382770330919069),(1942,114910240563337),(1944,8523332624588108914823),(1945,127005942538378),(1946,10469744731),(1947,9150593984536695742522),(1949,127005942538286),(1950,123155906789409),(1951,8671005660219421614219),(1953,123153423212631),(1954,133605160050901),(1956,1094503917168582871),(1957,1094495670428688586),(1959,9150566911255912357917),(1960,100949475365906288218857486),(1962,837753100084658209),(1963,1035928531287302278),(1966,1058466873409659027),(1968,16644964449),(1969,71032730817082911062605962),(1971,10671472673),(1974,123156040892449),(1976,1035914782559707169),(1979,1842005786659029032),(1982,9262120979),(1984,1085484072322023622),(1985,215417284494804797527227973638),(1986,215417284605503281316334067727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209c43d84fd0fad 0x19b64b0843089fb 0x13f654484fd0785 0x1d847aa84990fe5) (w 0xf742d38a2f0e62 0x20cc3d5836d041e 0x1fce41688371072 0x1fca28fc51f143d)) (q (w 0x2e8c261864d1256 0x83c02d8ce291a7 0x21b464a88030fa6 0x1f4c09280411046) (w 0x24bc27e48d99006 0x33446c8ef90a2e 0x1eac020846709c6 0x1934261892b0c8e))) (q (q (w 0x4143f988d30932 0x1d5426188c90c9a 0x4163da84f10232 0x1eb4271c09d0f49) (w 0x269c17c8d5889fb 0x19ac54884af0e3e 0x20f441a836d0b4e 0x130c41688371072)) (q (w 0x2efc63642f98082 0xbe438fc92b1b7e 0x14e453b8b0307f2 0x1d5408c84f1020a) (w 0xbe4278865085f3 0x3343b58dc485f3 0x185c1ee86550bf2 0x169c2ae871f10ba)))) (q (q (q (w 0x2184431886710be 0x130c17c88411062 0x14e427881190eaa 0x23cc20942f9820a) (w 0x1d1467b84128c2f 0x130c3f986171076 0x193441c882d106e 0x193417c46178a72)) (q (w 0x2a3406684a88cab 0x25843b08aab0862 0x20741728ab51172 0x210c7708849108a) (w 0x3bdc28b47458082 0x22d4209891d10da 0x104e2338ceb0082 0x1264209885310d5))) (q (q (w 0x2a42209cceb08ce 0xf7446047f399d6 0xf2c3f9887b0956 0x104c22f83f90f1e) (w 0xe4c3a280cd19d6 0x195429c8a7709de 0xbe430a87550c2e 0x177c08c84f1020a)) (q (w 0x42439e43cb8986 0x1644209c23b19f2 0xbe430b83cb0fee 0x14e43aa811909e2) (w 0x157c21843cb820a 0x2ad43cb8b6b12c2 0x1041ee85a71a92 0x21741c984130957))))) (q (q (q (q (w 0x177c261865509de 0x210430a8a770232 0x217c278886310c2 0xbe43aa83cb1062) (w 0x1382209c1050a72 0xe4c39884ab0202 0x193439f84ef10ba 0x185453b85df0986)) (q (w 0x217c3aa88311082 0x218c20988150b4e 0x14e417c83cb10c2 0x40608c84f1020a) (w 0xc1410282c319dd 0x117c2f78c80820b 0x4240d980d50582 0x40408c84ed148e))) (q (q (w 0xeb41d2897285f3 0xf2c12d84ee8797 0xbe625e810105f2 0x462209c55d1c51) (w 0x12ca255c4bd0e3e 0x10455a897d0986 0x5547b8848e8967 0x81440f89511be2)) (q (w 0xa3c4e3855b0bba 0x4a454644e18082 0x1eb42708871101a 0x130c2598467019a) (w 0xe942cf81970082 0x96c27783a9075a 0x203c3d584bd0232 0x404255858705f2)))) (q (q (q (w 0x1ab2259c4ab0ca2 0x58c78c44e18a5a 0x3c0c2c88a6b094a 0xe94746859f036e) (w 0x1cfc12d84ef075a 0x12ac25981010b0e 0x193417cc4bd05f2 0x37c4107881e8957)) (q (w 0x20a2259c0411092 0x2022278c87502aa 0x148e43a88290a46 0x1ea402d8129121d) (w 0x12cc291820f091e 0x65c40787ab019a 0xf2c325859f0082 0xeb417c8119097a))) (q (q (w 0x161c12d84ef074a 0x239208cc4ab0202 0xe9425e8e8d15c6 0x12ac17c825b09de) (w 0x4063da81190202 0x3a8a08cc0410f39 0xc2217cc0410d86 0x1045474105820a)) (q (w 0xeb66af8806874b 0x1041b686ff095d 0x123e02188e68797 0x3582255c3c10f51) (w 0x96e080845f04b6 0x1dfa257cd3d1099 0xcc40644b38082 0xa1c10e89ce8067)))))) (q (q (q (q (q (w 0x12f60b48cb3050a 0x452088c0410221 0x10422941158082 0x13be020851a88a7) (w 0x44a28bc0410a2d 0x10408b41138082 0x12d602084b4822f 0x1462258c0410961)) (q (w 0x10428a45198082 0x115e02084568a2b 0x115222cc04108b1 0x10425b44558082) (w 0xeee02083ba896f 0xee21dec0410779 0x1041df43b98082 0x146e02088b6877f))) (q (q (w 0x2632291c0411331 0x10454645878082 0x185e02089688b23 0x2b2a32ac0411515) (w 0x10456646ad8082 0x1ace02086b28d87 0x1e2237fc0411175 0x10434b471f8082)) (q (w 0x1cc60208ab48d2f 0x192239fc0411169 0x1045c046498082 0x1d560208ac68e8b) (w 0x2d2a3bfc0411705 0x10456947898082 0x1e760208b7e8f1f 0x1a8a3f9c0411781)))) (q (q (q (w 0x1045cb46a38082 0x203e0208c028fef 0x2b2240ac0411189 0x1045b5483b8082) (w 0x22d602088c690a7 0x2c1245bc04117b5 0x10456748b98082 0x23060208cb49177)) (q (w 0x232a333c0410ccd 0x1045f548c58082 0x1e6e020879a918f 0x2b12464c0411bc9) (w 0x1046f348cb8082 0x2366020895091a7 0x390a479c0411301 0x1042c449258082))) (q (q (w 0x24be0208a128b13 0x39c24a2c041163d 0x10459f494b8082 0x25560208e6a92a3) (w 0x19d240fc041103d 0x1044ad46758082 0x10ce020843292b7 0x2ce24b4c0411d89)) (q (w 0x104096496d8082 0x25ce0208cd2825b 0x3a7a4bac0411d79 0x104752497b8082) (w 0x26160208ed89303 0x3c4a487c041121d 0x104437498d8082 0x263e0208f0a90df))))) (q (q (q (q (w 0x2ae24cac041138d 0x10461449978082 0x245e02089169333 0x2e42124c0410491) (w 0x1045c949ad8082 0x26e60208f069363 0x236a2e2c0410b89 0x10475148db8082)) (q (w 0x26fe0208c7e937b 0x96a020c0410fcd 0x1c4c22b425b94a6 0x27c1d787f88fcf) (w 0x27160138282875f 0x5ca3afc75f1669 0x100421e49c78046 0x152221ec83f1082))) (q (q (w 0x37242d149c98296 0xdec4a049cd8366 0x27865a68734939f 0x11e623c847f0dd9) (w 0x3cea23fc91f09dd 0x27c61e48305050e 0x1d8428c83a10b95 0xef2502c3df0e56)) (q (w 0x131c28c4a0980b6 0x97c6e04a0d87aa 0x45212fc27f08be 0x1cac27748eb91d6) (w 0x5e40f64a138d02 0x288e34581129433 0x289a519c41b153d 0x388251cc00715c2)))) (q (q (q (w 0x25c0884a199432 0x1b7c3588ec0947f 0x97e12f8636948b 0x50414482c50605) (w 0x54c0cc819f0cba 0x1ac40f881ef029a 0x14520a9c2e50dbe 0x2936237873f123a)) (q (w 0x45c528c68b0d2d 0x299e79680c094c7 0xd6436f878d1771 0x29a617182cb0d2e) (w 0x42a536c9610e61 0x7762de81df03ba 0x26020efc0091b19 0x6843aa498185ce))) (q (q (w 0x2a2e16d83c894df 0x1cb23c8c79114c1 0x3a3c3b74a8d92a2 0x2a3e4be84b68edf) (w 0x156255ac62b0be9 0x5ac4b84ab982d2 0x2b1620083a4957b 0x1402563c2251559)) (q (w 0xf4c1dc4ac98e26 0x2b2e20084b68773 0x1eaa566c52f10fd 0x1c7425b4acf8432) (w 0x2b4e6d387aa8e3b 0x1b4a56dc2251071 0x29e43d54ae19266 0x255e4ab845494f3))))))) (q (q (q (q (q (q (w 0x2b8e3d688d90f81 0x2bce0e681c50e2d 0x1eaa57cc8e10f55 0x1c741774aff9aae) (w 0x2c061ac8ba68e3b 0x251c3d788f70f75 0x11ee200847a960b 0x1faa586c40108b1)) (q (w 0x1f4a58ec8330f3e 0x1b52354c8230d52 0x2cce1828b1f86b2 0x23ea59cc9a70c91) (w 0x23ee3248b01134e 0x25422a3c4d10a8d 0x4945414b3b89a2 0x2cfe38984589507))) (q (q (w 0x1c0c08b8451077d 0x2d1e662873088a3 0x1d2e200836d0e95 0x11625a5c05b022d) (w 0x2d3625b8117076e 0x246252cca590c91 0x132428b402b8056 0x28a65148bee9233)) (q (w 0x2afa5a7c7570c91 0x7f255fc5a706b2 0x196a4e3c1ff138e 0x92c32d4b5180f2) (w 0x2dae0d9810496cb 0x3a3a5b6c3dd09dd 0x5145214b7f82d6 0x1dbe3b782029487)))) (q (q (q (w 0x1cfa5b1c17f16c5 0x7dc1e74b818e06 0x29661b68a5883ef 0x10045c1c36d096d) (w 0x208440e88271723 0x201c5c8880a9727 0x19125c8c7fd1002 0x3a3c3d54b9594da)) (q (w 0x440ce89d6972f 0x1e240898717006a 0x1cc4498873f0d12 0x11b43764b9985c6) (w 0x280c4124ba188d2 0x136c3334a039056 0x1ace2fd86b2974b 0xc6c3f3c7e70e7d))) (q (q (w 0x2ede1718814974f 0x3c0e3825513ad 0xc2451f80b702fa 0x2e52007c1150172) (w 0x17ec3cd417d8596 0x275e373845284ab 0xc1251fcd5d0981 0x33dc398400f801e)) (q (w 0x2efe0908586972b 0x164a3f7c4d10fdd 0xa3c41e4b4f969e 0xe861d085b09783) (w 0x179a56ccad90d2d 0x271c3d54bc98bf6 0x2f76112875497b7 0x32325f1c20f03d9))))) (q (q (q (q (w 0x10ac20642198432 0x1822206c45708b2 0xb2c0be8641086a 0x1a5a304c3590f1a) (w 0xb1432c4beb9446 0x27543c48e53056e 0x168a601c6970cd2 0x300a60cc389036a)) (q (w 0xb1c145805100ae 0x1b54183830917d6 0xe147334c2386b2 0x30a601680c4984f) (w 0x238223fc47f16ed 0x311e0d981ff0306 0x217262ac0831d65 0x16c1df4c638a32))) (q (q (w 0xa84118827e98e3 0x320e74c87b698ff 0x8c46a08d5503f9 0x322e1ee8944990b) (w 0x28ba4cfc99f10d1 0x1f6c2e44a2f841e 0xc6c5864c8d9012 0x2ce659c85cc961b)) (q (w 0x21b264ac2e70e7d 0x3ac41834c9d9e4a 0x32866b38802993f 0x199a651c4c91081) (w 0x3544d54cad9942 0x377c5ca4cb581ce 0x202e4058805133a 0xbba4cec1b30b35)))) (q (q (q (w 0x132433a4cc594a2 0x335e1a5856c99a7 0x298e0868d4714c5 0x46a671c0a108ad) (w 0x30fc57b4cf380da 0x1417b4af781de 0x10c4c482f6987f 0x33fe0b487aa85ef)) (q (w 0xe8e1e883a3079d 0x5c60b88f1d15e1 0x2bea578cb591195 0xb7c78b454b8a96) (w 0x10cc0a4816d0fca 0x239414382a1050a 0x2bee11d88591576 0x5243f282df0e79))) (q (q (w 0x216414382a50866 0x2bec11d827f1a27 0x210c426883f08de 0x31fe325864f18fe) (w 0xc5468bc3f908a5 0x17e447a870f1c22 0x2ddc4a781490daa 0x1cf416182df05ba)) (q (w 0x1f94098823b0492 0x31fc3e6829d0866 0x193c421883f08de 0x2dde42c864b109a) (w 0x210268dc16314d5 0x384406c83f91a6e 0x239468d82af04ca 0xa7421987e516ee)))))) (q (q (q (q (q (w 0x11bc63f87cd0262 0x193c4218859107e 0x1f325bbc64b109a 0x210457d84c91176) (w 0x28dc231841908ce 0x8ec42c8285004e 0x2ddc32788430c96 0x132406c88409177)) (q (w 0x1f9439e82c30fee 0x2164240829d0866 0x344c2a689ba8e7b 0x3b4c13f8a21050a) (w 0x22ec124873d0f9a 0x8ec421884d16ee 0x3e0239ec64b0c9e 0x2c4c20889f50b6e))) (q (q (w 0x376453045b78666 0x3b4c13f82a50292 0x2c2db82490fba 0x1fd22dbc23b1836) (w 0x110c2fc8efb1af6 0xa1c62189711256 0x14623eec00b11ba 0x110c1e98867151a)) (q (w 0x2a9406f8cb501ce 0x11bc3ee848f0586 0x8ec23385b70f66 0x153453544438c96) (w 0xf44fa83d11646 0x16de11d8aa5008a 0xa1c2fc84b30fb9 0x9fc69d8eef1c22)))) (q (q (q (w 0x39449580db010a 0x16dc3eec00b0476 0x192c02084430c96 0xf4c23f44438f6e) (w 0x4c42478aa50586 0x1f0424087dd0902 0x4c63db84430c96 0x363a221c0851c21)) (q (w 0x29aa23fc11d13f2 0x278447345b7804e 0x1ecc2cb846f09de 0x5c463083d107a6) (w 0xa140b181670046 0xa1c11d87c108fe 0x386c323853911ca 0x1edc09885b70c96))) (q (q (w 0x4c642c864f0e7a 0x155c54b86310b05 0x14e46ad464791ea 0x318a3eec8e50e7b) (w 0x1b74496891d0962 0x47476483f90daa 0x26ac31589f91c22 0x52416f86511d8e)) (q (w 0xa1c2cb88e71a16 0x59c3d5816311ca 0xa1401189fd06ce 0xf4c6ad85b70476) (w 0x5b40b883d10fba 0xa140b181670046 0x1fde2db88e50476 0x27e40b18d391d8d))))) (q (q (q (q (w 0xc0a45dc23b050a 0x342c45d48f5963e 0x16dc4fe859711ce 0x5b432348bb91ca) (w 0xf4429488bb0fba 0x356c2db823b079e 0x2f8a323c8e50fee 0x9940cb876b09c2)) (q (w 0x14b444744e19a16 0x52478b8d5b0586 0x2164426855d09c2 0x13861078845050e) (w 0x10cc6fe82df0fc9 0x210c0a484631b06 0x193415186330552 0x239414385b709c2))) (q (q (w 0x1eac0b1814b1092 0x191c535816d02ce 0x1cf409888591c76 0x13864728a6b02da) (w 0x1eaa323c3c11011 0x376452e473d83be 0xf446ad854d0292 0x6141308045007a)) (q (w 0x8ec247828504fe 0x25fc2a683828fbb 0x5242f6876914be 0xa14072818504ca) (w 0x110c31589070622 0xe0e11d827f0016 0x1f7a037c95d00dd 0x1a0408988011676)))) (q (q (q (w 0x17b618286d50dae 0x17b408e8a670a55 0x241c2228383009a 0x39406d807f0ca2) (w 0xa1c16189a105be 0x9940a4862b055e 0x6143ee800b0886 0xe0e11d828504fe)) (q (w 0x297c2a6806f136d 0x12e406d8dfd01ca 0x110c13281490706 0x9fc0c287dd0016) (w 0x9fc6ad823b050a 0x216427087b10476 0x1274614406f8262 0x1544ec41318552))) (q (q (w 0x110e23785168707 0x345a270c46f09dd 0xa9c14145ed8636 0x59c3d542a782c6) (w 0x1fde1078ef28fbb 0x26f2447c1af19c9 0x1c65448bb85ea 0x238e17888e292ff)) (q (w 0x44a4d0c2e91505 0xc3419749bb85c6 0x1e7e171879e865f 0x26724dec2e717c5) (w 0xb8c4b949e199e2 0x243e17a890e92e7 0x1e2252ec0071ead 0xbcc43e4a6785c6)))))))) (q (q (q (q (q (q (q (w 0xbd617a88ea90fb 0x5f2475c2e9177d 0xf417b417d85c6 0xcfe036833e85ef) (w 0xbe233ac2e30ce9 0xb9c75742f385e6 0x2a0e1738ec885f3 0x12f2367c2e30d9d)) (q (w 0xba451144bd85c6 0x29161738a449447 0x452546c2fb1ced 0x7fa44cc2e91132) (w 0x18541244afb8366 0x1abe17886ae8493 0x1d9a17bc00505ed 0x126453942e985d2))) (q (q (w 0x2c4e19888fc8ecf 0x12ca4b3c9670f55 0x1ac78644b388de 0xcdc47e8d51031e) (w 0x3fe07f8094963f 0x1fe2259c4b31005 0x81c5b14b77851e 0xc1448f8442977f)) (q (w 0x39fc6fd4be39006 0x310e1028e4e9853 0x318e0a48d8918f5 0x2d1620c80e11689) (w 0xf3263dc4a11281 0x329a61ec88d187a 0xd9c1dc4c7f859e 0xd561aa854a8773)))) (q (q (q (w 0x20cc42e85470fd5 0x329e74b85908a97 0x1f4a654c6891929 0x2c3a08fc123023e) (w 0x316440641238b7a 0x31663e288011006 0x3cc076803b0215 0x1ebc49087b48077)) (q (w 0x6b44e340ed9d32 0x2486153814881e7 0x8fe20e823f0bed 0x1eda4e3c18315cd) (w 0x2403840ed81da 0x33ac6564ae7800e 0x21ac40b8a58995b 0x194a675c85d1086))) (q (q (w 0x2ddc4064cf1802a 0x2f065e0881a9a17 0x344e414828f1105 0x345e4028dcb1019) (w 0x36d268dc28f1115 0x284c0894d1f8342 0x34c624b88809427 0x200a656ccad1005)) (q (w 0x16c4244d339c1a 0xc6c2294d379012 0x17241ee8ee09a73 0x1b943a34d3d8b9a) (w 0x166452d85a28e8f 0x296e10e895c8b47 0x177c296853b0bd6 0x238406d87789a8b))))) (q (q (q (q (w 0x351e76d87b68ef3 0x31a6a4c3dd1071 0x4c4154802d01fe 0x3fe1cb86a2805b) (w 0x3862098ca1d112d 0x353e28b84ef07b2 0x35563e2829d1019 0x1eaa0e4c3490391)) (q (w 0x1bf42e649cd939a 0x280a37ec55d19ba 0x144db4a039afa 0x209c500887e9aaf) (w 0x13ce2798a889403 0x2b926aec36d0775 0x3026afc31b0a5e 0xb02131c0c704c6))) (q (q (w 0xb243f24c5598aa 0x35860d088468fcb 0x1e22228c68908a1 0x6844b64d659d02) (w 0x35f66c487aa9af3 0x1eaa6c1cdcd0f55 0xc742064d89988e 0x20346f58894881b)) (q (w 0x114454748959012 0x33dc1b68b95192a 0x83c2e5445180b6 0x213c6af885e951f) (w 0x150a427c86710c2 0xc9c5fc4c099812 0x365609287a49b1b 0x74e0ed81d311cd)))) (q (q (q (w 0x76e28c81c90a2d 0x1464456846d09a9 0x145e0038d2e89ab 0x1efa456cd3b0b21) (w 0x397c32c4d2f9c22 0x34ee144828b18d2 0x36ae0cf80530d5d 0x16326d9c0a71c15)) (q (w 0x15121cac395073a 0x11721cec18102f2 0x11763d48d8f024a 0x109a6ddc23d12b9) (w 0x123422f4dbd8a6e 0xd7c2314dbf8822 0x9b44824dc1865a 0xd64497881f0daa))) (q (q (w 0x20d26e1c2cb0342 0x209a6e2c8370a5e 0x11bc40a4d439a86 0x23bc0138d569b9b) (w 0xefa036c06d0406 0x1ac3d54d578e06 0x374620c8b729b9f 0x37666a380cf1b1d)) (q (w 0x2c4a6efc2a90505 0xbfc714892b0ab6 0x1dec3c687af1772 0xd6453486d50ec2) (w 0x130c1a08ead0f82 0xbfc7144b1398da 0x1d843bd878d1772 0x37962ae83590daa)))))) (q (q (q (q (q (w 0xca459289831a0d 0x52c684498381de 0x336c42d81f10f76 0x1cec29989830f62) (w 0x38a42ad85691656 0x1dec4a387570606 0xd6432486d50ec2 0x1ee458987ab110e)) (q (w 0x3ab463683411bca 0x193c3de8cf70f82 0x1ed427584ed0986 0x177c2558d8f09ca) (w 0x127c1f5852a89d7 0x13b61c48c74893f 0x153e2a7862f1871 0xd7e639835f0625))) (q (q (w 0x29322b4c8fd0f55 0x27e4241485b8992 0x12ac58048fd823a 0x804102828701b2) (w 0x3a3c0d58e089307 0x38c42c898302ce 0xdd24c1c06b02ce 0xdd61cc81cd0dee)) (q (w 0x14bc50c82d70fd9 0xdc0bc83750b1e 0x1a5c35881ef103e 0x93c42c86490eae) (w 0x27641ce87b886eb 0xb0410e85eb080a 0x1d0c1ba81970b16 0x93c39889df0c92)))) (q (q (q (w 0x216444b82c31602 0x19ba1bac4ab0f7e 0x65c4ec82c1080a 0x1d0c2978955073a) (w 0x1ee439889df0c92 0x2c0412787b30f7e 0x12ac1ba88970586 0x129c06c80e30f66)) (q (w 0x30b4006826b10b2 0x1bc4c187ab0a7a 0x13c59343758766 0x1ea426a87890226) (w 0x1edc1e984ab0f4e 0x2b5456880d901c6 0xe663d9800d10b2 0x37642d48c65117d))) (q (q (w 0x192c4fa87c10852 0x15142ad864f0bba 0x25542c681e50b4a 0x1ee4297839906ce) (w 0x81450d82070f7e 0x325448e868906ea 0x1d5c3a186970dbe 0x1eac29e8c2d0c92)) (q (w 0xecc03788591306 0x53c70b43758f76 0xb5c35287b905a6 0x197419b81311436) (w 0x13c4fe83990f4e 0x1ecc08980a5009a 0x1e24344891d0d62 0x341588c950d2e))))) (q (q (q (q (w 0x12ac2c288590f56 0xdd43d4838501b2 0x3020a7c0e31306 0xb6c3f642d38876) (w 0x50c0c98be885af 0x5b46b885d511a2 0x2f243b6879286eb 0xa1c10e87bf0f82)) (q (w 0xdd44d98dd7050a 0x30b42ad852d1ae2 0xecc037816d1862 0x2c944478be686eb) (w 0xfb4195806b0f22 0x15f42c085d5061a 0xecc037853b0c62 0xcae1ba814f0326))) (q (q (w 0xa9e2bd82a70afd 0x1efc3da8e730f81 0x2b2c2c387e88733 0xd6c2ea82a687db) (w 0xcac6eb89c5079e 0x184431b42a786ea 0x9fc4d289af0462 0xf3c1d9806f0c9a)) (q (w 0x1eca195cdd7138a 0x216439889df0732 0xa9c19583b300de 0xa9e0a7827f043a) (w 0xe44153888f1c11 0x375c4e283a307a2 0xdd429d814f000a 0xa12153c3b300de)))) (q (q (q (w 0x1ac0b389d30462 0x1ed47498b1a8463 0x193c325847f0f6e 0x277468b432b90b2) (w 0x1f0420987b88733 0x1d843bd83030f7a 0x286c34b83590dbe 0x193423f440590b2)) (q (w 0x1eac50e84051602 0xa9c143832b0462 0xdd40a788590f66 0xa140c98be6829f) (w 0x287458042318506 0x140a78d26854f 0x369a195c06b02ce 0x14003832b0316))) (q (q (w 0x62e03581670402 0x514035821b0401 0x59c68a864b02ce 0x53c002818b00d6) (w 0xcae1be8ab68317 0x9744d7802d07ed 0x3140b8864b04fe 0x1c0b68163093a)) (q (w 0x62c01380230746 0xb61548ddf003e 0x316419894b10d9 0x1eba0b1c287054d) (w 0xb2c15b4171829e 0x19a413f821d04bb 0x5c41bac8590d2e 0x58e42c818b02c6))))))) (q (q (q (q (q (q (w 0x2c620b8c71308a9 0x35320c5c88b1122 0x106475043f7800e 0x2fec2338a4910b2) (w 0x21da202c64b02c6 0xf4c56884051482 0x58c5fd84951972 0x119c42c88150c96)) (q (w 0x58e325816317f6 0xc24182820503c1 0x19340b187b683c3 0xb424c8bfa82c7) (w 0xb6326816311fa 0xb4a0b1c2a11da1 0x145da42d38882 0x104e1078998880b))) (q (q (w 0x3932214ce370f55 0x10ee11d8a85010a 0xdfa220c8511629 0x7f21bfc00500ca) (w 0x12560b381ab042e 0x127646e86331835 0x1b3433385c302f9 0x15ee5958ba089ab)) (q (w 0x15f6102820f1369 0x20522bfc20f1601 0x162e10782e711f6 0x333410085d70aa1) (w 0x5ac713461182d6 0x5b47184631999a 0x15440c98da08c67 0xd8c0ca85828c6f)))) (q (q (q (w 0xc246148c0e832b 0xd8e36f868b0d8a 0x181437f842f0c7d 0x1b541818b2b0dda) (w 0x17242b383590f1a 0x1902337c3590ec2 0x1e8a37bc3030b82 0x187614b829b0c3a)) (q (w 0x2db23b6c0671a69 0x36a23c8c8e9123e 0x397470f479393c2 0x1e8e0d088f711c6) (w 0x1b8472e86af0a65 0x82410686590282 0x8260d08e0f0f46 0x1a40318c3b0015))) (q (q (w 0x14ce3148dee841b 0x2fcc65e85d903ed 0x305463041f78666 0xc4a3d1ccbd197e) (w 0x122c7a248518746 0x8361068f1491f7 0x22da428c33310a1 0x2a5439c86010a62)) (q (w 0x19761b7836d0cba 0x2f1a39ccf0110d1 0x23f60b48d010eda 0x369c14289c7039d) (w 0x247e1198e4c839f 0x1eca0e7c1f5039d 0x13405681f591aa 0x21ac27988429307))))) (q (q (q (q (w 0x271626486669333 0xb8c60587770c11 0x170c71788b885c7 0x6cc3c946098b82) (w 0x1e4e6138f628eef 0xa6610582991601 0x1c843c4807b096d 0x19fc0e449d38e7e)) (q (w 0x1cfc4cb8ba51666 0xa4c13b41c989b6 0x276614e888a8cff 0x9a24f0c47519c5) (w 0x2d32047c08f0556 0x2e82134c403014a 0x9644ae42ab8f3a 0xf4402389b69483))) (q (q (w 0x2afc1298b32949b 0x2cca129cc0b1656 0x2d8a56acb2b051e 0x5a45ef4b138696) (w 0x28ce519800a962b 0x60e0c781830aad 0x63e52383e7183d 0x378c16081d71a1d)) (q (w 0x23da523c16903fa 0x17ec55f4b259436 0x2d365c08d2c964f 0x2ed631083010b99) (w 0x207a5efcd070f7d 0x1a525f4c96d05fe 0x8225fdc4c5098e 0x1d5c112821f0446)))) (q (q (q (w 0x1a5c3248a6f0d62 0x88e65587be8413 0x1efa60ac35f14e5 0xfbc1e647cf8f9e) (w 0x17de2fb87be983f 0x178e1fc852d0bc6 0x1efa614c06b18c1 0x191c44b45178a2e)) (q (w 0x2d4a61dc83911da 0xd6446583a50f1a 0x1734180899496a7 0xd643b0856707b6) (w 0xa6c49b861887b7 0x1bb46058303052e 0x6000840c8607 0x20b2206c05b17d5))) (q (q (w 0x2fae206884112ea 0x1ea2639c9050ff5 0x36b443d4cab9b2a 0x10042fd88b69973) (w 0x133c2d6879a997f 0x34061b784b699c7 0x37ba5aecb5d0775 0x36da307cb610c1e)) (q (w 0x7ac56c4217842e 0xbc61788bdd044a 0x1efa4bbc9770f7d 0x177c12244198832) (w 0x8ce11987be848b 0x1efa11bc2370f7d 0x17cc3df460d8c1a 0x17c62f887be8be7)))))) (q (q (q (q (q (w 0x1efa2fac5f50f7d 0x23fc3df45378a6e 0x14f62ef853c91ff 0x10922f7c5ef0f7d) (w 0x10443df44258bbe 0x105620a87be8823 0x1efa20bc4170f7d 0x10743df441f883e)) (q (w 0x8ee11d87be883b 0x1efa305c60b0f7d 0x177c393423d847a 0x14ee2ef853a8e4f) (w 0x1efa542ca850f7d 0x2acc3df4ad99606 0x29ae53587be9567 0x1efa581cb610f7d))) (q (q (w 0x23743df48a39146 0x29de53b87be91bb 0x1efa591cb230f7d 0x177c5e34b6196f6) (w 0x2eb65d687be96f7 0x1efa211c5df0845 0x23943df4b35966a 0x2ea62ef8ba891cb)) (q (w 0x2fc25e3cc4f0f7d 0x32c43df4bf18bbe 0x1e062ef8780989f 0x1efa5e2c5df1789) (w 0x321c3df4ac19582 0x28962ef8a24990f 0x1efa658cd250f7d 0x177c69f4cfb99f6)))) (q (q (q (w 0x288651087be9a0f 0x1efa576caed0f7d 0x1dac3df4a7394e6 0x239e47387be8ed7) (w 0x1efa5f7cbef0f7d 0x380c3df4ca5994a 0x234e46987be9a4b 0x1efa693cdfd0f7d)) (q (w 0x2bac3df4d359ab6 0x34fe72687be95d7 0x1efa4a8c9510f7d 0x39943df4c5b98b6) (w 0x356e72087be9a9b 0x1efa6d3ced30f7d 0x177c437489b9136 0x36a66f787be90df))) (q (q (w 0x1efa6d6c5df1e21 0x3d243df4db79e52 0x297e52f87be9bb3 0x24325d9cbb30f7d) (w 0x177c43b490d8bbe 0x1d963b287be90ef 0x27fa6cdc5df1b35 0x386c3df49ff8bbe)) (q (w 0x109e21387be9bcb 0x1efa080c1010f7d 0x123c3df4de79e96 0x306e60d87be891f) (w 0x12ba2a3c5470f7d 0x177c12f44af8bbe 0x90e2ef824284bf 0x1efa55acab50f7d))))) (q (q (q (q (w 0x28a43df475f8ebe 0x342668487be9453 0x2fda5c8c5df1721 0x1bc3df4bf78bbe) (w 0x2cee59d87be80df 0x1efa619c5df1865 0x2d143df47678ece 0x152e2a587be968b)) (q (w 0x1efa405c5df1015 0x16dc3df4deb9c76 0x307660e87be8b6f 0x1efa11fc23f0f7d) (w 0x37043df41d383a6 0x247e48f87be9b83 0x1efa6decdbd0f7d 0x8343df435f86be))) (q (q (w 0xfde2ef83f6841b 0x1efa2efc5df11f9 0x36fc3df48fd9206 0x36ee6dd87be9207) (w 0x1efa24ec49d0f7d 0x13ac3df4dbf9e12 0x23ee47d87be89d7 0x1efa21dc43b0f7d)) (q (w 0x36743df45338a66 0x37466e887be9b3b 0x1efa60acc150f7d 0x221c668460f8c1e) (w 0x221e47688388f7f 0x152a476c0c91a8d 0x24c441980f50f1e 0x2164398896112fa)))) (q (q (q (w 0x4622a5c7eb10ba 0xfe41d24cd18cc6 0x199c233884b08be 0x86c0c68ceb0b22) (w 0x80447081970356 0x192c08d811d0406 0x216432680cd1356 0x21720c6c0e300ce)) (q (w 0x4fa0d5c591074a 0x63401384630932 0x19c08d80cd0c9a 0xfe417281aa831b) (w 0x119c3b687ad023a 0x28dc033811b0a4e 0x26ac013846301c6 0x33401384630a4e))) (q (q (w 0x6ae033811b01c6 0x2364293cf4f10e1 0x30a44554ded8f4e 0x1cfc46c872110ce) (w 0x22a26f6c2e51bda 0xd6436a8ded16d2 0x6ac10088e1040a 0x3343d6818d05ca)) (q (w 0x19c08d811d01c6 0x14bc6da418d8eda 0x118c6198a368357 0x1db642c886e85cb) (w 0x13ce42c84d109e5 0x63606d818d1659 0x2652437c28d1665 0x162438b4a37851e))))))))) (q (q (q (q (q (q (q (q (w 0x23ba2c4c4d105a2 0x2cb60028061036a 0x38b26f6c7c91601 0x219a6f7c6490a5e) (w 0x3b0a6f8c85d08de 0xe7c3fa4df392ba 0x15746cb439f90e2 0x172c66b85c89bf3)) (q (w 0x1d61f080748b93 0x45a66bc2250d59 0x19c3d54dfd80ae 0x462702c00b1c07) (w 0x2b2a703ca550e22 0x194c0898e0b806e 0x20542c8834317f6 0x1a2470380a50156))) (q (q (w 0x17d2706c73f0e42 0x9841564e0f8106 0x386e1fc85f09c23 0x387e36b89610c81) (w 0x1882714c5370eed 0x1344ad4e2d8bf2 0x1f8c09788329c5f 0x1f8e33387b6825f)) (q (w 0x1fd2719c39f10cd 0x149e3338dcd0a4e 0xa3c31088a10609 0x38ee6bc87aa9143) (w 0x389613a8e2504e5 0x298a1a9c3531975 0x19343e042f185e2 0x32ee066828f1a8e)))) (q (q (q (w 0x313a4abc9570229 0xc642a14c4f884e 0x10044074e3d8696 0x33ae42c8cea9c7f) (w 0x80a720c8e10a79 0x320a721c06702d6 0x39d44384e4d8c96 0x396614783049c9f)) (q (w 0x25c259fcb3f0e7d 0x25ba72fc53d15de 0x39860d980df1c86 0x2af41004e5f9cbe) (w 0x184033896e9ccb 0x225c65d87ac92df 0x3464732820511ea 0x3a1c1b688669977))) (q (q (w 0x2e4c50088d907da 0x46c07180cd023a 0x1a5c36f873112fa 0x8147308d190f66) (w 0x397c65d8abd0402 0x15c410d43ed92de 0x2af429e8d690402 0x15c64b783ed1cc2)) (q (w 0x15c40b48e410bbd 0x15c63d58e5f12de 0x287a2efc4d108f5 0x169c6f7496f94da) (w 0x2af62b2862094db 0x298a0d4c1c50351 0x117a65dc9051cfe 0x11bc2e24d198926))))) (q (q (q (q (w 0x15fc41c4e41851e 0x1edc74185189cbf 0x399674186669cc3 0x13b63d584ed0015) (w 0x16362c681c519cd 0x1eea735ca430291 0xf3a104c7af0412 0x52c31a41bd837a)) (q (w 0x39ce47787aa9ce3 0x1d8a73bc21d0be5 0x10940804e8d844a 0x19fa274c31109d2) (w 0x10d470a467f8142 0x2afc4b78b33112e 0x2d765ae83bc9c2b 0x38260a382a31c11))) (q (q (w 0x30d2747c2711601 0x176c4d94e95979e 0x39622edc06b1aa2 0x2fd47c049b38596) (w 0x14dc5c48c1497eb 0x30d41998bf4982b 0x156c7164bf5870a 0x314e0e08c529aa3)) (q (w 0x398a716c5370f25 0x35040a44e638b6a 0xb2415b4e639cc6 0x31ee63d8c349d2f) (w 0x1a2c1848c430229 0x122446b4c438dbe 0x2482244c333186a 0x108458148d79c12)))) (q (q (q (w 0x153c5e38463061e 0x1c29b864f0c9a 0x193c2a784629243 0x7e41e7454f8a6e) (w 0x2cd41c68ad70b36 0x2344186830f1582 0x193c32685d30b06 0x32dc5ef88a30312)) (q (w 0x153e2a789210a6e 0x19345e3830f1605 0x17c42fb8b9d19ca 0x2f7c45181890a6e) (w 0x19346728bc6973b 0xc3c208891f0292 0x2f7c45181890a6e 0x1082704c54f173a))) (q (q (w 0xd7c5ce8e0908c6 0x2e76004853719b2 0x35d42c1830d1581 0x168c1198aeb1646) (w 0x14dc5ce804716c2 0x153c5ef88a30312 0x8f40a38a2095d7 0x118c21d800b0372)) (q (w 0x5a449085371872 0x193c5758bdf0a9e 0x8f400541b98c9a 0x2b5c59a4b9d9646) (w 0xe341af8d75186a 0x6e44bb8c5b19b2 0x153c5758b9d0c9a 0x6e629b88a31242)))))) (q (q (q (q (q (w 0x24210864d1605 0xc4c194832d071a 0x6e429b8cd918b6 0x2c1c48aec865b) (w 0x50c6d08583004e 0x193c2a7c5370b7a 0x316c4bb84170822 0xcb418781b919b2)) (q (w 0x153a490c64d0a6e 0x316c4bb864f08be 0xc3c0dc8cd906be 0x24843268537065a) (w 0x7fc0a18d6a9243 0xf1c32785bd1bc2 0x2484004823d071a 0x6e466c8c5b12ee))) (q (q (w 0x14dc1968b23061e 0xca45fc41ff8c9a 0x24861418240865b 0xce456bc41d0015) (w 0xc343268b031ade 0x6e429b832d161e 0xcb60ff8b61008e 0x8dc6b68c631585)) (q (w 0x2acc005864d047a 0x2c3c32783c7066e 0xcb418783111646 0x6e429b8b61008e) (w 0x193c560404783fe 0x11c2ca8311046f 0x8cc5e1432d83fe 0x902559c537028a)))) (q (q (q (w 0x342455985a302ca 0x51449041658a6e 0x5941aa85830c6e 0x5146b541658a6e) (w 0x6dc0b28a211a9a 0xce420e800b0ba6 0x16cc3268b031ade 0x16540dc85370626)) (q (w 0x59619681ff008e 0x11c2ca830d046d 0x193430941b783fe 0xcac21d816f028a) (w 0xeac602833703f2 0x14dc1998b350626 0x6e40db8165187a 0xcb40ff80470b2a))) (q (q (w 0x5142bc861282df 0x8dc3af8da0846f 0xccc0b78b350aa2 0x6dc1898165179a) (w 0x7fc02381d5065a 0x44a023c5370372 0x25c04d416580a2 0x26e4588918812f)) (q (w 0x5be08888910609 0xa1c1528cab1665 0xb7416f88e50292 0x33467b88e70586) (w 0x1f344d0883e836f 0x75644e81128373 0x7f402682051d7e 0x7fe0b481b311c2))))) (q (q (q (q (w 0x8de0a4827d0581 0x38e213ec4e50a55 0x55e5ab838502ae 0x1eac4708c4702e5) (w 0xcb60348c6082e7 0x1eaa079c14301e5 0x1a2c36943ab9ab6 0x168e4958ce08b2b)) (q (w 0x288244ec3df0861 0x4ac3cf48b18a6e 0x24866a885f28257 0x2686189835f1779) (w 0x2ace22f8ba315ad 0x2b064b2899510e1 0x20824dfc4c9137d 0x2b044df8867146e))) (q (q (w 0x4747b649bf90b2 0x16cc5b08367137e 0x11c451855b178e 0x5b41fc84190c5e) (w 0xd7c4518bdf08ca 0xce46668dc108ce 0x212a2d9c5371746 0x26fe2c888150996)) (q (w 0x14dc20e88fd1605 0x220c4d9883891fb 0x104422f49b39052 0x2a4d0c35f1342) (w 0x33642d988fd0086 0x27ea47ec5371342 0x107429949a18a6e 0x23f44d0800b1566)))) (q (q (q (w 0x344c59945338b66 0xb9c1ac86d50792 0x2124771857e91fb 0x28de756857e9343) (w 0x14e02c80530ca5 0x65c15982c11071 0x92c634805303e6 0x9cc46c821d00f2)) (q (w 0x13c44418d1304ee 0x198c4d08a371052 0xb0c32489470232 0x286c46c405991fa) (w 0x13c644188290497 0xb9e17385950d2d 0x158c2a183450c3d 0x28de6f187aa8b2b))) (q (q (w 0x2e02559c18d0f55 0x2a5425b4ac190b2 0x2a56200847308d6 0x1cfa561c85919a1) (w 0x216434b4ad790b2 0x2bae23884ee8d2f 0x2c3e42c829d1639 0xb4626d82d1122d)) (q (w 0x2052528c85914a1 0x394c5fd4b5790b2 0x164434483d902ca 0x205642c873f102a) (w 0x143c5fd83451699 0x2ecc005450f90b2 0x9d44ac811096c3 0x2c5c5be495990b2))))))) (q (q (q (q (q (q (w 0x2df62498d8e962f 0x282650487031929 0x4ec44081910185 0x26ea046c08d0926) (w 0x30ec4b6868903ce 0x221c41c88090e7e 0x1c5a0c8c8590c8e 0x1d3c2b546478cd2)) (q (w 0x278c574881e8e9f 0x221e42c8649128e 0x21ea437c85910dd 0x24cc74b4ae98a5e) (w 0x1c0c5ae4933953a 0x380239fc8590e7e 0x237411e85f5093a 0x1cfa24ec41d1836))) (q (q (w 0x2244607473f87a6 0x1b4a448c8591cb2 0x20a4094809b8136 0x7c642c81f0953b) (w 0x7b20f7c85903dd 0x21640f941ed90b2 0xc2642c830883e7 0x442183c859060d)) (q (w 0x216408a411190b2 0x44e42c8112822b 0x9d208bc859022d 0x216413b427590b2) (w 0xc1642c830484ef 0x9e2139c85904e5 0x216428d427990b2 0x161e42c85868a37)))) (q (q (q (w 0x185a2c8c8590b21 0x21644a7461790b2 0x2a4e42c8a92929f 0x195254dc8591535) (w 0x216458d465590b2 0x1ab642c86ac9637 0xd62361c8590d85 0x216437f435990b2)) (q (w 0x1c7e42c871e8dff 0x4623cbc8590f2d 0x2164398411990b2 0x192642c86488e63) (w 0x1e22548c8591521 0x21645dc478990b2 0x270642c89c09703 0x319a3d0c8590f41))) (q (q (w 0x21646324b9d90b2 0x2ef642c8c449773 0x27ba5fcc8591921 0x216441d49ef90b2) (w 0x214e42c88529077 0x22da45ac8591169 0x216433348b790b2 0x13fe42c84fe8ccf)) (q (w 0x385a462c8591189 0x21643cd4c0590b2 0x306e42c8cae8f37 0x250a464c8591191) (w 0x2164469494390b2 0x30e642c8c4891a7 0x225a4a2c8591289 0x21644aa489790b2))))) (q (q (q (q (w 0x207e42c881e92ab 0x10ca27cc85909f1 0x21644b4443390b2 0x30ee42c8cde92d3) (w 0x38824c6c8591319 0x21644ca4c4590b2 0x265e42c8996932b 0x26e2332c8590cc9)) (q (w 0x21642e249b990b2 0x236e42c88da8b8b 0x412454c8591151 0x21646bd410590b2) (w 0xe9642c83a4988f 0x2862562c8591589 0x21644f84a1990b2 0x2c0642c8b0093e3))) (q (q (w 0x1aa258ec8591639 0x216460146a990b2 0x3e42c800e9807 0x2e9a12ac85904a9) (w 0x21646114ba790b2 0x1d2e42c874a9847 0x2d3a55fc859157d 0x216452c4b4f90b2)) (q (w 0x2dae42c8b6a94b3 0x1f9a5d2c8591749 0x216466947e790b2 0x2f8e42c8be29893) (w 0x2d1a631c859194d 0x216464f4b4790b2 0x284e42c8a1298cb 0x3592456c8591159)))) (q (q (q (w 0x21640984c6790b2 0x2cce42c8b328263 0x3312648c8591b65 0x216462c4c9f90b2) (w 0x280642c8a0098b3 0xa62653c8591a75 0x21644cc429990b2 0x15fe42c857e9333)) (q (w 0x1352153c859054d 0x216442d44d590b2 0x2ce642c8b3890b7 0x19ba37bc8590ded) (w 0x21640f0466f90b2 0x197642c865c83c3 0x370a220c8590881 0x21640e44caf90b2))) (q (q (w 0xd8e42c83628393 0x1b6a4e9c85913a5 0x21645f546db90b2 0x2d4e42c8b5297d7) (w 0x322a5a5c8591695 0x21646714c8b90b2 0x2fa642c8be8998b 0x10324f9c85913e5)) (q (w 0x2164129440d90b2 0xc0e42c830284a7 0x32fa5a6c8591699 0x21643df4cbf90b2) (w 0x334642c8dcc8f7f 0x2c9a134c85904d1 0x21644494b2790b2 0xf6e42c83da9127)))))) (q (q (q (q (q (w 0x149a56ac85915a9 0x21646f6452790b2 0x336642c8e4099a7 0x3962450c8591141) (w 0x21645364cdf90b2 0x2cfe42c8b3e94db 0x381a66bc85919ad 0x21643f14ce390b2)) (q (w 0x271642c89c48fc7 0x25ba67bc8591bf9 0x21646f7496f90b2 0x278e42c89e29a77) (w 0x389247ac85911e9 0x21647064d5190b2 0x82642c82089ab7 0x397a4abc85912ad))) (q (q (w 0x216433f4d6590b2 0x35ae42c8e148cff 0x310a6b6c8591d1d 0x21640b24c4390b2) (w 0x5be42c816e82cb 0x7fa0eac85903a9 0x216473241ff90b2 0x35d642c8ea09adf)) (q (w 0x26ca4dfc859137d 0x21644d049b390b2 0x16642c80589343 0x2c03284f10f55) (w 0x216646a8a9f083a 0x47e354810d023d 0xfb2275c10d09d5 0x30cc54f418d831a)))) (q (q (q (w 0x5b45e243ed986a 0x64c12282808d53 0x1b1a0c9c8d1028a 0x93c05a8181039a) (w 0x172c2bf89811e86 0x286c22c84531672 0xf3418a83d301de 0xfe4135838707a2)) (q (w 0xd643b0803d0f66 0x12ac3de81190e22 0x1eac070841501ae 0xf4791841905ee) (w 0x26ea05ac415070e 0x12ac3d487af14a2 0x91602087b68303 0xa0664a86890225))) (q (q (w 0x114e01e83871119 0x147e41c851f106d 0x2451f83a91549 0xecc03780b501c2) (w 0x173c50846c781ae 0x29dc29c8d770b3e 0xf402186c70626 0x28fc2298a53070e)) (q (w 0x1bc05a800901ae 0x27c2363c0e10766 0x147c15b86cb0daa 0x309426184ab0f7a) (w 0x10c4c487ab18b6 0xc4c22385f5043a 0xf436383cd0752 0x35c51f8453070e))))) (q (q (q (q (w 0x3841d9806f0012 0x3344419451f816a 0x192c01987bb14de 0x111c2fa821d0a3e) (w 0x1ecc1e983a90626 0x262451883cd0f56 0x114c52986c718b6 0xf405a8a3f0956)) (q (w 0x1bc070804301ae 0xce1c380090766 0x245401f85d90799 0x35e201fc16900ca) (w 0x1eac3dd80b58596 0xe1c019853d007e 0x30fa01fc0e70f5e 0x193c6c744478892))) (q (q (w 0x240328a2488a7 0x1f4a28fc03f0066 0x12342778871161e 0x1b7c22f8467179e) (w 0x103c56b8697123a 0x27d41f480d71a8e 0x1ecc60f83cd07a6 0x147c1c3803f088e)) (q (w 0x1fcc3d3403f81ce 0xf4c2d287b70f5e 0x2a9439384ab183e 0x38407380d7007a) (w 0xcc1c3803f184e 0xfe4c087bc8067 0x225a019cc250066 0xcc3d581df040a)))) (q (q (q (w 0x35c07084ab184a 0x10c477403381ce 0x1941c38a31000a 0x3ab4182440f8066) (w 0x1ea2223c6970dbe 0x1a0406383af0222 0xc1c36a86290c56 0x4f479e8c250ca2)) (q (w 0x2fdc52182410be6 0x223418983a9005e 0x38407380d7079a 0x362c50780330012) (w 0x80c2a681df040a 0x103c46f8c750086 0x26bc1c3800500ca 0xe1c0328d8b079a))) (q (q (w 0x27c3e4816e83bf 0x309425587a905a6 0x3bc294802f0982 0x283c0ef864d14a6) (w 0xe1c03283cd111a 0x38407380d70086 0xbe2078033000a 0x27e6858be31019)) (q (w 0x21fa0efca8b0fbd 0xb4e41388371a36 0x103e3d98e810a35 0x147e56b86891dd5) (w 0x14ec6f384191475 0xe1c6138d771b5e 0x2e943ef45d9807a 0x22d43dc46c79006)))))))) (q (q (q (q (q (q (q (w 0xc5462787bb1bea 0xe1c00283d111be 0x14e4073803d0066 0xbe01787ab0bb2) (w 0x176607080d70955 0x1eca365c0e10f51 0xbc51887f398ce 0x1764019803d070e)) (q (w 0x3d74005402f8d96 0x16346da4033805e 0x178413a438786da 0x30922c6c28f0c46) (w 0x6fc60845d981be 0x24c412e87ae8d97 0xa6c32c488d8e62 0x2ee444b8b0105b2))) (q (q (w 0xe32468c3590daa 0x19340ec8583061a 0x155c32789c70462 0x6cc6f581fd0a76) (w 0x940b380051902 0x87444648df80d6 0x22360b388df050a 0x34340cb87550f5d)) (q (w 0x81458048df855e 0x26ee0d681fd122b 0x26ec0a48abb11bd 0x237e10e828702ce) (w 0xeec38088f30f5d 0xe04382852b07a6 0x6b40fe81d906ce 0x12ac55d84e50292)))) (q (q (q (w 0x237c08e8cab0f62 0x19346eb82850466 0x1ac033804d02ce 0xa1c4f543bb911a) (w 0xeea46fc305056e 0x321411b43bb87ee 0x8de0b384951a82 0x1ddc29d81ff0f51)) (q (w 0x37ac03380d90956 0xeec0d9888d046e 0x8044e882828367 0x7fc521820083ff) (w 0x6cc47080051a2a 0x4c20d9c64f02ce 0x2d02098c1b30956 0x4c408d85291aee))) (q (q (w 0x1a40c041318c9e 0x23c2098c131009a 0x279410141818a5a 0x6d60da85d30a5a) (w 0x2c11e81811a99 0x17e470d4181836a 0x1e220dac8af1a72 0x19120ffc8cb04de)) (q (w 0x256211bc2cf15e6 0x442137c09d024e 0xb3e04e81270d12 0x8bc26385e1154d) (w 0x19c433986b50616 0xd3c03b84390116 0x93409380b9016e 0x19dc340811080ef))))) (q (q (q (q (w 0x1e144ed862500ee 0x49c04e826f059e 0x33a455040778902 0x2de29b8ca48117) (w 0x1fea05cc1291011 0x130c56241278252 0xb6c0e48896849b 0xc6c6ab8ad68393)) (q (w 0xb3e3178c4a84df 0x15b2185cadb1051 0xc245b6824f069a 0xd3e36a872b060e) (w 0x32ca1ddc5410bcd 0x244466f44399482 0x2d8c31044819272 0x35b473f8112898f))) (q (q (w 0xd3a294cad70d12 0x7362e685cb039a 0xefa2a0cc6f1e75 0x2c21dfc057063e) (w 0x5941778b1900ae 0x394c26c881485df 0x136656b868902ca 0x96613282590be9)) (q (w 0x16ca132cb1f0f55 0x67c4ea456d921a 0x19a415b896d0332 0x17863d785cb8d2e) (w 0x2f0a322cf351191 0x7142d846738a6e 0x21c2aa845e8b63 0x155624b8a72810f)))) (q (q (q (w 0x29cc20c8bed092d 0x107620e8e0e8cef 0xec235aca070f55 0x32221e2c3c7078a) (w 0xf2c3da43c78932 0xf4c3dd87b71d06 0x75c0e885dd19ca 0x16e4666810b1a46)) (q (w 0x5242f780bb0092 0x2aec0b182850506 0x8c00e804d023a 0x2dcc1fc8d4714ea) (w 0x9441e38651121a 0xbfc2f04049804a 0x241441a40bb8416 0x156c2ab80bb12b6))) (q (q (w 0xd6436a828f132a 0x33c06680490f5a 0x351c3e0846709d2 0x118c53a8b730f62) (w 0x1eac006800704a2 0x8c026811d19d2 0x1261e38069004a 0x2ee2318c3308c9)) (q (w 0x12608e80490235 0x156c3e489950f81 0x8c13385570922 0x2e8c23380491ece) (w 0x38c5bd410b8672 0xce400380bb0216 0x124066815e8217 0x1eec16582b882c7)))))) (q (q (q (q (q (w 0x1eac50d87af03a3 0x99c02680670c9e 0x58c024811d0236 0x58e61288f480cf) (w 0x19e085853300cd 0x2632085c1970b41 0x1ef43dc87c1053a 0x3224327864d08ce)) (q (w 0x99c3d280670236 0x31b2024c11d0092 0x4746c7852b065e 0x19e0248cab0092) (w 0x12aa15cc0491955 0x21a2033c04900ce 0x49c41943c79ee2 0x19c0248b7c824f))) (q (q (w 0x363a033c0491956 0x840248cab04a2 0xe661cc88088797 0x80610089cb0405) (w 0x1eac66d8ac10779 0x322418a80270402 0x98c06383d304a2 0x30404880ef0f62)) (q (w 0x19c1e5811d0926 0x124c04380490572 0xf2c003811d0572 0x2c024c0491b1e) (w 0x12aa033c4ab01ae 0x2532033c06701a6 0x30d2033c0670092 0x29f4189408788ce)))) (q (q (q (w 0x32c0248aa08183 0x292a15ccd470407 0x57c68c8b69007a 0x80e15c80670406) (w 0x474440808d06b9 0x1eea15cc4930092 0xcf42128b4d008e 0x124128845f062a)) (q (w 0x242c585849307a6 0x261417e8cd686bb 0x19c1ae87b4877b 0x32ac25582b90c9e) (w 0x1a5a1aec2030f62 0x84c32c43cb8dbe 0x80c1ae8d8e8923 0x13a61018d8e86bb))) (q (q (w 0x1eea2d0c60b0be9 0x25b442981970b3e 0x1ebc3dc87c10aba 0x124c61a87bd07a6) (w 0x1141f383ef03ba 0x31b401d82c30c9a 0x3bc048811d07d6 0x12ac15c80490016)) (q (w 0x13a41ae82031956 0x28b4636403b80ce 0x363c25584930a56 0xec101811d1956) (w 0x3be1018caa8123 0x174c1b38c710f55 0x1ea40058b8516aa 0x258469887b10f7a))))) (q (q (q (q (w 0x2e5418a83570e06 0xc346a5846315ae 0x14ac32784c304b6 0x19c024811d0926) (w 0x3bc048803b0406 0xb2c32041dd8a76 0x7746c7425b8bf6 0x124c29541dd8406)) (q (w 0x3bc0ee810109d2 0xec033811d0122 0x2463268d8e80cf 0x12aa033c20300ce) (w 0x80c08e852b0a3a 0x2f1201dc0670076 0x118c154825f06aa 0x80c01d8d8e80cf))) (q (q (w 0x80c655820316fa 0x23468182508077 0x124c255800b1102 0x2366c78049023a) (w 0x32aa077c6f70c41 0x354255408d811a 0x37c046c08d0076 0x36c024800b0076)) (q (w 0x1a5a01dc03b011a 0x9b415a40499446 0x14c32c8ca70332 0xa2c14482fd02a6) (w 0x1eaa029c6b10602 0x2dbc1d2408d99e6 0x1fa441d885c8203 0x5ec0bc81ec8333)))) (q (q (q (w 0x294227874482f3 0x80e24a87aa83bb 0x178a12fc7590f55 0x3a2413c82b9843a) (w 0x2954433435582aa 0xd761658bbc86af 0x246a1f3c2c71431 0x18c43d5444f858e)) (q (w 0x1bfc31e8b32892b 0x1eaa274c29d0b22 0x37fc5b54105820a 0x2dac3fd451d8f56) (w 0x20343a5884c8b73 0x38f22f0c86710fe 0x178e583865f1b32 0x198c388858d08a9))) (q (q (w 0x38a43d5458d913e 0x31046ad8ac88bdf 0x1bde16589f08c63 0x21ba3accb6b0f55) (w 0x1b945fd47859d96 0x1c4c28083431c7e 0x1b9656b859116ae 0x20143fe87a11001)) (q (w 0x1e843dc48818ffe 0x28543bf488d8f6a 0x1c043ce84d307b2 0x19242c88b570e22) (w 0x5941fe48e18232 0x1c043ce83d91a72 0x2d5c055868b0e22 0x1a5c08c86490b22))))))) (q (q (q (q (q (q (w 0x24521ecc31b174e 0xbec49c4701850e 0x1c442c6835685f7 0x189445e8cc886af) (w 0x33443e047118ab6 0xc6c3ce8378917b 0x3fa1bcc3f507ba 0xfd41ee846908da)) (q (w 0x2c6a07fcb110636 0x18c2478c8311e6e 0x11bc58d463188de 0x25a45948ba09217) (w 0x1ed2372c6e50f12 0xaac1fa49158f42 0x1b8c00141dd83ba 0xdc45ba8cdc8557))) (q (q (w 0xf741bc879d1796 0xdc61fa831b1622 0xde63dc89150f61 0x1b5436682fb1115) (w 0xbee398893106b2 0x1b8e413874b1041 0x1404233824d0a55 0x93656b8713023a)) (q (w 0x16e2280c4810f59 0x382c64f45b99a36 0x1c84411881b0dca 0x2b5c34486d315ae) (w 0x100435949158f66 0x246e3698b928d67 0x35aa4ddc2011965 0x328426a49c78596)))) (q (q (q (w 0x272e186833a89ab 0x27463dc8b710f61 0x1e221b0c13d06c1 0x374c6a849d5815a) (w 0x7cc3fb81f093b7 0x279666d8a628fef 0x10e60b484391375 0xed633383b50969)) (q (w 0x2cca095c29d0255 0x27ae14389bb984a 0x10e2503c40d0f55 0x2b5c3448113009a) (w 0x206c55884d89423 0x2b5c48e8a0d107a 0x2054729850e89b3 0x1a240b2882b10fe))) (q (q (w 0xb64263481595ae 0x44c26483b4898f 0x208a1dacad70d12 0xed441988711a36) (w 0x1b7c0868b9512fa 0x32fa1daca110d2e 0x2ac32f873b0a62 0x14cc308833a8a63)) (q (w 0x14dc0b48ab9173e 0x136626c88328677 0x281a50ac9d30ca5 0x43422943b5876a) (w 0x15021dac3b5145b 0x2ee414388211c26 0x391466f82e91562 0x1b34165891d0dbe))))) (q (q (q (q (w 0x20c44338ad70d2e 0x4341da885d0efa 0x20ac1658938876b 0xed632783b48a83) (w 0x24e621c8ae71789 0x12f2240c2cb0901 0x14cc3d944bd8596 0x13446a4a31815a)) (q (w 0x2947558aca9477 0x15446a87b3158a 0x327c390804d009e 0x1eda51fcad714ce) (w 0x13c46a87b30dca 0x290629f8c9f009a 0x292e5088beb0f55 0x1644043c0870f65))) (q (q (w 0x20f441986310992 0xed450887ab1482 0x2072520c64f1496 0x2956416884d1a36) (w 0x29de41e8bc10ca9 0x29dc51dca3b193d 0x2452550cc3508ce 0x1b7c52a8aa10c9e)) (q (w 0xed429f8a410d2e 0xed61da87b0922b 0x1eaa520c6df060d 0x522550c975097a) (w 0x241c4891f1136 0x15cc451489b8a6e 0x8f459183130652 0xd7c61a889b0016)))) (q (q (q (w 0x14dc5578c2d179a 0x20cc79b89189137 0x2a8655087ae923f 0x27d47c083a70bb9) (w 0x123424b82050ab6 0x227c3e583090c4a 0x1cd439780770dbe 0x1de23389190866)) (q (w 0x2f0403b864f1065 0x2a7a03bc83d1036 0xd9c026871d07f2 0xe9e1998941079e) (w 0xe9c4fa8411153d 0x245461a833300ee 0x26a03bcaa1076a 0x193c3d988331e6e))) (q (q (w 0x21c204dcaa11036 0x312441143a79892 0xa3c056818a876b 0x1ecc32783a7076a) (w 0x1de03b809b1542 0xf3c0a5804d13c5 0x1dc3da409b8ab2 0x119c0a5871080ef)) (q (w 0x62e61a8cbd17e6 0x1de086845300ed 0x1eaa1d3c4bd140d 0xddc4e943b59422) (w 0x10341da43778342 0x12361ee89c48823 0xb1401a82131ca9 0x308c64f8a67058e)))))) (q (q (q (q (q (w 0x220c11288cb0eaa 0x1dc3de44bd9056 0x1c761098c028e23 0x2a843d784811051) (w 0xb1c38e491580ee 0x111e3d6844711b2 0x245464f805100ae 0x1dc55087af097a)) (q (w 0x2134240881c897b 0x1ed455087af097a 0x119c61a8f368903 0x1c762cb8988897b) (w 0xa5c16381a11431 0x23a41e4820f147e 0x284436f86b10f56 0x9ac1d9853f0d2e))) (q (q (w 0x11bc61a87b2922b 0x24543de494188ce 0x1ebc24080770f82 0x171441949158f6a) (w 0x262625e883d1782 0x1edc66c80870b89 0x1c443e08ead0f5a 0x25624f1c9150902)) (q (w 0xccc0c7495989c6 0x8944ac418f986a 0x256661a87ad0926 0x25643d98ac70f59) (w 0x245424087af1d5a 0x3514711448193c6 0x1eac2988b4a922b 0x9a45c18d01122a)))) (q (q (q (w 0x1a2c29f87b10f82 0x2e544ef87130d2e 0x100456b8721021a 0x932298c03b0f66) (w 0x14b465f491587a6 0x11ac19249599c46 0x338c08b8345002a 0x1a5c3458b4b167e)) (q (w 0x2b5c39084b7072e 0x14c2192cac50802 0x14c63da848100ee 0x1ecc05683bd0f5d) (w 0x14c41dec7ad0076 0xe455445318902 0x2ac05288f703de 0x1eac1078325021e))) (q (q (w 0x1c8425b8959072e 0x1a5c56b8ac50d62 0xec3d984010a7e 0x1ef43d783b30f82) (w 0xef403b84810a62 0x1eca01cc7b50902 0x299c02680ad0912 0xd3c2e64397993e)) (q (w 0x10e43d5434f87ba 0x10e629b8e22877b 0xe9e42683a71079 0x311437c83771cb9) (w 0xa5c14d82c70282 0x15fc4c0820f009e 0x1a5c4b487ab0d62 0x20b44218c9f1422))))) (q (q (q (q (w 0x9ac29f83a70822 0x123441943778f6a 0x20ac5188814874f 0xfe45c187ba8903) (w 0x33443d9853308be 0x26e41fa84670902 0xd643958a6707ba 0x1242240cad70e42)) (q (w 0x2c0472982c7058a 0x12044b288231666 0xe9c64f8a6700a2 0xe9e01c871106ee) (w 0x102c39082ab108d 0x2b5c0088a310146 0x20b464f8a6712d2 0x33642e2847d08ee))) (q (q (w 0x210c40e89a11dc6 0x1c441bb83a7109a 0x2cca155c0770072 0xa3c41883a78596) (w 0xddc15588671042 0x2a45eb42ab8e22 0x274c5b286ad1aa2 0x25ec1b682110426)) (q (w 0x2f0441b88d919be 0x1b1436f883d1036 0xdde34b868b02ca 0x327c02b84470f81) (w 0x1a5c345816506ee 0x11c52587b50f62 0xe429f87110556 0x2fec37a8a148557)))) (q (q (q (w 0x13c1ef83e1098a 0x1242c5859100aa 0x20cc25e84390f56 0xdde2c283b3107a) (w 0xddc21c894b0f55 0x102e25e8b1a86ef 0xb1434e44479066 0x83c40f8179058e)) (q (w 0x20644f888e90576 0x1b7c35886690f56 0x14fc43f86971422 0x3e0c3d9417984d6) (w 0xa6c163804d11aa 0x1540278a67052e 0x1eac2bf89810502 0xddc22381791422))) (q (q (w 0xaac01c80770f7a 0x12247c287b282f3 0xa5c14d82c7009a 0x15fc4c0828114ce) (w 0x1ebc3e08a110f56 0xaac03b81790f7a 0x262441c41798f6a 0x5e415580770577)) (q (w 0x3ab21bbc039008e 0x257c2e2444782f2 0x227c49044819046 0x52c342821d1a12) (w 0x28c443e8c21155a 0x111c3d985370902 0xddc38887c11d6e 0xe403b80470a6e)))))))))) (q (w 0x21621bbc1790556 0x30d419989a500d6 0x2a72035c4f10f56 0x21b403587b310ae) (w 0x5e4155803900ee 0xd7 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,2877899250978160459782),(7,53174921293816299727917475598088454154),(21,6752269527285920596103),(22,136903090692231),(23,14698537099),(25,1058466873409659014),(28,9150625511933110804511),(29,1761313),(31,131945422250016),(32,1117019163707097185),(35,1058472921126355058),(36,2147737614),(41,8783060808604306422306838868664338),(44,74962256289203565623631904),(46,2877827193384122531846),(47,215425142586378732116673421322),(51,5050914267818050115006633964879987),(53,5030609577711653627392402311610399),(54,579425459663898571157869510815),(55,102816619053134),(58,4169401056007138213937),(64,116560246309013),(67,127007485272150),(68,10183021592041931055122),(69,788217906391654538),(70,113810192195630),(71,75264635128894884081279129),(72,16711401505),(73,7969952807730373927048),(75,1841989291702673418),(77,6125859696912937899834266526113839),(79,5030592233855168493473991294713886),(88,25993897478173524536410118),(90,7181131823),(91,71032915243979706371031154),(92,1080950779504500769),(93,981902929555505267),(96,118211728785612),(98,8855446063958139985952),(116,102265185861767),(118,72543814300120753308565536),(119,940948080690393990574039859256),(121,8671005642625155195053),(125,3383355),(127,479173070185680136428511368532915827367968),(128,118761684959323),(130,11806758473766678151200),(133,1062978719843958827),(136,157232310509590),(137,157232310509582),(138,1288047087694561294),(139,157232243326990),(140,420),(143,67706561215907175256784927),(145,72544220164525770350887084),(147,1008908581716049953),(149,1441218405171699737),(150,12987624804168506245152),(151,1008908581581832225),(152,581899828179271868755894919228),(160,222104838832168),(167,963884132261617799),(169,130868396936808676827742222),(171,8855495625552529318023),(172,14462490573459618586630),(175,10470228001),(177,12482707504),(178,1288072926284996619),(183,270246766115545110),(184,1932092624492707862),(185,71032878246906565814698030),(188,74961924193756048273965087),(190,7248511035),(192,59487983430843824204086613973555535942),(193,127006882013353),(197,4685796232328693161147684136353847),(198,74961924054142260266393715),(199,1058472921126330575),(200,8855274911783164182575),(201,5030631863352111817015977063891059),(202,136355549880457),(204,8265123215508593377328),(211,32038452901873012317683722),(212,10994750418568285085706),(213,109412029908202684592807978),(217,1058469619772547207),(218,62480652945560966867165760774480781391),(219,842273747042017394),(220,10552501493742019657759),(222,68010157995617108115374222),(228,6509821981),(230,560846487607681651636061303842872865718304),(231,6752305564330484711562),(232,1053874751619325966),(233,842273747243212914),(234,252227969559552014),(236,129206173704365),(237,7140111359747547682037212211576861),(238,3925385790960909101270588482468219842956877847),(239,96719895442921293625950238),(240,96722773211589328304013344),(246,1360113478899417126),(247,1360113478899417102),(248,1360113478899384334),(249,1360112928808026126),(250,127007485706326),(251,72846304045475188767637681),(253,833262149740863630),(255,2213875032562933694495),(256,833264898855452814),(257,8892172917275247042606),(260,8633913958152859410463),(262,69823472938063306794721394),(266,4132304886632685076520),(267,1085496714558021798),(268,1085494515534741673),(273,1017933926738837618),(275,2332742040212997880927001661210630),(276,13651113095329265180691),(278,34456378341592113233592338),(280,1049441529796853926),(281,100617462112370),(282,102816485367922),(283,1711540487900848173),(285,102816619585650),(286,100617327632498),(287,1017931725836279922),(289,6936818044912748806259),(290,1117019166458962054),(292,1035928528602734689),(293,1080930434713772064),(294,68009751716821545016410145),(296,123709488152729),(297,15089945617879466836000),(298,66528171884636),(300,115461137539186),(301,1711434386572673083),(302,21072666674),(303,1121523314097201198),(305,972877036053012616),(306,9150666051477992169518),(307,15033630753),(308,856757880895007686586643243027),(311,463918595677175822),(313,1396146674501828646),(314,1396146674501828630),(315,1396146674501730326),(316,1396146124410372118),(318,8302021240248908120221),(320,25840670990350),(332,25841274978329),(339,131953072734240),(341,74961924193767043591569439),(346,1414163272303001642),(347,172627352576050),(348,6644457523),(349,5030631862748202404108116278329376),(358,1414224295198384181),(359,131957033476273),(360,36574249231377032057978909),(361,96723216208175473514856480),(363,126454307012669),(369,36271980955053816499568689),(370,65894390160753530367959155),(371,391843407305375775),(372,4464548965583128100895),(373,1040445877024710791),(374,1072111691360831840131811246127),(375,47521746761534239977301490485610872850),(376,4243016879570935865366),(377,195611453197918226425913270294),(378,14508844018487257410486286),(379,963884131993116811),(380,11807033199941285961760),(381,63225878470688),(385,63145794518835847095676071233095958580),(386,175925887434784),(387,175925887369248),(388,175925618933792),(389,8855274924974552252467),(402,299616249887921613549110288406),(405,71032730763038616022532234),(406,118211392823431),(407,118210990121095),(413,72846451641940827167907954),(415,4746653365566915461932288912212102),(423,68462706006797076615730139077420613664),(425,127008157278374),(426,7261870192064704909931283600498710),(427,1042420474522404676952757035030),(428,413),(430,4464630028177330602016),(431,1058472920589369458),(432,554652754386370299376553853062),(433,15975272211790069760031),(440,263428914408203592401049964223101294572569326965227551),(442,12349530171),(443,614089292400828624847247769631),(444,8486484171882576412759),(447,8486434621845811880075),(449,264934886176913988712671625231),(451,60149737269758787654810196241998233606),(453,1058470171944280203),(455,126039372185942637794705468),(458,1630361895557537869),(459,571996307864560916415601967135),(460,931005871798895143896989761566),(462,1612345298024603689),(463,104581233990618070041452626),(464,33853944816850376856010792),(465,113813212414094),(466,6174761042),(467,3959881760),(469,9187537021624724111406),(470,8634058098081557733406),(471,963870386419859479),(474,1040432122323795999),(476,1504317188130594886),(477,111829918476949987696984103),(478,127005875093550),(479,12322888955435275247623),(480,10469253151),(481,104580717400720310513917982),(482,71334740857013389673750668),(483,1035951070201561121),(484,1441214007192444960),(485,321),(492,284757342454557254828966543391),(493,4464621020979418177569),(497,3542153209056389070920),(499,50180425797706665224329715836525076522),(502,8523377664983972331635),(505,131956429430990),(506,12987016787981905813536),(507,837770147750010995),(510,34759827421229969580310534),(514,8634008573885799587975),(516,71032693905580366274576518),(517,5030609577711247799014534364479520),(518,43433863675935),(519,963870377963151374),(520,1040432124538388511),(521,34155991763778153507840032),(522,120410819158130),(523,117112149532786),(524,120410953375858),(526,134154848198770),(527,120410684416114),(529,8117553798412569755763),(530,981901281160478835),(531,15167807602),(532,932345739991900206),(536,940870701837821535947617566792),(537,53332219985949),(539,96218006151325),(540,74962256311735307723989106),(541,8338910223695779127410),(542,856720401538786439463030382670),(543,7859263338288086687922),(544,554661820739554943553971159065),(545,12987052816778924843040),(551,1441184319573172256),(552,47756517887885026393448479),(553,16174530593),(554,1540279456911474710),(555,1540279456911376406),(556,1540278906820018198),(557,8523332624586430890122),(558,119310703116321),(572,1837521980254421017),(573,1558308699163549783),(575,123159194951713),(576,5030592243527460624725245327491104),(577,123155906756641),(578,36271058496239748084465688),(583,846779546564911218),(586,9150666051479267237934),(587,119311441690777),(590,118209782112370),(591,8302025738900263403673),(592,14832836817),(593,1117015867454570701),(596,1008919576832491553),(597,10604478497),(599,1117005965138223182),(600,1558296054712647754),(601,4543650976844674457477683794411550),(602,190221686366282),(603,190221619183690),(604,846779546028318867),(606,74961924220789191112073274),(611,62476170260689030679217746592852770865),(618,554663029886699447825213947934),(620,41210611589652314130810148616587698199),(624,12987052816778589241376),(625,83566574952471),(627,121510733349021),(628,544988887131619353),(629,9150580456140795289631),(630,8670902068627805093934),(631,1585320401054597152),(632,9150666024533581226016),(633,58829979639837),(634,1080963976328511545),(636,63778184716348),(637,12987624806367529459744),(638,100065758928919),(639,3579082725447983947798),(640,6715159841611134230560),(641,981870490875019297),(642,981871590655082529),(643,56831271426894235342291427456484769871),(644,118761685336198),(645,2454453841690544221455374980022290),(647,117269752542751101043810383),(650,1585320401323098192),(651,1035946125620830322),(652,1585320401323032608),(653,17594266599438),(654,581888338956181413760757661727),(655,819741999438757902),(656,132503030833198),(657,2066251526631850164238),(659,614085967374930066595136536608),(660,247719422129856535),(665,129208120172658),(667,129208120270962),(669,15436898419),(670,15705333875),(672,11585672271060798431291),(675,62678270173213),(676,891425031574052344718489354278),(677,1008926175781945440),(679,2765619115073187683853327991137435515696070770),(682,986406529585586290),(692,1044962120431624238),(694,8671010166018608849031),(696,69823362131476081516896302),(701,3579069218500345569320),(702,93468018745393),(703,62126165450784),(707,3221487645),(708,114860719424477891580616733),(709,4464621025927287398432),(710,127243907144467899847467030),(712,53332488683552),(714,113652235457531251960594505),(718,282266651374322594358569009170),(720,1121513419297931378),(721,1008909129861562429),(728,33853944816841031007166504),(729,1058472920454586482),(731,896319142465953906),(732,6490952957883332988625986540273694),(740,7464223873909382567510261274902572),(741,2213875031462885261318),(744,129207784317098),(745,129207784300683),(748,10671448125),(749,1085494517682266247),(751,1558308699096408093),(752,614088989689704316686761353303),(753,32702370422052108271164855555639993704510256136198),(754,716148216047607841),(756,8302021240799134081227),(758,12618523262569463603279),(759,8855495628299160141870),(760,134155586912370),(761,134155586650226),(762,134154512908402),(763,124258908258418),(772,2454458798287142560720491316052000),(773,136905641074802),(774,136905640812658),(775,9150643533480057020530),(776,1085494518957334663),(779,3579082729847909646368),(780,940945655496914586780666634288),(782,7708226809830834997905606192988217),(792,36574249231378683204468767),(793,9150666051479267631239),(794,93469629595694),(795,9150666051479267647654),(802,702628070041542716),(803,238048294428714),(804,424),(809,213856219643910),(810,66528171720760),(811,16643465271),(812,213308745809960),(813,34456525915544702910005266),(814,2332729671694044334416522490560518),(815,224851335921670),(816,224853617901608),(817,3449143),(818,4169432579003828797472),(819,53332488618016),(820,3547451),(821,34156102421726247030218812),(822,1032478264744939676290152759368),(823,36574175493933735849885736),(825,71032952232041246404968562),(826,29319845736439718850330655),(827,1067473522639708274),(828,3547417),(830,3416349),(831,11437526309087280939033),(832,3383583),(836,3514655),(837,3547423),(839,216057524879400),(840,218256548134952),(841,986402128586334346),(842,213310893555784),(843,432),(844,103366643826827),(845,3186983),(848,3186987),(849,6774587278111916776881606179225670),(851,3350827),(852,8523233532199616700531),(853,1116992773615460380),(854,30790016974870),(855,463901001343385614),(856,3547439),(857,4464630029828477116445),(858,87420973473838),(861,3350835),(862,3383607),(863,3039543),(864,34154183771167204275593238),(865,544983387359035417),(866,3547447),(867,8264852999530279600158),(868,3350841),(869,282267558142474281625288245266),(870,3959816224),(871,1927641249855528992),(872,1711434386572542012),(873,1288077325875019807),(877,13245307242607756640304),(879,3547457),(880,3187043),(881,579421831557859770564293869599),(882,2332729673507765141262236626706442),(883,27506272503542194532073478),(884,3252585),(885,222656742391880),(886,224306009833544),(887,3285329),(888,179775788908616),(889,25994783138088232987738118),(891,11806956639300933345312),(893,17531343052985563827470346),(894,299615645461887276137289482254),(895,66528238829624),(896,12416589856),(897,3514703),(898,123709622419609),(899,3318099),(900,3187027),(901,3318109),(903,3383639),(905,3514711),(907,172627352576042),(909,1630365194696540234),(910,71032915320550245952512142),(911,544999334170427496),(912,3514715),(914,29017651170518961222123548),(915,129757606928499),(916,396364600662482975),(920,416),(921,1824024375511933004),(923,1044962121572802695),(924,8486511163792654278743),(926,11812298798),(927,63169731774145141888139278),(928,3449191),(929,3481959),(930,123624987840968476690931730),(931,2957639),(933,4243233072146943696927),(934,297137346941367964621597106216),(935,15053047625036465766440),(936,109416642166234889975349290),(937,3416427),(938,3959832618),(939,3481963),(940,11806974655894640771104),(941,33853797224878442478633000),(942,33853944816845430664527921),(943,616562451916671906465533198450),(945,1666398390298755122),(946,1013428127685795954),(947,1121516718168154226),(948,103915594293390),(949,1099002566443196530),(950,74961665939322519102947388),(951,932341341542989970),(952,3449203),(954,36272091640008665385730100),(955,1080993118353318063),(956,71031734548770148672716938),(958,1008926173902356513),(959,846853145309220565352855535686),(960,69520097640890996618215539),(961,15348200029416728420384),(962,29319882544341879888281625),(963,190229672329307),(964,2147737622),(965,126455515504777),(967,114860719424482289627127837),(968,34155733468823775514845216),(969,8670987648569691291822),(970,1040455773166362759),(971,508960090381549647),(972,136351858475181),(973,7785513052),(974,1504253408134668358),(975,1441184320109936669),(976,4243215057748501389391),(977,69823804979453883109982376),(991,1360182752561119246),(995,136901480038553),(996,136351656902713),(999,15385098021163707629627),(1005,1080992564033462302),(1006,100616522227758),(1009,123151476981792),(1010,927827290380279867),(1011,48384350666774),(1015,1053928081825964123),(1017,117659958247455),(1019,91282754872004453815599118),(1029,70730646661362233630933022),(1031,846849518089030855946956030024),(1032,1414230892335292473),(1033,100617260425262),(1035,1080992568462647392),(1036,9150639005139001606187),(1039,26391433527334),(1047,8265105217604838694970),(1053,53332219920413),(1061,8855419053355559501905),(1063,59487983428382150590640564383324520527),(1064,8523364152535823220878),(1065,62129588469840),(1067,9150666047630171045977),(1069,544988887333396560),(1074,132506923163787),(1079,32989040082969),(1083,981902930159394931),(1088,569518312424578215683681878046),(1090,8855364983771751915550),(1091,264937001981583770549313855506),(1092,129204093018158),(1093,175925820325920),(1094,8486484121852985401423),(1095,1085496717980688557),(1096,36573216047057574356574222),(1097,1441214007192518703),(1098,7261716728910819167369514036420638),(1099,4026925088),(1100,2213825479221526577166),(1101,72846451641947425848352882),(1102,63140763971220427259786144653282779208),(1103,3449209),(1104,4464634540573118095392),(1105,1058473471284658290),(1106,1044962120432017454),(1107,3383599),(1108,11807033199947459985440),(1109,104581234035681554105860187),(1110,981870487184015392),(1111,13872496542763753201752),(1112,9150643533478043730034),(1113,355810211233259542),(1114,517972787932479526),(1115,63779392733266),(1116,36574286156395326617550880),(1117,10551893420373096783894),(1118,1116946039740956704),(1119,36573880323514957748928556),(1120,53330005327897),(1121,123705729720462),(1122,544999334170386520),(1123,1288059732078338073),(1124,66528171753532),(1125,4027015218),(1126,1058466873409683663),(1127,12282380345),(1128,213313376354336),(1129,801703412009492540),(1131,1121499123834781831),(1132,66524144861216),(1133,544997684231667760),(1134,101167351881842),(1135,96725650948698618875830304),(1136,282279648729002655303472824352),(1137,11142297321521979711530),(1138,102816686727282),(1139,846779546565165170),(1140,1441214006924009504),(1141,3221479453),(1142,123155973824545),(1143,8486322025257252274310),(1144,614085967375191324302462369824),(1145,3473467),(1146,4026990640),(1148,15032655903),(1149,136903627808882),(1150,9150666024530091565088),(1151,842271545871089778),(1152,1396182408629731366),(1153,118211795427442),(1154,175925820325936),(1155,136355885252793),(1156,13577348635934796931113),(1157,544988887333396512),(1158,981902925864427635),(1159,1771099123350495289358),(1160,2629947),(1161,3578934093467349237791),(1162,68006320514335244557008929),(1163,36574249231379233027620896),(1164,1585320401255989280),(1165,57494912166266088324436146942078353439),(1166,3514721),(1167,871584749322829038140640411680),(1169,3121473),(1170,508965588342104106),(1171,120407060529286),(1172,14698127494),(1173,12550643846),(1174,3383643),(1175,481918149437308975),(1176,3416379),(1177,3578934090167539179542),(1178,86320656105530),(1179,4169455099202062680104),(1180,571990564692568890776063557747),(1181,10671595654),(1182,3099395317540793450536),(1183,1013431426891784399),(1184,1040445321497026649),(1185,2914918868503589281806),(1186,62129588273200),(1187,3481903),(1188,67705712620638843091812430),(1189,62126366777376),(1190,14698143878),(1191,4464634531777025081376),(1192,15385386260885775540284),(1193,2029358041783033077782),(1194,517972787932512298),(1195,26599578134303431016497166),(1197,463901001410535438),(1198,127005875388591),(1199,9150593984536427307062),(1200,3416445),(1201,128105185640615),(1202,1117015865104793657),(1203,932341891298746414),(1204,53332421484576),(1205,842267148361449518),(1206,4027015210),(1207,62129588371516),(1208,12550660230),(1209,53330273763357),(1210,409860004838113311),(1211,1062978720179241074),(1212,120407194681478),(1213,544997681010171936),(1214,3416411),(1215,1035948325248549011),(1216,62126433886240),(1217,8523328037415328866319),(1218,63225945612343),(1219,1044962120432017583),(1221,8486484121853924925523),(1222,544997684231733304),(1223,12987624840456080990240),(1224,128653330300989),(1225,13208413754460270542886),(1226,66527433523256),(1227,53332219789341),(1228,8634085146068742013019),(1229,8633787858466026315806),(1230,1062978719843836079),(1231,8634112177563386011744),(1232,74962256181103973447884832),(1233,8670987641972487217325),(1235,3481969),(1236,299613227610275074523816951852),(1237,123159933321309),(1238,4280081524298156048416),(1239,131956429463761),(1240,4280081524847911862304),(1241,96723216235197071279128608),(1242,96768432914478),(1243,8634058125027579117706),(1244,508960090113040416),(1245,12482707488),(1246,1360149213027319846),(1247,72543592885088743304986653),(1248,522468138336845856),(1249,1053962174002225353),(1250,53332421509152),(1251,4427732050177400725536),(1252,891425033308082321392344514600),(1253,963883583713894534),(1254,581900130816564151433211117614),(1255,8523382168583667310797),(1256,13208904697947011956823),(1257,409868250168680467),(1258,47832447057951),(1259,6936809416135599331503817682403334),(1260,1441218405171724313),(1261,6287799533827022899667315317899304),(1262,1116979576859156510),(1263,3416435),(1264,12618117929805699014681),(1266,7600770157349183938582),(1267,6973698010165114249352),(1268,1117021357562339383),(1269,12483764256),(1270,101167351095335),(1271,571996609764109550677930729494),(1272,11806956639300933353504),(1273,270248416456818720),(1274,132505379938511),(1275,13208332681418425950255),(1276,113810192195719),(1277,15772434571),(1278,1058466322848465038),(1279,581898014790542441863391010931),(1280,96723216208173269390852128),(1281,7626800098753644282063944331755574),(1282,15200626076826045120544),(1283,95662813478943),(1284,360331405596942367),(1285,1035946125889749135),(1286,12986944727088460570656),(1287,96218677321870),(1288,1040432130980839455),(1289,3579064711049474465806),(1291,113810124955694),(1293,16106528815),(1294,16107552817),(1295,1711429987989159996),(1296,1117016964482875506),(1297,238046415151118),(1298,69520097640890996618289267),(1299,1035946125889749126),(1300,9187320821352739422322),(1301,136903627759817),(1302,16173506591),(1303,1657386792460615727),(1305,8523382168583599636614),(1306,1013431426891849943),(1307,1040432681274720302),(1308,8486470661088258408595),(1309,69823399114991684550918175),(1310,936862535503962271),(1312,238048294338592),(1313,16107610289),(1314,15975704552955713945614),(1315,8523238035801391882410),(1316,118211594543239),(1318,8634058125027579355278),(1319,136351858401432),(1320,287),(1321,123709890977992),(1322,96723216082074683948253216),(1323,1058442130840871051),(1324,486447589735653418),(1325,127005875363891),(1326,126456119541907),(1327,8486344547653704007794),(1328,1035928531555958918),(1329,30238650318862),(1330,136355885252797),(1331,32437740757014),(1332,544997683493404731),(1333,102816619479154),(1334,517976086736068650),(1335,58827831918639),(1336,101716906573991),(1337,120411020517490),(1338,118211191816345),(1339,9150422830153904881722),(1340,96768432947246),(1341,1058466322915647686),(1342,14430126281),(1343,136355885293748),(1344,131952805003313),(1345,11806997156850347401248),(1346,1017928977057505394),(1347,124807925784691),(1348,1558304301117038671),(1349,1441214006319906845),(1350,7707543455745294179808203487191087),(1351,1657386792527724591),(1352,481935743771099215),(1353,53332421525578),(1354,7018013339112960050922479337750534),(1355,127007620407462),(1356,130304812982440),(1357,175925618802717),(1359,127008023134415),(1361,190222021910602),(1362,13960339595),(1365,13577312604388663763017),(1366,3209985700644520198175),(1368,12987052816778052313120),(1369,118210050646062),(1370,1121511768352768114),(1371,8670987639222433071242),(1373,100616656593031),(1374,13872496542763081728041),(1375,63779258589244),(1377,311),(1378,63228093358167),(1379,34759827313132582266470431),(1381,1558308699096408138),(1382,9150638968851158327395),(1383,132503030800430),(1384,114363102478471),(1385,828762946549137454),(1386,1842038771739328544),(1387,428),(1388,1117016966630621298),(1390,8486466158589753508040),(1391,13577312604388260962351),(1392,1418681715068764191),(1393,136351656050720),(1394,13208413754460270772294),(1395,113260302065807),(1396,8855491060922825105507),(1397,12986944724889504055321),(1398,71032952232058840738758770),(1399,1040455772629491847),(1400,101167351169083),(1402,8671005660219488985293),(1403,581901340000755290431814746247),(1404,1058448727910498350),(1405,1058448728581857422),(1406,1058466873409683661),(1407,132503232192558),(1408,3758489632),(1409,9150643533480191475826),(1410,15680786407223726563342),(1412,11437373169657520209951),(1413,131955691233486),(1414,103367400792108542871592982),(1416,100949475365906288218857546),(1417,33853797224876791600390188),(1418,1040434330542137491),(1419,127008023060646),(1421,53332421574688),(1422,96722330548270654896406560),(1424,8486515704233438339277),(1425,124259109585010),(1426,11142914343258969989134),(1427,544998784414605372),(1429,27448025128),(1430,8671005642625087955083),(1431,26297235985448724523532298),(1432,8634098644228005576842),(1433,4026990624),(1434,9003029041347177382002),(1435,4206335084793312657414),(1436,62129386946608),(1437,15385386260885708177437),(1438,282278439840067519419345092614),(1439,47834259308566),(1440,119859250954375),(1441,12281389107),(1442,1040451924875534450),(1443,63779392602162),(1444,127008023134343),(1446,481935193277063238),(1447,58830449360938),(1448,34456525915544702910005271),(1449,517964540789882939),(1451,53332220182560),(1452,12349530163),(1453,225331384385924658206408327174),(1454,826971452515142071626267508750),(1455,940869492838205937824014409800),(1456,8338914710249687531634),(1457,33853797224871843798065196),(1458,34456636623030742931537938),(1459,1058466873409667279),(1460,123705729687694),(1462,12987016787981637378080),(1467,819742001720664094),(1468,1711431637659377756),(1469,1040433780785995891),(1471,1040445325121503367),(1472,114859759324594629203525692),(1475,120407060463750),(1476,1085496717980950733),(1477,905332938857717908),(1478,1630361895557636173),(1479,198465338834984),(1480,856725237389638850566653927454),(1482,3408030),(1483,932338592495231022),(1484,264937304471315608136763826194),(1485,14020070494803673833564),(1486,1711543786435682336),(1487,127008761258150),(1488,1837521980254511180),(1489,127008090284167),(1490,53331682918429),(1491,463919145969901590),(1492,8670983144970533838963),(1493,12349530259),(1494,11585654272055048634427),(1495,1441218408795824169),(1496,1845914700889494800027447644577810),(1497,1017933924591100018),(1498,931042135182645058132087799841),(1499,436897547735752736),(1500,175929981050912),(1501,1657386792259280973),(1502,4464630028177397710880),(1503,33853797224871843798065199),(1504,1116994974383554617),(1505,8560329705972183711912),(1506,837770147146121331),(1507,74962256311735308865028210),(1508,1666398390298886194),(1509,12618090908207934595091),(1510,1085496717980852429),(1511,136903762043084),(1512,1121523315976560841),(1513,1585320400987529296),(1514,175925820260384),(1516,120409073729670),(1517,8486322025807008301102),(1518,63225878470698),(1519,1058472919313989746),(1520,9799065734),(1522,842273747645841542),(1523,842273747646120104),(1524,265738219356995617),(1526,130306826453197),(1527,1121511768487010418),(1528,72544220164526320643596403),(1529,1044962122311327951),(1530,8892389116448727556303),(1532,1288079523354763278),(1533,1747449987975569480),(1534,1103511116020621519),(1535,1121523865060548665),(1536,1666395090622799925),(1538,747805852612901954708832616486),(1539,1040445877025063113),(1540,7261360160768925175141195976376392),(1541,224857711607857),(1542,13208413748962376736809),(1543,10551929453568162258958),(1545,14698373254),(1546,8892389116448727556210),(1547,127006881923177),(1548,1058470171138973835),(1549,6125438744705404038538038238920710),(1550,1121520566325100658),(1553,2914851306263915266079),(1554,1523773),(1556,118211392954503),(1557,1040445326933483655),(1558,1040455772629557383),(1559,1044962121035858055),(1560,1044962121035997319),(1562,127008090284239),(1563,127008023109779),(1564,409871001766641678),(1565,1288077324331507726),(1566,1067469673812541582),(1567,126458200187019),(1568,28723388447),(1569,130872677081337733121826838),(1571,522468138068213789),(1574,4464639049123836264488),(1575,8338914727845095194738),(1576,68613440138143526198296711),(1577,32038784983802034270830602),(1578,65893393987035604224016527),(1579,83568722632727),(1580,74961665939323621097078814),(1582,164380478373928),(1583,118211393142926),(1584,118211392684167),(1585,85768417247264),(1586,11806997156854105505824),(1587,100061396860959),(1588,213308745850927),(1589,972895731240788172),(1591,222104838873135),(1593,11806753963569981030430),(1594,932356186829086859),(1595,896312544523829383),(1596,120960977551507),(1597,1040453024387555530),(1598,936862535235526815),(1599,1711431637256331309),(1600,71032730812578761746538634),(1601,131956429406289),(1602,72844680538322124993282214),(1603,1121520564580032626),(1604,118761685377159),(1605,508965588275159088),(1606,111230030895630445860749342),(1607,103366643761299),(1608,11437373171306787553299),(1609,1040448076048335047),(1610,3506223),(1611,127008761233447),(1612,86871888076830),(1613,35365323317178014145806376),(1614,8855446079355061403737),(1615,409860003831472142),(1616,1008926173902381086),(1617,981897974974750798),(1619,117276946601783268303298598),(1620,2351151),(1621,10604445729),(1622,67707889498577370117046302),(1623,481917599413043247),(1624,9187496480434736799858),(1625,127005942538415),(1626,123157852807261),(1627,8523413684433464967302),(1628,9150666053128802877545),(1629,96716242537202850023596054),(1630,1040455773166624934),(1631,544998783407841367),(1632,1666447868322136114),(1633,1441214007125409839),(1634,63779258458189),(1635,9150620988537844391975),(1636,11437499272096421175334),(1637,14429134919),(1638,127008760782983),(1639,1693419988063158328),(1640,544988887064903712),(1641,1116992773346951200),(1642,8486511180284925698087),(1643,517946396499173398),(1644,4464621025927757226016),(1645,113260301246479),(1646,12322888959833724805134),(1647,1441218405239021600),(1648,123155772080189),(1649,517963990832963606),(1651,17531121683048928624328710),(1652,96218006151303),(1653,72544183262030423676157994),(1654,87971601637422),(1655,846779546095444138),(1656,1751939288917991434),(1658,213862662881379),(1659,1288072926217814023),(1660,100617260753031),(1661,1117016964818419826),(1662,7933045809332352131214),(1663,127005875298350),(1664,1558295504352829451),(1665,109412682375302),(1666,127007083249801),(1667,8121131123),(1668,1058473471284396146),(1669,1116992773749678110),(1671,842274846889312426),(1672,12282282131),(1673,1117024661197946937),(1675,931005871429635980159749652510),(1676,123709488251033),(1677,1441218405171912736),(1678,102815948431406),(1679,109411734719758510718410799),(1680,9150287705671201431641),(1682,71032472544640484764606578),(1683,8670816494190054449266),(1684,224308023312483),(1685,4464639043075850993704),(1686,12322906976431257542726),(1687,1098993770350174322),(1689,8265069173412978876431),(1690,1017916332539568242),(1691,8855364983772758269967),(1692,12618036865563303231567),(1693,517973337956999210),(1694,911196413097220790224933363760),(1695,8338910223695174844530),(1696,1085468127255675049),(1697,8634112154473641828406),(1699,15033663521),(1700,8855274878243026100282),(1703,15054128484548048707616),(1704,767611684168065468537604784168),(1705,1040455770549117063),(1706,1116979579207491614),(1708,13577348635934797389872),(1710,12322906976431257542670),(1711,886401642377635721902182555727),(1712,8634004010904221769771),(1713,1117024664621359272),(1714,8855274856800871374880),(1715,981871586695684126),(1716,1121523315976298665),(1718,247724370401951767),(1719,119853277642784),(1720,136904835522726),(1721,981901830581215370),(1722,119853277708320),(1724,58827899101231),(1726,128104447197230),(1727,1049437680767713326),(1728,1117015867252736089),(1729,1058449279075876910),(1730,824257699600760999),(1731,7895918098815776399390),(1732,1058448728111824942),(1733,132505044115595),(1734,8670938105125499658439),(1735,15033679905),(1736,8855364996965891448886),(1737,7600878300365559554063),(1738,10200817695),(1739,13208386729564038815782),(1741,69521278376644494291419251),(1742,100616455217266),(1743,1630365194696540202),(1744,9150666051479267508390),(1745,1058466873409658961),(1746,8707921672960638042284),(1747,100617461899378),(1748,1099007517198532722),(1749,3800385095994014294027),(1750,69521020050158875686846579),(1751,8671005660219421343883),(1752,101167352111242),(1754,13355924648408021327914),(1755,6789226065828525613170),(1756,113260302033030),(1757,1040432130981781618),(1758,129208119615602),(1759,1117016966831947890),(1762,8634112156672665083962),(1763,1116992770998689846),(1764,65893947393870761792094364),(1765,13872496542763753201720),(1767,113809051148334),(1768,986406525491798130),(1770,1040432130981970059),(1771,101167351849095),(1772,1058469622188793970),(1773,846779546565165203),(1774,101167351988383),(1775,136901479940249),(1778,1117016964952678514),(1779,990912328974811250),(1780,986391134543929514),(1781,842273745229897842),(1784,9150593986729276547159),(1785,571994192503022884788084400151),(1786,126456051392551),(1787,8265123242997524987979),(1788,108203325485551235583762470),(1789,11437373169657520111647),(1793,87420772081710),(1794,716152614698434606),(1800,1116996623853338792),(1801,222657614946376),(1804,224306882388040),(1806,1040432681274458250),(1807,176479401771068),(1809,9150666051479267631279),(1811,74962256293718159898493070),(1813,1058466322915647503),(1814,71032915284523648158122098),(1815,644071375254192175),(1816,9150666051479267631270),(1817,104581233990652157318070354),(1818,828762948562706567),(1819,932345739992227975),(1821,95664692756539),(1825,1040427732599824519),(1826,53330340937759),(1827,1085496716705767594),(1828,13208337187768711716937),(1829,1085496717511073962),(1830,136904231731281),(1831,1117015867520909405),(1832,1396207701826396210),(1833,1751930493697449994),(1835,8855495625552529318035),(1837,8195009592078595304595239553302568),(1838,1823983689688825871),(1840,1585390228767113248),(1841,72846451511323793389117610),(1843,129207784521867),(1844,3579087224650907131951),(1845,131953275011240),(1846,33853944816841031007215656),(1847,33853944816850376856051752),(1848,93468018196519),(1849,8486322022506594091054),(1850,1117012562409168989),(1851,134155586125875),(1852,932341891634348167),(1853,129205167022126),(1854,96768164479022),(1856,100061396852759),(1857,14630527069),(1858,96768433111086),(1859,113260167282749),(1860,108202661326189092844003375),(1861,1278013),(1862,13651135613327402033207),(1864,1288129554824822815),(1865,136345952133207),(1866,1121523315238363340),(1867,172627285393437),(1870,12215058489),(1876,8707921672962383143112),(1878,16644489273),(1880,131951865233469),(1883,9150666051479267893455),(1885,10469482555),(1889,8043744286519219970071),(1891,119857371906183),(1893,436900295977967656),(1899,252556090431464459462022324230),(1902,1116994424628740273),(1903,13872496536165609562167),(1904,1080992567254687822),(1905,1117005969499996217),(1907,936862535504150543),(1908,108203104088588605979025455),(1910,9150639005135377129515),(1913,8855491099955487432747),(1914,7600896314764337471503),(1918,927827291655610446),(1919,1080949679992873053),(1922,8486470663288825249975),(1944,8523332624588108914823),(1945,127005942538378),(1946,10469744731),(1947,9150593984536695742522),(1950,123155906789409),(1951,8671005660219421614219),(1960,100949475365906288218857486),(1966,1058466873409659027),(1968,16644964449),(1971,10671472673),(1979,1842005786659029032),(1982,9262120979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ac64f898314cd 0x1bb47bb8b9880ef 0x25a426283e1014a 0x209c33a8cd114ce) (w 0xa3c4b282970536 0x12040568a66888f 0x1dc51d87b3088e 0xddc0bc82ab00d6)) (q (w 0xe5c3d6406b8f5e 0x5e415587af00d6 0x11c6c7406b8f6a 0xe60358039021a) (w 0x35e44658a5b0f55 0xe43d787bb0596 0x3ab465d8dfa8073 0x1b7c3d987ad015a))) (q (q (w 0x1ebc01d86970d8a 0x24e201cc06b0072 0x1ec2035c10d02d2 0x336c1404077881a) (w 0x1ae086806b0f56 0x5e61ea84d70a31 0x1984155c4791a9d 0x354214ac179052a)) (q (w 0xdde34f8e5b0d7e 0xdda035c06b0f59 0x5fc1a681bf1c26 0x22844898bbd1382) (w 0x17ec0358225051e 0x1b343e0853f0596 0x1edc03b85850f5e 0x11f416a84c680d7)))) (q (q (q (w 0xd6453b8b330ef6 0x1de41e85fb1782 0x16c3d5871d1c45 0x1d841a74377809a) (w 0x1ec2fe8228869f 0x198432986ed0f12 0x13c16389df0cb2 0xa6c1ef83e100aa)) (q (w 0x1244c08b95052e 0x8a6086857f0b16 0x20aa1cbc3dd0b15 0x186c30e43d585f6) (w 0x120671187aa888f 0x122607d86d50ded 0xb1c162821313b5 0x1ac19d8a06891b))) (q (q (w 0xe460a87b318ce 0xd3a248c65100d6 0x1dfa1a7c6d5089e 0x31bc3848e130686) (w 0xa5c38984d318d2 0x391462086cd05d2 0xd0e23782cb19a2 0x203a227c4a7109a)) (q (w 0xfe41a5839b0de2 0x36a431284e10886 0x1814387889f123a 0x1b5436c86dd0bf2) (w 0xb2c29f888b129e 0xcec3d544c588de 0x1ecc2628ee3089e 0x21344168039182a))))) (q (q (q (q (w 0x2134641858a8677 0x10e43d58843089f 0x1244421833b1092 0x33643d944c580d6) (w 0x2124262881d189e 0x124442688430676 0x1ae01c806b0a6e 0x5a44ae80831789)) (q (w 0x30c42ad88b88677 0x12465b3803307a6 0x12442618c25122d 0x2fd43d9846f0bf6) (w 0x1ac01c87c10f6e 0x1341e98a128923 0x1fd44ff8b86898b 0x83c0248973009a))) (q (q (w 0x131e41e802f0f56 0xe443888830676 0x27fa298c49100d6 0xf4c71544c5898a) (w 0x14c43de858b0502 0x1ac248833b0f56 0x2e1c3f545318072 0x260402682c913fe)) (q (w 0x14c4419886d0092 0xbc248833b0f56 0x150219dc03900d6 0x20ac5fa87b315c2) (w 0x1ac01c833b107a 0x163434286d28923 0x206c5fa87b3015a 0x11bc48b4531897a)))) (q (q (q (w 0xcc26185418596 0xe145fa87b31856 0x2d9c26280328b8b 0x1ecc2a0846f0986) (w 0xcec29885c517ea 0x1246248806b0072 0x2fd4262cac70f65 0x1244419882312ca)) (q (w 0x124619d803900d6 0x2b449980d30fe9 0x2c0198c7b0f66 0x220c11284c71856) (w 0xe1441e882b10e2 0x2b42c644c7805e 0x14c407d881a8a63 0x11bc221872b0e5e))) (q (q (w 0xe142618c7b0f66 0x1eac2c584f08a83 0x2d9c01983d31856 0x13122a0c3850a82) (w 0x1eac615803318f6 0x21b4411896512f6 0x124426385411066 0xe403583850676)) (q (w 0x12466de800a8677 0xcec29b879315de 0x1ae01c806b005e 0x1aa19dc4111059) (w 0x248c32144c58c9e 0x104442484af13e2 0x3752263c4c3184a 0x10e0d9800b0086)))))) (q (q (q (q (q (w 0x10342a0c94b1091 0x131c63c80430f56 0xe403584c50676 0x7f438082828087) (w 0x5a671181690b2e 0xddc0b482810f55 0x10e3d88043098a 0x14020b4c3d51079)) (q (w 0x10c0b487af184a 0x153c0a18da48087 0x5b45ef8b9f1b42 0x14cc55b800b0702) (w 0x5a621c85371766 0x14dc01c84c513f6 0x36f405b41fd8086 0x313c3f9433b882a))) (q (q (w 0xe402181fd0a6e 0x294c49f8c068087 0x3d74327819283fb 0xcc0b68c3116ce) (w 0xbc20c9c38503fa 0x7543d68bc1015a 0x2f1c3d5804d0326 0xfbc6158a1d07a2)) (q (w 0x2d9c01983eb066e 0xe140c787b303fa 0x10e01c806b0086 0x10a035c4e70065) (w 0xddc3df418f91f2 0x2c2c4c3814b0846 0xfc41ad8351152e 0x1174479852b128e)))) (q (q (q (w 0x4743d887bd0f5e 0x43425584e5145a 0xe4021803b1752 0x335c3d741fd831e) (w 0x2b43d68ead06a3 0xec3d981fd0f5a 0xbc43d541fd8086 0x1eb461580ad0f5e)) (q (w 0x7f41c281930066 0x12ac272803b0f66 0xe4021818f021a 0xc5464b8dfa831f) (w 0x3ab408c8b3f0cc6 0x1ecc74087ad0a6e 0x5a405b83f90076 0x12ac06980d7145a))) (q (q (w 0x63c01c810d0086 0x35e79b8a768087 0x211a0b4c2cb12d9 0x10c1da840d016a) (w 0x64e5d08d4e831f 0x3a5a0c7c18f0f5d 0x20f441587f5044a 0xa240ce821483fb)) (q (w 0x222c497875502f6 0x20ac1128c230596 0xb4c52a85bf107a 0x63c02183590daa) (w 0x206c03b88d885e3 0xa6c10a40779066 0x17ec4458bb918fe 0xd643c686d5081a))))) (q (q (q (q (w 0xb4c17880770d9a 0x1b542df853f14aa 0x1de021818f06b2 0x83c1a788a703dd) (w 0x21c4441881900b6 0xbc63d5884d107a 0x20b441983971071 0x10441148848869f)) (q (w 0x8a469980488453 0x388c3d582f1069e 0x10c29e853f021a 0x10346a8422980ee) (w 0xb140bb86590d36 0x236466f8cc9058e 0x21244148d130616 0x46433183590daa))) (q (q (w 0x10bc223888a82ef 0x1b5455883f51372 0xd643c687610e56 0x1232163c53f02ee) (w 0x26847228309044a 0x1b541638ee3103a 0x5dc08c866306b2 0x123466f42c78a7e)) (q (w 0x25944bd88d9044a 0x1ebc0bb82c71046 0x46436a86630f82 0x14fc03b822906b2) (w 0x25940568cd680ef 0x363c03b41778f5a 0x11dc6a74077821a 0x8a60bc8ab10dda)))) (q (q (q (w 0x397460d869f02b9 0xd2c3ad415d80aa 0x1954269861f0536 0x16445ab839b0bf6) (w 0x16fc29f8833097a 0x28ca163c3590ef6 0x225a178cc2d005e 0x1d720aec28102ba)) (q (w 0x134c30f86410696 0x1dec16585fb0d9a 0xa061cd83590f1a 0xa5c0ae8ed7110d) (w 0x2ac44581a10536 0x26c18a8bcb0fce 0xf4c1408a110f56 0x14fc2378cd10886))) (q (q (w 0x1a5c35886df0b7e 0x2b5c38983590e56 0x1ecc3e082c704d6 0x10c29e807705e2) (w 0x2c4a04dc7b70072 0x1bfc4ca81c70bfe 0x2f045ab88d919be 0x14fc41984bd1036)) (q (w 0x1eb4147818a82bb 0x11bc29887ac8317 0x14f40c587b3038f 0x62c3d981770232) (w 0x1a5c36f809b02ba 0x10c29e85bf0f82 0x252c3d7409b80ee 0x388c3de87ab02bb))))))) (q (q (q (q (q (q (w 0x5de021853d0136 0x2c220c5c1c70231 0x62c4118965044a 0x198c0bb82bb0f82) (w 0x26c75b87b30232 0x363c03b80430a7a 0x106454f4077821a 0x1f945088e3a8137)) (q (w 0x1ebc0218411108e 0xe420c8b491252 0xb2c722417780ee 0x71e65982870317) (w 0x129c0e383430f55 0x1ebc03b8039038f 0x1edc3e081770f66 0xa0610789f282ef))) (q (q (w 0x5de0868d8f02ed 0x62a15dcb631329 0x4520c5c7ad051e 0x62c3d741158152) (w 0x20b20c5c1770f82 0x25941d342c7881a 0x5de0bb818b1066 0x1a6c000889302b5)) (q (w 0x84c60586590e1a 0xd6436a88f50422 0x5da000cad70e26 0x71c3d7415b91f2) (w 0x1edc01c809b0f66 0x5de03b87c102b6 0x5dc79e847f170d 0xe40ad802f021a)))) (q (q (q (w 0x1dc04d87f282ef 0x1de0bb815b0072 0x1da04dc9d50f65 0x193c03bc10d1b1e) (w 0x3bcc165864682b7 0x62e10781f082ef 0x2fa20e3c8391dea 0x71c3fb805b1ac2)) (q (w 0x71e34b86b1021a 0x137c0ce870b0281 0x24945c684350c0e 0xb2c5d78abf12de) (w 0x1eec3e087af0a5a 0x3d42538e230f7a 0x1d4c1ac86d50956 0xbf430c42f1972a))) (q (q (w 0x28bc48483d70cde 0x20dc41c85a7041e 0x1e343b0882d107a 0xb2c38b430b86b2) (w 0x7421a7cef30687 0x7ac3a841d1841e 0x19a41a781d100b6 0xc2c5ca87530d2e)) (q (w 0x143417887ab038e 0x1dc01c810d145a 0x38c20e8c043031e 0x71c0a581d10a5a) (w 0x28b428682f10f56 0x43401c8077031e 0x169c3dd418f8086 0x6420e3c3d3151e))))) (q (q (q (q (w 0x284436a87ab13e2 0x30940ad810d06b2 0x1a5c0bb88388323 0x23a41438e1c82ef) (w 0x284436a87ab02ee 0x644069802f06b2 0x56c01c818f0086 0xa1c798800a82ef)) (q (w 0x1eac0e382cb1126 0xd6417886d50ec2 0x1ebc01780d30a1a 0x5dc1e08a2d0f7a) (w 0x10c01c810d031e 0x2c9c0fe417780ee 0x106c493418f984a 0x1ecc249879508be))) (q (q (w 0x1eac3c480ad09c6 0x63c3d687c112f6 0x1b5433489b305a6 0x14f40ad83590d2e) (w 0x5dc03b80430072 0x138c2498a7282b7 0x1eb44ea87890f66 0x5dc03b803902b6)) (q (w 0x56e2f48de680ef 0x20f441b8b271071 0x2b432b8350831f 0x5dc3d6803b0f66) (w 0xb2c000419180ee 0xec3d987b10f7a 0x198c6fd87af043e 0x129c29f81190d5a)))) (q (q (q (w 0x6445168657015a 0x1dc01d87b30f5a 0x2a000c1770072 0x34c3de820904ca) (w 0x1eb408684ab145a 0xbc03b804302ee 0x2172000c0390002 0x318412440399332)) (q (w 0x5de1fb824880ef 0x16c20c8c53b0f26 0x2ee4320896d0536 0x17ec0bc82cb1116) (w 0x5de0bb8a06838f 0x206c5e08abd15a9 0x20b42fd822902ee 0x1dec395883d106a))) (q (q (w 0xada0bbc00106b2 0xdd20e8c27f043a 0xd6436a888b050e 0xa6c26b8e6c83fb) (w 0xa6c73642098c82 0x71c1ea42f18c82 0x16fc0bb81fd14aa 0xd643c6872b0daa)) (q (w 0xa6c73741778b0a 0x1b345dc86430c82 0x21c42fd82cb1116 0x1e340bb81c79066) (w 0x16fc2c283590daa 0x219c73a8b5282ef 0x38dc26180328617 0xbec2d2882b02fa)))))) (q (q (q (q (q (w 0xc2c3c983850b32 0x20f416586cd040a 0x11dc23e8b5e8617 0x1e3426489c51636) (w 0x1594765434f86b2 0x11f466f862104aa 0x29dc40d8bc10b4a 0x20c41c281910b32)) (q (w 0x14ec41a85fb069e 0xd643bd86d50b0a 0x2ee410482e88323 0x17ec16586cd1116) (w 0x6441ac878d0daa 0x42c2853b0616 0xd6436a878d038e 0x5de0bb85bf0b0a))) (q (q (w 0x11dc23e861d0c41 0x23143b0877b0f1a 0x20d42ae85fb06b2 0x3d820c8c83d1072) (w 0xbc00541c782ee 0x20420abce5702ae 0x1a5c59988230cd2 0x17ec2ae82cb1142)) (q (w 0x20cc438886910da 0x5de0008177038e 0x95433385a907c9 0x1aec3778e130452) (w 0x199a0e3c6b70d72 0x3b2c23b88bf072a 0x303453b862105b2 0x8ac135828f19be)))) (q (q (q (w 0x16542f3807d038e 0x1d043b887531772 0x16fc36f891d0ef6 0x22dc1ac8119172a) (w 0x64434b85fb15ae 0x20f441b88351b8a 0x6742d5858e8323 0xa1c5ac85e6838f)) (q (w 0x82430182148413 0x5ec08c877103c6 0x8ae71d887e8413 0x1b3416582091665) (w 0x20ac14482148413 0x71c11581e30412 0x1b34599875302f6 0x21e443f852f172a))) (q (q (w 0x5dc0c882cb0b7e 0xbc2104c10d0002 0x2ccc3c684d7052e 0xb2c1ac86cd05d2) (w 0x38ec71a82488457 0x2ccc10282870456 0xbc616585bf0d9a 0x350c41285951279)) (q (w 0xa3c14b829b18fe 0x1e343a084d709a6 0xba4599822b0ef6 0x17ec16583590232) (w 0x16fc10485fb05e2 0x43400081770322 0x169c5558e188413 0x21fc4418a1f04a6))))) (q (q (q (q (w 0xd643c6876110f2 0x94e304887a8457 0x21d449e852f0b29 0x134c0e58253164e) (w 0x2ee4174864109ae 0x222c0bd822b0bf6 0x1e343a082cb0d9a 0xd6408c86d50ef6)) (q (w 0x408681910412 0x10b449e419182ee 0x165463f817b171a 0x1d4c59988c91772) (w 0x1b543bd878d0e82 0x2e5416586cd116e 0x21a42fd80fb0232 0x267c435883310e2))) (q (q (w 0x408681770322 0x6740e5858e82ef 0x5de32781768323 0x1a3c572801b02b1) (w 0x14bc6fc8191041e 0x6e3eb87d90faa 0x1d8a0acce1f0609 0xc541fc899313da)) (q (w 0x1ccc3d9846308be 0xa6c2d685af0282 0x1c7c5dc82871782 0x1dec3a087710c42) (w 0x4642ae84670daa 0x20d441c88c506b2 0x7443d641918bf6 0xa3c14386970cd2)))) (q (q (q (w 0x6443e082cb1666 0x5de00081770f82 0x33e414182330401 0x3a443d9416782ce) (w 0x72e1438af08323 0x2a0e8cc290f55 0xbc104c4191492 0x10143d5422b9766)) (q (w 0xba62338a7284a7 0x130c6d142f196da 0x1022185c44309c2 0xd463b283cd0712) (w 0x2ccc0bd80a50d95 0x1b343c4896d1196 0xdde0fe87ae86eb 0x20e21cbcd1b0f5d))) (q (q (w 0xb6432c864f0426 0x136446c8cdf1ca6 0x1b545dc88311036 0xa6c0d343b586b2) (w 0xb2c366888b12da 0x16142068051076a 0x1e241ac86d51772 0x2b5c34487c10226)) (q (w 0x271441941a786ee 0xdf41e683d30eca 0x2743e589030626 0x317c19388311036) (w 0x1e401a80b0864f 0x346c465896d053a 0x295419382cb1116 0x44c0268011034e)))))))) (q (q (q (q (q (q (q (w 0x2b5c36a86890f12 0x5dc224837706b2 0x6cc0c040b18f82 0x1d04206831b0f56) (w 0x1a24089804d0232 0x1b4c40d418195ae 0x25b4052859c834f 0x346c14d87891196)) (q (w 0x69c16586cd1116 0x1b543448bb906ee 0x2c43d9835915ae 0x12da058c1770f82) (w 0xdb454489d3167a 0x44c008872100a2 0x69e3c48ad70d12 0x2c6c080c4670201))) (q (q (w 0xe5c40d43278992 0xddc1ac86d5107a 0xc1778820872f 0x7fc03c80350022) (w 0x232c4b681131af2 0x222c3e480b30f12 0x1a2422483970596 0xd6436a82d315ae)) (q (w 0x1a240c883770162 0x4c2001c37715ae 0x31bc46840b1984a 0x2ee40278e5d0ca6) (w 0x250a098c3590daa 0x59c1b387ab00b6 0x3a427383151bce 0x289c53e8a0b08ca)))) (q (q (q (w 0x3a620c810d0766 0x130c23385f91361 0x2c4668a73083a 0xbc1158a490a72) (w 0x106416580e9109a 0x88c6ec853881d3 0x8ae49882b7043a 0x2132169c3b31e09)) (q (w 0x29cc51a82d302b6 0x8ac36b888b050e 0x106416580e910e2 0xa5c03c859c81d3) (w 0x1e24465896d02f6 0x9ac07486cd1666 0xdd43d940e98596 0x9ac3d782cb01d2))) (q (q (w 0xe00181770002 0xb2c59986571055 0x1eb2074c0030f5e 0xd6436a80e91a36) (w 0xf3a001c0030f5e 0x522074c3cd1b1a 0x125c635415b84b2 0x8ae3e786d682ef)) (q (w 0x9fc14182331b09 0xb4e63083508467 0x9a458680ab1529 0x1c8438986890f42) (w 0x23e400142ef95ae 0x10bc087873e86a3 0x2c3413487a1049a 0x219c426831b158a))))) (q (q (q (q (w 0x1c4c34487b310f2 0x93601d8ad70e42 0x1ed21bac0010f71 0x1ecc1ba839785de) (w 0xc1a8824d0076 0x2ed21dac7b10002 0xf4c3de8d070aba 0x365424f864f15ba)) (q (w 0x130c1b3803b023a 0xec3d98ac51596 0x1c841ac877b0ec2 0x1f043dc87b515ae) (w 0xd440018001076a 0xf5651687bc876b 0x1445d384730dcd 0x12dc137810f00ae))) (q (q (w 0x2ec21ebc03b0f66 0x12b469c8b3f08e6 0x9a426784cd07ae 0x2b5c39086890e26) (w 0xf9601d87b30636 0x2a241b6879d07ad 0xf5e01d87b30636 0x264a1f5c39b0b8d)) (q (w 0x112c08b86e70026 0x3562009c44d08e6 0x22bc4c686390602 0x1ecc23983da822f) (w 0x181c07743db8076 0x178c66e40ef852e 0x2e9c1b7810f0156 0x2b5c390870307ae)))) (q (q (q (w 0x1ecc20181190e82 0xf5400143d78076 0xdbc00983d687ab 0x1d8401d87b31776) (w 0x1d042ae868906b2 0x1c8425a83a50232 0xdd43e087b115ae 0x4e1ea8003076a)) (q (w 0x11cc16580ef0605 0x13341f28117105a 0x1b543d98013099e 0xd643c6877b0ec2) (w 0xec1ba87c107aa 0x1ca411640138006 0x8dc077831908e6 0xb2c5d7825d14d2))) (q (q (w 0x1b541d284030f5e 0x19a41ac878d0ef6 0x18e45da422d8d2e 0x45c23983e30b8e) (w 0x1ecc11684cf099a 0xd643bd87610252 0x1ef42ae83b30076 0xed43e08a2d0026)) (q (w 0x4e3da800306ea 0xfe413e83b90981 0x139422b845908ce 0x130423385ec822f) (w 0x9bc1e9836704fa 0xc6c08b810f19ba 0x1c0c01d87b3023a 0x1ec42728ad70e26)))))) (q (q (q (q (q (w 0xd4408684ab06ea 0x2afa08bc0130006 0x1ef43d787bb0596 0x14ec5f887c10bf6) (w 0x17e45d6422d8076 0xc4c1e98415176a 0x127c2ae82cb04fa 0x32ac3de87af08ba)) (q (w 0xd643bd8761023a 0x1f0427286970cd2 0x45c3dc822d1642 0x4341a884ab145a) (w 0x4c00180010076 0x35ba001c64b0003 0x4e3db80031906 0x261208bc2130611))) (q (q (w 0x2714418422d8596 0x9f66a4882c846f 0x45a184c3cb13e1 0x15c08a41178516) (w 0x222c2ad8bfe822b 0xd461658853157e 0xdbe3d9846d06e1 0x8ae165822b17a9)) (q (w 0x212211bc27d046d 0x1ebc00184110912 0xdd65d083d886e3 0x2e3423c80970f11) (w 0xc41c588371b8a 0xfdc033800b0f96 0x119c333853b12fe 0x1d4c1b7827d16ae)))) (q (q (q (w 0x10bc39587030e26 0xd6456b8b950f56 0x9f4163866716ae 0x408688351072) (w 0xdc400181fd094e 0x26e2001c7b10026 0x7f441c403185d2 0x4c001864b0062)) (q (w 0x7744dc40038002 0x20e413e831b0f12 0x1c0c1ac872b106a 0xc3d981fd15ae) (w 0x1ec4000864b06e2 0x73444b40038f6e 0x1eba009c3590ec2 0x1e142424031845a))) (q (q (w 0x24644254067885e 0x3bf42c8409789de 0x30d42458850839b 0x7f61a0831283bb) (w 0xb1e0a58c171329 0x138a174c4a306bd 0x177c3d343418926 0xcec5c4831286bf)) (q (w 0x31dc477436f8a6e 0xc9c42f437187a2 0xed61b389548717 0x1bca1dcc3271081) (w 0x2a605680a90146 0x20b21eace4b0aa9 0xf5e41a8831161a 0xf66419840b1061))))) (q (q (q (q (w 0x24742c88443010d 0x247c418408795ae 0xf96017869287c7 0xfc61e980dd08b5) (w 0x273c1bd83a91bcd 0xea6641866686f7 0x100e3d58ce91299 0x10164428ca10ccd)) (q (w 0x1eca204c04d0235 0x2712178c2f101fe 0xd5459f440b9906 0x36ac6488b37015e) (w 0x16140aa831b1d12 0x4643a086970d8a 0x1244666811a86ab 0x106e58d88e08823))) (q (q (w 0x4b220eca3d0f55 0x1ed2096cc631a42 0x1882211c7a70b12 0x8942fd8cc90776) (w 0x20f43c788668777 0x29c0578a94885b 0x20c441683d70f42 0xf5e56b87210e26)) (q (w 0x20d443c898b1d19 0x108e21187ba8873 0x1eaa0d6c1ad0f55 0x6c43d5416b82d6) (w 0x18603087aa8363 0x1eaa0fcc1f90f55 0x5843d5406580ca 0x111e4d187aa82c3)))) (q (q (q (w 0x1eaa225c7690f55 0x283c3d5444d94ae 0x116e0f18bc288b3 0x2ada22ecc510f55) (w 0x78c3c0447783c6 0x11f60f18a6088f3 0x2892242c1e3196d 0x33bc3d5448983c6)) (q (w 0x127e64087aa891b 0x1eaa0fdc1fb0f55 0x362c3d544a39b62 0x12d663e87aa895b) (w 0x1eaa19fc33f0f55 0x12e43d544bd9a4a 0x130668787aa8973 0x3692262cde90f55))) (q (q (w 0x78c6d644c783c6 0x13660f18a5e89af 0x1e4a26fc1e314b9 0x31d43d544e183c6) (w 0x139e6a087aa89cb 0x1eaa277c8650f55 0x174c3d545019e7e 0x14c60f1878a8a1b)) (q (w 0x1eaa2a7cd690f55 0x1cdc3d545558f2a 0x16360f18a388b13 0x1eaa2c7c99d0f55) (w 0x8643d545979832 0x16665bf87aa8433 0x1eaa17bc2f70f55 0x32143d5459d95f6))))))) (q (q (q (q (q (q (w 0x16be3b787aa8b57 0x1e8a2d8c7790f55 0x78c15345c583c6 0x171e6a987aa854f) (w 0x1eaa036c06d0f55 0xdfc3d541cf839e 0x174e6dd87aa86ff 0xcaa2efc7770f55)) (q (w 0x18443d5432b83c6 0x17a673c87aa8bc7 0x1eaa2f6cb150f55 0x85c3d545fd948e) (w 0x17fe6f987aa842f 0x1eaa304ce270f55 0x2cb43d5461195de 0x187672187aa8c33))) (q (q (w 0x1eaa0c6c18d0f55 0x398c3d545db8bb6 0x189662187aa8c3f 0x1eaa079c0f30f55) (w 0x22c3d545b98b72 0x80610087aa8117 0x1eaa31cc1e30ce5 0x10dc3d541b38366)) (q (w 0x78e0f18e2c886f 0x1eaa119c2330f55 0xfdc3d5437186e2 0x59e0b387aa87ef) (w 0x36ba323c03b0f65 0x10247a8465980c6 0x20d44198839105a 0x474676800a8813)))) (q (q (q (w 0xf9608e83e48ce7 0x11dc24289cb0719 0x19d623d87b2871b 0x2a163c315058d) (w 0x43d446938c3a 0x1a7609a84368d37 0x33b434fc8ed0015 0x47467685e48d6f)) (q (w 0x5de48181768bcb 0x26ea35cc53513ed 0x18642f246bf851e 0xb6410388f48d97) (w 0x240413b80790cb6 0x1bfc36285650c0e 0x55434b89950caa 0x172a2b2c28f106a))) (q (q (w 0x1b140aa8277015e 0x196e47a820b0d2e 0x216c3bf46e7851e 0x31bc1a3834b0e0e) (w 0x181c10386e716c6 0x1bfc47a87130c0a 0x11bc56b89950caa 0x16fc2b282cb051e)) (q (w 0x1afc365864708de 0x1596135869b0ca2 0x9ac30c811d0d6d 0x20cc43482cb0dce) (w 0x1a6c35f86470aca 0x82c2e545658f82 0x1b1413b88f5015e 0xfac18145cb8d2e))))) (q (q (q (q (w 0x29a468b80ef189a 0x258436a877b0426 0x23d42358473134e 0x26344798b9506b2) (w 0x84e16588050aba 0x15921f5c1390805 0x474201446b8c9e 0x1ade34d86bf0807)) (q (w 0x1afc365c11d0119 0xeec1eb46e78d36 0x1a5c36283590ef6 0x1dc421c81190ee2) (w 0x191c35b86e70232 0x17d21ddc28f0d7e 0x17e41ebc083010a 0x33b400587bd1b96))) (q (q (w 0x1a6c30c86bf023a 0x1dec1dd828f04d6 0x133c37543bb86b2 0x8445c08141099a) (w 0x2ebc48280ef07b6 0x21d442f88450596 0x1dec3c683bb106a 0x1adc37383590daa)) (q (w 0x1594327828f0d7e 0x23d415981ec8777 0x9cc3588a1b0f5e 0xa3c34b86c502aa) (w 0x330c43a41ed8776 0x1b5414781ed106a 0x1f0423583bb06b2 0xace16582f883db)))) (q (q (q (w 0x314a045c1350115 0x20d44ad88e3006a 0x434648805c8777 0x12a44168321006a) (w 0x3a244fb895b11c6 0x1a5c36286b102aa 0xc8632381190e82 0x260408b82890775)) (q (w 0x1b5441c8d65041e 0xeee34b86b106b2 0x202217dc2fb0f5d 0xb2c01f44399296) (w 0x1ea21ddc3bb007f 0x1b54165888b03fe 0x135440141ff86b2 0x7fe0ff87ae88d7))) (q (q (w 0x200a178c2f11371 0x25d443144d5880a 0x9c73e45659296 0x37444b800b040a) (w 0x186450b89fd184a 0x20e4178882c8d6f 0x1cac2c28833106a 0x129c56b870306b2)) (q (w 0x14d42a287b885e3 0xb8c60585c10e76 0x1ef408c87410b0a 0x222c14482b704da) (w 0x1adc17882cb0d9a 0x9ac0ff80310c2a 0x1a5c33483590daa 0x65c4b642f183da)))))) (q (q (q (q (q (w 0xb2c366820512ce 0x7fe0ff86b78f5e 0x217a11bc2371065 0x14d42a28869138a) (w 0x302c2e185c10e76 0x1b3408c874105c6 0xa2415b826d0f7a 0x7fc11b82cb1116)) (q (w 0x1a5c36a866905e2 0x7b430a858506b2 0x19342c283bb0062 0x8de6c781ff83da) (w 0x9b60ff811d011a 0x11b40be85ad0d45 0x22145e985070a22 0x191c18d81290172))) (q (q (w 0x1c9457e81fc85e3 0x190432185ad0986 0x7f625385f90c16 0x7f42fa821d1195) (w 0x1ca459f83f90856 0xbc44368803015a 0x1cac2c284a70596 0x1c4c38183590f1a)) (q (w 0xc6c25580f515ae 0x3d632384a9078e 0x11b42cf82cd0ee9 0x2f4c1b383690b4a) (w 0x13e4588817d0f2e 0x4a405c8d67110a 0x19a41ac872b0c8e 0xb2c56b87030d2e)))) (q (q (q (w 0x1c642af84868173 0xfec028865f0a86 0x2cfc5318cf70572 0x2b412e82690e52) (w 0x1df405c886d1006 0x12a4059831b01ea 0x18541e381270906 0x1a2c0ff86470062)) (q (w 0x1c8438986970cd2 0x7b408c874115ae 0x22c133405184da 0x186420185e50a96) (w 0x1460ff826b00a2 0xc541808e2f07a1 0x191c0aa89f70b96 0xb2c3dc81190e82))) (q (q (w 0x13841c2852d0f5e 0x1022045c05103fe 0x8dc56b8703023a 0x2ce0ff86470116) (w 0xc046538cf50641 0x1ac42c281550b96 0x22c05982cb0d2e 0xc40ff864700a2)) (q (w 0x29c1a684568173 0xa2402989370e9a 0x2f4c2e685ad0516 0x83c1ee8adf1126) (w 0x2e44348875108a 0x185404580b30596 0x1cac36a81ff0c8e 0x1a5c33483590ec2))))) (q (q (q (q (w 0x1440f68ad70e26 0x1b8400a86b880a7 0x256c0cf8ca700ba 0x32442e5830111c6) (w 0x1b14358864702aa 0x43408c87410d2e 0xecc2c287b9002b 0x7fc01887af0596)) (q (w 0x42a045c23700a2 0x26f42d283670a5a 0x55456f8b111d12 0x20cc41a8839105a) (w 0x1a5c35883590ec2 0x4643a08ad70e06 0x1440ff86470116 0x16141aa80148167))) (q (q (w 0x11b43ba40158c8e 0x2f4c28a85ad0512 0x2b7c44984c909f2 0x21d442f884507ba) (w 0x1b543238615002a 0xd6416587610e56 0x21a41aa8842802b 0x14c04580b3002a)) (q (w 0xc40f68051046e 0x7b432681ff0c8e 0xa3404e8624802b 0x14e1b383d080a3) (w 0x560f6864b0029 0x22e00a80430f51 0x232a059c11d086d 0xbec05982251d76)))) (q (q (q (w 0x20e2045c7af0116 0x2ce045883d12f6 0x220a05cc24b0115 0x22c05c80f59296) (w 0x7ac0a940b38166 0x33244658bdd05fe 0x1a5c35686c5014e 0x1ebc05cc2250c8e)) (q (w 0x42e14780b30116 0x89405c82fd1195 0x2cc085883d0173 0x1b5415940b38116) (w 0x22c13587af01f6 0x8b401d80d68117 0x2cc327808b04d6 0x81c16282ba8117))) (q (q (w 0x15fc46c8b3310ae 0xd2c4ca40b3851e 0x2cc436885719a2 0x2ce14787b30afe) (w 0x35e29b85e30921 0x35c24a84270015 0x20b206bc5370a1a 0x11bc05988390f22)) (q (w 0x42e14780c50f66 0x42c27080b307b1 0x35c29985370a7e 0x20f2059c0150116) (w 0x22c06b80b301ea 0x90445840b3802a 0x15cc20f845b028a 0x14dc19d836f1606))))))))) (q (q (q (q (q (q (q (q (w 0xb2c1f140f581ae 0xd64147872b1666 0x22c05980f50a66 0x2a32085c26b002a) (w 0x2ccc3c6846d08d2 0xd6458d89c50d9a 0x20f4438810d8596 0x3d408588671c9e)) (q (w 0x35c29987b30166 0x2ce13580150116 0x2c0c07084bf08ed 0x2cc085c0470676) (w 0x14dc02187a901ae 0x2ce045826b002a 0x1b142fc8e7704e5 0x34220a9c6970dfe))) (q (q (w 0x54c4ca814b0ab6 0x61c22d41538a6e 0x5f629b81951a12 0x31c131879914e1) (w 0x31a0cfc26b030f 0x14dc133819f0c6e 0xba4135817d023a 0x22c06b80b30076)) (q (w 0x11bc0a9417d802a 0x181c310419f8c8e 0x1a3437486910ad6 0x1dec103820b0266) (w 0xb2c1ac854711ea 0x14fc323847508e6 0x21740a988330b7e 0x10c06b828f033e)))) (q (q (q (w 0x22c0be80f50166 0x42c3e0826b002a 0x22c3d4853701ae 0x10e00a826b0086) (w 0x1cd2045c4670b21 0x83c00940b39482 0x3d641c882d04fa 0x351a085ce7104f1)) (q (w 0x363c099c2670d3a 0x1eba0bec2fb02a7 0x2e43d7419f807e 0x10c325817d033e) (w 0x5f62d285c88173 0x2e6021864d0171 0xc4a0cfc4171839 0x14cc0cf875f088e))) (q (q (w 0xeac30885970016 0x7ae29b8bd102ae 0x1d8423489370b91 0xb5416c828b07c2) (w 0x15fc4e283591636 0x20e4418820f1302 0x5402186150a7e 0x218c264810c83db)) (q (w 0x1ecc06281ed1296 0x14dc0ab81eb0a66 0x43605c80150086 0x2c10e841f0bed) (w 0x1b3410285c7056e 0x19a429b850d0596 0x6b44bb41ed8d2e 0x67c171875f0b4a))))) (q (q (q (q (w 0x171c00585330f7a 0x1b3444582050512 0x18541ac86d503da 0x1ebc29b850d0756) (w 0x6b605c80150086 0x82c14486610325 0x5e4366888b040e 0x1b5439580f50a82)) (q (w 0x14cc3d980c506b2 0x185429f810d035a 0x193400a80430172 0xcac18940f58086) (w 0x131a086c009033e 0x51c18881938b7a 0x2dc69f82410842 0x55c5e881eb021a))) (q (q (w 0x363c07a410d8a6e 0x67c2868410833f 0x47405c80150a6e 0x6b6021864d01ea) (w 0x15dc31c81430325 0x38423b83810626 0x48a0c9c5370676 0x10841208311028e)) (q (w 0x2de29b80b71a7e 0x2dc00380090719 0x19340cf40098a6e 0x4340d680090326) (w 0x5402180f50076 0x10c32580b904d6 0x5657488748013 0x21ea021ccdf0f81)))) (q (q (q (w 0x23b435a40b79296 0x3d659387c08173 0x4362d382d90b91 0x1722091c0a31835) (w 0xd6414482d90ec2 0x25ec107857f1302 0x30d4188820c8327 0x126461a419f9d2a)) (q (w 0x1b5432b888a835b 0x195c2bf41eb86b2 0x18544e387ba83db 0x1ebc01886510f7a) (w 0x286c65741fd8012 0x87c46541ff90f6 0x25bc289894505c6 0x1eec3de82cb0b4e))) (q (q (w 0x1ebc32886150f6e 0xc60fe80090062 0x2b5a0fec2c713c1 0x7ac3d7417182e2) (w 0x4de09b808c83d7 0x7aa106ca1716d1 0xc210fc0310c9a 0x159c4ca42258c9a)) (q (w 0x34ac5c687330dda 0x2afc6058141086a 0x3bc50f853f0422 0x84c6398baf0596) (w 0x342c4068809100e 0x1d4c3d7826b0002 0x1dec36a8b9512c2 0x2410f864706b2)))))) (q (q (q (q (q (w 0xc20a0c0310c9a 0xc0a018c141041a 0x1ec43d383db09ba 0x25bc55f80ef086a) (w 0x1eec018869d184a 0x1d8436a87c10282 0x87c1ac878d0ef6 0x10dc0af40318012)) (q (w 0x87c0a0811d0062 0x1eea018c2250f7a 0x243d7820f195e 0x1ebc01881ff0062) (w 0x2e3c2b740318012 0x506325803081df 0x2d420ffc64f0061 0x9cc13b82d50416))) (q (q (w 0xd6436a83051602 0x106a106c6970d8a 0x192c34d42118636 0xc432581ea8427) (w 0x89632d8646843f 0x1ee2116c153043d 0xb2c6578301044a 0x243dd87af045a)) (q (w 0x39da0ffc1ff043e 0x6740e387550a5a 0x188c2fc8607042a 0x3b7c237817f0caa) (w 0x1d4c1ac877b0b7e 0x200a0cec6470e62 0x201c639819d0c9e 0x9ac3d78d0b101a)))) (q (q (q (w 0xc41ac86d50002 0x4ca0cec1eb0012 0x67401881eb0c9e 0x26540bf881e8267) (w 0x19fa0cec291029a 0x1a5c362829303fa 0x1d3a0e3cad70e26 0x2cbc02e41fd9656)) (q (w 0x2bc053839513ae 0x9dc0f881a30a5a 0x5d40a6819d08b6 0xd2c5df88f503fa) (w 0x1814067883110b6 0x3b7c311855b0c0e 0x49c419812f105e 0x7fc29f85bf04d6))) (q (q (w 0x1ac41ac877b0002 0x2b5c38986970d8a 0xec01887310ea6 0x243dd81330c8e) (w 0x4cc05a828f03d6 0x20f202ec0090f76 0x243dd805d016a 0x504018864f0266)) (q (w 0xc60b58c2e8013 0x176404846b0ff5 0x2e5a053c0090f59 0x1c3ee8429039e) (w 0xddc05340af800a 0x4be0178978824f 0x2272099c02f16c1 0x13244e28b1b1556))))) (q (q (q (q (w 0x20d441988310b4e 0x1e343b088371072 0x30fc19f414186b2 0x67614383a682eb) (w 0x68e74a830d03b9 0x1934093c153024d 0x10b20eec69b039f 0x1e343d287a70256)) (q (w 0xd6436f86690e42 0x6cc097869715ae 0x49c5b487af1186 0x193405381dd142e) (w 0x6140ad41eb824e 0x128c6ce8085149e 0xb4c32685010016 0x77450b8b6903d6))) (q (q (w 0x56e09380a70366 0x6a0c2c64d0d35 0x5ec14b829d16d2 0x63c599842d112e) (w 0x1d043a98c250f4e 0x1cc433487210f1a 0x1a5c56b83590232 0x285c09b812f039e)) (q (w 0x94c093800903ba 0x2a9200dc15b014e 0x5d424e800b0eca 0x94c00d81dd025e) (w 0x6e0ad8127014e 0x49c00d86cb0309 0x77450b83bc8037 0x84c00dc0a70036)))) (q (q (q (w 0x4de4788832824f 0x21c442e86b30fd5 0x49e35b812682b7 0x200a0bac4170b41) (w 0x193c0bdc47f0492 0x1b2c3d4418f901a 0x6c3258001024e 0x20244a587fa8037)) (q (w 0x3120e7c001024f 0x11e20eec01b1ec2 0x6c053847d0106 0x1c46180f08107) (w 0x13840e78083000a 0x20e0ee801b0a76 0x20c0268a1b1489 0x20e00d80a70d2e))) (q (q (w 0x776005823d08f9 0x3d8406282d30cb2 0x20c053801b039e 0x194446180b083d7) (w 0x29c00d81cf03d6 0x1a403181dc8163 0x6c0e780830162 0x14c41414063814e)) (q (w 0xa1c6aa8705018e 0x236c1e98af518e6 0x2034402820f02f6 0x1b5408e80011012) (w 0x6c031803b06b2 0x137c0054083814e 0x6c08e89f90163 0xec0418659014e))))))) (q (q (q (q (q (q (w 0x2dc41b406380c6 0x1ebc0d083428107 0x1a5c33480630106 0x13459240838036) (w 0x157464640b78f5e 0x20244068805041e 0x47b383590ec2 0x2dc03180830036)) (q (w 0x18c34b86b10f76 0x81c1d040638036 0x2ee412d88c90536 0x20e165888b17aa) (w 0x2de43885850b7e 0x18c3278245014d 0x73e327806282f7 0x1ecc419830b07c5))) (q (q (w 0x20f434d817b065a 0x22f20eecad7123a 0xb2c46f41eb87a6 0x1a40ffc3cf004e) (w 0x1a6c0bd864f03ba 0x19a41ac86d500c6 0x1eda0eec0a70d2e 0xcb43d981dd03d6)) (q (w 0x18c34d817b0c9e 0x8560e487a683bb 0x20cc03b83e3019e 0x5ec034883d039e) (w 0x29c56b891d0d36 0x1ecc0f581fe80ef 0x5ec34d806918c2 0x1a5c33483590daa)))) (q (q (q (w 0x21aa034c077014e 0x1a432780b5816a 0x18c00d81dd00ee 0x18c000818e80d3) (w 0x600480690f5a 0x193c08e89f90d3d 0x1a401d8001187e 0xb141f3400180c6)) (q (w 0x1a5c4c0857f0d62 0xfc00d4063841e 0x4ba034c7af007f 0x1de34d800116f6) (w 0x4be54f808507d9 0x3cca0bdc0770002 0x242c14387e90196 0x4dc3d982d106ba))) (q (q (w 0x250403b869b02f6 0x25220c7c0a70002 0x73e09a811b0192 0x17ec0e784410fa5) (w 0x2dec0c7815b0596 0x1a6c0bd81370f66 0xecc05380770002 0xe7c39086ce82b7)) (q (w 0x219c20082cb1276 0x5ec3d9813702b6 0x29c34d8b7b00ee 0x78c44d40778002) (w 0x29c03b80010036 0xfc45ab40778ca2 0x44a0869b005e 0x30c42ea82ea826f))))) (q (q (q (q (w 0x37601780dd0016 0x21ac43681a100c5 0x18c441415b8012 0x1ebc0ad81371dda) (w 0x14fc00d800901ba 0x29c03b869b0002 0x4741808680c7 0x2d4419400180c6)) (q (w 0x20f4776816880c7 0x1dc00d80630002 0x432780688003 0x41f2869a8003) (w 0x1de4fc893a80c7 0x4744fc893b1a8d 0x3c41438baa810f 0x83c08d88f5007a))) (q (q (w 0x3094031801b0f7a 0x1eb434d811d00ee 0x21c32780090002 0x1592000c69b0002) (w 0x17400d853b09c2 0x6c29d84e10f5e 0x167c0cb828080c7 0x34c61284f717da)) (q (w 0x2c11e841f02ea 0xbc1c280330f7a 0x1de000802d0036 0x83c03b822b0f69) (w 0x29c3d787b70036 0x77a031c7bd00c6 0x134194806b1876 0x1a2436a83cd14f6)))) (q (q (q (w 0x199c56b835907a6 0x130c63d87b3018a 0x6c1c280330f7a 0x18c00080a7005a) (w 0xcc2b2801a8067 0x6c3d784390f5e 0x19346c780010c9a 0x1cc1c140338002)) (q (w 0x2c024839d14da 0x1d0441b88351b8a 0x15fc4c0824f0232 0x49c00d894b0036) (w 0xb43de80330036 0x18e01780a70002 0x1e6c55583df1935 0x93c1ce84c90336))) (q (q (w 0x29b42d38a2f1302 0x20d46e28d651062 0x1d042b288371072 0xd6408c80c50ec2) (w 0x18c02e801b0066 0x4016813280bb 0x18540a040638a72 0x6c03185650002)) (q (w 0x1ea4053803300ba 0x18e127810c80bb 0x20e44f8820f0afe 0x1b5429f8615106e) (w 0x400d83590ec2 0x29c019805d007e 0x19346c780010c9a 0x6e000864b0002)))))) (q (q (q (q (q (w 0xce000864b00d1 0x6c019864d010d 0xc3d440018002 0x3982001c0a70002) (w 0xfdc1ac872b129a 0x464180a70006 0x328c0678efc8037 0x1fb434e87388067)) (q (w 0xcc4e28ba501fe 0xd643958b570cce 0x320a019cad70e06 0x25346cd403f8002) (w 0x41fb8bc519fe 0x6e0ae801a80bb 0xf74107858b0025 0x42a0882c80d3))) (q (q (w 0x1584364829e80d7 0x2ce457580131742 0x93c50283dd1372 0x83c1ac857f1302) (w 0x6e00d87bc8027 0x293c15781bb03f5 0x1de701816680e7 0x10645138a0b02cd)) (q (w 0x2d63c38a26810f 0xfd4395892d00ee 0x441688310992 0x2d41fa884080ef) (w 0x26ac3678721123a 0x400580cb0bb2 0xadc4888304816b 0x2b4c10e82cb050e)))) (q (q (q (w 0x1dc05a80051026 0x29c000849d010e 0xef203bc0030036 0x2d62e980878d6a) (w 0xc00d80a700ee 0x119c1a887ae80ef 0xfc36a8b570066 0x3d8400087b306b2)) (q (w 0x29c05a800300ee 0x185a019c01b0006 0x14e457e8c250986 0x3c1465880c108ce) (w 0x447d841914e6 0x29c7b0820f01da 0xfe00080330036 0x11bc2ae8c830825))) (q (q (w 0x104a03bc84d108a 0x20f441788350aba 0xf747498bb6816b 0xcc03b83dd016a) (w 0x1de01f87b30002 0x2464a891d0025 0x1dc30a806b0027 0xfe019803f0f66)) (q (w 0x1a40198001089d 0x1a601f853f0066 0x1ae000894b1059 0xc1078b4501d9) (w 0x6c01f80010066 0x6e03580328007 0x1a400d86150025 0x1ef401980030f66))))) (q (q (q (q (w 0x25fc02e40038f6e 0x4ac3d240138002 0x1b5400183eb0f4e 0x1ebc06787c101f6) (w 0x3b8438f401b8d36 0x1d0c2ae8d5f095e 0x2146cd40338c92 0x6c05383f7144e)) (q (w 0x11347be403f8002 0x264c00b814b152a 0x1ed418d8b0d0f42 0x1c8438981b30f62) (w 0x5e324874315ae 0x1eea02ec0010f61 0x400b805d1abe 0x1ee43e086490e86))) (q (q (w 0xc00d803f0f66 0x5e3de869b014e 0x5e00b864d0005 0x1e9c16481cb0f3d) (w 0xfe0c280028037 0x3764070825900e5 0x106468c8f051416 0x1a600080090f5a)) (q (w 0x1e92035c1b31299 0x6d423a86b516d2 0x1743bd87130f82 0x1ecc29c835915ae) (w 0x29c03585391766 0xc01f801700d2 0xc32687bd0f72 0x22240308a8080bb)))) (q (q (q (w 0x2ccc14388dd15a6 0x230a034cc25112e 0x108a039c0c90d6a 0xd643c686970cd2) (w 0x1ebc0398ad70e42 0x29c02e801700d2 0x2f12001c003007e 0x163405d8d9b004e)) (q (w 0x252c00140178002 0xc22001c7bd0f5e 0x1ef40538003184a 0x46c01e8f328007) (w 0x83c37e403f8272 0x320c08d804d0172 0x43d887c10f72 0x1a6c0018647023a))) (q (q (w 0x1f5c14e890480bb 0x19143e0406990fe 0xb2c1f580730f6a 0x1dc039815e80ef) (w 0xc34d805d0f5e 0x1ed42a387ae80ef 0x1dc03580730f4e 0x17400487ad0d36)) (q (w 0xb2c07a87ba80bb 0x17e42fa406b8f5e 0x2c55f823d010a 0x1eec08d8061184a) (w 0x474676805d00d6 0xc34d80090f5a 0x186143816280bb 0x46c01e800b1bae)))))))) (q (q (q (q (q (q (w 0x243d6811d09be 0x1a6c02e8a1b0006 0xa1c176806880bb 0xd6434b88f50daa) (w 0x19245ef8b0480d3 0x2dec0b680251436 0x46c0058087009a 0x4746a380c90196)) (q (w 0x1a6c00480030f5a 0x3444043406b80ba 0x18401f407399fe 0x17403580731436) (w 0xfe00487ad0d36 0x1745bd893b02bd 0xc00487ad0d36 0x33c0234061807e))) (q (q (w 0x1ebc165806880ef 0xfc030815f00ee 0x17403580731436 0x2400187ad0d36) (w 0xc048803f8f7a 0x46c5d58be080bb 0x3ccc24440618552 0xaa408d8ad31b6e)) (q (w 0x351c13380c90196 0x193400487ad023a 0xe01f800300ba 0x2ee41658e690da1) (w 0x84c001403f8d9a 0x1a60bc82aa80bb 0xd6439584fb0f6d 0x33c039c7b300d7)))) (q (q (q (w 0x102009c0a70026 0x1a74612876d07ee 0x1f4a020c0a70026 0x263c419887113b2) (w 0xd6403bc6d50e56 0x4e02e80410026 0x1cac3c68ab1007d 0x207441580fb0daa)) (q (w 0x4004881b1046 0x20cc0418870807f 0x1e3436a80030b7e 0x135c22f404186b2) (w 0x318c3d9846714ea 0x1045c480cf00d6 0xfc2c2853b0006 0x4b2035c05d0026))) (q (q (w 0x2474020806b019e 0x1740098585192a 0x1e7c5a182b48083 0x1eec0d087a70592) (w 0x1a5c33483590daa 0xfc02087af019e 0x21aa020c05d0026 0x217405b899f1a3e)) (q (w 0x1b5400188331086 0x19243ab83590f1a 0x11bc1bc406b8002 0x5c3d9806b0f82) (w 0x4009803f0082 0x29c5bd893a8027 0x6a009c05d0026 0x5e3d783590daa))))) (q (q (q (q (w 0xa009c0a70026 0x193c009401b8c9e 0x11bc44640138006 0x33c32387b10f6e) (w 0x1aa4005403f8002 0x1f02020c0090f5a 0x3240658041007e 0xfe00d801300ba)) (q (w 0x6c01f8d470025 0x6e0e688428027 0x4e001864b0025 0x4fa01fc0cf00b9) (w 0x3c14505811b19fa 0x402e80a70832 0x1ca020c03f0026 0x377201fc041007e))) (q (q (w 0x1dc09a87af033a 0x29c02e803f06b2 0x38cc5a082488083 0x22b4233845f07f2) (w 0x72a035cad70e42 0x20cc3f58b1d0592 0x1b5401f804100d6 0x22b2035c0a706b2)) (q (w 0x1ecc01f80411d26 0xc32787b700d6 0x1064af8b1a807f 0x1ae1ac872b09f5) (w 0x17406589eb1e65 0x29c00b80a7007e 0x17742ad89d0802f 0xf4c23b81d90a5a)))) (q (q (q (w 0x1ee41378cdd06ce 0x191c0018bdf0b6a 0x19243a18c950e06 0x1eba000c0010f62) (w 0x87400087bb14de 0x8c0a48025050a 0x32c026800b1576 0x3241338da70236)) (q (w 0x1eb4009805d023a 0x351c00b81530012 0x192c001864f002e 0xe15880018006) (w 0x26000853b0bbd 0x333a009ca6d10f1 0x209c43f8cb913d2 0x200bc3590ef6))) (q (q (w 0x8d4000403f81b2 0x1ce16e800080bb 0x203bc1af0001 0x23fc00040839cf6) (w 0x29e0738000810f 0x205ac0e50001 0x37c00040b781c6 0x30615f80008173)) (q (w 0x2062c2bd0001 0x33400040c981aa 0x33606d80008197 0x2067c0d10001) (w 0xc11740d18582 0x35600181a481a7 0x206cc23b0001 0x6c400040db9a3a)))))) (q (q (q (q (w 0x37e11c800081bb 0x24d2070c2df0001 0x25c400040e38006 0x39e542800081cb) (w 0x2076c6990001 0x239400040f194d6 0x3ee22e800081eb 0x207fcc8f0001)) (q (w 0xc673410d990e 0x4ae2468000824f 0x2096c49f0001 0x2f9c000413395f2) (w 0x4de3b58000826b 0x1bea09fcdc90001 0x239c00041418006 0x56e0018c0482a7))) (q (q (w 0x20aecd2f0001 0x12f4000416397de 0x5a6693800082cf 0x20bacddb0001) (w 0x34d4000417b8972 0x63e2608000830b 0x20cec4c50001 0x24ac00041a19826)) (q (w 0x6be26c8000834b 0x20d8cde50001 0x41400041b5891e 0x6ee1218000820b) (w 0x20e5c9cd0001 0x163c00041cd9452 0x7666c18000839f 0x20eecd890001)))) (q (q (q (w 0x1bc00041df8eb2 0x78e2ce800080df 0x20f5c5ab0001 0x223c00041fb996a) (w 0x84e6f5800083ff 0x210fc5b70001 0x8fc000422598aa 0x74e0e980008457)) (q (w 0x2116c5b10001 0xdfc000422f8462 0x8d65ec80008463 0x211bc5df0001) (w 0x53c00042398876 0x80e1018000829f 0x211dc5ed0001 0x25ac000423d8bfa))) (w 0x6a600181a8847f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,186),(1,59),(4,1080993118621163566),(7,53174921293816299727917475598088454154),(9,74961886858876100012761130),(10,8855491124144945102947),(11,74962256307231158273204330),(13,8265069172312930631712),(21,6752269527285920596103),(22,136903090692231),(23,14698537099),(24,1044962121035604014),(25,41210936227055470990817930188734390359),(28,8634085152673193787484),(29,1761313),(31,1794205),(32,614085967227473207596039979040),(33,1441288224227385376),(35,1058472921126355058),(36,2147737614),(40,130872344540039350153633817),(41,113812742193227),(44,74962256289203565623631904),(46,12148170866),(47,215425142586378732116673421322),(48,9187302795410767290502),(49,911160140858074423098671046704),(50,113809051181102),(51,19940387560789041385337679253787181088),(52,15054128484547444342809),(53,1116978476005122080),(54,579425459663898571157533876270),(55,12281856078),(57,12685058205),(58,4169401056007138213937),(59,15772000427),(64,116560246309013),(65,15771983918),(67,98415552807026),(68,10183021592041931055122),(69,119303521927200),(70,113810192195630),(71,75264635128894884081279129),(72,16711401505),(73,7969952807730373927048),(75,106394327545140722933628960),(77,117651435421727),(79,5030592233855168493473991294713886),(83,1794187),(84,23576710133417695275835402),(87,113811735502894),(88,1035928528871276591),(89,194067829227552),(90,1794195),(91,1794207),(92,1302667),(93,981902929555505267),(96,1466539),(98,1548467),(100,1286283),(101,1302685),(102,1302675),(103,1286291),(104,12617924778),(105,1378164161628233746),(106,1342097980676988938),(107,1117021915707228206),(108,12282388594),(109,11611234350),(110,11476754478),(111,12282388627),(112,12684992669),(113,10537189466),(114,1302662),(115,124258908299378),(116,8670938105125566800014),(118,12617924747),(119,36271907132028932963270696),(120,12282282098),(121,8671005642625155178542),(122,12349530226),(125,8375614537016328380462),(127,12617859219),(128,118203674746969),(130,1441245343005392928),(133,93698023552660209299472406),(134,136904365744242),(136,157232310509590),(137,157232310509582),(138,10551893424771143294983),(139,1441214006856851488),(140,420),(143,67706561215907175256784927),(145,411071235719622812321058979655455657353222),(147,1697298636805591089158),(149,103365905563694),(150,8670987648019867975726),(151,1040451375120113779),(152,36571740181417692946882566),(153,129203757498414),(154,100617327837352),(155,134155586691186),(159,8043694750227223527580),(160,1918668573440794230794),(167,117661637206151),(169,103366375325810),(171,1080993118353580239),(172,522476934429868064),(173,91284894117780385517895718),(174,134154512949362),(175,10470228001),(176,127004935774254),(177,136903292002418),(178,1288072926284996619),(179,8670956121168444014638),(180,1058449278807416946),(181,127004801294382),(183,270246766115545110),(184,48384350765078),(185,71032878246906565814698030),(186,103366375325843),(187,968387733029593202),(188,1585320400450592800),(189,103365704048686),(190,7464513553994379998260925821222956),(192,41210834792717580443557706863546204191),(193,127006882013353),(194,124257230577778),(195,74961370629293803499102344),(197,1360149213027287054),(198,74961924054142259192291374),(199,101716369686574),(200,1288147153386209311),(201,4169450605496899067936),(202,136355549880457),(204,8265123215508593377328),(206,120408335794222),(207,9187518998432672112754),(208,1794182),(209,1121523315238363278),(210,1286278),(211,34458333872123555715743775),(212,1342132619454013450),(213,109412029908202684592807978),(214,1121523315238363289),(215,1035928528602677295),(216,136354609946738),(217,1058469619772219438),(218,103366375071858),(219,842273747042017394),(220,10552501493742019657759),(221,846776797584769139),(222,68010157995617108115374222),(227,8522940745993075220505),(228,6509821981),(229,71032730812568864195575854),(230,1121495822279688306),(231,129758144512046),(232,118211392626734),(233,100616924930162),(234,252227969559552014),(236,129205234171950),(237,7140111359747547682037212211576861),(238,129203958825006),(239,1441281077133295648),(240,96722773211589328304013344),(241,129204428587054),(245,8892154900677513232430),(246,1116954833686224928),(247,1360113478899417102),(248,1360113478899384334),(249,1360112928808026126),(250,127007485706326),(251,72846304045475188767637681),(252,94019452526638),(253,15033524317),(254,4132543606551738818600),(255,132506923581613),(256,833264898251276334),(257,1085468127121170478),(260,8080642292013920764018),(262,282267860447734174876485074976),(264,34458186325193663852437536),(265,100614911615090),(266,10469777440),(267,1085496714423746606),(268,1085494515199189038),(271,109413688991858),(273,1017933926738837618),(274,8043627186336402997391),(275,2332742040212997880927001661210630),(276,15054128497742792220704),(277,124259243548786),(278,8670866018390040985646),(279,128105386967206),(280,1035941725963640878),(281,828762948293771310),(282,14697971846),(283,131957167767598),(284,1017933376915955826),(285,127005875134510),(286,1040432131183296558),(287,94018043166766),(290,1117019166458962054),(292,1035928528602734689),(294,5030607102133806601611902011580447),(296,123709488152729),(298,66528171884636),(303,1121523314097201198),(305,972877036053012616),(306,9150666051477992169518),(307,15033630753),(308,856757880895007686586643243027),(313,1396146674501828646),(314,1396146674501828630),(315,1396146674501730326),(316,1396146124410372118),(330,871539107022875661303279779865),(332,25841274978329),(339,131945153814560),(359,131957033476273),(363,126454307012669),(370,65894390160753530367959155),(371,391843407305375775),(375,36574249258400280969076767),(377,195611453197918226425913270294),(378,14508844018487257410486286),(379,963884131992821806),(380,11807033199941285961760),(386,175925887434784),(387,175925887369248),(402,299616249887921613549110288406),(403,118204010291232),(407,118210990121095),(415,4746653365566915461923491409870894),(416,8302012232489628852247),(423,36574286192429072042909728),(425,127008157278374),(427,1042420474522404676952757035030),(428,413),(431,1558331240695423063),(432,554652754386370299376553853062),(433,15975272211790069760031),(440,69520872489714884996612142),(442,8275507875632336085717309616029727),(445,8523382168583600185458),(451,60149737269758787654810196241998233606),(453,8486484176829506396192),(455,126039372185942637794705468),(458,1630361895557537869),(459,65890921799033715568533535),(460,931005871798895143896989761566),(462,1612345298024603689),(465,113813212414094),(466,6174761042),(468,8855446074953323741216),(470,8634058098081557733406),(471,963870386419859479),(474,914293953456300074),(476,8043748803313457020960),(479,12322888955435275247623),(480,10469253151),(481,104580717400720310513917982),(482,71334740857013389673750668),(484,1441214007192444960),(485,321),(490,72846451587902578569191538),(491,16375767154),(505,131956429430990),(506,12987016787981905813536),(510,34759827421229969580310534),(514,594278926746589195713894416414),(517,8855446074953323733024),(518,43433863675935),(519,963870377963151374),(522,120410819158130),(524,120410953375858),(526,936862535503831086),(530,981901281160478835),(531,15167807602),(536,940870701837821535947617566792),(537,53332219985949),(542,856720401538786439463030382670),(543,7859263338288086687922),(545,12987052816778924843040),(549,103915459821614),(552,47756517887885026393448479),(553,16174530593),(554,1540279456911474710),(555,1540279456911376406),(556,93469830922286),(573,1558308699163549783),(576,9150666051479267631150),(577,123155906756641),(578,8523413684433464639535),(586,9150666051479267237934),(587,119311441690777),(592,14832836817),(593,101167351808046),(596,1008919576832491553),(597,10604478497),(598,132505043820590),(600,1558296054712647754),(601,4543650976844674457477683794411550),(602,936862535235395630),(603,190221619183690),(618,72543814300120751429386270),(625,83566574952471),(626,932356186828791854),(627,1085468126920122414),(628,544988887131619353),(629,9150580456140795289631),(630,8670902068627805093934),(631,132506922868782),(632,9150666024533581226016),(633,58829979639837),(634,1080963976328511545),(636,63778184716348),(637,12987624806367529459744),(638,100065758928919),(639,3579082725447983947798),(641,981870490875019297),(642,981871590655082529),(644,118761685336198),(645,2454453841690544221455374980022290),(647,117269752542751101043810383),(651,1035946125620830322),(652,1585320401323032608),(653,17594266599438),(654,581888338956181413760757661727),(655,819741999438757902),(656,132503030833198),(657,2066251526631850164238),(659,614085967374930066595136536608),(660,247719422129856535),(665,129208120172658),(667,129208120270962),(669,15436898419),(670,15705333875),(676,891425031574052344718489354278),(679,1121523315976249390),(682,1040455773166034990),(692,1044962120431624238),(694,8671010166018608849031),(696,69823362131476081516896302),(701,3579069218500345569320),(702,93468018745393),(703,62126165450784),(707,3221487645),(708,1044962121572474926),(712,53332488683552),(714,113652235457531251960594505),(715,1058470171138678830),(716,1040445324785672238),(721,1008909129861562429),(727,932338592495321134),(729,1058472920454586482),(732,6490952952744032903467831902076958),(738,69823804979453883109933103),(739,1040455770548789294),(740,7464223873909382567510261274902572),(744,129207784317098),(749,1085494517681938478),(752,614088989689704316686761353303),(753,1085494518957006894),(756,932341891030114350),(759,8855495628299160141870),(760,134155586912370),(761,134155586650226),(762,134154512908402),(763,124258908258418),(767,571994192503022838055887429655),(772,74962256293718159294316590),(774,136905640812658),(775,9150643533480057020530),(776,1040455772629164078),(780,8671005642624014049326),(782,1040424983082360878),(783,72846451511323793389076526),(792,36574249231378683204468767),(793,9150666051479267631239),(794,93469629595694),(802,702628070041542716),(803,704545),(804,424),(809,213856219643910),(814,2332729671694044334416522490560518),(815,224851335921670),(817,3449143),(818,4169432579003828797472),(819,53332488618016),(821,34156102421726247030218812),(822,1032478264744939676290152759368),(823,36574175493933735849885736),(825,716152614362136609),(826,1558363126532636763),(827,1067473522639708274),(828,3547417),(830,3416349),(832,3383583),(836,3514655),(837,3547423),(839,216057524879400),(841,8523161461411439263790),(842,213310893555784),(843,432),(848,3186987),(851,3350827),(853,1116992773615460380),(855,463901001343385614),(856,3547439),(861,3350835),(862,3383607),(864,34154183771167204275593238),(865,544983387359035417),(866,3547447),(867,8264852999530279600158),(873,1288077325875019807),(877,13245307242607756640304),(879,3547457),(881,579421831557859770564293869599),(882,2332729673507765141262236626706442),(886,224306009833544),(895,66528238829624),(897,3514703),(898,123709622419609),(905,3514711),(909,1630365194696540234),(912,3514715),(915,129757606928499),(920,416),(926,11812298798),(928,3449191),(929,3481959),(930,123624987840968476690931730),(931,2957639),(933,4243233072146943696927),(936,109416642166234889975349290),(937,3416427),(939,3481963),(945,1666398390298755122),(947,1121516718168154226),(952,3449203),(958,1008926173902356513),(961,15348200029416728420384),(964,2147737622),(968,34155733468823775514845216),(995,136901480038553),(996,136351656902713),(1005,1080992564033462302),(1006,100616522227758),(1009,123151476981792),(1015,1053928081825964123),(1017,117659958247455),(1029,70730646661362233630933022),(1033,100617260425262),(1035,1080992568462647392),(1039,26391433527334),(1053,53332219920413),(1061,8855419053355559501905),(1063,59487983428382150590640564383324520527),(1079,32989040082969),(1083,981902930159394931),(1088,569518312424578215683681878046),(1090,8855364983771751915550),(1096,36573216047057574356574222),(1097,1441214007192518703),(1098,7261716728910819167369514036420638),(1099,4026925088),(1100,2213825479221526577166),(1103,3449209),(1105,1058473471284658290),(1106,1044962120432017454),(1108,11807033199947459985440),(1109,104581234035681554105860187),(1113,355810211233259542),(1114,517972787932479526),(1115,63779392733266),(1117,10551893420373096783894),(1120,53330005327897),(1123,1288059732078338073),(1124,66528171753532),(1127,12282380345),(1129,801703412009492540),(1131,1121499123834781831),(1132,66524144861216),(1140,1441214006924009504),(1141,3221479453),(1146,4026990640),(1150,9150666024530091565088),(1152,1396182408629731366),(1153,118211795427442),(1155,136355885252793),(1156,13577348635934796931113),(1157,544988887333396512),(1158,981902925864427635),(1159,1771099123350495289358),(1162,68006320514335244557008929),(1163,36574249231379233027620896),(1164,1585320401255989280),(1165,57494912166266088324436146942078353439),(1166,3514721),(1186,62129588273200),(1187,3481903),(1192,15385386260885775540284),(1193,2029358041783033077782),(1195,26599578134303431016497166),(1197,463901001410535438),(1199,9150593984536427307062),(1200,3416445),(1201,128105185640615),(1202,1117015865104793657),(1203,932341891298746414),(1207,62129588371516),(1211,1062978720179241074),(1214,3416411),(1216,62126433886240),(1223,12987624840456080990240),(1224,128653330300989),(1225,13208413754460270542886),(1226,66527433523256),(1227,53332219789341),(1229,8633787858466026315806),(1231,8634112177563386011744),(1232,74962256181103973447884832),(1235,3481969),(1236,299613227610275074523816951852),(1237,123159933321309),(1238,4280081524298156048416),(1239,131956429463761),(1242,96768432914478),(1243,8634058125027579117706),(1244,508960090113040416),(1246,1360149213027319846),(1247,72543592885088743304986653),(1248,522468138336845856),(1249,1053962174002225353),(1250,53332421509152),(1252,891425033308082321392344514600),(1257,409868250168680467),(1258,47832447057951),(1262,1116979576859156510),(1263,3416435),(1266,7600770157349183938582),(1267,6973698010165114249352),(1271,571996609764109550677930729494),(1274,132505379938511),(1275,13208332681418425950255),(1277,15772434571),(1280,96723216208173269390852128),(1281,7626800098753644282063944331755574),(1284,360331405596942367),(1286,12986944727088460570656),(1291,113810124955694),(1293,16106528815),(1296,1117016964482875506),(1297,238046415151118),(1301,136903627759817),(1303,1657386792460615727),(1307,1040432681274720302),(1312,238048294338592),(1313,16107610289),(1318,8634058125027579355278),(1320,287),(1324,486447589735653418),(1329,30238650318862),(1330,136355885252797),(1334,517976086736068650),(1336,101716906573991),(1337,120411020517490),(1340,96768432947246),(1342,14430126281),(1343,136355885293748),(1345,11806997156850347401248),(1347,124807925784691),(1348,1558304301117038671),(1349,1441214006319906845),(1352,481935743771099215),(1353,53332421525578),(1356,130304812982440),(1357,175925618802717),(1361,190222021910602),(1362,13960339595),(1365,13577312604388663763017),(1366,3209985700644520198175),(1368,12987052816778052313120),(1369,118210050646062),(1370,1121511768352768114),(1373,100616656593031),(1377,311),(1378,63228093358167),(1381,1558308699096408138),(1382,9150638968851158327395),(1383,132503030800430),(1384,114363102478471),(1386,1842038771739328544),(1387,428),(1388,1117016966630621298),(1393,136351656050720),(1395,113260302065807),(1398,71032952232058840738758770),(1403,581901340000755290431814746247),(1406,1058466873409683661),(1407,132503232192558),(1408,3758489632),(1414,103367400792108542871592982),(1419,127008023060646),(1421,53332421574688),(1425,124259109585010),(1427,544998784414605372),(1429,27448025128),(1431,26297235985448724523532298),(1432,8634098644228005576842),(1433,4026990624),(1434,9003029041347177382002),(1437,15385386260885708177437),(1439,47834259308566),(1443,63779392602162),(1446,481935193277063238),(1447,58830449360938),(1453,225331384385924658206408327174),(1454,826971452515142071626267508750),(1458,34456636623030742931537938),(1460,123705729687694),(1467,819742001720664094),(1468,1711431637659377756),(1477,905332938857717908),(1480,856725237389638850566653927454),(1482,3408030),(1483,932338592495231022),(1485,14020070494803673833564),(1486,1711543786435682336),(1489,127008090284167),(1500,175929981050912),(1508,1666398390298886194),(1510,1085496717980852429),(1511,136903762043084),(1517,8486322025807008301102),(1519,1058472919313989746),(1520,9799065734),(1522,842273747645841542),(1529,1044962122311327951),(1532,1288079523354763278),(1533,1747449987975569480),(1534,1103511116020621519),(1536,1666395090622799925),(1540,7261360160768925175141195976376392),(1542,13208413748962376736809),(1543,10551929453568162258958),(1549,6125438744705404038538038238920710),(1562,127008090284239),(1563,127008023109779),(1564,409871001766641678),(1566,1067469673812541582),(1571,522468138068213789),(1579,83568722632727),(1580,74961665939323621097078814),(1582,164380478373928),(1584,118211392684167),(1586,11806997156854105505824),(1587,100061396860959),(1601,131956429406289),(1604,118761685377159),(1605,508965588275159088),(1606,111230030895630445860749342),(1609,1040448076048335047),(1610,3506223),(1612,86871888076830),(1614,8855446079355061403737),(1616,1008926173902381086),(1617,981897974974750798),(1620,2351151),(1621,10604445729),(1622,67707889498577370117046302),(1630,1040455773166624934),(1631,544998783407841367),(1632,1666447868322136114),(1634,63779258458189),(1635,9150620988537844391975),(1637,14429134919),(1641,1116992773346951200),(1642,8486511180284925698087),(1645,113260301246479),(1647,1441218405239021600),(1648,123155772080189),(1649,517963990832963606),(1653,72544183262030423676157994),(1654,87971601637422),(1656,1751939288917991434),(1661,1117016964818419826),(1663,127005875298350),(1664,1558295504352829451),(1665,109412682375302),(1666,127007083249801),(1667,8121131123),(1668,1058473471284396146),(1669,1116992773749678110),(1675,931005871429635980159749652510),(1684,224308023312483),(1686,12322906976431257542726),(1689,8265069173412978876431),(1691,8855364983772758269967),(1693,517973337956999210),(1694,911196413097220790224933363760),(1695,8338910223695174844530),(1697,8634112154473641828406),(1699,15033663521),(1710,12322906976431257542670),(1713,1117024664621359272),(1718,247724370401951767),(1719,119853277642784),(1720,136904835522726),(1721,981901830581215370),(1722,119853277708320),(1726,128104447197230),(1727,1049437680767713326),(1728,1117015867252736089),(1731,7895918098815776399390),(1735,15033679905),(1736,8855364996965891448886),(1737,7600878300365559554063),(1739,13208386729564038815782),(1741,69521278376644494291419251),(1743,1630365194696540202),(1747,100617461899378),(1754,13355924648408021327914),(1756,113260302033030),(1759,1117016966831947890),(1763,1116992770998689846),(1767,113809051148334),(1768,986406525491798130),(1775,136901479940249),(1784,9150593986729276547159),(1786,126456051392551),(1787,8265123242997524987979),(1789,11437373169657520111647),(1793,87420772081710),(1794,716152614698434606),(1800,1116996623853338792),(1806,1040432681274458250),(1827,1085496716705767594),(1828,13208337187768711716937),(1830,136904231731281),(1832,1396207701826396210),(1838,1823983689688825871),(1843,129207784521867),(1845,131953275011240),(1849,8486322022506594091054),(1850,1117012562409168989),(1854,96768164479022),(1858,96768433111086),(1859,113260167282749),(1861,1278013),(1864,1288129554824822815),(1870,12215058489),(1876,8707921672962383143112),(1878,16644489273),(1880,131951865233469),(1883,9150666051479267893455),(1889,8043744286519219970071),(1891,119857371906183),(1902,1116994424628740273),(1904,1080992567254687822),(1907,936862535504150543),(1908,108203104088588605979025455),(1919,1080949679992873053),(1946,10469744731),(1950,123155906789409),(1968,16644964449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2120cab30001 0x15c4000418d831a 0x92e2f780008487 0x2129cbe50001) (w 0x6dc000425991ae 0x5ce0b98000836f 0xe1a12dc5a30001 0x1474000425d8006)) (q (w 0x9ae0018b648003 0x522001c0030419 0x350c2f5420d88b2 0x9b6051807900f6) (w 0x1fc2137c3af0a35 0x36fa0e4c86d0392 0x3a443d4427d8832 0xa063d986970d16))) (q (q (w 0x1ea2148c0c10509 0x1a2c149c04d0226 0xa6e31a82978d2e 0x85214ec14505c1) (w 0x21e214fc7b7007e 0xa3c0ea42ab959a 0xa7e6c7829e83ab 0x1a5c520821519c1)) (q (w 0x9160578244855f 0x342158c813047d 0x9c4db42b38586 0xade6e785e9056b) (w 0x39f415cc02705c9 0x208215dc007121a 0x33aa15ecd91138a 0x8fa15fc1970106)))) (q (q (q (w 0x5ca0e8c22b03a2 0x373c15a42c198c2 0x34407f80870b5e 0x20840d5881c858b) (w 0x27ec09641ab904a 0x366c15c8634825b 0x246c08987b3009a 0x2b5c39086970d16)) (q (w 0xb1e46c87f88573 0xb26420884f10c5 0xb2e29d8401025a 0x1e243908acb1d85) (w 0x17a166c7b315ae 0x4440898037014a 0x1a5c34587b3059a 0xdc19387b4806f))) (q (q (w 0x17e14f87a90766 0xdc476183671545 0x1a2c089804d0582 0x2e5434b878912fa) (w 0x9c09940a58106 0xa7c05287a8859b 0xf7c2d38430814b 0x11b43698829104e)) (q (w 0x1ed44e28b1b0992 0x2e5434b89610d16 0x14e430a81d10f66 0x270c1e2831285a3) (w 0x18a42dd820d08c6 0x2c8c084810701c2 0x31407585f31a7e 0x41e08682c5084e))))) (q (q (q (q (w 0x16441ef83e10cd9 0x328465687db172a 0x14e408382d11012 0xa7c118805f014a) (w 0x35202fc6510c2a 0x2aac0df86950d42 0x29b42d38c8b09a6 0x21840bc83f502ca)) (q (w 0x1a2c420886310be 0xd643b0872b0d2e 0x5042b08c08820f 0x4260e082570c02) (w 0x41c193891b0f65 0x1a5c56b868b0e42 0x43629d8405046e 0xfd4033834d1c91))) (q (q (w 0x1cac420885f02f2 0x1b7c08b86490e86 0x25c20583590d2e 0x8dc29683590e56) (w 0x118a033c7bd0892 0x19a04bcc89059a 0xa7c02f82bd0c2a 0xa7c15e809b0ca2)) (q (w 0x2214656406780be 0xf7c77084308283 0x2714264834907ba 0x18543de87b51232) (w 0x19c1ac878d0e56 0xa7c02f810d0282 0x17e3db8d8f0ca2 0x18fc31084cf1351)))) (q (q (q (w 0xb6416a8961113e 0x77c0ac86d70db2 0x166c2fd85a512ca 0x1f0442e88690a76) (w 0x5dc3e940678106 0x1ecc3408111013a 0x25940ef80010daa 0x208c0418e4700ce)) (q (w 0x17c05288030c96 0x4b2000cd8f053e 0x1b7c0ef40678a76 0x29634b828f013b) (w 0x13bc005410d90ce 0x119c28b80970283 0x77c36e891d1232 0x26c08687c1051e))) (q (q (w 0x186c082410d80ce 0x1a5c58d834f0dbe 0x16fc086882b1042 0x16e2086c0830b0a) (w 0x1fe44068d0b0796 0xa7c02f8001021a 0x259404e86968003 0x363c02f864b0002)) (q (w 0xadc0d28e8a8003 0x8c446c8cdf040a 0x2763e086970dbe 0x8742d786bd1ca1) (w 0x41406880ff0daa 0x404e4105851e 0x17c32587ad053e 0x3034595409d9b1e)))))) (q (q (q (q (q (w 0x218466f852f0452 0x2084420886710be 0xd6439586970dbe 0x692086c6490e86) (w 0xd8c3d98e8b0576 0xa3c46c8cdf040a 0x9720acc6970dbe 0x2a4408a8165080e)) (q (w 0x39d4426887f0556 0x1d5c34b868b02b2 0x35208ac10d0c92 0x8a427c81c10d4e) (w 0x20746e381ab02ca 0x43408a88271056 0xd6439586970d16 0x2b5206ac6490eae))) (q (q (w 0x1ff44cd8229181a 0x3543fc8805101a 0x19243a183590e56 0x356000809d053e) (w 0x28c0a880d31201 0x2ee43c48b2b0d76 0x219c42f8cdf0452 0x1a5c36286df1082)) (q (w 0x1eca069c3590e56 0x43658d846f064e 0x34c0868e751155 0x142a069cad70e42) (w 0x2c6c4e98a9308de 0x20741b68a0d1562 0x34c413882b1042 0x3543d483590e56)))) (q (q (q (w 0x1edc000809d053e 0x66c7805f0c96 0x242738a9904fd 0x2bc2cb825301a2) (w 0x14ec0e780830002 0x2614f853b025a 0x9844838d730c3d 0x2c042827f02ba)) (q (w 0xecc763865109de 0x1bc06c8153036e 0x414f80830012 0x17e12280008013) (w 0x2a4204ec631107d 0x194c3768bfb07fe 0x59455889d30cbe 0x1ed404e836d141a))) (q (q (w 0x1cac34b868b0f76 0x2b3c09a409d86b2 0x34e10188130576 0x34c04e8d871101) (w 0x2a006c249001a 0x363c006409d819e 0x414f8f610f82 0x30e2006c05f0012)) (q (w 0x59412e8057063e 0x210c177864713a6 0x21ac438899f1bee 0x34401886910ba) (w 0x1a5c324868b0eae 0x3614f800900be 0x145c0058a650369 0x4dc1d98b231026))))) (q (q (q (q (w 0x3403780d90472 0x414f80090a72 0x3632582368013 0x42202bc53b0f76) (w 0x2de41b9836b07c2 0x1c6c4e28a6d12de 0x1d0c1ac878d0992 0x17e29786490eae)) (q (w 0x17c20084c90749 0x15c3de87b50766 0x1d42e48b0080bf 0x2de45ce82d90c02) (w 0x13244e285a712de 0x1e343da805700be 0x1a5c1ac86df0ec2 0x363c32587bd0c2a))) (q (q (w 0x15e3db829f0012 0x17e06d8259047d 0x2c341ba82690e89 0x21541ee8a0d0636) (w 0x1a2c4398861108e 0x1c4c381872b0d2e 0x1d61ac8ad70e42 0x34e2028327020d)) (q (w 0x35641f8ca308f5 0x357428789d319e1 0xdb45a6816507ea 0x1c8406a83dd1372) (w 0x41c345872b0e06 0xd6456b80d300ea 0xa7c3de84050d2e 0x2429d800d00ae)))) (q (q (q (w 0x14bc1df825c80eb 0x192c03a40d386da 0x1d2c3d440758012 0x191c3dd877d0952) (w 0x1d5c0b280d281ab 0x274c32486890e06 0x21ac6fb884315ae 0x1d4401886910ba)) (q (w 0x14ec006805701aa 0x15f2006c009053e 0x44c1838057809a 0x1b7c3458b3b1002) (w 0x26ac1fa87350e5a 0x54c0db87a70586 0x1ef406c806f0106 0xe3c3c140758c96))) (q (q (w 0x54c0db82c31356 0x39c28b83f900be 0xa7c03a85390472 0x192c3de806f0766) (w 0x1d60008009001a 0x1a0c183805717f1 0x1e9c1618b3b0dae 0x3640418153036e)) (q (w 0x19aa02bc64b0f7a 0xfe4005825b03f6 0x8e407385171026 0x217402b853910d6) (w 0x36414f80751006 0x192c3de806f0766 0x260008009001a 0x2479e88130349))))))) (q (q (q (q (q (q (w 0x6000800d01b2 0x17444b34009816e 0x3629d808300ce 0x77a02bc4cb1589) (w 0xb0c0214075851e 0x1ecc06584fa8087 0x412083590e56 0x33433940d38f6e)) (q (w 0x34e00080d30172 0x3564d58e4d0ccd 0x12d41e989ab0ccd 0x1072073ca17045a) (w 0xf4c42f8861076a 0x9043d98667158a 0x26ac69f806d032e 0x39c29c806d0182))) (q (q (w 0x33406580090482 0x34a036c0010172 0x4065800901aa 0x2e433987b700da) (w 0x26d2004c001019a 0x2e458082051c0a 0x128c02f8287019a 0x34c00480b9019a)) (q (w 0x184133405f8002 0x2402f811d19da 0x147a000c00101a6 0x29942f94009809a) (w 0x14ec327823680bf 0x217c536886080c3 0xad45cb406d90c6 0x356163880c81a7)))) (q (q (q (w 0x1ff440087db14b1 0xb0c44b40e7900e 0xcd40de8460820f 0x1b4c27187b30926) (w 0x42656b86890f12 0x1eec086ca6d0f71 0x432781158f7a 0x67209ac083032e)) (q (w 0x20a20a8c53b0ba2 0x5664158827164e 0x222021c2c30086 0x56407e80f9118e) (w 0x49c33881c10386 0x91c08a80350ca6 0x9b400880430376 0x19ec36a81130f12))) (q (q (w 0x1dc456b868906b2 0x1e9c09a81510232 0x432787a9007e 0x10e0308000806b) (w 0x39ca044c0270c69 0x3022069c23101a6 0x33142ca8cbf099a 0x20044cd855d1736)) (q (w 0x201440389dd1012 0x1e3434487430226 0xd6456b86490ef6 0x34c02687c10766) (w 0x4d400080430c9e 0x21415c40f9806a 0x1a2448d87b308be 0x124c0338ad70e42))))) (q (q (q (q (w 0x1eb43c487b309c6 0x1a2409a80011236 0x3e40338ad70e42 0x24a01ac7a9006a) (w 0x524708837d0e0a 0x112c1d7801f15ee 0x5cc22c83710266 0x444089804d0582)) (q (w 0xb82033c0830002 0x294403340939486 0x19c08287ac80cf 0x1fe2033c0830f82) (w 0x19e3e08067014a 0x1a2429c81d10321 0x19c01a87a915ae 0x1ea408487ac814b))) (q (q (w 0x41c06880871b9e 0xd4000819d040a 0x34a07cc0a50462 0x29403380f9052e) (w 0x24e0eb809280cf 0x8743d68ead1559 0x1ecc041809301a2 0x157436d40a582ce)) (q (w 0x2014406889516ee 0x1ef43d980a501f3 0x8dc005852d02ce 0x29c05a819d040a) (w 0x19c0418035007e 0x20c28b8a78814b 0xf428b80ea81fb 0x22a2082c173034a)))) (q (q (q (w 0x138c08886810daa 0x25c3d6849301aa 0x407e8205020a 0x25e0528067006a) (w 0xa72052cae714f1 0x76453c8bdb019e 0x352079c08301e6 0x3cc10287ad0136)) (q (w 0x7c0994097812e 0x193c04b401f803a 0x2a6c3ef40978002 0x3ce0c8880d16ee) (w 0x25c29c827d0501 0xb6c5994105806a 0x841318a20820f 0x138c24982510276))) (q (q (w 0xeb425b40218f12 0x1eb401087fd1002 0x17dc075823f07f2 0x37456b87210456) (w 0xd429c82810182 0x40338097020a 0x17e02f80d08043 0x26d2044c0890349)) (q (w 0x25419e8b8b1dba 0x17c02e80891d8e 0x1eb427182511206 0x43c48113009a) (w 0x4140108ad70d12 0x25c29c822b00ce 0x342c68b4021806a 0x12dc1fc85f10bf2)))))) (q (q (q (q (q (w 0x843fe8801075a 0xd4000864f0f7a 0x1dec56b87210a72 0x19c04b810506b2) (w 0xfc25540218502 0x32aa033c021006b 0x9c1e78525030e 0x6946e78b97003e)) (q (w 0x8408e80010956 0x279c06840278106 0x37ec10e82870f92 0x134099814b04f2) (w 0x20c34b8a630d8a 0x2fc6554089815a 0x47408180e1031e 0x191c08e8088812b))) (q (q (w 0x191c3de80f90f5a 0x4b40d2801f0a5a 0x254068805d15fe 0x33c00f8a79040a) (w 0x10c01384ab034a 0x9e010808300ce 0x65c00b810d0f79 0x27425540438c9e)) (q (w 0xd402180d31b9e 0x40108231004e 0x3046e780d28087 0xfc0678d3f0016) (w 0xec11880430956 0x10e01385390042 0xe6442f874b1089 0x5c3de828f0066)))) (q (q (q (w 0xd643bd87ad0c8e 0x193c01a8b91049a 0x191c0008ad70e42 0x5e01380430042) (w 0x34fc10e80c10215 0x1ea40568a63009a 0xfc06786970d8a 0x9c29c80170956)) (q (w 0x8401d86470f5a 0x8620787a8802f 0x5e000864d002d 0x8146694027816e) (w 0x23419f8139056e 0x2b12019c241001a 0xcc16480cb1e6a 0x193c05c86490e86))) (q (q (w 0x1ecc0008027001a 0x9ca006c0170482 0x112c068821d1586 0x52c0ee80830436) (w 0x2da43e4864f0266 0x3340058a791c06 0x404186190f5a 0x280c4144033802e)) (q (w 0x4e467680e48087 0x34fa033c0170002 0x1ecc62b8275043a 0x1f2402186970d8a) (w 0x90403383590ef6 0xcc29c8027001a 0x43278017019a 0x9e065815e801b))))) (q (q (q (q (w 0x193400b8067001a 0x1934000400d8002 0x2b2c1b687ee802f 0x1840374033958a) (w 0x10e00680010766 0x3400081b30341 0x22540c0885e80c3 0x192439887431676)) (q (w 0xb0c3d980d900de 0x63c119406782a6 0x1e9c03380fd03ae 0x6940a9864d0956) (w 0x184096852d0a76 0x20c00680010366 0x10e000864f0086 0x1e22030c7dd0015))) (q (q (w 0x2b5c34481130022 0x30405a82b08023 0x4c43f4067801a 0x1e9c16d86448027) (w 0x22406782b08113 0x65c033806d0026 0x10c00687bd0182 0x10c29c800d0362)) (q (w 0x26d2009c0010c9e 0x1a2444b82050526 0x264c16b406795ae 0x11406484e5062a) (w 0x3405787bd0016 0x19a036c14b0f82 0x32aa044c0130566 0x3840a4800b0056)))) (q (q (q (w 0x474006810300e6 0x1e9c06880c9019e 0x4c04487a90242 0xbdc01d80668057) (w 0x2bc2d7825300da 0x37c32487430026 0x18d2033c00d0056 0x2b5c3448113009a)) (q (w 0x2264ee880a80db 0x2152046c7dd00d9 0xb2421e803309e6 0x29c06487a71b36) (w 0x1c84009808d04a6 0x37c324874315ae 0xac10e808900ce 0x932019c00d0086))) (q (q (w 0x191c01a82cb0ec6 0x19c04480330076 0x1d0c3b8802b043a 0x10c00086490232) (w 0x364591805e8057 0x10c29c800d0056 0x5c000864f0026 0x33403082908003)) (q (w 0x4e00680010172 0x4c0728e030c69 0x3405c80cd00c2 0x112c73540018002) (w 0xd6c6be8582801b 0xcdc6e783cf0aa6 0x367c500401382d6 0x1b7c3ab8e7d040a)))))))) (q (q (q (q (q (q (q (w 0x5e34b86490012 0x2400b854d1499 0x245a004c52d032e 0x1f844af882309b6) (w 0x7e452640179056 0xae0418333197a 0xce056828f02dd 0x2072021cdf10331)) (q (w 0x13cc3f0405f8dc6 0x186413881d1042 0x18d2033c5e3047d 0xcc00b407180e2) (w 0x13444e040178f66 0x342c40089dd0fbe 0x1ecc31888228067 0x2362688ac48113))) (q (q (w 0x1e9c01b80979002 0x8fc06780b50766 0x475b87b30026 0x208201bc0830a7a) (w 0x1e9c04b89d5011a 0x2be2aa8280813b 0x14f400080b5047e 0xd043c440d38106)) (q (w 0x1eb44df80e7057e 0x2143d3845f08ce 0x42aa823f019e 0x20c01b853d032e) (w 0x246c5c840e181a6 0x1c8406980e10f66 0x20c01b8ad70d12 0x1e9c0468504806f)))) (q (q (q (w 0x4c11f80b5019e 0x191c041853d0002 0x37ec0a586088027 0x2b4531804d051e) (w 0x1b1401a8b910bc2 0x4c56b86970e42 0x401b86470f5a 0x19a009c0830a7a)) (q (w 0x4c041853d016a 0x15c41140378002 0x1e2405685ff0fc2 0x11ec6f840578f66) (w 0x1a0c342835712fa 0x2082033c6d3015a 0x26ac033882b0112 0x326404f40678f66))) (q (q (w 0x33c32789ab00ce 0x1844015823f0f66 0x4c041853d0002 0x22c01c402b806e) (w 0x33c04289ab08be 0x43278555047e 0xdc00980830a7a 0x275402f40678056)) (q (w 0x342c65084b28113 0x193c2f085fb0112 0xdc01580670f66 0x4c22980130106) (w 0x1ecc04180088027 0x2d461b84270f7a 0x40098265047e 0x110c12d8cde8013))))) (q (q (q (q (w 0x1b4c34086d50e56 0x208c16d89ac8057 0x254201bc82112be 0xac341886705b6) (w 0x342c623402b8da6 0x1ecc2fc80370056 0x30dc1eb87a71356 0x176c11f81a5016a)) (q (w 0x4c06080090c9e 0x35f46b140098002 0xae5398dd10b12 0x1a24089804d0051) (w 0xac11f402995ae 0x39a015c001016a 0x162419c81950052 0xa6041819702d6))) (q (q (w 0x39c34b805100c1 0x153432884930f4a 0x109c042845f08ca 0xac014823f034a) (w 0x240008083032e 0xfc07940298026 0x1a5c36f8ad70d12 0x1fcc073402b8052)) (q (w 0x20c0cb80290056 0x175c07d40098012 0xa62f18dd10b12 0x1ecc63382151005) (w 0xfc05a823f0052 0x400980090c9e 0x175c14b80fa8053 0x240d285e30b12)))) (q (q (q (w 0x5141b0402b8002 0x111453f8907094a 0x1fc1eb8a7d08be 0xac76380eb010a) (w 0x4c004864f01ba 0x12aa004c2810052 0x41328029834a 0x1eec6da87b48057)) (q (w 0x33c69f852d0ea2 0x19243ab803b032e 0xd401580830182 0x114c00980090956) (w 0xccc27640098012 0xf42009c001186e 0x89409f85af150e 0x3a12015c1cb01fe))) (q (q (w 0x340f140378126 0x13444887ac801b 0xcc01b8161001a 0xac16180130f66) (w 0x16643e081a1034a 0x160a006c0090002 0x5ac58b85690306 0x5ac31a80250502)) (q (w 0x24000819d0342 0x277c66084648027 0x1a2406a8191172a 0x214232403795ae) (w 0xc44212846480a3 0x3ac0eb87270b7a 0x1b4543805114f2 0x694006812d0066)))))) (q (q (q (q (q (w 0x1fcc00982c30012 0x69400982c30066 0x4cc543803680cf 0x3441128205043a) (w 0x240d2806703b2 0x34009812d0a5a 0x1342b68020801b 0x4c006816b0c6a)) (q (w 0x2a006c0090002 0x2bc00540138b32 0x14f400080b5014e 0x3240094021801a) (w 0x134412a4013819e 0x20a441388210b4e 0x4c3d3809713aa 0x43e08eb70f66))) (q (q (w 0x84006853d0012 0x69447587a6806f 0x1342aa89b5040a 0x448d81130f66) (w 0x1a24010853d0012 0x3401b8ad70e42 0x15540d287de80cf 0x1ff45c887b309e6)) (q (w 0x1c8403388071002 0x14f4010803715ae 0x502006c001001a 0x2010c001186e) (w 0x5c01940138026 0xce16180178c9e 0x68401080130056 0x2400685990f82)))) (q (q (q (w 0x175c2b440138002 0x5ac010c635004a 0x2d4053819d0016 0xae0008009001a) (w 0x3ac0288a8700e1 0xde09681a509de 0x76416180170f81 0x4c0158037034a)) (q (w 0x11ea00bc009001a 0x2902021c0431356 0x10c07f87230586 0x814277864f01d6) (w 0x69401b87b3002e 0x2400680130056 0x3a4403a87f8802f 0x2f243b986df0d16))) (q (q (w 0x1ecc03980d1043a 0x85c3e0856d0292 0x5c0b58ec70c6a 0x4c015812d0a5a) (w 0x4004800d0432 0x42cc81a08027 0x5c019812a802f 0x16640d2800d0f82)) (q (w 0x40048a79186e 0x3fc25680ea806f 0xdc0fb81a50066 0x342cc87c1002e) (w 0x4c29e80010012 0x2405289b4801b 0x13cc3fa4017801a 0x236443f8867109a))))) (q (q (q (q (w 0x75402f403380c2 0x18d43d9804d0f82 0x324005816b0aaa 0x81406a8033019e) (w 0x14f4006802b002e 0x3600480010026 0x7c52180950375 0x12ac06781a514f2)) (q (w 0xa2009c00d0012 0x4009853d092a 0x360068453001a 0x15343d480510fe5) (w 0x247428a79084e 0x161a006c001001a 0x6943d3800d040a 0x4e0b5829a801b))) (q (q (w 0x5e0008009001a 0x155c15682cf018d 0x746558a430306 0x29e40b58635004a) (w 0x47425580cf034a 0x5e0048001002e 0x1c0b5802114f1 0xa4006401f8002)) (q (w 0x260048017003e 0x320c2ab855b0cc9 0x6cc01282871b1e 0x37c2d78db90506) (w 0x4cc742823d040a 0x1ef467f853d0106 0x3600080090902 0x240068cff01e1)))) (q (q (q (w 0x8bc2a8400d8002 0x33fc04180db0a7a 0x28da00bc0010012 0x3a140f58521031e) (w 0x240068cff002e 0x2467f80f10002 0x40442540098002 0x3615f8667137e)) (q (w 0x21244318c831a59 0x1c0c3b08d3d10f6 0x81456b8359057e 0x81415740178106) (w 0xfc05a823f0b8e 0x432680830a7a 0xc5400b401f8012 0x171c2a885590ab6))) (q (q (w 0x20c29e816b0c22 0x1ecc02b8096802f 0x8461b800c8043 0x8fc0d287a71356) (w 0x1934060801f002e 0x19346c780090002 0x194005400d8012 0x39343f140178896)) (q (w 0x1eca00fc0091356 0x6840d2812f013a 0x13441e140218002 0x2ea014c8010fbe) (w 0x1340998a8700a2 0xae56b86890226 0xac4be86751d85 0x8dc26a8b950f12))))))) (q (q (q (q (q (q (w 0x212a015c64d1356 0x26ac01c8667064e 0xa436987b30c9a 0x18456b86890e42) (w 0x840d081a50056 0x75c0dd40218012 0x9412f821b1486 0xa60b586351d0a)) (q (w 0xa401080910011 0x360008009001a 0x866418d6f19d5 0x1ea406183af0f11) (w 0xf5c09e8ab50c52 0x8fc0d2808500fe 0x15e432680310666 0x2412f800d0182))) (q (q (w 0x2d401040298002 0x65c125864d047e 0x3401480010012 0x8401f82ae8057) (w 0xac01280fb040a 0x5242a7825f0052 0x24326819701b6 0x86000800d0496)) (q (w 0x21c06881a505c1 0x42cc820d007a 0x30dc5f081a28053 0x1ea41b0826e8057) (w 0x134042807f156a 0x1934062844b002e 0xac00681a50286 0x47a00bc0010012)))) (q (q (q (w 0x31c1d784ff04b6 0x340c59a86290c56 0x13941e989af0a9a 0x11455281fb0f52) (w 0x5ec00585af014e 0x69409e802b002e 0x19342cc80290286 0x84000800d0012)) (q (w 0xf40b08634802f 0xb8406880870292 0xb6c05940298002 0x2c0fd87b70a32) (w 0x8140eb8c8302f6 0xac0ce801e8057 0x19340d287a70052 0x3400b80210012))) (q (q (w 0x363c00080210026 0x17a2009c0090c9a 0xc1a00bc16b1486 0x814161838f0dae) (w 0x68439e80ed03f6 0xfe402e864d039a 0xa1c1b1401f82c6 0x10fc0738697057a)) (q (w 0x863d9842119d6 0x842c4862f1745 0x1cc01f80d1032e 0x5c042805d0c9a) (w 0x4c0b1824b003e 0x8600680010012 0xcc4682835306c9 0x12c1d883130aee))))) (q (q (q (q (w 0x105425f84bb07e6 0x5ac00b802101d6 0x1934042801f000a 0x4c0a385bb02c6) (w 0x4006824b0012 0x120c039808e800b 0x17430680050956 0x24006864d0026)) (q (w 0x2292002c0090c96 0x8ec00580251ae2 0xa0c1518201007a 0x40028cff0012) (w 0x406d8692800b 0x2600280cd0172 0x3664185271bed 0x2d3c0068b691151))) (q (q (w 0x1ecc676811d1402 0x14b40cb80cb016e 0x125470180fb040a 0x187413283590daa) (w 0x92c05c80cd0016 0x141208001031a 0x40048242801b 0xafa009c0050482)) (q (w 0x35fc6a380310752 0x193405b89ab0012 0x380c000800d0196 0x290c00280cd047e) (w 0x8fc69f8e0301f6 0x2dc06682410182 0x33434980050026 0x2600280010172)))) (q (q (q (w 0x1aa006c2c31665 0x26ac2ed80391a8e 0x2e400540178c9e 0x2dc06580cd002e) (w 0x24009864b01ae 0x1412080010f66 0x33fc00980f0800b 0x56a000c001000a)) (q (w 0x6a2002c1c118ba 0x1e22004c1c518ba 0x4e107881f1ada 0x1ff200bc06310e5) (w 0xa24139401f9dce 0x3ab46fd40218442 0x5fc0cd80ee804b 0x26f2014c95b0d5e))) (q (q (w 0x2604474828b000a 0xd1c0544005841e 0x19244a381ee8057 0xce352815a8063) (w 0xde5e78c610a11 0xdc01cc1310f81 0x13400889fb179a 0x43c480a30092)) (q (w 0x4c4325884c806f 0x44024840d006e 0x1ecc00087890146 0x1ea429d8789015a) (w 0xb5400440378f5a 0x26040c98013022e 0xd6436a858510ea 0xdf461e8ea88013)))))) (q (q (q (q (q (w 0x21422f8bcf0916 0x55c51588770016 0x83c019401393f6 0x23f42788e5d05b2) (w 0x19244a385850026 0x44c02687890146 0x325434486d30f66 0x306a009c00102aa)) (q (w 0x841e4820f022e 0x240aa80131a6e 0x4408980a3009e 0x3254344853b0f12) (w 0x19244a383590daa 0x401b81190cc6 0x55401080048013 0x161400488051012))) (q (q (w 0x19244a383590daa 0x401b81190cc6 0x158c05440098f5a 0x1eec77488b50f82) (w 0x19243a1864b02aa 0x157c05440118002 0x5543dd8ee9116a 0x27dc01585448027)) (q (w 0x5543248743002a 0x19243a180110026 0x44c0278789081a 0x243dc8ad70d12) (w 0x89c2f340118002 0x1abc01485fb181a 0xd1c08c87711802 0x1d0c7748155116a)))) (q (q (q (w 0xfc36340138c92 0xf4c1f780450722 0x2ddc00c82768043 0x300433180290026) (w 0x22d41a381190ee2 0x19243a18ee902aa 0xe8c01083ce8027 0x192c06a401987a2)) (q (w 0x1ff41db859303ce 0x16fc009804d0032 0xc54324899b0eae 0x20140aa8807116a) (w 0xedc1e9801e8027 0x1c6c517895b06ce 0xc540098809041e 0x201c4cd8155116a))) (q (q (w 0xd643b08011100a 0x400486490eae 0x1b4c0fa40098f5a 0x9da008c6970d16) (w 0x23a43de401383d2 0x7e36280128033 0x466d80490f51 0x13400480110043)) (q (w 0x6242e240098092 0x1ea2008ccbd17e6 0xfc3f040098012 0x1cd41fa84db0053) (w 0x2600487ac8057 0xf744dc8ccb1411 0x52c66d818a8067 0x18a01bc0010506))))) (q (q (q (q (w 0xd642bf89810ec2 0xa545958304807b 0x1cac03482070416 0x1d1c19140438daa) (w 0x22d46cb8549068e 0x44c297805503d2 0x1d0456b86890416 0x1d244e440458232)) (q (w 0xa1c1ce868f0506 0x225c58082d905aa 0x12e08c87410c2a 0x14603c807b168d) (w 0x34ec143863b1665 0x15240a581e50506 0x1854301868f0e92 0x82c10381190e82))) (q (q (w 0xbc11a40578096 0x14ec4fd80b080bf 0x21b4372886280c3 0x2a2c0d287a680cb) (w 0x1943d940678002 0x13402781a300be 0x19341d9853f0092 0x1a5c36f80670002)) (q (w 0x4030864b005a 0x17e0048021005a 0x260410780630f75 0xd643b086150afe) (w 0x192c29f87bd0002 0x324005406180be 0x26f40cb81750f4e 0xa1c16182830296)))) (q (q (q (w 0x42bf89811516 0xc642d483fc80cb 0x11445b88b51a76 0x12c02b81e903ce) (w 0x19443d8875002a 0x4024804f00aa 0x1b7c01686150766 0x18432586970d62)) (q (w 0x2602f80090042 0x1e2200ac3891ccd 0xe43e08d0700a2 0x24000804900aa) (w 0x21c448c88668013 0x2600487a88043 0xb642083251099 0x2d6c5ae839b0961))) (q (q (w 0x279201cc31d165e 0x432387ad015a 0xd400440458012 0x52c6ef86508097) (w 0x21b4699820f03e2 0x4a434b86b10906 0x24022864d00a3 0xf0400440578002)) (q (w 0x14b410e8bc880bf 0x52c0718633050a 0x218c433820f03e2 0x4643b886970d62) (w 0x197421784b080c3 0x2cfc1a2831d0072 0x2b5c390870319c6 0x24545ae40398802))))))))) (q (q (q (q (q (q (q (w 0xe9432e84cd062e 0x340401c80ab096e 0x14fc030840104d2 0x1c8438987030d12) (w 0x15c02f864715ae 0x114000804b00a2 0xb201cc7b10012 0x15c01c805b021e)) (q (w 0x2432380010096 0xb600484530a7e 0x32aa01cc4ab0011 0xde3de80370552) (w 0xdc3dc83970f81 0x12c32386970d62 0x1ec40048045005a 0x14a016c00908a6))) (q (q (w 0x1c8453184b7009a 0x100459f831515ae 0x191c3d680ad0f6a 0xde004802d0096) (w 0xdc0a781a50071 0x1ea4004803b005a 0x3a1c1fa8ce08013 0x2b5c0e4891d1302)) (q (w 0x2dc065802d9356 0x1f0a01bc0090002 0x2a0c14687d91516 0x260416d87e88073) (w 0x1ecc4d581c9158a 0x2dc065803710ee 0xde000800901ca 0x24022c0cb1a8d)))) (q (q (q (w 0x286c5714037806e 0x3a2c46487c08097 0x2dc065864b1356 0x2cca01bc009006e) (w 0x193401b40519d16 0xc650d803080a7 0x1e9a02bc0e50011 0x32c0af8a1b0b0e)) (q (w 0x2401b80010c9e 0xbe416d86aa80bf 0x18634b86df00a2 0x196323835f0f69) (w 0x18664a80610e42 0x2fc13d849b0101 0x1940284067818e 0x32543908067050e))) (q (q (w 0x2da400e802300c2 0x32c000805300ae 0x2402f8139016e 0x16c0894009806e) (w 0x76004806f0002 0x1a040dc402394a2 0x23a429186d500b6 0x10a01bc3af041e)) (q (w 0x20a460785230d02 0x34dc43688490fb2 0xde1d787b3006e 0x93c4d3817d12ed) (w 0x226434381970382 0x2402d88bb05ea 0x10e000820f0a7e 0x14e3e6828d1039))))) (q (q (q (q (w 0xdc029804309e9 0x14cc1d787a90002 0x185432584830012 0xde24180368087) (w 0xc3c0a4857515d9 0x14dc0ff8ad90c1e 0x19e400787cc80a7 0x13c02d86df0d16)) (q (w 0xfe422a89570e2a 0x1f246c0803700a6 0x1ea400084830086 0x2429983af0f66) (w 0x26844598000801f 0x32ac32787a90002 0x14cc1d7800f0c9a 0x37d4179400f8012))) (q (q (w 0x1ec400084fd0f5a 0x81c001400f801e 0x3c3d440379602 0x3d2007ccab1d3a) (w 0x10e0048537030a 0x3d2027c21f08c9 0x15fc00040538012 0x1064027824880af)) (q (w 0x20243258c59101a 0x200c021800900ae 0x2024325880c809f 0x1bc238879109d2) (w 0x1ffa02bc0010012 0x200c3e28057009e 0x13c14380f4809f 0x3c00484830046)))) (q (q (q (w 0x14c1438018809f 0x400e86810daa 0x13c00cc64f0f52 0xa007ccab001e) (w 0x22ca027c86f05b2 0x43d687b109c6 0x1f4202bc7a91956 0x49401a87d708a2)) (q (w 0x1bc00080230c8e 0x1ea400780570012 0x8e0048532801f 0xb202bc0b7001d) (w 0x3c02b80cb04ce 0x264135402d8002 0x1ee40aa827704e6 0x230414c886f040e))) (q (q (w 0xec0048001051a 0x13a02fc6970d8a 0x1f4c4118cd5051a 0xb2027c0090002) (w 0x55400140618c96 0xe59987d505b2 0xec4c7405f80be 0x2dc3db83590e56)) (q (w 0x110a01dc00f00c2 0x2ccc02786ff0c7a 0x1961ac872b0042 0x1f4c3e68ab103f9) (w 0x14fc01081c7132a 0x2c04032872b0416 0x42df83591666 0x360413380570f5a)))))) (q (q (q (q (q (w 0x1843e4803b0f66 0xee3268021805a 0x24000804700b1 0x15c01d80210c9e) (w 0x264202cc00f004e 0x2030ce871512 0x19601d87c9054e 0x140c3d380f700c1)) (q (w 0x1c843de88930196 0x1941ac8ad70daa 0x15c0008059001e 0x84327803b0f92) (w 0x10cc4a8885c8043 0x2a6c16d84670dae 0x87c4d587a708c6 0x446781af0196))) (q (q (w 0xee05b800901b2 0xb6c21988d310b9 0x32c14389ab0f4e 0x2dc01d8d8104fe) (w 0x2406c80430c96 0x33ec31684628077 0x2c598821f026e 0x2e4078827f019a)) (q (w 0x3872021c00901b2 0x41c14380b9019a 0x2411c85390f4e 0xec02b80cb0086) (w 0x99c010802d001e 0x9fc14382a6805b 0x84004800101b2 0xb6327802c8043)))) (q (q (q (w 0x3c01680270041 0x8629b8156801f 0x1e22016c20f0079 0xecc03787ad09c6) (w 0xee3d4800f0012 0x21c2428b231925 0x241d9806f0002 0x2f7c02e8962807b)) (q (w 0x1c19b8d3f1146 0x2d41044007807a 0x146a01ec009005e 0x434b8b01003e) (w 0xee655803a803f 0x52c2f986271a11 0x83c3608953043a 0x10e00485370002))) (q (q (w 0x32744368b1b10c5 0x10e050804280af 0x2c6c2d6828b0af5 0x1f440c9857f1302) (w 0x8402b80430fa6 0x1ecc325853f0002 0x2dc02b40218012 0x10e000828d0afe)) (q (w 0x10c3ec802d0fad 0x193430a853f0042 0x1eb4000819f0c96 0x3c1d9806f0076) (w 0x32c02840218012 0x241d9806f0f92 0x86007803b0042 0x1b5432580cb0071))))) (q (q (q (q (w 0x1eb4000803b06b2 0x3c00483b300de 0x46638036805b 0x17c02740378012) (w 0xb43e482a70c9e 0x241d9806f0042 0x9aa01cc00f0002 0x11d4361817100fa)) (q (w 0x1ecc00180090142 0x2c04103820b0072 0xb43e480371666 0x2400783b300de) (w 0x1bc3d680210002 0x9c004800f0766 0x29c04340038076 0x2429b82230b66))) (q (q (w 0x243b38002801f 0x3bfc75881da8043 0x45418a8b18ca 0x9c545886c804f) (w 0x1a0433e86d50e56 0x1e9c00086d30d06 0x364c511802a804f 0x9c4118829103a)) (q (w 0x1ecc00087a9007e 0x1fca010c6510042 0x863d48021007a 0x9e05688b31099) (w 0xd8c18a871508ad 0x2b4147846f13de 0x14dc3258001004e 0x34cc28d40278012)))) (q (q (q (w 0x1ea400080ad004e 0x1eb4010800f0f66 0x243c41d8d32801f 0x5142c085dd040a) (w 0x1e9c2fa84a10c26 0xfc0cb80c115fa 0x19dc1ea8467092e 0x2c22f832f1206)) (q (w 0xc00484190a2e 0x9e00080a70c96 0x2074412895f0421 0x9c3d9809b1046) (w 0x84325800f0012 0x3042fa400f8f52 0x173c20a8bfd0b3e 0x2d40058ad113ea))) (q (q (w 0x840078385005e 0x1f1c001400f8012 0x86328800901b2 0x524006c00d02d1) (w 0x3d455d82870542 0x3c05a80a70016 0x442007c0030012 0x251c144800504e2)) (q (w 0x19242bf86890daa 0x42c28c9506b2 0x163d487ad0f7a 0x9e41180411041) (w 0xae438832710cd 0x192c002c0210009 0x2104485884c8043 0x1ecc05688b31086))))))) (q (q (q (q (q (w 0x8400780010046 0xb6206881c8047 0x1a011c0010046 0x8c0088bcd002a) (w 0x24000853703fe 0x2112003c005001e 0x9ac4804011881a 0x82c008801582aa)) (q (w 0x2ccc33180a3040e 0xa3c08c878911b2 0x26c00480010056 0x1c0078001005a) (w 0x14a40f940078042 0x391c0748197009a 0x7c0bb890307d2 0x19240158947051e))) (q (q (w 0x4600480030002 0x4441183271041 0x1c0108005001e 0x1ecc4ea8026800f) (w 0x1ea4010800f000e 0x1dc2da81e0800f 0xa94150814903a6 0x1a0436a8053050e)) (q (w 0x140048003003a 0x1934002c7a9000e 0x40f687bc800f 0x1eb400280070c9e) (w 0x1c00c8004800f 0x29c2003cd8f000b 0x1dc078827f1b4e 0xc00480d9036e)))) (q (q (q (w 0x463268006801f 0x1ee200cc0350009 0x9200fc009008e 0x7c0aa81190cc6) (w 0x191c3d680010032 0x14255800f000e 0x21b2002c7a90022 0x211a003c8170326)) (q (w 0xcc4c0876100c6 0x1ef410783590afe 0x14fc30a8003035a 0xb9c3d9400f8002) (w 0x14000800f0023 0x14fc0028001000e 0x48c3c440078c96 0x251c02a801702aa))) (q (q (w 0x12414582890ec2 0x15fc4c083590c92 0x18543de8001041e 0x1eb43258005000e) (w 0x103400d40078f52 0x24539803f08ce 0xdec24b400f8002 0xc004800f186a)) (q (w 0x3e3d680010022 0x5e089805b0771 0x21ac42e81a71085 0x464a8689002e) (w 0x1124002800f0012 0x119c6ba87b6802f 0x440078017186a 0xa2007c7ad0002))))) (q (q (q (q (w 0x2754411895f132e 0x14e4004827d0f66 0x46003800f000a 0x5e4ea802b0f65) (w 0x2009c0130a35 0x563318009002a 0x28c00a838b10d1 0x337c103820b0026)) (q (w 0x1ecc00b828f11b2 0x198c1ac86d513aa 0x3c00080110232 0x1e3d487ad000e) (w 0x1c007cca90039 0xe52003c7a90002 0x463378b2b1a52 0x12a003cd8f000d))) (q (q (w 0x193400340138c9e 0x1c0008013002b 0x14ac1c987048027 0x169c0a683d30cde) (w 0x1eec3e08dfb145e 0x1ef42758a1b1d5a 0xd6408c87610cc6 0x24327811d002a)) (q (w 0x1400080070006 0x4e00986470f5a 0x1574484801111e9 0x3234326880d1a16) (w 0xd644a287530ec2 0x20243ed820f172a 0x43278013100e 0x1600380050012)))) (q (q (q (w 0x2007c001001e 0x193c0db81970062 0x402d800f0956 0x1c002800900de) (w 0xb6c4c040058f52 0x32c74540078f4e 0x41ac86d505f2 0x40658006801f)) (q (w 0x1402287bd000a 0x114002800f0c96 0x3a2c47a4007800a 0x193406587c1051e) (w 0x1c00087ad1436 0x6003864f000a 0x118c11c800d0a71 0x2da408d8d47017a))) (q (w 0x524109821f02da 0x33414382a50016 0x369c05c80b70196 0x406c80f104fe) (w 0x18009000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h8 h55 h59 h61 h72 h75 h77 h95 h96 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u32 := (R (R (R Z3903 u8 8) u72 72) u96 96)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3971,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1180 u95 95) u119 119),Z2076,(R u62 Z2971 62)⟩,⟨⟨(R u65 Z440 65),Z4162,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1391 u75 75) u123 123),Z2242,Z3460⟩,⟨(R u77 Z701 77),(R u32 Z1623 32),(R u63 Z2394 63),Z3684⟩,⟨(R u18 Z985 18),Z1886,(R Z2697 u114 114),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1239,(R Z2112 u97 97),(R (R Z3093 u59 59) u64 64)⟩,⟨Z522,Z1423,Z2269,Z3517⟩,⟨(R u32 Z780 32),Z1766,(R u128 Z2475 128),Z3739⟩,⟨Z1038,(R u34 Z1922 34),(R Z2751 u125 125),Z3885⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1282 u81 81),(R u98 Z2152 98),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R Z613 u75 75),(R (R Z1495 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3575⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1799,Z2598,Z3787⟩,⟨(R u18 Z1081 18),Z1985,Z2872,(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨⟨Z340,Z4128,Z340,Z340⟩,(R u82 Z1325 82),(R (R Z2220 u75 75) u123 123),Z3328⟩,⟨(R u77 Z659 77),(R (R Z1552 u96 96) u126 126),Z2356,Z3620⟩,⟨Z950,(R u98 Z1840 98),Z2654,Z3826⟩,⟨Z1126,Z2028,Z2922,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3977,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1186,(R Z2086 u33 33),(R Z2989 u50 50)⟩,⟨(R Z483 u2 2),(R u32 Z1395 32),Z2250,Z3465⟩,⟨(R u77 Z707 77),(R (R u32 Z1631 32) u64 64),(R u63 Z2401 63),Z3697⟩,⟨(R u82 Z1000 82),Z1894,Z2710,Z3866⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4046,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1254,Z2117,(R u128 Z3109 128)⟩,⟨Z529,Z1430,Z2277,Z3536⟩,⟨(R u32 Z787 32),Z1778,(R u128 Z2481 128),Z3756⟩,⟨(R Z1048 u17 17),(R u98 Z1942 98),(R u62 Z2761 62),(R (R Z3897 u8 8) u72 72)⟩⟩,⟨⟨⟨Z293,Z4110,Z293,Z293⟩,(R u18 Z1290 18),Z2170,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u77 Z645 77),(R u32 Z1503 32),(R u62 Z2332 62),Z3587⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1810 34),(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨(R u18 Z1088 18),(R (R Z2005 u111 111) u119 119),(R (R Z2881 u55 55) u64 64),Z3923⟩⟩,⟨⟨⟨Z344,Z4135,Z344,Z344⟩,Z1337,Z2224,Z3339⟩,⟨(R u77 Z665 77),(R u63 (R u32 Z1563 32) 63),Z2364,Z3637⟩,⟨Z961,Z1854,Z2665,Z3830⟩,⟨Z1135,Z2040,(R (R Z2935 u59 59) u61 61),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4018,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1197 32),Z2093,(R (R Z3016 u114 114) u126 126)⟩,⟨Z498,Z1403,Z2255,Z3489⟩,⟨(R Z747 u13 13),(R u98 Z1739 98),Z2448,Z3719⟩,⟨(R u82 Z1010 82),(R Z1903 u97 97),(R (R Z2724 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨Z194,Z4055,Z194,Z194⟩,Z1262,(R u34 Z2131 34),(R u128 Z3115 128)⟩,⟨Z536,Z1447,(R Z2298 u13 13),Z3543⟩,⟨(R u32 Z796 32),Z1782,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3762⟩,⟨Z1063,Z1955,(R Z2776 u50 50),(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨Z315,Z4115,Z315,Z315⟩,(R u18 Z1302 18),Z2185,(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨(R u77 Z650 77),(R u62 Z1510 62),(R u62 Z2339 62),Z3596⟩,⟨Z926,(R u98 Z1826 98),(R (R Z2642 u119 119) u123 123),Z3801⟩,⟨(R u82 Z1107 82),(R (R Z2010 u111 111) u119 119),(R u128 Z2900 128),Z3930⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4139,(R Z348 u72 72),(R Z348 u72 72)⟩,Z1349,Z2230,Z3412⟩,⟨(R u77 Z669 77),(R u63 Z1571 63),(R Z2378 u126 126),Z3644⟩,⟨(R Z966 u81 81),Z1868,Z2678,Z3837⟩,⟨(R Z1154 u55 55),(R Z2060 u72 72),(R (R Z2959 u123 123) u125 125),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1215,Z2102,Z3086⟩,⟨Z515,(R u32 Z1411 32),Z2259,Z3496⟩,⟨(R u77 Z752 77),Z1754,(R Z2459 u64 64),Z3732⟩,⟨Z1025,(R u34 Z1911 34),(R (R Z2747 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4061,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1273,(R u34 Z2137 34),(R u62 Z3194 62)⟩,⟨Z590,(R (R Z1471 u13 13) u61 61),Z2307,Z3560⟩,⟨Z810,Z1792,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3773⟩,⟨(R Z1070 u81 81),(R Z1979 u55 55),Z2795,(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨Z319,Z4121,Z319,Z319⟩,(R u82 Z1316 82),(R Z2196 u59 59),Z3321⟩,⟨(R u77 Z654 77),(R u62 (R u32 Z1515 32) 62),Z2344,Z3616⟩,⟨(R Z938 u17 17),(R u98 Z1836 98),(R (R Z2646 u119 119) u123 123),Z3808⟩,⟨(R u82 Z1115 82),Z2016,Z2904,Z3936⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4156,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1367 u59 59),Z2236,Z3439⟩,⟨(R Z692 u13 13),(R u32 Z1608 32),(R u63 Z2385 63),Z3668⟩,⟨(R u18 Z972 18),(R Z1877 u33 33),Z2682,Z3854⟩,⟨Z1167,Z2064,Z2965,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3972,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1181 u95 95) u119 119),Z2077,(R u62 Z2972 62)⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4163,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2243,Z3462⟩,⟨(R u77 Z703 77),(R (R u32 Z1628 32) u64 64),(R u63 Z2396 63),Z3686⟩,⟨(R u82 Z997 82),Z1887,(R Z2699 u114 114),Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1247,(R Z2114 u97 97),(R (R Z3094 u59 59) u64 64)⟩,⟨Z524,Z1424,Z2270,Z3521⟩,⟨Z781,(R Z1768 u33 33),(R u128 Z2477 128),Z3741⟩,⟨Z1039,(R u98 Z1932 98),(R (R Z2752 u119 119) u125 125),Z3886⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4105,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R Z1285 u81 81),(R u98 Z2154 98),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R Z614 u75 75),Z1500,Z2329,Z3578⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨(R u18 Z1082 18),Z1988,Z2875,Z3918⟩⟩,⟨⟨⟨Z341,Z4129,Z341,Z341⟩,(R u82 Z1328 82),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3333⟩,⟨(R u77 Z660 77),(R u63 (R u32 Z1557 32) 63),Z2357,Z3632⟩,⟨Z951,(R u98 Z1841 98),Z2655,Z3827⟩,⟨Z1129,(R Z2033 u8 8),Z2932,Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3978,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u32 Z1187 32),(R Z2088 u33 33),Z2994⟩,⟨(R Z484 u2 2),(R u32 Z1399 32),Z2252,Z3467⟩,⟨Z723,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2402 63),Z3704⟩,⟨(R u82 Z1007 82),Z1898,Z2719,Z3868⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,(R Z1256 u17 17),(R u34 Z2119 34),(R u128 Z3110 128)⟩,⟨Z530,Z1436,Z2278,Z3538⟩,⟨(R u32 Z789 32),Z1779,(R Z2483 u111 111),Z3758⟩,⟨Z1051,(R u98 Z1943 98),(R u62 Z2762 62),(R (R Z3900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4111,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,(R u18 Z1293 18),Z2172,(R u128 (R u127 Z3295 127) 128)⟩,⟨(R u77 Z646 77),(R u62 (R u32 Z1504 32) 62),Z2333,Z3589⟩,⟨Z917,(R u34 Z1811 34),Z2630,Z3795⟩,⟨(R u18 Z1089 18),(R Z2006 u111 111),(R (R Z2883 u55 55) u64 64),Z3924⟩⟩,⟨⟨⟨Z345,Z4136,Z345,Z345⟩,Z1341,Z2226,Z3341⟩,⟨(R u77 Z666 77),(R u63 Z1566 63),Z2368,Z3639⟩,⟨Z962,Z1860,(R Z2670 u50 50),Z3831⟩,⟨Z1141,Z2042,(R (R Z2938 u59 59) u61 61),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4022,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1200 32),Z2094,(R (R Z3017 u114 114) u126 126)⟩,⟨Z501,Z1404,Z2256,Z3491⟩,⟨(R Z748 u13 13),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2450,Z3722⟩,⟨(R u82 Z1011 82),Z1905,(R (R Z2726 u55 55) u61 61),Z3876⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4056,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1265,(R u34 Z2132 34),(R u128 Z3116 128)⟩,⟨Z565,Z1452,(R (R Z2299 u13 13) u61 61),Z3546⟩,⟨(R Z799 u8 8),Z1789,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3763⟩,⟨Z1064,Z1958,Z2782,(R (R Z3907 u8 8) u72 72)⟩⟩,⟨⟨⟨Z316,Z4118,Z316,Z316⟩,(R u18 Z1303 18),(R Z2191 u59 59),Z3317⟩,⟨(R u77 Z651 77),(R u32 Z1512 32),(R u62 Z2341 62),Z3613⟩,⟨Z934,(R u98 Z1827 98),(R Z2643 u119 119),Z3803⟩,⟨(R u82 Z1108 82),Z2011,Z2901,Z3931⟩⟩,⟨⟨⟨Z406,Z4153,Z406,Z406⟩,(R Z1363 u59 59),Z2231,Z3417⟩,⟨(R u77 Z670 77),(R u63 Z1572 63),(R Z2379 u126 126),Z3651⟩,⟨(R Z967 u81 81),Z1872,Z2679,Z3841⟩,⟨(R Z1155 u55 55),(R Z2061 u72 72),(R (R Z2960 u123 123) u125 125),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1234 u72 72) u96 96),Z2103,Z3087⟩,⟨Z517,(R u32 Z1412 32),Z2262,Z3498⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1763,(R Z2460 u64 64),Z3733⟩,⟨Z1027,(R u34 Z1916 34),(R (R Z2748 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4062,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,Z1274,(R u98 Z2145 98),(R u62 Z3195 62)⟩,⟨Z607,(R (R Z1473 u13 13) u61 61),(R u77 Z2309 77),Z3561⟩,⟨Z816,(R Z1794 u97 97),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3774⟩,⟨(R Z1074 u81 81),(R Z1982 u55 55),(R (R Z2801 u114 114) u126 126),(R (R Z3913 u8 8) u72 72)⟩⟩,⟨⟨⟨Z320,Z4122,Z320,Z320⟩,(R u82 Z1319 82),Z2198,Z3324⟩,⟨(R u77 Z656 77),(R u62 (R u32 Z1516 32) 62),(R u62 Z2345 62),Z3617⟩,⟨(R Z940 u17 17),(R u98 Z1837 98),Z2647,Z3813⟩,⟨(R u82 Z1119 82),Z2017,(R u128 Z2905 128),Z3937⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4158,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1388 u75 75) u95 95),Z2239,Z3451⟩,⟨(R Z694 u13 13),(R u32 Z1617 32),(R u63 Z2388 63),Z3670⟩,⟨(R u18 Z981 18),Z1880,(R Z2694 u114 114),Z3858⟩,⟨(R Z1176 u95 95),Z2065,(R u62 Z2966 62),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3975,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1182,Z2080,(R u62 Z2977 62)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4165,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2247,Z3463⟩,⟨(R u77 Z704 77),(R (R u32 Z1629 32) u64 64),(R u63 Z2398 63),Z3691⟩,⟨(R u82 Z998 82),Z1892,Z2700,Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1248,(R Z2115 u97 97),(R (R Z3096 u59 59) u64 64)⟩,⟨Z525,Z1428,Z2275,Z3524⟩,⟨(R u32 Z783 32),(R Z1769 u33 33),(R u128 Z2478 128),Z3745⟩,⟨(R Z1044 u17 17),(R u98 Z1936 98),Z2753,(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4108,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R Z1286 u81 81),(R u98 Z2157 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R Z615 u75 75),(R u32 Z1501 32),Z2330,Z3579⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨(R u18 Z1083 18),Z1991,Z2878,Z3919⟩⟩,⟨⟨⟨Z342,Z4130,Z342,Z342⟩,(R u82 Z1329 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3335⟩,⟨(R u77 Z663 77),(R u63 (R u32 Z1560 32) 63),Z2359,Z3633⟩,⟨Z952,Z1850,Z2656,Z3828⟩,⟨Z1130,(R Z2034 u8 8),(R (R Z2933 u59 59) u61 61),Z3949⟩⟩⟩,⟨⟨⟨⟨Z88,Z3979,Z88,Z88⟩,Z1189,(R Z2089 u33 33),Z2995⟩,⟨Z486,(R u32 Z1400 32),Z2253,Z3471⟩,⟨Z724,(R u98 Z1735 98),Z2435,Z3706⟩,⟨(R u82 Z1008 82),(R Z1900 u97 97),(R (R Z2721 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨Z176,Z4053,Z176,Z176⟩,(R Z1259 u17 17),(R u34 Z2122 34),Z3113⟩,⟨Z531,(R Z1442 u96 96),Z2281,Z3539⟩,⟨Z790,Z1780,Z2488,Z3759⟩,⟨Z1053,(R u98 Z1948 98),(R u62 Z2767 62),(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,Z4112,Z300,Z300⟩,(R u18 Z1297 18),Z2174,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u77 Z647 77),(R u62 Z1507 62),(R u62 Z2335 62),Z3591⟩,⟨Z922,(R u34 Z1813 34),Z2636,Z3799⟩,⟨(R u18 Z1094 18),(R (R Z2008 u111 111) u119 119),(R (R Z2884 u55 55) u64 64),Z3928⟩⟩,⟨⟨⟨Z346,Z4137,Z346,Z346⟩,Z1343,Z2228,Z3384⟩,⟨(R u77 Z667 77),(R u63 Z1568 63),Z2370,Z3641⟩,⟨Z963,Z1866,(R Z2671 u50 50),Z3833⟩,⟨(R Z1151 u55 55),Z2043,Z2946,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4024,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1205 u8 8),Z2096,Z3071⟩,⟨(R Z510 u66 66),(R u32 Z1406 32),Z2257,Z3493⟩,⟨Z749,Z1746,(R Z2456 u64 64),Z3724⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),Z2736,Z3877⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4059,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1268,(R u34 Z2134 34),Z3117⟩,⟨Z575,(R Z1469 u61 61),(R (R Z2300 u13 13) u61 61),Z3553⟩,⟨Z804,Z1790,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3764⟩,⟨Z1065,Z1962,Z2783,(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨Z317,Z4119,Z317,Z317⟩,(R u18 Z1305 18),(R Z2193 u59 59),Z3318⟩,⟨(R u77 Z652 77),(R u62 (R u32 Z1513 32) 62),Z2342,Z3614⟩,⟨Z935,(R u98 Z1828 98),(R Z2644 u123 123),Z3805⟩,⟨(R u82 Z1109 82),Z2013,(R u128 Z2902 128),Z3934⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4154,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1364 u59 59),Z2233,Z3424⟩,⟨Z671,(R u63 Z1573 63),(R Z2380 u126 126),Z3661⟩,⟨Z970,(R Z1874 u33 33),Z2680,Z3848⟩,⟨Z1156,(R Z2062 u72 72),(R (R Z2961 u123 123) u125 125),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4038,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1235,Z2106,Z3091⟩,⟨Z518,(R u32 Z1413 32),Z2265,Z3500⟩,⟨Z777,Z1764,(R u128 Z2473 128),Z3735⟩,⟨Z1032,(R u34 Z1917 34),(R Z2749 u119 119),Z3883⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4063,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,Z1277,(R u98 Z2148 98),(R u62 Z3196 62)⟩,⟨Z610,(R u77 Z1479 77),(R u77 Z2311 77),Z3572⟩,⟨(R (R Z827 u72 72) u96 96),(R Z1795 u97 97),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3784⟩,⟨(R Z1075 u81 81),(R Z1983 u55 55),(R (R Z2805 u114 114) u126 126),(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4124,(R Z322 u8 8),(R Z322 u8 8)⟩,(R u82 Z1322 82),(R (R Z2217 u111 111) u123 123),Z3325⟩,⟨(R u77 Z657 77),Z1532,(R u62 Z2349 62),Z3618⟩,⟨(R Z941 u17 17),(R u98 Z1838 98),Z2652,Z3816⟩,⟨(R u82 Z1120 82),Z2019,(R Z2908 u119 119),Z3938⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4159,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1389 u95 95) u123 123),Z2240,Z3452⟩,⟨(R Z695 u13 13),(R u32 Z1618 32),(R u63 Z2390 63),Z3680⟩,⟨(R u18 Z982 18),Z1881,(R Z2695 u114 114),Z3859⟩,⟨(R (R Z1177 u95 95) u119 119),Z2067,Z2968,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3976,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1184 32),Z2083,(R u62 Z2978 62)⟩,⟨(R u65 Z452 65),Z1394,Z2249,Z3464⟩,⟨(R u77 Z705 77),(R (R u32 Z1630 32) u64 64),(R u63 Z2399 63),Z3692⟩,⟨(R u82 Z999 82),Z1893,Z2706,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1251,(R Z2116 u97 97),(R u128 Z3108 128)⟩,⟨Z528,Z1429,Z2276,Z3525⟩,⟨Z784,Z1777,(R u128 Z2480 128),Z3747⟩,⟨(R Z1046 u17 17),(R u98 Z1937 98),(R u62 Z2755 62),(R (R Z3896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4109,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1288,(R u98 Z2160 98),(R u63 Z3246 63)⟩,⟨(R Z616 u75 75),(R u32 Z1502 32),Z2331,Z3582⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R (R Z2619 u55 55) u59 59),Z3793⟩,⟨(R u18 Z1087 18),Z1997,(R (R Z2880 u55 55) u64 64),Z3922⟩⟩,⟨⟨⟨Z343,Z4131,Z343,Z343⟩,(R u82 Z1332 82),Z2223,Z3337⟩,⟨(R u77 Z664 77),(R u63 (R u32 Z1562 32) 63),Z2362,Z3635⟩,⟨Z960,Z1852,Z2664,Z3829⟩,⟨Z1132,Z2039,(R (R Z2934 u59 59) u61 61),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4017,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1191 32),Z2091,Z3001⟩,⟨Z497,(R u32 Z1401 32),Z2254,Z3488⟩,⟨Z729,(R u98 Z1736 98),Z2446,Z3716⟩,⟨(R u82 Z1009 82),(R Z1901 u97 97),(R (R Z2722 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4054,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R Z1260 u17 17),(R u34 Z2128 34),(R u128 Z3114 128)⟩,⟨Z532,(R Z1446 u96 96),(R Z2297 u61 61),Z3540⟩,⟨(R u32 Z793 32),Z1781,Z2499,Z3760⟩,⟨Z1058,(R u98 Z1950 98),(R u62 Z2768 62),(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨Z314,Z4114,Z314,Z314⟩,(R u18 Z1299 18),Z2179,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u77 Z648 77),(R u62 Z1509 62),(R u62 Z2337 62),Z3595⟩,⟨Z924,(R u34 Z1815 34),(R (R Z2641 u119 119) u123 123),Z3800⟩,⟨(R u82 Z1103 82),(R (R Z2009 u111 111) u119 119),(R u128 Z2899 128),Z3929⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4138,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1344,Z2229,Z3385⟩,⟨(R u77 Z668 77),(R u63 Z1569 63),(R Z2376 u126 126),Z3642⟩,⟨(R Z964 u81 81),Z1867,(R Z2673 u50 50),Z3835⟩,⟨(R Z1153 u55 55),Z2045,Z2958,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1212,Z2100,Z3085⟩,⟨Z513,(R u32 Z1407 32),Z2258,Z3495⟩,⟨(R Z750 u13 13),Z1751,(R Z2458 u64 64),Z3726⟩,⟨Z1023,(R u34 Z1910 34),Z2745,Z3880⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4060,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1271,(R u34 Z2135 34),(R Z3121 u123 123)⟩,⟨Z588,(R (R Z1470 u13 13) u61 61),(R (R Z2302 u13 13) u61 61),Z3559⟩,⟨Z807,Z1791,Z2525,Z3765⟩,⟨Z1069,Z1971,Z2789,(R (R Z3909 u8 8) u72 72)⟩⟩,⟨⟨⟨Z318,Z4120,Z318,Z318⟩,(R u18 Z1306 18),(R Z2195 u59 59),Z3319⟩,⟨(R u77 Z653 77),(R u32 Z1514 32),(R u62 Z2343 62),Z3615⟩,⟨Z936,(R u98 Z1829 98),(R (R Z2645 u119 119) u123 123),Z3806⟩,⟨(R u82 Z1113 82),Z2014,(R u128 Z2903 128),Z3935⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4155,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1366 u59 59),Z2235,Z3432⟩,⟨Z687,(R u32 Z1607 32),(R Z2381 u126 126),Z3665⟩,⟨(R u18 Z971 18),(R Z1875 u33 33),Z2681,Z3849⟩,⟨Z1161,(R Z2063 u72 72),(R (R Z2964 u123 123) u125 125),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1236,Z2109,(R (R Z3092 u59 59) u64 64)⟩,⟨Z519,Z1418,Z2267,Z3505⟩,⟨Z778,Z1765,Z2474,Z3738⟩,⟨Z1037,(R u34 Z1918 34),(R (R Z2750 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4103,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1280,(R u98 Z2151 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R Z612 u75 75),(R u77 Z1490 77),(R u77 Z2320 77),Z3574⟩,⟨(R (R Z829 u72 72) u96 96),(R Z1796 u97 97),Z2594,Z3786⟩,⟨(R u18 Z1077 18),(R Z1984 u55 55),Z2859,(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4127,(R Z323 u8 8),(R Z323 u8 8)⟩,(R u82 Z1323 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3327⟩,⟨(R u77 Z658 77),Z1534,Z2351,Z3619⟩,⟨Z948,(R u98 Z1839 98),Z2653,Z3823⟩,⟨(R u82 Z1121 82),Z2025,Z2912,Z3940⟩⟩,⟨⟨⟨(R u77 (R u65 Z437 65) 77),Z4160,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2241,Z3456⟩,⟨(R u77 Z698 77),(R u32 Z1620 32),(R u63 Z2392 63),Z3682⟩,⟨(R u18 Z983 18),Z1882,(R Z2696 u114 114),Z3860⟩,⟨(R (R Z1179 u95 95) u119 119),Z2070,Z2969,Z3970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
