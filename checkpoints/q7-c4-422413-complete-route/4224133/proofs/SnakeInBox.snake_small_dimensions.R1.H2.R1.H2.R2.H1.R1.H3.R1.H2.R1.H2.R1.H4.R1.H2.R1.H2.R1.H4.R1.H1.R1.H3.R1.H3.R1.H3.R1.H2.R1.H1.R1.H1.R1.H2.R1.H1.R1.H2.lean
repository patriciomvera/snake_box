import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2399824 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 1612345848116068390) (lf 17314234378) (lf 17314234378)) (node (lf 12416524455) (lf 66527500640313) (lf 12416524455) (lf 12416524455)) (node (lf 136901614297257) (lf 3342675) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709085573265) (lf 128653061865496) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 1433743) (lf 1630362445917470762) (lf 1433743) (lf 1433743)) (node (lf 11142112670088899641358) (lf 778303) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 11806492702015035408416) (lf 3309933) (lf 11806492702015035408416) (lf 11806492702015035408416)) (node (lf 12617996332616565440534) (lf 131953610063926) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 14429905047) (lf 1892527) (lf 14429905047) (lf 14429905047)) (node (lf 63225610002451) (lf 3350935) (lf 63225610002451) (lf 63225610002451)) (node (lf 5973352521) (lf 3449251) (lf 5973352521) (lf 5973352521)) (node (lf 123709622509769) (lf 131955220676686) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 10805780625) (lf 16309305522) (lf 10805780625) (lf 10805780625)) (node (lf 11437260579116744491030) (lf 3359031) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12322848423588720623686) (lf 1179664) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16980385997) (lf 133056342933606) (lf 16980385997) (lf 16980385997)))) (node (node (node (lf 1630351) (lf 62129454243913) (lf 1630351) (lf 1630351)) (node (lf 1400875) (lf 136905641107641) (lf 1400875) (lf 1400875)) (node (lf 499765) (lf 3375457) (lf 499765) (lf 499765)) (node (lf 63227623530515) (lf 138548666662936) (lf 63227623530515) (lf 63227623530515))) (node (node (lf 3422740499) (lf 68727060930667) (lf 3422740499) (lf 3422740499)) (node (lf 3288719401) (lf 8658067553) (lf 3288719401) (lf 3288719401)) (node (lf 1679561) (lf 3408241) (lf 1679561) (lf 1679561)) (node (lf 14430027926) (lf 1753174) (lf 14430027926) (lf 14430027926))) (node (node (lf 7969714099905612644488) (lf 62129454063665) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094107701) (lf 3383707) (lf 4094107701) (lf 4094107701)) (node (lf 14564270279) (lf 3416479) (lf 14564270279) (lf 14564270279)) (node (lf 123709622493337) (lf 123159664394326) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1417385) (lf 68727329415221) (lf 1417385) (lf 1417385)) (node (lf 100617260679318) (lf 3375425) (lf 100617260679318) (lf 100617260679318)) (node (lf 1712209) (lf 126453501706256) (lf 1712209) (lf 1712209)) (node (lf 12987084341976450662432) (lf 136355146301546) (lf 12987084341976450662432) (lf 12987084341976450662432)))) (node (node (node (lf 1188989886728962057) (lf 13282196222757367775272) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1342130966025822218) (lf 136904768684216) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 516151) (lf 3514795) (lf 516151) (lf 516151)) (node (lf 7852466261) (lf 131953073193006) (lf 7852466261) (lf 7852466261))) (node (node (lf 47832447000599) (lf 1974507) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695688721) (lf 1056889) (lf 62125695688721) (lf 62125695688721)) (node (lf 56630687948871) (lf 3539313) (lf 56630687948871) (lf 56630687948871)) (node (lf 66526963769431) (lf 1966192) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 1318945) (lf 13577380161131920359472) (lf 1318945) (lf 1318945)) (node (lf 16443154611) (lf 3260709) (lf 16443154611) (lf 16443154611)) (node (lf 15638143177) (lf 3408255) (lf 15638143177) (lf 15638143177)) (node (lf 136904298930329) (lf 133055269191766) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 56628540203047) (lf 13724936103172250435636) (lf 56628540203047) (lf 56628540203047)) (node (lf 3825655833) (lf 3522881) (lf 3825655833) (lf 3825655833)) (node (lf 62128917192783) (lf 138548129792016) (lf 62128917192783) (lf 62128917192783)) (node (lf 15101272225) (lf 138555109113976) (lf 15101272225) (lf 15101272225)))) (node (node (node (lf 1171471) (lf 1080992019110232232) (lf 1171471) (lf 1171471)) (node (lf 7315267629) (lf 1711438235534524476) (lf 7315267629) (lf 7315267629)) (node (lf 3825606689) (lf 3391851) (lf 3825606689) (lf 3825606689)) (node (lf 1745045) (lf 113261912113206) (lf 1745045) (lf 1745045))) (node (node (lf 14429659287) (lf 1925351) (lf 14429659287) (lf 14429659287)) (node (lf 7583703057) (lf 3162371) (lf 7583703057) (lf 7583703057)) (node (lf 127008023109831) (lf 3309941) (lf 127008023109831) (lf 127008023109831)) (node (lf 66526963769429) (lf 117661569302606) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 2214797329) (lf 1666395090623021106) (lf 2214797329) (lf 2214797329)) (node (lf 31339772796967) (lf 3309867) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315529805) (lf 3539327) (lf 7315529805) (lf 7315529805)) (node (lf 1843405) (lf 131956428636256) (lf 1843405) (lf 1843405))) (node (node (lf 15503646887) (lf 1135041812513849524) (lf 15503646887) (lf 15503646887)) (node (lf 8120639529) (lf 3342661) (lf 8120639529) (lf 8120639529)) (node (lf 62128917192777) (lf 113259898847256) (lf 62128917192777) (lf 62128917192777)) (lf 15705358563)))) (node (node (node (node (lf 1171593) (lf 1612345298024710182) (lf 1171593) (lf 1171593)) (node (lf 15637749927) (lf 13872528070710125199416) (lf 15637749927) (lf 15637749927)) (node (lf 136901614297241) (lf 3359063) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709085556881) (lf 131951596797976) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 1695887) (lf 1630361895557480490) (lf 1695887) (lf 1695887)) (node (lf 11142112669538808283150) (lf 210015311609918) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 11806492700915523780640) (lf 3342701) (lf 11806492700915523780640) (lf 11806492700915523780640)) (node (lf 14497276102) (lf 136351656640566) (lf 14497276102) (lf 14497276102))) (node (node (lf 14429905047) (lf 1695919) (lf 14429905047) (lf 14429905047)) (node (lf 12215287987) (lf 3449251) (lf 12215287987) (lf 12215287987)) (node (lf 7047094345) (lf 3187075) (lf 7047094345) (lf 7047094345)) (node (lf 136904298930391) (lf 133054732320846) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 15100813465) (lf 2007157) (lf 15100813465) (lf 15100813465)) (node (lf 101167352135846) (lf 3424567) (lf 101167352135846) (lf 101167352135846)) (node (lf 12322848423588720623630) (lf 113259361976336) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 6510338135) (lf 136354877866086) (lf 6510338135) (lf 6510338135)))) (node (node (node (lf 1368215) (lf 62129454243881) (lf 1368215) (lf 1368215)) (node (lf 58827026571307) (lf 136905574121688) (lf 58827026571307) (lf 58827026571307)) (node (lf 8389107765) (lf 3408225) (lf 8389107765) (lf 8389107765)) (node (lf 1522279351851835410) (lf 1425454) (lf 1522279351851835410) (lf 1522279351851835410))) (node (node (lf 5570224147) (lf 68727060930637) (lf 5570224147) (lf 5570224147)) (node (lf 62125695688745) (lf 1056893) (lf 62125695688745) (lf 62125695688745)) (node (lf 1745097) (lf 3441009) (lf 1745097) (lf 1745097)) (node (lf 1777753) (lf 1835104) (lf 1777753) (lf 1777753))) (node (node (lf 7969822190145161576584) (lf 13577380161132188991568) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7852204085) (lf 3293449) (lf 7852204085) (lf 7852204085)) (node (lf 15638012103) (lf 3539325) (lf 15638012103) (lf 15638012103)) (node (lf 136903762026649) (lf 126458199326806) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 1482921) (lf 68727597867093) (lf 1482921) (lf 1482921)) (node (lf 1515577) (lf 3408193) (lf 1515577) (lf 1515577)) (node (lf 53331750412365) (lf 131951059927056) (lf 53331750412365) (lf 53331750412365)) (node (lf 12987084341976450596896) (lf 133057014022256) (lf 12987084341976450596896) (lf 12987084341976450596896)))) (node (node (node (lf 2885804043) (lf 13282196226605859799080) (lf 2885804043) (lf 2885804043)) (node (lf 15704883371) (lf 2072701) (lf 15704883371) (lf 15704883371)) (node (lf 516143) (lf 3424615) (lf 516143) (lf 516143)) (node (lf 1777877) (lf 136351119769646) (lf 1777877) (lf 1777877))) (node (node (lf 47832446984211) (lf 1974503) (lf 47832446984211) (lf 47832446984211)) (node (lf 7583703085) (lf 8657969249) (lf 7583703085) (lf 7583703085)) (node (lf 118211393167559) (lf 3391859) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332287348761) (lf 1982578) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 270361) (lf 1990771) (lf 270361) (lf 270361)) (node (lf 12416622741) (lf 3309861) (lf 12416622741) (lf 12416622741)) (node (lf 1486246156249423882) (lf 3441023) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 136903761928345) (lf 136353804124246) (lf 136903761928345) (lf 136903761928345))) (node (node (lf 100617059377319) (lf 139104933028083) (lf 100617059377319) (lf 100617059377319)) (node (lf 8120639543) (lf 3547567) (lf 8120639543) (lf 8120639543)) (node (lf 53331750412305) (lf 95667712540696) (lf 53331750412305) (lf 53331750412305)) (lf 123709555343520))) (node (node (node (lf 43433863553039) (lf 1925227) (lf 43433863553039) (lf 43433863553039)) (node (lf 1433647) (lf 1711438235534458940) (lf 1433647) (lf 1433647)) (node (lf 11806492702015303909424) (lf 3457387) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 47834326425623) (lf 117659958689846) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 12282175639) (lf 1925327) (lf 12282175639) (lf 12282175639)) (node (lf 1466419) (lf 3187075) (lf 1466419) (lf 1466419)) (node (lf 14430101703) (lf 3252619) (lf 14430101703) (lf 14430101703)) (node (lf 66526963769417) (lf 123159127523406) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 53328528744465) (lf 16376553698) (lf 53328528744465) (lf 53328528744465)) (node (lf 11437260579666835947558) (lf 3457327) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1712333) (lf 83572547584016) (lf 1712333) (lf 1712333)) (node (lf 2072801) (lf 136354475212896) (lf 2072801) (lf 2072801))) (node (node (lf 3825606697) (lf 1135043461982617780) (lf 3825606697) (lf 3825606697)) (node (lf 8120639513) (lf 3342667) (lf 8120639513) (lf 8120639513)) (node (lf 62128917192721) (lf 117657945423896) (lf 62128917192721) (lf 62128917192721)) (lf 16242229475)))) (node (node (node (node (lf 1237135) (lf 1908841) (lf 1237135) (lf 1237135)) (node (lf 12416589993) (lf 13872528070710125068344) (lf 12416589993) (lf 12416589993)) (node (lf 833265998702641304) (lf 3490135) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 132506252353737) (lf 133051108442136) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 82209907429036952849072140) (lf 129758144512170) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 792729753094504590) (lf 8658067577) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 696397) (lf 3285391) (lf 696397) (lf 696397)) (node (lf 118761685827734) (lf 138550679928886) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 1253401) (lf 1974385) (lf 1253401) (lf 1253401)) (node (lf 16241819827) (lf 3482023) (lf 16241819827) (lf 16241819827)) (node (lf 5973286921) (lf 3375485) (lf 5973286921) (lf 5973286921)) (node (lf 123709622509721) (lf 136353267253326) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 15100813457) (lf 68727597867123) (lf 15100813457) (lf 15100813457)) (node (lf 101167352135830) (lf 3522871) (lf 101167352135830) (lf 101167352135830)) (node (lf 12322848423588720590862) (lf 117657408552976) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 6510338127) (lf 138553901154406) (lf 6510338127) (lf 6510338127)))) (node (node (node (lf 1630359) (lf 66528037642313) (lf 1630359) (lf 1630359)) (node (lf 58827026554891) (lf 136905574121656) (lf 58827026554891) (lf 58827026554891)) (node (lf 8389107757) (lf 3440993) (lf 8389107757) (lf 8389107757)) (node (lf 5973385299) (lf 113261375242286) (lf 5973385299) (lf 5973385299))) (node (node (lf 14228553877) (lf 68727060930605) (lf 14228553877) (lf 14228553877)) (node (lf 3288719377) (lf 8658034801) (lf 3288719377) (lf 3288719377)) (node (lf 14228750536) (lf 3457393) (lf 14228750536) (lf 14228750536)) (node (lf 53332287348821) (lf 1884262) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1319063) (lf 13577380161132188991536) (lf 1319063) (lf 1319063)) (node (lf 7852236853) (lf 3490065) (lf 7852236853) (lf 7852236853)) (node (lf 14564335817) (lf 3359103) (lf 14564335817) (lf 14564335817)) (node (lf 136904298930377) (lf 128657222615126) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 1368103) (lf 68727597867061) (lf 1368103) (lf 1368103)) (node (lf 3825655861) (lf 3440961) (lf 3825655861) (lf 3825655861)) (node (lf 62127843434573) (lf 133050571571216) (lf 62127843434573) (lf 62127843434573)) (node (lf 106390194929471083827036192) (lf 138554572243056) (lf 106390194929471083827036192) (lf 106390194929471083827036192)))) (node (node (node (lf 5033287691) (lf 136904835915977) (lf 5033287691) (lf 5033287691)) (node (lf 4094009387) (lf 1711438235534524524) (lf 4094009387) (lf 4094009387)) (node (lf 4228309039) (lf 3457383) (lf 4228309039) (lf 4228309039)) (node (lf 16443449557) (lf 138550143057966) (lf 16443449557) (lf 16443449557))) (node (node (lf 1253527) (lf 1974479) (lf 1253527) (lf 1253527)) (node (lf 3288670225) (lf 1056881) (lf 3288670225) (lf 3288670225)) (node (lf 13893181639) (lf 3424627) (lf 13893181639) (lf 13893181639)) (node (lf 66526426882121) (lf 2031736) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 270353) (lf 1666395641519816786) (lf 270353) (lf 270353)) (node (lf 16443187381) (lf 3326245) (lf 16443187381) (lf 16443187381)) (node (lf 5436448843) (lf 3473791) (lf 5436448843) (lf 5436448843)) (node (lf 8265118743802991411352) (lf 138552827412566) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 12282306727) (lf 136905641320661) (lf 12282306727) (lf 12282306727)) (node (lf 66524279136281) (lf 3227973) (lf 66524279136281) (lf 66524279136281)) (node (lf 62127843434513) (lf 100065759117336) (lf 62127843434513) (lf 62127843434513)) (lf 1859683))) (node (node (node (lf 1187983) (lf 59930564976683) (lf 1187983) (lf 1187983)) (node (lf 11142112670088899674150) (lf 1056863) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 11806492702015303909408) (lf 3178861) (lf 11806492702015303909408) (lf 11806492702015303909408)) (node (lf 12617996333166656897094) (lf 126456051843126) (lf 12617996333166656897094) (lf 12617996333166656897094))) (node (node (lf 1499287) (lf 1925295) (lf 1499287) (lf 1499287)) (node (lf 63225610018867) (lf 3293443) (lf 63225610018867) (lf 63225610018867)) (node (lf 1646665) (lf 3375481) (lf 1646665) (lf 1646665)) (node (lf 66526963769369) (lf 126457662455886) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 6509830169) (lf 134156727894194) (lf 6509830169) (lf 6509830169)) (node (lf 11437260579666835947542) (lf 3506479) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1695823) (lf 95667175669776) (lf 1695823) (lf 1695823)) (node (lf 2072781) (lf 128658296356966) (lf 2072781) (lf 2072781))) (node (node (lf 7046832169) (lf 2039929) (lf 7046832169) (lf 7046832169)) (node (lf 101717107974297) (lf 3359055) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709085573325) (lf 123155503644696) (lf 123709085573325) (lf 123709085573325)) (lf 1892455)))) (node (node (node (node (lf 1368207) (lf 66528037642343) (lf 1368207) (lf 1368207)) (node (lf 15637881001) (lf 13872528070709319761976) (lf 15637881001) (lf 15637881001)) (node (lf 1116994424494424216) (lf 3318163) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709085524113) (lf 136349643374616) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 82209907429036952849072136) (lf 1941613) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3288719405) (lf 8658067569) (lf 3288719405) (lf 3288719405)) (node (lf 178126521466952) (lf 3375473) (lf 178126521466952) (lf 178126521466952)) (node (lf 14497276054) (lf 1687630) (lf 14497276054) (lf 14497276054))) (node (node (lf 119309428072601) (lf 62129722695729) (lf 119309428072601) (lf 119309428072601)) (node (lf 7852171315) (lf 3547567) (lf 7852171315) (lf 7852171315)) (node (lf 14027399367) (lf 3391869) (lf 14027399367) (lf 14027399367)) (node (lf 136904298930389) (lf 138552290541646) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 160532187676712) (lf 68727329415253) (lf 160532187676712) (lf 160532187676712)) (node (lf 101167352037526) (lf 3350935) (lf 101167352037526) (lf 101167352037526)) (node (lf 114363102445710) (lf 123154966773776) (lf 114363102445710) (lf 114363102445710)) (node (lf 6376054863) (lf 131957099724906) (lf 6376054863) (lf 6376054863)))) (node (node (node (lf 1630375) (lf 66528037642281) (lf 1630375) (lf 1630375)) (node (lf 1342097980676988938) (lf 136905573990584) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1024061) (lf 3490145) (lf 1024061) (lf 1024061)) (node (lf 7852433491) (lf 117659421818926) (lf 7852433491) (lf 7852433491))) (node (node (lf 1237015) (lf 13429788193594314162220) (lf 1237015) (lf 1237015)) (node (lf 7583703087) (lf 8658034785) (lf 7583703087) (lf 7583703087)) (node (lf 1630279) (lf 3482023) (lf 1630279) (lf 1630279)) (node (lf 53332287348809) (lf 1917034) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 10738647182) (lf 13577380161132188794928) (lf 10738647182) (lf 10738647182)) (node (lf 12416622771) (lf 3178789) (lf 12416622771) (lf 12416622771)) (node (lf 15638077641) (lf 3383707) (lf 15638077641) (lf 15638077641)) (node (lf 123709622395033) (lf 131955757547606) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 56628540153895) (lf 13724918087124272185396) (lf 56628540153895) (lf 56628540153895)) (node (lf 3825655849) (lf 3473729) (lf 3825655849) (lf 3825655849)) (node (lf 62127843434569) (lf 136349106503696) (lf 62127843434569) (lf 62127843434569)) (node (lf 12987084341976047943712) (lf 136355683172466) (lf 12987084341976047943712) (lf 12987084341976047943712)))) (node (node (node (lf 5033517067) (lf 136905372803273) (lf 5033517067) (lf 5033517067)) (node (lf 3020251149) (lf 14020102025498824900668) (lf 3020251149) (lf 3020251149)) (node (lf 4094107681) (lf 3342697) (lf 4094107681) (lf 4094107681)) (node (lf 2007253) (lf 1490998) (lf 2007253) (lf 2007253))) (node (node (lf 12282175639) (lf 1974447) (lf 12282175639) (lf 12282175639)) (node (lf 7583703081) (lf 1056865) (lf 7583703081) (lf 7583703081)) (node (lf 127008023060679) (lf 3277173) (lf 127008023060679) (lf 127008023060679)) (node (lf 66526426882073) (lf 2064508) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 794657) (lf 1666395641519816754) (lf 794657) (lf 794657)) (node (lf 1499191) (lf 3162411) (lf 1499191) (lf 1499191)) (node (lf 7315497035) (lf 3506559) (lf 7315497035) (lf 7315497035)) (node (lf 1843413) (lf 126458870415456) (lf 1843413) (lf 1843413))) (node (node (lf 12282355879) (lf 139104933028053) (lf 12282355879) (lf 12282355879)) (node (lf 8120639541) (lf 3293509) (lf 8120639541) (lf 8120639541)) (node (lf 62128917192781) (lf 1245208) (lf 62128917192781) (lf 62128917192781)) (lf 63229100089443))) (node (node (node (lf 11745239183) (lf 1630362445917470794) (lf 11745239183) (lf 11745239183)) (node (lf 11142112670088899674126) (lf 1056831) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 11806492702015303843872) (lf 3244397) (lf 11806492702015303843872) (lf 11806492702015303843872)) (node (lf 12617996333166656798742) (lf 128655075131446) (lf 12617996333166656798742) (lf 12617996333166656798742))) (node (node (lf 1761431) (lf 1892559) (lf 1761431) (lf 1761431)) (node (lf 63225475784723) (lf 3326211) (lf 63225475784723) (lf 63225475784723)) (node (lf 7047028807) (lf 3424633) (lf 7047028807) (lf 7047028807)) (node (lf 123709622509781) (lf 128656685744206) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 6509830161) (lf 16376553650) (lf 6509830161) (lf 6509830161)) (node (lf 11437260579666835849238) (lf 3522863) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 43435743043599) (lf 100065222246416) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980386005) (lf 131956831289446) (lf 16980386005) (lf 16980386005))) (node (node (lf 7046897705) (lf 66528306077753) (lf 7046897705) (lf 7046897705)) (node (lf 101717107875993) (lf 3490127) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709085573321) (lf 126454038577176) (lf 123709085573321) (lf 123709085573321)) (lf 1612345848116297766)))))
set_option maxRecDepth 65536 in
private def p2399824 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7605c80af06b9 0xbc21f9c34f05d1 0xd0419f42f1858e 0xcaa1fbc2ed07eb) (w 0x482195c33f0682 0xd0418643f98172 0xcfe0f6830d867e 0xb26164834d0545)) (q (w 0xa8c184834f0699 0xc521fec1ed07f7 0xffe1018315858a 0xb32200c34f064d) (w 0x1c404e42cd8622 0x101605781208807 0x69a1abc3570545 0x4441cb44078072))) (q (q (w 0x102e089838a8813 0x4840f6828104a1 0xa061748309064e 0x36a206c065009d) (w 0x83c126440f81e6 0x9cc12f40ab8156 0x97e0e781f2841f 0x7ca187c311061d)) (q (w 0xc4417f4185830a 0xb8a16ec2dd05ff 0xd2417542c38586 0x104608f82e3868e) (w 0xbe2209c2b70755 0x105616a81270582 0x77c0bfc17f0259 0x5fa20bc1f303c2)))) (q (q (q (w 0xd4c151417f83b2 0x7240f0812c86a7 0x106e20b8419839e 0x77e0f081df0259) (w 0xbbc05082c505b5 0x7940f383c883c3 0xb861a782e08793 0xba2142c3f70509)) (q (w 0xc0a20ec0df05c2 0xcbc1aa4303869e 0xb6e05082a305b6 0xc22163c2c705bd) (w 0xd241a342df8606 0x19c16082d4883f 0xb56139828e8583 0x10861d581e30751))) (q (q (w 0xc241a7c34f05f9 0x1096139828a8847 0xa8c08f83f30699 0xb60cc802c869b) (w 0x4820ccc2c50659 0x78409043f3815a 0x786150829d015a 0x47219ac3410669)) (q (w 0x782171c29905c6 0xcf414341e180e2 0x10a6174811c884f 0x416783430571) (w 0x236045808d00ce 0x2199c3490665 0xca215cc2bb0572 0x3cc1c342bb883e))))) (q (q (q (q (w 0x99414c432981e2 0x10b603882028857 0xee2217c023009d 0xa1a218c3bb03c6) (w 0xa1a0f7c1ef061a 0x100417e430d840e 0xcb416282ee85fb 0xbbe1e48430858b)) (q (w 0xc6218dc32f0635 0x7941d343198692 0x5ec10381ee865b 0x5fe0eb817e83df) (w 0xcbe150829d07f1 0xf261c880ad06d5 0xf221fcc1b7050d 0xf22200c09b015e))) (q (q (w 0xa7418643c986ba 0x10c6114829a861b 0x2c219c00f0351 0x10de114824e886b) (w 0x4b2189c3410625 0x64c096434183b2 0x1c00781668873 0x6fc0e0812c801f)) (q (w 0x4ee09d81a8837f 0x93221dc1cd0259 0x9e221ec29b0576 0x356145829101aa) (w 0x68a21fc1d70681 0x33c08244418266 0xa3c0438218820b 0x8f40fc44438516)))) (q (q (q (w 0x240d444458482 0x11260ad81f2888f 0xf3220ac41500cd 0xd8a225c3bf03ce) (w 0xe3a1b2c36503ce 0xf021c7c38d03ce 0xe321e7c3cf03ce 0xf2411a8363015a)) (q (w 0xa2c043828e871b 0x7a61fd81e8810f 0x1136155810f0239 0xa1615882850239) (w 0x7b2227c229043d 0x4b2228c19f05be 0x10ea0e4c1cf0392 0xcfc14341cf838e))) (q (q (w 0x13a19fc207037a 0x108c0b0443b80c2 0xd44151445383da 0xd1c1a4835088ab) (w 0xbe409343478546 0xc16188830485f3 0xd64172c2f305c9 0x69a06ec2a301ba)) (q (w 0x93a179c1a3001a 0x2c072431182e2 0xbd4093400b81c6 0x20e041821881c7) (w 0x9ea093c2f7024d 0x9ee12d826101a2 0x48209cc1390345 0xab405542f581e2)))))) (q (q (q (q (q (w 0xbde088840e8157 0x114a0f1c1e308a1 0xabc19f434983ca 0xa061588280867f) (w 0x20f7c2b303dd 0xafc00042bd857a 0xafe16780668003 0x19a167c2d100cd)) (q (w 0xd64151406785a6 0xa8e1aa82a285a3 0x38a169c34305ad 0xc9416740e38676) (w 0xb2e18382ca859f 0x49a15ec3070579 0xb9c0004127860e 0xb5e16482e88003))) (q (q (w 0xa5a173c10d0581 0xb5c09043078576 0xcee00e804e864b 0x10521a1c03d009d) (w 0x9421a8c22d0456 0xd5609082c5858a 0xc8a162c2c5023d 0x8a414a43238582)) (q (w 0x58400a800086b3 0xac0c5830102ca 0xc5a0b0c19d033e 0x8c40fc418b8582) (w 0xd62207c2330603 0xba4090445184ca 0x5b4115824a88a7 0xfee1fd81ea8497)))) (q (q (q (w 0x3a407380cf0189 0x116601e807908af 0x72e0e981cb0259 0x3520e9c19701a9) (w 0x23a22dc12b042e 0x952047c2bf05a6 0x73a12ac353066a 0x1ac13c445d83b2)) (q (w 0x56c096406b8432 0x117e05b82c082b7 0x117a124c2490241 0xce4137445f8166) (w 0xa540668191024e 0x92414340cd8536 0xc3c1fa82e903da 0x6461ab83530592))) (q (q (w 0x4b2124c2650509 0x7340ef426f832e 0x5f40e741cd83e6 0xa1601b804e82fb) (w 0xafe15f82d30121 0x111a169c0fb0745 0x32c14c4339800a 0x8ba065c10b023a)) (q (w 0x64c1a0444782b2 0x74e0e9828a8683 0x1ae06a806b0885 0x30a06ac41d0241) (w 0x30e130825b01a2 0xeaa130c41d0239 0xca4130432d865a 0x352130c2a1053a))))) (q (q (q (q (w 0x8c1a1441d81e2 0x8c19c82ee88c3 0x4dc09642ef809e 0xbbc01f84208673) (w 0x43c208843085df 0xbbc026813a8823 0x98c183824c85df 0xc1e148828f040a)) (q (w 0x356150829d01a9 0xbd2231c2c70139 0xbbc19642f5815e 0xcb6139825a85df) (w 0x1082232c03d01cd 0x65414642ef85de 0xa74018841c8843 0xfe220ec0590542))) (q (q (w 0xfdc18643f9853a 0xa7407d81b70242 0x5d412843f78542 0xd4010804e88cf) (w 0x101c023804e88d3 0x186030833a808f 0x101e0b9817b0781 0x11a235c063009d)) (q (w 0x7bc1b04047806e 0x1841d681b100a2 0xec412083ab08d2 0xea4010823708d6) (w 0xdc07583b50816 0x11a0f7c4090206 0x10240f7840b0042 0x1dc06780e8808f)))) (q (q (q (w 0x7be023840b020e 0x84052823d0125 0x1a404280810816 0x96a034c04103de) (w 0x1114040c1a70512 0x1a4205807708ae 0xdb2034c4090082 0x4b2042c37104ca)) (q (w 0x20a049c183030e 0x296146828f02a2 0x65409580830521 0x42041c0a504f2) (w 0xb2c0334011828a 0x9401380970022 0x960b881ea8023 0x2bc013c2070499))) (q (q (w 0x51616e80a0812f 0x60e11a823f0431 0x17415b80f10649 0x7dc1ff82a2832b) (w 0xed40db837683df 0x11240a7826e836f 0x7240c2421983e6 0x4c40f141298252)) (q (w 0x78e0e083408393 0x10aa137c2a7086d 0xa9c2184279854a 0xd601a80608513) (w 0x25a012c2b30049 0x44417a4061855a 0xb2e15582e2812f 0x652065c2ab0195))))))) (q (q (q (q (q (q (w 0xa9c18341958222 0x92e153824a85bb 0x1142012c1e50049 0xad404b41e5855a) (w 0xa9e03b8456812f 0x7fa171c10f0595 0x4c410042f583ee 0x72614f81c88403)) (q (w 0x11920c5c18b0421 0x5d41dd421180ee 0x7c206429f86ce 0xf8410383ee860f) (w 0xf4413283d48683 0xfb413283ea86db 0xfae04a808e87c3 0x9ba141c2070505))) (q (q (w 0x10e215dc2890576 0x6a60d381a90292 0x1e003800501cd 0x5360a7814d0521) (w 0x9e209ac13502cd 0x5820a7c2a5068e 0x2bc21e41618262 0xdcc1038229021e)) (q (w 0xa9411a82430706 0xde411d838106fe 0x1042152c37b03ce 0xe04028806506ba) (w 0x90c11d81f30706 0xe24150829d046a 0xe1a1a3c2ef03b6 0x8fc1a381cf054a)))) (q (q (q (w 0xbbc0ed838903b2 0xa940df8440854b 0xbbc0eb81d9025a 0x43c05c82c4854b) (w 0xb16150829d00aa 0xa96177817f0549 0xd1e1bd81bf0345 0xd7608783290595)) (q (w 0x75c0968147068d 0xde40f382ef03b2 0x1441ae4147854a 0x3ac02882e2868f) (w 0xa2c14881f304c6 0x96c222837286bb 0x43c130838500e2 0x1441a3826304ca))) (q (q (w 0xe1c17782a103e6 0x1041bf837506ba 0x69c09b814b005e 0x6fc1c481470346) (w 0x7640ed837b025a 0xa941bc81e703ae 0xe6209bc2a105de 0xa320a3c3bd00e2)) (q (w 0xabc1fd41a784e6 0x9ce15783fc84c3 0xf8a146c46305a1 0x47a152c3a300e2) (w 0x86414842af815e 0xc9210cc1d1051e 0x4c40b2432581e6 0x97e031825e868f))))) (q (q (q (q (w 0xb9a1aec2ab0535 0x9fc14b42e78216 0xc6c110427f849a 0x6060c081f28443) (w 0x7ca14bc0b908cd 0x63c13843738126 0xdee156828284e3 0x7fc101813f0425)) (q (w 0x6160e7818483ff 0x73e12b827104b1 0x7fa101c323045d 0x97a109c2c1062e) (w 0x2d40904257830e 0x9c6098842c816b 0x101c1b1817106d5 0xca416983748647))) (q (q (w 0xca6057834c85a7 0xc4216dc07105b5 0x43c1f64311815e 0x1c40a2834686ff) (w 0xe0e13b828e828b 0xe1615880af0649 0x582194c2b50651 0x8020b0c34f0606)) (q (w 0x8a41e0420180e2 0x1c417a434f877e 0xf9c14183e8877f 0xa0c1da43c187ba) (w 0xed2141c3ad0762 0xa6a0dec377037a 0x60a1a7c3c7069e 0x10cc073415182a2)))) (q (q (q (w 0xfbe164842687c7 0x31400543ff840e 0xddc0d983a8818b 0x101e03c84648367) (w 0xd1a19dc03d0675 0xad414b434783ce 0x101615a8404852f 0xfca013c2ad004d)) (q (w 0x45416d43f38226 0xe1608a838485b7 0x7a2192c1110649 0x79c0b042a98552) (w 0x1016089840482c3 0xc92188c2b50621 0x4540a243258562 0x6de0db83a8828b))) (q (q (w 0xed41d481b10755 0x7e00f843a8813 0xb5e08982d707e5 0xd6a05ac0f90169) (w 0xe9a02ec05f00ba 0x104207cc3a903ce 0xebc1db82a1053a 0x8d41c681db0762)) (q (w 0x10bc11d805100ca 0xbbc121815d007a 0x19419d43f381f2 0xe041fb83e6881b) (w 0xe221c0c3e907ba 0xbca1c4c3f107ee 0xbbc0ec82ef037e 0xd521eec3f305e7)))))) (q (q (q (q (q (w 0xa8414e820701f6 0xf9e0ed82ee86ab 0xf121f4c3f706f1 0xf121f8c3d303ce) (w 0xf160f383bd07d2 0xcbc175841f069d 0xde41b280fb021e 0xa74028806300ca)) (q (w 0x79c1e383cf05de 0x6fc220812c865f 0x2e40ba8354837f 0xe8c1ce835f06ea) (w 0x1441ee83a10732 0xbda1aac2ef00ca 0x43c1db435f80e2 0xd6e02a835a86eb))) (q (q (w 0x7a1bcc43f05dd 0x79c1e3401f8072 0xa54114837e8073 0xb4c14e82990782) (w 0xdfe1ee82ef00c6 0x14403182d30899 0xe761ee82ef0542 0xd7e1d0835f07bd)) (q (w 0xa8404282e306e1 0xe4c15280d4810b 0xaea06ac3dd0746 0xaee0ba82a5821e) (w 0xf521c9c01b03c1 0xcbc05c83b90576 0xbbc0328365079e 0xe41ea432f8896)))) (q (q (q (w 0xf440f383c28073 0xe640a380da8783 0xf2a1e1c3dd0542 0x79c00d839b03c2) (w 0xe3c12e80bb0786 0xf7411b8233081e 0xee41c983ca83c3 0x8f41e28355071e)) (q (w 0xf3c19780b90472 0xa84165826303c2 0xfc402883dd05a6 0xb84087806506ca) (w 0xbbc01c839d05d2 0xbbc179837904be 0x78413c83c083c3 0x43c1ce82eb083e))) (q (q (w 0x78617983f10072 0x9e611c83c50795 0x78617781db03c1 0xbbc0ed840f04f5) (w 0xc3413c844a84f7 0x9ec1e782470512 0x107c1fa829b050e 0x92417582ed0782)) (q (w 0xe40298375089a 0x7040ed813707e2 0xb4c0f081f30356 0xbbc150829d04be) (w 0x4ae1bc812b07ba 0x4cc17781c10345 0xe22099c3790256 0x7061f283ed0172))))) (q (q (q (q (w 0xd041fc41e186e2 0x9941b683e107ea 0x43c08e82cb05da 0xb4c02882a1053a) (w 0x9261ee82ef00c6 0x21412481c107a9 0x18c169806500a2 0x782042c3dd05de)) (q (w 0xbbc032806300a2 0x7861af83908383 0x782124c3810799 0x98c144825d0176) (w 0x7e41ee837f021e 0x7840e083d483c3 0xba417082ef03b6 0xbb41fa82eb083e))) (q (q (w 0xa741ee82d30242 0x1941c682490542 0x8fc11d824302ba 0xbbc031812b046a) (w 0x3520e0c13300a2 0xf4c1d183870062 0x4da06ac3dd05a6 0x8d41778063010a)) (q (w 0x1941c680d50382 0x4ac11f824302ba 0x4cc02882ef00c6 0x59c095408587ce) (w 0xbbc04281f30292 0x216095802306f2 0x112a06ac3390345 0x35401c83cf0822)))) (q (q (q (w 0x8cc11c82410792 0x19402882a1053a 0x1340d440d585de 0xb2a026c2ef03b2) (w 0xa4414580eb04c6 0xe3a095c0510542 0xd3c20e823d028e 0xd2c0ba83990772)) (q (w 0x2e408f82f1058a 0x4ac1028217079e 0xd9401c812d021e 0x75c09b80d5009a) (w 0xa8414e81f103b2 0x194031805107ba 0x79c1cc40d585de 0x21208fc3dd0736))) (q (q (w 0xa8417140d581aa 0x7640df412b80a2 0x972099c2ef03ae 0x21e1478087020a) (w 0x43c082c22905b9 0x3ac078839f0742 0x1072095c3dd0256 0xdc41f2839500e2)) (q (w 0x98c09583a507aa 0x8fc1c681f9010e 0x7c409b8133046a 0x574032806307ba) (w 0x21417782430476 0x1072043c3e701aa 0xef41dc835100de 0xb1420f81750536)))))))) (q (q (q (q (q (q (q (w 0x99c13482eb0172 0x854165811d079e 0x43c078813d08b6 0xe408f83c1087e) (w 0x74c102804d06ca 0x19402882a1053a 0x76c031813703e2 0xe6043808505de)) (q (w 0x1ac0a5802302cd 0x75c11a823f03a6 0x21c04281f103b6 0x7ca01cc2ef0072) (w 0xbbc042803908ba 0xe40bf82ee8073 0xe417980f88073 0x136029835a8073))) (q (q (w 0xd8a029c05306ed 0xd9a035c3bb00be 0x16602e837d00b2 0x46a02ec207052d) (w 0x44c157406f815e 0x21e0cb8442810b 0x3560c3806503e5 0x7b207cc0390339)) (q (w 0xe40f5410f8072 0x4ae01c819e823f 0xa02099c0390341 0xe40b141378072) (w 0x51e01c8164827b 0xcfa0a4c03903d1 0xe406e414b8072 0x58e01c82c881bb)))) (q (q (q (w 0xd4a0b2c03905a1 0xe422a417f8072 0x67601c8356832f 0xff20cfc0390545) (w 0xe40f741a18072 0x6a601c82548347 0xfea0cac0390329 0xe40a741bf8072)) (q (w 0x70601c8324829f 0x9820e9c03904e5 0xe41a641d78072 0x79e01c82a883c3) (w 0xb6a0f4c0390519 0xe40a241eb8072 0x7b601c8384828b 0xffa0f7c0390651))) (q (q (w 0xe41f741f18072 0x85e01c82d6840b 0x4aa01cc0390321 0xaac1db412b860a) (w 0x1fe03f818a8323 0x7ba016c02d0091 0x108c0a3418b8226 0x6420a3c171021e)) (q (w 0x3540ef419183b6 0x6460c8841283df 0x10a2124c16308a5 0x115a12ac19102c6) (w 0x2e4127425d807a 0x4ce182813284bf 0xb52130c31b033d 0x18c20d42638396))))) (q (q (q (q (w 0x9ce12b81de84d3 0x7fa087c171021d 0x6bc17c40d981b2 0x6440f041ad835a) (w 0x4c4095819c835f 0x7fe13082228257 0x272111c0f30769 0x5c40a5409d815e)) (q (w 0x986057826e8297 0x5f620b817d0399 0x9e60c881130339 0xf620e3c1c70705) (w 0x1fa13dc323053e 0x90c205407f8286 0x54416a4143874e 0x4ea062c0c5034e))) (q (q (w 0x2bc1d840438086 0x21615a80848277 0x43a08ac1150805 0x44c04e410f8566) (w 0x2d615880b4813b 0xe2089c1c90285 0xab40f84039856e 0x51e159814682a3)) (q (w 0xed20d3c1db0755 0xe5a07dc37701f6 0x4c407c41c98446 0x15c02a836681f3) (w 0x21e0c9808683e3 0x3e20c9c1710761 0x782111c10f05be 0xbf412842818792)))) (q (q (q (w 0x512145c207068e 0x122058c01b0162 0x77a024c04b01a6 0x5d412f404b842a) (w 0xf6c02f836e81a7 0x5540ac821e828b 0xebc0fb83ac82ab 0x77e12b843e82b3)) (q (w 0x16e0b9805b0341 0x39a0d0c05108c1 0x59c006800f801e 0x34002800e801b) (w 0x360328460800b 0x56a007c10308c9 0x20c13a8005029a 0x39405280d1018a))) (q (q (w 0x3c03c8075046a 0x412002c03b0206 0xedc1d883af015e 0xa3c06880c506ea) (w 0x2c11a823b0716 0x53409a400b8486 0x7540c184208077 0x14003800b0076)) (q (w 0x64409d8248800b 0x14075838b000f 0x8d40ae81430486 0x40423240058342) (w 0x1600280750017 0xdd201dc2430791 0xec0f0807583b6 0x340c8815d0286)))))) (q (q (q (q (q (w 0x3611a846100a2 0x1600680430009 0xa52006c0af0491 0x46c17382f904d6) (w 0x8340b1834505d2 0xee0b18327049a 0x10fa021c0210685 0x61421f40798252)) (q (w 0x64410b408383b2 0x31607a80de814b 0x38c05f818904b1 0x80c18e831f0572) (w 0x26403e8247045e 0x28c0f4813f002a 0xc540b282c705ea 0x55c0cb8333033e))) (q (q (w 0xeca03ec1f703fe 0x12c212409984b6 0x28e19683b28097 0x2c205fc20f0765) (w 0x46410240b182ea 0xc9c106816f04a2 0x1ba068c19102c6 0x644090406f8322)) (q (w 0x3960c8812281c7 0x93a080c191050d 0x64412641058322 0x46e0c8811e8233) (w 0xeca08fc1910531 0x64408e412184ea 0x48e0c88250823b 0x522094c25303f5)))) (q (q (q (w 0x6441a441358322 0x3760c880dc827f 0x5920a4c19102c5 0x6440bf414d8322) (w 0x56e0c8819682af 0x67a0aec1910339 0x64406641638322 0x5961298458819b)) (q (w 0xeca0b7c25308ad 0x6440d140818102 0x60e0c881a882ff 0xeca0c2c191037d) (w 0x6440f540c38186 0x65e0c882828313 0x9220cec25304b9 0x98c1d9419f8322))) (q (q (w 0x4ae0c8812a8347 0xa2a0d4c1910501 0x64406941bf8322 0x7560c8835881a7) (w 0xa9a006c1910019 0x64401d41d984a6 0x16e0c8805a8077 0x9fa03ec19100f9)) (q (w 0x12c1d941918322 0x58c0fb82208097 0xebc0bf83ac83c3 0x41403f811882ff) (w 0xeb41df839680ff 0xcdc0e74105875e 0x4fe0b8813e8233 0x6220f4c1c10769))))) (q (q (q (q (w 0x15c0d341eb8036 0x7de02b83aa834f 0xcdc18b80d9039d 0x3b407782cf0582) (w 0x73e054821281b3 0xf5a0fdc1b102a1 0x63c07c405780ae 0x3e6181817102c2)) (q (w 0x63e144841f02b5 0x5720ffc22903c1 0xc406241338266 0x37405d80be818b) (w 0x18c03c40bb8062 0x1e604a82be80c7 0xe5a05fc16b0235 0x10e20581110086))) (q (q (w 0x3a402380cf020d 0xeac0328360808f 0x37611b840a819f 0x81c080832b052d) (w 0x3a60a183b501f6 0xcc4178807501c9 0x9bc0ed83b681cb 0x8441cb40e581ca)) (q (w 0x102a080c40b0222 0xf4088839703b2 0x54a083c111072e 0x409282fb03aa) (w 0xac07c8161083e 0x44c184830b002a 0x51c111810f027e 0x6cc0a1813102e2)))) (q (q (q (w 0xec2000c3b70752 0x62058001046e 0x102c00084450145 0xeac0888397001e) (w 0x10c02883ad020e 0x10403480e68003 0x1dc08883970002 0x608883970816)) (q (w 0x4441cb80770815 0xf402380e6801f 0x4441cb8001001e 0x44401e83968003) (w 0x39c07580e4802b 0x8f41d7800f002a 0x3741d880b902ea 0x50c000806506c2))) (q (q (w 0x1442058111072e 0x90420540018086 0x2a000c001001f 0x4441cb800100e6) (w 0x3a4067400b8816 0xddc1da81430296 0x3741d8804300a2 0x3ac07f8069036e)) (q (w 0x3c1d6800b0202 0x608883970002 0x1c4062400b829a 0x4050400f8002) (w 0xae000809e802b 0x37a01ec00101c5 0x408e40438002 0x1a60008136808f))))))) (q (q (q (q (q (q (w 0x382039c00101b5 0x409a40778002 0x2860008148813f 0x56a062c00102ad) (w 0x40ae40cf8002 0x376000816281b7 0x60a065c0010195 0x40c240df8002)) (q (w 0x38e000814e81c3 0x75a072c00103a5 0x40d740e78002 0x3e600081e681d3) (w 0xe207fc00102a1 0x40cf40398002 0x2d600080b48203 0x6a2083c0010255))) (q (q (w 0x412a410f8002 0x36000800c8223 0x16a01dc0010075 0x403e405b8002) (w 0x1be000806e80fb 0x7ea068c00101a1 0x40ff41138002 0x47600081328237)) (q (w 0x5fa092c00103c1 0x4003412b8002 0x4ce000818e800f 0xaa000c0010175) (w 0x492015c0ad0036 0x117c17c407d80fa 0x3d607a80fe8177 0x7c209ac1c50059)))) (q (q (q (w 0x4d40f84137803a 0x14401f8003003a 0x1240e28136826b 0xc01f8051026a) (w 0xda402f83d68093 0x144024804e80bf 0xfc0d24049807e 0x7402c800903c6)) (q (w 0xfc028804f0092 0x76120838a8013 0x41a000c0f10001 0x4ec00a40318062) (w 0x2e40bd8068802b 0x6c409c83a8807f 0xe41d540498356 0xe2a01cc3b50392))) (q (q (w 0xb040d64069847a 0xedc1ba80e2826b 0x4de15e82d881c7 0x5b401d81170321) (w 0x8a405782610156 0xed41d783b1076e 0x2841a28327074e 0x19c05f81268077)) (q (w 0x49c19040678212 0x5540a084470372 0xe2a055c0e1013e 0xc040614127846e) (w 0x4ee121838a8273 0x241d481b501a1 0xddc13983b681a3 0x9dc096413f86c2))))) (q (q (q (q (w 0xf605b803c825b 0xf205bc193074d 0x46c03e403d81de 0x82c06080bd011a) (w 0x1c408280770256 0xb0c1d78397075a 0xd8203bc0c50626 0x1f61d683a70162)) (q (w 0xec41bb80f50769 0x941d840b1875a 0x16a012c0db061e 0xddc1b083a7037a) (w 0xec4139807c80b7 0x2c60db80b081eb 0xed41d382070401 0x7aa0a0c3b1075a))) (q (q (w 0x50e1d383610802 0xe2a0a3c2270449 0x8441c540218042 0x52e183838a8293) (w 0x43a00fc01f0715 0x241d4409b8136 0x854096828e821f 0x44c08780e6825b)) (q (w 0xeac1d683b1016e 0x8c41da823b01e6 0x7e00f836081cf 0xec2089c1ed00d1) (w 0x7ba089c1130462 0xc41d3414d8356 0x43c0048377036e 0xedc13281968063)))) (q (q (q (w 0xc4c11d8140829f 0x44c0878069018a 0x39c03183768283 0x2c172800f0282) (w 0xeb4089810f00d2 0x4c03c400f876a 0x3241d68189022a 0x2bc0c5803d001a)) (q (w 0x2c16380a105d2 0x1e6034821b0762 0x2540488029026d 0x45403980430026) (w 0x2bc03780710312 0xe9c0a383108027 0x4a408a80890756 0xc9c1d883ad015e))) (q (q (w 0x1a400582c70142 0x9c41d3406f8476 0x43c062831300e7 0x3c05181f500ae) (w 0x1a403c823b00de 0x24c07581c680af 0x5f40e680130286 0x15c10d83ad0762)) (q (w 0xb9416380a105d2 0x14400780690016 0x7dc03c405780f2 0x99c104841480df) (w 0x47c091822d0456 0x7440f9816906ba 0x45c07780ed06ee 0xec400980af01e2)))))) (q (q (q (q (q (w 0xc9c17483ad076e 0xb9416380a1068a 0x1a403c80510016 0x15c007821b00de) (w 0x1540c083608027 0x15e028805303a2 0x2640e8812106e5 0x1f413881f500a6)) (q (w 0x1441d683b1074e 0x1a40628313021e 0x3c03780790476 0xeb2007c2310026) (w 0x2e4080401380e6 0x3e11c800e80d3 0x1be0e5812d0521 0x4ec1d58025074d))) (q (q (w 0x1ce0ed802583ee 0x23a03cc10b07d5 0x44407480ed0166 0x46c227801700f2) (w 0xec401e8073076e 0xba41d68159075e 0x3c06783190142 0xed40e4814e802f)) (q (w 0xd840ef8052807b 0xf402b83a701a6 0xebc1d883b70452 0x28419e832701ae) (w 0x1cc00b8025001e 0xb3c0608118802f 0x3b404e8095011a 0x1c4103820b010a)))) (q (q (q (w 0x4141d783b1000e 0xba406b83ad02b2 0xc4c00582c70142 0x5c00780c5066a) (w 0x31c06f40078526 0x2740cd808d04b2 0x1c4216820b0066 0x4141d783b100ee)) (q (w 0xb1c06b83ad02b2 0x31419a83130016 0x1c0878017001e 0x640b383a6800f) (w 0x54097815f02d2 0x1c4216844f04c2 0x5641d783b1076e 0xb1c0508327075a))) (q (q (w 0xc6406283130016 0x1c00b800f019e 0xed200ac01d000f 0x774037401783ca) (w 0xec420281c901d6 0x1fa012c0a105d2 0x941db8229021a 0x7b404b80ed06ee)) (q (w 0xec405784050316 0x1c0fe80d7075e 0x54050832705d2 0x960d38007801e) (w 0x7ca019c1f7000d 0xf6028805303a2 0x9840b48033002e 0xc9c1d783b1076e))))) (q (q (q (q (w 0x9400380a1068a 0x6f2003c015001e 0xe401f8409003e 0x5605083ab076a) (w 0x7e200bc0070145 0x35c00a8017003a 0x3fa00ac3b1001e 0x2e41d68361029a)) (q (w 0xed40e481c1003a 0x41bb401f81ae 0x12c0e181d10752 0x7c000c01703f2) (w 0x541d8800f000e 0xedc1ba8132802b 0x3c1d783b1002a 0x5405781e8802b))) (q (q (w 0x7740d1401f8762 0x340ca80eb06ee 0x1c00f83ab015e 0x3e200fc0150762) (w 0x5e40bb8345019a 0x7b405782a50142 0xeac00f83b70452 0xec400783af000e)) (q (w 0x41da401f802a 0xec4007800703da 0x62a000c01f002a 0xec400a800106ea) (w 0x81c14b813e8003 0xc419383b5008a 0xeb41d380a1002e 0xa4c00e813b03f2)))) (q (q (q (w 0x40fb83b1001e 0x92c13680ba800f 0x81c1bd80d1004e 0xcf419383b50392) (w 0x61c04340158142 0x63400a803d0126 0x52c0178107023a 0xe9c09880d306c2)) (q (w 0x7dc06b83ad0276 0xebc1d883b70452 0x3c00380a1064e 0x1e00e8001021e) (w 0x3d200ac1f70001 0x2400b80b104d2 0x400a8007021e 0xed2004c00f03f2))) (q (q (w 0xc9c0b48061007a 0xedc0508229054a 0x3c1d783ad0012 0xec400380af0002) (w 0x87409e4009802a 0xac069801b02ea 0xd841398052802f 0xebc11f83a7002e)) (q (w 0xc9c00483b1000e 0xbfc00582c70142 0x3c000801501b6 0xf411f803a802f) (w 0x5c1db82a502d2 0x1c05780150012 0x3c1d783b10002 0x492003c1270003))))))))) (q (q (q (q (q (w 0xa405e808d0156 0x10c17b83af02b2 0x91400783ad00e2 0x2c17280f30002) (w 0x2a405380cf0632 0x19c1d340098382 0x8cc00440158092 0x1c00082930756)) (q (w 0x35c09c80008013 0x6e40dd80150012 0x29c05483ab013e 0x9e40e08111061e) (w 0x261da80f3000e 0x40ac82350025 0x76c0fb80088027 0x22c05381148013))) (q (q (w 0x40408481ce802b 0x9140ac80d90222 0x1c413e82930002 0x5406283350626) (w 0xeb4004800b058e 0x7e4051800f075e 0x1c1198009001e 0x260ed81f70002)) (q (w 0x5e00480e30769 0x11c080810b039d 0x31418980a105d2 0x3b40778212803b) (w 0xedc0388015003a 0x9141d78159075a 0xc4c00582c70002 0x1c0078009018a)))) (q (q (q (w 0x4a004c01704fa 0x1c00780c50626 0x30a003c009021e 0x3c00381f901ae) (w 0xe5c000c0010466 0xd8407d8068800f 0x13c23580650762 0x2401b80fa8013)) (q (w 0x261d883ab001a 0xfc07d803506c1 0xec41da8009001a 0x1c09d80230142) (w 0x2611a80070342 0x22006c0ad06c1 0x862002c007000a 0x1405b40098206))) (q (q (w 0x141d3400f81c2 0x3e00783aa8027 0xe9c1d6805d06c1 0x67200ac005076a) (w 0x52200bc12b00da 0x76c1ba811101d6 0x26a00ec00f000e 0x74007840d00ea)) (q (w 0x2e415d400f800e 0xe9c1b083b7075e 0x35421f401d800a 0x2bc0df401f88ba) (w 0x9ec14280190042 0x1ac02c814500be 0xe5c0878051000a 0x14419d8001001e))))) (q (q (q (q (w 0x10340078001072e 0x5200cc001072e 0x5600c80dd0332 0x3c1cb80510675) (w 0x7c400740198002 0x106401640218032 0x3f40018239003a 0x14401b8285080e)) (q (w 0x41cb80150042 0x640268019001e 0x1541b54003801e 0xe001800f0032) (w 0x7dc00c80090099 0x3c1cb80510006 0x2609380038002 0x3e01a81bd013d))) (q (q (w 0xac07280f70021 0x2b40b980a5016a 0x141d383610036 0x2841748279059a) (w 0x16c022800b058e 0xed41d5800f000a 0x10d40b7400b8012 0x76c005400f8082)) (q (w 0xdd407d81108023 0x2c00180630022 0x132008c1f70017 0x144001833b00c6) (w 0x2c0088001072e 0x2e11880028003 0x5a007c00f000d 0x4c1d483ad0262)))) (q (q (w 0x2e003800f0016 0x2a006c00d01d1 0xf8a005c00702ca 0x28a007c0410102) (w 0x2c0008003081e 0x29c06581348023 0x3a407c80bf00f6 0x441ba83b70222)) (q (w 0x49c0fb83ab074e 0x14207800f0752 0x2841a2830905d2 0x4001800b000e) (w 0x7c0068008800b 0x76c1ba808300a2 0x18001000a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2399824 : (runProg 5 (evenMask 217) (s2399824,get4 s2399824 0) p2399824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h32 h55 h59 h61 h79 h95 h96 h101 h105 h109 h119 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have u14 := (R (R (R Z3945 u29 29) u78 78) u93 93)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u3 := (R u67 Z88 67)
  have good : Claims4 f s2399824 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R Z2619 u55 55) u59 59),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨(R u82 Z998 82),Z3091,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1429,Z3706,Z1429,Z1429⟩,⟨Z2046,Z3935,Z2046,Z2046⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),(R (R Z2722 u55 55) u61 61),(R u79 (R u67 Z343 67) 79),(R u79 (R u67 Z343 67) 79)⟩,⟨(R Z1154 u55 55),(R u63 Z3246 63),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R u32 Z1631 32),Z3816,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2196 u59 59),Z4046,(R Z2196 u59 59),(R Z2196 u59 59)⟩⟩,⟨⟨(R u79 Z557 79),(R u127 (R u119 Z2850 119) 127),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1251,Z3328,Z1251,Z1251⟩,⟨(R u34 Z1810 34),Z3861,(R u34 Z1810 34),(R u34 Z1810 34)⟩,⟨Z2254,Z4110,Z2254,Z2254⟩⟩,⟨⟨(R u79 Z808 79),(R (R (R Z2964 u105 105) u123 123) u125 125),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R Z1367 u59 59),Z3572,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R Z1979 u55 55),(R (R Z3902 u29 29) u93 93),(R Z1979 u55 55),(R Z1979 u55 55)⟩,⟨(R u110 Z2369 110),Z4155,(R u110 Z2369 110),(R u110 Z2369 110)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z2653,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1023,Z3113,Z1023,Z1023⟩,⟨(R u32 (R u14 Z1512 14) 32),Z3758,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2074,Z3939,Z2074,Z2074⟩⟩,⟨⟨(R u1 Z420 1),Z2755,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1187 32),(R u63 Z3267 63),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u98 Z1735 98),Z3827,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R (R (R Z2222 u105 105) u111 111) u123 123),(R (R Z4054 u29 29) u93 93),(R (R (R Z2222 u105 105) u111 111) u123 123),(R (R (R Z2222 u105 105) u111 111) u123 123)⟩⟩,⟨⟨Z613,Z2878,Z613,Z613⟩,⟨(R u18 Z1299 18),Z3341,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u98 Z1827 98),Z3875,(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨Z2262,Z4115,Z2262,Z2262⟩⟩,⟨⟨(R u82 Z906 82),Z2972,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3614,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2011,Z3912,Z2011,Z2011⟩,⟨(R Z2458 u46 46),Z4160,(R Z2458 u46 46),(R Z2458 u46 46)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z2671 u50 50),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1048 u17 17) u29 29),(R (R Z3122 u123 123) u128 128),(R (R Z1048 u17 17) u29 29),(R (R Z1048 u17 17) u29 29)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3763,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u34 Z2131 34),Z4030,(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩,⟨⟨Z522,(R u127 (R u119 Z2834 119) 127),Z522,Z522⟩,⟨Z1192,(R u63 (R u32 Z3271 32) 63),Z1192,Z1192⟩,⟨Z1763,Z3832,Z1763,Z1763⟩,⟨Z2229,(R (R Z4061 u29 29) u93 93),Z2229,Z2229⟩⟩,⟨⟨Z777,(R Z2884 u55 55),Z777,Z777⟩,⟨(R u82 Z1323 82),Z3493,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1839 98),Z3882,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨Z2268,Z4121,Z2268,Z2268⟩⟩,⟨⟨Z935,(R Z2991 u50 50),Z935,Z935⟩,⟨(R u32 Z1400 32),Z3619,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2019,Z3917,Z2019,Z2019⟩,⟨(R u110 Z2474 110),Z4167,(R u110 Z2474 110),(R u110 Z2474 110)⟩⟩⟩,⟨⟨⟨Z300,(R Z2696 u114 114),Z300,Z300⟩,⟨(R u18 Z1089 18),(R (R Z3200 u46 46) u61 61),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u32 Z1623 32),Z3803,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u110 (R u98 Z2161 98) 110),Z4038,(R u110 (R u98 Z2161 98) 110),(R u110 (R u98 Z2161 98) 110)⟩⟩,⟨⟨(R u79 Z545 79),(R u127 (R u119 Z2843 119) 127),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u32 Z1202 32),Z3317,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1789,Z3848,Z1789,Z1789⟩,⟨Z2235,Z4103,Z2235,Z2235⟩⟩,⟨⟨(R u32 Z794 32),(R (R Z2938 u59 59) u61 61),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨Z1343,Z3524,Z1343,Z1343⟩,⟨(R u34 Z1917 34),Z3886,(R u34 Z1917 34),(R u34 Z1917 34)⟩,⟨(R u110 (R u109 Z2357 109) 110),Z4137,(R u110 (R u109 Z2357 109) 110),(R u110 (R u109 Z2357 109) 110)⟩⟩,⟨⟨(R u67 Z963 67),(R Z3016 u114 114),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R u32 Z1412 32),Z3641,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2028,Z3928,Z2028,Z2028⟩,(R (R (R Z2537 u81 81) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z2620 u55 55) u59 59),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u82 Z1000 82),(R Z3093 u59 59),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1430,Z3716,Z1430,Z1430⟩,⟨Z2052,Z3936,Z2052,Z2052⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),(R (R Z2726 u55 55) u61 61),(R u79 (R u67 Z344 67) 79),(R u79 (R u67 Z344 67) 79)⟩,⟨(R Z1155 u55 55),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R u32 Z1632 32),Z3817,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R (R Z2217 u105 105) u111 111) u123 123),Z4048,(R (R (R Z2217 u105 105) u111 111) u123 123),(R (R (R Z2217 u105 105) u111 111) u123 123)⟩⟩,⟨⟨(R u67 Z558 67),(R u127 (R u119 Z2852 119) 127),(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u93 93),Z3333,(R (R (R Z1282 u73 73) u81 81) u93 93),(R (R (R Z1282 u73 73) u81 81) u93 93)⟩,⟨(R u34 Z1811 34),Z3866,(R u34 Z1811 34),(R u34 Z1811 34)⟩,⟨Z2255,Z4111,Z2255,Z2255⟩⟩,⟨⟨(R u79 Z810 79),Z2965,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3575,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z1982 u55 55),Z3906,(R Z1982 u55 55),(R Z1982 u55 55)⟩,⟨(R u63 Z2388 63),Z4156,(R u63 Z2388 63),(R u63 Z2388 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z2654,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1027,(R (R Z3118 u123 123) u128 128),Z1027,Z1027⟩,⟨(R u32 Z1513 32),Z3759,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2089 u33 33) u45 45),(R (R Z4018 u29 29) u93 93),(R (R Z2089 u33 33) u45 45),(R (R Z2089 u33 33) u45 45)⟩⟩,⟨⟨(R u1 Z421 1),Z2767,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1189,(R u63 (R u32 Z3268 32) 63),Z1189,Z1189⟩,⟨(R u98 Z1736 98),Z3828,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2223,(R (R Z4056 u29 29) u93 93),Z2223,Z2223⟩⟩,⟨⟨Z616,(R Z2880 u55 55),Z616,Z616⟩,⟨(R u18 Z1303 18),Z3357,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u98 Z1828 98),Z3879,(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨Z2265,Z4118,Z2265,Z2265⟩⟩,⟨⟨(R u82 Z907 82),Z2977,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1394,Z3615,Z1394,Z1394⟩,⟨Z2013,Z3914,Z2013,Z2013⟩,⟨(R Z2459 u46 46),Z4162,(R Z2459 u46 46),(R Z2459 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z2673 u50 50),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u93 93),Z3177,(R (R (R Z1074 u69 69) u81 81) u93 93),(R (R (R Z1074 u69 69) u81 81) u93 93)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3787,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R u110 (R u98 Z2154 98) 110),Z4032,(R u110 (R u98 Z2154 98) 110),(R u110 (R u98 Z2154 98) 110)⟩⟩,⟨⟨Z528,(R u127 (R u119 Z2837 119) 127),Z528,Z528⟩,⟨(R u32 Z1197 32),(R u63 Z3272 63),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1777,Z3835,Z1777,Z1777⟩,⟨Z2230,(R (R Z4062 u29 29) u93 93),Z2230,Z2230⟩⟩,⟨⟨(R u32 (R u14 Z789 14) 32),Z2912,(R u32 (R u14 Z789 14) 32),(R u32 (R u14 Z789 14) 32)⟩,⟨(R u82 Z1328 82),Z3495,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R Z1877 u33 33) u45 45),Z3883,(R (R Z1877 u33 33) u45 45),(R (R Z1877 u33 33) u45 45)⟩,⟨Z2269,Z4122,Z2269,Z2269⟩⟩,⟨⟨Z948,Z2992,Z948,Z948⟩,⟨(R u32 Z1401 32),Z3620,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2020,Z3922,Z2020,Z2020⟩,(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨⟨Z310,Z2700,Z310,Z310⟩,⟨Z1129,(R (R Z3201 u46 46) u61 61),Z1129,Z1129⟩,⟨(R u32 Z1628 32),Z3806,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2185,Z4039,Z2185,Z2185⟩⟩,⟨⟨(R u67 Z546 67),(R u127 (R u119 Z2846 119) 127),(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1235,Z3318,Z1235,Z1235⟩,⟨(R u67 Z1790 67),Z3854,(R u67 Z1790 67),(R u67 Z1790 67)⟩,⟨Z2240,Z4105,Z2240,Z2240⟩⟩,⟨⟨Z795,(R (R (R Z2959 u105 105) u123 123) u125 125),Z795,Z795⟩,⟨(R Z1363 u59 59),Z3540,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u110 (R u98 Z1942 98) 110),Z3895,(R u110 (R u98 Z1942 98) 110),(R u110 (R u98 Z1942 98) 110)⟩,⟨(R u110 (R u109 Z2358 109) 110),Z4139,(R u110 (R u109 Z2358 109) 110),(R u110 (R u109 Z2358 109) 110)⟩⟩,⟨⟨(R u18 Z981 18),(R Z3017 u114 114),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u32 Z1413 32),Z3670,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2031,Z3929,Z2031,Z2031⟩,(R (R (R Z2538 u81 81) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z2647,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u82 Z1007 82),(R Z3094 u59 59),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R Z1441 u96 96),Z3722,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2054,Z3937,Z2054,Z2054⟩⟩,⟨⟨Z377,(R (R Z2751 u101 101) u125 125),Z377,Z377⟩,⟨(R Z1176 u95 95),(R u63 Z3265 63),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u34 Z1723 34),Z3823,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R (R Z2218 u105 105) u111 111),Z4049,(R (R Z2218 u105 105) u111 111),(R (R Z2218 u105 105) u111 111)⟩⟩,⟨⟨Z565,Z2859,Z565,Z565⟩,⟨(R (R (R Z1286 u73 73) u81 81) u93 93),Z3335,(R (R (R Z1286 u73 73) u81 81) u93 93),(R (R (R Z1286 u73 73) u81 81) u93 93)⟩,⟨(R u34 Z1814 34),Z3873,(R u34 Z1814 34),(R u34 Z1814 34)⟩,⟨Z2256,Z4112,Z2256,Z2256⟩⟩,⟨⟨(R u79 Z812 79),Z2966,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3579,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z1983 u55 55),Z3907,(R Z1983 u55 55),(R Z1983 u55 55)⟩,⟨(R u63 Z2390 63),Z4157,(R u63 Z2390 63),(R u63 Z2390 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z2664,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1039,(R (R Z3119 u123 123) u128 128),Z1039,Z1039⟩,⟨(R u32 Z1515 32),Z3760,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u34 Z2119 34),Z4022,(R u34 Z2119 34),(R u34 Z2119 34)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z2768,(R (R (R Z510 u66 66) u73 73) u78 78),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨(R u32 Z1190 32),(R u63 Z3269 63),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3829,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2224,(R (R Z4059 u29 29) u93 93),Z2224,Z2224⟩⟩,⟨⟨(R u79 (R u77 Z751 77) 79),(R Z2881 u55 55),(R u79 (R u77 Z751 77) 79),(R u79 (R u77 Z751 77) 79)⟩,⟨(R u18 Z1306 18),Z3397,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u98 Z1836 98),Z3880,(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨Z2266,Z4119,Z2266,Z2266⟩⟩,⟨⟨Z917,Z2978,Z917,Z917⟩,⟨(R u32 Z1395 32),Z3616,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2014,Z3915,Z2014,Z2014⟩,⟨Z2460,Z4164,Z2460,Z2460⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z2681,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u18 Z1081 18),(R (R Z3198 u46 46) u61 61),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u63 Z1571 63),Z3789,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u98 Z2157 98),Z4033,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),(R u127 (R u119 Z2840 119) 127),(R u79 (R u67 Z543 67) 79),(R u79 (R u67 Z543 67) 79)⟩,⟨(R u32 Z1199 32),(R u63 (R u32 Z3273 32) 63),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u67 Z1779 67),Z3837,(R u67 Z1779 67),(R u67 Z1779 67)⟩,⟨Z2231,(R (R Z4063 u29 29) u93 93),Z2231,Z2231⟩⟩,⟨⟨(R u32 (R u14 Z791 14) 32),(R (R Z2933 u59 59) u61 61),(R u32 (R u14 Z791 14) 32),(R u32 (R u14 Z791 14) 32)⟩,⟨(R u82 Z1329 82),Z3496,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u34 Z1906 34),Z3884,(R u34 Z1906 34),(R u34 Z1906 34)⟩,⟨Z2271,Z4123,Z2271,Z2271⟩⟩,⟨⟨(R u67 Z951 67),Z2994,(R u67 Z951 67),(R u67 Z951 67)⟩,⟨Z1404,Z3635,Z1404,Z1404⟩,⟨Z2021,Z3923,Z2021,Z2021⟩,Z2488⟩⟩,⟨⟨⟨(R u79 (R u67 Z331 67) 79),Z2710,(R u79 (R u67 Z331 67) 79),(R u79 (R u67 Z331 67) 79)⟩,⟨(R Z1151 u55 55),(R u63 Z3235 63),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u32 Z1629 32),Z3810,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2191 u59 59),Z4044,(R Z2191 u59 59),(R Z2191 u59 59)⟩⟩,⟨⟨(R u79 (R u67 Z555 67) 79),(R u127 (R u119 Z2847 119) 127),(R u79 (R u67 Z555 67) 79),(R u79 (R u67 Z555 67) 79)⟩,⟨Z1239,Z3325,Z1239,Z1239⟩,⟨Z1799,Z3858,Z1799,Z1799⟩,⟨Z2242,Z4108,Z2242,Z2242⟩⟩,⟨⟨(R u32 Z796 32),(R (R Z2960 u123 123) u125 125),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R Z1364 u59 59),Z3542,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z1958,Z3900,Z1958,Z1958⟩,⟨(R u110 (R u109 Z2363 109) 110),Z4153,(R u110 (R u109 Z2363 109) 110),(R u110 (R u109 Z2363 109) 110)⟩⟩,⟨⟨(R u18 Z983 18),Z3071,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1423,Z3680,Z1423,Z1423⟩,⟨Z2039,Z3931,Z2039,Z2039⟩,Z2594⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z2652,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u82 Z1011 82),(R Z3096 u59 59),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1446 u96 96),Z3756,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2055,Z3938,Z2055,Z2055⟩⟩,⟨⟨Z378,Z2753,Z378,Z378⟩,⟨(R u32 Z1184 32),(R u63 Z3266 63),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3826,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R Z4053 u29 29) u93 93),(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R (R Z2219 u105 105) u111 111) u123 123)⟩⟩,⟨⟨Z610,Z2872,Z610,Z610⟩,⟨(R u18 Z1297 18),Z3339,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u98 Z1826 98),Z3874,(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨Z2261,Z4113,Z2261,Z2261⟩⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2971,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3613,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z2006 u101 101) u111 111),Z3909,(R (R Z2006 u101 101) u111 111),(R (R Z2006 u101 101) u111 111)⟩,⟨(R u63 Z2399 63),Z4158,(R u63 Z2399 63),(R u63 Z2399 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z2665,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z1044 u17 17) u29 29),(R (R Z3120 u123 123) u128 128),(R (R Z1044 u17 17) u29 29),(R (R Z1044 u17 17) u29 29)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z3762,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u34 Z2125 34),Z4023,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨Z512,(R Z2779 u50 50),Z512,Z512⟩,⟨(R u32 Z1191 32),(R u63 Z3270 63),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1746,Z3830,Z1746,Z1746⟩,⟨Z2228,(R (R Z4060 u29 29) u93 93),Z2228,Z2228⟩⟩,⟨⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R Z2883 u55 55),(R (R (R u79 Z775 79) u95 95) u111 111),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u82 Z1316 82),Z3488,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1837 98),Z3881,(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨Z2267,Z4120,Z2267,Z2267⟩⟩,⟨⟨Z926,(R Z2989 u50 50),Z926,Z926⟩,⟨(R u32 Z1399 32),Z3617,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2017,Z3916,Z2017,Z2017⟩,⟨(R Z2461 u46 46),Z4165,(R Z2461 u46 46),(R Z2461 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z2690,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z1082 18),(R Z3199 u61 61),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u32 Z1618 32),Z3800,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u110 (R u98 Z2160 98) 110),(R (R Z4034 u29 29) u93 93),(R u110 (R u98 Z2160 98) 110),(R u110 (R u98 Z2160 98) 110)⟩⟩,⟨⟨(R u79 Z544 79),(R u127 (R u119 Z2841 119) 127),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u32 Z1200 32),(R u63 (R u32 Z3274 32) 63),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1780,Z3847,Z1780,Z1780⟩,⟨Z2233,(R (R Z4064 u29 29) u93 93),Z2233,Z2233⟩⟩,⟨⟨(R u32 (R u14 Z793 14) 32),(R (R Z2934 u59 59) u61 61),(R u32 (R u14 Z793 14) 32),(R u32 (R u14 Z793 14) 32)⟩,⟨Z1341,Z3517,Z1341,Z1341⟩,⟨(R u34 Z1911 34),Z3885,(R u34 Z1911 34),(R u34 Z1911 34)⟩,⟨(R u110 (R u109 Z2356 109) 110),Z4135,(R u110 (R u109 Z2356 109) 110),(R u110 (R u109 Z2356 109) 110)⟩⟩,⟨⟨(R u67 Z960 67),Z3003,(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R u32 Z1407 32),Z3639,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2025,(R (R Z3924 u29 29) u93 93),Z2025,Z2025⟩,Z2499⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R Z2721 u55 55) u61 61),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1153 u55 55),(R u63 Z3236 63),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u32 Z1630 32),Z3813,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2195 u59 59),Z4045,(R Z2195 u59 59),(R Z2195 u59 59)⟩⟩,⟨⟨(R u79 (R u67 Z556 67) 79),(R u127 (R u119 Z2849 119) 127),(R u79 (R u67 Z556 67) 79),(R u79 (R u67 Z556 67) 79)⟩,⟨Z1245,Z3327,Z1245,Z1245⟩,⟨(R u34 Z1802 34),Z3860,(R u34 Z1802 34),(R u34 Z1802 34)⟩,⟨Z2250,Z4109,Z2250,Z2250⟩⟩,⟨⟨(R u32 Z797 32),(R (R (R Z2961 u105 105) u123 123) u125 125),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R Z1366 u59 59),Z3543,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z1971,Z3901,Z1971,Z1971⟩,⟨(R u110 Z2367 110),Z4154,(R u110 Z2367 110),(R u110 Z2367 110)⟩⟩,⟨⟨(R u18 Z985 18),Z3086,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1428,Z3686,Z1428,Z1428⟩,⟨Z2042,Z3934,Z2042,Z2042⟩,(R (R Z2616 u55 55) u59 59)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2399824 ok2399824)
