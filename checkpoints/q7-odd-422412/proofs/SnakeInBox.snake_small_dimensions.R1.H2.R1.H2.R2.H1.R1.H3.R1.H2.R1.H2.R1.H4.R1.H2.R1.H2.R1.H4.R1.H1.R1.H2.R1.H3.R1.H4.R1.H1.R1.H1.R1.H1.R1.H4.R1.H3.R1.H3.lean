import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2568800 : Store4 := (node (node (node (node (node (lf 155655) (lf 7181017131) (lf 128657491845258) (lf 132506722107568)) (node (lf 14027202701) (lf 102816485367955) (lf 14564368595) (lf 3277077)) (node (lf 119307280507017) (lf 101717107875993) (lf 120960977617050) (lf 105563317338136)) (node (lf 270365) (lf 12953460897) (lf 66528037642343) (lf 117660227125306))) (node (node (lf 10134610055) (lf 7315234859) (lf 14832738445) (lf 133605831098546)) (node (lf 10403094675) (lf 7852204085) (lf 48384350765126) (lf 3244337)) (node (lf 6107144219) (lf 33539064422427) (lf 121510733389981) (lf 10469531676)) (node (lf 1400995) (lf 125358554317000) (lf 136905372803241) (lf 131954281152576))) (node (node (lf 2885902347) (lf 393258) (lf 16174948553) (lf 2039929)) (node (lf 117108525703317) (lf 30239992635415) (lf 5973401673) (lf 3342661)) (node (lf 981886983818403986) (lf 4362575931) (lf 106994141352965631956762658) (lf 1335363)) (node (lf 3691323431) (lf 5436416071) (lf 129758144512170) (lf 133055269191766))) (node (node (lf 11610988683) (lf 132504104607913) (lf 133605361361107) (lf 7852499005)) (node (lf 100615582834835) (lf 35737953558553) (lf 136903761928345) (lf 3178857)) (node (lf 121508719730837) (lf 864795044787683500) (lf 57731273482311) (lf 16643981347)) (node (lf 7046766631) (lf 1663051) (lf 1067481769849749676) (lf 16242221170)))) (node (node (node (lf 1335431) (lf 7181000715) (lf 7315497035) (lf 64329148424243)) (node (lf 936845489046913160) (lf 133602945163411) (lf 14832836821) (lf 3178789)) (node (lf 119307280490633) (lf 136902151184565) (lf 6241869909) (lf 10201374744)) (node (lf 4362346525) (lf 680003) (lf 66527500754985) (lf 126456320278586))) (node (node (lf 13355901063) (lf 7315365933) (lf 655434) (lf 66528306159669)) (node (lf 12013723795) (lf 12148170901) (lf 119311441748167) (lf 3326259)) (node (lf 6107127819) (lf 32989308600346) (lf 121510263619740) (lf 15369207836)) (node (lf 10773348927599370633250) (lf 56630687899719) (lf 8855486620552901755048) (lf 14630469699))) (node (node (lf 10403029131) (lf 4362477613) (lf 63227757764691) (lf 66527500640313)) (node (lf 1677910035) (lf 30239925518358) (lf 5973385241) (lf 3244363)) (node (lf 51131384569883) (lf 35738221977629) (lf 1089997568963535010) (lf 14631067738)) (node (lf 6912663591) (lf 7047094345) (lf 1941613) (lf 126458467762266))) (node (node (lf 11611119757) (lf 1466419) (lf 133605092909203) (lf 7785381948)) (node (lf 118209782161559) (lf 35737953542169) (lf 1117012018962432152) (lf 3244397)) (node (lf 8117414157133615939732) (lf 1532087) (lf 57181517660198) (lf 12214362166)) (node (lf 11879653543) (lf 7181393995) (lf 62129722695729) (lf 131956831289446)))) (node (node (node (lf 89070240874630) (lf 129205167038635) (lf 14027432139) (lf 63779392602162)) (node (lf 1204243) (lf 8929043885775664726162) (lf 14832803989) (lf 3309861)) (node (lf 7969714099905612644488) (lf 136902151184537) (lf 6241869901) (lf 131951596797976)) (node (lf 12953329821) (lf 827477) (lf 108807751456828358694338600) (lf 136351925076026))) (node (node (lf 13490004103) (lf 12685025453) (lf 663629) (lf 112434528969722038816768052)) (node (lf 14161436819) (lf 16443187381) (lf 118761685926086) (lf 3326265)) (node (lf 102814874558611) (lf 12550824107) (lf 5973352481) (lf 133051376877596)) (node (lf 1417385) (lf 56630687883271) (lf 59930565173291) (lf 16107044931))) (node (node (lf 11476787339) (lf 7583834161) (lf 63227757748243) (lf 66527433523256)) (node (lf 47832447000599) (lf 12282388631) (lf 66526426767385) (lf 3277139)) (node (lf 103914386186389) (lf 95507501207548606221221916) (lf 860261) (lf 15435874339)) (node (lf 127005875314855) (lf 15638012103) (lf 7584194637) (lf 136354072559706))) (node (node (lf 9597722761) (lf 32439284424723) (lf 1089988771796639890) (lf 3195139)) (node (lf 963853893275631750) (lf 66524816023577) (lf 50583642456090) (lf 3252619)) (node (lf 2214813719) (lf 35737953509409) (lf 128108608643239) (lf 15369420854)) (node (lf 12416589993) (lf 99740291233316286277107722) (lf 62129655578672) (lf 133056611369066)))) (node (node (node (lf 9597689991) (lf 1053936882281627786) (lf 14832771277) (lf 133605898215603)) (node (lf 3422773267) (lf 3825639475) (lf 48934106587207) (lf 3309863)) (node (lf 1269787) (lf 9150418326558640242840) (lf 761933) (lf 10940022812)) (node (lf 352291) (lf 1876169) (lf 132506789404841) (lf 12885729344))) (node (node (lf 13490266249) (lf 15906218125) (lf 925777) (lf 136905641074869)) (node (lf 10182981059645284720658) (lf 9002857885867424759956) (lf 118211594469526) (lf 3178821)) (node (lf 120409073885339) (lf 1548349) (lf 5906235424) (lf 12482723875)) (node (lf 1876141) (lf 127008023044231) (lf 58830449360938) (lf 15369683030))) (node (node (lf 13624500363) (lf 12953460909) (lf 102158438020455122562727954) (lf 136905573990584)) (node (lf 5838659591) (lf 1515577) (lf 136903762043081) (lf 3318163)) (node (lf 121508719730843) (lf 103916399665309) (lf 1908965) (lf 16107044899)) (node (lf 1035927981061849222) (lf 15638143177) (lf 132507057873069) (lf 15705350250))) (node (node (lf 14027202703) (lf 92487031301390908245950482) (lf 6241820755) (lf 3293443)) (node (lf 101715094462613) (lf 101717107974297) (lf 121510733439131) (lf 10200834072)) (node (lf 213014) (lf 35737886392352) (lf 1044962122311188646) (lf 133053121708086)) (node (lf 15637749897) (lf 129207314768011) (lf 132506990739664) (lf 136355683172466))))) (node (node (node (node (lf 9518817198302440800262) (lf 58827831877675) (lf 1679437) (lf 1085497268139327664)) (node (lf 14027202721) (lf 133603213615283) (lf 14832804051) (lf 3211543)) (node (lf 119309428007063) (lf 136901614297257) (lf 120960977551514) (lf 10201096216)) (node (lf 4362346521) (lf 869298094524989600) (lf 62129454243913) (lf 119859250413626))) (node (node (lf 11208351879) (lf 4094042157) (lf 8707854109071898132620) (lf 2007157)) (node (lf 12013707411) (lf 7852236853) (lf 48384350765078) (lf 3162419)) (node (lf 3959644179) (lf 32439015923739) (lf 121510666338508) (lf 117658213859356)) (node (lf 1466531) (lf 1630279) (lf 132506789159081) (lf 133053792796736))) (node (node (lf 5033385995) (lf 393254) (lf 131955422757064) (lf 66528306077785)) (node (lf 954862087250813074) (lf 30790016974886) (lf 8120901719) (lf 3211591)) (node (lf 981886983818403978) (lf 4094124085) (lf 106994141370980030466244642) (lf 14362001443)) (node (lf 6912548903) (lf 5973286983) (lf 129758144315562) (lf 136353804124246))) (node (node (lf 95118293049483) (lf 16174686377) (lf 120410819158163) (lf 7315628093)) (node (lf 118207768879251) (lf 66524816023607) (lf 1117012018962530504) (lf 3211625)) (node (lf 121508719730829) (lf 851282596235411612) (lf 57731273482279) (lf 16644333688)) (node (lf 3825606697) (lf 6107537483) (lf 1080994217999302828) (lf 16643981413)))) (node (node (node (lf 1204363) (lf 58827831861259) (lf 6241787981) (lf 63228563054643)) (node (lf 936845490254889100) (lf 133603213598867) (lf 16443449557) (lf 3195173)) (node (lf 119309428007061) (lf 136901614280857) (lf 6241869901) (lf 15369175064)) (node (lf 4362346521) (lf 811075) (lf 66528037642313) (lf 128655343566906))) (node (node (lf 13356032135) (lf 11879686315) (lf 655430) (lf 7852679221)) (node (lf 14161207443) (lf 16443154611) (lf 119311441748119) (lf 3178809)) (node (lf 6107389979) (lf 32438948806682) (lf 6241853521) (lf 126454307012636)) (node (lf 1384611) (lf 6912925767) (lf 9150634525732254580904) (lf 1876035))) (node (node (lf 11476770955) (lf 7583703085) (lf 63228026200147) (lf 66528238960728)) (node (lf 1677910023) (lf 12416639155) (lf 8120901705) (lf 3293515)) (node (lf 3394471143134332141588) (lf 4362575925) (lf 1089999767986790562) (lf 1876003)) (node (lf 6912532487) (lf 7047159881) (lf 7584194667) (lf 128657491050586))) (node (node (lf 13758603405) (lf 32439284441139) (lf 133605361344659) (lf 7248511036)) (node (lf 118209782145171) (lf 66524816023605) (lf 1117012018828214424) (lf 3309933)) (node (lf 8117414157133615939724) (lf 12886425782) (lf 57181517430822) (lf 117659958689846)) (node (lf 12416524455) (lf 6107521035) (lf 62129722499121) (lf 133056342933606)))) (node (node (node (lf 1105927) (lf 129204227498123) (lf 14832738507) (lf 63228495937586)) (node (lf 1812127763) (lf 8929061900174174208146) (lf 16443416725) (lf 3326245)) (node (lf 7969822190145161576596) (lf 136901614182553) (lf 6241869853) (lf 133051108442136)) (node (lf 12953329817) (lf 11953940565911115726914) (lf 108807751488355205353373736) (lf 12885450816))) (node (node (lf 92919001325703) (lf 15906250925) (lf 7583965261) (lf 136905641320661)) (node (lf 7748434236364146507923) (lf 12685058197) (lf 118761685926038) (lf 3244349)) (node (lf 120407060603027) (lf 12550824091) (lf 6174736464) (lf 136349911810076)) (node (lf 1482921) (lf 98531217821732469624815622) (lf 59380809351242) (lf 16241279043))) (node (node (lf 13624270987) (lf 62126769446957) (lf 63228026183699) (lf 136905641238745)) (node (lf 3691175955) (lf 100617327796375) (lf 103972048106303450790821912) (lf 3293523)) (node (lf 121506572230805) (lf 106115557187765) (lf 893029) (lf 15436374118)) (node (lf 127005875298439) (lf 13490512009) (lf 7584194605) (lf 15435874405))) (node (node (lf 11879440525) (lf 63225878470707) (lf 1089990970819895442) (lf 3227907)) (node (lf 963870385950048390) (lf 94298575369917379513745432) (lf 50583642390554) (lf 3187075)) (node (lf 2147696662) (lf 35738154893360) (lf 128108608413863) (lf 126456051843126)) (node (lf 11879653513) (lf 129207314784459) (lf 62129655382064) (lf 136355146301546)))) (node (node (node (lf 10134560903) (lf 1417261) (lf 15906513101) (lf 134156727894226)) (node (lf 5570256915) (lf 4094074931) (lf 48934106587159) (lf 3162411)) (node (lf 1946378259) (lf 1531963) (lf 6241755165) (lf 100066027552796)) (node (lf 417827) (lf 1745101) (lf 136904835915977) (lf 15369502784))) (node (node (lf 110512261243017) (lf 8707709976289488486540) (lf 7583965261) (lf 1117027414004498644)) (node (lf 86321931657363) (lf 1499191) (lf 1777753) (lf 3195205)) (node (lf 120409073868947) (lf 35738222026805) (lf 1859683) (lf 12483584058)) (node (lf 1876149) (lf 117661167575174) (lf 130307900334283) (lf 126458199326806))) (node (node (lf 7453250302387237781643) (lf 132504104607917) (lf 120410953392339) (lf 1121530463204868280)) (node (lf 5838921751) (lf 35737953558581) (lf 119311441666201) (lf 3162467)) (node (lf 103914654638221) (lf 103916399599773) (lf 1941733) (lf 16107462768)) (node (lf 1384489) (lf 14564270217) (lf 130307900154029) (lf 16107044965))) (node (node (lf 11879424137) (lf 92487031319405306755432466) (lf 7852433491) (lf 3326211)) (node (lf 119307280507029) (lf 136901614297269) (lf 120410684874907) (lf 10939990040)) (node (lf 1318945) (lf 12953559225) (lf 127558852591782) (lf 136351656640566)) (node (lf 8560118009301034123400) (lf 128657491853515) (lf 132506990739632) (lf 8560118009301034123400))))) (node (node (node (node (lf 1138823) (lf 3959775243) (lf 5436448843) (lf 1990771)) (node (lf 792721504878035080) (lf 133602810945683) (lf 16443416787) (lf 3244315)) (node (lf 119307817394325) (lf 136901614297241) (lf 120410617757850) (lf 117657945423896)) (node (lf 270361) (lf 581699) (lf 62129454243881) (lf 12483076154))) (node (node (lf 13355835527) (lf 3288702989) (lf 5436432455) (lf 8121131123)) (node (lf 14161191059) (lf 12416622771) (lf 48384350666774) (lf 3277107)) (node (lf 6107127827) (lf 32989308665898) (lf 121510666338460) (lf 119857237147676)) (node (lf 1859747) (lf 5839069255) (lf 136904835670185) (lf 136352327729216))) (node (node (lf 5033517067) (lf 344102) (lf 1728595) (lf 66528306077753)) (node (lf 954862087519248530) (lf 30790016974870) (lf 5973401625) (lf 3342663)) (node (lf 981886983751221386) (lf 4094124077) (lf 133606435250403) (lf 14362632278)) (node (lf 56628540153895) (lf 7047028807) (lf 1062978719843958954) (lf 14630559834))) (node (node (lf 112710479093899) (lf 16174817457) (lf 133605361377491) (lf 7785513052)) (node (lf 100615582834823) (lf 66524279136297) (lf 977398781112287384) (lf 3309929)) (node (lf 6936696433977169445004) (lf 1581243) (lf 56631493189671) (lf 102266795671606)) (node (lf 7046832169) (lf 7181279307) (lf 1974385) (lf 16644874360)))) (node (node (node (lf 1335435) (lf 90068884532266470469812234) (lf 7315529805) (lf 63779392733266)) (node (lf 936845490254889096) (lf 6863008549520194945170) (lf 14564368533) (lf 3227941)) (node (lf 119309428007049) (lf 106115288604825) (lf 761947) (lf 126454038577176)) (node (lf 10805813401) (lf 630857) (lf 66528037642281) (lf 131953878499386))) (node (node (lf 7305658333200028598407) (lf 12684992683) (lf 606278) (lf 8121131093)) (node (lf 12013756563) (lf 12685090997) (lf 119311441649815) (lf 3211577)) (node (lf 50031738707987) (lf 12685107379) (lf 6241853473) (lf 128653330300956)) (node (lf 1417379) (lf 5839052807) (lf 9150666052578913616040) (lf 15435874371))) (node (node (lf 13624254603) (lf 4362477609) (lf 63228026216531) (lf 66528238960696)) (node (lf 3691192343) (lf 101717107957911) (lf 5973286937) (lf 3342667)) (node (lf 3394471143134332092428) (lf 4362575917) (lf 1876069) (lf 1335397)) (node (lf 88859811120682653817520134) (lf 14027399367) (lf 7315742797) (lf 131956025983066))) (node (node (lf 112711552966797) (lf 63225610018867) (lf 1089990970954121427) (lf 3162371)) (node (lf 118209782145159) (lf 35737953443865) (lf 1794139) (lf 3285391)) (node (lf 8117414155484147122316) (lf 1581121) (lf 56631426072614) (lf 119858981978166)) (node (lf 11342766217) (lf 7181262859) (lf 62129454063665) (lf 136354877866086)))) (node (node (node (lf 2617434119) (lf 129205167022219) (lf 15906480331) (lf 134706483716307)) (node (lf 3422740499) (lf 8929061901273685835922) (lf 9003002018649834406036) (lf 3162407)) (node (lf 7969822190145161576584) (lf 7084382990303170461848) (lf 761941) (lf 136349643374616)) (node (lf 1335331) (lf 1679561) (lf 136905372803303) (lf 117660629778496))) (node (node (lf 11342651529) (lf 12684992653) (lf 663625) (lf 136905641320629)) (node (lf 1220629) (lf 16443220149) (lf 972895731106496662) (lf 3326269)) (node (lf 102814874558603) (lf 12550758555) (lf 6174736416) (lf 12214255651)) (node (lf 1876137) (lf 127008023060679) (lf 59380809351210) (lf 119861129461846))) (node (node (lf 11476885643) (lf 62126769446953) (lf 102157552558725185994768402) (lf 136905574121688)) (node (lf 5838659603) (lf 12282290327) (lf 136903762043093) (lf 3342675)) (node (lf 103914386186381) (lf 106115557187757) (lf 958565) (lf 15704342563)) (node (lf 819747502366670982) (lf 14564335817) (lf 110016382146554406048989228) (lf 15436914790))) (node (node (lf 14026924173) (lf 63225610002451) (lf 1744981) (lf 3260675)) (node (lf 1253401) (lf 94300641405253634983526424) (lf 50033282596890) (lf 3219847)) (node (lf 262170) (lf 35738154893344) (lf 127558852821190) (lf 128655075131446)) (node (lf 15637815465) (lf 120410282221707) (lf 62129386946608) (lf 133057014022256)))) (node (node (node (lf 11208302727) (lf 3288703019) (lf 14027432077) (lf 134156727894194)) (node (lf 5570453523) (lf 7852171315) (lf 48934106488855) (lf 3309867)) (node (lf 1946378251) (lf 33539064487979) (lf 761885) (lf 102265050841116)) (node (lf 811043) (lf 1876173) (lf 136904835915945) (lf 126456722931776))) (node (node (lf 900812294652502150) (lf 3288686631) (lf 7583965257) (lf 1103514964915290292)) (node (lf 117108257235091) (lf 31339772796951) (lf 5973401685) (lf 3260741)) (node (lf 120409073868939) (lf 35738222026797) (lf 63229100089443) (lf 12885426211)) (node (lf 1026919682631073954) (lf 126457260597382) (lf 129207851638955) (lf 128657222615126))) (node (node (lf 1207006484530044938) (lf 16174686381) (lf 133605092925651) (lf 136904768684216)) (node (lf 47832446984199) (lf 66524279136309) (lf 136903762043033) (lf 3309923)) (node (lf 103914386137229) (lf 106115557138589) (lf 2007269) (lf 16241279011)) (node (lf 3288670247) (lf 15638012041) (lf 132507057627309) (lf 16108003440))) (node (node (lf 14026907785) (lf 100617462112403) (lf 6241853525) (lf 3350935)) (node (lf 101715631349911) (lf 106115288719513) (lf 120960977617098) (lf 100065759117336)) (node (lf 2214830105) (lf 12953559217) (lf 127008761233574) (lf 105565599039546)) (node (lf 1400875) (lf 119860459298954) (lf 1085497268139327664) (lf 1400875))))) (node (node (node (node (lf 1204359) (lf 7181131819) (lf 6241755211) (lf 64329148555315)) (node (lf 936836692953890952) (lf 133603213631667) (lf 14295916693) (lf 3326235)) (node (lf 101715094446217) (lf 106115288703129) (lf 1810525) (lf 119856968712216)) (node (lf 532513) (lf 614467) (lf 66527500755017) (lf 15369453626))) (node (node (lf 11208417415) (lf 7315267629) (lf 5369315398) (lf 66528306159701)) (node (lf 10403111059) (lf 12685058227) (lf 47834259308566) (lf 3309875)) (node (lf 3959644171) (lf 32989308665882) (lf 121510666272924) (lf 10469810204)) (node (lf 434221) (lf 6912811079) (lf 9150666052579048063176) (lf 14362001475))) (node (node (lf 9597722763) (lf 1450033) (lf 50033618231379) (lf 66528305946681)) (node (lf 1237015) (lf 30790016876566) (lf 8120901717) (lf 3162443)) (node (lf 1286173) (lf 4094124061) (lf 1053968771944571042) (lf 14630469667)) (node (lf 3691307015) (lf 5973352521) (lf 129207784521898) (lf 15369715802))) (node (node (lf 112711552835723) (lf 1080969475564863656) (lf 120410953375891) (lf 7785513020)) (node (lf 118207768879239) (lf 66524279136281) (lf 1117012018962530456) (lf 3342697)) (node (lf 8117288054694580748428) (lf 1581239) (lf 57181517660230) (lf 105565330604086)) (node (lf 7046897705) (lf 58829979623499) (lf 62129722695761) (lf 128658296356966)))) (node (node (node (lf 1335443) (lf 102815948431499) (lf 7315628109) (lf 63779392733234)) (node (lf 936845490254872712) (lf 8929061901273753084066) (lf 16443482325) (lf 3260709)) (node (lf 6789122479188201341064) (lf 136902151184553) (lf 6241869909) (lf 128653061865496)) (node (lf 106113677893785) (lf 696397) (lf 108807456308923179341512744) (lf 133053390143546))) (node (node (lf 10268778631) (lf 15906218155) (lf 1712209) (lf 8121131061)) (node (lf 14161240211) (lf 12416622741) (lf 118211661586583) (lf 3309881)) (node (lf 85232590957988797898440714) (lf 12685107371) (lf 6241787937) (lf 131951865233436)) (node (lf 1482915) (lf 6912794631) (lf 1925227) (lf 15704342595))) (node (node (lf 10403045515) (lf 7583703081) (lf 50033618214931) (lf 66528238829624)) (node (lf 5838675991) (lf 12416639143) (lf 8120901657) (lf 3162451)) (node (lf 86322065875085) (lf 4362575901) (lf 827491) (lf 1876131)) (node (lf 100616656707719) (lf 14564270279) (lf 7315742765) (lf 133055537627226))) (node (node (lf 9597698182) (lf 63225878454323) (lf 981902380739747986) (lf 3187075)) (node (lf 819738705199775878) (lf 66524816023593) (lf 50583642456138) (lf 3309941)) (node (lf 8117414157133615890572) (lf 35738222010417) (lf 128108608643271) (lf 12214640694)) (node (lf 15637749927) (lf 58829979607051) (lf 62129655578704) (lf 131957099724906)))) (node (node (node (lf 4764917767) (lf 837764100167843978) (lf 13758980237) (lf 134706483585203)) (node (lf 5570224147) (lf 1482805) (lf 1761367) (lf 3211559)) (node (lf 7969822190145161560200) (lf 9150449853405433594024) (lf 6241820701) (lf 10469269532)) (node (lf 319523) (lf 1745097) (lf 132506789404873) (lf 119859653066816))) (node (node (lf 13490135177) (lf 15906349229) (lf 7583965257) (lf 134706483601589)) (node (lf 46732801187861) (lf 16443154581) (lf 118761685827734) (lf 3350935)) (node (lf 120407060603019) (lf 846779546229620890) (lf 6174670880) (lf 12215148598)) (node (lf 1482925) (lf 118210990497927) (lf 59380809154602) (lf 14362124374))) (node (node (lf 13624369291) (lf 11216124835161333661736) (lf 102158438002440724053245970) (lf 136905574121656)) (node (lf 3691175943) (lf 828762948696850582) (lf 119311441764505) (lf 3211609)) (node (lf 121506572230797) (lf 106115557187741) (lf 1876195) (lf 15704809578)) (node (lf 1035920284480454790) (lf 15638077641) (lf 132507057873101) (lf 15704342629))) (node (node (lf 11879440521) (lf 92484965266054652776169490) (lf 5973385299) (lf 3285391)) (node (lf 84122774184073) (lf 94300641436780481642561560) (lf 121510733439179) (lf 85772107743256)) (node (lf 262166) (lf 35738154827808) (lf 127558852821158) (lf 131953610063926)) (node (lf 15637881001) (lf 129206375243915) (lf 132507057856689) (lf 136355548954736)))) (node (node (node (lf 13355786375) (lf 4094009387) (lf 15906611405) (lf 134156727763122)) (node (lf 10134659219) (lf 4094107701) (lf 47834326425623) (lf 3178801)) (node (lf 3959660571) (lf 33539064487963) (lf 121510733455517) (lf 105563585773596)) (node (lf 1368227) (lf 1876181) (lf 136905372803273) (lf 128655746220096))) (node (node (lf 1138699) (lf 3221569574) (lf 16174948557) (lf 1117027413064843444)) (node (lf 99516339658901) (lf 31339772698647) (lf 66526426882133) (lf 3293509)) (node (lf 837755303000948874) (lf 35738222026781) (lf 106993846205060452603936802) (lf 12886237248)) (node (lf 1368103) (lf 1646665) (lf 129758144512202) (lf 131955757547606))) (node (node (lf 10537246859) (lf 12953460905) (lf 118211795902611) (lf 7852630109)) (node (lf 84023517546404981246148614) (lf 35737953558569) (lf 136903762026649) (lf 3342691)) (node (lf 121506572181645) (lf 106115557073053) (lf 1892455) (lf 16241680498)) (node (lf 3825541159) (lf 8560262142083443769480) (lf 1080994218402152620) (lf 16241279077))) (node (node (lf 14027071629) (lf 133602945179827) (lf 7852466261) (lf 3178765)) (node (lf 101715094462601) (lf 136902151184567) (lf 990912328639266970) (lf 102264782405656)) (node (lf 4362346525) (lf 12953526449) (lf 1908841) (lf 12482797626)) (node (lf 3959791659) (lf 128656552321162) (lf 132506990543024) (lf 3959791659))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x159a3fdc439084d 0x15a23fec3850716 0xe823ffc197033a 0x7242b6480187aa) (w 0x20163f6877b1007 0x201e2c084cf0e19 0x20263fb84cf0e21 0x15d2405c12b02e5)) (q (w 0x136c1d0480d8a8a 0x20460c38538901f 0x1e22409c5810c95 0x16b240ac7c90256) (w 0x1044400481783de 0x206e21183a09033 0xde240ec1c9047d 0xe8c250481f84a2))) (q (q (w 0x208e07384b69043 0x61c412c12b02e9 0x20a61038240904f 0x1e44415c4c30a71) (w 0x19242fa482d8f02 0x68c1458010905f 0x1a8e37986a29063 0x20ce0d482790d12)) (q (w 0xdca41ac2e30585 0xac431f48378682 0x18bc1a186669073 0xf341ea84b69077) (w 0x20fe1e683bc907b 0x614420c0cd02ed 0x2116152828c9087 0x61c423c34106e9)))) (q (q (q (w 0x212e26e865c9093 0x43a426c7450021 0x4dc008484f8602 0x214639d87830266) (w 0x4d43a4c7490021 0x214642881390262 0x4239fc73f0021 0x19f4360473b8e76)) (q (w 0x203a429c6930726 0x1194258480f89ae 0x50c005814090ab 0xe843a780108283) (w 0x1d3e13483268287 0x1f0a39bc7370021 0x215e3ca876b05c6 0x21663b584c30ef5))) (q (q (w 0x196242dc311022d 0x1bd4345485d89ba 0x1a9242fc1a90d5a 0x19de347827b0cee) (w 0x1a3e3dc87450379 0x1a4a3a2c6b90725 0x187233ec1a90cfa 0x12ca349c5570aba)) (q (w 0x15142e0486188ce 0x1efc2ca87ba90c7 0x12440b080c490cb 0x16042b548678566) (w 0x1f8c42f82f490d3 0x21ae15480c490bf 0x186a436c52102cd 0x12ca437c5570aba))))) (q (q (q (q (w 0x75a438c4d708be 0x7bc30041d7833e 0x47c395487383d2 0x157432b48758f12) (w 0xf6430048778ab2 0x8dc2e1487987aa 0x106c2f1487b845a 0x81c194487d8ab6)) (q (w 0xc62440c34710ff 0x21218cc1b1036e 0xc5a441c04b00a2 0x1f22442c1b1036e) (w 0xf7a443c76d0392 0x156c2f0488983ee 0x2236379866c9117 0x223e0d480030d12))) (q (q (w 0x912448c2010412 0x19b40014893840e 0x188c333466d8cde 0x225631286108cdf) (w 0x1c5244bc4830a51 0x1e4244cc2e105c6 0x141c332489b840e 0x6942ab8548913b)) (q (w 0x15402b85c68a93 0x14402985c6913f 0x228e2bf83de9143 0x16da452c273064d) (w 0x72416148a7840e 0x1b3e37986ce9153 0x1bcc36348ab8d72 0x22b62e5866a8d8f)))) (q (q (q (w 0x1412457c2e70f49 0x172c2f948b188ca 0x22d61a3871e9167 0x16aa45bc4890741) (w 0x22e62fc85ff03ea 0xe8245dc4fb0965 0xac431e48bd8906 0x1e7a45fc6550cba)) (q (w 0x16a2460c79d0a7a 0x230e32a865903ee 0x1ae237dc6fb0021 0x1ae61c98003111a) (w 0x22361358271111d 0x2316031835f02c9 0x22fa0d5c1ab0021 0xe82463c6550aba))) (q (q (w 0x14ec30e48c987ae 0x214e42981a89197 0xe822a3c5570a8d 0x149a01cc1b50072) (w 0x12ca292c5250736 0x203c411452788ca 0x233e247861a919b 0x1962468c4610a02)) (q (w 0x12ca469c65503ee 0x6a246ac4b9079e 0x104c28046778cee 0xa1c31048d78a0a) (w 0x236e312864e91b3 0x13c246ec50d09dd 0xfac35c48df889a 0x15c1ff48e187c6)))))) (q (q (q (q (q (w 0xdd2471c50109fa 0x107c2f048e5869e 0x12bc25684948bc3 0x239e13085fa895b) (w 0xf2474c5cb0b65 0x180201ec01f07a6 0x111c35c48eb8b2a 0x8cc2f04447889e)) (q (w 0x16e2227c6010bf2 0x17741d045e187d2 0x5ca476c8790bf6 0x116c1fe48ef823e) (w 0x143427948f18742 0xa1e143861c91e7 0x23d62c1843d0bdd 0x186c31082ab0c7d))) (q (q (w 0x23e621c85ee91ef 0x23ee0e885990aed 0x14d247ec4350a71 0x141c29a48ff8a1a) (w 0x240e28e85349203 0xe4a482c3bd0969 0x241e21886c18d82 0x1292484c02f021d)) (q (w 0x62c1ba490b81b6 0x243e1de84b0921b 0x34606882e70589 0x244625880290965) (w 0x1962489c18b0a69 0x24444874915860a 0x245e181865c921f 0x13c248cc4390be5)))) (q (q (q (w 0xeac250491b8256 0x15dc0f5865c923b 0x7442bb491f8b3a 0x9fc30e49218b3a) (w 0x5ec04749238c6a 0x249e21c8532924b 0xac1dd49298a1a 0x24b62ba892b8aee)) (q (w 0x205e2ba88170af9 0x14ca497c5950ca9 0x12d2498c4390976 0x7bc2d444b58746) (w 0x24d631186689267 0x24de31a827f0c3d 0xe4a49cc12b09e5 0x14ec30d46bf8d7e))) (q (q (w 0x15b40f085929277 0x10bc29941e18ace 0x22ae4558392927b 0x196249fc4d5121d) (w 0x4f4282494189be 0x19542bf85669287 0x251e06d82c4928b 0x12524a4c50d0a65)) (q (w 0x1641fe494b8182 0x243a4a6c5c10b7e 0x143429b494f8916 0x1fee1d587fa92a3) (w 0x17e24a9c57f0c95 0xbfc32c49558b2a 0x21ae051886a85ff 0xa4a2a3c1a50a8d))))) (q (q (q (q (w 0x67c0ea42938346 0x7660cf81d883ab 0x18f231dc55d0c75 0x6942a5463d8aba) (w 0xa460d182908a97 0x86210bc1a1042d 0x68c14a42198342 0xa3e0d1828e852b)) (q (w 0x20e2146c1a30519 0x157431f48398aba 0x169e2ac85a68c7f 0x16b22d4c5590b51) (w 0x156c2f145ad8ab2 0x177e2ad85de8bc7 0x21122d5c5590b55 0x15442c748458346))) (q (q (w 0xece1c283b28b1f 0x8321f8c38707e1 0x15442c8420d8332 0x164e2a885928b23) (w 0x9ea318c5550c61 0x66c13c427b8336 0x9de0cd827684f3 0x11622eac5530ba9)) (q (w 0xe2422a44598712 0x115e1c4845688ab 0x15020e6c1970399 0x67429f4541833a) (w 0x150e0ce85428a7f 0x20ca438c0e310e1 0x1d8442f48338336 0x22460cc889090bf)))) (q (q (q (w 0x111a470c38711c1 0x19e400144478712 0x19ee33d80028cf3 0xa338c6710005) (w 0x19d400146738ce6 0x19d634481a88007 0x6a2344c68b0351 0x1a440d4468b8d1a)) (q (w 0x1a3635d83928353 0x1b6a1c9c6bd0725 0x1bcc34a46918de6 0x1a6e379869a8d2b) (w 0x1a22338c6f50ce1 0x1bd434646898dea 0x19ce37886728d1b 0xa345c6f10d15))) (q (q (w 0x1bb41c940038dda 0x1aee36c86ca8727 0x19e235ec6d90da5 0x1b6435f46798db2) (w 0x1a1e35b86868d7f 0x1ac2354c6b70d51 0x1adc35a46b18d6e 0x19ee35b867a8d6b)) (q (w 0x420cfc19f0021 0x69400841af835e 0x6560ca8010834b 0x420d0c1a10021) (w 0x6b400841a38346 0x1ade3a08010835b 0x42365c74d0021 0x1d7c00846d38ea6))))))) (q (q (q (q (q (q (w 0x1b6e3ad80108db3 0x42376c7190021 0x1d5c00846f18ec6 0x2600481bc8023) (w 0x6f2006c00d0379 0xe2c2a0400f801e 0x14fe1c5853e837b 0x6f22a0c38b0a85)) (q (w 0x153c29f41bd8a9e 0x15062a785408a7f 0x18022a1c5570a95 0x222c11981b10b56) (w 0xb3616688448a97 0x1bce00680090345 0x17fa37ac33f06e9 0xf1c4294719883e))) (q (q (w 0x161c2c488528e83 0x1d4e33c86a68e9b 0x18823abc483119d 0x222a3adc61d090a) (w 0x1d7e2fc86010466 0x5dc06c80d50cf5 0x233e1a6867c8ec7 0x1ae24abc633125d)) (q (w 0x24ea4acc3ad074a 0x2ac237493b888a 0x2576222861e92b7 0x113a465c2691195) (w 0x91c1bb495f8b2a 0x258e2ca860112c3 0x12e24b2c4450a01 0x114c47049678772)))) (q (q (q (w 0x25a61f484ee88a7 0x178a4b5c6090cd1 0x25be2e3896d845e 0x25c61d683a511c1) (w 0x14ec4b9c6230c19 0x25de35f86e492eb 0x8a42ea86bf0dd5 0x1a24371858e8dd7)) (q (w 0x174c2e8885292f3 0x25f62e585ee92f7 0x12ca4bfc5951259 0x144c2784981888a) (w 0x28406149838242 0x12e24c2c16f02d6 0x1b0c1d94987804a 0x262645584568d87))) (q (q (w 0x193c32581e70b1d 0x263629d86129317 0x19324c7c6250cc9 0x26462c685f503c6) (w 0x11ca4c9c5cb0cc9 0x265625b84b10156 0x15d22eac6e90ba9 0x13c2374c3b50b2e)) (q (w 0x14fc3074997888a 0x266e1da85749333 0x1ba24cec3951299 0xf5c2fd499f8a8a) (w 0x1af436e49a18bfe 0x208a4d1c1bd08ae 0x99430048238772 0x269e2a288f6934b))))) (q (q (q (q (w 0x12da4d4c5450b7d 0xed42bd49ab81d2 0x102c2038426935b 0x129404b8458935f) (w 0x1b8c4c549b18942 0x22ac4d849b38d1a 0x26d615e82769157 0x26de2f982230ccd)) (q (w 0x183c306809d08a9 0x175c1f985be9373 0x26f61ae800c9377 0x21a4dfc0e70971) (w 0x3b44b349c1882e 0x27161d184b69387 0x1b9a4e3c2650705 0xb542bd49c98cfa))) (q (q (w 0xb561da859711aa 0x22c24e5c6251325 0xfe428149cd826e 0xd40fd49cf827a) (w 0x15f41e8857693a3 0x27561cb863e93a7 0x15144d484131299 0x27661dc84b693af)) (q (w 0x11c24edc0bb0165 0x1d3a4eec503015e 0x277e280861f0232 0x12824f0c34106ed) (w 0x191c33449e3888a 0xbbc12a837293cb 0x19a4317862d12f6 0x8442f149e78cd6)))) (q (q (q (w 0x17ba4f4c5c70b7e 0x26524f5c4330ba2 0x1d7a4f6c397076a 0x26024f7c3950b2e) (w 0x111430849f1818e 0x140a4fac50113e7 0xffc28149f787c2 0x238c238800b015e)) (q (w 0x148428f83a093f3 0x171c20f896c93f7 0x10bc29b496d8b7e 0x25dc2c8496392c6) (w 0x27f632f85b292ef 0x17fa4ffc51d0a6d 0xac0ea4a0184ca 0x12da501c5770aea))) (q (q (w 0x1962502c3b509b2 0xdd429a82d90976 0x19741678a02940f 0x17e2167c577123e) (w 0x282e2eb8a09887e 0x283622880d5094d 0xe82507c59f0741 0x266a508c4d909aa)) (q (w 0x3b44ec499b8b36 0x145425e85329427 0x15d41e7892c942b 0x138426f83a0942f) (w 0x286e25d85349433 0x24bc50ec48f117d 0x10644004a1f8b2a 0x167c45f48018912)))))) (q (q (q (q (q (w 0x277427e4a21872e 0x288e188865c93bb 0x26e2512c1330a01 0x7841d5842513fa) (w 0x289e2ca82ce93fb 0x28a616c826905ad 0x28ae1cb83d7117d 0x235a516c3ab0855)) (q (w 0xbec32c4a2f888a 0x28ce15a863c9463 0x18f251ac0350229 0x25f251bc5a90366) (w 0x112c2294a398872 0x28ee226891c88a7 0x1882518c6351461 0xd044b14a3d88d6))) (q (q (w 0x27be1ea89ee947f 0x13f2520c0cd02e5 0x12e2521c41f082a 0x10641d04a45818e) (w 0x292628a88aa948f 0x212525c445121d 0x14ec2e24a4d80d2 0x29462a2899a949f)) (q (w 0xe82529c545059d 0x8bc10b4a558bae 0x296631c865894af 0x196a52dc4850741) (w 0x297e3118a5d85b2 0x183a530c9fb0a05 0x2ca531c62b04da 0x189433440bd817a)))) (q (q (q (w 0x94c12a867c94cb 0x16240e2856894cf 0x29ae06d817694d3 0x18c2536c2991065) (w 0x22da318c6bf0dde 0x11fc31846ef8826 0x3ac2594a6f8546 0x18cc30d4a7188d2)) (q (w 0x199253ac45d14e7 0x17e2537c66b14de 0x16545294a77882a 0x29e60f8860094a7) (w 0x29ee1ca839b09c5 0x138a2fec5c90bf9 0x10542a54a7d87b2 0x29fe153828c8a97))) (q (q (w 0x22e253bca770ebd 0x104c45e454b8a96 0x2a063528276917b 0x16e2541c2690c25) (w 0x74c2bd420b8416 0x28962358a24950b 0x205a543c48108e5 0x1972544c57507b2)) (q (w 0x752545c59d0626 0x17b41bc4a8d83d2 0x128a2f6c5390ca2 0xd740b24a8f889a) (w 0xe8420f85f89523 0x2a56187865c9527 0x18f254bc48f1465 0x2a6e32b8a998916))))) (q (q (q (q (w 0x2a761ec81f50b59 0x2a7e317862d12f5 0x67a40bc545102d 0x1de2550c0270156) (w 0xbc43bd4aa38c3e 0x2a9e26788fe954b 0x1dea554c5450b8d 0x16344bd4aab899e)) (q (w 0x18945514aad8b16 0x133c29a4aa38c46 0x48c093867a955f 0xbac1a583749563) (w 0xdd415086689567 0x93433a4ab58696 0x4a433c4ab78492 0xba41ba4ab9824a))) (q (q (w 0x9340d44abb8676 0x3439b4abd8492 0x2a3255fc771001e 0x2455f4a8d8046) (w 0x122c240861a957f 0x11ba561c5451583 0x2bc27e4ac58902 0x33c0bb4ac78a06)) (q (w 0x256e240895a9593 0x139e273839709d1 0xd74274c771157d 0x2840b74abf86be) (w 0x15144b74acb82d6 0xf641d0496f9352 0x15145618a17159b 0x1cdc4188a3c959f)))) (q (q (q (w 0xa0c31a861c95a3 0x2b56321866495a7 0x13a249dc93b11d1 0x5d256bc307061a) (w 0x287432a4ad98242 0x2b6e139860e943b 0x22fe45f8a371185 0x12da4b9c9730ca9)) (q (w 0x140251bc4b11542 0x12da56ec3a10912 0x2a40d14adf950e 0x140c2418a4695c3) (w 0xaac1464a478a0a 0x2b96310861b15c7 0xef2573c5cf0ccd 0x12e42598ae9879e))) (q (q (w 0x2bb6232862095d7 0x119430d82ab0c41 0x87e10f888e95df 0x1194577828d0c41) (w 0x2b7646b8adc95e3 0x15d42be81ef03a9 0x2bce05d811283df 0x16fa57ac41f0bc5)) (q (w 0x2b7252bc5c714ae 0xe8257bc4b311aa 0x70c4474af9876a 0x14f43064afb8396) (w 0x2bfe139861095fb 0x1f92580c5c90b85 0x9cc1614b0390ee 0xe2c2a7888e960b)))))))) (q (q (q (q (q (q (q (w 0xf641e884b6960f 0x12cc0128ae89613 0x107c2e24ae98972 0x2712585c3f30a06) (w 0x942be49c58976 0xed425b4b0d8046 0x2c4658483a0961f 0x15da589c48308e1)) (q (w 0xd0c1924b158b2a 0x21e452a4b1784d6 0x6ec566865690f3 0x178a566c28d108a) (w 0xc540d881f10c02 0xe8440c83d90cae 0x17042e3855b1432 0x2b341988ad306ca))) (q (q (w 0x2b0430e861b0162 0x170420a85c6959b 0x7bc25483ba9633 0x6dc10b4b1b800a) (w 0x2c6c0588331051a 0x6cc1ca85d70b52 0x2c458c8331051a 0x16fc1fb82169637)) (q (w 0x21140db86571636 0x2b3458c8331051a 0x2b3630e861b0162 0x14e258dc8ff0f2d) (w 0x36c2514b1d8872 0x2c86035808e963f 0x1702591c1850e0d 0xeec0f74b258bb2)))) (q (q (q (w 0x29d423083fd000a 0x2c6459288c30742 0x1bcc42282110b8e 0x15644698659054a) (w 0x186c0588acd0caa 0x251c3df43fd8c3a 0xb641bc82510eee 0x1fec3ca4947924a)) (q (w 0xd944a387a10f3a 0x186c058884504d2 0x23a3fdc3e10c3a 0xd94584831501fa) (w 0xf5c3fd83d707ba 0x8cc1fe859b07ba 0x2c942e385c10472 0xa9437988450422))) (q (q (w 0x19542ac88d30cb2 0x187430d80b1159a 0xff621c842881fb 0x1b623fdc3410649) (w 0x251e3f0800d0012 0x1e1c00680090e75 0x120c2394a75801e 0x3c39f4acd89f2)) (q (w 0x2c9e3cd8009001a 0x2ca630e875b1071 0x1804445c41b1115 0x274c1dd4b2b8bf6) (w 0x2cbe2a2857c965b 0x2cc63ce83ab0f29 0x11ba599c5450aed 0x133c37b4b358906))))) (q (q (q (q (w 0x133c3834b378e66 0x2c242d54b398fa2 0x2cee36f81bc9613 0xffa59ec46915d5) (w 0x221ffc50511ae 0x1c9259fc309061e 0x1dca5a0c50d0a3a 0xf8c2234b438a7a)) (q (w 0xd40874b4587d6 0x2576311895c968f 0x2d26259891101dd 0x78c14f840b0e81) (w 0x199c33285ef0446 0x4dc28147418be2 0x14da5a6c3f91697 0x16042f84b4f8872))) (q (q (w 0xf344394b5184a2 0x2d4e2d185770aea 0x64c5aac0370221 0xa6404a89b496af) (w 0x2d663ad83a0936b 0x10a25adc5950bf5 0x15c09f4b5d87d2 0x2d861f484f296bf)) (q (w 0x14025b1c4410741 0x1c1de4b658272 0x16d25b3c473132a 0x14343344b69840e) (w 0xf641e7880c96d7 0x2dbe02c821696db 0x3f25b8c1f90111 0x2225b9c61d04fe)))) (q (q (q (w 0xe825bac1e903da 0x19d25bbc5d70b2e 0xb8c3264b798d46 0x2df602b814496f7) (w 0x16b25bfc53d0ad9 0x133c3824b8187ae 0x185c05882929707 0xf444874b858556)) (q (w 0xb445714b878962 0x1174259861b0152 0x21e2168c75b1582 0x197459586570916) (w 0x2b8e2d08b2a90f3 0x19720bec17d1481 0x902520c4b107a2 0x143436383f1008a))) (q (q (w 0xe1c50a85330e8a 0x17d42f985510ba2 0x10e4214842b074a 0xe141d289768d8f) (w 0x203c08b49778aa2 0x1b1a5c4c06b00f6 0x12ec363c4391166 0x2e243bb81170ed6)) (q (w 0x1dc4123826500f6 0x99436387769713 0x13a25c6c2471717 0x2e325c7c26104b6) (w 0x2e3626e876b0976 0x6045c8c11f02e9 0x1db25c9c3650eca 0x1dc44fd8b95904a)))))) (q (q (q (q (q (w 0x2e6621c8776972f 0x1db4281841702d5 0x2e5c0ba88250232 0xe545c9871b030a) (w 0xd943b2837d0702 0x1daa5c9cb8d0dfa 0x2e4c0c28a111592 0x2e365c686fd0ee2)) (q (w 0x17d25c9c25909d1 0x15fc12387770872 0x2e5e5c6837f0cba 0x2e3c2cf86390741) (w 0x197432c8771172e 0x5a25c7c37f171a 0x47c3b6871b13f6 0x1dc40ba88250232))) (q (q (w 0xadc5c7839506fa 0xdfc5c686590702 0x5e25cbc3650eca 0x2e760638b9b8232) (w 0x1bf4035811302ca 0x2e5c0c081850e36 0xe045c7837d056e 0x2e4c1bf8b8d0cb2)) (q (w 0xdfc5c6865d03ea 0x96412f84e8971b 0x2e4e05f8116971f 0x2e5e5a782650eed) (w 0x2d413486230571 0xd1c0a583270cd2 0x52e2838b96816b 0x5e25cbc5071261)))) (q (q (q (w 0x2e5c0898b9f818e 0x1ddc5c481650232 0x1bf438d8265017e 0xdfc0a581850302) (w 0x52e1c08b8f06fa 0x2d25d0c06b0741 0x2e3c1be837f0a3a 0x6041b28765023e)) (q (w 0x1bf40c28174816b 0x5a40b781191712 0xdf41bf80b50e36 0x1dda0a5c3810296) (w 0x614132837f963a 0x1c6c05f86fd099e 0x2e343bd814b016a 0xc2c5c940b5971e))) (q (q (w 0xf7408b414b9432 0x13921c0c5ab07b2 0x256a272c3950736 0x2bc56644ab8956) (w 0x2d61b380b48b57 0x2b5a499c5591265 0x130c5c142fd85fa 0x1bce00786f292b7)) (q (w 0x2c1a510c3991441 0x156c5bb4acd833a 0x290626c8a4095af 0x262247bc86f11ed) (w 0x155431849898712 0x2c1e0c489028c63 0x25da571c1b115c5 0x6ec0a549778756))))) (q (q (q (q (w 0x23b60dc88ec8297 0x2ab24bdc55312f5 0x154c54f4aad8aa2 0x2bee0cb8afa953f) (w 0x29d23a6c5510e99 0x18fc30e4a758f0e 0x844c34b778eb6 0x14003813e930f)) (q (w 0x2e261a786689707 0x24aa5c6c5070a01 0x1dda495c80d0a8a 0x14f42b44ba38b02) (w 0x15642ad85fa974b 0x2ea61de84b6974f 0x2eae2bb89d30b59 0x2eb634486ad05e5))) (q (q (w 0x2dbe2e08b6f0b7d 0x26a402c822b042d 0x27242c84baf90c6 0x272615a86568b23) (w 0x2ec62e08b190bc5 0x1fae3f585810ff1 0x24006800f0de1 0x2cb42be4bb38fca)) (q (w 0x2ed631287c0965b 0x1f825dbc8010a01 0x251a5dcc7e50c4a 0x3400786f10c4a) (w 0x6925ddcbb90012 0x155c004800d001e 0x2efe007819e977b 0x1fd25e0c4850c79)))) (q (q (q (w 0x1acc1a84bc38c4a 0x18943bd46b38d16 0x2f1e2c0864c978b 0x24425e4c4650c35) (w 0x46c33d4bcb88ca 0x32c33d411b823a 0x2f3e09c8502979b 0x19625e8c3f91285)) (q (w 0x1740a64bd3926a 0x12e41e788b680bb 0x18bc4294bd58966 0xf5c1ea865c97af) (w 0x2ec411985c097b3 0x2e362228b8c97b7 0x2576278895d0cd1 0x19aa5eecb8d0c21))) (q (q (w 0x19725efc5ff0b92 0x2f8e32b8be19532 0xb125f2c30f0b3a 0xc0c5de4be784e6) (w 0x164458430385f6 0x3c37d4be980aa 0x1c2c004870b001a 0x34004801097d7)) (q (w 0x6825f6c7d9001e 0x1c925f7c00f0012 0x5d44128bf1823e 0x2fd62ca8a0297e7) (w 0x1c125f8c12b17e1 0x1dd25fbc0db019a 0x12ca5fcc765040e 0x2abc37f4bfb818e))))))) (q (q (q (q (q (q (w 0x2ff6090871c955f 0x2ffe37f80cf0f01 0x2fdc37e80cf0ed5 0x724066870c97ef) (w 0x3c00486d29803 0x251a601c7d5001a 0x7243f64947801e 0x119457b4c058ef6)) (q (w 0xf441ec8854980f 0xf341ea88549813 0x21542b78b869817 0x30241d086ef0eae) (w 0x119428088d71162 0x30261d5842c8ddf 0x5f2606c0db058d 0x2b84259417d823e))) (q (q (w 0x15a431188ca981f 0x8fa465c64d106a 0x9441bb4c1183fa 0x24c13882c89827) (w 0x77c15081a8982b 0x39c0d04c178aaa 0x167454a4c1981c6 0x3076245863a9837)) (q (w 0x5a40b2806b0a45 0x30861e5858e983f 0x2c12611c1c10485 0x19522b1c64d0ac6) (w 0x1f9a612c55d0ab2 0x90c41487750392 0x30a60f88266984f 0xa32615c5cb16d1)))) (q (q (q (w 0x7cc1334c2d8016 0xde20f9c08b010e 0x2a42594c2f85c6 0x30ce217808a9863) (w 0x1afa61ac50702d5 0xbc44864c378a2a 0x233e1a588ce9873 0x30ee28c85150d81)) (q (w 0x30da61ec4cb11f9 0x2b542994c378a32 0xb9416e867c95ab 0x310627e87b4987f) (w 0x592621c1311099 0x7242b44c4580be 0x2ed456d4c478b02 0x2c341dd4adb8f82))) (q (q (w 0x25ea624c9d30afa 0x1b02625c4c70996 0x61c4f04c4d987e 0x30ec4f28534989f) (w 0x2acc1ba8c3d0cfa 0x115e23b845698a3 0x195a629c1270cd9 0x215c1ba4c558b2a)) (q (w 0x3166217853898af 0x16d22eac68b0ba9 0x61c1ba4c5b8b96 0x172433780fc98bb) (w 0x310262fc8630a8a 0x170a620c5070a1a 0x5ca630c5d707e6 0xc9a15ec327057a))))) (q (q (q (q (w 0x1a3a631c7b50256 0x1962632c35d06be 0x19b2633c6350612 0x47c1934c6981ae) (w 0x3ca636c34718d7 0x140c3da4c6f8176 0x19d2638c1190256 0x4644fa4c738d2a)) (q (w 0x5ba4facc63064e 0x35c0bb4c63891a 0x48c093866d18eb 0x31741bb82bd156e) (w 0x10bc4aa4c77830e 0x31dc16d8c5c98f3 0x197424588ec98ef 0x21945ad8c5510f2))) (q (q (w 0x31ee3dd87b90f7e 0x31da63ec25113c1 0x1dac3a187b70f4e 0x2da263bc7950682) (w 0x17243374c7f8a76 0x31de63b87808cdf 0x15a42b683c50b25 0x9c460a83269903)) (q (w 0x175c21f8954982b 0x1b742a08a689907 0x321633686790cea 0x6a429f862b0c1d) (w 0x24c33d86790dbe 0x2c145f381c70382 0x47c1944c8784e6 0x280a644c18f0e46)))) (q (q (q (w 0xb944474c8b8bee 0x323606980d7111f 0x2ca45bb82b50705 0x7243dd85450c3a) (w 0x9146448269048e 0x3212644c3250482 0x9ac191817901ae 0x35c16e888e990b)) (q (w 0x305464282c90586 0x223e0ff82050392 0x7bc0ba80131561 0xf041d1852f1876) (w 0x1724214842d0cd6 0x1514554886307c2 0x32240fe888f0f76 0x1edc3d388430e0a))) (q (q (w 0x18143e1876b0e86 0x1c422488f8b5e 0xc1c2a28b2d16ee 0x6fc0e483830f76) (w 0x1dac1208245048e 0xb0a642cc77031e 0x19d4644c2e50382 0x5e406980d70cda)) (q (w 0x32141028321063a 0xd0c39188430e0a 0x223c19c8347068a 0x1dac3a187b70f4e) (w 0xc763c087c318ee 0x1eec447c1c90489 0x6f41138b68990b 0x19b436f8675191f)))))) (q (q (q (q (q (w 0x9140e381c11562 0x49c642855f1052 0x1edc3d383290246 0x81c58b86050e86) (w 0x9a45944c858f7a 0x6441c182d90586 0x151c0e4823f048e 0x30ac12b4b298f76)) (q (w 0x1a2c36f86a1037a 0x20a412281c10cfa 0x2c5c1b687430f6e 0xcaa648c345040e) (w 0x3242138c12304e2 0xd1c3918b290abe 0x1ef41038c850672 0x31dc3b58605063a))) (q (q (w 0x704566431d8f02 0x49c1a28245038e 0x2c5c138832b064a 0x27d628389f4868f) (w 0x35c5664b2994ca 0x158c16482e501a6 0x2c122b1c2730392 0x1b7c61f867d0382)) (q (w 0x2ca41a185630a7e 0x8143a187b70b5e 0x158e139834703fe 0xd1c2b182070f79) (w 0x1f045da8adb04e6 0x1e043b587c3063a 0x19d41258c7a863b 0x71c0e083110cda)))) (q (q (q (w 0x91438282470392 0x1e9c09388430482 0x5e21a3c7430f6e 0xd1c19582450582) (w 0x1dac58b827118ee 0x6441c142718f02 0x158e0918c52868f 0xe0c39181db18c9)) (q (w 0x35c0bd8181111a 0x1e9c191817902ea 0x320256dc7430f6e 0x150433385690bd2) (w 0x1b8433a86dd0542 0x35c0f1866d0cf2 0xc4456d82c90586 0x210c1218705048e))) (q (q (w 0x19043a187b70f4e 0x30540ff8205040e 0x1dac62f87bb0392 0x81c3de81fd0c0a) (w 0x19d41238c228bd3 0x5ec188866d0706 0x5d438280d301ae 0x1edc3d3884302f2)) (q (w 0xce41a183210e86 0x31dc3b585e915b7 0x1e0413881ff040a 0x17a62b1867484e3) (w 0x9141a281c70382 0x2c5e1958325162e 0x19d415089f50cd1 0x90c0f180d70ac6))))) (q (q (q (q (w 0x2c5c0ff8b050592 0x1e9c3db874304e6 0x305c4cc49f5914a 0x321c55886790dbe) (w 0x48c4fa81c9038e 0x81c0ff8205114a 0x1edc3a18273162e 0x8140ff8adb0f4e)) (q (w 0x9c43e08273162e 0x1d0c3db87a7063a 0x9c663b87810ed6 0x14ca18ec0d318d1) (w 0xa7433449998996 0x2b6e103832493eb 0x183a594c24f153d 0x1b740d4853f0c52))) (q (q (w 0x305627d85c68c53 0xa3260bc1ff047d 0x4ac4ae4c238162 0x21243c04c538a1a) (w 0x27841248c509093 0x1d0c3db87a70682 0x1e043e1818705de 0x317e61b8abc98a3)) (q (w 0x314a424cc511091 0x24e2628c12b0e9e 0x118449b4c5387d2 0x16842cf83a10d1e) (w 0x17fc30085d90bae 0x2b0432c4c658f72 0x1b5c2694c698c66 0x8cc2e14c778d1a)))) (q (q (q (w 0x313c3c04c858456 0x321e25d8538989f 0x118430f82cb0cb2 0x10fc22083a10c66) (w 0x313c1238c65085e 0x61c41287b50f72 0x313e3c082711092 0x31961a082d918b9)) (q (w 0x17745074c918f02 0x2d8a507c5ff0c02 0x324e5078b63887e 0x151c491868f18d2) (w 0x2b8c6488c7b0abe 0x179413888490f72 0x1ef41038241048e 0x1efa627c781189e))) (q (q (w 0xd040c38c4f1826 0x9743474c4f8f02 0x2645364c6984c6 0x281a536c329064a) (w 0x10d42134a07926a 0x1b3436083f1074e 0x1e041a089609923 0xd0416c837492c3)) (q (w 0x1e5264bc781192b 0xebc216496192c2 0x31c464883e11562 0x146428a8175024e) (w 0x31ec50385070a1a 0x1edc3d38961192e 0x21243c083410e86 0xd0460985af0f2a))))))))) (q (q (q (q (q (q (q (q (w 0x31c24b0c7950f02 0xca42dc850707c2 0x91c63d853d140e 0x21241a08c9713c2) (w 0x1ef41038c4f0f82 0x1e044b08c7d0f02 0x21263ca81870f2a 0xdd24b0c0e11099)) (q (w 0x11043004a0794da 0x6340b54c4f8b2e 0x166c270865c98e3 0x1b9c6404c7b860a) (w 0x17fa64cc67d192f 0xfa44534a5594aa 0x327617c8b929937 0x1cc243cc8790bf5))) (q (q (w 0xb8c38d4c9f8c4a 0x1d4e3a9827a9943 0x4ba651c50d0fa1 0x2c7a342c6730d0a) (w 0x16843bb4ca5888a 0x2643a94ca789d2 0x176c2e147538336 0x200e1d588028bb7)) (q (w 0x3f2654c5bb16b5 0x2d6a30bc6170c32 0x176a30cc2370462 0x2a9437e4cab8422) (w 0x22bc3804aa59132 0x1d1c34248af9132 0x2fbe0068bee995b 0x13c2657c30b0cb1)))) (q (q (q (w 0x724121449b8936 0x97413186f29963 0x14d424d81728de7 0x21be43787e08937) (w 0x21aa4a3c7e1128d 0x145c360486b8926 0x25a43d745178a36 0x233a28dc3890f52)) (q (w 0x4ac24d47af85de 0x32ce1e089b08937 0x32d62aa85510c95 0x197265bc2e306e9) (w 0x36c3b64cb98b2a 0x49435c4cbb8f6a 0x19a420686ea997b 0x4d462146eb8cca))) (q (q (w 0x32fe034816a9887 0x23a660c0350109 0x3cc0894cc3885e 0x331e4678c3a998b) (w 0x3ca664c12b0ec9 0x1ac0b34ccb8042 0x108c5658b7c999b 0x333e247852296fb)) (q (w 0x334628f80c102cd 0x1fca669c0bf021d 0xc0451a489b9136 0x37e34180de946b) (w 0x44a341c31d156d 0x9446174cd5817e 0x3366150866699af 0x8ea66dc05f010d))))) (q (q (q (q (w 0x337603482110bb2 0x20725becb7d02d5 0x10d44cc4cdf83fa 0x13cc22984f09333) (w 0xc2c31a865888a7 0x338e1d5856c99c3 0x1a3a672c80102cd 0x32843994ce786b2)) (q (w 0x13a41718bb29943 0x2400786ec99d3 0x3040894ceb801a 0x130447e4ced89be) (w 0x2400786da91fb 0x1ea44294cef801a 0x214a678c7c50e8e 0x33ce3ac87db0f62))) (q (q (w 0x33d62fd82371655 0x59a67bc50d0f95 0x195a11ac361046a 0x112435c4cf98c6a) (w 0x33f60c0871e99f7 0x13d267fc3e512ed 0x1cfa1f7c12907de 0x8ac5f74d01826a)) (q (w 0x1c72681c1f50457 0x7245d24d058302 0x342612d8bbc9a0f 0x2202685c1d51755) (w 0x34363c88733023e 0x343e3c682070fdd 0x23ba688c28d0c3d 0x62c3d04d138302)))) (q (q (q (w 0x6143804d158e22 0x243a44d17830e 0x1bda68cc00f001a 0x33ba68dc1850302) (w 0x4ac3c84cef8fba 0x1f1c68c4d1d8fa2 0x1bfc26787909a33 0x9641328cee9a3f)) (q (w 0x14dc21c88089a43 0x16544d24d238a6a 0x64412c83829a4b 0x34a61ae89469a4f) (w 0x34ae1af835d1a31 0x349a696cac111ed 0x344c59b4d2786be 0x10542ff4b379a3e))) (q (q (w 0x34c620c85229a5f 0x13aa699c50d0f05 0x13c0424d358736 0x34e61af89bc9a6f) (w 0x1fd2686cd0d0fe5 0x1040ba4d3b91b6 0x15642ba4d3d848a 0x34ee69d87f69a7f)) (q (w 0x171a1a3c357068d 0x245df4d41842a 0x16043284bbf801a 0x35160c881689a87) (w 0x249c32fc65f0bdd 0x351e21c85811026 0x6c413085991655 0x63c69c83829a93)))))) (q (q (q (q (q (w 0x1c7409087829a97 0x353e0f38bac9a9b 0xe0a6a8c06f0115 0xac0eb4d53848e) (w 0x35562c085f48057 0x355e477880b0e49 0x35660e881f50aed 0xe0a675c72919d5)) (q (w 0x1efa6adc357031e 0x20ca6aec711098a 0x13143c04d5f8536 0x189440944c58dfe) (w 0x2abe55787909ac3 0x1b4c3788d430db5 0x1bbe2ac86ee9ac7 0x2f92690c25f1a41))) (q (q (w 0x97466e4be58366 0x28ae1cc8a2a99bb 0x17522c8c5510b21 0x1ea465645d58aa6) (w 0x22360cd888c995b 0x324a507c1b9141d 0x2e9c43c4c938372 0x35962a2861a90f3)) (q (w 0x28aa66ec35b19b9 0x9746494a2b87aa 0x261c0128ade9927 0x8be1178bee95bf) (w 0x140427e828916bd 0xd741c14d678c42 0x35ae12f83829ad3 0x1e026b6c2371761)))) (q (q (q (w 0xc54047818986 0x194446d87ea9503 0x199c28e8c9e9adf 0x35bc69d4c9f8cd6) (w 0x35be481871c9a77 0x19342fa8b290bdd 0x1ff62c087fd0ffe 0x13f23a0c97b0e81)) (q (w 0x12ec4c047ff88ca 0x359c3ab88f69303 0x40e64b2988ca 0x66c34488330d2e) (w 0x19e03384228003 0x1a2634784c31765 0x359e3fb84c30f7d 0x1e3a6b8c7810f21))) (q (q (w 0x35ce3c687891ac2 0x21826bac1a11761 0x10e45164d7781d6 0x1cfc17886fa9af3) (w 0x35f60f681d69af7 0x2226bfcd610f45 0x1e820adc08d02b6 0x30e26bfc79d1afe)) (q (w 0x1e843c687110682 0x360e3128b6a9b03 0x36026c2c48f0c3d 0xda41b38d17163a) (w 0x361e5598a669b03 0x279c360852d13c2 0x1c0c380834113d6 0x202440387090df2))))) (q (q (q (q (w 0x133c26384cb1a3e 0x201e1b383691b02 0xdda404c05f18e1 0x30dc46789e7957a) (w 0x61c6c0c5351876 0x1b026c4c64b0b0e 0x29943a887ad119e 0x1fac2c0858d0ba2)) (q (w 0x9442fa85f30aa2 0x31f23d6c52d0a62 0x2f0c6c44d8b830e 0x362c3ac87b10fd2) (w 0x34ec65a82ef05d6 0xda41b38d731afe 0x19340df8a289a77 0x160443486250c22))) (q (q (w 0x25ea514c79d0f46 0x17c41a0877f0e72 0x304c32482ef05d6 0x94426584c7103e) (w 0x131c51487ad1ae7 0x9bc62f47ad8996 0x18440c3837714ca 0x1e345e187f50682)) (q (w 0x1e843ac87b10fb6 0x12cc1d184450f5a 0x132c42480e9096e 0xd9c69d84bb0986) (w 0x1e3a3d6c369100e 0x191c31283750682 0x2f0e6a3879c9453 0x31f43318b510f11)))) (q (q (q (w 0xd9c5e18c130a6a 0xda41b38bc3030e 0xfe409b8a6096a3 0x29b436d83bf1a1e) (w 0x9341248a251b02 0xdd4283872f0f9a 0x240c47f89e11566 0x1ec43ac86050a6a)) (q (w 0x1e341a087dd0fb6 0x2d443d082bb030e 0x2d463d6836906ce 0x1d140e5812d0cd9) (w 0x14344f5886909e2 0x1cfc3cb8581007e 0x1e6439e879d0efa 0x61c6b9412d8f26))) (q (q (w 0x29c426584c7025a 0x119425b83a3088a 0x130c42480e90966 0xda43d68b510976) (w 0x33ca096c367100e 0x20dc11384090386 0x191c317866b0ad6 0x131c46e8b6b0c86)) (q (w 0x1e341a087e90996 0x4b43d087cd0a1a 0x12dc22284650746 0x130c42480e90966) (w 0xda43d68b510976 0x3402096c367100e 0x1eb60c0871f0262 0x2182403c0e912c1))))))) (q (q (q (q (q (q (w 0x133c424870101d2 0x43a41bc4bb0986 0x2122430c0bb031a 0x258625d84c30966) (w 0x201e05388070df5 0x29c606380e9166d 0x3a468f880b1671 0x31c0b94b37818e)) (q (w 0x2f0e0c6816496a3 0x311467ec18719f9 0xa4c15382a902f6 0x34ee0c3879c9a03) (w 0x1eb26b9c1870e7d 0x31f43fb47ad830e 0xd9c3d283690f22 0x33641ba4d7f825a))) (q (q (w 0xaa6154816c99b3 0x28f26c4c99715d5 0x26042784a3d8512 0x5cc06389818a6a) (w 0x2fee25d8bfa9b17 0x4b43d281871afd 0x12045d4412d86ce 0x36025d4c473072e)) (q (w 0x2acc32582ef0b0e 0x23fa6bfc62511b6 0x2baa6c6c8490986 0xcac39c4ba99752) (w 0x36326c7c1990336 0x1ebc1bc4d8d86ce 0x1b0435f8abd06ee 0x1e2c55988dd07ce)))) (q (q (q (w 0x1df43c2877f0e72 0x1ebe095898087cf 0x258422283e70a1a 0x23fc26384cb166e) (w 0xf9e1b48d8d06ce 0x1afc3238abd06f1 0x237429b84050dd6 0x132c263850d1566)) (q (w 0x2cdc4b084451303 0x1dfc39c88ff1ae2 0x16bc2f2877d0f0a 0x1eba6c6c367025a) (w 0x130c424850d166e 0xd9c1f38d8d11fe 0x68c5bb43e786d2 0x1d323d7c1a5035e))) (q (q (w 0x2acc3258667044e 0x1454312834113c2 0x2cde29c85350816 0x2acc53284cb18bd) (w 0x36361a08d7f13c2 0x132c28c82ef19e1 0xdd43338227098e 0x278459b8ab314ca)) (q (w 0x1d1c3d486250682 0x1f3c3e483670f2e 0x36461b483e70f06 0x2af46c086bd1965) (w 0x278428a8ab3049a 0x32ce26185390a6a 0x1d3467883c10ad5 0x29b411e87470f52))))) (q (q (q (q (w 0x14541ba8249049a 0x1f141a089e11566 0xaec29a85390816 0x1f2430283670f2e) (w 0x191c61b86689b03 0x27845598375157a 0x36046c9c4cb0682 0x1d1c3e287a90f2e)) (q (w 0xf9c6c883670f06 0x15fc2fe43e786d2 0x360632586670bfb 0x65435b8d7f0db1) (w 0x35ea6cac6cb0da6 0x3d41fc884908ce 0x1584179879f0942 0x2254306826f0a7a))) (q (q (w 0x140c36084450d62 0x14541e485890a02 0x14e432585070a32 0x1e643c988db0a6a) (w 0x22722b0c77d0c4a 0xfe42df85030b92 0x1114306853d0f3e 0x1c0439f80e912c2)) (q (w 0x130c26788371092 0x18942a482bb0ac2 0x152a2b0c79d0f46 0x10bc2388397073e) (w 0x1984327454b8a72 0x198629a82f11872 0x1c4c38186f91b19 0x3a433086ff0e1a)))) (q (q (q (w 0x15645884661996a 0x152c22d86610ebe 0xf9c2b0800b07ea 0xda429c842f025a) (w 0x66c6bf454b86ce 0x2acc62f4661912a 0x1ac63a8878913c2 0x19843c7875d1965)) (q (w 0x12841c283c10d62 0x32d429c85351092 0x19842338d948cc3 0x140428184450a96) (w 0x158427685350a0e 0x152e1f3836706d2 0xe141e083ab0d61 0x32d428084450942))) (q (q (w 0x212429a85390a0e 0x119c1fc8d948cc3 0x198448085010a06 0xf9c1b485610a96) (w 0x2bf43c5454b86ce 0x19a41a087890f1e 0x36343c546619452 0x66c1c5854f0a7a)) (q (w 0x364a44ec8950c1a 0x1e3c3ef87b30eba 0xe2c2a786b095fb 0x198457e860d113a) (w 0x347a1c5c4cb1452 0x141c0748a650682 0xe2c222850112c2 0xd9c261884915fa)))))) (q (q (q (q (q (w 0x3a41fc86fa8cc3 0x35dc26789610a0a 0x227625d84c31092 0x17242838a290cc9) (w 0x1b62514c5bf0a06 0x1b2c0ca86b71b1a 0x28a257ec6d30e76 0x35dc3308afd07f2)) (q (w 0x152c25d84c31092 0xf9c1b485610a92 0x21cc0eb454b86ce 0xeac3588b308ac3) (w 0xf04330c3851092 0x14d429c8cb50942 0x11941b488490986 0x152c1b38501088a))) (q (q (w 0x147c47b46b187ce 0x12cc44e8a710a8e 0x12ec261884908ca 0xf9c2a583690a6a) (w 0x152e1b386b10a0e 0xe62d1803907bd 0xd3c358c51d14c9 0x4f437686d90e7e)) (q (w 0x1c7a376c1390276 0x240c39648738a3a 0x21cc1a08329040e 0x4dc44ecd6f0a6a) (w 0x65459b4a298232 0x1b6439f86b70da6 0x4cc44e46d38e76 0x1bb408c8a290da6)))) (q (q (q (w 0x1e7c440871e913b 0x2584222838b0efa 0x4dc1b3811916a2 0x1cfc63282d68717) (w 0x201c0d1819f0e76 0x133c4248d770716 0x1bb444e84bb0986 0xe2e2a583671b22)) (q (w 0x327a376c21d1065 0x87414c82ef0baa 0xca41bb832706ea 0x35bc439840b0682) (w 0x16bc6c785350a72 0x227c08c86d30266 0x68460a46d38a92 0x21244038d7712c2))) (q (q (w 0x1b4c25d84c3099e 0xe2c1b48d91113e 0x152c09685e506ce 0x28ec3d1438b8a92) (w 0x158416b46d38f3a 0x2b405786208ac3 0x1b2c35b8cb2900f 0x28a46c7873b0e7e)) (q (w 0x1ade26184ed0232 0x2122439c50709f9 0x18141f383690d6e 0x1ade1b3854b0716) (w 0x23640d181371651 0x201c35b846515da 0x152c1c5854707ce 0x10bc16c85608d6f))))) (q (q (q (q (w 0x2baa440c5390c9e 0x19844f1489d815e 0x141c65a84fd11fa 0x198642484c30a6a) (w 0xe5c46cc489121d 0x198423284fd0a52 0x15409b85c30bae 0xd9c1b487af00ae)) (q (w 0xe2c35b812d0a96 0x188c440466187ce 0x2bc09d861f12c2 0xd9c33080ad014e) (w 0xf9c1c5854b025a 0xf9e0c387948717 0x130c0c386d30f2d 0xd9c1c583e70a97))) (q (q (w 0x19860c38b2687cf 0x1ade68b80e91751 0xce43d18d830f2d 0x33f40bd8c1f030e) (w 0xf9c35b80bb10e2 0xe2c1b38d1719fa 0x1eb42a5884887cf 0x3a444e86b68a97)) (q (w 0xd9c1f38d170a96 0x70c17943e78716 0x1944325856b0542 0x101424f84470b0e) (w 0x1434479853309e2 0x19e435784c3196a 0x4ac0bc80d501b2 0x1e4c39e877d0f2e)))) (q (q (q (w 0x61c424803f0576 0xd9c69d8d1701ea 0x1ade2868d888a97 0x61c3be87970256) (w 0x345c6b9854b01d2 0x2472369c3670716 0x11a4440c8490986 0x38405d80b3088a)) (q (w 0x34ec1b486d30512 0xe2c1b38d1719fa 0x1adc3cb46d387ce 0x152c0c380e906ce) (w 0x1eb468b81191ae6 0x187a2a5c3670716 0x1ade16c864f0c46 0x1adc16b8d7d021d))) (q (q (w 0x29c05080af12c2 0x345c3d6854b015a 0x5ec1b383e70da6 0xfd453040a18716) (w 0x29921f3c4db101e 0x161c1798c3b0686 0x189446d864b03ce 0x364338867b0d5a)) (q (w 0x130c59884a5141a 0x1e643c9803f1092 0x152e3be87a30e7a 0x180417c825d0cc1) (w 0x20fc0eb8b0905ae 0x3a41f384b7146a 0x4b415d879b0a96 0x5ec68b8d3b01ea)))))))) (q (q (q (q (q (q (q (w 0x35cc1b48d0119fa 0x61c1b3838b0142 0x1ec6c041d78716 0x5a40b3833900fa) (w 0xb64430803713f6 0x1e8c41b862511b6 0x2ec070817b0f36 0x75c1b48cfd1a2e)) (q (w 0xd9c096838b0142 0x23da0ebc38b030e 0xf9e28283f90a8e 0xf9c22284651101) (w 0x345c0bd805f19a2 0x276a1f3cd3b19fa 0x35cc235828901c2 0x345c0eb836907ce))) (q (q (w 0xd9c1c580a119fa 0x4dc0998d7283af 0x28467e81d707cf 0x1782050c38b06ce) (w 0x1d5c29141d78a7a 0x23cc202874c8717 0x1944317862d0a66 0x1e6a2a5c50d0c9e)) (q (w 0x114467d45e1830e 0x19861a08c5088a3 0x2b7a35bc0eb180d 0x11a431046d3800e) (w 0xfd427e47ad8512 0x15642ad85f8906f 0x22061e883bc907f 0x238a44ecd3f1511)))) (q (q (q (w 0x22f44b64837906e 0x20d245ec75711ee 0x8c2bd48fd8392 0xe6c23088e293b7) (w 0x1ddc47e87e891c7 0x6940d68d7493c7 0x28a657c8854941b 0x6ec0da831510ed)) (q (w 0x2a262ca8a1694e3 0x16542bb81e915c5 0xf3425841e997ea 0x30e05280c295bf) (w 0x1d9a57cca2b11e1 0x8425b4afd915e 0x2a9c3804b09804a 0x32c43f34aa78f4a))) (q (q (w 0x61c3cf4b118eea 0x2cde0c387969653 0x22b25fac1251311 0x172c2db8b610642) (w 0x61c49387a08b6f 0x314c3e64c158a6a 0x1d3e3a7895c9873 0x317e1ca83970a45)) (q (w 0x2b92632c635125d 0x12c4259856f01c6 0x14d44f28c5c993f 0x32ce123882893cb) (w 0x148c20c841f0bfe 0x1f4451f85470eae 0xd0441287cb13ca 0x314c3cf4a3f8a0e))))) (q (q (q (q (w 0x28fe2838a3f0f2e 0x28fc2838c531651 0xe2a51fca3f166e 0xe2e4eb8545083e) (w 0x10c421a8ab50c61 0x2dac47f853708fe 0x292e525891a8c63 0xe2c67dcc5f0a0e)) (q (w 0x2f4a51fca3f1a03 0x347e62e8bd385b2 0x1f4238cc4190e31 0x2cdc1a089e51a3e) (w 0x28fe2838a3f0f2e 0x2cdc3e8834113c9 0x255c6984d1f8f2e 0x4ac6c54d3192be))) (q (q (w 0x211430f4d3f8a0e 0xe0c2918871091e 0x1c3c13283670e32 0xce448d8b61088a) (w 0x4ac18d85070e9e 0x34fe69f817b030a 0x148c6b7c2650e31 0x34c46bac5470eae)) (q (w 0x35f669f8a3e9af7 0x35fe20c841f1171 0x35fc2918483121d 0x34046be4d8198be) (w 0x1c05489049afb 0x148c2418c9e920b 0x113c1b382650e32 0x14dc29a842f1672)))) (q (q (q (w 0x327e3e3831b0a0e 0x120c24788711a21 0x1c641c18523060e 0x5ec0c2870704ca) (w 0x35246958367193e 0x148a64fc5250636 0x151c3ab8d119afe 0x35ec3e38c5f193e)) (q (w 0x1f1c6c04c9f8f8e 0x28fc6be8c9f0716 0x29bc2e48a00993f 0x14d42178431086a) (w 0x35ee3e287a90a6e 0xc446b78ccf0cb1 0x19046bd81850e0e 0x141c51f8d7d193e))) (q (q (w 0x168448b4a3f8c0a 0x19644828844922f 0x120c247861f05fe 0x2d841a0879e85ff) (w 0xfa42db474f8e9e 0x25c0bc45b79872 0x246c26383e31312 0x249c4cc812b1272)) (q (w 0x16dc3eb87ef0fe6 0x28fc2838605092e 0x264c321897c920b 0x1f443e58439124e) (w 0x28fc28389050f9a 0x30e633087a4920b 0x71617281c5058d 0x193264fcd011209)))))) (q (q (q (q (q (w 0x2a7c4bd8669053e 0x1a442a0856903ba 0x26642fa84c70e8a 0x27ac21c8d4711f2) (w 0x1ea42d786050a0e 0x1f242c087470f8a 0x28fc3e689050716 0x1d3a482cc9f0fa2)) (q (w 0x1d3e1c585070256 0x2a41664c9f99f6 0x230e61288c2859b 0x333e32a856f0c35) (w 0x1dd40c280cd1015 0x19641888c530e1e 0x34061888d2699f7 0x1c3a6bdc185169d))) (q (q (w 0x1fbc5f68d7b1a02 0xd9c67d863518a6 0xe2c2928c1b0a0e 0x327e4828c9f147e) (w 0x141c64f8c5f1495 0x141c59b85369497 0x28fc52587cd0872 0x22cc1888d52993f)) (q (w 0x34ac21c81850e0e 0x1f2c5a7817b1836 0x241464f85070716 0x28fc52587cd0a4a) (w 0x25b44c987ca99f7 0x1f34283890f0c2a 0x28fc46186231496 0x33ec17f85230826)))) (q (q (q (w 0xc6c4828c9f18be 0x24160c3853685ff 0x1d3e283874f1a3d 0xe2c3a7895f1829) (w 0x10641ce84bb0a0e 0x1d3e17f84890a46 0x1e8251fcb370a69 0x23fc69d8d470cc2)) (q (w 0xe7425d8c391172 0x141c51f841f0832 0x12242918c5f0976 0x14d2330c74f05fe) (w 0x141c33084dd1a2e 0x34fc330c2ff0976 0x249c2db87ee8e9f 0x141c17f84bb0e9e))) (q (q (w 0x249c50087cc8b6f 0x106425d85070b6e 0xbfc2448523083e 0x172c64d45b78cc2) (w 0x280621c87cc8e9f 0xfac2a58c8d02f1 0x314449c8343068a 0x1ec43f487770256)) (q (w 0x249c3fb87db0eb2 0x152c49387cc8a97 0x152e25d83671172 0x14d449381850e21) (w 0x12ec26e8d6f0f63 0x107c1c5854b0a0e 0x317c291839d0832 0x16dc28382ff0912))))) (q (q (q (q (w 0xfa447442ff8cc2 0x16de1db88cc8a97 0x280a330cb390a69 0x23362ab81b50ab2) (w 0x12cc57280a90c41 0x2ec0718110947f 0x2ce617586749497 0x345260acaa506f1)) (q (w 0x188c49d4c398872 0x24ee1f4899312d2 0x13bc1f489830e59 0x1e7444787669307) (w 0x148c1ce895e991b 0x13ae62f848909d6 0x34c2618cc311691 0x91c60a4c9b984a))) (q (q (w 0x120c6c24c1582f6 0x305660a87190742 0x1c641d084831861 0x2a9c60a82830de6) (w 0xda40c6817b119a 0xbfc283818d155e 0x149464d8c5f02f6 0xa0c0c686608507)) (q (w 0x14940bd85071936 0x10640c684ea8507 0x149414184890a46 0x9741318a748507) (w 0x257c4008c9a8cc3 0x10b422284b4919b 0x262225ac3e912d2 0x1fcc4c0895f898e)))) (q (q (q (w 0x49425a87550fae 0xf1c21880c702ea 0x14dc0bb851b0976 0x2a9e30284970a6a) (w 0x86602f80690431 0x3056259844509dd 0x2a9e28385e5154d 0x31c64fc4bb1829)) (q (w 0x1e7c0bb83e90a6a 0x13aa553c507154e 0x122426e85230832 0x2a9e55384eb9936) (w 0x132c2188ab519e1 0x14dc1268249098e 0x1f443b68c2f0a6a 0x1e5c466878306d2))) (q (q (w 0xbfc2838aa70f8e 0x2a9e0c3877c919b 0x3ec5b58339183d 0x12c425c84750c5a) (w 0x26c21883a31312 0x2664214842d0232 0xfa44b4844516c2 0x61c3cc87a50f3e)) (q (w 0x181428384971a2e 0x2cdc2928283119a 0x2ca2141c8cd09d6 0xe746bf48cd92d2) (w 0x151c3ab8c5f0a46 0xd2c55b4c9b8506 0x1ce4658831d0c62 0x5d4094877f0f0a))))))) (q (q (q (q (q (q (w 0x1c62318c507030e 0x18c43b289230cc2 0x1e24291818702ee 0x1d5c17f86050efa) (w 0x326c32082830a8e 0x2c4402186828c63 0x5dc3aa87d70eea 0x11144b488dd09e2)) (q (w 0x146c25d890f156a 0x31c60a451b8a6a 0x12ec3cf817707d2 0x317c28385350a36) (w 0x1114466451b8506 0x146c68b84dd121e 0xa0c64d8c5f0a0e 0x1a1228dc63106d2))) (q (q (w 0x5dc0ba80d301ae 0x51c0e48b371a7a 0x1db2318c7470f52 0x1e0c3e4863106d2) (w 0x149417f82830a36 0x14ec2e685b28507 0x148c23a87571312 0x266404d82650e32)) (q (w 0x141c24b88dd16c2 0xfa414187850c0a 0xbfc3c882ff0f16 0x35d228dc28306ca) (w 0x13ae141851b09d6 0x13ac28dc3650f05 0x692141c28305fe 0x24ec3d044eb8262)))) (q (q (q (w 0x12d43f745cd8f3e 0x5dc29b80c70872 0xa0c28385cd030e 0x1a0e0c38534896b) (w 0x141c25a84bb0b9a 0x4d427544b58506 0x173608c84f089d7 0x9443d4c4391165)) (q (w 0x1ddc4208710919b 0x1f2c46687cc9277 0x12d614184b50f2e 0x1e2c3c683e907f9) (w 0xbfc25a851b06ca 0xc346ad42838506 0x12ec26e87b0896b 0x1ec621c89508a37))) (q (q (w 0x1df4466c4391209 0x2c4629d8a569313 0x10c42638bf51301 0x61c29b85351b16) (w 0x1dfc3c28739092e 0x1e4428389990efa 0xa0c2d786050bca 0x10e46aa498185fe)) (q (w 0x26043c6825117eb 0xa0c3be838b0f12 0x23624c0c2ff0f22 0x92c62648d98906) (w 0x249c6aa87fd098e 0x107c45c878d0872 0x236429184030832 0x1e241b387651332))))) (q (q (q (q (w 0x1e444c08c5f0716 0x1e1c39c87850efe 0x1dfe14182ff0a0e 0x34423fec2e31195) (w 0xa0c1c58c5f11b2 0xb1460082c29197 0x1bf455589129303 0x22a2489caa51302)) (q (w 0x244c3ce876715fa 0x1fa469d85ec9227 0x12ec16188a9180a 0x260649387f69153) (w 0x27d2466c8cd0eed 0x244e48987530696 0xe1c3a9829b13e9 0x5c440f49f58086))) (q (q (w 0x27d44f182e3058a 0x306425b83a3100a 0xe1c02180131226 0x11a427784f1141a) (w 0x2334302890f088a 0x10c0098752900b 0x13bc2788a0d070e 0xa7430f844508d2)) (q (w 0x193c45486050c46 0x201425d898105c6 0x170c29d82150662 0xa7628388cd117a) (w 0x7240fe8a4f0ad1 0x1e943b38c8d0b02 0x104c14e87a10f3a 0xbfc46c8523083e)))) (q (q (q (w 0xa0c1c58c5f0efe 0xa763bf83651196 0xcc61ce839f0a45 0x1dfc19883690539) (w 0xe765a7878c853b 0x170c3a9c2471821 0x1dfe209841f0e32 0x7243bf89890f19)) (q (w 0xbfc3b287890a0e 0xa0c1c588d90a46 0x5ec1bc477f98be 0x323416c82af183e) (w 0x196425d8682900b 0x2fbc31a8c8d100a 0x16840fe832f066a 0x17e465585c3048e))) (q (q (w 0x106419885070e32 0xcbe2918413083e 0x1a0e3f481c90eed 0x201648786151185) (w 0xcbc28385bf0a36 0x104c20f829d0a4a 0xe2c46c85230efe 0x1dda197c28318be)) (q (w 0x337a28dc7e9111e 0x107c38c85c3048e 0x20144b6477f8826 0x1dfc3c689270976) (w 0xbfc28387890eca 0xe2c46c85230826 0xd94141829d18be 0x123c461432f865e)))))) (q (q (q (q (q (w 0xcc462f85231422 0x1425585608663 0x85c13f89371462 0x32142d0830314ea) (w 0x1c642fc85bf0b86 0x148c20c841f0826 0x317c14e82ff11b2 0xc0e141832f0716)) (q (w 0x20142e281fd0481 0x141c498878d04a2 0x107c209878d0efa 0xa7417f83030662) (w 0xda4141838b18be 0xa761978367065e 0x14941c586310f91 0xa743b682ff0506))) (q (q (w 0xbfc14e878306ca 0xa7417f878306d2 0xa7607c81648507 0x17e20c4c1890e5d) (w 0x23645b342ff8b42 0x2f82181c283121e 0x2a52197cc550b2a 0xc2452c43318b42)) (q (w 0xc3c54d83308717 0x2112198c1b30b42 0x1c641d042cb8596 0x5cc4058bfc8957) (w 0x158601086d28a4b 0x24bc65c82b11781 0x18c602f81668b8b 0x133626484cd0d81)))) (q (q (q (w 0x17ca369c3a30855 0x10ee21d8537081e 0x197432c859f14b5 0x19e2ee80668eff) (w 0x196416b83691709 0x10c42858536900b 0x110e20884429153 0x19ea45ec0c90cf5)) (q (w 0x14dc2148c3b0086 0x11e404d86b89187 0x186030823a8137 0x10400a81df043d) (w 0x5d412182410126 0x336210fc29f02ee 0x1ae661d867d119e 0x7442cc830113a1))) (q (q (w 0x233628e8b889197 0x244e4aa823311d5 0x16424c0c5d916b5 0x87c1bb459183ce) (w 0x24cc402421f86f2 0x12dc259865d07a2 0x14ca1e8c4dd060a 0x97c4a349338986)) (q (w 0x3e405f80851a4e 0xc1c4a3498981ee 0x25243e749d1861a 0x138c24089498a02) (w 0x45c25d8a1907aa 0x6c073808d085e 0x12ec4a449e38fc2 0x23408b80ab085e))))) (q (q (q (q (w 0x251c4f180350db2 0xe0c1ae815d02c6 0x1a44e8806b00be 0x2a41b282949293) (w 0x3514244863b0572 0xd740a58b9306ce 0x97c03d8947017e 0x1a403589d11292)) (q (w 0x97c660463b8e62 0x5941af835d128e 0x18ee398863b1312 0x25260b38801022d) (w 0x140c3f8874f0f9d 0x14c3fa887d0b86 0x219c36c8b6300a2 0x23c4a4809f0182))) (q (q (w 0x5e24c4c0210fc2 0x14043e789e38256 0x11c0b186d90156 0xd744a380351312) (w 0x31c1a383830f1e 0x2a42023c9d10042 0x1cc12f8947017e 0xa746934047808e)) (q (w 0x18ec023806906be 0x6043898731173a 0x61c3d1817b030a 0x20f449987c0808f) (w 0x23c21784190742 0x141c24881070ff2 0x349c0b581650622 0x1f8412c806906be)))) (q (q (q (w 0x1fd449487ce853b 0xf5440c8b63148e 0xd408a808f0976 0x30405f894704be) (w 0x18ee14e89d10fc2 0x43c0b280351a51 0x18ee14e89d10c76 0x2fc0ae8d6b128d)) (q (w 0x35a44a3498993a2 0x2624087803500f6 0xa7614e89d10c76 0x1e8c0bd81810e62) (w 0x43a31dc047030e 0x5540a7838300f6 0x130c3f586509313 0x9401187c10af6))) (q (q (w 0x13c5c086d91612 0x2ec0858085011e 0x1fe43fa82d9020e 0x444400808e8fd7) (w 0x22c027806e93eb 0x12cc3e084c3127a 0x16ac4fa802f021a 0x293e3f0816f0a0e)) (q (w 0x3043f58b63011d 0xc443fc8a4f020e 0x964034835f1a4e 0x251a3f5c7e10362) (w 0x27441ae8151168e 0x44c5cb816e949f 0x97c3fa8947017e 0x2624527838304ca)))))))))) (q (q (q (w 0x60439887eb13a2 0x11c0c387a302f6 0x61438940478c76 0x2040b74047808e) (w 0x1fae2c58bd68c77 0x23a4c4c41b0b85 0x1ac4e8c1670212 0x29660d985ac949f)) (q (w 0x19f252dc2070655 0x2a3c3cb4a918446 0x2a6e05087a4952b 0x1fca555c3050ecd) (w 0x8841944b478a7a 0x2a9457e4b858452 0x11b65b3846c954b 0x31ba57ec3e10859))) (q (q (w 0x7ec08b8115004e 0x98c18980351096 0x1d9248bc5a1122e 0x2d9e61387891962) (w 0x14966ab85250f05 0x2e262df84111299 0x2f5e49683cd0ae9 0x10b2417c82f06f1)) (q (w 0x32f224fc179093e 0x144428784f507de 0x10b44b483ad074a 0x153c30643ef87d2) (w 0x50f8aaa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(21,126457193234599),(28,596752388752168830615831494825),(30,109412682498185),(35,16241279009),(46,5435913577717680563731221985787914),(48,8707709976289488486539),(51,72845898136035275971076235),(77,16617236416925606785221221818539524102),(80,1117019163707097209),(90,12953460790),(94,64383048328715367900954771),(97,954879131560116373),(104,544983387359035417),(111,118477903405421912725274630),(126,9187577560622870315190),(141,15089733908563463725062),(150,1117024664419754118),(160,119859250954395),(161,7822338331537795268742),(165,75263159357832243644145800),(173,7674696811760306995336),(190,32439284244505),(196,1080949679992610849),(202,80273610948643),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(222,194621209362531),(226,544992183451983894),(230,10847144912192706764806),(234,100066833784966),(235,517972787932651562),(236,126456052375686),(240,891353100192596835057327996998),(244,9187564044875917443254),(247,1040455772025569414),(249,72543223887198110849548428),(261,481939041164943371),(262,10994736881380184383498),(267,102266125508746),(268,128654337351821),(271,3689646088054666182688),(277,1026919682966642856),(279,1067478468093370536),(282,4462605538907061055616509398958228),(312,117660227911766),(315,11289668611578937106450),(316,11289920813158069854226),(317,11289920815357093109778),(321,133605495619799),(323,1099011914909311159),(326,837769598330101906),(327,1089973376620331187),(328,1089971177462849682),(329,1089973376486105234),(330,1089973376620322962),(334,599221315588585712310073606258),(340,66497856869826268782346380),(350,2213875032562933694490),(357,102266997989522),(358,102266997989527),(359,1121523866068074712),(360,1094498968695120058),(362,8892371093253520957623),(382,869296444452053046),(383,1121528814205796521),(385,8486497689285307326664),(396,1116994424628682904),(398,14351864157160289263626),(407,9187568552323835166900),(408,1121529364297031849),(419,869297544769175709),(447,1080963972033069088),(448,614088687900872197106937569428),(453,1121515068766822581),(457,14794739153262386675778),(462,1080966171324792864),(473,12027736550504451858438),(488,75264487744112170787610774),(499,8080538681735304495137),(503,32342455433381472683704354),(504,12175328519691929477130),(510,925770),(511,1053962723422060682),(541,62127574745120),(545,131955422748872),(547,2028466291749516060052333485178886),(551,8892384613399460028624),(552,19109680895795185690677187267669344262),(553,284756435575738605669514952710),(554,12470404365078758055954),(555,12470512453119216607250),(556,12470512453668838203410),(566,73148498570862451714842824),(589,414381199336103968),(591,47834326450202),(597,8892357585753307938992),(598,73752592532275843088703636),(602,7121285482350571135129),(610,963872585039945786),(614,15052993573043099418649),(626,119311374590104),(627,136354006220952),(628,819754099772031030),(629,1022419930287661190),(647,7718346834),(651,15052993575241854238749),(653,1080990366620844074),(658,981886983817396246),(659,1094495120471548054),(671,194620672491619),(672,194621209395299),(673,16242262243),(675,15705358563),(676,16242229475),(677,62129588420699),(688,1089990971020664967),(689,14351864159359312551942),(711,13282160193960348811304),(712,297137347494716231541116469282),(713,13282196226605859799080),(723,1117024664621465800),(724,1080992019110232232),(725,133055739748507),(726,1117024664621220008),(731,8412683683695116361863),(738,9187568552323835429075),(742,85218325913682),(746,277331515939561726010775109666),(749,1058458625931321514),(751,131957302050988),(752,15369502753),(753,131957301805228),(756,2028404386283927211470834052063238),(758,4464621020978478514208),(766,1085481871217631337),(779,9187573052623585460403),(780,1121528813870096557),(788,67128468243458542767206983551720685602),(792,8117288054694580748427),(797,66498631664601462664831124),(798,134706416484532),(799,136355885252788),(815,526983285789401168),(816,1085469776858718266),(822,14351864145614343323654),(823,16443613244),(824,14499438098204019736582),(825,14647012050793696149510),(826,14315123789751604543522),(827,2312442300355490579888528234397714),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(833,1080990366620844071),(834,1825580289944514897476308764278790),(835,3350811),(836,9150548929847785488473),(837,14647165183078376472610),(838,14499591248083033849922),(839,963869287847886934),(840,3187043),(841,16309330098),(842,3186983),(845,3186987),(849,3186995),(852,3350835),(856,66528171491357),(857,2028399435128454376716930002468892),(858,3350845),(859,73450656243292862095245459),(860,17946606414335339858340560392675409952),(861,3318091),(862,3318099),(863,14942313105852063088706),(864,15052993570294320398402),(865,14462706768234112671750),(867,62128313262128),(869,80273610948709),(871,3187027),(873,1630288),(876,1089951383434608754),(877,1080944184179867760),(884,1085494518957662409),(885,2353036844632617677339224235900994),(886,2312442299146564760276648040136722),(887,1094502817254269082),(888,1116972981198831736),(889,1085492866602918065),(890,292766415130460189),(893,684627416971264024),(908,132505983885488),(923,819735405792378934),(925,837749804301860922),(927,864771402066083904),(928,1293597046426616812937545711566062309217730594),(930,14315123807345938333762),(932,981864992377716826),(934,2454431560583041301546289728946210),(935,62129588363323),(937,11879669798),(939,133605831188693),(941,133605831123122),(943,1085496168627699916),(945,15089828501748160135178),(959,75264524628593670587252920),(960,963872582959571002),(980,7584178224),(982,1094498968694874259),(983,1117026308049682566),(984,7584047136),(1013,164716107841344853558048101618971715108898),(1021,35738087735338),(1022,73446708122085550532780070),(1023,1094495670428688586),(1024,125359158403281),(1025,56631426211895),(1026,75263602214811197378969750),(1027,133605830647955),(1028,8117414155484147163275),(1029,50031738748950),(1030,1094503917638443206),(1031,1026940026482163865),(1032,5906235457),(1033,544999334170386520),(1034,1035947773545725979),(1035,614091710584585833374241325254),(1036,1026940026280878283),(1037,584376615431939793531317059724),(1038,56628540211242),(1039,62126769504288),(1040,109407313256530),(1041,1040450275608043655),(1042,6107389984),(1043,6107439163),(1044,7181131824),(1045,66526292607008),(1046,9150548933140145455136),(1047,36574175408367542557081632),(1048,1094477525801844870),(1049,282280554095039643588122443794),(1050,544971292731129894),(1051,1053963273782313099),(1052,136355885252793),(1053,66527701721141),(1054,118211527385238),(1055,16175112400),(1056,3691249689),(1057,450585),(1058,837771247731761298),(1059,35738087784480),(1060,117660630597718),(1061,1121523864993988761),(1062,963850593868234838),(1063,55314591967526261657600136),(1064,707150362641645626),(1065,2028448957264014187371642338213922),(1066,1094495120471548102),(1067,9150548936445525671993),(1068,1117010367546597430),(1069,75263602133733207933354120),(1070,1121530462063755417),(1071,614054529363309102598229131288),(1072,6789108968389319221384),(1073,1094504467595583658),(1074,9187528005075795230806),(1075,121508719665298),(1076,544997684231585830),(1077,134702188167317),(1078,66196252509633430609363084),(1079,15369650290),(1080,118211795427475),(1081,120410617757789),(1082,1035930179346415643),(1083,16711983288),(1084,9187564043773251289260),(1085,129206173802669),(1086,131957301846188),(1087,58827899101210),(1088,128108541304966),(1089,792727553399939208),(1090,1116998273120780461),(1091,1035947773277192231),(1092,65289669010057027776749704),(1093,130307833077932),(1094,2028404386284037923462673126735878),(1095,6912663594),(1096,264949393987766173110248816646),(1097,7181131814),(1098,66528171671602),(1099,121510196510876),(1100,1116976274834137143),(1101,1117021362931564587),(1102,9150666051479267909830),(1103,129207784136843),(1104,129207784038539),(1105,7969930299079226622057),(1106,517946946456313882),(1107,59380809154619),(1108,6107537440),(1109,18943527403751223005433429638244778050),(1110,62129588371516),(1111,1116998270905163831),(1112,1094495120404332698),(1113,62129588273200),(1114,864776894657568827),(1115,1026942225639637192),(1116,74962293209726508034818248),(1117,8080646800015419990166),(1118,123615100178949695544049670),(1119,616567288431679170618536394952),(1120,8634112159971199967296),(1121,2028439052534552579659745122729990),(1122,58337054090517623562469515),(1123,1121529363693240532),(1124,1049464071731683532),(1125,8892371075659052949657),(1126,7785160733),(1127,15089887047995372142626),(1128,1094498968963555482),(1129,136905573990569),(1130,118211594494102),(1131,120410617782426),(1132,1035949424760234184),(1133,66528171720760),(1134,6107578442),(1135,517964540790104090),(1136,247615514018863101733507317766),(1137,1094503367077224661),(1138,35737886261277),(1139,1085497268139204777),(1140,62129588420682),(1141,1121528813870252208),(1142,8892375597952793968813),(1143,32437740740630),(1144,68916704768357243251392650),(1145,6107512858),(1146,62129655570505),(1147,1117026313418997970),(1148,7584186472),(1149,1085494518957400233),(1150,544992184123187250),(1151,6107627552),(1152,14831779872),(1153,5905842205),(1154,6174670913),(1155,15052993570294655942722),(1156,6789122479188201341063),(1157,48384350666807),(1158,35738154893337),(1159,1035946675981140168),(1160,118761685926023),(1161,1121528813870252205),(1162,1121530462130856089),(1163,75264524574524633112617113),(1164,7584186416),(1165,50583642456123),(1166,56630755123282),(1167,1121523315976634537),(1168,1121523315976364201),(1169,1121529913046130869),(1170,936845488912662561),(1171,7584055384),(1172,7584047192),(1173,8966176093294126874824),(1174,1044962122311319752),(1175,1121530463808970968),(1176,14563549276),(1177,66526628208720),(1178,16442425404),(1179,1121529911972389045),(1180,50583642390587),(1181,1080963976328511520),(1182,14026506328),(1183,9187514494833447813320),(1184,1121530461929537689),(1185,986403780672577675),(1186,9187577545770603921478),(1187,1089970077414260850),(1188,37887237359087562859652910133361606792),(1189,73752592536779443454320793),(1190,1062978719844090060),(1191,9039940542243771400392),(1192,6107562016),(1193,128101225758808),(1194,1121528814205984976),(1195,9187573055923462799573),(1196,2028456387322249135360833805762570),(1197,117657945710681),(1198,8965919311140156309530),(1199,2454453842597238586166346861051922),(1200,7748497304351115518041),(1201,75264524642036289949368352),(1202,120960977158227),(1203,1040449725516660871),(1204,58830046847058),(1205,517964540253012019),(1206,1080993118353596618),(1207,8966198612941531087050),(1208,247615514129584100224161562642),(1209,9187523502575880781906),(1210,134705409056850),(1211,36271648796553706417479720),(1212,2271889873848535090615370251567138),(1213,279807395206457740615961870370),(1214,62129588469840),(1215,9187564043226314358984),(1216,9187564045425672847533),(1217,1053928080886423634),(1218,544757697290793403921059741836),(1219,118211594018951),(1220,1058460825156141226),(1221,108807788399861599707005000),(1222,124802287943730),(1223,66528171884636),(1224,544999334170198057),(1225,63779258589276),(1226,8929206035155875692742),(1227,116004651491354),(1228,8120926281),(1229,1121523315976626377),(1230,1062978719844090057),(1231,8966203116541158547657),(1232,132506990485680),(1233,34458149440711615975153682),(1234,132506722107585),(1235,74962366992199753001500882),(1236,1094504467595583690),(1237,972895730301067417),(1238,1044962121573015718),(1239,6241755206),(1240,102158438020457321854566470),(1241,20106926473090276269509791982956380226),(1242,1378133375638200343),(1243,522479686430359597),(1244,102158511920029105136517204),(1245,1085496717980950733),(1246,68915893012521213693763723),(1247,968389381894381703),(1248,7674768884197953224840),(1249,1040449725516931207),(1250,118207567044679),(1251,1085473625686343840),(1252,1121523863249158325),(1253,544998784414605404),(1254,8966104026352293486731),(1255,1058466873409495179),(1256,4462667441651053942844626727805068),(1257,127008761258150),(1258,136355885162676),(1259,8966180598543021744346),(1260,1040450275608019079),(1261,1044962120431689863),(1262,8929215044004330766538),(1263,73753441105024531137265723),(1264,35738087718944),(1265,6107389974),(1266,544986136809275424),(1267,122105197422659253173501984),(1268,8855495625551522644155),(1269,7584153677),(1270,8929264583050610270409),(1271,1085496168560664777),(1272,118761684885527),(1273,116006262300722),(1274,4624936612328584705021965742735496),(1275,120960977158219),(1276,73148646153823890047664332),(1277,1026942225773822109),(1278,269414857353121901619433675255980469988178276110704712),(1279,5368971293),(1280,131956025802833),(1281,1044962122311057576),(1282,1121523315238314134),(1283,18943527341845757527274319778310062112),(1284,132506990739661),(1285,132506923630797),(1286,1080993112984207494),(1287,9187564032779745624237),(1288,1121521666105204940),(1289,1040450275608289415),(1290,5839167568),(1291,1044962122311344342),(1292,1121521666105114777),(1293,14563377184),(1294,9187568547375831818456),(1295,75264561580636860640370904),(1296,1121529364297220297),(1297,1121523865061171353),(1298,1094495670428213395),(1299,1121528813870399704),(1300,601708682971479263127449272524),(1301,136905439715529),(1302,6912925776),(1303,120410281820243),(1304,1121529912375042229),(1305,134706416484541),(1306,7969817691493806317718),(1307,972895730300936330),(1308,7584178280),(1309,517970588104065111),(1310,1094498968963309715),(1311,73450582442805770187129014),(1312,1121514518809747640),(1313,130306826453197),(1314,118211594469399),(1315,8412701700842472407194),(1316,18943527411179467740962517548528091202),(1317,65289927079803932852248712),(1318,6494033124652764741768),(1319,4462667441652123926060145388503193),(1320,9187573052624927908041),(1321,9187573055923731357912),(1322,72846451628433328498606256),(1323,1058470170803519626),(1324,1117024664621220021),(1325,58827831918618),(1326,1121530463204868153),(1327,1121523865060548665),(1328,8412701696994047139994),(1329,63228495716405),(1330,66528171753532),(1331,123616834470152191827386402),(1332,544992186337779753),(1333,5838921760),(1334,2312442300960211771139970346336296),(1335,2434171435411844410366175868420162),(1336,1121522214183026840),(1337,1121529913046376658),(1338,837768498281513018),(1339,1085496168627699915),(1340,1085495067505270953),(1341,136354006221005),(1342,1117020815256895700),(1343,851282596369686674),(1344,1338782651207984607975840436797446),(1345,98414009008210),(1346,1044962120432017543),(1347,1089990971155439762),(1348,9187564043226314383574),(1349,1121523315305160857),(1350,100067437764751),(1351,517963990832963606),(1352,123616354679158742884614178),(1353,72846340947973834312122568),(1354,65893541236683935987531798),(1355,134706416558269),(1356,134706416525492),(1357,9150620994039631102016),(1358,1117024664621359281),(1359,299616854756740847033538379810),(1360,116009685147786),(1361,7748452263954849112118),(1362,1116998272919207993),(1363,105565598990369),(1364,1094503917571096746),(1365,9187343341550905589814),(1366,299615645683329272013247643682),(1367,9150422813659686715424),(1368,15089733922307694616582),(1369,66524815990816),(1370,50581897388064),(1371,14315123796898967068706),(1372,14942272563556993163270),(1373,292766414929133593),(1374,14905419607257672720418),(1375,7121294492848293650486),(1376,133605831155925),(1377,1094503917571219669),(1378,981904030141407378),(1379,120960977551507),(1380,5838733337),(1381,8117414157133615882380),(1382,29922832695026112912244742),(1383,73450914551760238665187532),(1384,601707171482019217629267410998),(1385,1121529913046163637),(1386,544994935586914384),(1387,8892398125847945208020),(1388,6107168797),(1389,58827899101234),(1390,8412701705241055789210),(1391,972895731106586825),(1392,98416425255046),(1393,1121528814071316649),(1394,8966135548799832473746),(1395,63778855551021),(1396,1035946125889290383),(1397,1035946125889290374),(1398,1094498968963571890),(1399,1094498968963571893),(1400,73450582456316567458594962),(1401,65288783381671362860073107),(1402,131957301944492),(1403,8412701704141543784598),(1404,5050919223204984827975908843937930),(1405,255045873673483131460744527882),(1406,1663046),(1407,522480784196984887),(1408,129206173646957),(1409,15369437304),(1410,517946396499173414),(1411,5906112541),(1412,118761685377159),(1413,8670987648569556943002),(1414,127008760782983),(1415,1040450275608436886),(1416,1058456975589851235),(1417,1089992620221554834),(1418,1121528813870399654),(1419,30225580726326076968878114),(1420,129207784546474),(1421,981890277789138976),(1422,7584022560),(1423,48384350765111),(1424,7674768869354546372744),(1425,119856968712225),(1426,1085496717980573866),(1427,864790096045736000),(1428,128655746220065),(1429,1085496168627437740),(1430,1040455773099180166),(1431,1094503917571063974),(1432,1035945574924869696),(1433,1094503917638443174),(1434,995415378779332754),(1435,119859653066785),(1436,960678044181140015910979174434),(1437,224308023312483),(1438,8966153565944704819334),(1439,9187505475537685807239),(1440,14631010397),(1441,8486321992267675230262),(1442,247615514129579596624601300998),(1443,9150638968851158327395),(1444,7969961829223346929810),(1445,990912328102027403),(1446,1058466873409249419),(1447,7584055328),(1448,10133700634),(1449,1085494518957547689),(1450,7969898751338826875028),(1451,7969898769480768733332),(1452,8966144564796388343986),(1453,1121528814205984944),(1454,7181394000),(1455,914332989407846546),(1456,58830046847002),(1457,132506453704913),(1458,990912328639144093),(1459,1053968769125630000),(1460,59380809351227),(1461,7785373756),(1462,1094503917571219657),(1463,1062978719843827884),(1464,8597119583839509921932),(1465,9187577560622870315189),(1466,936841642433953932),(1467,1117026313418735794),(1468,11326751249810657181730),(1469,544999333566095415),(1470,39216688545572550453213186462837874828),(1471,517972787932479526),(1472,1117024664621293736),(1473,102265051635847),(1474,59927343505434),(1475,1049465171511795922),(1476,1062978719844090065),(1477,58337386208434206351474736),(1478,120406858768467),(1479,869294795721678902),(1480,3959685149),(1481,65288783476248604570755208),(1482,981884778284761120),(1483,14832836721),(1484,131953609809974),(1485,1269782),(1486,1269911),(1487,1237018),(1488,1026937276696076429),(1489,8855256877040266960950),(1490,517972787999858726),(1491,16175112368),(1492,73148498570861897797746822),(1493,9150666051479267508390),(1494,2028399433919380983149711151349784),(1495,8966180598543021457585),(1496,1080993118353195178),(1497,1116991675178483832),(1498,1089988765688963158),(1499,8412701705241055862938),(1500,136355684065397),(1501,9150675030637351862389),(1502,124806650757288),(1503,1026919682631073959),(1504,134706416476340),(1505,6936682921528952782988),(1506,1116992770998689846),(1507,544999334170386488),(1508,1099011914909573335),(1509,1094495120471548039),(1510,123615100178949695544115210),(1511,990912328102273181),(1512,1058466323049701515),(1513,1121515060645560377),(1514,8412710711340798935190),(1515,1044962122311319761),(1516,136903225057464),(1517,1080993118353236138),(1518,8080367522406791356466),(1519,1085481871217492028),(1521,1121529363692978356),(1522,1121529363625943209),(1523,517946396499173398),(1524,1094495120404078731),(1525,810742502202212376),(1526,1053941280395296874),(1527,1026919682631098536),(1528,119857236893723),(1529,119857236893728),(1530,66528037625904),(1531,117659959230487),(1532,1053944579600334891),(1533,118211593576471),(1535,963872585039691799),(1536,1035911480870232087),(1537,1035926881885814886),(1538,1117019163639873575),(1539,8966144560948835467414),(1540,6912925770),(1541,1094495120404390089),(1542,47832514355238),(1543,7969961829223145488518),(1545,62126769537056),(1546,7969961796231957798986),(1547,32438814613542),(1548,968367938397724810),(1549,1121523315305357481),(1550,136355885498585),(1551,65894279435249244284600468),(1552,13282160193960348950568),(1553,950361788171845811),(1554,16711983320),(1556,1080969476101775532),(1557,62129588420667),(1558,837769598330101899),(1559,544971292731113504),(1560,7969961829223347151000),(1561,792721504878035025),(1562,6936696433977169379421),(1563,1824012830908153922),(1564,1080969473886396449),(1565,1837523629790265410),(1566,8120770592),(1567,123617129618052973334986786),(1568,963885782534955094),(1569,7896048723000072126550),(1570,6936696433977169445003),(1571,544997684231815223),(1572,1040455773099180175),(1573,299615645683257204522665443362),(1575,132506654941360),(1576,133596770172987),(1577,58830046847035),(1578,1121530463808970936),(1579,614082944101267425730824208416),(1580,14026473504),(1581,62129588420650),(1582,4362567736),(1584,1085496717511073962),(1585,66498926925102680015872140),(1586,9187573055923462799541),(1587,1121529912375124149),(1588,1085485170021507158),(1589,32989308665885),(1590,3959832605),(1592,8117414155484147163276),(1593,10884029392041627942946),(1594,3691249671),(1595,2434136767347830231678982132613144),(1596,1121528814205984849),(1597,1121523314298642585),(1598,62126769528864),(1599,124801818386491),(1600,108807751488354105707266086),(1601,1121528814138876109),(1603,14563278880),(1604,66524144877609),(1605,72846525428928117055299752),(1606,1035933479625818154),(1607,106994141375484726920749101),(1608,8275485592711739642850351350562826),(1609,136905372631213),(1610,101709188128800),(1611,123314861323729655803740198),(1612,19940691821695221934719340174572306466),(1614,65288746582760457151651976),(1615,7932775542222855282762),(1616,9150404801458388541468),(1617,136354072559709),(1618,116004383023159),(1619,75264229273503114548084790),(1620,75264524660127115389788336),(1621,1058458625931436205),(1622,539769060099315557196938428422),(1623,1121530462130839705),(1624,6912663600),(1625,11879145531),(1626,8121000024),(1627,544971293066715168),(1628,1121528813870317752),(1629,981902378725490711),(1631,8117414164280642871450),(1633,792721504743784529),(1634,4381530368342877992106098368331910),(1635,247616118039010515035940519970),(1636,837769592356388891),(1637,963870385950048399),(1638,8117490718327281238164),(1639,75264635376620353927921863),(1640,66196547657538609962229900),(1641,55617266144289887205113992),(1642,65288783476248604570755222),(1643,544997681681326112),(1645,7674566196924746129544),(1646,1085496715363328157),(1648,1121529912375025817),(1649,56631426211878),(1650,564566249851307184059699069068),(1651,64684505060910222651138134),(1652,74960116241692341310070841),(1653,810742502202245148),(1654,75263491412736369298186390),(1655,1080962878159519856),(1656,539769061058762446553242501160),(1657,594245071879327059109264850984),(1658,1085496168627544240),(1659,128657491050589),(1660,1121529913448792245),(1662,12886179873),(1663,297137952068374072137322389544),(1665,1049464069583937707),(1666,102265050841121),(1667,517972787999858743),(1668,8892353066758370107560),(1669,74962256293718160368271494),(1670,1117021362931859576),(1671,1080992565912535083),(1673,3959660566),(1675,12886147105),(1676,981883686357368922),(1677,10470228001),(1678,1117012566838542363),(1680,106114953126000),(1681,1117024659184517152),(1682,1121528813870252225),(1683,106115221528733),(1685,8043649714780571410522),(1686,1117026313419038930),(1687,1085481873164558512),(1689,119859250438202),(1690,1117012018358452376),(1691,6493974575107688980616),(1692,8412584596254762442891),(1693,126456722931745),(1696,1058470170803527819),(1697,544997684231733304),(1698,8117436690524915581076),(1699,66528037625944),(1700,1085496168560468137),(1701,564558995374124356240726499467),(1702,981886983817609243),(1703,2129900615736198756450881027457048),(1704,7674638256167917273222),(1706,544997684231667760),(1708,1040455771018895529),(1710,1080981568514555993),(1711,282280554353303067819310907410),(1712,544998784414572632),(1713,614090803520885369427733446712),(1714,1099011915513651410),(1715,1117024663345430617),(1718,8855504637700055998634),(1720,1117010367815032890),(1721,864771402066083873),(1723,986407080079843475),(1724,7584145495),(1731,1012671526310898963758530707488),(1733,968324503526703130)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568800,get4 s2568800 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568800 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14460cc819d0b71 0x10b4287838507dd 0xfbe1f48511089a 0x236c32686e71841) (w 0x10bc482450f919e 0x2f861b38270920b 0x2ff60c3879506ca 0x213a424cbe11091)) (q (w 0x23fa019c03301ca 0x2f865fe884f8976 0x30463df8c69011d 0x212409c8be10f69) (w 0x53c01081109843 0x309e017808f011a 0xde2626c2510f7d 0x2d4408a8c5f85b2))) (q (q (w 0x310c017811917fa 0x212409c87b517c2 0x2d8c62647b58f2a 0x1ee4060814f011e) (w 0x2f861238c43005e 0x2f846108b510221 0x4645fe87950f6a 0xd944248c43005e)) (q (w 0xd6c67347b59092 0x2f860c687b496a3 0x5da03ac07519c9 0x2ff40888c21818e) (w 0x2d8c66b87be9887 0x7c404787c3189b 0x6ac08a805f0626 0x1dac5fe87b901e6)))) (q (q (q (w 0x30413883650f2a 0x63401a8c430176 0x23c1ef8ba098df 0x7c40fb87c3189a) (w 0x8401281150626 0x1ee462180c118de 0xd40c6876b17fa 0x2e8613883650f2a)) (q (w 0x1e9c3a187b7043d 0x9c41b2879517fa 0x31362cc86009887 0x31be035843f011d) (w 0x63403a80c116c5 0x18042bf865080eb 0x28643e1885700ea 0xd40c687b918de))) (q (q (w 0x12ec5f0827106ca 0x2ff42f640759742 0x1ac50c87c310ae 0x9c41b287950f72) (w 0x1d43df8ba10976 0x17b6217881080eb 0xd40c68075011e 0x12ec13883650f2a)) (q (w 0x2ec0b340759742 0x1d41238c429743 0x32165fe8b1c80eb 0x2ff440f865d10ad) (w 0x17b40464c9b8f2a 0x63464287bf18d2 0xd943ca80350366 0x14da2f6c07504e2))))) (q (q (q (q (w 0xdd419c81690a0e 0xb640f8808d085e 0xd40c68bfd022e 0x2f8413883650f2a) (w 0x32162f684bb00ea 0x6ac1d083cd0059 0x7ac042805f00d6 0xd40c680f903e2)) (q (w 0x2322016c0bb0182 0x232604281fb00d6 0x9c46481f51935 0x1efc016811501e6) (w 0xd940c687b916c6 0x12ec03a803504e2 0x321405d80c10bda 0xe8401483de805b))) (q (q (w 0x17c03581150356 0x23404381f103ea 0x321406080bb005a 0x1ee403a85ed0976) (w 0x1efa014c035031a 0x21c016cb63169e 0x16c20983a1006e 0x2ec283884d041e)) (q (w 0x1a40b2816b0182 0xa45a88bfd0f72 0x1d60c687b504e2 0x2322f6c5071435) (w 0x215c1bc8247120a 0x10842838bfd0296 0x5941b2879502d2 0x6343da868f017e)))) (q (q (q (w 0x1d4138802916a2 0xae407f80b28297 0xdc1d0848f0906 0x17c42682810296) (w 0x2fc0b481650842 0x2d443dc80750d1e 0x6343da82710052 0x31c5fe817680eb)) (q (w 0x21c283802c8297 0x2fc347806902d6 0x6345fe87b90182 0x5a42f68110805b) (w 0x1d4017814b005a 0x9c40148b5117fa 0x442016c18d0f6a 0x59428380711436))) (q (q (w 0x2d440c68bfd02d2 0x52c01682710052 0x10bc21c8c1080eb 0x10865fe85368297) (w 0x1efc03b80370955 0x141c21084390296 0x2fc347806902d6 0xb45f080750182)) (q (w 0x1ee40c6802916a2 0xab44e4402984e2 0x1d60148704805b 0x99a0a5c0290e45) (w 0x33e2133c1b3036e 0xd5434744218612 0x285c48f435386a6 0x1ed62e586668957)))))) (q (q (q (q (q (w 0xd3c17080750e45 0x1dac5fe837706f2 0x21361b2827080eb 0x21343ca825100e9) (w 0x24165fb81769193 0x25433b49c997fa 0x2f8614d8676942f 0x19324bcc1e512f1)) (q (w 0xde2608c64110ae 0xa44ad4c85848e 0x1e543b582e30c9e 0x23343918bb5109a) (w 0x23365da884d0f2a 0x183433284451881 0x31a45ad85c90b76 0x150c2a4853b0f82))) (q (q (w 0x23343e188c90f7e 0x31a462c88ea92b7 0x188c49784bb17fa 0x1efc46687c312b6) (w 0x1d24adc5491192 0x1f0a620c601048e 0x321c49748cd919a 0x180443c842f0562)) (q (w 0x23342ca8c43048e 0x2ff42a4895b036e 0x2432466c8c90f7e 0x1c1417084cd119e) (w 0x146428e87230052 0x1dac3d387430f6e 0x14e429b8075049a 0x1e524adc42f17fa)))) (q (q (q (w 0x256e138895b06ca 0x21925dacbb51821 0x15fc5da87c3111e 0x1e5462088c90ed6) (w 0x1efc13881fd06ca 0xb0a621c95b1192 0x1994335860706de 0x2af421486bf0816)) (q (w 0x15a423a83a700ea 0x7241d082970ad6 0x1684432859f0d1e 0x1edc2bf8bb50f86) (w 0x1ee43b587a70e86 0x1e543e088c90f7e 0x2c944ad87951882 0xf8458c88c90f7e))) (q (q (w 0x310c2e085c90b8e 0x1d61388365119a 0x2ed468388650f85 0x1f04464876b0afe) (w 0x1ef442687951882 0x256c46487bf00ea 0x13e4057846e80eb 0x168462b436f8906)) (q (w 0x1e5446487bf17fa 0x1e545fe88e488df 0x15ae5a8872309f3 0x1964303c4bb1205) (w 0x15ac16c874390ae 0x2ff42378b510e46 0x9c41b2833904e2 0x15ae5fe874288df))))) (q (q (q (q (w 0x7242b485b1111d 0x1f0c1a98c108b63 0x16c43dd88650b32 0x23243df876b0cce) (w 0x188c19c857f04e2 0x315c3ca435388de 0x16c619c884d17fa 0x8c443d8411141d)) (q (w 0x167c319868f0742 0x1ee43de85b10b42 0xad403a88c90f7e 0x52a1a9c35308de) (w 0x264097414b89f2 0x2ff40a58904825f 0x11be426814b90ae 0x15a227cc3f3179d))) (q (q (w 0x72407e85b18a76 0x1d42bf846f10ca 0x8ea3a1c76b1192 0x8442ec8a0f083a) (w 0x18d4319868f0742 0x9c403a87430f72 0x1efc2cf85a106a6 0x5aa3a1c8c908de)) (q (w 0x27ec036816d020a 0x1c8c1d087050272 0x15ac2408ac505c2 0xb641b286590f2a) (w 0x186c134828b0586 0xd4c3dc876b0c3a 0x9c4569868f0b3e 0x23243df85a100ea)))) (q (q (q (w 0x1684649868e820b 0x41431988c90f7e 0x7243a1854715a6 0x165413880750ed6) (w 0x232423788650f7e 0x31a42d88ad2820b 0x1d43b588650392 0x1efc082857f04e2)) (q (w 0x9940a540759192 0x1d408288c90f7e 0xa601489c880eb 0xb6442b8a1b0cb9) (w 0xa4391851d11ca 0x213403a8bfd0f2a 0x1d61f084288053 0x20342a283cd16b1))) (q (q (w 0x52e1f484f4820b 0x9c625e84c10d81 0xd4e21b84330d81 0x19aa21bc3ab0949) (w 0x111c250446f8682 0x13f45af85008ad7 0x1a3e0bf86f48b63 0x1bd617c830119dd)) (q (w 0x1c1607580ed0db5 0x1c8e3c882e30ef9 0x1d0e3bc804714d5 0x1dae3e6812b0f19) (w 0xcaa3d3c40f0ba9 0x94411f47b784e6 0x129c23b8458847f 0x2d8c52a47b9894a))))))) (q (q (q (q (q (q (w 0x1e3c02389e08f77 0x21362838b4e8f87 0x281a3e1c2510f85 0x542b18ab70676) (w 0x9140ba8249049a 0xaec103882902ee 0xcf42f481748677 0xddc06b82db05be)) (q (w 0x11ba42bc17706f2 0xefc4d085c90d72 0x11c3ae87df0f66 0xe943b189068d73) (w 0x23c4214842d0f82 0x11d45a6850107c2 0x1eec4fd8a610736 0x47c09387310d72))) (q (q (w 0x92412687cf0232 0x87c4128175048e 0x1f843ae87df0f66 0xdaa35cc7f5008e) (w 0x34ba19dc36d0676 0x1fc23ddc5030822 0x1ecc3e186b90676 0x1e3c023875d0fbe)) (q (w 0x1cc40c7829c8677 0x1c4c0ba8119023e 0x11c0bb80c7019a 0xcec3d183670ef2) (w 0x10444e0429d8f1e 0x1ae60c68b548677 0x43c08983db116d 0x1f0e09881648f1f)))) (q (q (q (w 0x21a31dc0830c75 0x64c04740318062 0x140c44b85048fe3 0x225e123808e90cb) (w 0x1c3245bc42f02b5 0x2e3425148c9830a 0x2a543ca48cd8a6a 0x256e2088988920f)) (q (w 0x3c65088a1901e1 0x2a1c32c848508e5 0x26261fb85c2890b 0x5ec67e81350c61) (w 0x110e1eb84429383 0x126a4e4c17b0109 0x137c18a449b8a1a 0x324c319895718aa))) (q (q (w 0x164218ac1b1036e 0x18d462a4a078792 0xf142f742fb85f6 0x2b40d04a0f8782) (w 0x2a56261853494ab 0xe0a117c55b045d 0xa72562c25f061a 0x8445924b5186ca)) (q (w 0x2b160c98ac4964b 0x16da465c2631195 0x20fc22745b7872a 0x20fe41f88b8889f) (w 0x236250ecc251439 0x15444bc48d9872e 0x2d560c68c2692f3 0x245a01cc3970071))))) (q (q (q (q (w 0xe2404d4917831a 0x293e0c68a4e8137 0x22fa1c4c38908a1 0x104457c4451984a) (w 0x28632080a0917f 0xcba1ccc3990b6d 0x110401c432f836e 0xf4607483d08073)) (q (w 0x222dbc4dd1795 0x222a57cc30d060e 0xc565ad88eb062a 0x10a2445c24912f1) (w 0x18542584b5993ee 0x2b9e1a28ae696bf 0x1a2e34586a104ad 0x30d2350c5dd0bfd))) (q (q (w 0x2e3627a84ef0232 0x187a1fdc41107f5 0x18cc6674bb5859a 0x17fc68185f89823) (w 0x309e58c85d71712 0x30d638380cd0ed9 0x5140a0804902dd 0x50611a81688093)) (q (w 0x8d637f82f10f21 0x52a620c1930225 0x30b410b414b8256 0x11a41458620842f) (w 0xf7e1ef881a985b 0x33f240dc04f0289 0x1e92621c17b02d6 0x1c8c3b24c57830e)))) (q (q (q (w 0x1e8417187f68e47 0x122c31f4c698eee 0x32f617188469937 0x38c4304cc18fa2) (w 0x335e4078a4a999f 0x1c7266cc0e30165 0x5a266fc341069e 0xa2c30f40498092)) (q (w 0x1ac0b54ce588d6 0x140c589850499cf 0x16fc11785c69627 0x2240c6803c8b8f) (w 0x36c3b9403d8116 0x33ee50c8a2299f3 0x2a4e24488011525 0x30e629a8c390a65))) (q (q (w 0x1e8233bc7850ced 0xfe44e64d018872 0x340e21c878c939b 0x2dca17fc5d705fd) (w 0x6943104b738c6a 0x12cc2808ae1014e 0x1ffc232891107f2 0x34565b985c69a23)) (q (w 0x128c25083ab19f1 0x14e421a8c3a99f3 0x89c33a4d1f8a6a 0xdd40f1866b156a) (w 0x8940a64d2986ee 0x1b04340867d0172 0x2ec3e140b98726 0x8960178a4c829b)))))) (q (q (q (q (q (w 0x1a062ca8a93143d 0x12dc25985731009 0xe0a2b9c0e9060a 0xabc08847c3860e) (w 0x2fc46a64a93822a 0x34be029842297e3 0x17ca664ccc90ed9 0x22c41414d3184a2)) (q (w 0x2cf60038b3c9a7b 0x19d2510c6051441 0xb6c16f8ab7182e 0x101420685b2982f) (w 0x79c0ef85689a7f 0x2d6c20d88ea9a9b 0x355e2a288069aa7 0x356e22e84d70965))) (q (q (w 0xed45b68a3713a5 0x2b046074a378a8a 0x2432607c45d0eb6 0x22be38a87a5115e) (w 0x3422486c9bb184d 0x14f43c44c279a92 0x2d0c3ba4d098f16 0x38c073873e9687)) (q (w 0x164e37385929a93 0x8326b4cb310859 0x2ae40958d6b8d3a 0x32c40bc821d0252) (w 0xda43be4d6f911e 0x35bc0bc87670256 0x357a6b7c73d0f26 0x90419581c30446)))) (q (q (q (w 0x15aa195c329048a 0x28b41f184350a62 0xcac1028b311ad2 0xda43be812b104a) (w 0x35bc06d80d50ece 0x1cf43cc85af0c0a 0x1e743ca87970026 0xcae0118025165e)) (q (w 0x1e5c58d81711add 0x12dc25d80130b5e 0x2cbc3ce832b0042 0x13c22b5c023004a) (w 0x1e5c2b58d5f8a1a 0xcae1958987088a 0x24722b5c465130d 0x10c45164d6f84e2))) (q (q (w 0xda43be8ab11ade 0x1e4c3cc8a6b0ece 0x2bf42824d6f8e7a 0x5d408c8d6f088a) (w 0x2cc43ce87950026 0x94597832b0ad6 0x14c448e4d6f8046 0xf8427e8a2d088a)) (q (w 0x15ac3ce87951ad2 0x8c0128b2f0656 0x2aac3d24d759ade 0x12ec26180db022a) (w 0x2c9a555c91d094e 0x1e3c019825d05f2 0x54c2178d01124a 0xf842828a2d02ae))))) (q (q (q (q (w 0x1e743ca879b1ad2 0x28b20a9c52102f6 0x1d9c06d84a50a62 0x35d4555844502a6) (w 0x5ec67e8d171662 0xcac2b587951ade 0x640128b2f0f3a 0x1cfa00cc0210046)) (q (w 0x35a20a9c04f0266 0x640a9850507c2 0x14c43b1827082a7 0x1e64516891d0862) (w 0x1cfc01f873d0f26 0x640a9844508d6 0x2e420a9c55f092e 0x29aa0abc71f19fa))) (q (q (w 0x1df41b4876719fa 0xb220a9c15302ae 0x9a406d8157837e 0x28f43108767165a) (w 0x1514450873f08d6 0x6424b81530f3a 0x2a46ab8c0682a7 0x15144508aed0e7e)) (q (w 0x54c3ca80190f36 0x352468b81768657 0x301c45880c700a6 0x1e4e0a987950f36) (w 0x13c39f80a715d1 0x1e5423280190f26 0x14ca00cc32b02a6 0x54e21a842b0786)))) (q (q (q (w 0xe82195c5811a0d 0x24ca3c9cac316da 0x14344b447958a1a 0x249624081108f37) (w 0x34ea555c34f0e55 0x2040b24ac39aaa 0x124c1d040838106 0x334a574cbd90cb2)) (q (w 0x107c0b542f985f2 0x2492036c06d0476 0xac25b423b890e 0x14dc2f5846e8057) (w 0x20bc29c446f93c2 0x131c493492584a2 0x191c5b54b6d8a2a 0x2442669c3750a6a))) (q (q (w 0x7dc5d54d2d9a5a 0x7e42d64d698aee 0x1afc31443dd87ba 0xbbc32487409adf) (w 0x111444a474185d6 0x2ab44db8c3e9aeb 0x10e44938b6d1876 0x26de325858b05ba)) (q (w 0x35ee29985e7131d 0x19f41b283450e39 0x199c467829f0e3e 0x79c38b87270bce) (w 0x17cc14f8a908bcf 0xa643144a918cce 0x2a442e585d3155a 0x162c61d8c370bce)))))))) (q (q (q (q (q (q (q (w 0x1c9c409864b03ce 0x145431287210e2e 0xd9c61f871a8bcf 0x2a4438f85d31afb) (w 0x14ac61d87411322 0x1c5c39385e70996 0x179e28a86250e42 0x337c1a28d7d0e3d)) (q (w 0x2a4638b87270e3a 0x11526bec8db0e65 0x1c6c44a82c5012e 0x1c7c33e83670536) (w 0x1ed445988cf0446 0x2f1c2c689b90a7e 0x1d1436e86cf0c9a 0x132c2958c3b186e))) (q (q (w 0x14642f38d7d0986 0x1c5c393850d0a2a 0x179e39986250e42 0x1634556829b0c51) (w 0x174c312864d178e 0x2a4418d83508b1b 0x1ad42c68741053e 0x174c2e886c10d7e)) (q (w 0x1c5c3938a65131e 0x132c31289930e42 0xd462f38733098e 0x179c1a88d7b0c95) (w 0x17021a8c7330c4a 0x223c0de458d9ada 0x92c12786750d22 0x17461038c2b1052)))) (q (q (q (w 0xe841e68b5f0dd1 0x24bc1d08a510ebe 0x2e9c6a98a1112ae 0x2ef458a45e78b2a) (w 0x2ed432c46b5977e 0x1c8622e86330966 0x1d7e2d08a790cb9 0xe5c26a845d121d)) (q (w 0x29e656f890e94a3 0xaa61468a7f0551 0x2a461ae835f001d 0x28441d08c110961) (w 0x12c42b78a3e95bf 0x15bc05484b896bf 0x30b25dac61b0c3e 0x194c2588b5f0ade))) (q (q (w 0x312c29c4b5f976a 0x2aec2f445eb8bd6 0x116623d84588bd3 0xa741b488410ef1) (w 0x1c4c5a887a30316 0x142421a86c08317 0x22a426685350a72 0x9341768378853b)) (q (w 0x141c4fb83fc85db 0x5cc04b84f48e27 0x1d74128821e8ef3 0x1e8c02387df0f66) (w 0x4943bc4bb596a2 0x312e19c83748ef3 0xc040fd80c114f9 0xbe403489470066))))) (q (q (q (q (w 0x6340178023011e 0x6344e84d6d8316 0x1b646b6808c93a3 0x62c0c680bb0212) (w 0x1afc23a83a09adb 0xbac0878abd006e 0x5a419c8c5d05b2 0x1d0c4e8805f1ada)) (q (w 0x203c50c87c10ff2 0x5dc06387e1149e 0x1d743d9821f048e 0x6340ba81190fbe) (w 0x10d4218842f0316 0x11c29a85070a72 0x312a3a1cb510f46 0x1f06089816905b2))) (q (q (w 0x940348039128d 0x31bc046808f0742 0x1fe60c687e1005e 0xe844a385dd0845) (w 0x23c0298037006a 0x1fe436c805f0116 0x1f0405d80c1017e 0x14d421785070e86)) (q (w 0x2ed43fa87e10a72 0x87c1238177018e 0x4643ef875d0f66 0x2d443d1804702ea) (w 0x19a2eec18b031a 0xe844a3806d02c2 0x1440298037006a 0x1b6402f808b011e)))) (q (q (q (w 0x30405f8b630ff2 0x19e0c687e10176 0x233c60f84750d81 0x14dc0a983390862) (w 0xb6428389fb06ea 0x19c35c81130f82 0x1f840c685dd0976 0x31c5da87f50316)) (q (w 0x87c126824702ee 0x4643ef875d0f66 0x2d443d1804702ea 0x2dc1a4805c80cf) (w 0x1b0428b8abd0cfe 0x10c408d86790cda 0x10b421483c1002e 0x17608e80930492))) (q (q (w 0xd3c334847f0171 0x14dc0a98431156a 0xf8428185070a6a 0x1cc409087cf00ba) (w 0x93408c809300ce 0x1d740bb821f02ea 0x11c07a87df0f66 0x11e0c58b510f46)) (q (w 0x1761d584c30949 0x5d2033c0750a09 0x19e03380b78232 0x5e205cc43913fd) (w 0x1274215411b81aa 0x62e58e843902a7 0xd26489859517ad 0xdd228bc8bd0999)))))) (q (q (q (q (q (w 0x299c46787b50542 0x19fe4678cb68bbb 0xf1c26382a310a5 0xdd4328864d0446) (w 0xdd418f82c48db3 0x18641b0473182e6 0x188c23289de8e87 0x18943da475d808e)) (q (w 0xd045e988468f47 0xb36166865c8f67 0x2b3a2a5c53d0a95 0x11a3e0c5451376) (w 0x14bc27947cf965e 0x142c3a247df884e 0x10c429947e18a12 0x1c841d0450b8a16))) (q (q (w 0x81c58b47f59422 0x16c0fe8b168ff3 0x1c243fc870f07f2 0x228202dc6f90e06) (w 0x1fe4387805b131a 0x2bdc023844504e6 0x17c09b80ef180e 0x1c0c37c80050016)) (q (w 0xd9c37e870b0e12 0x284202dc3650dfe 0x184c38a853b1616 0x261c5848445112a) (w 0x30ca429c06f0e16 0xf840b2842906fa 0x119c57b8505013e 0x147c40c8086813f)))) (q (q (q (w 0x14142808b490036 0xc4478401b95ee 0x14ec52b8b0b117e 0x111444a86130e2a) (w 0x214c04f86fb0036 0xd9c37e86ff04e6 0x6e3858365008e 0x136459f877f1761)) (q (w 0x184c1d087150a76 0x1c2c222845b112a 0x1bfc1b386fd04e6 0x2694388403186ca) (w 0x20641ec809f87fa 0x2d241f089fb0a3e 0x1c01885050a02 0x1c42018c3670e16))) (q (q (w 0xb141fe82d9138e 0x140406383e102c6 0x1bec2338af70a0a 0x6c034806b0062) (w 0x2c5c0fe805b0e16 0x1bfc384804704e6 0x1bf437c870306ca 0x2bf427e401b86ce)) (q (w 0x235425c89fb0746 0xc63858179018e 0x111427d8b110c25 0x9cc00d81190062) (w 0x1bfc1b386fd008e 0x223a00dc36500b6 0x31c16481790646 0x7242b683a30972))))) (q (q (q (q (w 0x2bc429d85450e1a 0x119437f86fd000e 0xf84605809e8063 0x289445886ef13f6) (w 0x1c2c01886fb0266 0x16c1b2801b06ce 0xf844fd87fe8037 0x14ec2a385b9189e)) (q (w 0x9a4139804715da 0xc610382650ff2 0x1fe4139826b0ba1 0x147c5088a2880b7) (w 0x16c388409f8a42 0xdf6576804684d7 0x6c387803104d5 0x1c2c38487030df2))) (q (q (w 0xd9c1b286ff0dfa 0xc63c98d108037 0x61c380801b1a35 0x2ab456a401b82f6) (w 0x1934298852d098e 0x11a135c62511b6 0x1b8464045d198a2 0x7a421085428df7)) (q (w 0x16d2381c3670b2a 0x140f7477f9676 0x1886310804690a7 0x1882446c88d0649) (w 0x182e222853b0c16 0x2dba45ec9d7008d 0x2dba45fc3650a8a 0x5ec4e3494786ca)))) (q (q (q (w 0x1fcc5ae87d0931b 0x275e59e8046938f 0x277e3cf87a30f41 0x25ae193896b09e1) (w 0x27fe4898c650d69 0x1752533c1870e01 0x65c1644acf844e 0x18943064aed8336)) (q (w 0xfac27a4b0b889a 0x49408d4b118252 0x10ac4b884288237 0x269c31b8d6492e3) (w 0x218e43180468c6f 0x11a597c54516e5 0x1814149446588ca 0x9fe13f80468527))) (q (q (w 0x11a142c285008d 0x187402346358c6a 0x186e30d80468c3b 0x11a30fc61f008d) (w 0x181431e45458a8a 0x20c641880468c7b 0x11a2a1c6050a85 0x181414846158c2a)) (q (w 0x11ce30284728523 0x11a22ec45d008d 0x1814238446188c2 0x11ae235804688e3) (w 0xa52234c469008d 0x181414742958c0a 0x18ce3198046851f 0x11a145c28b008d))))))) (q (q (q (q (q (q (w 0x22c402342898512 0x152630285489163 0x11a463c605118d 0x23dc02348d191a2) (w 0x24de49b804691ef 0x26524d3c9a7008d 0x255c02349958c0a 0x267e4cf804692af)) (q (w 0x11a406c80d008d 0x1d6c02347578eae 0x287e3028a1e8eb7 0x11a529ca53008d) (w 0x18144f649a99352 0x215642a804693db 0x27724fcc60513f1 0x181451549dd8c0a))) (q (q (w 0x28c651880469457 0x11a40bc817008d 0x28940234ac19582 0x2bc65788046944b) (w 0x11a577caef008d 0x25bc02340fd81fa 0x1146302845092df 0x28ca569cad3008d)) (q (w 0x2b440234a338c0a 0x28763028a1c95a3 0x16aa54bc605152d 0x2ddc02345ab8c0a) (w 0x24ae4958046967b 0x11a59fcbcb008d 0x18145dc4b499792 0x2dce3028bba96a3)))) (q (q (q (w 0x11a143c287008d 0x18145f242d185a2 0x2b96572804696ef 0x11a5d8cbe9008d) (w 0x1bbc023495d92ba 0x2ed660580468ddf 0x2a625dccc07008d 0x2ebc0234a998c0a)) (q (w 0x248e4918046975f 0x11a554caa9008d 0x28f402347ad8f5a 0x15863028560947b) (w 0x2ea23d7c7af008d 0x1adc0234ba98c0a 0x201e40380468d6f 0x11a141c283008d))) (q (q (w 0x238c0234a3f947e 0x1ffe3ff804691c7 0x11a5ddcc65008d 0x1ff40234a299452) (w 0x185e30b80468ffb 0x1712198c6050661 0x181419745c58c0a 0x11b6302846c865f)) (q (w 0x2f025e4cc67008d 0x4140234bc18c0a 0x2cce5998046820b 0x11a210c421008d) (w 0xc5402342fb85f6 0x2f2e3028c1c862b 0x12125e9c60517c5 0x181454344858c0a))))) (q (q (q (q (w 0x16de2db8046950f 0x11a349c693008d 0x29cc0234be39822 0x2c4e3028b1294e7) (w 0x11a5f2cd11008d 0x27340234be99a7a 0x301e6168046939b 0x11a605cce5008d)) (q (w 0x28dc0234c119a2a 0x18163028680946f 0x11a340cd57008d 0x6402347938f26) (w 0x2b7e56f80468033 0x11a390c721008d 0x149c0234c0f981e 0x30766ad80468a4f))) (q (q (w 0x11a2f3c5e7008d 0x29440234c2d9a5a 0x2d7e5af804694a3 0x11a2b5c56b008d) (w 0x1fd402347c18f82 0x27e04f80468feb 0x11a018c031008d 0x27fc02348bf917e)) (q (w 0x30ce670804693ff 0x11a31bc637008d 0x6344364047965e 0x144e2898b6090db) (w 0xdd2597c46507fd 0x14f42da42e185c2 0x1e2c5bf878896c3 0x2b6c15186109897)))) (q (q (q (w 0x5140b54c5184de 0x16045d24c659596 0x17cc50385f098cf 0x1e246838764940f) (w 0x341c3b34ce18f16 0x1e32672c79d0f3e 0x6043964d11963a 0x34b61398a5a9a2b)) (q (w 0x1c6a229c99908a5 0x181e38d81810c0e 0x277269ac3951a69 0xe0a69ec4fd0902) (w 0x2a9446d4d57816a 0x28443bd83651ab7 0x5a420b80a508e2 0x4e425d877102d6))) (q (q (w 0x1dea6b2c4810c0e 0x23326adc4bb1ab6 0x28426b6c02917ee 0x30c0b38d5b082e) (w 0x12046b2835706b2 0x4e43b88bcf16ca 0x6146b689010c0e 0x181c09c84bb0dfa)) (q (w 0x91c2bf86029acb 0x61c1bb864b0eee 0xd5c3b38bc50f46 0x105c3ba816b0672) (w 0x1dec20883f3082a 0x136c26e852114c2 0x4e425d8771101e 0x236a6b6cd650c0e)))))) (q (q (q (q (q (w 0x2ec1ed810f05b2 0x2d94240847109c6 0x14d44668507018e 0xa430381390976) (w 0xd943b343db8ef6 0x35b46b283db030e 0x11c420b8ba087b7 0x137c46b852114c2)) (q (w 0x35b41ed8a1909c2 0x181c3b881391aca 0x1d9c0c388fe87b7 0x11c63b684bb06ca) (w 0x11c2270c109010d 0xc446ab43db87b6 0x6140c386fd0ece 0x2e3c01a87f088e3))) (q (q (w 0x1d9c0b1835d157e 0x6140c384710dfa 0x1dc440086070bda 0xd141a18bac8bdb) (w 0x236c532864b03ce 0x12ec39a876f178a 0x6140c38bad8ef6 0x12ec28385ed0a6a)) (q (w 0x2eb22f6c3db0eca 0x2eb625d8535030a 0x162c2e9826f1add 0x1ddc55688130f46) (w 0x2afc33385c911ce 0x1cd43b78d570672 0xb640f3857f0ed2 0x236c28c85150c96)))) (q (q (q (w 0x12ec3b38bad178a 0x19f22c5c77b0c0e 0x278461d8667044e 0xbac17786450682) (w 0x1d943b487350ede 0xf2425d85350ef6 0x2eb6312864a955b 0x1dec3b28847155a)) (q (w 0x162c0c388110976 0xf6e1ed87650976 0xa45bb8a2d0ee5 0x25f44d487748b17) (w 0x10ac51689770ee6 0x10442c589270a2a 0x1fc43bb842f0836 0x100c0358c6f0052))) (q (q (w 0x1dc425d8a1909ba 0x2afc01a81db0c82 0x1db22c5c3110706 0xe842088a6116d6) (w 0x5440ae80c10fe2 0x234c08b85a50c46 0x2afc01a858b0cba 0xe0c19c81810e36)) (q (w 0x162e0bd87710622 0x1e3a408c1810e35 0x1d9a248c39b0922 0x203c01481871716) (w 0x5ec3b881170976 0x61c3b34977848e 0x2fc5bbcb8f155b 0x23403589771717))))) (q (q (q (q (w 0x25de408817b010e 0x5ec0ae83831559 0x5545db4d579022 0x12043b3876d0706) (w 0x1dec1d081870f2a 0x203c50c83d50052 0x5ec3b88d57022e 0x204408841d085e)) (q (w 0x2ede1ae8b8e8103 0x45c400863b155a 0x2e2c408817b0ee2 0x5ec4bb8081010a) (w 0x1e6c3ba463b9022 0x12e440b876d088a 0x29f41ed85a70ffe 0x7ec08a83d70886))) (q (q (w 0x1dc401180250042 0x1d9c1c18811157e 0x25722d3c17b030e 0x1db4286812b14ca) (w 0x169c39b80530a06 0x5443b28a7f0ef6 0xd1c2c5833902c2 0x2d8c0c387670706)) (q (w 0x18ec03c80c10176 0x1e63b8817b1022 0x13c05380210e6d 0x1e44a4810f0b4f) (w 0x20440bd87710102 0x2edc5e140798c76 0x206408817b011e 0x162c0bd83db0ba1)))) (q (q (q (w 0x58c3b285010eda 0x1cc1c183470672 0x29c0c387670102 0x1e440887370156) (w 0x5ec0878021022e 0x17b45f440738c76 0x14c02780f302ce 0x84039800b00be)) (q (w 0x20440bd8117021e 0x355c04740738c76 0x2ddc039807902f6 0x1ce4088073017e) (w 0x2e3c55f89f502dd 0x5ec3b88307061a 0x1e608581031022 0x2140438b631851))) (q (q (w 0xbf403480788103 0x1e60398811155a 0x204403482fd1559 0x8c41b0463b80e6) (w 0x2142d3816492ef 0xc1c1868b8f157e 0x2ab407c881102f6 0x1faa2d3c0730c76)) (q (w 0x1944327824f0a32 0x1dbc3638b6d1266 0xa442c87690e6a 0xc443bd82d91612) (w 0x10bc03982fd0436 0x23c5b18777010a 0x2a4c0c38767171e 0x44406087710c76))))))))) (q (q (q (q (q (q (q (q (w 0x204403c817b0b4e 0x20f449980288d8f 0x1b40b583a10a0e 0x1b1c39b8051009e) (w 0x2afc0478085085e 0xc3417e8b8f0ef6 0x2ec0c387670622 0x169c0888a930182)) (q (w 0x1dc403980790c76 0x1b2039c81102f6 0x2ec1d0873700a2 0x5ec3b881650182) (w 0x2afc556406d9022 0x1b6408806d00f3 0x2fc5e1835d1559 0x1b6408806d09d2))) (q (q (w 0x169e30f848f0c7d 0x12cc55188590c9d 0x2afc1c182d9021a 0x1d9c05380af015a) (w 0x1b402781870e6e 0xdc408817b0ef6 0x1c403b8035005e 0x162c556406d80e6)) (q (w 0x1b6039807700da 0x204203bc2ad062d 0x1e6039803500f2 0xe0c03d8b9b02c9) (w 0x1d9c06380ff01ee 0x204403c817b030e 0x2164299431780e6 0x96404584b3085e)))) (q (q (q (w 0x17b42d5811305fa 0x11c40c3876700da 0x20440b283170a0e 0x21122c5c17b00f2) (w 0x1d5c30f84eb015a 0x22c20c83a1091e 0x5ec3b882fd04b2 0x124427144eb9022)) (q (w 0x1dc41b784eb1882 0xa0c0bd881102ca 0x11c4036802f0b16 0x61c3b3807902f6) (w 0xdc3b8881113f6 0x1e3a036c31700e6 0x1b4035806905fa 0x1d9c408817b0ee2))) (q (q (w 0xe0a036c317030e 0x5ec05f8107171e 0xbf41c143179022 0x1b40b7806900f6) (w 0x1e40c38767062e 0x1b6408817b00e6 0x1bf2039c2690c3d 0x211c036c06d030a)) (q (w 0x79c66340798eca 0x109c217860285fb 0x11c608c88a4862f 0x2b62248c24d1931) (w 0x1a4047417f82fe 0xbc08b44e384ba 0xc3400644eb95f2 0x130c6a1458b860e))))) (q (q (q (q (w 0x17b60c087248b57 0x19d40e0824f0485 0x294310463b863a 0x124c15b886b018a) (w 0x201c0548bb8818b 0x23da363caf106fa 0x151c46887711422 0x222392c46511ae)) (q (w 0x1dc421c87770de6 0x13403685370113 0x215439b83d300a6 0x141c5da8725167e) (w 0x140445888d70742 0xa2c577846511a2 0x1dc42a386c706fa 0x2d94481871a8e4b))) (q (q (w 0x215425d846500da 0x1c923f5c7710d8e 0x2cfc514873717a2 0xa2c23288d71422) (w 0xa2e3b886c706fa 0x4f45688a1b167d 0x119403688f70516 0x1d5c28387710d8e)) (q (w 0x105c04485388517 0x12ec56088190742 0x15ac59f83b7003e 0x14043f5813d15a2) (w 0x2bbc363828b0ffe 0x11943b8806d06fa 0x10e445c87768113 0x16ec5088539085e)))) (q (q (q (w 0xedc1dc854707e6 0x11943b8806d0972 0x2cfc25d87ff0112 0x31c03681728517) (w 0x119428081190516 0x15bc2fc837e8517 0x20641d08a43077a 0x187c1e784bb0916)) (q (w 0x29c05684b90a4e 0x140402b828b0e6e 0x11943b8806d0ffe 0x188c03940898112) (w 0x12ec036853480e7 0x1baa044c0890a0e 0x14dc29a8b4f0992 0x31c03681768517))) (q (q (w 0x10aa044c0890a4e 0x7ac274437f8872 0x2eec58a83491972 0x14e42058a488693) (w 0x1da43b78a95187a 0x22401484ed00da 0x1f041a4877b10b2 0xd2604487710a8a)) (q (w 0x20ac61e84311155 0x1da43b7877b10b2 0x22401484ed00da 0x105e29d8944879f) (w 0xf3c26f8a730c66 0x2245fb847508c2 0x159c2bf8a088993 0x26ec26fc5d70a76)))))) (q (q (q (q (q (w 0x2a5423c891c8b77 0x1b43bd8859079e 0x1d9a1e7c0890052 0x1b467d865d192a) (w 0xf3c2cf87711432 0x1dc426485bb0742 0x1ddc1a4877317ee 0xd263b2808906fe)) (q (w 0x1ddc1e7c06d1639 0x224014849d0993 0x1c0f7449d8692 0x165c1d0846115ca) (w 0x1514406849d1376 0xd241d183ab0ee6 0xd2604480290ee2 0x26ca24ec6e51315))) (q (q (w 0x102c28a864b0792 0x1dec5e285350a72 0x1da43b7855f03d2 0x150c3bb84bb00da) (w 0x12ec0368c588b77 0x1dcc5fb84368e4b 0x201e25d80290fd7 0x99416c83790ecd)) (q (w 0x201c4758c55048e 0x284439283a10916 0x10e43bb87711432 0x122e25d806d0a72) (w 0x1d9c1bb82ed198d 0x1dbc47589a5048e 0x1fac03687690e6a 0x10d43bb848b07b2)))) (q (q (q (w 0x14e429a87250872 0x284401484bb00da 0xbb63b88a190dfa 0x1e8c663829f05e5) (w 0x1afc35786e51316 0x236c32583c903ce 0x1cd43b78515178a 0x1dec20584bb0ed2)) (q (w 0x30dc5e2849c83cf 0xbce3bd87690ede 0x203c1ed81911ab5 0x102e17686070ee2) (w 0x139c0c682ed07b5 0xbb617686070816 0x34d407a853d03cd 0xf241c986d11372))) (q (q (w 0x1dbc29c877b0c96 0x14d428a87690806 0x1b425d88ff178a 0x79e1768a7b092e) (w 0x1dd429f89bb1745 0x1b444dc853b03ce 0xf2461b83930dba 0x14e43b685150c96)) (q (w 0x2f1424b88ff0a6a 0x1dbc25d877b14f6 0xbb4201806d0ed2 0xf2625d83ce83cf) (w 0x14ec4dd85bb1685 0x12ec47f876d05da 0xf3e1e4877700da 0x1dd42dd89fd0ee5))))) (q (q (q (q (w 0x1b941e781e70c82 0x10d41c986d1186e 0x1dbc29c88ff0792 0x1b425d85350a2a) (w 0x79e3b482ed0806 0x79c1f985d70845 0x10bc1e4877700d6 0x14d429c876d0a0e)) (q (w 0x181c03684bb11fe 0xa9c14741e785da 0xe4e4ef87a485db 0xf264bf8a891441) (w 0x2d821e7ccdf1169 0x162432643db8b96 0x122e1328ba68817 0x155c50188fd1805))) (q (q (w 0x6ec0da8b270ab2 0x2c0a24ec7710372 0x178424e824718be 0x6ec0da8b27174e) (w 0xa1c34982690372 0xc5a143c5570aba 0x17042e3875307c2 0x12dc1d18b7f0fb2)) (q (w 0x12ec34482c7018e 0x280c60188db0392 0x15642ab87e519d2 0xda43b88b270ab6) (w 0x6ec0dc81b5050e 0x20c19c8372862f 0x6e40dd81b5164e 0x2c1c3948139048e)))) (q (q (q (w 0x2e9c25d810b05b2 0x231c53888770bf2 0xe7c1438369062e 0x6d4593855b0ab2) (w 0x2542041c1bb0372 0x15642fc842f0bc2 0x20e04187c70ab6 0x6ec3498c2310dd)) (q (w 0x2c9c2f089e0850f 0x91c0dd81b9036a 0x20e0418787174e 0x2d3a18bc3051095) (w 0xe7e04187dd0bc2 0x34c42f8843d05f9 0x1eac3a5854d0cc6 0x2c9c40f8c1304a2))) (q (q (w 0x17840dc81bb036a 0x20e1cf80830fba 0xc4443b41b586ca 0x61458e41b98106) (w 0x12ec0dc870b0fba 0x26dc46d41b9984a 0x1dc43d5874b0a9a 0xa1c0dc8b510fca)) (q (w 0x1f740418367036a 0x19244bd88f88377 0x1dc43d5874b05ba 0xa1c5a8899116da) (w 0x10e40418367036a 0x1f940dd84cb0fba 0x6fc2bb41bb8372 0x6ec5e38b050faa))))))) (q (q (q (q (q (q (w 0xa1c0dc87e516a2 0x155c3ee81b50f0e 0x20c1b387710ab2 0x32c2041c0830916) (w 0x15c0b341b5848e 0x6343184057809a 0x6ee41587a48373 0xa1e1e78cdf0ef9)) (q (w 0xbf65a08bf109e1 0x33f21cfc1850dfd 0x1d9202bc17b00ae 0xf3e036876d1016) (w 0x106412f89bd0091 0x1946938087010a 0x20c09a8137009e 0x122e041880f031e))) (q (q (w 0xd7c006825f0fe1 0x122c0b2894906ba 0x40c080880f00ca 0x3bc0c780f301f6) (w 0x1960418367000a 0xd9c002803501dd 0x12760418d388917 0x3112273c4730505)) (q (w 0x3bc0c7848b093a 0x162a245c367000a 0x63c2458117118a 0x1941b3800501de) (w 0x2b14006448b8106 0x122c05f80f91a4e 0x20c1b3800501de 0x87419186768a9b)))) (q (q (q (w 0x91412182dd0132 0x155e57682c70592 0x92c2a9888d0f15 0x17d42f7897d047a) (w 0x6fc0e381fb0afe 0x271c21483870aae 0xce40ed81790ed6 0xf3e1b38357079e)) (q (w 0x10bc1e786d31329 0x33dc3da87cc879f 0x2174311866916d6 0x21f428185c3079e) (w 0x220c04287f100a6 0x12740b0815d04be 0x3042a6833906be 0x31c24580f901ee))) (q (q (w 0x3bc0c780f3007e 0x2e6c0328367000a 0x16844254065818e 0x117401d83a0879f) (w 0x4140ec8a7903f6 0x27b201dc083101e 0x5840ec83a1169a 0xd408b81fb0182)) (q (w 0x18042eb880f0076 0x141b388e719ea 0x63c18682610706 0x121c08b403b8106) (w 0x20c40783a1121e 0x16642d181f918de 0x9841b2828d0076 0x63c1b381b3061a))))) (q (q (q (q (w 0x20c1328d4a8077 0x18c69b8164820b 0x3e407f858b04b6 0x19401d849d020a) (w 0x1407980ef031e 0x12201dc08306ce 0x1cec5f3837d0506 0x69416c83650596)) (q (w 0x63c1bd83670e6e 0x3e401d80c701ce 0x845268af880c7 0x63c1b3806301e6) (w 0x86132808301fe 0x31ba031c0e70359 0x139a032c19104ca 0x2432082c39b0a42))) (q (q (w 0x96c35041618106 0xe6c1f989dc831f 0x99421f85fe83b3 0x20c1d041f98bae) (w 0x986041881884b7 0x23c21d0c083101d 0x20c4d3448b8106 0x3e041800e8a9b)) (q (w 0x22006c0830019 0x20c50f40098106 0x15660418a108aaf 0x27ea2adc0831001) (w 0x20c50c455d8106 0x168e04188168b13 0x291a2ddc08315ed 0x20c56e45e18106)))) (q (q (q (w 0x181e0418bd48bf3 0x2fba318c0831771 0x20c53046498106 0x19de04186b68cc7) (w 0x28a2344c0830de5 0x20c5b146938106 0x1abe04189f48d43 0x8aa35bc0831291)) (q (w 0x20c3c7422b8106 0x1c2e0418bbe8de7 0x2be2078c08301e1 0x20c1ef47258106) (w 0x1816041860487bf 0x2b7a394c0830f25 0x20c35a474b8106 0x1d4e0418a908d6b))) (q (q (w 0xc23b4c08315d1 0x20c3fa40318106 0x27e041809e8ee3 0x27fa31bc0830c6d) (w 0x20c3e047878106 0x20604180808f1f 0x13aa3c9c08319ad 0x20c2c544eb8106)) (q (w 0x20e04186c68b17 0x1292363c2bf0c99 0x13cc5a2842501ba 0x376297843509e2) (w 0x309a3d5c2bf06f1 0x1c0e0f48b5b0e06 0xe161c383850859 0xe1e2ae813302d1)))))) (q (q (q (q (q (w 0x2d2412d848f0061 0xc62a2899f1376 0x1eca3e0c78f14a5 0xcfc63547c78976) (w 0xfcc24585008fab 0x26a420d89e88917 0x16b449547d98a8a 0x280a3eec5e30362)) (q (w 0x9fe2a281b304fe 0x9fc2e381d10519 0x5d213fc5451666 0x3245e647e58252) (w 0x1a842ff47eb870a 0x18e631c825a8feb 0x2006124824d0cf9 0x1402403c3f304b5))) (q (q (w 0x2102407c45b11b2 0x116c12d41838306 0x205e27b86069023 0x181a05ec45f0179) (w 0x2cca22fc5230906 0x151459e45238b3a 0x96c3948b0e9033 0x1db4171865090ab)) (q (w 0x21ae47f87d10f2e 0x63e2eb818f117d 0x63c435817b0675 0x168c2eb89a91712) (w 0x63e406857f0a8a 0x11940c7865301f9 0x1f3c25c81d3003a 0x28dc25d8729101a)))) (q (q (q (w 0x144ec83b9161a 0x303c2a6401d8a8a 0x63e2a2800b08d2 0x1ddc3fb8cbd0f19) (w 0x296413f45a38f42 0x6cc6854653851a 0xe5420a8653167a 0x1514572845d10aa)) (q (w 0x12ca329c01d031e 0x2156394885508ba 0x283420a8d410ca5 0x63c42a85450bae) (w 0x35645b84415803a 0x228459e800d04fe 0x6fc122427f8a8a 0x9fc0d98bab0ca7))) (q (q (w 0x106c02585d7082a 0x16410982151352 0x7f400e818f0342 0x1662a288551632) (w 0x151449089230019 0x345ba8522831f 0x1e0a13fc5451142 0x33f45f88bf309e2)) (q (w 0x18d430e82a91682 0x12a4222827f1792 0x106c0c781ef15ca 0x84c10a8be90b7e) (w 0x2c44f804b07ee 0x151442a8b19003a 0x6c410b404b80b2 0x1884599828503aa))))) (q (q (q (q (w 0x11a460387ad16be 0x7402c804b0342 0x12e2a288551632 0x2ec43188a5506f9) (w 0x7442a8b190096 0x31a41ba404b8a8a 0x1dbc10f40599826 0x5dc12181970f56)) (q (w 0x686128818f870a 0xe140ba80410639 0xa6c55b824503ab 0x31a416382c3185e) (w 0x1d643bb86830fee 0xdb402c81a10fb6 0x159c1e1864a80b3 0x116c4a742178b0e))) (q (q (w 0x109a13fca33072e 0x1d42142c4ef0a56 0xaa60cb819d19c6 0x10d43f2831d0fc1) (w 0x10561c285390a6a 0x10b433884350d85 0xe140bb80d70852 0x13be1c28958884f)) (q (w 0x7401383b90f9d 0xd9468b893a803b 0x2372013c0e706d2 0xee401384b9088a) (w 0x743f787cd07d2 0x148e0c387a0804f 0x161e09d813d0db5 0x1cbc361cb910f19)))) (q (q (q (w 0x6263d081890f5b 0x1b0a42ac1810e5d 0x4cc42a872f0276 0xdd40f18a6c8277) (w 0x61414546c386ee 0x96c1df83ff0b5e 0x1c4430f8623091e 0x2c31880e30152)) (q (w 0x140428388d70fb6 0xa2e1c2846b0276 0x1ddc1458a6b0f7d 0x1e8401b885a90d7) (w 0x1c442c480bb030e 0x5ec42a81850aba 0x4ec28088d710d6 0x20e430f485b88d6))) (q (q (w 0x64435c81170152 0x1aba435c0370176 0x40c6908cef00d2 0x21be0c88307061a) (w 0x175243bcc9b0c3d 0xb9433483451052 0x24cc3278665081a 0xae41c18623048e)) (q (w 0x2a443b829706ba 0xdc435886f0de6 0x1fdc28387590176 0x61446641918322) (w 0x644388466981b6 0x235c28f855d0cd2 0x1e34235813b0a02 0x6461458d670f7e)))))))) (q (q (q (q (q (q (q (w 0x19a6397885511dd 0x1efc06d878d0322 0x61c65e41918516 0x1e340c887a10517) (w 0xd0449a41918fee 0xd9c14487a10c3e 0x216c0c8428988d6 0xa243c641918eee)) (q (w 0x64409d85010a0e 0x22dc033419188d6 0xddc12380370a52 0x1e840c187110a46) (w 0xcdc12d83650672 0x302c2de806f091e 0xda43bb850111ae 0x64400388310c42))) (q (q (w 0x2c09d846b0a0a 0x11ac09d800b07fe 0x646373858e8307 0x61c3df8ac90e21) (w 0x299418287f68513 0xd0428385210de6 0x1f54397818d0282 0x2b8405182690276)) (q (w 0x60c3c680070016 0x9f61b387a104fa 0x5ec0c688ef0e5d 0xdc1c3866887ff) (w 0x2b8405183ff021e 0xa9406d80070016 0x9f43bb82ed051e 0x28e3df81830f1a)))) (q (q (q (w 0x195c32c83d90bf1 0x9a409d80d10fee 0x28c3bb87110162 0x60c14782a50f7e) (w 0x141c6ae8c3881a3 0x2c409d83670a02 0x16ea068c0d10146 0x2c4003800b15c2)) (q (w 0x16ec068427d8276 0x1c0058ae10276 0xaac14740b18162 0x181a058c1830162) (w 0x61c53540d181c6 0xd943d083690eee 0x61c610428f8f7e 0xa3c23385bb05db))) (q (q (w 0xa3e09d83650f42 0xa221ecc42f112d 0xd9c13e87a10146 0x1fba051c28f0162) (w 0x210c3bb40b18a7a 0x1c4414487a106ce 0xa2619c832484fb 0xe242188c3b0a65)) (q (w 0x1d6425284a3074a 0x33ba1ffc3850fb6 0x130c60d82f7052e 0x1aac1ff84bb1ace) (w 0x71c34185631562 0x1e846938179024e 0x1cbc0ef8177030e 0xb1416c8d130592))))) (q (q (q (q (w 0xaec13e80f50eb2 0x60c147878d04e6 0x77e1c287bf01b6 0x14040ec846304b5) (w 0x293437a42f78aba 0x63401b8861048e 0x2c003806f043e 0x1e8407087db0eb2)) (q (w 0x21b21ffc38506ce 0x118c1ff825b00d6 0x61c0c480bb0166 0x1ddc1b380e10f42) (w 0xa3c09d827d03be 0x1c142dd40b38146 0x2cc233813b0016 0x29042ae85008313))) (q (q (w 0x1cbc16c82e70fee 0x1c44066817d058a 0x1cba0bec77704e6 0x5f466c80bb18da) (w 0x4ec0c4877704e6 0x28c0c1828f0f1a 0x12ca051c0b308ce 0x11a466c40b381c6)) (q (w 0x5f61c288908277 0xa0c1c3850ce5 0xe1433c4003870a 0x77e1c2867a8313) (w 0x1afa13ec3850ec5 0xe143a2428f870a 0xffe1c286c085cf 0x19b2231c3850d19)))) (q (q (q (w 0xe14338446b870a 0x16ee1c28a6e891f 0x2a7a2dec3851571 0xe1455845f9870a) (w 0x19a61c28afa8c0f 0x30da336c3850e99 0xe1461d4671870a 0x19e61c28c908ce7)) (q (w 0xc7233dc385162d 0xe142b1431d870a 0x1a161c286848ac7 0x87a346c3850dd5) (w 0xe14266421f870a 0x1aae1c288c2899b 0x31da35fc38510ad 0xe1413846c1870a))) (q (q (w 0xd4e1c2835284e3 0x1d02375c3851a3d 0xe1414e46f5870a 0x17a61c285e8853b) (w 0x2a022f5c3850bd5 0xe1402d4705870a 0x1b661c286d880b7 0x1f823a0c385198d)) (q (w 0xe1428b4745870a 0x9ae1c2826a8a2f 0x18ea3a6c3850ff1 0x161c3184385870a) (w 0x119448085008b0f 0x18ee0c38b3f0976 0x18ec09c8b070e5d 0x2cfc25d83650f42)))))) (q (q (q (q (q (w 0x18ec17685868c77 0x1fba176c3650f42 0x11141de804b0f36 0xbb43e684b70966) (w 0x1e8409680588b0f 0x16ec10a8b008c77 0x25a41f083e30fde 0x190422287db11ba)) (q (w 0xed431d88ff0a1a 0x1f3436d8587077e 0x12cc23483650a46 0x5da1f1c2ed096e) (w 0x2ad46588ab7063a 0x23fc14283eb0a1a 0x1f343d087590fb6 0xbb43f483650a46))) (q (q (w 0xf8c01383690eee 0x12dc25983a3088a 0xbb43e6884f05da 0xb12013c3650a46) (w 0x5da039c64f00e6 0x9c06383650a46 0xee005803a804f 0x2582142c4e71669)) (q (w 0xc8412042ed86ce 0x22943b3432186ee 0x32f43f943e38efa 0x11a63ba879f0f16) (w 0x10d4151822312f1 0x193c3288c5d06f2 0x1402151c1871056 0x301c04144e788ca)))) (q (q (q (w 0x18ee017833a8b0f 0x198a3b1c3b91509 0x1824162479b826e 0x82a304c2e30c9e) (w 0x104193420b87da 0x2e143354325864a 0x3743ca47bf868a 0x1f56235867481bb)) (q (w 0xfac04b80d705ca 0x246c328883b0f7e 0x1724095893913c6 0x18042ff839f0afe) (w 0x14cc217826506ca 0x1be438489270e22 0x1434533806d0e2a 0x322c5d743eb8e0e))) (q (q (w 0x151457247bf8a8a 0x1fe6452806c8fc3 0x210e1898589022d 0xb2242bc43900cd) (w 0x12f4470485b818e 0x28ec08d842d0982 0xf2c2c8486b8756 0xddc1bc8b1d053e)) (q (w 0x354c2ac892e8b23 0x1654197887890df 0x354c2ac8cb8865f 0x21dc158886e90ef) (w 0x21f64bc864c90ef 0x1dbc14e87eb02ed 0x14da14ec7e50e6a 0x1fae2188429080e))))) (q (q (q (q (w 0x1df2446c2631899 0x63a448c7970256 0x123c06f4897848e 0x22ae4a8876c81bf) (w 0x14d245ac50d131d 0xb9a45bc2e7098e 0x1f9418e8415098e 0x22fe2eb825a9173)) (q (w 0x230e0e983b90af9 0x2316073802f1525 0x1f52473ca6518ad 0x135439048f1840a) (w 0x23f63118b6a8e43 0x2ed44e68b3f1aa1 0x14842ae85470ab2 0x26141418083013e))) (q (q (w 0x8141c247218e42 0x5e445287b70686 0x17fa1c2c36700da 0x26042ec85491712) (w 0x34b438783850e22 0xd9412c86ff0256 0x1c241b3806d0436 0x26323dbc7070df2)) (q (w 0xcc45f5830906ba 0xe141a288a49203 0xe0a1c2c36700da 0xe12187c25f061e) (w 0xd9437f890d8256 0x1c243db89010e22 0x1c3a3dbc7070df2 0x1c442d480471472)))) (q (q (q (w 0x2f244c6857f09b2 0x6cc184835d0842 0x61400d8d1b0f6e 0xce42e886fe8613) (w 0x2fac18783650843 0x1edc383817b0612 0xc260c2801b1a36 0xd7c03482590e41)) (q (w 0x1edc18481b706ca 0x346c00d836702f6 0xc646934309830a 0x10841c1430f86ce) (w 0xc66383825f068e 0xf842e489a90e1d 0x10e41fe85f316ba 0x91c3838bf50e1a))) (q (q (w 0xd744c687110706 0x6c38a831917d6 0x346c184830f02f6 0xa9430f4319830a) (w 0x14ec62342a58562 0x5a422285cc868f 0x307a152c2af054a 0x117406184f10232)) (q (w 0x275430f40c3888a 0x2ccc0618c31121e 0xa945f581f703d6 0x12ec2988b5d0e1e) (w 0xd9c0bd828307d6 0xc6468d8309061e 0x61400d87070a1a 0x2292061c31906f6))))))) (q (q (q (w 0xce41ab86ff0256 0x114c06b8be683ef 0x4ac38a86f90e12 0xa9429683ea854b) (w 0x1b400d87070186 0x61418482d906ce 0xc661b2839e855f 0x2fac12f8383055e)) (q (w 0x30c0fb830f02f6 0x6c3838d1b0612 0xabe1b3806d030a 0x22d417285d30d65) (w 0xdb4286826b14ca 0x1c440a386f90e12 0x1b468d81f7131a 0x2634388890d06ce))) (q (q (w 0x346c0fb86f90e12 0xa920fbc36700da 0xb641b3806d0a1a 0x30c157829703ee) (w 0x6c38383090e2a 0x19d200dc319030a 0x814307846b0aaa 0x30e0cc827303fe)) (w 0x7de4a3866f0c39 0x1cba135c5451405 0xec0d542a586a2 0x1ab81ce))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(12,8670956108524597166144),(13,118210453241889),(14,1058472920454586482),(16,72844901908246112658186386),(19,1080982120619196528),(20,14362787926),(21,8486475169634681413782),(22,136904768463029),(24,8892389116448727556210),(25,6752269527285920596103),(28,8892303533211192443049),(29,106113409409163),(30,62871485216827957417459852),(35,1121525515335147634),(36,544759510679549847462585991314),(37,1058472920454709362),(43,8117481728719608438817),(44,9150666050926558060576),(45,4169446100798028570658),(46,66527366406166),(48,8707709976289488486539),(49,7932879158553416450186),(50,1085480223091433608),(51,120410616758304),(54,12214255649),(57,63473070155292609173970966),(58,1663056),(59,9150449855604658192552),(60,837769590611574838),(64,524944611922412753136517218440),(65,8338914727845095194738),(68,986406528108871734),(77,2028471242300489109506482273075206),(79,75264155662188648540119154),(80,126456119214201),(81,131956093378672),(88,8855491060922825105507),(89,972895731106128019),(90,12953460790),(91,1269792),(92,7583563805),(94,64987621918987124745617555),(97,2332719758501327248662525311598598),(98,1103506163989913714),(104,8154429269961918849171),(110,2454419177556018612385790269071386),(111,212942008510136900825406062598),(120,9187455941986816770182),(126,9187577556224219463794),(130,8154429270511741804690),(141,6107619347),(150,1117024664419754118),(151,85232590958001442349342730),(157,64986330538815023928729714),(160,544751652587908354480348020884),(161,7822338331537795268742),(165,58829979664443),(166,56826413324833400894414988),(169,48934106562583),(171,91812912316438),(173,7674696811760306995336),(176,1085496717980836020),(190,32342455257716895141478406),(191,6107439133),(193,1787947744971800582),(196,1823976541990764550),(197,62128245702679),(199,100059920597024),(200,15053047625036465766440),(202,80273610948643),(207,91819019944070),(208,100063141961760),(209,98416089710726),(210,124804368777350),(212,14905419600110310195234),(213,64986884008693428984668306),(214,95117554827398),(215,99515601338502),(218,11879112759),(220,8117274542246364086411),(221,9150449799522517778464),(222,194621209362531),(226,544992183451983894),(230,10847144912192706764806),(234,14351814610967318495255),(235,517972787932651562),(236,8670960626972396986483),(239,1841990940500246534),(240,891353100192596835057327996998),(243,119309226369078),(244,9187564044875917443254),(247,1040455772025569414),(249,72543223887198110849548428),(251,71032730699973376892354620),(252,132506923409601),(261,58830449238027),(262,10994736881380184383498),(267,544999333499256905),(268,128654337351821),(271,450395700086456352),(274,53199119357155449502810247),(277,98967926169768),(279,130304208887976),(282,9150422813657874776121),(285,7859263322892843270280),(287,62126769389606),(301,14228750536),(304,119311240405195),(307,131954281717937),(309,8671014676762847412338),(312,1837523629521952844),(315,11289668611578937106450),(316,11289920813158069854226),(317,11289920815357093109778),(318,1842020078632304650),(319,9039940544442928701555),(321,121510666362994),(322,995415378645115026),(323,105565599793213),(324,103907808657450),(325,66524816039991),(326,837769598330101906),(327,1824012830304206920),(328,819754100241612915),(329,837768498751094899),(330,837769598262722675),(334,819705163584634905),(337,299615343193543391779555311650),(338,1117024659453141020),(340,15435751459),(350,2213875032562933694490),(357,102266997989522),(358,9187523502580646174871),(359,1121523866068074712),(360,1017931727581429874),(362,8892371093253520957623),(368,292766964819165209),(371,1747451636638908488),(374,7748470281104083853401),(377,5030488226640663987570376501166134),(379,581898015048859899945064489075),(380,55315034689386229911437448),(381,9187564043223428407410),(382,981886983817879634),(383,9187564045424129581225),(385,8486497689285307326664),(394,616566985978867821882864173170),(395,1121523864993980569),(398,1751930493898776586),(400,292766414593589275),(402,32989308665867),(405,4464630041924447559735),(407,9187564043223495475315),(408,1121528811319795827),(413,923349534779752584),(419,1022383643450728503),(420,71032472414033342697488407),(424,1116978477213294620),(425,1837530777085706321),(439,121510397894811),(446,1017933926738837618),(447,925766),(448,614088687900872197106937569428),(450,477879615950885259758805458970),(451,66196068168295132548989075),(452,2332724718724998253256490438705158),(453,1121515068766822581),(457,74962256307210263055564860),(460,118210990121095),(462,1080966171324792864),(463,102264782405665),(464,119311441690777),(473,12027736550504451858438),(484,9187564043226314358899),(487,9187564034427402395801),(488,9187559539076192723097),(492,720652915320692785),(493,517976086736068650),(494,136355549880457),(495,39216931939441972540383522010923368584),(497,58035302350015978734583834),(499,8080538681735304495137),(503,63229099991127),(504,12175328519691929477130),(509,128657491894475),(510,925770),(511,1837523629186318408),(517,544999333498912809),(522,30226503194134150566379543),(523,9187577551825501216838),(531,252565762649705130189041844234),(539,56630755123222),(541,62127574745120),(545,131957033410763),(547,2028466291749516060052333485178886),(551,1085496168627806416),(552,75264487744112722489966707),(553,299616249814139143052050251782),(554,12470404365078758055954),(555,12470512453119216607250),(556,12470525977662262501394),(558,118211795902578),(559,995415378846384278),(560,120410819158130),(561,1769969634775760968),(562,120410953375858),(564,74962034757126900153139232),(565,1751918947952836614),(566,69521278381151396816289907),(567,508957339790303264),(568,698121168188039223),(569,981901281160478835),(578,9187460449436949430387),(581,581898317464849823625718743178),(583,1769933346462318598),(584,163354147403327258089700486089758006886434),(589,50033618018336),(590,869298643206905995),(591,47834326450202),(597,9187523510829668024489),(598,73752592532275843088703636),(602,7121285482350571135129),(610,963872585039945786),(612,131953609867318),(614,1837523629521862681),(623,8892389114248763859014),(624,65591900280288358920470668),(625,8892267487368991449224),(626,119311374590104),(627,990912328974418034),(628,819754099772031030),(629,65289115477109534427873415),(631,247614305093047990154204168202),(636,8670960626971792859293),(645,6107627597),(647,164715941728427531416470480890161688543266),(648,7181254691),(649,58829979230234),(651,247614909260620715815583432710),(653,1080990366620844074),(657,131954281152545),(658,981886983817396246),(659,986407080079573106),(671,194620672491619),(672,194621209395299),(673,15705333875),(674,129208120270962),(675,15705358563),(676,15436898419),(677,517976086736068699),(678,9150643533480191475826),(683,9187564043225978830963),(684,136903762043084),(685,14832836817),(686,121510733349021),(688,981902925864427635),(689,1751932692922064902),(693,986406525491798130),(697,75264229494199290384801945),(707,8338914727844826472562),(708,136903761952921),(709,869296444452053131),(710,1080993118353334442),(711,13282160193960348811304),(712,2434168958625145140251216952180768),(713,15053083657681976754216),(721,74962256118055784667807776),(723,9150580471538388451442),(725,544997684231725112),(726,1117024664621220008),(728,8117553796211801292946),(731,9187464955233519591538),(733,297140067799297413374777327688),(734,1824007879146037254),(738,9187564043225643245683),(739,1058470170803470504),(744,62678270181435),(746,277331515939561726010775109666),(749,1058458625931321514),(750,8295785334684867015603541810364448),(751,131957302050988),(752,986403230916870298),(753,131957301805228),(755,9187564043225575850098),(756,16616668450025910065458444061949239302),(757,299615645683090561989798543392),(758,119857237147681),(764,36574323090422466678685730),(766,1085481871217631337),(770,9187564043225978699891),(771,1842004685469474822),(772,36574249190841887035416598),(773,97863179329587),(778,134705409843314),(779,9187537010630480781426),(780,1121528813870096557),(781,134155586912370),(782,134155586650226),(783,134154512908402),(784,124258908258418),(788,67128468243458542767206983551720685602),(792,986406526230118514),(793,136905641074802),(794,136905640812658),(795,9150643533480057020530),(796,1121531011081502901),(797,7564079388916471414919),(798,134704402956403),(799,136355885252788),(804,98967590625448),(809,1368106),(815,526983285789401168),(816,1085469776858718266),(817,986399382491603098),(820,31133529438102815655477258),(822,299613227610234533879222730786),(824,222657816272968),(825,224307083714632),(826,14315123789751604543522),(827,8080642278820318175346),(828,1010191112391569780621380780042),(829,3689614557359850733602),(830,15089887040847405711394),(831,1012671525831125986356962279456),(832,1058472916428152946),(833,1080990366620844071),(834,222846737750257574251306500102),(835,3350811),(836,132503232209073),(837,277328794306833002863205351458),(838,287235942948317587565823270984),(839,35738087784477),(840,3187043),(841,69823546729544850863652978),(842,3186983),(845,3186987),(848,16174973137),(849,3186995),(852,3350835),(853,247612189029952634158823129094),(855,547222696003848361992449523848),(856,66528171491357),(858,9187564043223227007144),(859,4239479217460481894408915371786376),(860,7969898749689559433364),(861,3318091),(862,3318099),(863,30225543832837929415491616),(864,297135835857889432578000748568),(865,2312442302471405948153603488563232),(867,4464634540572782419991),(869,80273610948709),(871,3187027),(873,1630288),(876,164713947582120949846141235124074658938912),(877,1080944184179867760),(884,1085494518957662409),(885,224307083673632),(886,2312442299146564760276648040136722),(887,1049459124130234482),(888,1116972981198831736),(889,66800678634040638034854036),(890,20106926475565551479324354600239570978),(893,117270232225656509930209318),(897,75264524664632364552954038),(898,143617366974359995321851920390),(901,98967590600871),(905,120406858932317),(908,132505983885488),(913,9150449853955188408377),(914,869296444452053127),(916,1058472920589369458),(920,2398342472750273396758),(923,819735405792378934),(925,837749804301860922),(927,864771402066083904),(928,30226576909058350736801826),(929,75264524642091273853288628),(930,1747451637243011144),(932,981864992377716826),(933,75264155635162102235725938),(934,3948053624175865511970),(935,62129588363323),(937,869298643206906003),(939,124259646742642),(941,124259109585010),(942,66499000721047138358231099),(943,1121528812863619241),(945,1044962121572868231),(948,9187451441139525550229),(949,1080983769819512859),(952,9187446934790850691186),(956,50032745381907),(959,15053056633885323739178),(960,963872582959571002),(963,75264524642104469267742834),(967,72846451641947976275509362),(969,64987289796530653948436616),(970,66526561099856),(973,986399382491603083),(977,544998784414605372),(979,277331515939638287204440408098),(980,7584178224),(981,2398324453952643661847),(982,1080966175620202528),(983,1116972981198831730),(984,7584047136),(985,9187451376808766169120),(986,63779258589244),(988,102158438020456770957393938),(989,8892321555856307388570),(991,596758131850689183617333395570),(992,75264524660127114853007474),(993,7121289988699447361689),(995,9186892928805704785952),(999,1058472919313989746),(1002,247603725516224686323537100806),(1004,72544220187038820416839794),(1006,5030631864561997070001467347763314),(1007,409868252718833690),(1008,71032915243979706371031154),(1010,6107168779),(1013,630816),(1016,7674714826158548025480),(1018,132506990575792),(1020,6715132789776732921882),(1021,35738087735338),(1022,36574212369422328770519078),(1023,990912328974811250),(1024,15089887047994768236578),(1025,56631426211895),(1026,75263602214811197378969750),(1027,1058466323184050376),(1028,8117414155484147163275),(1029,50031738748950),(1030,1058473471284658290),(1031,1035948325248606362),(1032,986406530055766216),(1033,544999334170386520),(1034,1035947773545725979),(1035,8154447287109207810198),(1036,9150643533478043730034),(1037,981886983751221391),(1038,56628540211242),(1039,62126769504288),(1040,109407313256530),(1041,1040450275608043655),(1042,6107389984),(1043,6107439163),(1044,7181131824),(1045,66526292607008),(1046,9150548933140145455136),(1047,36574175408367542557081632),(1048,842271545871089778),(1049,282280554095039643588122443794),(1050,544971292731129894),(1051,1053963273782313099),(1052,136355885252793),(1053,66527701721141),(1054,118211527385238),(1055,9150670557827942711496),(1056,3691249689),(1057,75263159303789047847223432),(1058,837771247731761298),(1059,35738087784480),(1060,14362820694),(1061,1121523864993988761),(1062,14831984672),(1063,14563368992),(1064,707150362641645626),(1065,1040455772025569419),(1066,131951865233441),(1067,120410617028640),(1068,1117010367546597430),(1069,83016819294246),(1070,1121530462063755417),(1071,614054529363309102598229131288),(1072,6789108968389319221384),(1073,1062978720179241074),(1074,986400482137440410),(1075,121508719665298),(1076,544997684231585830),(1077,34760417793609769295298566),(1078,66196252496120982392701068),(1079,9187577559523090161840),(1080,118211795427475),(1081,120410617757789),(1082,1035930179346415643),(1083,9187564043225575891120),(1084,9187564043773251289260),(1085,129206173802669),(1086,20106926473090275236347991073147420706),(1087,58827899101210),(1088,128108541304966),(1089,792727553399939208),(1090,1116998273120780461),(1091,1035947773277192231),(1092,65289669010057027776749704),(1093,277330306866150151540777033762),(1094,132506654998697),(1095,6912663594),(1096,981890284365807643),(1097,7181131814),(1098,66528171671602),(1099,100067436929056),(1100,1116976274834137143),(1101,1117021362931564587),(1102,9150666051479267909830),(1103,129207784136843),(1104,129207784038539),(1105,7969930299079226622057),(1106,517946946456313882),(1107,59380809154619),(1108,6107537440),(1109,981884779694047264),(1110,62129588371516),(1111,9150449835259330002999),(1112,986406529451376754),(1113,62129588273200),(1114,66528171884635),(1115,117270269065095413030780960),(1116,2454419177555575822974026829266967),(1117,8080646800015419990166),(1118,8707921675711766282354),(1119,1085497818096500936),(1120,8634112159971199967296),(1121,1040455773166428295),(1122,7969961813278951940231),(1123,1121523865061326963),(1124,126454038577185),(1125,1085494516071604377),(1126,8080367507011749019670),(1127,15089887047995372142626),(1128,1017933926604423282),(1129,136905573990569),(1130,118211594494102),(1131,120410617782426),(1132,126458670014677),(1133,66528171720760),(1134,6107578442),(1135,517964540790104090),(1136,247615514018863101733507317766),(1137,1053963273782337650),(1138,35737886261277),(1139,9150449814916485840929),(1140,62129588420682),(1141,1121528813870252208),(1142,8892375597952793968813),(1143,32437740740630),(1144,2028387053007461879412605428318214),(1145,6107512858),(1146,62129655570505),(1147,1117016966630621298),(1148,7584186472),(1149,1085494518957400233),(1150,16442417212),(1151,6107627552),(1153,5905842205),(1154,117659959230496),(1155,65894353240215193989414934),(1156,6789122479188201341063),(1157,48384350666807),(1159,1035946675981140168),(1160,118761685926023),(1161,1121528813870252205),(1162,1121530462130856089),(1163,9187564034976151478425),(1164,7584186416),(1165,50583642456123),(1166,56630755123282),(1167,1121523315976634537),(1168,1121523315976364201),(1169,1121520564311597170),(1170,544997682688040992),(1171,7584055384),(1172,7584047192),(1173,8671014676764995158130),(1174,1044962122311319752),(1175,1121530463808970968),(1176,14563549276),(1177,66526628208720),(1179,1121511768218574962),(1182,14026506328),(1183,9187514494833447813320),(1184,1121530461929537689),(1185,986403780672577675),(1189,73752592536779443454320793),(1190,1062978719844090060),(1192,6107562016),(1193,128101225758808),(1194,1121528814205984976),(1195,9187564043225643262066),(1197,129206643695786),(1198,6567554351181762887706),(1199,2454453842597238586166346861051922),(1201,75264524642036289949368352),(1202,120960977158227),(1203,1040449725516660871),(1204,58830046847058),(1205,4243165518150721036314),(1206,1080993118353596618),(1207,8855495628300301713522),(1208,30226503189646496944635922),(1209,9187523502575880781906),(1210,134705409056850),(1211,864795044787683505),(1212,277330306866150144393750085666),(1214,62129588469840),(1215,9187564043226314358984),(1217,1053928080886423634),(1219,118211594018951),(1220,1062978718434410635),(1221,108807788399861599707005000),(1223,66528171884636),(1225,63779258589276),(1226,8043753311868605218931),(1227,116004651491354),(1228,8120926281),(1229,1121523315976626377),(1230,1062978719844090057),(1232,132506990485680),(1233,34458149440711615975153682),(1234,132506722107585),(1236,1062978720179503218),(1237,972895730301067417),(1238,1044962121573015718),(1239,6241755206),(1240,102158438020457321854566470),(1242,1378133375638200343),(1244,102158511920029105136517204),(1245,1085496717980950733),(1247,968389381894381703),(1248,8117432186374928293921),(1249,1040449725516931207),(1250,118207567044679),(1252,792711609139134497),(1253,544998784414605404),(1254,8670956121169920614514),(1255,1058466873409495179),(1256,544759209185919669107931947148),(1257,127008761258150),(1259,1035946121862733938),(1260,1040450275608019079),(1261,1044962120431689863),(1262,8117553798412569755763),(1264,35738087718944),(1265,6107389974),(1266,544986136809275424),(1267,122105197422659253173501984),(1269,7584153677),(1271,1085496168560664777),(1272,118761684885527),(1273,116006262300722),(1275,120960977158219),(1276,70730278001254219290083443),(1280,131956025802833),(1281,1044962122311057576),(1282,1121523315238314134),(1283,2434168959531839468935591106019362),(1285,132506923630797),(1286,1080993112984207494),(1287,62129655324743),(1289,1040450275608289415),(1290,5839167568),(1291,2312442300355490579888528234397719),(1294,1121523865396904051),(1296,1121528812863561843),(1297,1121523865061171353),(1298,990912325082046578),(1299,1121528813870399704),(1301,136903225057395),(1302,6912925776),(1303,120410281820243),(1304,1121515066753458290),(1305,134704403030131),(1306,7969817691493806317718),(1310,1017933924591100018),(1311,68312278770055771986509938),(1313,130306826453197),(1314,118211594469399),(1317,65289927079803932852248712),(1318,6494033124652764741768),(1319,544759209186050283942687490201),(1320,1121522765482598514),(1321,9187564045425673175154),(1323,1058470170803519626),(1325,58827831918618),(1326,1121530463204868153),(1327,1121523865060548665),(1329,63228495716405),(1330,66528171753532),(1332,544992186337779753),(1333,5838921760),(1337,1121520566325100658),(1338,837768498281513018),(1339,1085496168627699915),(1341,136354006221005),(1342,1117020815256895700),(1343,851282596369686674),(1345,98414009008210),(1347,981904029939548275),(1349,1121523315305160857),(1350,100067437764751),(1351,517963990832963606),(1353,7969808679346279465096),(1354,66526628208672),(1355,134705007009907),(1356,134704738500723),(1357,9150620994039631102016),(1358,1117024664621359281),(1360,116009685147786),(1362,1116998272919207993),(1363,105565598990369),(1364,1058472919582457970),(1365,1035913683047817277),(1367,9150422813659686715424),(1369,66524815990816),(1370,50581897388064),(1371,14315123796898967068706),(1373,292766414929133593),(1374,14905419607257672720418),(1377,69520318722563164701327393),(1378,106115489931417),(1379,120960977551507),(1381,8117414157133615882380),(1382,29922832695026112912244742),(1383,277331515939561726011110653986),(1385,1121520564580032626),(1386,544994935586914384),(1387,8892398125847945208020),(1388,6107168797),(1389,58827899101234),(1392,98416425255046),(1393,1121528814071316649),(1394,8338874179505261527154),(1395,63778855542829),(1397,1035946125889290374),(1398,3691274262),(1399,1017933926738862194),(1401,65288783381671362860073107),(1402,131957301944492),(1406,1663046),(1407,522480784196984887),(1410,517946396499173414),(1411,5906112541),(1412,118761685377159),(1413,544998783407841367),(1414,127008760782983),(1416,6107578379),(1417,8080637785666051260531),(1418,1121528813870399654),(1420,129207784546474),(1421,981890277789138976),(1422,7584022560),(1423,48384350765111),(1424,7674768869354546372744),(1425,119856968712225),(1426,1085496717980688557),(1427,864790096045736000),(1428,128655746220065),(1429,1085496168627437740),(1430,1040455773099180166),(1431,8634062633022300176498),(1432,1035945574924869696),(1433,1058473471284396146),(1435,119859653066785),(1436,960678044181140015910979174434),(1437,224308023312483),(1438,1117016964482875506),(1439,986407080079450226),(1440,14631010397),(1441,8634112154473641828406),(1442,247615514129579596624601300998),(1443,9150638968851158327395),(1444,1099002568590942322),(1445,990912328102027403),(1446,1058466873409249419),(1447,7584055328),(1449,1085494518957547689),(1450,65289668897444495090720903),(1451,7969898769480768733332),(1452,120960977158224),(1453,1121528814205984944),(1454,7181394000),(1456,517973337956999210),(1458,990912328639144093),(1459,1053968769125630000),(1460,59380809351227),(1463,1062978719843827884),(1465,9150395803062139527283),(1468,11326751249810657181730),(1469,544999333566095415),(1470,39216688545572550453213186462837874828),(1471,517972787932479526),(1472,1117024664621293736),(1473,102265051635847),(1475,1049465171511795922),(1478,56825417187133271686398026),(1480,3959685149),(1481,65288783476248604570755208),(1482,981884778284761120),(1483,14832836721),(1484,131953609809974),(1485,1269782),(1486,1269911),(1487,1237018),(1488,66496823744058005826723980),(1490,517972787999858726),(1492,69521278376613707965841523),(1493,9150666051479267508390),(1494,66528171851864),(1497,1116991675178483832),(1498,986406529921523826),(1502,124806650757288),(1504,134704335847539),(1505,6936682921528952782988),(1506,1116992770998689846),(1507,544999334170386488),(1508,1121515067424546930),(1509,136355885293683),(1511,990912328102273181),(1512,1058466323049701515),(1513,1121523862913581171),(1515,1044962122311319761),(1516,136903225057464),(1517,1080993118353236138),(1518,8080367522406791356466),(1519,1085481871217492028),(1520,2312442301262406305528384630046738),(1521,75264155639667351533183090),(1522,8670960626972531286130),(1523,517946396499173398),(1524,995413728706117746),(1526,1053941280395296874),(1528,119859250954267),(1532,1053944579600334891),(1533,118211593576471),(1534,14362001441),(1535,963872585039691799),(1536,1035911480870232087),(1537,1035926881885814886),(1538,1117019163639873575),(1539,1017931725836279922),(1540,6912925770),(1542,47832514355238),(1544,9187537018878160076914),(1545,62126769537056),(1546,7969961796231957798986),(1547,960671696029287932351117312034),(1548,968367938397724810),(1549,1121523315305357481),(1550,968391028141899890),(1552,1237024),(1557,62129588420667),(1558,9150602992287317287026),(1559,544971292731113504),(1561,1121515066619011186),(1562,981884784526180375),(1566,8120770592),(1567,123617129618052973334986786),(1568,7969862735735947444372),(1569,8117432186925086769185),(1572,1040455773099180175),(1573,70730646787462470421659686),(1575,132506654941360),(1576,517972786523103285),(1577,58830046847035),(1578,1121530463808970936),(1579,136352327729185),(1581,62129588420650),(1583,101709188038688),(1584,1085496717511073962),(1585,66498926925102680015872140),(1586,544759510679549847462585925770),(1587,4464630041924447559718),(1588,9150666030035837517881),(1591,8892253978219376779400),(1592,8117414155484147163276),(1593,10884029392041627942946),(1594,3691249671),(1596,1121528814205984849),(1597,1121523314298642585),(1598,62126769528864),(1599,124801818386491),(1600,108807751488354105707266086),(1601,1121528814138876109),(1602,97311141593120),(1603,14563278880),(1604,66524144877609),(1606,1035933479625818154),(1607,106994141375484726920749101),(1609,136905372631213),(1611,123314861323729655803740198),(1612,19940691821695221934719340174572306466),(1613,136355885293748),(1614,65288746582760457151651976),(1615,7932775542222855282762),(1616,9150404801458388541468),(1617,136354072559709),(1618,116004383023159),(1619,75264229273503114548084790),(1620,75264524660127115389788336),(1621,1058458625931436205),(1622,539769060099315557196938428422),(1623,1121530462130839705),(1624,6912663600),(1625,11879145531),(1626,8121000024),(1627,544971293066715168),(1628,1121528813870317752),(1629,981902378725490711),(1630,544971292999606304),(1631,8117414164280642871450),(1632,74961444001882850747408416),(1633,792721504743784529),(1634,4381530368342877992106098368331910),(1636,981886985562406939),(1637,963870385950048399),(1638,8117490718327281238164),(1639,7932928700348475007112),(1640,66196547657538609962229900),(1641,4464526447035571208224),(1642,65288783476248604570755222),(1644,64987511238522682488291475),(1645,7674566196924746129544),(1646,1085496715363328157),(1648,70730646787499307081465914),(1650,70730646814520904845688896),(1651,8117490733720645378202),(1653,810742502202245148),(1654,75263491412736369298186390),(1655,1080962878159519856),(1656,539769061058762446553242501160),(1657,594245071879327059109264850984),(1658,1085496168627544240),(1659,128657491050589),(1660,1035927975759634514),(1662,12886179873),(1663,297137952068374072137322389544),(1664,131954280898624),(1665,131953878245434),(1666,102265050841121),(1667,517972787999858743),(1668,8634112156672665083962),(1670,1117021362931859576),(1671,1080992565912535083),(1672,1080966171056357408),(1674,128653330300961),(1675,12886147105),(1676,981883686357368922),(1678,1117012566838542363),(1680,106114953126000),(1681,1117024659184517152),(1682,1121528813870252225),(1683,106115221528733),(1684,117269494265800675729621024),(1685,8043649714780571410522),(1686,517972784979566618),(1687,71334740861516985543000203),(1689,119859250438202),(1693,126456722931745),(1694,8117553800061971415155),(1695,58830449418317),(1696,1058470170803527819),(1698,8117436690524915581076),(1699,66528037625944),(1700,7932964726946336424000),(1702,56631425966121),(1703,2129900615736198756450881027457048),(1705,1121528813870227632),(1706,544997684231667760),(1711,6107578394),(1712,544998784414572632),(1713,614090803520885369427733446712),(1715,1117024663345430617),(1716,9150666051479267647654),(1717,14905446625006609326090),(1720,1117010367815032890),(1721,864771402066083873),(1722,116006597845042),(1723,986407080079843475),(1724,7584145495),(1731,1012671526310898963758530707488),(1733,968324503526703130)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568800 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178454386d30971 0x1ac047842f0822 0xabe01a84db0742 0x5e2184cca30a65) (w 0x283c678430f863a 0x172c62d821d1076 0x1f244d48cf70f52 0x14343e685151a8e)) (q (w 0xc24299842b1a66 0xabc64d861d0a76 0x104435085e10806 0x136c1d0842f0836) (w 0x5744e884bb09ba 0x54408a80c110ce 0x333c14681ab021e 0x2b1401a830d096a))) (q (q (w 0x6c0d981db04be 0x50a0d5c17b06ce 0x162c392806b107a 0x3e45268085011a) (w 0xe0c02480c1020e 0x3194565804f0287 0xc1c68c806902d6 0x6c2868d2b0706)) (q (w 0xa3628381ab02f6 0x6b40b7810b1611 0x35a46b142af80d2 0x304083808f0d42) (w 0x442184c2d902de 0x1c40a783a1173a 0x1c94385830900d6 0xc1c18882af177a)))) (q (q (q (w 0x1c609b81330706 0x318452b83a11175 0x34b436d80110042 0x20c3658195070a) (w 0x2ef43928a750c92 0x6c183836700da 0x53e09b81330232 0x1c40a782250359)) (q (w 0x6ac09981370a5a 0x5ec1c1828d0a0e 0x1bc04640718036 0x1c9412d84b7079a) (w 0x304085810701f2 0x3514035806900be 0x6c1c1807102d6 0x2eca038c50702f6))) (q (q (w 0x3e616c831111b6 0x18420a7c2210ba9 0x2f0442e827316e6 0x11c42804221888a) (w 0x20c29680f90442 0xd741af8bbd14ea 0x141c14680710672 0x6ac00d836700da)) (q (w 0x283435a827e80e3 0xc4442e874d0022 0x240ca86cb04e6 0x3e45328bb281f3) (w 0x1d4c5de8a750106 0xce41ae835f093a 0x6ac1b3806d0036 0x12ec4f840f980e2))))) (q (q (q (q (w 0x189432782c50c22 0x2ecc0418a7504e6 0x6ac1b3806d177a 0xe0c183831105b2) (w 0x88600d817b01f2 0xe64526855d055d 0x23a112c1ad005e 0x5942ae8107107a)) (q (w 0x89401d813702d6 0xe0c00d822100d2 0x2d5a110c17b01f2 0x38c05d838709b6) (w 0x5ec00d80f90442 0x2bc08684b281f3 0x1a46328bc30d5e 0x2c07180bb001e))) (q (q (w 0x12cc24182848443 0x156c59042258092 0x12411283a1021a 0x206c65f8bbc844b) (w 0x11cc1428143167a 0x894060810b0966 0xc1c11088450622 0x28fa085c3670706)) (q (w 0x33bc0958385132e 0x1cec0d286cb032a 0x840818749035a 0x88408580e70076) (w 0xd9c00d8383060e 0x3e403881ab02f6 0x2574095896a8043 0x34ac53f8a750256)))) (q (q (q (w 0xce41ae835f0ea6 0xd9c03880f90042 0x2422010c3650356 0x2f2c141407181ce) (w 0x2b2c0b280ad0572 0xdc03d84dd070e 0x2fc0718ccf0226 0xa545e582b881f3)) (q (w 0x5bc26e81370506 0xec02f811302ca 0x2fc03880f9035e 0x4207cc367060e) (w 0xd9c036805b17b6 0x1b2c5de822b14ea 0x24007800d032a 0xd9407c81039a42))) (q (q (w 0x9940d5817b0036 0x40a07cc02104b2 0x96407c835706ba 0x860d5802104ca) (w 0x18207cc18119d5 0x3fc03185c91106 0x3074298852d15aa 0x188c41c864f0c9a)) (q (w 0x18616c817b0c3e 0x18e46d8bfb17cd 0x23c2030c2cb00c1 0x19ec644862f01ae) (w 0x12ec134864f00e6 0x38c31f84b30c3e 0x18c030809110e2 0xb6410d836700da)))))) (q (q (q (q (q (w 0x5ec12c83830622 0x189457f40618036 0x119417e85ec80c7 0x184222806301ff) (w 0x1ccc393871700da 0x9641c1831106ce 0x3e40bd83650e3a 0x604010801b158a)) (q (w 0x1841b2836280c3 0x9cc3a640638042 0x341438b872701f3 0x34541b3806d0302) (w 0x10bc03a887a8207 0xd5412c81030bfe 0x1840318021046e 0x21c42d88bf080eb))) (q (q (w 0x28cc5e08a97070a 0xa94397831110ba 0x60468287170e4e 0x18c1aa80210036) (w 0x12c2031c07500c2 0x16041d1873309ba 0x119429d85690ada 0x7242e885ed0106)) (q (w 0xd9c03688630e56 0x1d60c0872f0036 0x1ed4283875d1681 0x8dc03a8d15115a) (w 0x1cbc6828339045a 0x18401083630302 0x243a03ac36500c6 0x117416884b10ade)))) (q (q (q (w 0x26842ff86a109ae 0x18c03082370bf6 0x6c03a836504ca 0x84030836506c6) (w 0x2d043508bde80c3 0x18e30f846508ba 0x18041c08ad70205 0x217403186a10bfe)) (q (w 0xce415a82b3054e 0x9941c180210366 0x1840bd801b060e 0x2d0422d849480eb) (w 0x60439941038a0e 0x1d426b810314ca 0xacc153885d00c6 0x9941c18339056a))) (q (q (w 0x184183802102f6 0x111407f40638036 0x3fe1a3872a80eb 0x345403a86370c36) (w 0x2174152873300b6 0x18c42a836700da 0x60439387171a0a 0x8400d8061060e)) (q (w 0x18dc07f86208207 0x1ccc02d8d1500ea 0x341442a806d054a 0x1d60c087270e2e) (w 0x4645f88a2f04b5 0x9cc1c280370c22 0x13741c58635022e 0x188c15582b700ea))))) (q (q (q (q (w 0x21541b3806d0206 0x1c9c38b8d0500c6 0x18418380210302 0x6e1b2817b0036) (w 0x71c33a8563061d 0x90c10281ff0382 0xed412d40218482 0x18e1fa866280c3)) (q (w 0x1d60d281a31679 0x3fe046841d0109 0xe82081c54711ed 0x5ec3ff8d170c76) (w 0x42e2b58b3f0036 0x42c2ae84db1a2d 0x42e00d8cfd167e 0x345c67e83990ab9))) (q (q (w 0x172448c41438036 0x6564c384fb0846 0x98c5b382f90011 0x6542a4852314ae) (w 0x8c07380050af6 0x13ec2118233004a 0x91c09c810b130e 0x1ac0478143010e)) (q (w 0xbc0bd8cfd0742 0x2a720cac01b1a2e 0x13ec21181950bee 0x23c26e8143130e) (w 0x33f41d0806b010e 0x6c68b802f02f6 0x148c3d18b28832b 0xce400d8cfd09f2)))) (q (q (q (w 0x8c4004826312ee 0x654436816b017e 0xe8462b806b011e 0x50c085817b09ba) (w 0x6c68b802f19fa 0x241db88888217 0x50e035806904b6 0x50c0cacb09010d)) (q (w 0x231408881150182 0x33f4073802f0216 0x42e00d817b1a2e 0x345c0bd802f0329) (w 0x6c68b41958036 0x44406081428357 0x39c01788c5022a 0x33f40bd81950356))) (q (q (w 0x1dc0b741438036 0x2405f82f900e2 0x137407384e304c6 0x1ac0bd802f011e) (w 0x6c0a18cfd0742 0xda44bb8c648013 0x5ec0478267000a 0x177a038ccfd00d6)) (q (w 0x12c20084230466 0x1c40368cb11a76 0x261c2b081050012 0x39c0858007000a) (w 0xbc043808f048e 0x33f41d0806b02f6 0x6c68b81430036 0x6c0178d168013))))))) (q (q (q (q (q (q (w 0x1de2e18b2880e3 0x106c19d842f1166 0x4540f8822b048e 0xe6412d80ff118a) (w 0x30435085231612 0x345c03880e70222 0x5ec00d800919fa 0x34ec1238d54820b)) (q (w 0x5ec01283b901fe 0x137462b8071085e 0x135c35085230742 0x6c0048d17020a) (w 0x6c4df8d168217 0x315c25d8d468223 0x135c350852309ba 0x6c0048d17020a))) (q (q (w 0x16cc1f48b368287 0x8c2d685790a76 0x25dc1b080ff0362 0x59c59480bf0b96) (w 0x5ec23981450096 0x13741ea8cfd00e2 0x135c3508523083a 0x156c0a18d3b000a)) (q (w 0x42c08880070012 0x345c07381050742 0x14ec44e40238036 0x8c3ff86250c1a) (w 0x44422281431a76 0x137462b855b0216 0x41426b86a104c2 0x8e00d80091a2e)))) (q (q (q (w 0x22cc1288b5d0f2d 0x351c69d87d91652 0x137462b84bb085e 0x156c5e786a10a46) (w 0x2408284d704c2 0x6c67e80231a2e 0x34ec543896680e3 0x8c5e78d4700e2)) (q (w 0x12ec0738cfd000e 0x98426e8c570ab6 0x41426b86a10a46 0x8e00d80091a2e) (w 0x1f6459483e91719 0xee425c844508e6 0x2f3c59b8d471a76 0x315c25d80e7000e))) (q (q (w 0x1a84291826109ba 0x5ec2ad802309ae 0x33f400483a1083a 0x1c600d8d17020a) (w 0x11140368aff0e45 0xee42bd811103a6 0x351c3258d3b0afe 0x31943ff88db0c4a)) (q (w 0x1074291802300e2 0xe8462b86a104c2 0x12ec2ad84dd09ae 0x2468b8cfd020a) (w 0x2600d817b000a 0x2ca40b583390f45 0x5ec02f8b4d026e 0x4cc27f402399fa))))) (q (q (q (q (w 0x2d2c6b9407188ce 0x6c67e800900e2 0x34ec2cb89ac80e3 0x23c1238a8d1962) (w 0x17c0bd86a1010e 0xdc67e80091ae6 0x3fe15d801b1a2e 0x10ac2fa83a31145)) (q (w 0x15ea082c08f048e 0x32c41218d3b037e 0x8f442d410b8036 0x1cf43cc867b096e) (w 0xf3400d810b04a2 0x148c21c810507ae 0x2a9c0bd827301fe 0x33f40048d7300be))) (q (q (w 0x3fe00d8d17006e 0xed418284e30259 0x12dc08a883d001a 0x1b407482f9146a) (w 0xe8428f817b01fe 0x345c2ae80370a42 0x35cc09b807117d2 0x3fe00d8cfd0012)) (q (w 0x2ec2ae83a10d71 0x1c429080ff01c6 0x1c600d8cfd1a2e 0x6e40b580bf12ed) (w 0x22cc29140ff80be 0x10bc35082470217 0x96c01b8087010a 0x14c1fa8cd11652)))) (q (q (q (w 0x345c0bd805f07f2 0x1e4a088c01b19fa 0x4b6290855d006e 0x4b40b482a70281) (w 0x35cc05d846719b2 0x345c004817b0222 0x1c41f3801b19fa 0x1c6004801b19fa)) (q (w 0x44621583d90485 0x2992096c8d504b5 0x2e8423941438682 0x5161cd8419083a) (w 0x6561d1842f0855 0x5160a280af08e5 0x2cdc025874f1651 0x148c6a38d3b0036))) (q (q (w 0x345c26e8c570976 0x5ec25c81450036 0xe8426b86a119fa 0x27220a2c01b1a2e) (w 0xce440d8373048e 0x1b4024816705c6 0x40407480e301f6 0x33f4038817b028a)) (q (w 0x137462b8195154e 0x345c1d0841d0ab6 0x117425841458036 0x345c4d5836a835b) (w 0x5160ca801b028a 0x10640b380af0965 0x292c35c807d04b6 0x1f605d80e302f6)))))) (q (q (q (q (q (w 0x6be594850d18a5 0x59c05781950971 0x1f41d0855b083a 0x345c0bd80e30176) (w 0x2cda03ec01b19fa 0x1a843d080711252 0x65600d84bb028a 0x11cc0d9cb9f0965)) (q (w 0x81600d80711122 0x106c10289a9035d 0xf341de825b0822 0x5140388b37154e) (w 0x65400d800900fa 0x22446af8b3680fb 0x111400d814500e2 0x1f603e81950962))) (q (q (w 0xf8a0cacb9f08bd 0x246c22284b301d2 0x143400d8aa71a2e 0x2cdc0bd80490672) (w 0x6c67e80711122 0x6c0388891032a 0x30426b839b10e2 0x65600d8cfd1a2e)) (q (w 0x1244a5833911f9 0x654141845d10e2 0x51403e84d70182 0x5ec68b8cfd166e) (w 0x2bca03ec0710036 0x17041fb8d731832 0x22d42e485bf129a 0x240bd8bc705b2)))) (q (q (q (w 0x2cdc67e85490356 0x315c3128d3b00e2 0x267441f41458036 0x152403e81450a46) (w 0x2cdc62b88b50b92 0x75a0a2c01b00e2 0x65600d8b29040e 0x148c301825d16dd)) (q (w 0x12ec32588130afe 0x18942a4807d028a 0x315c45a81950b92 0x2a9c0388b371a76) (w 0x19f41ff41458036 0x6be07189d6832b 0x108c2eb8d470a45 0x2ca20ebcc5707ee))) (q (q (w 0x12ec1d081d70296 0x75e00d805f1a76 0x23c043881b01fd 0x12dc1de83d3040b) (w 0x2bac22281d70443 0x2a9c141807d02f6 0x35cc02f8071166e 0x33f400481ab035e)) (q (w 0x23a0ebc01b028a 0x17c07b81b5836a 0x2cdc2228d5e844b 0x404487422b8036) (w 0x206c04380370456 0x1b411281670232 0x35cc02f81d701d2 0x1f4004817b1a76))))) (q (q (q (q (w 0x1c4141801b19fa 0x5160d58145035e 0x3a416c8be700d9 0x22045d4865d018e) (w 0xe5401b89950f26 0x24141830311b2 0x5ec68b84dd19fa 0x2e1c42541ab8036)) (q (w 0x1b45f382d9090a 0x245d480c701d2 0x1ae423641d789ba 0x38c05d887115d6) (w 0x137467e800903ae 0x33320ebc01b1a2e 0x21c4259825b015e 0x2a9a115c0e30176))) (q (q (w 0x1c40a2801b03ae 0x25dc40d808a83af 0x97602f80490372 0x5ec074822500d9) (w 0x35cc02f825d0442 0x6ac0eb8c33035e 0x2a9c67e80710012 0x1f468b84dd1a76)) (q (w 0x5160a2801b02f6 0x1da0d5c05f0409 0xab4007822d12d2 0xd422280af02ca) (w 0x5ec52584b30226 0x1c459b80bb01c6 0x846a740778036 0xd0c1a0873d0c96)))) (q (q (q (w 0x299412385530452 0x1bc04588db131e 0x12ec26e8c570c4a 0x107c209828300ee) (w 0x5ec12d8aa700d6 0x1f403880090036 0x141c438800b01ea 0x1de26d86b88043)) (q (w 0x13d42d984791345 0xfa421185c909e6 0x157c3408b290802 0x2cdc08c80910016) (w 0x8162e488b483af 0x81421183e10fbd 0x315c25c83a303ae 0x137408c80af166e))) (q (q (w 0x84035822b02ce 0x5ec24b807704b6 0x38c03e80710036 0x33f405d814510e2) (w 0x15cc3fc40218036 0x2cdc09588e7143a 0xa0c55383410a0e 0x1de00d814500e2)) (q (w 0x6ca057c2510be9 0x1dc44884f1088a 0x6c0388b370a0e 0x6ac07b84b280ef) (w 0x9720d9c0c108e6 0x3040898049055a 0x5ec07484b308e6 0x35cc67e807d00e2)))))))) (q (q (q (q (q (q (q (w 0x1dc00d80090042 0x46419c88a483af 0x5ec0d981670092 0x17c553807d00e2) (w 0x33f400480211ae6 0x75c03680770036 0x3de07b81aa8367 0x229a0d5c4ad0359)) (q (w 0x96c21181ad8b92 0xad415681130356 0x8c4594800d07d2 0x22c5548035006e) (w 0x12440d8055010e 0x1f40bd816700ae 0x5140388b37154e 0x240108d7300be))) (q (q (w 0x6cc03b801b19fa 0x1f40bd80f68093 0x240108d7300e2 0x6c67e804900ee) (w 0x23c0f8811480ab 0x34bc04540f7806a 0x3dc0068977046e 0x15425b83b504b6)) (q (w 0x17c0a2807d02f6 0x1dc00480211ae6 0x33f402480c1017e 0x8cc5be40558036) (w 0xd401b800d04b6 0x310c40d80870116 0x12405f80c100aa 0x33f46b9805f00ee)))) (q (q (q (w 0x1c4004801b02f6 0x1382024c02100fa 0x5ec621816f1036 0x10d4346405599fa) (w 0x154c225842b0872 0x1f7c4c784f107d2 0x12e40b283a30232 0x141c0bd81010212)) (q (w 0x137462b8cfd0c4a 0x5408840778036 0x1cf4448817908a6 0x12e42a983410746) (w 0x59407d898f14ca 0xa1403b80871036 0x5ec02a85070506 0x2cdc55384d700fa))) (q (q (w 0x17c26e8c5700e2 0x33f400480211ae6 0x299202ac01b0092 0x3fc52740778a0e) (w 0x1de67e817b00ee 0x2aa45278cb31651 0x14440d80770506 0x2a9c0a2807d00a6)) (q (w 0x135c26d825b00e2 0x846b984dd18ae 0x6c0248cfd0012 0x6b207dc0550672) (w 0x15c594842307d2 0x17c59b82830096 0x108a07fc01b19fa 0x15e67e805f00ae))))) (q (q (q (q (w 0x81402b815900ed 0x21c080810901fe 0x17c02a833901f6 0x2cdc6b9825b18ae) (w 0x136c26e8cfd154e 0x5ec010804909ae 0x1f403880090036 0x8600d8d17028a)) (q (w 0xdc5da805319b5 0x235c068855d1ae6 0x4e423284e71162 0x33f468b800902f6) (w 0x5aa024c0210036 0x4d402f80558506 0x4ea02bc02102f6 0x35cc41881310176))) (q (q (w 0x33f468b80210012 0x2b0c29140718036 0x1a841238c571032 0x204042842f0ed2) (w 0x3da03bc17b010e 0x178c69d86a1044a 0x1dc02985c31552 0x1b402f817b0742)) (q (w 0xd414189c106d2 0x15c1ad8359001a 0x6c67e8d170092 0x1de0108071042a) (w 0x2aa420d81b51a75 0x5ec03b83f70b86 0xda4036821500be 0xd6c1ac800d006a)))) (q (q (q (w 0x33f4024807100ae 0xcb400d8d170042 0x33f4038804900ae 0x270202bc0210036) (w 0x345c02b80c10506 0x33f403880210092 0xed469d40578036 0xe8412d8cb107be)) (q (w 0x23c211824703ea 0x3041b4806d02f6 0xd6400680351382 0x1241418c4306b6) (w 0x33f4038805f026a 0x1de00d8d170042 0x177c03b842f16b9 0xd6c02b8b29166e))) (q (q (w 0x4d402482831886 0x33f4010807100be 0x98c04740778036 0x3401a80770d42) (w 0x27041ad83590182 0x345c0bd82831886 0x17c01081350092 0x1de00d8cfd00e2)) (q (w 0x1f605f835902c9 0x20601a83fb010d 0x204006835b00a9 0x15c03e807700a6) (w 0x124038813500be 0x33f468b802102f6 0xa4419b40498036 0x83c02ac36900a7)))))) (q (q (q (q (q (w 0xd6c0a68d73026a 0x240bd81b700d2 0x6c67e8d170042 0x1f402a40578092) (w 0x31ba02ac17b0042 0x81459b407184c6 0x1e8c59480631312 0xe8462b80710a46)) (q (w 0x1240bd84db09ba 0x15c0068035026a 0x33f401083391a2e 0x172433340778036) (w 0x18943d18b291312 0x2044698c568103 0xd403885230092 0x33f402b800d1a2e))) (q (q (w 0x28d2038c01b02f6 0x18f4038408181d2 0x2702038c0490736 0x345c54b863d0182) (w 0x141c47340d199fa 0xd40bd89c11086 0x89469d40fb9a2e 0x1b41e683b501ee)) (q (w 0x20407d80c104b6 0x15419c807700e2 0x1240058057001a 0x345c67e813500fa) (w 0x20600d817b0042 0x8c532850d166d 0x8e00d85230092 0x315c18985a50cb5)))) (q (q (q (w 0x96c04080390046 0x34407d80c110ce 0x15419c807700e2 0x1f4006800b0092) (w 0x6c68b8cfd026a 0x8e02b817b0042 0x91c131842f0215 0x1444418b29010e)) (q (w 0x3401a8023042a 0x840bd813500fa 0x15c00d8cfd1a2e 0x333c0f886ae8047) (w 0x1f40b3800f006a 0x35cc09880e30176 0x84004817b0046 0x15c00d8cfd1a2e))) (q (q (w 0x3c14080bc8047 0x2ec35c803504b6 0xe843c9813101c6 0x8c02f806b1ae6) (w 0x5ec68b8cfd00ae 0x2601080090036 0x19aa007c251043d 0x17c40d4852f0446)) (q (w 0x27ac2fc828f0bde 0x197c499401b8c5a 0xb74325801b087a 0x6e261865105ca) (w 0x1ada010c1850e1d 0x8e05d8861014e 0x1fbc2818cf7124d 0x3040a886a104c2))))) (q (q (q (q (w 0x45408784bb0ab6 0x21404780231996 0x97c01a800906ce 0xd7c1ae8bed061a) (w 0x1f2a011c17b1652 0xe6280861f151e 0x56c1ea825b0902 0x245fe8a7f1996)) (q (w 0x2fb412f835706ce 0x12ec594835f06ba 0x2ac01c4049818e 0x31c64d80490152) (w 0x45c08788430976 0x58c0ae815500d6 0x2fb418680350046 0x2ff40bd835d06be))) (q (q (w 0x5a2011cb290012 0x43c0638b971736 0x99403d87ef1726 0x2fb418380bf0706) (w 0x8c562817b00d2 0x13ac66240359652 0x141c4988d2706ce 0x99405f87ef02de)) (q (w 0x5ec693838317da 0x2ca40118ac50012 0x4343f84039806a 0x13c00840498ab6) (w 0x12449e808b16aa 0x5ec5e1816f0a0e 0xc443f984c3006a 0x2fb412c800917fa)))) (q (q (q (w 0x8c5628039060e 0x276c00840499652 0x5ac215804f0746 0x16ac49387e70a0e) (w 0x10bc35087ef1702 0x3040838a4d011e 0x2fb426182590092 0xb6418883070fe6)) (q (w 0x245fe817b0072 0xd45948023158a 0xc1c46f85a68073 0x4641b785070622) (w 0x2a3c31a40499786 0x2fb425d8a7b0572 0x12469386f30226 0x2b405387cb01b6))) (q (q (w 0x2ec5658bc30266 0x8c56280350072 0x1dd40048bfd02f6 0x34540108b2906ce) (w 0x8e1888cb88043 0x1f2c01ac46500cd 0xd943c58021104a 0xc4465c87ef0872)) (q (w 0x4f4008403989ba 0x16dc37780830b0e 0x1461b2878a8093 0x103436084771236) (w 0x23fc4a88665078e 0x33dc07a80210fae 0xe42a380490f96 0x288c320849706ce))))))) (q (q (q (q (q (q (w 0xc4442e862309ba 0x5cc4f884f08073 0x4401d872c8093 0x244406380e311de) (w 0x184422284b300ab 0xe41b2878b04e6 0x1374188885d0c46 0xe61b387750042)) (q (w 0x2444071803b0021 0x9cc6ba80118966 0x1cb41b387750f16 0x1fcc010878b1722) (w 0xfc201dc3650072 0x35c02bc1830d92 0x10540918127084e 0x1f5c3aa817502ee))) (q (q (w 0x125c1b387750042 0xec1d084030976 0x293a028c0510abe 0x5d439682650232) (w 0x14d421785071722 0x841b2878b0a72 0x1c601d83a10976 0x1f9c0388d610fdd)) (q (w 0x12ec01c87f300a2 0x4e4273403b8076 0x141c67b872d0106 0x14601085351206) (w 0x1c62a3803b06ce 0x1f2c67b812b0091 0x12ec1b2878b0106 0xec1b3802100e2)))) (q (q (q (w 0x22a445c40498a8e 0x38c09f40719016 0x149c27388370022 0x141c03887cb08ca) (w 0x1d5425d84cb169e 0xd9c3ba80210fae 0x1e2c01d80390fe6 0x2912008c021163a)) (q (w 0x46453b81730ade 0x33dc23284e70ffe 0x14d4217850700a2 0xec1b380210a72) (w 0x15429340498092 0x132c03887cb08ca 0x443f780490976 0x1dd401087d70eaa))) (q (q (w 0xec01c87f306ce 0x5da008c3650f16 0x443de80db0042 0x128a008c3670eea) (w 0x233201cc449097a 0x9a4164403b8232 0x1dd401088408093 0x46008870f06ce)) (q (w 0x16e2028c12502e5 0xb2202ac0410086 0xac4497407184e6 0x16f455e40779972) (w 0x224446f879680f7 0xb24134860a80fb 0x1f42040c1c91006 0xcf41bb4085951e))))) (q (q (q (q (w 0x23e21b879c810f 0x192a053c6090945 0x118453940a99116 0x3463a082e0817b) (w 0x10d44d886cf05cd 0x14d429c89af0a2a 0x255c2448c6281eb 0x3de0348c930c32)) (q (w 0xe240ba80431811 0x3644d78435123a 0xeac21b85350a72 0x3fe16c8c8481f7) (w 0x3352080c1890d31 0x29c04241078616 0x1ce407d4085920e 0x29e3c887810f0a))) (q (q (w 0x1fb2038c0db00e1 0x4262618d671af2 0x2c72085c0a30db5 0x1f6c07d410d8212) (w 0xaa408681090fd2 0x29e05388488213 0x1dbc06d873501f5 0xaa407d410d81b6)) (q (w 0x4360868176821f 0x4460cc81970489 0x330a098c8590991 0x141c2ae8537006e) (w 0x36c1a44133831a 0x4ee3b780f4826b 0x1b7a09fc2490d85 0x1f8a0a2c54103be)))) (q (q (q (w 0x4a4223414d996a 0x55602d87ca82a3 0x1d940accc3d1171 0x56e45487850f22) (w 0x30f40aec34d10f9 0x32dc3128ab306f2 0x58e39c87230f22 0x334c46784c707fd)) (q (w 0x87c126850d11fe 0x1e143c888a9187a 0x4440ba88251122 0x1b7c29f8b0a82cb) (w 0x52c58880d903be 0x315c226811b13c6 0x5940048bfd154e 0x7320b2c1110abe))) (q (q (w 0x1a5c2c7862716f6 0x77c24786e707fe 0x10b20b3c24d002a 0x1aec0c483f1002e) (w 0x224c12283230c52 0x48c126824902ce 0x5d40bb8321024e 0x1e5c3e88c3d0fd6)) (q (w 0x5943e28b370f06 0x5962f2855f0222 0x25a20c1c8270f49 0x1e2c54a899912be) (w 0x143447f87850f22 0x61609581251152 0x31c47f804b1ae1 0x5d40bb8825030a)))))) (q (q (q (q (q (w 0x26645a2416582ca 0x1434479879909e2 0x3640048bfd030e 0x315c09589e30222) (w 0x5940048bfd154e 0x6ae3388abc82cb 0xd044f28c3d1566 0x1e0c3cb87d113c2)) (q (w 0x5943a387c5166e 0xd34268897882cb 0xdd41bc88db0c9a 0x189439c86ff046a) (w 0x8b463241ad8f22 0x36c02588488367 0x2ac07941b5818e 0x2ae08b8113005e))) (q (q (w 0x3ce3c8872311b5 0x19d208bc7b10f19 0x22440ba41d7863a 0x5943b5817483e3) (w 0x10e42c885f4840b 0x280449287d0841f 0x81610281650f62 0x8862a885530be1)) (q (w 0x6e2102c20503e1 0x61c10241b9817e 0x14cc2848970844b 0x2ff408d84390986) (w 0x1e5c3cc873d0012 0x8943d281650f42 0x1334375411b840a 0x1fac174867d02cb)))) (q (q (q (w 0x89617489e6840b 0x211a114c5170dd5 0xd040658189044a 0x1c7414386b0844b) (w 0x1754338898e8457 0x9341248ab3157a 0x1e4461e821f0fd6 0x17942d787850e72)) (q (w 0x9bc5ee8ab4845b 0x211c112885f0c56 0x5dc4f0824d0492 0x5d408c81270246) (w 0x8c615d87e30ec2 0x2acc53287a70ccd 0x93412483410c4a 0x8ce0ba81110642))) (q (q (w 0x16bc08d822d0462 0x35dc6b8422d8bca 0x62434e42358976 0x132c1a5815c846f) (w 0x1c8c39c80f306ea 0x1d920aec7910c4a 0x8b42f2855f02c6 0xafc0ea8c1682c7)) (q (w 0xd040bb83750ff6 0x1f8c3b0877b04e6 0x2d34245866284bb 0x9862d7823284bf) (w 0x1794116816304ba 0x20bc6c3867282c7 0x10e458e85370996 0x1e1439c87910f1a))))) (q (q (q (q (w 0x3c3fb422d82c6 0x2492133c7e30ec2 0x99c119827f8872 0x58e11681630b5e) (w 0x10d410f82eb0355 0x157c41582a30a6a 0x1e4439c87850357 0xc44248d710bca)) (q (w 0x3a116c1630236 0xa063c687390f0a 0x17c01e422d845a 0x91c1fc88a110ca) (w 0x2f5c0e983770f5e 0x96c2cb89d3101a 0x23ec51e89bb11a2 0xd0405b80310a8a))) (q (q (w 0xa8c2b18b38850b 0x934124814d0222 0x5dc0ba89e101b2 0xa14116428d8986) (w 0x5da142c1630236 0x21241428135826a 0xa160b1811b0062 0xa362618b1d0519)) (q (w 0x151423282d10a99 0xa3c1468848851f 0x58c08d855f04ce 0x83a0b1c285045a) (w 0x227c3774087810e 0xdf41698ae11666 0x83e2a2804b003a 0x14dc26386250d19)))) (q (q (q (w 0x140c61e85070a6a 0x1e642d781750232 0x29ac424422d8f4a 0x1794116811a850b) (w 0x1124306422d82c6 0xffc29f83b30c4e 0x5c30386df0d8a 0x5dc3f58c3d085a)) (q (w 0xa3e3cc873d02ea 0xa3a148c4670e7d 0x16bc2af822d07c2 0x8b60b187a50efa) (w 0x49c091851509dd 0x5d43f5853501ea 0x212426187990e7a 0x13b41168031051f))) (q (q (w 0x58c3d2877d0236 0x12cc4ec8290845b 0x2e4438f8b4d1a92 0x133c28388490e02) (w 0x2c7429b81bb0976 0x34043d2877d0236 0x58e0b1822d0f42 0x2eac3ee81b116dd)) (q (w 0x28341f981d313a6 0x151451e820f14ae 0x118434087e08363 0x13ba0ddc54511a2) (w 0x111425384a3097e 0x46409381230a02 0x10cc5ac422d82f2 0xa460bc822d0232))))))))) (q (q (q (q (q (q (q (q (w 0x8ea14ac18702c5 0x1124251423b805e 0x24cc17c868d018e 0x249c3cc88cb164e) (w 0x24ca151c6250986 0xe4152c6250d1a 0x138c151806d01b6 0xefc01b85230882)) (q (w 0x5ec283855d124e 0x2ff42618d170f32 0x146415240398012 0x127a151c38d071e) (w 0x44c3068d3d07c2 0x96c49680c10a76 0x2c9c22084e28183 0x5c4060803705f2))) (q (q (w 0x15fc151822d018e 0x189446d864b05b2 0x1e6439e817b1196 0x7645fe84c31a2e) (w 0x1df43d28cfd0072 0x2408d85af052a 0x8b2060c5e502c6 0x30403680db0546)) (q (w 0x1cf40048bfd0bca 0x1e9467e80390f32 0x16bc0b182950efa 0x8ec6b940c18236) (w 0xf844ee8ac709fa 0x5ec1488429018e 0x2ff468b87990e7a 0x3043d08d010012)))) (q (q (q (w 0x46c2d78039169a 0xa543d28cfd0efa 0x2084406403982c6 0x13dc4d4896f15ae) (w 0x147c290854d088a 0x1e940048bfd0986 0x1a245268b268183 0x8b64658c9d1032)) (q (w 0x8ee0368ca50fc1 0x130c0bd878f045a 0x643d2800917fa 0x28945a68d73005e) (w 0xe414a8cfd0182 0x660b18d170236 0x289400c81b10475 0x33f408d80c1169a))) (q (q (w 0x58c0048bfd0986 0x6601c82950f4a 0x343201cc22b0f21 0x141c00c828714ca) (w 0x58e54a87908183 0x58c54a88930fe5 0x1ba44e98849037e 0x35c407941b18a86)) (q (w 0x8b6535877a8457 0x640d8423b952a 0x348c26d89aa8363 0x2d3c3fb4291876a) (w 0xa461488849152a 0x6c41488b4f0b45 0x141c08d80c10aba 0x2a9c0a18c568183))))) (q (q (q (q (w 0x59a060c5070182 0x224c3f581110e4e 0x30f408f81270246 0x5dc2af823302ea) (w 0xe414383771a1a 0x1cea01cc5e50032 0x8d419c8a131012 0x46429a8a650976)) (q (w 0x22520a1c79102ea 0x1cec222803f025e 0x12ec11a82ed1426 0x19c434386e51316) (w 0x157c07481430ce6 0x18943c2814709da 0x24b2097c79102ea 0x6b40978d7112a6))) (q (q (w 0x1e443128ab3187a 0x4be2a185e50abe 0x4dc28080631021 0x89400a80de8287) (w 0x49c09181771126 0x1f8c3b087f302ea 0x7320d6c4970576 0x77400a81018202)) (q (w 0x48c41481110363 0x5d40bb8893024e 0x8ce15d855f0466 0x6b600c85e5035a) (w 0x9f411ac2710dd5 0xa563f581270523 0x8cc3f1876102ea 0x4bc2f281ad1092)))) (q (q (q (w 0x46c00c80c10072 0xe5c37489f88073 0x150c08d8039072a 0x2b6a01cc0c10032) (w 0x1dec13980c18682 0xe400c84690f22 0x1d940ae8c2e825f 0x153c1c889b882bb)) (q (w 0xc0b386d10aaa 0x1fac00a81270246 0x5dc44981750222 0x5744f08497187a) (w 0x13b42af8469025e 0x6401c85e50236 0x4bc146822a802b 0x157c01c80151092))) (q (q (w 0x1fdc1288086802b 0x1e3201cc7610f22 0x59c449412f84fe 0x48c12887db0fde) (w 0x278408887eb024e 0x157c0ba8177187a 0x642af8039025e 0x154c47c4015802a)) (q (w 0x61c00a40398aa2 0x20a40d88892802b 0x5d40bb81270246 0x4be39e855f0576) (w 0x30f41ff84c70dd5 0x3e43b3415d8fd6 0x1e643be879f025e 0x59e00a80190e7a)))))) (q (q (q (q (q (w 0x192c52682f916e5 0x31242bf80e5003e 0x6fc2bb857d165a 0x23ec4148893048e) (w 0x1e7c3d2877d0a86 0x7346288c72803f 0xfb41d283ad0712 0x10ac127824b07ca)) (q (w 0x340441483fd1126 0x3e4036801f0f42 0x2ff468b8cfd0986 0x1e7c0b3817b0012) (w 0x1cf43cc877d0f4a 0x5600c855f002a 0x226c00fc13f0481 0xaec3c887e30682))) (q (q (w 0x3e600c801518ae 0x47c19f82bd0d1d 0x2cbc026813282cf 0x22bc08c88b109ce) (w 0x91c1a08847057a 0x1ccc3f187610d7e 0x8b4424404d82ce 0x5408d804d0267)) (q (w 0x3e43bd879118ae 0x14744f2404d8032 0x3e6026871d050e 0x139c0748507155d) (w 0x11944e188510c62 0x35c40d541ad89da 0x179407c81ad1092 0x1e14026811b002a)))) (q (q (q (w 0xd441640f98e72 0x5407c878d0872 0x69447b40358236 0x3e64718a25106e) (w 0x3e42ae8c2111a9 0x1bda07cc4651386 0x47c178863101d2 0xa1c0ba83750232)) (q (w 0xd402680150236 0x5408d801901f2 0xd42af828c81d3 0xd602680e91092) (w 0x19c21c8b910e5d 0x68c0d2837c81d3 0xd60c380348357 0x5d20d6c28b0111))) (q (q (w 0x19cc39a81b18c0e 0x5dc21a80db01b2 0xd411d882b029a 0x6b402688490986) (w 0x6b63188848829b 0x5d453580c70232 0x5343b2822b82ee 0xd402680150236)) (q (w 0xec0b94035830e 0x65c11f87588077 0x3e45c8871e809b 0x643be811b002a) (w 0x46c276828f006a 0xd43d2877d002a 0x48c1d6810081f3 0x4060bc84a5024e))))) (q (q (q (q (w 0x296c111829b0001 0x774080817110fe 0x2ff42618241048a 0x542af80f90012) (w 0xaec3d287990e7a 0xd43cf877d040e 0x34c0ef40018032 0x57407cc17701ae)) (q (w 0x1cf4041853b0416 0x1d9c3cf877d0f32 0xb22080c767050a 0x16e40df814d8646) (w 0x10942bd853b093e 0x147c299859711ee 0x111406d85070aba 0x5c648583a3163e))) (q (q (w 0x1df40b88b9b0a01 0x111406d8cfd0f3e 0x2ff42618767163e 0x5400081010012) (w 0xd43d2811b0032 0xf8429d88e882e3 0x141c51284fd15ca 0x11140b887a1124e)) (q (w 0x2ff467e84c3163e 0x46c00a81010012 0x1d9c00c879f0f4a 0xea000c0350002) (w 0x2ada00ac4c301b6 0x5d419081110ac6 0x27841a0813e8033 0xd63c687db1a1e)))) (q (q (q (w 0x4ac2b187c50ce9 0x42608488488203 0x49c0918abb01bd 0x4c0bb81750032) (w 0x1f6c3ac82bb0142 0x40848059092e 0x30f4263868c8033 0x426286895111fe)) (q (w 0x1e443c1811b8c4a 0x20943e8413f8f0a 0xca4177814e82e3 0x211c55986670c0e) (w 0x18943f5815d0682 0x179441287470f8a 0x4fc0b880a10026 0x32f43b6414f8bca))) (q (q (w 0x4fc0a78171104a 0x35d209fc0010bca 0x464049850104ee 0x295c40b817702ea) (w 0xaec050800501da 0x102c33f40058a92 0x1aa400287650e46 0x29c312815d1566)) (q (w 0x1e1439c87910f12 0x2b3c33340058002 0x8c42f28260814f 0x1cd41778ace829f) (w 0xd044238ab30cce 0x27843128cbd0fd6 0x1794002814f04ba 0x15242d7813f1376))))))) (q (q (q (q (q (q (w 0x1bd432640058002 0x189440984c70996 0x1e443c687890b02 0x6209fc7850e72) (w 0x409f826718fa 0x1aa40ae4005800a 0x19b469f85368033 0x19341a68741098e)) (q (w 0xb8c65b8a6901e6 0x27400c82770576 0x183455982170c1e 0x1e2c3c48d090c4a) (w 0x663c287390f22 0x3ce10185cf0b69 0x48c13786691125 0x1f8c43f8adb024e))) (q (q (w 0x1fcc29e80f30fe6 0x1400c83410fda 0xbbc05340f38002 0x27941ba851905d6) (w 0x1d54053c34113c2 0x48c0cd87d4827f 0x4fc43f8adb024e 0xbbc3338553044e)) (q (w 0x4c4f0837505d6 0x53e1a085e50142 0x1dbc39a82170329 0xbbc5738b430ee6) (w 0x146428a82e305d6 0xd044f28375027e 0x3cc312814f0c4a 0x400280190bca)))) (q (q (q (w 0x172c47a867281e7 0x1fcc3fb88ad0bba 0x4fe3f187610fda 0x53e3f787550bd5) (w 0x1fa4679853d042d 0x1454113814f0f46 0x2acc4f286670a32 0x211c0f1813f0c4a)) (q (w 0x64079834113c2 0x1402002c0050002 0x199c283831f1aea 0x6608c8625131e) (w 0x3e40098a9b0ecd 0x49c091815d03be 0x1e943be87990e7a 0x160ba8001000a))) (q (q (w 0x3ce31880ed0141 0x4fe06380db0359 0x53e31088370345 0x1fda02ec0db00b9) (w 0x60c3e8417190ae 0xaf41ba41838f22 0x4c0ef41958ef6 0x494050c0a102ba)) (q (w 0x1e1439c87830252 0x1d1c3e280a08347 0x68c09581270246 0x68e000818302ea) (w 0x1fac0e286430db1 0x1ec447f89510212 0x1e141718c2f02b6 0x332465e87830e72))))) (q (q (q (q (w 0x332465e87890b5e 0x1ce40ad8782835b 0x60c0d68174838b 0x1e0a0c1c0010346) (w 0x140c18175030a 0x6162868d8a8307 0x6b6664812b1981 0x211c0d682bd1729)) (q (w 0x60e0d181830682 0x24720d1c0f30f21 0x58c2838501088a 0x212408c87891ae2) (w 0x141c1a78d2882c7 0x364281846b0d0a 0x5dc1f080430126 0x6b608c84ed1812))) (q (q (w 0x60c08c81a302c5 0x58e0ba8001000a 0x10b4202804300ad 0xfe40814057945a) (w 0x3cc39986f10a3e 0x18c445884e701da 0x3ce08c84650cee 0x5dc1d580d900ad)) (q (w 0x13b42d787ed0ec2 0x9f413841038246 0x1d843f187eb123a 0x234447b84450fda) (w 0x49c08c81030a8e 0x40e08f80f31092 0x6a42aa8c7d014d 0x1a9413c87fb043a)))) (q (q (q (w 0x5dc06c80030312 0xbac4f081e30552 0x29e15d834106ea 0x1a940d1c27915b5) (w 0xaa40bb80d90006 0xd041ba82eb0576 0x21240918127014e 0x29e08f80f30206)) (q (w 0x3ce2aa85530ccd 0x60c0028001014d 0x2bf43ff40a782c6 0x12e45c1855d0746) (w 0x31c3188aeb11aa 0x20ca081c46502e6 0x35414c821d01e6 0x5cc193832903c6))) (q (q (w 0x40c42489e106ea 0xaec0b18341014e 0x29e0c180050002 0x60c081cc210c61) (w 0xea0b1c119000a 0x80e42480db1ae2 0x29c3b2818302c6 0x148438e416382e6)) (q (w 0xe841f98b070ffe 0x33429386ff0976 0x20c2a38163018e 0x1d940c180050002) (w 0x60c3b28203014e 0x38c3784163814e 0x4644e6863101ce 0x32f415e85471942)))))) (q (q (q (q (q (w 0xdd4044808302ce 0x2a9409980e38682 0x29c0b1834106ea 0x4ce00281830002) (w 0x111433983c10941 0x20ac283850104fa 0x32f439a8859152a 0x3cc08c81270266)) (q (w 0xdd455280e31092 0x60c05381630682 0x1bb2071c001000a 0xca40b982eb012a) (w 0x38c0ca82bd064e 0x27841ba81e301e6 0x1405381630682 0x28407c8766800b))) (q (q (w 0x1cf4093812302ba 0x1e940ba877d0f32 0x3022002c0050002 0x61c00240a187d2) (w 0x123453e81fa814f 0x98c18081cf146a 0x138c17c8b270066 0x2a6c2178d01005e)) (q (w 0x242c063806d145a 0x345c3ce817b086e 0x2cc45fe87a50986 0x29c0008cfd0012) (w 0x156403b4001800a 0x255444685d70d6a 0x278437f40059226 0x5dc32e80cf0b12)))) (q (q (q (w 0x175c424837905b2 0x23ac4aa8005048e 0x1fc0b640058b2a 0x14943a181190282) (w 0x31c158849302e6 0x17142598cb9125e 0x28ac30286a109aa 0xd043c140338002)) (q (w 0xdd4306844d00ef 0x32e449782d90c46 0x21245eb853b190e 0x1654002842f0066) (w 0x20a43e540058002 0xb3c25d88ff0f06 0x150c2ca88eb048e 0xf240198001000a))) (q (q (w 0x1600080050a86 0x253448f85d90e15 0x151459981610e52 0x1e1a019c595008e) (w 0xc2c32b407f8ebe 0x317c32b40a78c6a 0x223412386b50c6a 0x142ca891311d6)) (q (w 0xa1c4b140cf8002 0x2dc0b640e39682 0x2cac67a823901c6 0x123432b80ff16b6) (w 0x1a8431989570912 0x16540028033019e 0x44410f40058002 0x10e4412878c819f))))) (q (q (q (q (w 0x9541bc40e39402 0x304c4a8807681e7 0x1de07181750ed6 0x1da071c9510f05) (w 0xf0c2154005800a 0xb7c079407788c6 0x11d400988e081e7 0x12dc60a846d077a)) (q (w 0x36443540ff921e 0x5dc06380ff1092 0x12ec0ba8a21024a 0x14344a888ff086a) (w 0x3fe3c287390f12 0x4ac1a0850d12d5 0x17fa07fc00101fe 0x16ec51885c90cc2))) (q (q (w 0x10bc21884350976 0x1e14286895111fe 0x1407f88250c82 0x220425b40ff8002) (w 0x37c18b84dd0026 0x48c06382050e0e 0x5d40bb8249024e 0x1f143a382bb092e)) (q (w 0x1e0c42389e103c6 0x12ec29587b28027 0x4c424810f145a 0x43e487c50f06) (w 0x1dc2009c0ff000a 0x17fc30085d70b3e 0x278412386a1021f 0x5d2099c78314a2)))) (q (q (q (w 0xeac06a80d900ae 0x16bc099884902ee 0x275a02bc7470f92 0x181c11440eb81d6) (w 0xaec103801e8267 0x1f2c3c183410f8a 0x4002801300ae 0x14ac0a9400581fe)) (q (w 0x4e07a84bb0f66 0x3a00fc12b0309 0x297a02bc7470f8a 0x25f43da88470afe) (w 0x15c3e640f58682 0x14413811680af 0x38a002c00500ae 0x61442440579a06))) (q (q (w 0x16002836a81c7 0x125c47f845711b9 0x36c13884a481ff 0x1b4407f88490756) (w 0x1f9463a800303be 0x1e2c1f487791152 0x1e1439c87890eca 0x181426c855681ff)) (q (w 0x17141f98558822f 0x50608b85010a06 0xcba0b0c001016e 0x33c5ff8247060a) (w 0x43c2816102ee 0x58410787c082c3 0x10bc53b41618002 0x12a40b1c06709fa)))))))) (q (q (q (w 0x12ca0b6c595144e 0x354c43785591782 0x15d408b816c8307 0x150c1e485950a86) (w 0x179a08bc1610002 0x24ba0b6c2fb0cc2 0x2f5c2ad80670c2a 0x6562ca844f085e)) (q (w 0x1fc30a842f00cd 0x2f5c47681cf925e 0x238c33088eb1656 0x45c17d816d032a) (w 0xa04000859502c2 0xb641974117800a 0x5864f08847048e 0x1eb20b6c1170002))) (q (q (w 0x2dc12f41fb8aba 0x80e2cd81fb0f5a 0x2ba105c96d0a05 0x15fc10182278872) (w 0x308450242038002 0x1b6c3d68b4d0aba 0x1d8c21c82298146 0x43b18228845b)) (w 0x2bc2a880ce8453 0x8b411480af84a2 0x140b680010406 0x8a6461810a8407)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644571322),(1,1805962143481282566),(2,981890284365815840),(4,1761313),(6,98967590600843),(7,508961737836609568),(8,15705055338),(9,41374533811115534732625465411593568279),(10,986354844686540832),(12,8080218903068862275611),(13,299615645498839314926544371745),(14,1058472920454586482),(15,118203607375904),(16,15704342561),(17,9187564043225643098265),(19,1080982120619196528),(20,14362787926),(21,8486475169634681413782),(22,136904768463029),(24,8892389116448727556210),(25,9187564045425673191538),(26,594281947880132255112787050528),(28,925797),(29,986336702744494102),(30,62871485216827957417459852),(35,1121525515335147634),(36,98409981984790),(37,1058472920454709362),(38,131945757753379),(40,50029926727699),(41,465521978768795551508016021619),(42,58830448975883),(43,1080983769819070496),(44,9150666050926558060576),(45,4169446100798028570658),(46,66527366406199),(48,1040449725651321031),(49,8080597252170094690443),(50,1085480223091433608),(51,120410616758304),(54,12214255649),(56,517961789863288870),(57,63473070155292609173970966),(58,9150395788766475239538),(59,14499591250832349855820),(60,837769590611574838),(61,247615513317783231496731189254),(62,65893541556454353273544768),(63,9187564043225643221106),(64,463918595945455638),(65,8338914727845095194738),(66,5030577388247358108008081149845526),(67,297139765346323936701317398560),(68,986406528108871734),(71,8486367013419199496214),(77,2028471242300489109506482273075206),(79,75264155662188648540119154),(80,58830785044567),(81,131956093378672),(83,1121523862712033394),(84,20106926473090275826715866172917948450),(85,534854782287988422920432197780),(87,62127776210976),(88,8855491060922825105507),(89,972895731106128019),(90,12953460790),(91,1269792),(92,7583563805),(94,1121520566727778418),(96,58828234645554),(97,2332719758501327248662525311598598),(98,1103506163989913714),(103,54979943858208),(104,2028471238975537200638735772024857),(110,2454419177556018612385790269071386),(111,212942008510136900825406062598),(113,837719564241600538),(116,8855423559158169296928),(117,1035946124077326450),(120,9187455941986816770182),(121,508942495712092192),(122,616559425727824656678512975904),(123,75264524642080826546430066),(124,1842002486446260234),(125,34760417793608120027856928),(126,9187577556224219463794),(127,579425458483194323060740538400),(128,539759690702924679678257225734),(129,986406526229823520),(130,534852968530216010020067090512),(131,75263602079690012673384598),(132,36574286192429072244236320),(133,1080984316354281584),(134,6715132813418179518496),(135,616566986015689261232606806130),(136,35),(139,69822550470239279674507296),(141,36574249298940924825133088),(150,968390482211733654),(151,69822550456686699283439648),(152,1117024663346004022),(153,16616891556528527624104636683472945158),(154,71032472414033342697758752),(157,450644632006547734863142109216),(159,8080511658485520719895),(160,616566986015761324875904663667),(161,8117553798961519894667),(162,34458297014635613919461382),(165,58829979664443),(166,2176963522319282823190),(167,579424250811919991410277793906),(168,2028466291749516060052333485318150),(169,48934106562583),(170,579421829012141536045890461730),(171,91812912316438),(172,299611716010202117480625995799),(173,614074481251185398891076124695),(174,224308493058080),(176,75264524642048934333079584),(177,72846414752963978373775392),(178,1837523628649087001),(179,292766415063351325),(182,596756921486023531784407883808),(184,9150666044881123606560),(190,32342455257716895141478406),(191,6107439133),(193,616566985868115293249096302707),(194,118203607154714),(196,1823976541990764550),(197,62128245702679),(199,100059920597024),(200,15053047625036465766440),(202,5050916749138885327489156015603744),(207,91819019944070),(208,100063141961760),(209,757653762376385225360446750738),(210,124804368777350),(212,14905419600110310195234),(213,8080642258478279213170),(214,4442102749074164127781495979114523),(215,1035946122064060530),(216,1842004685469515782),(217,4462669910881929874801519177597066),(218,8671010148419644088343),(220,8117382630286755569803),(221,71032915284526946693070962),(222,194621209362531),(226,74961444434292736337903639),(230,10847144912192706764806),(231,616566985868169357887785549856),(234,14351814610967318495255),(235,247604632505755320172889169930),(236,8670960626972396986483),(239,1841990940500246534),(240,891353100192596835057327996998),(243,119309226369078),(244,9187564044875917443254),(247,1040455772025569414),(248,981890284365807648),(249,72543223887198110849548428),(251,71032730699973376892354620),(252,132506923409601),(253,72543703624156612144267296),(257,4766938250143139587095373778788384),(258,247607655004771797482921525273),(261,8855495625552529277082),(262,10994736881380184383498),(263,8671010166568364990578),(267,544999333499256905),(268,128654337351821),(271,450395700086456352),(272,7584129072),(274,2028401910403184503872188106031114),(275,7584153665),(276,594281042661980004631312416880),(277,986390580626382880),(279,130304208887976),(282,1837523629387644960),(283,1346594981489491974),(301,14228750536),(303,71032509456158425533882522),(309,8671014676762847412338),(312,1837523629521952844),(315,11289668611578937106450),(317,11289920815357093109778),(318,1842020078632304650),(320,1080966169512853536),(321,121510666362994),(322,117660226871328),(324,103907808657450),(328,3689740669693215375370),(329,837768498751094899),(330,3689740660347366539291),(334,819705163584634905),(340,15435751459),(358,9187523502580646174871),(362,8892371093253520957623),(371,1747451636638908488),(377,5030488226640663987570376501166134),(379,581898015048859899945064489075),(380,55315034689386229911437448),(381,9187564043223428407410),(383,9187564045424129581225),(394,616566985978867821882864173170),(395,1121523864993980569),(398,1751930493898776586),(402,32989308665867),(405,4464630041924447559735),(408,1121528811319795827),(420,71032472414033342697488407),(424,1116978477213294620),(425,1837530777085706321),(446,1017933926738837618),(447,925766),(457,74962256307210263055564860),(462,1080966171324792864),(463,102264782405665),(464,119311441690777),(484,9187564043226314358899),(487,9187564034427402395801),(488,9187559539076192723097),(493,517976086736068650),(494,136355549880457),(503,63229099991127),(504,12175328519691929477130),(510,925770),(511,1837523629186318408),(522,30226503194134150566379543),(523,9187577551825501216838),(531,252565762649705130189041844234),(541,62127574745120),(545,131957033410763),(552,75264487744112722489966707),(554,12470404365078758055954),(556,12470525977662262501394),(560,120410819158130),(561,1769969634775760968),(562,120410953375858),(565,1751918947952836614),(567,508957339790303264),(568,698121168188039223),(578,9187460449436949430387),(584,163354147403327258089700486089758006886434),(589,50033618018336),(597,9187523510829668024489),(610,963872585039945786),(612,131953609867318),(623,8892389114248763859014),(626,119311374590104),(628,819754099772031030),(629,65289115477109534427873415),(631,247614305093047990154204168202),(645,6107627597),(647,164715941728427531416470480890161688543266),(648,7181254691),(649,58829979230234),(651,247614909260620715815583432710),(653,1080990366620844074),(657,131954281152545),(659,986407080079573106),(671,194620672491619),(672,194621209395299),(673,15705333875),(674,129208120270962),(675,15705358563),(676,15436898419),(677,517976086736068699),(678,9150643533480191475826),(683,9187564043225978830963),(684,136903762043084),(686,121510733349021),(689,1751932692922064902),(707,8338914727844826472562),(708,136903761952921),(710,1080993118353334442),(711,13282160193960348811304),(713,15053083657681976754216),(731,9187464955233519591538),(733,297140067799297413374777327688),(734,1824007879146037254),(738,9187564043225643245683),(739,1058470170803470504),(749,1058458625931321514),(755,9187564043225575850098),(756,16616668450025910065458444061949239302),(766,1085481871217631337),(770,9187564043225978699891),(771,1842004685469474822),(778,134705409843314),(779,9187537010630480781426),(782,134155586650226),(784,124258908258418),(792,986406526230118514),(793,136905641074802),(795,9150643533480057020530),(796,1121531011081502901),(799,136355885252788),(804,98967590625448),(809,1368106),(816,1085469776858718266),(817,986399382491603098),(820,31133529438102815655477258),(824,222657816272968),(828,1010191112391569780621380780042),(833,1080990366620844071),(834,222846737750257574251306500102),(837,277328794306833002863205351458),(838,287235942948317587565823270984),(840,3187043),(841,69823546729544850863652978),(842,3186983),(845,3186987),(848,16174973137),(849,3186995),(853,247612189029952634158823129094),(858,9187564043223227007144),(862,3318099),(863,30225543832837929415491616),(864,297135835857889432578000748568),(867,4464634540572782419991),(871,3187027),(873,1630288),(876,164713947582120949846141235124074658938912),(877,1080944184179867760),(884,1085494518957662409),(885,224307083673632),(887,1049459124130234482),(893,117270232225656509930209318),(897,75264524664632364552954038),(898,143617366974359995321851920390),(901,98967590600871),(905,120406858932317),(908,132505983885488),(916,1058472920589369458),(920,2398342472750273396758),(923,819735405792378934),(925,837749804301860922),(927,864771402066083904),(930,1747451637243011144),(933,75264155635162102235725938),(934,3948053624175865511970),(935,62129588363323),(939,124259646742642),(941,124259109585010),(943,1121528812863619241),(949,1080983769819512859),(952,9187446934790850691186),(959,15053056633885323739178),(970,66526561099856),(973,986399382491603083),(980,7584178224),(981,2398324453952643661847),(982,1080966175620202528),(983,1116972981198831730),(988,102158438020456770957393938),(989,8892321555856307388570),(991,596758131850689183617333395570),(992,75264524660127114853007474),(993,7121289988699447361689),(995,9186892928805704785952),(999,1058472919313989746),(1002,247603725516224686323537100806),(1010,6107168779),(1013,630816),(1018,132506990575792),(1021,35738087735338),(1022,36574212369422328770519078),(1024,15089887047994768236578),(1025,56631426211895),(1026,75263602214811197378969750),(1027,1058466323184050376),(1031,1035948325248606362),(1034,1035947773545725979),(1038,56628540211242),(1039,62126769504288),(1041,1040450275608043655),(1042,6107389984),(1043,6107439163),(1044,7181131824),(1045,66526292607008),(1048,842271545871089778),(1050,544971292731129894),(1051,1053963273782313099),(1056,3691249689),(1059,35738087784480),(1060,14362820694),(1062,14831984672),(1063,14563368992),(1064,707150362641645626),(1065,1040455772025569419),(1067,120410617028640),(1068,1117010367546597430),(1070,1121530462063755417),(1076,544997684231585830),(1081,120410617757789),(1082,1035930179346415643),(1083,9187564043225575891120),(1084,9187564043773251289260),(1088,128108541304966),(1090,1116998273120780461),(1091,1035947773277192231),(1093,277330306866150151540777033762),(1095,6912663594),(1097,7181131814),(1099,100067436929056),(1100,1116976274834137143),(1106,517946946456313882),(1108,6107537440),(1109,981884779694047264),(1115,117270269065095413030780960),(1116,2454419177555575822974026829266967),(1118,8707921675711766282354),(1119,1085497818096500936),(1120,8634112159971199967296),(1123,1121523865061326963),(1124,126454038577185),(1125,1085494516071604377),(1127,15089887047995372142626),(1128,1017933926604423282),(1131,120410617782426),(1132,126458670014677),(1133,66528171720760),(1137,1053963273782337650),(1138,35737886261277),(1140,62129588420682),(1147,1117016966630621298),(1148,7584186472),(1151,6107627552),(1153,5905842205),(1154,117659959230496),(1157,48384350666807),(1162,1121530462130856089),(1163,9187564034976151478425),(1166,56630755123282),(1168,1121523315976364201),(1169,1121520564311597170),(1170,544997682688040992),(1171,7584055384),(1173,8671014676764995158130),(1174,1044962122311319752),(1175,1121530463808970968),(1177,66526628208720),(1179,1121511768218574962),(1183,9187514494833447813320),(1184,1121530461929537689),(1185,986403780672577675),(1190,1062978719844090060),(1192,6107562016),(1195,9187564043225643262066),(1197,129206643695786),(1201,75264524642036289949368352),(1202,120960977158227),(1206,1080993118353596618),(1208,30226503189646496944635922),(1209,9187523502575880781906),(1210,134705409056850),(1215,9187564043226314358984),(1217,1053928080886423634),(1220,1062978718434410635),(1221,108807788399861599707005000),(1225,63779258589276),(1229,1121523315976626377),(1234,132506722107585),(1242,1378133375638200343),(1245,1085496717980950733),(1249,1040449725516931207),(1250,118207567044679),(1252,792711609139134497),(1253,544998784414605404),(1255,1058466873409495179),(1257,127008761258150),(1260,1040450275608019079),(1264,35738087718944),(1265,6107389974),(1266,544986136809275424),(1271,1085496168560664777),(1273,116006262300722),(1275,120960977158219),(1280,131956025802833),(1281,1044962122311057576),(1283,2434168959531839468935591106019362),(1285,132506923630797),(1286,1080993112984207494),(1290,5839167568),(1291,2312442300355490579888528234397719),(1296,1121528812863561843),(1297,1121523865061171353),(1298,990912325082046578),(1299,1121528813870399704),(1302,6912925776),(1310,1017933924591100018),(1313,130306826453197),(1321,9187564045425673175154),(1323,1058470170803519626),(1326,1121530463204868153),(1329,63228495716405),(1330,66528171753532),(1332,544992186337779753),(1333,5838921760),(1338,837768498281513018),(1341,136354006221005),(1345,98414009008210),(1349,1121523315305160857),(1351,517963990832963606),(1353,7969808679346279465096),(1354,66526628208672),(1356,134704738500723),(1360,116009685147786),(1363,105565598990369),(1365,1035913683047817277),(1369,66524815990816),(1370,50581897388064),(1371,14315123796898967068706),(1374,14905419607257672720418),(1382,29922832695026112912244742),(1385,1121520564580032626),(1388,6107168797),(1389,58827899101234),(1393,1121528814071316649),(1398,3691274262),(1399,1017933926738862194),(1402,131957301944492),(1406,1663046),(1410,517946396499173414),(1411,5906112541),(1414,127008760782983),(1417,8080637785666051260531),(1418,1121528813870399654),(1420,129207784546474),(1421,981890277789138976),(1422,7584022560),(1423,48384350765111),(1425,119856968712225),(1426,1085496717980688557),(1427,864790096045736000),(1428,128655746220065),(1429,1085496168627437740),(1430,1040455773099180166),(1432,1035945574924869696),(1433,1058473471284396146),(1435,119859653066785),(1437,224308023312483),(1438,1117016964482875506),(1439,986407080079450226),(1440,14631010397),(1441,8634112154473641828406),(1443,9150638968851158327395),(1444,1099002568590942322),(1446,1058466873409249419),(1447,7584055328),(1449,1085494518957547689),(1456,517973337956999210),(1458,990912328639144093),(1459,1053968769125630000),(1460,59380809351227),(1463,1062978719843827884),(1468,11326751249810657181730),(1471,517972787932479526),(1480,3959685149),(1484,131953609809974),(1490,517972787999858726),(1493,9150666051479267508390),(1494,66528171851864),(1502,124806650757288),(1504,134704335847539),(1506,1116992770998689846),(1508,1121515067424546930),(1512,1058466323049701515),(1513,1121523862913581171),(1516,136903225057464),(1520,2312442301262406305528384630046738),(1521,75264155639667351533183090),(1522,8670960626972531286130),(1528,119859250954267),(1532,1053944579600334891),(1534,14362001441),(1536,1035911480870232087),(1537,1035926881885814886),(1538,1117019163639873575),(1539,1017931725836279922),(1540,6912925770),(1542,47832514355238),(1544,9187537018878160076914),(1545,62126769537056),(1549,1121523315305357481),(1552,1237024),(1557,62129588420667),(1558,9150602992287317287026),(1559,544971292731113504),(1561,1121515066619011186),(1562,981884784526180375),(1566,8120770592),(1567,123617129618052973334986786),(1568,7969862735735947444372),(1572,1040455773099180175),(1573,70730646787462470421659686),(1575,132506654941360),(1578,1121530463808970936),(1579,136352327729185),(1581,62129588420650),(1584,1085496717511073962),(1587,4464630041924447559718),(1588,9150666030035837517881),(1591,8892253978219376779400),(1592,8117414155484147163276),(1594,3691249671),(1596,1121528814205984849),(1597,1121523314298642585),(1598,62126769528864),(1599,124801818386491),(1600,108807751488354105707266086),(1601,1121528814138876109),(1606,1035933479625818154),(1607,106994141375484726920749101),(1609,136905372631213),(1611,123314861323729655803740198),(1612,19940691821695221934719340174572306466),(1615,7932775542222855282762),(1617,136354072559709),(1619,75264229273503114548084790),(1620,75264524660127115389788336),(1621,1058458625931436205),(1622,539769060099315557196938428422),(1623,1121530462130839705),(1624,6912663600),(1627,544971293066715168),(1628,1121528813870317752),(1629,981902378725490711),(1636,981886985562406939),(1640,66196547657538609962229900),(1646,1085496715363328157),(1648,70730646787499307081465914),(1650,70730646814520904845688896),(1651,8117490733720645378202),(1654,75263491412736369298186390),(1656,539769061058762446553242501160),(1660,1035927975759634514),(1662,12886179873),(1663,297137952068374072137322389544),(1664,131954280898624),(1665,131953878245434),(1666,102265050841121),(1667,517972787999858743),(1668,8634112156672665083962),(1672,1080966171056357408),(1675,12886147105),(1676,981883686357368922),(1678,1117012566838542363),(1682,1121528813870252225),(1683,106115221528733),(1684,117269494265800675729621024),(1685,8043649714780571410522),(1693,126456722931745),(1695,58830449418317),(1696,1058470170803527819),(1702,56631425966121),(1717,14905446625006609326090),(1720,1117010367815032890),(1721,864771402066083873),(1724,7584145495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568800 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a2064c0c90449 0x150c0fd87ad0286 0x5b410180010b36 0x50e2bf8227000a) (w 0x1c4401f80c902ed 0x150c3ac87db0452 0x2be21c80ae807f 0x80c0a18317007e)) (q (w 0x5b408b80050002 0x1d643ed8294807f 0xfc424817518fa 0x19a01fc16d022e) (w 0xb543b88a4318f2 0x27c07440c988ca 0x1a4a04fc00108ca 0x3a61ca839709b2))) (q (q (w 0x27c41b88570215 0x83c23289c30192 0x11845f1409f8002 0x74c3e789d304b6) (w 0xfe43948a53141a 0x28f449185c707e6 0x3152085c5451242 0x73c30a84e5060a)) (q (w 0x58c471892d04b6 0x50e0858595032a 0x50c4f781cf144d 0x4dc03141438216) (w 0xaec057803480c7 0x27c00081430216 0xd60028117007e 0x12ec510871904b5)))) (q (q (q (w 0xfe28388d90a6a 0x203c2ac8a2104b5 0x1c1204fc5491376 0x184c216862b075e) (w 0x140c22283e10c1a 0x1e2c68480550a02 0x24c123803f013e 0x5d40bb821f0232)) (q (w 0x1e2439c87850576 0x28b4295868c807f 0x1b8c31181e10a7a 0x13142608463122a) (w 0x3ec1d584bb097a 0x1e243f5803f1092 0x179432087850e72 0x116c49f403f8002))) (q (q (w 0x45e26c8a20815f 0x46412387190f75 0x2bc12d817513c2 0xd401f8001022e) (w 0x1f1c29a4137800a 0x5b63e9823482c7 0x302207dc27101f5 0x58c0b6850713ee)) (q (w 0x1fac08c812704fa 0x58e42482a902ea 0x4002803f026e 0x3c3f4403f806a) (w 0x1c4406585e8826f 0x94412682490fb6 0x5d40bb811113c2 0xfc140800107a2))))) (q (q (q (q (w 0x62c0bb416d806a 0x181c3ed80fa8317 0x5dc0ba818b01b2 0x1f4c09b41958fd6) (w 0x5b442482a9032a 0xfe01a803f0502 0x235c07680f10599 0x2dc23286310dde)) (q (w 0x198408785470c42 0x215c033878d085e 0x19e23280eb126e 0x19c42481ad02e9) (w 0x19e3c287390f12 0x19c0b180b70205 0x1401f80350002 0x21dc6108182806b))) (q (q (w 0x43b28285112e 0x1d9201fc00102c2 0x75437d406794d6 0x223c0c78177049a) (w 0x96c4dd8d090392 0x190439c87890eca 0x3ae05785490bca 0x168444080250079)) (q (w 0x1c6c46384b700d6 0x1454694402583ce 0x1f9c3eb86790682 0x9cc07c831d0182) (w 0x31c08886a1004a 0x5dc123811f024e 0x3ac276818f02ea 0x2bc12d89bb0806)))) (q (q (q (w 0x6c2012c549022e 0x1fac0bb827101b2 0x29ac3b9876f021a 0xf642480670552) (w 0x14000803f004a 0x11144b94025806a 0xfe2cd83b50962 0x19e35f80870fb5)) (q (w 0x943b28c7d0eed 0x31c4ec4087806a 0x97c08c885102e6 0x2d3c38e8507007e) (w 0x34443c680b90976 0xfe2a1853b09da 0x31c2b78a5d0e61 0x21ca060c4b30962))) (q (q (w 0x12ec2ac853507e6 0x184c31184450182 0x150c29d82730c1e 0x94140403f807e) (w 0x97c1a084708183 0x266c63e872f0aba 0x48c3ea40eb82ce 0xc9416f82db043a)) (q (w 0xd0442387fb114a 0x1d643ed806701db 0x3a033c27318ea 0x316c3aa40f18072) (w 0x19c0788199033a 0x157c32080c101d6 0x140128087007e 0x54c0bb403f8002)))))) (q (q (q (q (q (w 0x21e2648b9900cf 0xd401f884914d6 0x46412f403f804a 0x134c13783bf064e) (w 0x1b5c102877505ea 0x1c6c28382530d5a 0x145403b81e301ea 0x2e423789e10fd6)) (q (w 0x1e43bb8b990682 0x1d9439a81e70992 0x1de24b86410ede 0x1e623e80d10d81) (w 0x1e41df80af08a1 0x1fac25d80f3169e 0x1e1439c8d110f1a 0x1e603b84970c82))) (q (q (w 0x1d643ed80ed0d7d 0x1e463e827318ea 0x9401f803d00ee 0x9601a80050002) (w 0x212201ec03506d5 0x13b4009403f810e 0x22442487650ede 0x22442483ab02ee)) (q (w 0x179c1ce40138ee6 0x2f2460d8a7504b2 0x1de3c1850d109e 0x2174693856f0189) (w 0x34641888a231882 0x12dc222814b186a 0xd9c5e48c1b0966 0x23fc61a4079818e)))) (q (q (q (w 0x1e4043c4bb09ba 0x1dc0bb81b50022 0x57203bc28506ce 0x1f443a387c50362) (w 0x1dc03cc0d7104a 0xd9c0bb81c502ee 0x33240ba407780ee 0x1de1b380770183)) (q (w 0x1964188801f1869 0x12cc22286110c46 0x21240638367010e 0x1dc139817701b6) (w 0x31040528484803f 0x1bfc25d83110966 0x36c06684151092 0x1ce43c18177018e))) (q (q (w 0x7e03b801f0f0a 0x1de00f807902ed 0x1442358745116d 0x22a463a87e502b6) (w 0x1ce43c88783187a 0xd9c00f80770f0a 0x1461b380c0803f 0xd9c2178d251731)) (q (w 0x7e00f805080ef 0x88c12b803900b5 0x2b6c44988290382 0x1b3434f842707e2) (w 0x1fac3038563024e 0xdb4139811102ea 0x36c01cc4ed0abe 0x1b1a028c0d701a6))))) (q (q (q (q (w 0x1044d282450afe 0x1aac0ef842f1a06 0x1ce43c2815d0c4a 0x35c0698175187a) (w 0x14600f80510f22 0x12cc25b845b00c1 0x146028817680c3 0x14400f80b70c61)) (q (w 0x5dc06380db1092 0xee261803a80a3 0x1b4a01ccc750071 0x137465c84b71a06) (w 0x212401c86ff0622 0x31c06d80d3019a 0xe60bb8051003e 0xe8c381837f0e21))) (q (q (w 0x149c25c8a4309ba 0x212423280e90e96 0x31c0da80db019a 0xe4028801f06ce) (w 0x1484281403982ee 0x5d45c881190e36 0x12cc233873707ea 0xd9c0f389d900c2)) (q (w 0x17941794051818e 0x21240988859152a 0x1d9400f855f00a2 0xe41b3877b187a) (w 0x1b4c25b405182ee 0x54c29c407980ee 0x79c06380791092 0xe41b3805100ee)))) (q (q (q (w 0x181c3bf405182ee 0x17fc0ba8bf90b92 0x4c4415842f016a 0x157c1a480d90eea) (w 0x1dec42487350eca 0x7c01c80510112 0x14e203cc17706ce 0x212403c807700ce)) (q (w 0x7c01c80510112 0x18cc4a0401f86ce 0x16e40ef8b3a8073 0x9aa028c2070a22) (w 0x182033c59716a6 0x29ec39440778742 0x21e26e8a2280f3 0x232052c8290041))) (q (q (w 0x198c01781f50886 0x2cb462485771756 0x14fc061408d93a6 0xe0a05ac2411052) (w 0x306123823d0512 0x2d429f82a10c1d 0x181c36f80c11052 0x2bb403881c70382)) (q (w 0x5e4162812305b2 0x5ec2af8273016b 0x2ff41b3806d01b6 0x26a060c01f0012) (w 0xe941d68b1f080e 0x30e021890b124e 0x196413a86230c21 0x12641d683110d0a))))))) (q (q (q (q (q (q (w 0x30c21584bb1ae2 0xe7c0bc83fd0086 0x1ce43c684390302 0x1b406d80c10f0a) (w 0x7c0048bfd06ce 0x49425e8970818b 0x1e1439c8d03151e 0x36c06080c502f2)) (q (w 0x245fe836700da 0x5ec05a40c5803e 0x9cc0048bfd01b6 0x2c8a05ac36700da) (w 0x4ac68c8d2b0f86 0x259458f40d182f6 0x15742a1897f1ae2 0x5e408c8265189e))) (q (q (w 0x1b40048bfd01b6 0x3140608d0506ce 0x1a427540eb803e 0x1cec240848719a2) (w 0x76417b850104b6 0x5e408c80eb169a 0xe7c06d817b0aba 0x34140628265189e)) (q (w 0x1b40048bfd0182 0x35c2075c367003e 0x1e0a011c4bb0046 0x1b406d80eb151e) (w 0xe7c0118bfd06ce 0x7c00480c50182 0x2bb43e281548183 0x2ff406d812b0ed6)))) (q (q (q (w 0x12f417340c58012 0xe9458f83e50aa6 0x6f43dc844516d2 0xf8436f86d50a0a) (w 0x71c02885630c0e 0x49c0918aed1126 0x2ff401080db0232 0x36c0bc84ed0012)) (q (w 0x3042af800917fa 0x1461b3801f00da 0x2ff406d80c502f1 0xd9c03680510012) (w 0xc8c1224051803e 0x96c4e981bf0592 0x36c08c820b07e6 0x36c0bc800917fa))) (q (q (w 0x1b40048bfd0a8a 0x304028801f0376 0x214c52b40c586ce 0xff421583e10746) (w 0x5e4095876b1402 0x2ff41b3806d01b6 0x1442a2801f0012 0x95a028c0c50182)) (q (w 0x181c34f86df191e 0x224c0ee81c70ac6 0x36c57680a5018b 0x5e40048bfd0042) (w 0x1b406d855f06da 0x7c0048bfd06ce 0x8602885e50182 0x96a033c54500cd))))) (q (q (q (q (w 0x3ae2a281bb1376 0x3440fc85d91299 0x16643df817917e2 0x151403380eb1256) (w 0xd9c03680db0042 0x30400f800917fa 0x166c511402180a2 0x30c33184bb1ae2)) (q (w 0x245fe83fd07c2 0x1ce43c2836700da 0x7c010839f1a0a 0x1b406d81790232) (w 0x7c0048bfd06ce 0x1914222807280a3 0x1e446b8801b163e 0x2ff439c878501b6))) (q (q (w 0x91c2f8401b8012 0x195c1c1857f01a3 0x188c19c801b0622 0x172c28686650cd6) (w 0x841cf80c102f6 0x1e0c1b3801f00da 0x843c5878d00a2 0x194017873a8037)) (q (w 0x238c512825b00c6 0x1961328c4f0aba 0xe941d6815102f1 0x1e0c4858b1f0a16) (w 0x36c00d802300ca 0x245fe836700da 0x341439c87850182 0x6e010801f073e)))) (q (q (q (w 0x14601080510f19 0xff44b884bd0185 0x19606d8179024a 0x1e3402887831a06) (w 0x245fe836700da 0x7c01087390f0a 0x10c423a84ee80a3 0x96c4858129024a)) (q (w 0x1e440fc80dd0f2a 0x313c07587830066 0x6c028802304ca 0xd9c036800917fa) (w 0xe7c39c87850182 0x316a00dc021003e 0x2d0c3ba877717f2 0x7243e9874c803f))) (q (q (w 0x861398245032e 0x1c200fc207003e 0x2ff403680b50392 0x7a011c3670012) (w 0x7e008801b06ce 0x151c00f8083007d 0x16a01fc3670036 0x29ac01f40518fa6)) (q (w 0x151c00f80831092 0x1fa201fc01b06ce 0x81c4478aed00a2 0x1b406d836700da) (w 0x20c424803f00a3 0x4400d854706ce 0x126c071401f803e 0xd9c00f8cc90eda)))))) (q (q (q (q (q (w 0x1d1c3e2805a807f 0xfc0ba812b0ed6 0x2ff200fc01f0022 0xd9c00f800900a2) (w 0x115200fc0110036 0xfe309860f08f6 0x12da028c1850f91 0xff41d1871109ba)) (q (w 0x181c36683f1085a 0x35c06681110fd6 0x5c202dc127018e 0x2b3416e82a113e6) (w 0x32c458281ff03c6 0xfc29f81c9111e 0x181c02d86df0daa 0x16bc09381230222))) (q (q (w 0x36c42480d709da 0x5d4139801f02ee 0x91c2c6838280b7 0x7f416c81931962) (w 0xb241228b05186a 0xd9c0958815110e 0x5d4139801b0a92 0x21a02dc01f00b6)) (q (w 0xb742b48d1d0afe 0x1b7c16181010a82 0x181c19181ff049e 0x32ec61a888f1962) (w 0x6c443881501ae 0x5dc095874706ce 0x6740a240718ed6 0x8ac0388174816b)))) (q (q (q (w 0x7e00f85af00b6 0x4646648713169d 0x7c1b3877702ea 0x130c06183fc803f) (w 0x1f4c3a887e90fda 0x2f640af810480b7 0x198c25d80ab006e 0xf8406185050a06)) (q (w 0x21d4188843907fa 0x5ec3e987e91192 0xd9c004806d17fa 0x223a01bc1190036) (w 0x16a038c1c9029a 0x240368bfd006e 0x2bb4038801b06ce 0x240368bfd01b6))) (q (q (w 0x5e201bc367003e 0x2ff401b805b81b6 0xd9c00f806d0012 0x2ff406d8070806f) (w 0x1c440a40ab8012 0xdc0368bfd01b6 0x6c1b3801f0012 0x1b40048bfd00b6)) (q (w 0x8200fc01f06ce 0x1f22010c01b040e 0xde08c813f111e 0x81c010812b02ee) (w 0x37a010c1750036 0x5dc37580fb0a2e 0x1dbc09381230c0e 0x1dcc5b084090e6a))))) (q (q (q (q (w 0x5d400d8367040e 0x2d0c2dc88930396 0x6c0108773040e 0xd140d1407186ce) (w 0x1a7c3538257034e 0x224c2b181890386 0x1dcc1b680d916ce 0x212409181270e6a)) (q (w 0xd9c664801b0112 0x1c401085e502ee 0x8600f801102ea 0x11dc038c4790a69) (w 0x6a4150861108aa 0x32c458281ff03c6 0x153c29f81c9111e 0x62436f86d5007e))) (q (q (w 0x9cc06b81110c0e 0x36c09181270256 0x840ba85af02ee 0x6a416e8c808183) (w 0x7fc37082c31a9a 0xc740c480b50646 0x1d1c3e487c5006e 0x4ac093813f110e)) (q (w 0x5d406b80d30232 0x16bc2f2801b06ce 0x7c01080c102ee 0x5c57e85be806f) (w 0x57400c86070b92 0x212413e80fa8033 0x1fac00c877b013e 0x4640938cc902ee)))) (q (q (q (w 0x1dcc2a487350ede 0x4d4424401982ea 0xdc00c8cc90112 0x841b3801b003e) (w 0x86011801982ea 0x2ac57680c50481 0x1b45fe80db06da 0x5e41b38009040e)) (q (w 0x36c00f85e50022 0xd9c036800917fa 0x22fa008c0210032 0x324c43c87f50b3e) (w 0x8e13283110072 0x1b8436a84591315 0xeb41d285630c0e 0x242c25181230256))) (q (q (w 0x232401187ed0986 0x36c2f28aed0156 0xd9c036800917fa 0x7c01080110036) (w 0x16c5fe40118032 0xd9c00fc06d0012 0x15a008c0190022 0x9b40be40198106)) (q (w 0x21c37f402184ea 0x5dc06d80cd1092 0x3384633857f0f22 0xd9c3b281c90f16) (w 0x2122011c01b0f12 0x6c2a380db0032 0x1e3401183670eca 0x264a00cc1770022)))))))) (q (q (q (q (q (q (q (w 0x11143118b1f0a5a 0xb2413486210c3a 0x1e3400d878b0a8e 0x1d940048bfd01b6) (w 0x724008801906ce 0x6c1b387650f12 0xec40be40238022 0x161413a826d07b6)) (q (w 0x72467082c91896 0x1e2c3b287890f0a 0x245fe80db0046 0xd9c3b2878d0032) (w 0x1e0a00cc01b0022 0x36c424808301fe 0x6c1b385470eca 0x95a011c1770022))) (q (q (w 0x8040ea81e50d3e 0xdb4670888f1962 0x17943c587890e72 0x1d9400d80230032) (w 0x8e0bb83670022 0x2b8c2bf8ce11679 0xe0c1ae8a751656 0xb1c13482d91a4e)) (q (w 0x36c13281c90592 0x5ec0048bfd1a0a 0x1e242a380190046 0x441b387650036) (w 0x8742de8d6a8033 0x223c65887830082 0x35c0ba8119027e 0x1d9400d87890e72)))) (q (q (q (w 0x642d7801106ce 0x93c5bc402382ee 0x223c658827b043a 0xb1c14c81790132) (w 0x1ce43c281c90592 0x245fe80db0f12 0x443c680230eca 0x200a01bc01b06ce)) (q (w 0xe0c19c81f70a76 0xb1c13482d91a4e 0xdc13281c90592 0x245fe8d0501b6) (w 0x6c3c4802302f6 0x6400883670eca 0x8740c48d6a8047 0x35c4478cb10082))) (q (q (w 0x1ce40ba803781a6 0x6c00c85af0f12 0x5dc00883670eca 0x246bc8bfc80af) (w 0x1e243c6805700b7 0x1e42041c0110036 0x199c53a86250662 0x2dbc19c835d0b92)) (q (w 0xb1c16c8d270706 0x341406d82650392 0x15c0bd800917fa 0x6401185490106) (w 0xd9c3b2801b0f12 0x10bc03f40118022 0x14d429b84bb10b2 0x6e23380b28033))))) (q (q (q (q (w 0x2ff2011c081094d 0x167c12d40578012 0x44012877c8103 0x34044a887968107) (w 0x26620b80fc810f 0x162401c80810cb9 0x2884057825a8103 0x441b5409f8ab2)) (q (w 0x2ccc0f68a028157 0x1c2a057c54507ba 0x454549888503d6 0x2d62ce84aa8167) (w 0x20e0088aa70105 0x3062e2855709f9 0x1f2061c589195d 0xc2c35a407d8a1a))) (q (q (w 0x3162c48cb91516 0x31206fc5c50965 0x4401e40e39906 0x6e26e801a81d7) (w 0x132058c0b10fd1 0xd34503404d8332 0x16ec29a40ed8b96 0x804124881c81e3)) (q (w 0xde41a5849081e7 0xb7c64c40f586ea 0xd2c1268a1681f3 0xdd41bc82c3058e) (w 0x3f6467819081f7 0x2c52055c2bb0155 0x7c207fc1a5033e 0x10ec07841018022)))) (q (q (q (w 0x3b614f80ec81e3 0x1d9a081c8050965 0xf60558011007a 0x12ec1d184b71091) (w 0x2c74215818b018e 0x443d08d0102ee 0xf6008803d006a 0x34ea000c0110001)) (q (w 0xf4008805b80b6 0x4641f08b12820b 0x278c0bc83fd166e 0x4360088aa70012) (w 0x2cb416b853b1505 0x1c2c02781b8821f 0x256c2ed8af503e6 0x74412281fd1312))) (q (q (w 0x2cdc226810f037e 0x33b412d83f700c6 0x15c182800902f6 0x414055806d18f6) (w 0x17c68b80010a46 0x13e008803d19fa 0x35cc02780c70219 0x13e01e80110a46)) (q (w 0x2b422682f7166d 0x33f400482d7021e 0x1b40708057060a 0x2b60088d170156) (w 0x7cc32b81b71531 0x7f458c895b0ae2 0x1ac05681bf048a 0x1bc676811304b6)))))) (q (q (q (q (q (w 0x13c00580e10176 0x31ec1828cfd02f6 0x148c08280ab00da 0xf40088d170002) (w 0xb5c17c82928017 0x1c0e980e5005e 0x1e055806d02f6 0x150c10386530af9)) (q (w 0x1c1dd800b1652 0x33f4082800918f6 0x345c1828523154e 0x2ac01e806d0022) (w 0x84c0d940078002 0x24841178649117a 0x42c2a280471632 0x2e055806d02f6))) (q (q (w 0x2cdc51e80631ae5 0x1b4615874f0a76 0x2ca45538cfd0156 0x2722023c03d0022) (w 0x24b4586857f01a2 0xbc67e806b0012 0x2a9a027c0111a2e 0x148c59485cb18fe)) (q (w 0x11c027803d0022 0x1ac0058b290b96 0x1c63d803904b6 0x1b468b8cfd060a) (w 0x429181050156 0x4a003c011007a 0x4401a8005004a 0xac08140058156)))) (q (q (q (w 0x2e18284dd079e 0x9c41ff80711239 0x2124516827d086a 0x1fac06381270016) (w 0x1e74003817702ea 0x1df439e87990ece 0x40558011000a 0x32c09381328017)) (q (w 0x1df40bb81750fd6 0x4438087990e7a 0x1600080050016 0x1e7c0a082911091) (w 0x1fac0808119024e 0x1cf40038175025e 0x4405587670f32 0x4e3f581648017))) (q (q (w 0x4002800b0105 0x3240a1400b81d6 0x2c07587670202 0x400380ab0022) (w 0x1f459b4005800a 0x159a005c01100ae 0x14f45b482470bfa 0x2a9c0038b29014a)) (q (w 0x28843cd40258022 0x44dd8a570b12 0x209c005402b800e 0x10bc012802b166e) (w 0x30241d58a2d07c2 0x345c67e8aa71a76 0x4400280570a92 0x2fc035816e8017))))) (q (q (q (q (w 0x2f4c3028589005a 0x33f41828c7b1972 0x1b40bd80111a2e 0x2c2ca80ab000a) (w 0x3042005c001000e 0x9621f82ff09be 0x22c3cd802f00dd 0xfa41238b3718de)) (q (w 0xf840128b29014a 0x15c69d83ab1812 0x10fc0358395154e 0x33f468b83050102) (w 0x2ac036801102f6 0x400280070016 0x3dc46586b4804b 0x33f468b802505f6))) (q (q (w 0x140bd806d0016 0x1c05580110002 0x2002c31b0003 0x85400040078422) (w 0x4641880008017 0x2012c13d0001 0xcdc000402b8272 0xbe002820c805b)) (q (w 0x201ac00504ed 0xccc000403986d2 0x11e19a8000807b 0x2027c3650001) (w 0x273c000406386b6 0x1c64a1800080df 0x26d203ecad30001 0x2d940004081800a)))) (q (q (q (w 0x22e5e880008107 0x32b2052ccab0001 0x1434240ab800a 0x32666e8000815b) (w 0x2065cd410001 0x301c00040d1964a 0x396002870481c3 0x2013c0270001)) (q (w 0x140d6400180a6 0xde002803680a7 0x3ea075c00517c1 0x2d0c3094005800a) (w 0x2560698095012e 0x161c5778c2d00e9 0x1d5c41b407588ca 0x2d2423280750c7e))) (q (q (w 0x2f14306407595de 0x2d1c3f640979686 0x4065cc88aa81f7 0x40e2aa85530cc9) (w 0x1e943b3805d0f39 0x4160ef815c80bb 0x1db438d81210a25 0xfbc3cb410b8eea)) (q (w 0x164646410d8f3e 0x44e5358766821f 0x1d9c26180db0109 0x1e82042c0290f4a) (w 0x31a4606411580b2 0x944120411f8d06 0x7f40278c8d0a36 0x48e01b81748243))))))) (q (q (q (q (q (q (w 0x1640bb879d0ece 0x43e2d7810f0332 0x1e7a091c12302ed 0x1e743d287670656) (w 0x4540278059021e 0x2cc44344059809e 0x47c3ce87a50392 0x4561288cb0821f)) (q (w 0xb1419c82690059 0x4543f682e306e6 0x944036805701b6 0x15c036811f021e) (w 0x13c09080590012 0x1e7439e812280b3 0x3a08ac5af021f 0x47e128804d0442))) (q (q (w 0x3c3b34115822a 0x48639a876f001f 0x1b5401f4115822a 0x5f40ef854b04da) (w 0x5dc04a80d701b6 0x23041ed85850412 0x1cf43cc879f19ca 0x454090811f0f3a)) (q (w 0x9b416d82c2822b 0x1d642d78122823f 0x3cc07c80f48243 0x47c09080b10fde) (w 0x1ddc3f486830f42 0x13c08a87590fb6 0xb202cc0590c82 0x9a444781fd0b1a)))) (q (q (q (w 0x15243ce81c90592 0x1b402b818701b6 0xb241d880208163 0x7241ed8b7f0b0a) (w 0x1e743cc879f19ca 0x1b402b80db030e 0x13c02c85230162 0x2c618983ce8043)) (q (w 0x48a07ac70d0052 0x4562d780f98222 0x143a07ec3cb01f9 0x18941718cb703b6) (w 0x1f4c3f6879d1806 0x3442f281150ea2 0x47e02785490042 0x32dc32680fd0c9d))) (q (q (w 0x10c21640fd85c6 0x4863b786690aca 0x48e1228041005d 0x1a8c01a860f0242) (w 0x24c1248ab70d36 0x16bc0bb8175019e 0xd63b3876f0e6a 0x1d9c3bd8bc51566)) (q (w 0x47e027811f0ee6 0x48613682dd0585 0x62453485510351 0x824100853d1a0e) (w 0x223c07c809501ae 0x72409081770222 0x8240ef8c96824f 0x223c04a80d703ca))))) (q (q (q (q (w 0x7242b481771962 0x1d8407d87f30257 0x115207dc5e5024e 0x1b8437286cf0b7a) (w 0x184423b83cb0b1e 0xafc16088db0c9a 0x49e06b86250382 0x5f417281e50c99)) (q (w 0x49c0908243048a 0x5d404a80d70243 0x1f4c3a8817714d6 0x3ec3f686250fce) (w 0x154432640fb8bca 0x199c207809a825f 0x274072829b14ca 0x72c00b8b7e8137))) (q (q (w 0x5dc0ba80550136 0x1dd404dc2170c1e 0x25c5a1877b178a 0x3ec39a876f0ee6) (w 0x3d204ec021023e 0x3960bb8a6b019a 0x27406881151806 0x4aa07ac5490042)) (q (w 0x179408880f90a7a 0x15743e4411f8c82 0x63403485bd02d6 0xce41a58aab157a) (w 0xc44672837506f2 0x195432c857f05b2 0x45c26e84b31782 0x35c06680290e1a)))) (q (q (q (w 0x29ac0ba8c03018e 0x1f4c3a880e502ee 0x8404e80f5023e 0xe9c00b86aa81cb) (w 0x91c300842f0856 0x5dc0ba8093019e 0x3d639a876f0ece 0x17940688ca7009e)) (q (w 0x4ae0278766822f 0x183c040829b06ea 0x1dbc10d86690c56 0x1cd40e580030d4a) (w 0x91c10f87668007 0x1cd42748ae3009e 0x77c2c940818ede 0x90c00b83c503ca))) (q (q (w 0x20200bcb7f174a 0x25402a80170006 0x19042f2817702ea 0x1dd45a187730e6a) (w 0x2740728773022e 0x1a2a001c0210a92 0xdc40f1821d0f32 0x17940278cb1111e)) (q (w 0xb1c164819b04da 0x15c03680db0392 0x2040278d3a8103 0xe00180218042) (w 0x1dbc3bb804f001d 0x288431c40818e6a 0x13c0c7879c813b 0xb042de803e81cb)))))) (q (q (q (q (q (w 0x5dc535817501a6 0x14fc12286bd038e 0x39455e8ab70d22 0x1d442d78003052e) (w 0xfe027879d0fa6 0x2762c4809d0185 0x2c6404e88410e19 0xc2a4803f03fa)) (q (w 0x8dc017403f80b2 0x30bc3f6402f8082 0x106027879d007e 0x1894020824d01f9) (w 0x1f4c3a880590bca 0xfc3f6804f0f3a 0x33c3b3403f822a 0xa2020c76f009e))) (q (q (w 0x1db44dd809f1812 0x72c33485bd0086 0x1dcc3b787350a92 0x5dc0ba80930246) (w 0x2adc124869b0b5e 0x1040278767157a 0x1cd402c8003052e 0xd2020c03f0ede)) (q (w 0x1045e28297009e 0xd601f87730006 0x80410481c103ad 0xa5c120824302ee) (w 0x41a01fc7d30ea2 0x47426e872b031a 0x33418e80290e1a 0x5dc5358175018e)))) (q (q (q (w 0x13c3ce8ab70ea2 0xc14b80fb007e 0x1f9c3e9875100b2 0x47c07d403f806a) (w 0xfe01f803500b2 0x82410080950cd1 0x106120824302ee 0x5c3b382490cd1)) (q (w 0x179414b8641009e 0x26a00bc76f0e6a 0x5c3bd8097178a 0x5d4020809500aa) (w 0x1dbc39a829702ee 0xfc3ba8b430ee6 0x840018059006a 0x5e31280fc8007))) (q (q (w 0x1dda010c0b70005 0x3e39a876f001e 0x262201ac7ab0485 0xfe57a800b8016) (w 0xfcc052873f0a06 0x137441180770036 0x3340ba87010232 0x1060278177018e)) (q (w 0x10402aca6b0051 0x16602780868083 0xfc03740418082 0x1dc36d83f3014a) (w 0x28c38884dd1046 0x31c066803504a2 0x14fc531403f82ee 0x1be2de86dd157a))))) (q (q (q (q (w 0x5d412887db0f9a 0x5dc06b804d006a 0x1045358029007e 0xd4201fc5af0abe) (w 0xe541f986630172 0x13c3d0870100ee 0x31c06681750232 0x8401f805502ee)) (q (w 0x5c3fb404180b2 0x944126804d0fb6 0xfc020804d831e 0x37a01fc0210abe) (w 0x31c06d802909ba 0x10642081770e02 0xd412388770305 0x10402a8177018e))) (q (q (w 0x8740174041809e 0x35c0938243048a 0x5d40bb809301b6 0x157c02787a50e7a) (w 0xfc02085e50b5e 0xb04309402f8042 0x14ec0fe8445048a 0x1664dd8c6111ae)) (q (w 0x12ec44c88db0e29 0x31c02c806100ee 0x1f8c03787d080b3 0x1894097801680df) (w 0x934037801785c6 0xd4088811900b2 0x5dc06680d702ea 0x1542f285af0abe)))) (q (q (q (w 0xfc010802f0082 0x32450580c4805f 0x12dc1d1837e807f 0x1063d0870109ba) (w 0x2b455b82db11c9 0x10b41f683e9063a 0x1c4426e84b70746 0xd412887db0fde)) (q (w 0x33406980c70222 0x13c020405981ae 0x29ac014817500b2 0xbc0bb80c7019a) (w 0x2ec10c80008083 0x6340b4816b017e 0xce4283814906a2 0x1e8438083931396))) (q (q (w 0x13c08c87a50f3e 0x5dc066855f009a 0xbc010804102ea 0x1e6431281208003) (w 0x34c08887a50f3e 0x1574673404181ae 0x239419c8733031a 0x5f4122404d86ea)) (q (w 0x1be16d82bf00b3 0x16f43e8804d00ed 0x1bc1ba834b157a 0x4443f987e30e2a) (w 0x35c06680d3018e 0xd412681750232 0xd4126801702ee 0x5e08881770abe))))))))) (q (q (q (q (q (q (q (w 0x328c1f48c9f0a69 0x13c02040358fa2 0x7a42f2855f002e 0xa4374817702ea) (w 0x84000854314d6 0x35c2de4001805e 0x25d449740178352 0x113454784bb144e)) (q (w 0x175c0058736805f 0x12cc4ec806108ce 0x32a4060400b83ce 0x30f405440418792) (w 0x1dec5e288591566 0x31c123800b0082 0x79c2af8177031e 0x2e09585e50e6a))) (q (q (w 0x1c6c3bd80c901c5 0xa7456c811b0dfa 0x1db42f285af0ede 0x2002005c0810016) (w 0x4ac020c18f1566 0x1dec3b7873502ba 0x2c040854303d2 0x2712000c0010042)) (q (w 0x5dc58e842b018e 0xe4000400b8872 0x86559807a8003 0x13640f80ed1825) (w 0x93410288cf06e9 0x162009c0130492 0x93455b8695039a 0xfa42868c9e80b3)))) (q (q (q (w 0x1e92030c7971636 0x2440564077975a 0xf8402183ad1626 0x51c21c83fd0856) (w 0x1cf402b800919fa 0x1ee0bc811909da 0x206000805701b6 0x183423f835312e1)) (q (w 0x6240ef86dd0a7e 0x49409484a7075a 0x1e5c0bc844d151e 0x36c39e87990102) (w 0x61c2d7800100ae 0x4036804f0a46 0x1ec3d040818abe 0x15c03680db009e))) (q (q (w 0x24042407b8002 0x13c0868056810b 0x61c03d80010102 0xfc2a1407b8002) (w 0x16541e48cfd1a2e 0x24ca01fc0010012 0x1b8c28384630862 0x1114224858f0a02)) (q (w 0x2c7c03b83c505ca 0x1e94261890b11b6 0x1e640bc8119007e 0x157c000805701b6) (w 0x15a01fc04f0bca 0x36c59b8085005e 0x1b403d803f00ae 0x40c3804f0002))))) (q (q (q (q (w 0x46400f8000805f 0x601c802f0006 0xe00380630059 0x3ba003c3ab0045) (w 0x742a2804b01c2 0x1c044208766803f 0x400f89048047 0x166c403401f9a2e)) (q (w 0xb605a826b1822 0xbe00081a1004d 0x1bf2011cd170045 0x1c32009c76f0026) (w 0x30d201fc0cd01f2 0xfc37e8089053a 0xfe2d781770002 0x18c4096804718c1))) (q (q (w 0x345c01f407788ca 0x7e68b8905003e 0xfe1bc82490009 0x1c5200fc039003d) (w 0x35c0948709020a 0x18c40098c35019a 0x46404980c70222 0x9c2f3817502ee)) (q (w 0x63c123800104a2 0x345c48280231a2e 0x93403780048027 0x1be4387818f0492) (w 0x33406b8c010e12 0x16000817701a6 0x1bf4044829d0ed9 0x345c00f8001000a)))) (q (q (q (w 0x345c48280130046 0xdc0c240058072 0x7e16f806e8027 0x1f8c3b08c05007d) (w 0x13c00240238002 0xde3f58158800b 0x3a423288d70e95 0x104c4b6406f8002)) (q (w 0x13745f280310d26 0x42a280bd000a 0x151401c80bd005a 0x22c008402d8002) (w 0x1514232837d003a 0xf43ad40318002 0x2164583403d91a2 0x5dc06d87670e36))) (q (q (w 0x96a03dc0310052 0x151401e89bb00ce 0x63405940678002 0xfcc12d89d31542) (w 0x1534015820b07f2 0xf403380af00f6 0x1514016803100f2 0xc600280010072)) (q (w 0x1374013884d17c9 0x3c02a8001000a 0x6c04581aa801f 0x400285b708ca) (w 0x20601c805500f7 0x11c46b844519f1 0x1425d858918c2 0x11e01c807b0052)))))) (q (q (q (q (q (w 0x21600086330131 0x324c350875f09d1 0x40028c33010a 0x11c04087730756) (w 0xe4007807b0052 0x215c013400f8062 0x11e02a800108ca 0x1dcc5cc8a2d0051)) (q (w 0xc400080470112 0x39c26b807680f7 0x6bc04587af167e 0x1de002800108ca) (w 0xc4007807b00aa 0x1dcc1d5813a8103 0x1dc014808110b2 0x3c01884ed0002))) (q (q (w 0x32a007c03900f6 0x2c013403187f2 0x15408040278002 0x5da03bc00f004e) (w 0x1ee01480138026 0x1fb43b080130fa1 0x1de01c80768027 0x1d9a019c0010065)) (q (w 0x3e43e44081821e 0x2dc001872a810b 0x16bc07c8ad91806 0x31c2598617010a) (w 0x13740588c3302ee 0x1dc0198001000a 0xe02a85af001e 0x30cc38d80c9194d)))) (q (q (q (w 0x23fc25d817f01ea 0x4001876d0ee6 0xcc04085e5000a 0xe2d7800f00ee) (w 0x1e743cb811300f5 0x2cca03dc73d0ece 0x34134859902ae 0x1ebc25786370c42)) (q (w 0x7407080c703de 0x42a280d10096 0x36001807700aa 0x191c321824d0db1) (w 0x42447f818f0fd6 0x1d9c3b6877b12a2 0x16bc00687350ede 0xc03b85e5001e))) (q (q (w 0x76020815c801b 0x3aa020c7d30ea2 0x1ff441a85510336 0x934020804b8392) (w 0x30bc1ba80d30492 0x16bc00982e302ee 0x743bd40138002 0x15200ec7350ede)) (q (w 0x16bc040801d0026 0xe4001800d001e 0x15c68080648007 0x3659b87990e7a) (w 0xc0368523005a 0x3c3e08032801f 0x3e00180090002 0x2342a68aa10165))))) (q (q (q (q (w 0x140158031007a 0x405780790a8a 0x240bd8523001a 0xc007806d19fa) (w 0x10d41d681508013 0x1e5448584a30862 0x1e6439e80db01ba 0x3659b80570986)) (q (w 0x3c62b800900ce 0x16c004c00300da 0x30cc593400f8006 0x4e0028001122e) (w 0x32400984bb011d 0x36c67e800f0a46 0x24001806d00ae 0xc02e8056801f))) (q (q (w 0xc0c38009001e 0x9407f40038072 0x142db801b00de 0x18c401440098002) (w 0x5dc007c0c701b6 0x2402a40138056 0x104c2944009808e 0xdf4008814f00e2)) (q (w 0x142db84650036 0x151c02a8001017a 0xc00080130012 0x1ddc128804c8013) (w 0x157c3ba87350c82 0x14741a789628023 0x3dc1318bbc8027 0x29c0f48315031a)))) (q (q (q (w 0x6e00280010b2a 0x1d9c00880130e36 0x1dcc02981748023 0x1d9c04480290022) (w 0x400487350ede 0x9c02a40098006 0x255c350807e8027 0x154000800509ba)) (q (w 0x31c03040138026 0xfa012c07b02ee 0x1d1c3e58887003e 0x12cc22281031306) (w 0x5dc06380d301ae 0x2d0400284dd0002 0x2ac022888e803f 0x14340ba842d0f92))) (q (q (w 0x2adc021831c804f 0x5d40c7842d0222 0xe8c0138103156a 0x31c06980d7096e) (w 0x51c00284dd02ee 0x4c0018025003e 0x42009c0550012 0x160c07840118006)) (q (w 0x94428685cb0be2 0x1dbc32080010eee 0x31c200fc7730eda 0x42c08c806900c6) (w 0x2c40c284e90506 0x403e876d000a 0x940508028804b 0x151c00f87730eda))))))) (q (q (q (q (q (w 0x4c3b380110eea 0xa2004c0030012 0x152005c00b002a 0x2c3d04011805e) (w 0x21a005c0110f4a 0x2492005c00b0022 0x1d9c3bd87771732 0x5da005c0090016)) (q (w 0x463cc873d006e 0x40bb80b7001d 0x2acc02c80ce801f 0xa401d80d901aa) (w 0x1d9c3ba877b0112 0x400787350ede 0x3e2af80090006 0x463d280110f2d))) (q (q (w 0x33c2009c0350fe5 0x193426385551172 0x30f4559888b0ca2 0x93412482e30fd6) (w 0x31c0098111185e 0x157c004801102ee 0xc007800b0bca 0xe84411401380aa)) (q (w 0x17c03580bb0e6e 0x4640c6816b02d2 0x4141800502ea 0xce41a7871b0032) (w 0x1dec3b6850d13ca 0x2c00780130ece 0x19c2002c0090002 0x111455e84a10752)))) (q (q (q (w 0x1c6c5598083019e 0x216429a89030a0e 0x1dbc3b3877b0ee6 0x1d40148a6b0e6a) (w 0x1400185470002 0x24008400b8012 0xb7c00b400f8016 0x5dc0798185156a)) (q (w 0x1fcc3e88ca30046 0xa43f187ed0ec2 0x84028401194d6 0x4e3e987510f92) (w 0x35c00980010095 0x924126817701a6 0xa40088c2f196e 0xc005800f14d6))) (q (q (w 0x1d9a002c009000a 0xe40048005003a 0x28540f28cfe800b 0x23e43d483fd0856) (w 0x148c2e580571a02 0x33f43208b290036 0x34ea004c003000a 0x1b406d8009000e)) (q (w 0x140c3800500ae 0xffc316898a800f 0x34fc1008c3f0dce 0x23dc29d85b911d2) (w 0x26000855f00e6 0x34ec31081c90091 0x24cc1df80090a8e 0x141c28f855d07c2))))) (q (w 0x2c7c22280830a0a 0x2ca439e87990986 0xc06d800718ae 0x33f4015805700da) (w 0x140c380050002 0x1b40038c57001a 0xe40028187000a 0x9e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h15 h23 h39 h48 h55 h59 h61 h62 h72 h79 h95 h97 h103 h112 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u23 (R u15 Z320 15) 23) 39)
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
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
  have good : Claims4 f s2568800 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u23 Z1027 23),(R (R Z1904 u97 97) u103 103),(R (R Z2910 u119 119) u128 128)⟩,⟨(R u72 Z395 72),Z1267,(R u98 Z2145 98),Z3417⟩,⟨Z600,Z1428,(R (R Z2325 u111 111) u125 125),Z3925⟩,⟨(R u48 (R u15 Z781 15) 48),(R u95 Z1640 95),Z2652,Z4054⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1083 18),(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z437 65),(R u18 Z1303 18),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3547⟩,⟨(R u15 Z622 15),Z1455,Z2364,Z3947⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2691,Z4075⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55) u151 151),(R u72 Z2056 72),Z3071⟩,⟨Z498,Z1355,(R u48 Z2228 48),Z3641⟩,⟨(R Z667 u79 79),(R u62 Z1504 62),Z2512,Z3991⟩,⟨(R u23 Z922 23),(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),Z4121⟩⟩,⟨⟨(R u72 Z276 72),Z1226,Z2096,(R u62 Z3196 62)⟩,⟨Z541,Z1400,Z2269,Z3793⟩,⟨Z716,(R Z1548 u126 126),Z2597,Z4013⟩,⟨(R u18 Z974 18),Z1852,(R Z2804 u126 126),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u23 Z1039 23),(R u34 Z1911 34),Z2922⟩,⟨(R u72 Z402 72),Z1277,(R u98 Z2154 98),Z3488⟩,⟨Z606,Z1433,(R u48 Z2330 48),Z3932⟩,⟨(R u48 Z793 48),(R u34 (R u1 Z1668 1) 34),Z2656,Z4059⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1094 18),(R (R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55) u167 167),Z2969⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),Z2198,Z3561⟩,⟨(R u15 Z633 15),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2381 u112 112) u126 126),Z3954⟩,⟨(R u18 (R Z900 u2 2) 18),Z1754,Z2696,Z4083⟩⟩,⟨⟨(R u65 Z225 65),(R u23 Z1184 23),Z2067,Z3091⟩,⟨(R u15 Z513 15),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 Z2236 48),Z3665⟩,⟨Z681,Z1512,(R Z2538 u97 97),Z3998⟩,⟨(R u23 Z935 23),(R u34 Z1811 34),Z2753,Z4127⟩⟩,⟨⟨(R u72 Z287 72),Z1235,Z2106,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨Z548,Z1406,(R Z2274 u112 112),Z3813⟩,⟨Z720,(R u127 (R u95 Z1592 95) 127),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4036⟩,⟨(R u82 Z997 82),(R u39 Z1866 39),Z2872,Z4154⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1058,(R u98 Z1932 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z406,Z1285,(R u98 Z2161 98),Z3495⟩,⟨Z613,Z1439,(R u62 Z2337 62),Z3936⟩,⟨(R u72 Z817 72),(R u34 Z1726 34),Z2671,Z4063⟩⟩,⟨⟨(R u72 Z174 72),(R u82 Z1113 82),(R u48 (R u39 Z2013 39) 48),Z2989⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),(R (R Z2217 u111 111) u123 123),Z3587⟩,⟨Z650,(R u95 Z1484 95),(R u48 Z2453 48),Z3958⟩,⟨(R u82 Z906 82),Z1766,Z2707,Z4095⟩⟩,⟨⟨(R u65 Z232 65),(R u23 Z1191 23),Z2080,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z522,(R u95 Z1379 95),Z2243,Z3703⟩,⟨Z703,Z1521,(R u34 (R u18 Z2557 18) 34),Z4005⟩,⟨Z952,(R u98 Z1828 98),(R u62 Z2767 62),Z4131⟩⟩,⟨⟨(R u72 Z380 72),Z1247,(R Z2114 u97 97),Z3319⟩,⟨(R Z560 u79 79),Z1413,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3854⟩,⟨(R u15 Z725 15),Z1623,Z2624,Z4043⟩,⟨(R u82 Z1007 82),Z1877,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1072 u87 87),(R u98 Z1942 98),Z2958⟩,⟨(R u1 Z423 1),(R u18 Z1290 18),Z2172,Z3505⟩,⟨Z618,Z1444,(R u62 (R u48 Z2343 48) 62),Z3942⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),Z2680,Z4071⟩⟩,⟨⟨(R u72 Z186 72),(R u82 Z1121 82),(R u48 (R u39 Z2019 39) 48),Z3007⟩,⟨(R Z483 u2 2),Z1337,(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨Z654,Z1500,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3985⟩,⟨(R u82 Z912 82),Z1792,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4117⟩⟩,⟨⟨(R u65 Z239 65),(R u72 Z1222 72),Z2089,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u15 Z530 15),Z1394,Z2257,Z3756⟩,⟨Z707,Z1532,(R u98 (R u82 Z2583 82) 98),Z4009⟩,⟨(R Z969 u87 87),(R u98 Z1839 98),Z2783,Z4144⟩⟩,⟨⟨(R u72 Z389 72),Z1259,(R u34 Z2122 34),Z3325⟩,⟨Z594,Z1423,Z2309,Z3920⟩,⟨(R (R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47) u143 143),(R (R (R Z1631 u31 31) u64 64) u160 160),(R Z2644 u123 123),Z4047⟩,⟨(R u82 Z1012 82),Z1898,(R (R Z2906 u119 119) u128 128),Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1032,Z1905,(R Z2911 u128 128)⟩,⟨(R u72 Z399 72),Z1268,(R u98 Z2148 98),Z3424⟩,⟨Z601,Z1429,(R (R Z2326 u111 111) u125 125),Z3926⟩,⟨(R u15 Z783 15),(R Z1658 u128 128),Z2653,Z4055⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1087 18),Z1955,Z2965⟩,⟨(R u65 Z440 65),(R u18 Z1306 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3553⟩,⟨(R u15 Z630 15),Z1464,(R (R Z2376 u112 112) u126 126),Z3950⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,Z2692,Z4076⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55) u151 151),(R (R Z2058 u103 103) u112 112),Z3085⟩,⟨(R Z509 u66 66),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u48 Z2229 48),Z3644⟩,⟨(R Z668 u79 79),(R u62 Z1507 62),Z2513,Z3995⟩,⟨(R u23 Z924 23),(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),Z4122⟩⟩,⟨⟨Z281,(R u72 Z1227 72),Z2097,(R u62 Z3197 62)⟩,⟨Z542,Z1401,(R Z2270 u112 112),Z3794⟩,⟨Z717,(R Z1551 u126 126),Z2598,Z4014⟩,⟨(R u18 Z981 18),(R u39 Z1854 39),(R Z2805 u126 126),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1043,(R u34 Z1916 34),Z2932⟩,⟨(R u72 Z403 72),Z1280,(R u98 Z2157 98),Z3489⟩,⟨Z607,Z1436,(R u48 Z2331 48),Z3933⟩,⟨(R u48 Z796 48),(R u34 (R u1 Z1669 1) 34),Z2664,Z4060⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1103 82),(R (R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55) u167 167),(R u62 Z2972 62)⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2200,Z3581⟩,⟨(R u15 Z634 15),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u48 Z2446 48),Z3955⟩,⟨(R u82 Z901 82),(R u39 Z1763 39),Z2697,Z4088⟩⟩,⟨⟨(R u65 Z226 65),(R u23 Z1186 23),Z2070,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z517 15),(R u95 Z1368 95),(R u48 Z2240 48),Z3668⟩,⟨(R Z694 u142 142),(R u62 Z1513 62),(R Z2539 u97 97),Z4002⟩,⟨(R u23 Z936 23),(R u34 Z1813 34),(R u62 Z2755 62),Z4128⟩⟩,⟨⟨(R u72 Z288 72),Z1236,Z2109,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨Z554,Z1407,(R Z2275 u112 112),Z3816⟩,⟨Z721,(R u95 (R (R Z1600 u79 79) u87 87) 95),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4039⟩,⟨(R u82 Z998 82),(R u39 Z1867 39),Z2875,Z4155⟩⟩⟩,⟨⟨⟨Z88,Z1059,(R u98 Z1936 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z417 1),Z1286,(R u98 Z2163 98),Z3496⟩,⟨Z614,Z1440,(R u62 Z2339 62),Z3937⟩,⟨(R u72 Z820 72),(R u34 (R Z1729 u2 2) 34),Z2673,Z4065⟩⟩,⟨⟨Z175,(R u82 Z1115 82),(R u39 Z2014 39),Z2994⟩,⟨Z455,(R u82 Z1331 82),(R (R Z2219 u111 111) u123 123),Z3601⟩,⟨Z651,(R u95 Z1485 95),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3959⟩,⟨(R u82 Z907 82),Z1770,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4097⟩⟩,⟨⟨(R u65 Z233 65),Z1197,Z2083,Z3111⟩,⟨(R u15 Z524 15),Z1381,Z2247,Z3704⟩,⟨Z704,Z1527,(R u34 (R u18 Z2560 18) 34),Z4006⟩,⟨Z963,(R u98 Z1829 98),(R u62 Z2768 62),Z4141⟩⟩,⟨⟨(R u72 Z382 72),Z1248,(R Z2115 u97 97),Z3321⟩,⟨(R Z564 u79 79),Z1415,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3866⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2630,Z4044⟩,⟨(R u82 Z1008 82),Z1886,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1076,(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z424 1),(R u18 Z1293 18),Z2174,Z3517⟩,⟨(R u15 Z619 15),Z1447,(R u48 Z2344 48),Z3944⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),Z2681,Z4072⟩⟩,⟨⟨Z187,Z1126,(R u48 Z2025 48),(R Z3012 u126 126)⟩,⟨Z486,Z1341,Z2223,Z3633⟩,⟨Z663,Z1501,Z2488,Z3986⟩,⟨(R u82 Z914 82),(R (R Z1794 u97 97) u103 103),Z2732,Z4118⟩⟩,⟨⟨Z244,Z1223,Z2091,(R Z3121 u123 123)⟩,⟨(R u15 Z531 15),Z1395,Z2258,Z3765⟩,⟨Z711,Z1534,(R u98 (R u82 Z2586 82) 98),Z4010⟩,⟨Z970,(R u98 Z1840 98),Z2789,Z4145⟩⟩,⟨⟨(R u72 Z391 72),Z1260,(R u34 Z2125 34),Z3327⟩,⟨Z595,Z1424,Z2320,Z3921⟩,⟨Z777,(R u95 Z1633 95),(R (R Z2645 u119 119) u123 123),Z4048⟩,⟨Z1021,(R (R Z1899 u97 97) u103 103),(R (R Z2907 u119 119) u128 128),Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u23 Z1037 23),(R u34 Z1906 34),Z2912⟩,⟨(R u72 Z400 72),Z1271,(R u98 Z2151 98),Z3445⟩,⟨Z604,Z1430,(R (R Z2328 u111 111) u125 125),Z3929⟩,⟨(R u48 (R u15 Z784 15) 48),(R u34 (R u1 Z1663 1) 34),Z2654,Z4057⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1088 18),(R u39 Z1959 39),(R u62 Z2966 62)⟩,⟨(R u65 Z441 65),(R u82 Z1316 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3559⟩,⟨(R u15 Z631 15),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2378 u112 112) u126 126),Z3951⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1751 39),Z2693,Z4077⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R (R u23 (R Z1155 u7 7) 23) u31 31) u55 55) u151 151),Z2064,Z3086⟩,⟨(R Z510 u66 66),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u48 Z2230 48),Z3651⟩,⟨(R Z670 u79 79),(R u62 Z1509 62),Z2525,Z3996⟩,⟨Z926,(R u34 Z1802 34),(R Z2751 u125 125),Z4125⟩⟩,⟨⟨Z282,(R u72 Z1228 72),Z2102,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨Z546,Z1403,(R Z2271 u112 112),Z3799⟩,⟨Z718,(R u127 (R u95 Z1583 95) 127),Z2610,Z4034⟩,⟨(R u18 Z983 18),(R u39 Z1855 39),Z2859,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1048,(R u34 Z1917 34),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u72 Z404 72),Z1282,(R u98 Z2158 98),Z3491⟩,⟨Z611,Z1437,(R u62 (R u48 Z2332 48) 62),Z3934⟩,⟨(R u72 Z814 72),(R u34 Z1719 34),Z2665,Z4061⟩⟩,⟨⟨Z139,(R u82 Z1107 82),(R (R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55) u167 167),(R u62 Z2977 62)⟩,⟨(R u65 Z449 65),(R u82 Z1325 82),Z2205,Z3582⟩,⟨Z637,(R u95 Z1474 95),(R u48 Z2448 48),Z3956⟩,⟨(R u82 Z902 82),(R u39 Z1764 39),Z2699,Z4091⟩⟩,⟨⟨(R u65 Z227 65),(R u23 Z1187 23),Z2076,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z518 15),Z1370,(R u48 Z2241 48),Z3670⟩,⟨(R Z697 u142 142),(R u62 Z1515 62),Z2541,Z4003⟩,⟨Z941,(R u98 Z1826 98),(R u62 Z2761 62),Z4129⟩⟩,⟨⟨Z293,Z1239,(R Z2111 u97 97),Z3317⟩,⟨Z558,Z1411,Z2276,Z3823⟩,⟨Z722,Z1606,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4040⟩,⟨(R u82 Z999 82),(R u39 Z1868 39),Z2878,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1069,(R u98 Z1937 98),Z2946⟩,⟨(R u1 Z420 1),Z1287,Z2166,Z3498⟩,⟨Z616,Z1441,(R u62 (R u48 Z2341 48) 62),Z3938⟩,⟨Z830,(R u98 Z1735 98),Z2678,Z4068⟩⟩,⟨⟨(R u72 Z184 72),(R u82 Z1119 82),(R u48 (R u39 Z2016 39) 48),Z2995⟩,⟨Z459,(R u82 Z1332 82),(R Z2220 u123 123),Z3604⟩,⟨Z652,(R u95 Z1487 95),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3983⟩,⟨(R u82 Z909 82),Z1780,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4114⟩⟩,⟨⟨(R u65 Z237 65),Z1200,Z2086,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z525 15),(R u95 Z1384 95),Z2252,Z3706⟩,⟨Z705,Z1528,(R u34 (R u18 Z2561 18) 34),Z4007⟩,⟨(R Z964 u87 87),(R u98 Z1836 98),Z2776,Z4142⟩⟩,⟨⟨(R u72 Z383 72),Z1251,Z2117,Z3323⟩,⟨Z565,Z1418,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3868⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47) u143 143),(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R Z2641 u119 119) u123 123),Z4045⟩,⟨(R u82 Z1009 82),Z1887,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1077 18),(R u98 Z1944 98),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z426 1),(R u18 Z1297 18),Z2179,Z3524⟩,⟨(R u15 Z620 15),Z1452,(R u62 (R u48 Z2345 48) 62),Z3945⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),Z2682,Z4073⟩⟩,⟨⟨(R Z191 u66 66),(R u23 Z1130 23),(R u48 Z2028 48),(R Z3016 u126 126)⟩,⟨Z489,Z1344,(R u48 Z2224 48),Z3637⟩,⟨Z664,Z1502,Z2499,Z3987⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1795 u97 97) u103 103),Z2745,Z4119⟩⟩,⟨⟨(R (R Z270 u2 2) u8 8),(R u72 Z1224 72),Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨Z532,Z1398,Z2259,Z3773⟩,⟨Z714,Z1538,(R u98 (R u82 Z2587 82) 98),Z4011⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),Z2795,Z4146⟩⟩,⟨⟨(R u72 Z392 72),Z1264,(R u34 Z2128 34),Z3328⟩,⟨Z597,Z1426,(R (R Z2323 u111 111) u125 125),Z3923⟩,⟨(R u15 Z778 15),(R u95 Z1634 95),(R (R Z2646 u119 119) u123 123),Z4050⟩,⟨Z1023,(R (R Z1900 u97 97) u103 103),(R Z2908 u119 119),Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u23 Z1038 23),(R u34 Z1910 34),Z2921⟩,⟨(R u72 Z401 72),Z1274,(R u98 Z2152 98),Z3449⟩,⟨Z605,Z1432,Z2329,Z3930⟩,⟨(R u48 (R u15 Z787 15) 48),(R u34 (R u1 Z1666 1) 34),Z2655,Z4058⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1089 18),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2968⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3560⟩,⟨(R u15 Z632 15),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2379 u112 112) u126 126),Z3953⟩,⟨(R u18 Z894 18),(R u39 Z1752 39),Z2694,Z4081⟩⟩,⟨⟨(R u65 Z221 65),Z1182,Z2065,Z3087⟩,⟨Z512,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u48 Z2235 48),Z3661⟩,⟨Z671,(R u62 Z1510 62),(R Z2537 u97 97),Z3997⟩,⟨(R u23 Z934 23),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z4126⟩⟩,⟨⟨Z283,(R Z1230 u87 87),Z2103,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨Z547,Z1404,(R Z2272 u112 112),Z3800⟩,⟨Z719,(R u127 (R u95 Z1586 95) 127),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4035⟩,⟨(R u18 Z985 18),Z1860,Z2871,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1057,(R u34 Z1922 34),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u72 Z405 72),Z1283,(R u98 Z2160 98),Z3493⟩,⟨Z612,Z1438,(R u62 Z2335 62),Z3935⟩,⟨Z815,(R u34 Z1723 34),Z2670,Z4062⟩⟩,⟨⟨(R u72 Z172 72),(R u82 Z1109 82),Z2011,(R u62 Z2978 62)⟩,⟨(R u65 Z450 65),(R u82 Z1328 82),Z2211,Z3586⟩,⟨Z643,(R u95 Z1475 95),(R u48 Z2450 48),Z3957⟩,⟨(R u82 Z903 82),(R u39 Z1765 39),Z2700,Z4093⟩⟩,⟨⟨(R u65 Z231 65),(R u23 Z1189 23),Z2077,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z519 15),(R u95 Z1372 95),(R u48 Z2242 48),Z3697⟩,⟨Z702,(R u62 Z1516 62),(R u34 (R u18 Z2551 18) 34),Z4004⟩,⟨Z951,(R u98 Z1827 98),(R u62 Z2762 62),Z4130⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z1242,(R Z2112 u97 97),Z3318⟩,⟨(R Z559 u79 79),Z1412,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3848⟩,⟨Z723,Z1617,Z2623,Z4042⟩,⟨(R u82 Z1000 82),Z1872,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1070 u87 87),(R u98 Z1938 98),Z2948⟩,⟨(R u1 Z421 1),Z1288,Z2170,Z3500⟩,⟨Z617,Z1442,(R u48 Z2342 48),Z3941⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),Z2679,Z4069⟩⟩,⟨⟨(R u72 Z185 72),(R u82 Z1120 82),(R u39 Z2017 39),Z3001⟩,⟨Z478,(R u82 Z1334 82),(R (R Z2221 u111 111) u123 123),Z3613⟩,⟨Z653,(R Z1498 u125 125),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3984⟩,⟨(R u82 Z910 82),Z1781,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4116⟩⟩,⟨⟨(R u65 Z238 65),(R Z1208 u8 8),Z2088,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u15 Z529 15),(R Z1391 u123 123),Z2253,Z3726⟩,⟨Z706,Z1529,(R u98 (R u82 Z2577 82) 98),Z4008⟩,⟨(R Z966 u87 87),(R u98 Z1837 98),Z2782,Z4143⟩⟩,⟨⟨(R u72 Z385 72),Z1256,(R u34 Z2119 34),Z3324⟩,⟨Z593,Z1420,Z2307,Z3918⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47) u143 143),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z2642 u119 119) u123 123),Z4046⟩,⟨(R u82 Z1011 82),Z1888,Z2898,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1081 18),(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),Z2185,Z3545⟩,⟨(R u15 Z621 15),Z1453,Z2362,Z3946⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),Z2690,Z4074⟩⟩,⟨⟨Z194,(R (R (R (R u23 Z1151 23) u31 31) u55 55) u151 151),(R u72 Z2053 72),(R Z3017 u126 126)⟩,⟨Z497,Z1349,Z2226,Z3639⟩,⟨(R Z665 u79 79),Z1503,Z2511,Z3988⟩,⟨Z917,Z1799,(R (R Z2747 u119 119) u125 125),Z4120⟩⟩,⟨⟨(R u72 Z275 72),(R u72 Z1225 72),Z2094,(R u62 Z3194 62)⟩,⟨Z536,Z1399,Z2265,Z3774⟩,⟨Z715,Z1540,Z2594,Z4012⟩,⟨(R u18 Z972 18),Z1850,(R Z2801 u126 126),Z4147⟩⟩,⟨⟨(R u72 Z394 72),Z1265,(R u34 Z2131 34),Z3372⟩,⟨Z599,Z1427,(R Z2324 u111 111),Z3924⟩,⟨(R u15 Z780 15),(R u95 Z1637 95),Z2647,Z4051⟩,⟨(R u23 Z1025 23),(R (R Z1901 u97 97) u103 103),(R (R Z2909 u119 119) u128 128),(R u23 Z1025 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
