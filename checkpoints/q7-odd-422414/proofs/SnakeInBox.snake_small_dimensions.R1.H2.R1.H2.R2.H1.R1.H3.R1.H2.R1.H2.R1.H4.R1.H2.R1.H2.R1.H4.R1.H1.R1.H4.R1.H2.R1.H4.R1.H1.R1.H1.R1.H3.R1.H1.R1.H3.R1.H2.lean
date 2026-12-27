import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136355146301546) (lf 90119) (lf 90119)) (lf 12684992653) (lf 114363102478534) (lf 8658067577)) (node (lf 113811198697611) (lf 133603213631667) (lf 120960977617098) (lf 3473723)) (node (lf 10268876937) (lf 1531963) (lf 66528037642313) (lf 3309933)) (node (lf 56628540203047) (lf 11806492703664302850080) (lf 1990771) (lf 119857237147676))) (node (node (lf 10134610055) (lf 792729753094504590) (lf 132505178595473) (lf 3293443)) (node (lf 7674566190327676371080) (lf 12148170901) (lf 14832853149) (lf 3342661)) (node (lf 120409073885339) (lf 846779546229620890) (lf 1630362445917470762) (lf 3309941)) (node (lf 3288670247) (lf 12027736546106405347334) (lf 2007157) (lf 1966192))) (node (node (lf 5033385995) (lf 132503030849709) (lf 133605092909203) (lf 3293473)) (node (lf 12013756563) (lf 12416639155) (lf 1585337443753263136) (lf 3490135)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 68727060930605) (lf 3408255)) (node (lf 1400875) (lf 1486237360290619402) (lf 136355885498548) (lf 126456320278586))) (node (node (lf 95118293082253) (lf 8855301943827497287824) (lf 14430036119) (lf 3457327)) (node (lf 118207768879251) (lf 66524816023577) (lf 1612345298024710182) (lf 3309923)) (node (lf 106113677893785) (lf 9298010295745849426076) (lf 62129722695761) (lf 85772107743256)) (node (lf 837765199746654346) (lf 1941707) (lf 68726792364093) (lf 126457662455886)))) (node (node (node (node (lf 1204359) (lf 138554572243056) (lf 1204359) (lf 1204359)) (lf 26941189349415) (lf 113813011087502) (lf 8658034801)) (node (lf 927837190414786694) (lf 1089971177462849682) (lf 120410617757850) (lf 3350935)) (node (lf 1269787) (lf 32439015923739) (lf 13282196226605859799080) (lf 3408241)) (node (lf 127005338443943) (lf 12953526449) (lf 1666395641519816754) (lf 133051376877596))) (node (node (lf 13356032135) (lf 35737416622121) (lf 50033618231379) (lf 3482023)) (node (lf 7674638256168252833928) (lf 16443220149) (lf 778331) (lf 3244363)) (node (lf 981886983818403986) (lf 35738222026781) (lf 130307900137643) (lf 3424633)) (node (lf 7046832169) (lf 127008023044231) (lf 68727329415253) (lf 105564793733166))) (node (node (lf 13624254603) (lf 132504104607919) (lf 133055538421906) (lf 3260709)) (node (lf 86321931657363) (lf 35737953558581) (lf 194621209362531) (lf 3440987)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 139104396091627) (lf 3539327)) (node (lf 32438747488267) (lf 15772278987) (lf 66528306077753) (lf 136351925076026))) (node (node (lf 1171471) (lf 63225878454323) (lf 1753240) (lf 3309873)) (node (lf 118209782145171) (lf 136901614297269) (lf 127008828350631) (lf 3457383)) (node (lf 105563922038928) (lf 1532087) (lf 13577380161132188991568) (lf 113259898847256)) (node (lf 3288703019) (lf 1712269) (lf 14020102025498287898684) (lf 136353267253326)))) (node (node (node (lf 1543626759) (lf 1360113478899417102) (lf 7583965263) (lf 8657969217)) (node (lf 44532435656719) (lf 3825639475) (lf 6241869853) (lf 3473729)) (node (lf 50031738707987) (lf 1414162721943142426) (lf 136905372803241) (lf 3506545)) (node (lf 127005875364007) (lf 21743960136) (lf 134706483716275) (lf 1490998))) (node (node (lf 92919001391241) (lf 62125695688721) (lf 63228026216531) (lf 3244303)) (node (lf 5570224147) (lf 31339772796967) (lf 6376087631) (lf 3408207)) (node (lf 33537319477275) (lf 33539064438813) (lf 1062978719843958954) (lf 3219847)) (node (lf 15637749927) (lf 5436416071) (lf 13724918087124272185396) (lf 113261912113206))) (node (node (lf 11476885643) (lf 132503030833297) (lf 1761367) (lf 3211559)) (node (lf 98966516703378) (lf 66524816023607) (lf 16242229475) (lf 3318163)) (node (lf 35736342732817) (lf 139101174472885) (lf 139104127639725) (lf 95667175669776)) (node (lf 10994736874783114616842) (lf 15772246155) (lf 1693423836756508728) (lf 119859653066816))) (node (node (lf 43433863536651) (lf 63225610002451) (lf 51133398278171) (lf 3326259)) (node (lf 1253401) (lf 106115288703129) (lf 127558852591782) (lf 3359083)) (node (lf 1482921) (lf 1581121) (lf 132507057856689) (lf 133051108442136)) (node (lf 7315267629) (lf 1062970472298791052) (lf 139104597410012) (lf 131956025983066)))) (node (node (node (lf 4764917767) (lf 97318524510351) (lf 5436416017) (lf 3195139)) (node (lf 97316510998665) (lf 7852204085) (lf 6241820701) (lf 3178821)) (node (lf 102814874558611) (lf 103916399648923) (lf 136355549880488) (lf 3424627)) (node (lf 1035923583082487942) (lf 56630687948871) (lf 134156727894194) (lf 1753174))) (node (node (lf 1812062219) (lf 62126769446929) (lf 12470512451469814947858) (lf 3277083)) (node (lf 12013707411) (lf 1396146674501828646) (lf 1585318752055590944) (lf 3293523)) (node (lf 121508719730843) (lf 68723839311917) (lf 1941613) (lf 3506557)) (node (lf 12416524425) (lf 58829979639883) (lf 136905641320629) (lf 136351656640566))) (node (node (lf 86321394720907) (lf 132504104607889) (lf 1540282755446259734) (lf 3309867)) (node (lf 47832446984211) (lf 35737953542169) (lf 57731273252903) (lf 3490145)) (node (lf 4362346521) (lf 139100905971869) (lf 16175177901) (lf 113259361976336)) (node (lf 129205167038635) (lf 129207314768011) (lf 2072701) (lf 133053792796736))) (node (node (lf 113809185431691) (lf 100617462112403) (lf 12765570287955624935450) (lf 3277113)) (node (lf 10268893333) (lf 136902151184553) (lf 62129454243913) (lf 3506539)) (node (lf 30239724216359) (lf 35737953509409) (lf 1085497268139327664) (lf 100066027552796)) (node (lf 15906218155) (lf 12322848423588720623686) (lf 1139544861982818492) (lf 128658296356966))))) (node (node (node (node (node (lf 155659) (lf 138554169589866) (lf 155659) (lf 155659)) (lf 15906349229) (lf 936862535504150670) (lf 8658067569)) (node (lf 113811198697607) (lf 133602945163411) (lf 990912328639266970) (lf 3506491)) (node (lf 12416393365) (lf 33539064487979) (lf 66528037642281) (lf 3342701)) (node (lf 56628003266567) (lf 12953559225) (lf 64329148555315) (lf 126454307012636))) (node (node (lf 11208351879) (lf 1450033) (lf 16174948497) (lf 3326211)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 139103053766813) (lf 3162439)) (node (lf 120409073868947) (lf 1548349) (lf 1630362445917274154) (lf 3342709)) (node (lf 3825541159) (lf 127008023109831) (lf 68727597867123) (lf 1982578))) (node (node (lf 5033517067) (lf 97318524493969) (lf 133605361344659) (lf 3178789)) (node (lf 14161240211) (lf 12282290327) (lf 1859683) (lf 3539287)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 1639371844329750572) (lf 3441023)) (node (lf 32438747504683) (lf 1486246156383641610) (lf 138554908754100) (lf 128655343566906))) (node (node (lf 10537279629) (lf 1466419) (lf 118211594469526) (lf 3506479)) (node (lf 100615582834823) (lf 94298575369917379513745432) (lf 128108608643271) (lf 3342691)) (node (lf 106113677893777) (lf 1581243) (lf 62129722695729) (lf 1245208)) (node (lf 1053937981860438154) (lf 1663117) (lf 14020102025498824900700) (lf 128656685744206)))) (node (node (node (node (lf 1204363) (lf 138554706460786) (lf 1204363) (lf 1204363)) (lf 26941189349391) (lf 1712209) (lf 1056889)) (node (lf 927837190347636870) (lf 1089973376486105234) (lf 1810525) (lf 3375425)) (node (lf 32437539397651) (lf 1414163272303001642) (lf 136905372803303) (lf 3441009)) (node (lf 100616656707719) (lf 12953526433) (lf 1666395641519685682) (lf 136349911810076))) (node (node (lf 7305658333200028598407) (lf 62125695688745) (lf 63227757764691) (lf 3514795)) (node (lf 1204243) (lf 16443154581) (lf 778327) (lf 3293515)) (node (lf 981886983818403978) (lf 68723839311931) (lf 129207851638955) (lf 3449251)) (node (lf 7046897705) (lf 117661570228358) (lf 68727329415221) (lf 131953073193006))) (node (node (lf 10403045515) (lf 132503030849681) (lf 6241820755) (lf 3309861)) (node (lf 99516339626131) (lf 66524279136309) (lf 194621209395299) (lf 3490139)) (node (lf 8117414157133615890572) (lf 139100906021037) (lf 16175177963) (lf 83572547584016)) (node (lf 58827831894059) (lf 13893197963) (lf 1693423836756607080) (lf 138550948364346))) (node (node (lf 25839664226311) (lf 63225475784723) (lf 2031768) (lf 3162419)) (node (lf 118209782145159) (lf 101717107875993) (lf 127558852821190) (lf 3539303)) (node (lf 434217) (lf 1532079) (lf 13577380161132188991536) (lf 126454038577176)) (node (lf 4094009387) (lf 1941725) (lf 139104664527069) (lf 138552290541646)))) (node (node (node (lf 2617368583) (lf 1360113478899384334) (lf 5436465169) (lf 1056833)) (node (lf 44533509398543) (lf 4094074931) (lf 68725718605909) (lf 3506497)) (node (lf 50031738707979) (lf 12685107379) (lf 136355549880550) (lf 3539313)) (node (lf 127005338427527) (lf 1630279) (lf 134706483585203) (lf 1523770))) (node (node (lf 92368641532038) (lf 62126769446957) (lf 50033618214931) (lf 3277079)) (node (lf 3422773267) (lf 31339772796951) (lf 6376054863) (lf 3457359)) (node (lf 51129505521691) (lf 68723570860077) (lf 129758144315562) (lf 3375485)) (node (lf 12416589993) (lf 7047028807) (lf 13724936101522781667380) (lf 119858981978166))) (node (node (lf 13624369291) (lf 106114751733905) (lf 47834326425623) (lf 3309863)) (node (lf 1237015) (lf 31339772715033) (lf 16242262243) (lf 3375457)) (node (lf 2214830097) (lf 106115557073053) (lf 15906726061) (lf 100065222246416)) (node (lf 10994736881380184383498) (lf 129207314800843) (lf 16712114409) (lf 126456722931776))) (node (node (lf 43433863536647) (lf 63225878437907) (lf 51133398212635) (lf 3359031)) (node (lf 31338296188951) (lf 136902151184565) (lf 127008761233574) (lf 3391851)) (node (lf 1482925) (lf 35738222010417) (lf 132507057660081) (lf 136349643374616)) (node (lf 7315365933) (lf 1695823) (lf 139104597409980) (lf 133055537627226)))) (node (node (node (lf 9597689991) (lf 11879702695) (lf 7583965201) (lf 3227907)) (node (lf 114908697043081) (lf 7852236853) (lf 8389369885) (lf 3227973)) (node (lf 120407060603027) (lf 12550824107) (lf 1925227) (lf 3506547)) (node (lf 1035927981128999046) (lf 47834057990151) (lf 134156727763122) (lf 1785946))) (node (node (lf 2885804043) (lf 91882494649641645356941328) (lf 12470512453668838203410) (lf 3293467)) (node (lf 14161191059) (lf 1396146674501828630) (lf 1585337443887579168) (lf 3342675)) (node (lf 103914654638221) (lf 68723839311901) (lf 68727060930667) (lf 3539325)) (node (lf 15637881001) (lf 50033081278475) (lf 139104664576181) (lf 105565599039546))) (node (node (lf 9731940491) (lf 7084346957107568115856) (lf 12617996332616565440534) (lf 3359023)) (node (lf 47832446984199) (lf 66524816023605) (lf 1612345848116297798) (lf 3514795)) (node (lf 4362346513) (lf 139100905906333) (lf 16980484269) (lf 119856431841296)) (node (lf 129204227498123) (lf 1053962173398212746) (lf 68727329366109) (lf 136352327729216))) (node (node (lf 96216999387271) (lf 133602945179827) (lf 12765570287405265141786) (lf 3309881)) (node (lf 10268893321) (lf 136902151184537) (lf 62129454243881) (lf 3539307)) (node (lf 56628003282983) (lf 11806492703664571351088) (lf 132506990543024) (lf 102265050841116)) (node (lf 12685025453) (lf 12322848423588720623630) (lf 1139544861982818492) (lf 131956831289446))))) (node (node (node (node (node (lf 141838208024582) (lf 133057014022256) (lf 141838208024582) (lf 141838208024582)) (lf 8707709976289488486540) (lf 114363102478478) (lf 1056893)) (node (lf 783705509597364358) (lf 133603213598867) (lf 120960977617050) (lf 3522875)) (node (lf 12416393353) (lf 33539064487963) (lf 13282160193960348811304) (lf 3285391)) (node (lf 10847144907794660253702) (lf 12953559217) (lf 63228563054643) (lf 128653330300956))) (node (node (lf 13355835527) (lf 35737416622125) (lf 131955422773392) (lf 3350935)) (node (lf 7674638256168252850316) (lf 12685090997) (lf 16980353181) (lf 3342663)) (node (lf 120409073868939) (lf 35738222026805) (lf 1630361895557480490) (lf 3252619)) (node (lf 7046766631) (lf 118211393151111) (lf 66528306159701) (lf 2031736))) (node (node (lf 10403029131) (lf 132503030849705) (lf 119861130453138) (lf 3195173)) (node (lf 14161436819) (lf 828762948696850582) (lf 63229100089443) (lf 3359067)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 1639378441399517228) (lf 3473791)) (node (lf 58827026571307) (lf 1486246157188947978) (lf 138555110105268) (lf 131953878499386))) (node (node (lf 11611021453) (lf 32439284441139) (lf 16711868569) (lf 3522863)) (node (lf 118207768879239) (lf 94300641436780481642561560) (lf 128108608643239) (lf 3359079)) (node (lf 106113677861009) (lf 1581239) (lf 62129722499121) (lf 100065759117336)) (node (lf 1053944578930204810) (lf 1810641) (lf 14020102025498824900668) (lf 131955220676686)))) (node (node (node (node (lf 9799024774) (lf 138555109113976) (lf 9799024774) (lf 9799024774)) (lf 25841409253391) (lf 5436465225) (lf 8658034753)) (node (lf 1187857) (lf 1089973376620322962) (lf 6241869909) (lf 3408193)) (node (lf 32437539397643) (lf 1414163272303001626) (lf 132506789404841) (lf 3457393)) (node (lf 127005875314855) (lf 12953460897) (lf 1666395090623021106) (lf 138548935098396))) (node (node (lf 84122371432583) (lf 35737416622097) (lf 63228026200147) (lf 3547567)) (node (lf 1812127763) (lf 9002857885867424759956) (lf 778319) (lf 3342667)) (node (lf 981886983751221386) (lf 33539064504349) (lf 129758144512202) (lf 3539321)) (node (lf 11879653543) (lf 126457663250566) (lf 68727597867093) (lf 102266795671606))) (node (node (lf 11476787339) (lf 106114751766673) (lf 7852433491) (lf 3326245)) (node (lf 99516339658901) (lf 35737953558569) (lf 133606435250403) (lf 3539291)) (node (lf 1318945) (lf 139100906021021) (lf 132507057873069) (lf 85771570872336)) (node (lf 58827026554891) (lf 15772377291) (lf 13872528070710125199416) (lf 113262583201856))) (node (node (lf 43431850270727) (lf 32439284424723) (lf 1794139) (lf 3277107)) (node (lf 819738705199775878) (lf 136901614297257) (lf 127558852821158) (lf 3211625)) (node (lf 160532187676712) (lf 1499311) (lf 13577380161132188794928) (lf 128653061865496)) (node (lf 7315234859) (lf 1810573) (lf 139104664395965) (lf 126458467762266)))) (node (node (node (lf 4764852231) (lf 1360112928808026126) (lf 62127843434513) (lf 3162371)) (node (lf 44533509529617) (lf 7852171315) (lf 68725718605853) (lf 3522881)) (node (lf 10404224881745549475850) (lf 12685107371) (lf 131957033582760) (lf 3359091)) (node (lf 127005875298439) (lf 47834058006599) (lf 133605898215603) (lf 1572928))) (node (node (lf 92369178402950) (lf 62126769446953) (lf 63227757748243) (lf 3293463)) (node (lf 5570256915) (lf 31339772698647) (lf 6241787937) (lf 3490127)) (node (lf 103914386186389) (lf 68723570860061) (lf 1062978719843958954) (lf 3391869)) (node (lf 11879653513) (lf 7047094345) (lf 13724936103172250435636) (lf 126456051843126))) (node (node (lf 13624500363) (lf 132504104607913) (lf 1540282755446358086) (lf 3162411)) (node (lf 30238247673875) (lf 66524279136297) (lf 1892455) (lf 3408225)) (node (lf 4362346525) (lf 139101174472877) (lf 16980517101) (lf 102264245534736)) (node (lf 129204361732267) (lf 120410416439435) (lf 16712016057) (lf 128655746220096))) (node (node (lf 9961593089371192508422) (lf 11289920813158069854226) (lf 12765570287955625001034) (lf 3424567)) (node (lf 84122774184073) (lf 136901614280857) (lf 1908841) (lf 3441003)) (node (lf 12081004712) (lf 35738222010401) (lf 132506990739664) (lf 138548666662936)) (node (lf 11879686315) (lf 44535523139655) (lf 139104597278908) (lf 136354072559706)))) (node (node (node (lf 11208302727) (lf 11879702671) (lf 16174948559) (lf 3260675)) (node (lf 114910844559497) (lf 12416622771) (lf 12839492372788973043740) (lf 3260741)) (node (lf 102814874558603) (lf 12550824091) (lf 58830516477995) (lf 3539315)) (node (lf 1035927981531652230) (lf 56630151012359) (lf 1099011914909499570) (lf 1884262))) (node (node (lf 5033287691) (lf 106114751783085) (lf 133605361377491) (lf 3178785)) (node (lf 10403111059) (lf 1396146674501730326) (lf 12987084340327048937504) (lf 3359063)) (node (lf 103914386137229) (lf 68723570745373) (lf 62129722712109) (lf 3359103)) (node (lf 15637749897) (lf 58829174300683) (lf 139104933028021) (lf 113262180548666))) (node (node (lf 95118293049483) (lf 8855301943827497320616) (lf 14430134471) (lf 3408175)) (node (lf 10256632912558071889926) (lf 35737953443865) (lf 1612345848116297766) (lf 3539297)) (node (lf 10625612834976674545680) (lf 7084401006900703232156) (lf 1135039063399415980) (lf 131951059927056)) (node (lf 129204361715851) (lf 1712331) (lf 68727329366077) (lf 138551351017536))) (node (node (lf 113809185431687) (lf 133603213615283) (lf 121510733439131) (lf 3359035)) (node (lf 12416393367) (lf 136901614182553) (lf 66527500755017) (lf 3178861)) (node (lf 56628540153895) (lf 11806492703664571351072) (lf 132506722107568) (lf 105563585773596)) (node (lf 11879686285) (lf 12322848423588720590862) (lf 1056863) (lf 138553901154406))))) (node (node (node (node (node (lf 1138823) (lf 136355548954736) (lf 1138823) (lf 1138823)) (lf 1433647) (lf 114363102445710) (lf 8658067521)) (node (lf 927837190414786698) (lf 837769598330101906) (lf 120960977551514) (lf 3244349)) (node (lf 6789122479188201341064) (lf 33539064422427) (lf 13282196222757367775272) (lf 3375473)) (node (lf 10847144912192706764806) (lf 12953559201) (lf 1666395641519816786) (lf 131951865233436))) (node (node (lf 13355901063) (lf 62125695688749) (lf 1728595) (lf 3449251)) (node (lf 7674638256168252850312) (lf 12685058197) (lf 138553297944732) (lf 3162443)) (node (lf 837755303000948874) (lf 35738222026797) (lf 130307900334283) (lf 3375481)) (node (lf 3825606697) (lf 127007486173319) (lf 66528306159669) (lf 2064508))) (node (node (lf 11476770955) (lf 106114751783057) (lf 133055269986450) (lf 3227941)) (node (lf 7748434236364146507923) (lf 1515577) (lf 194620672491619) (lf 3391835)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 1639378441600868396) (lf 3506559)) (node (lf 58827831877675) (lf 14698537163) (lf 2039929) (lf 133053390143546))) (node (node (lf 11611119757) (lf 63225610018867) (lf 2031830) (lf 3211569)) (node (lf 118209782161559) (lf 101717107974297) (lf 128108608413863) (lf 3424615)) (node (lf 105563922071704) (lf 1581231) (lf 62129454063665) (lf 105563317338136)) (node (lf 1417261) (lf 1941713) (lf 14020102025498824769596) (lf 133054732320846)))) (node (node (node (lf 1105927) (lf 1360113478899417126) (lf 62127843434569) (lf 1056881)) (node (lf 26940249612303) (lf 1482805) (lf 8389369947) (lf 3440961)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 136904835915945) (lf 3482023)) (node (lf 127004935774343) (lf 869298094524989600) (lf 134706483716307) (lf 1425454))) (node (node (lf 92919001325703) (lf 62126769446959) (lf 63227623530515) (lf 3383707)) (node (lf 3422740499) (lf 1499191) (lf 6376087639) (lf 3359055)) (node (lf 1286173) (lf 68723570860085) (lf 129758144512170) (lf 3187075)) (node (lf 11342766217) (lf 126458200121478) (lf 68727597867061) (lf 105565330604086))) (node (node (lf 13624270987) (lf 132504104607917) (lf 7852499029) (lf 3162407)) (node (lf 98966248267922) (lf 35737953558553) (lf 15705358563) (lf 3244381)) (node (lf 2214830105) (lf 106115557138589) (lf 16980484331) (lf 1179664)) (node (lf 58827831861259) (lf 14698504331) (lf 1693423836756607032) (lf 117660629778496))) (node (node (lf 43433863553039) (lf 63225878470707) (lf 51133398278219) (lf 3309875)) (node (lf 963870385950048390) (lf 136901614297241) (lf 1044962122311188646) (lf 3342697)) (node (lf 1417385) (lf 105565600006318) (lf 13577380161131920359472) (lf 131951596797976)) (node (lf 4094042157) (lf 1941645) (lf 139104127525053) (lf 128657491050586)))) (node (node (node (lf 2617434119) (lf 11879702699) (lf 7583965257) (lf 3187075)) (node (lf 97316511015049) (lf 4094107701) (lf 8389369941) (lf 3547567)) (node (lf 10404368996933625331722) (lf 103916399648939) (lf 136355080093864) (lf 3391859)) (node (lf 819750800968704134) (lf 56630151028807) (lf 134156727894226) (lf 1687630))) (node (node (lf 1138699) (lf 62125695639569) (lf 63228026183699) (lf 3244315)) (node (lf 10403094675) (lf 30239992635415) (lf 1585337443887579216) (lf 3162451)) (node (lf 103914386186381) (lf 68723839311925) (lf 129207784521898) (lf 3416479)) (node (lf 15637815465) (lf 1663051) (lf 139104933028083) (lf 128655075131446))) (node (node (lf 7453250302387237781643) (lf 132503030800529) (lf 1540282755446358038) (lf 3244331)) (node (lf 47832447000599) (lf 66524279136281) (lf 57731273482311) (lf 3440993)) (node (lf 2214797329) (lf 139101174472861) (lf 139104396091565) (lf 105562780467216)) (node (lf 102815948431499) (lf 129206509461643) (lf 136905574121656) (lf 131954281152576))) (node (node (lf 96216999387275) (lf 11289920815357093109778) (lf 12765570287955625000986) (lf 3522871)) (node (lf 101715094462613) (lf 106115288604825) (lf 66528037642343) (lf 3457387)) (node (lf 1368103) (lf 35738221944865) (lf 132506990739632) (lf 1277980)) (node (lf 12684992683) (lf 43435743043599) (lf 139104060407996) (lf 138553095848026)))) (node (node (node (lf 13355786375) (lf 11745452199) (lf 14027448465) (lf 3285391)) (node (lf 6493974569610265067656) (lf 12685058227) (lf 16980353243) (lf 3293509)) (node (lf 120407060603019) (lf 12550758555) (lf 1630362445917470794) (lf 3277173)) (node (lf 1384489) (lf 56630687883271) (lf 133605831098546) (lf 1917034))) (node (node (lf 2885902347) (lf 97318524526737) (lf 120410953375891) (lf 3244321)) (node (lf 12013723795) (lf 1396146124410372118) (lf 1585337443887480864) (lf 3424599)) (node (lf 121508719730837) (lf 95509714830349899516968988) (lf 68726792478765) (lf 3383707)) (node (lf 8560118009301034123400) (lf 58829979607051) (lf 138555110105330) (lf 119859250413626))) (node (node (lf 10537246859) (lf 8855301943827497320592) (lf 14430134423) (lf 3440943)) (node (lf 100615582834835) (lf 66524816023593) (lf 1612345848116068390) (lf 3162467)) (node (lf 88521223381137) (lf 9298023808194401697964) (lf 1974385) (lf 136349106503696)) (node (lf 129205167022219) (lf 1810635) (lf 68727329235005) (lf 119860592590926))) (node (node (lf 113811198713999) (lf 133602810945683) (lf 120410684874907) (lf 3391803)) (node (lf 10805780629) (lf 9150449853405433594024) (lf 66527500754985) (lf 3244397)) (node (lf 30239724199943) (lf 11806492703664571285536) (lf 1085497268139327664) (lf 113260167282716)) (node (lf 15906250925) (lf 12322848423038629232654) (lf 25636634718) (lf 131957099724906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ea611882390f51 0x1ea43a8822f0ead 0x1ea625683f88ea3 0x394006480f8822) (w 0x1b9639f86e49023 0x212409c73f0d15 0x107c2024815809a 0x1a5240cc07f102f)) (q (w 0x1cac39446958c5a 0x13aa40ec68f1037 0x1104006481f899a 0x208e39f865a9043) (w 0x1ca6394872b0dad 0x13dc2e54825897e 0x18bc39e85fe904f 0x20ae39f87269053))) (q (q (w 0x1cf2416c73f0da5 0x17fc369882f8e7e 0x1c9a419c4bf1063 0x1cfc33e48358dca) (w 0x1e8420d874e8cfb 0x1a7c368864a906f 0x1ba241cc39102da 0x20ee27086e98c52)) (q (w 0x1c9a41ec2830019 0x209c2ff882f905e 0x196e409865a907f 0x1202339c82b0ce5) (w 0x6c428c482b87a6 0x210e1ee84069083 0x211639e873f0e0d 0x191c423c7250dfd)))) (q (q (q (w 0x1a6a424c16d0a8a 0x211e1c88545108e 0x1c1a425c181041d 0x8bc1c0484d9046) (w 0x21463a385fe909f 0x1e6a429c8430811 0x72c10848558952 0x1e3c42cc79310af)) (q (w 0x2176142800c90b7 0x190c335c72f0cd5 0xae242fc16d04ea 0xcac1bd486185a2) (w 0x16bc19785e490c7 0x140c2b548658c02 0x10741d648678456 0xa7614e828690d3))) (q (q (w 0x15d2435c67d0d15 0x1524299486d8a92 0x21c62db859a90df 0x1b52439c2f102e9) (w 0x1e3a43ac7350e6e 0x18bc399487786ce 0x1e541ab87a690f3 0x21f636d86d890f7)) (q (w 0x220625e887f8d26 0x1e52359c70f0d65 0x1b6c35a48838c26 0x19d2331c6630d6b) (w 0x1cdc34646278c4e 0x12bc3cd46758e6a 0x221608f800c8d1b 0x1cfc36248878236))))) (q (q (q (q (w 0x1a0a445c6d31113 0x1cdc33f46838c56 0x1a0e34186ca8cff 0x184c0b086050fb9) (w 0x223e1d18400911b 0x21ca3a1c7430bfd 0xf1c243487385ee 0xdfa449c49f1123)) (q (w 0x110c006489590fe 0x18a4330489787b2 0x4ac00581289133 0x1e5c25987988253) (w 0x19ce33982bc8257 0x1af235fc72b0d7d 0x1c3c3a246bd8e7e 0x84c330c5ff0cc2))) (q (q (w 0x199631686649137 0x12f244ec7370e69 0x19b2315c62b0db2 0x187e32482770c3e) (w 0x5d2336c6990721 0x1894326489f85ee 0x21d4260462582da 0x19361ea800c8983)) (q (w 0x1aba450c5b70b31 0x1cdc36346af8e7e 0x182430887da8d8f 0x229630587a49147) (w 0x342453c5550af5 0x1e62068c2a7027e 0xf54240413f8d1a 0xcac194878c854f)))) (q (q (q (w 0xdfc409873c8d1b 0xca43c148138bfe 0x13dc26f48a98f82 0x22b625587989157) (w 0x1e8c457c4c50f3d 0x22ce25081429163 0x22d6252835b0291 0x22de0d681b10af9)) (q (w 0x1d1a45cc5170aed 0x182c40347478db6 0x18a438648bb8c1e 0x14c29984d2917b) (w 0x7dc1018532917f 0x1bc639f86f09183 0xe9c20348c38e4e 0xcd40e5830e918b))) (q (q (w 0x23261168380918f 0x27a38cc72b0e31 0x1c52465c047009a 0xf9c2bb473f8e7e) (w 0xe9401548cd8afa 0x1ecc0c087ec919f 0x234603c800c8f67 0x1cfc38348d380fa)) (q (w 0x1c5643c87148e7f 0x5d243cc7270ba1 0x6cc0ba48d583ea 0x2366397861491af) (w 0x236e0b680050c86 0x1e9246ec1c5039a 0x1cdc38b48df8b46 0x2386111857a8e2f)))))) (q (q (q (q (q (w 0x1e9a471c1cb0429 0x196c1bf48df91be 0x1854002465b8422 0x227438446158c2e) (w 0x1c2601384068c2f 0x1972472c3af0811 0xb443b9465d8e6e 0x21ac1874773859e)) (q (w 0x239e29d87a090d7 0x1a12474c0bd0019 0xcd42f3462d8c5a 0x1382342c5fd0936) (w 0x19f439948eb8302 0x144029853691db 0x23c61e9840891df 0x23ce026804f0a6d))) (q (q (w 0x15ba47ac2d10701 0x17f447bc41b0462 0x23ee2a4852e91f3 0x1e5a314c6290d21) (w 0x21541e98691895a 0x23fe2d085f091fb 0x17d2314c6290e19 0x17c2386c5a10646)) (q (w 0xb443ca49018a92 0x241624f84809207 0x241e2c3853911fd 0x242624585a10be9) (w 0x1a0437bc70f0ded 0x17dc15485f08e1f 0x17c415485c09217 0x9bc186490d8bee)))) (q (q (q (w 0x24460e58522921f 0x244e291870f061d 0x148248ac7370de5 0xa1a387c30f0e1e) (w 0x14e42fb4917853e 0x246e316830a9233 0x8c447c884d0421 0x197632e86f2909b)) (q (w 0x1ada379c1810571 0x1a9a35bc6990e5e 0x168c3f546a78e5e 0x24761e9848891f3) (w 0x1eae3d5822d0eb9 0x1eaa48fc207045e 0x14ec2f447ab8ea2 0x248e16b87da9243))) (q (q (w 0x15b2492c43d0911 0x1cac37349278a76 0x1cae1d184088dcf 0x145a494c3350ef9) (w 0x24ae2ba857b036e 0x97a496c3a508c5 0x1f5212fc26102de 0x147a130c7d3098a)) (q (w 0x1bdc2914907920e 0x24c644c8210925f 0x18be31787330bd1 0xe4400288d90d31) (w 0x99413688da8d33 0x24ce15485c491b3 0x72c38745ed8bda 0x24de2618598926b))))) (q (q (q (q (w 0x24e630286130fb9 0x12fa49dc8950975 0x1b6c388493d8836 0x24fe1e984008e23) (w 0x3230fc61f02d9 0x12124a0c0e901d6 0x173a4a1c48907be 0x168c417c5ff105e)) (q (w 0x20c641884ba928b 0x11d44a3c6c70e81 0x181424789498bfe 0xeec34c494b8952) (w 0x181c19d837c8777 0xa8c2c985c0929b 0x11d431786c4929f 0x13d42d085ca8c5f))) (q (q (w 0x254612a85768d8b 0xd24a9c53b0a3d 0x142c2be4955803e 0x10cc214869892af) (w 0x256e1f5857492b3 0x209627b88250ba1 0x2a4052801b0069 0x25761d184628037)) (q (w 0x10124afc48f08f1 0x12ea4b0c0530096 0x1ab2445c4771116 0x141e186230d12) (w 0x25962a7852c92c7 0x1c4436c49678792 0x13e420b85688db3 0x25a62a681748e23)))) (q (q (q (w 0x15a24b5c2f902e9 0x103425f496d8822 0x25c60d6819892df 0x1d1e2ff87470d81) (w 0x7824b9c7410bfd 0x126c418497583f2 0x25e6247883092ef 0x17fc39a87370e81)) (q (w 0xe4239bc5e30e6b 0xb408346a18d42 0x25ee39985e48e83 0x12da33ac6750bd1) (w 0x1b0239ec73d105a 0x77c42e46c18db6 0x25f63168748905b 0x19da4bfc5ff0622))) (q (q (w 0xaec3a486778d2e 0x9420046978bfe 0x842044981880a 0xeba4c1c92d074a) (w 0x15b24c2c4011302 0x20b40f049878822 0x211642285fe9313 0x262e287818d09d9)) (q (w 0x26362dc827b0b31 0xeaa34dc69b0721 0x263e27584ed0052 0x13ca4c8c3a709e5) (w 0xa1a420c4eb1082 0x16dc2f84317862e 0x26561e489849327 0x11a24cbc1b10a29))))))) (q (q (q (q (q (q (w 0x1a7c1c8499985de 0x266e1e684808d3f 0x165c2cf82a30b89 0x267e39485ca933b) (w 0xe4239ec73d0bfd 0x1b6c36546b78d6e 0x1b6e09284888d97 0x136a4bec97d0bfd)) (q (w 0x25f418649a189ea 0x268e127817492fb 0x251e2ff894708ed 0xfe24d2c4f50aed) (w 0xe6440749a78732 0x26ae47685e69353 0xe024d6c50b0ae9 0xdc43d549af859e))) (q (q (w 0x209e30488268f57 0x257a45ac0671169 0x1824433495f8952 0x24f6307893c90cf) (w 0x25e249dc6131275 0x12a444549798952 0x209630588249117 0x124d8c36d0f1d)) (q (w 0x188c00246218c42 0x186630c80048c47 0x1230dc61b0009 0x190c0b640058c3a) (w 0x190e322816c8c3b 0x5b2322c64702d9 0x192c0b646478c92 0xe4634e839082db)))) (q (q (q (w 0x17fa324c7490bfd 0x1cbc36f45ff8e8a 0x1a7639786a28c97 0x1952327c72f0c9d) (w 0x1cc430c46558e5e 0x190e39886428c33 0x191230dc7250c35 0x1c9434d46458e4a)) (q (w 0x1638280048d37 0xe42323c7050c8d 0x1b4431a43918e0a 0x18ee368863a8c6b) (w 0x1aaa320c6d10c81 0x1b4435c46a38da2 0x188636886208d57 0x19c234fc6d10d3d))) (q (q (w 0x1a2431146718d12 0x1a2630388628c47 0x25e235cc051117d 0xe4c20046d18c0a) (w 0x1c160ca82868dbf 0x31400683a90889 0x1cbe1dc89a68e4b 0x5d2398c01d0331)) (q (w 0xca41be474583f6 0x218e1f5857a8e93 0x22fe27e84ff1071 0x15b24bcc8290d15) (w 0x9540ba49a7908a 0x26d6310866e9367 0x26ca4dbc3cf090d 0xf1c4c249b3849e))))) (q (q (q (q (w 0x26ee2aa892a9373 0x1a624dec3390c49 0xdfa1cac39b072a 0xdfa4dfc32b0c52) (w 0x31422246758cea 0x270e261859e9383 0x13244e2c6230dc5 0x27264bc8380938f)) (q (w 0x272e1c0881d0ba1 0x15ec2ba822309ea 0x273e213859a939b 0x109c4e149d184c6) (w 0x71c41c49c384c6 0x24de131893693a7 0x19d24eac50b12b5 0x15d42be85390446))) (q (q (w 0x14ec4d346758a16 0x4242138484934f 0x27661d4846293af 0x179a4edc69506f9) (w 0xee431749dd8e66 0xbcc4b5462f8a76 0x277e4bc837c92d7 0x115a4f0c34d0be9)) (q (w 0x16842c349e381ae 0x150c34f870093cb 0x190c37685048e03 0x279e4e284c68ddb) (w 0x254a4f4c3d3090d 0x168c26288271186 0x27ae1a781749187 0x15a241cc5411071)))) (q (q (q (w 0x14ec2b449ed908a 0xe04314856e93df 0x27ce15485f693e3 0x52c0a380b7019d) (w 0x27de012846293eb 0x24ea4fcc3df0a59 0x1adc21c49fb82aa 0x27fe1dc847493fb)) (q (w 0x12da4a4c3b91291 0x104439e4a0190fa 0x280e25285f68e7b 0x1c0a502c4c30b19) (w 0x9440ba4a078c4a 0x1bfc2a14a0984ae 0x10e435586e08a87 0x9642be44398992))) (q (q (w 0x116400883fe9417 0x1334296439b8736 0x283e2dd8598941b 0xfe401e80110c45) (w 0x2c421d4a1187fa 0x1aea509c45508b2 0x1164058843b1422 0x6b40ba443b88aa)) (q (w 0x28461ac81748d77 0x127250ac11b0019 0x131a24ec69b0d9e 0xf3429646cf8dc2) (w 0x3942314a178a96 0x286e1f180a09433 0xe3a50ec43f0019 0x18943774a1f84b2)))))) (q (q (q (q (q (w 0x288e43a84ba9443 0x21fc25d4a258bce 0x28a601881be944f 0x28324fdc32913f5) (w 0x1a2c1c04a2b87be 0x28be06480c6945b 0x28c624380c3088d 0x1152519c32b1025)) (q (w 0xd2c0ba4a358732 0x20bc386837c946f 0x28ee1f5852c9473 0x179c16385a10bad) (w 0x1b5434a889d06fa 0x19d420584bd0dba 0x191432b81d08ceb 0x195e285867483a3))) (q (q (w 0x17a2315c62b10a1 0x126c19a84bd10ea 0x21d612c857a8ceb 0x17c251ec029032d) (w 0xedc4834a3f8aaa 0x241e2428487084e 0x28f62768a3d09d5 0x29062a584230ae9)) (q (w 0x782521c54b0a59 0x14b429b855300a2 0x291e24b84b6948b 0x120246bc1fb11ad) (w 0x23042fb4a319462 0xcac1be4a498aa2 0x293608d84849497 0x17da527c32b06fd)))) (q (q (q (w 0x294e29c8a5186ae 0x29562de82e90bad 0x17d24b2c3cd12c9 0x161a52bc5bd068e) (w 0x137a52cc7430e32 0xd6c2fb4a5b89ea 0x7d412d4a5d8aa2 0x26fe4df856e84b7)) (q (w 0x14d252fc4c30a5d 0xd6c0ba4a61876e 0x102c2be4a6386b2 0x1d1c2188a3494cb) (w 0x299e205857a946b 0x264a534c4430b3d 0xcac32b4a6b893e 0x29be10185f494db))) (q (q (w 0x29c61f583e10901 0x29c2539c35313d5 0x10444f74a75887a 0x29d653a8a6a93df) (w 0x17ca53bc061013d 0x15544c94a798aae 0x165c4e0859894f7 0x11d41db86de9383)) (q (w 0x1b7e35e888908aa 0x145253eca3b1461 0xf1c5184a7f836e 0x10405689629503) (w 0x115423a84770032 0x1a9c1e1496388ae 0x15442f946a78cda 0x2a161e98a7c9507))))) (q (q (q (q (w 0x1622543c4a1090d 0xe82544c5ab04ce 0x2a2e22b84550032 0x10124b1c43112c5) (w 0xf5c29b8a8d809a 0x290e1e48a42951f 0x12ea548c5a30bcd 0xd440ba47298e52)) (q (w 0x8d43124a9386aa 0x5f426e42338466 0x10c436f417d89fe 0x2a56148885e8dbf) (w 0x48c54bc1250019 0x2a6e1c984da9533 0x16c254ec023032d 0x122254fc69f0e42))) (q (q (w 0x205a550c4430246 0xf842ba4aa38792 0x1074285888f154b 0x2aa61e48400954f) (w 0x15e2555c1b30af9 0x14344a84aad8a72 0x2ac62d0859a955f 0x1b4c35e888912c5)) (q (w 0x98c2c649638976 0x73e0e785249567 0x29324c8c1951321 0xe9c2784a4d8886) (w 0x2f44ae4ab5832a 0x267c25f4ab78186 0x2ae62aa890c933f 0xbb628782ed0bad)))) (q (q (q (w 0xe0255dc3e10801 0x1a2c25f85d10ace 0x1d0c414887d1036 0x1b642b7456790a2) (w 0x2afe20d893d157b 0x1152560c43108ad 0x1a0c1874ac38862 0x2b161f585f28d07)) (q (w 0x2b1e28885d31526 0x2a4c564c5550bed 0xf942f84acb8a22 0x2b3e2dd85f4959b) (w 0x1be2568c5bb0be5 0x18b418746f98d6a 0x2b5633b82bc95a7 0x15542f885d30ae9))) (q (q (w 0x2b1e5638aca95af 0x1462565c5c30bad 0x16b441c4ad9836e 0x43c23b4adb8b5e) (w 0x187432a81d295bb 0x1ee617087b895bf 0x22062478881149d 0x17a2570c4cd0a6d)) (q (w 0xe944294ae3866a 0x1404281883895cb 0x1e4210840495cf 0xb6c19b837c95d3) (w 0xdf414c85e695d7 0x8a430e4aed866e 0x21ac5274aef844a 0x12444fd486b8656)))))))) (q (q (q (q (q (q (q (w 0x229e21188a693f7 0x2bc6112822902d9 0x222a579c3c91031 0x204204488b8922) (w 0x2bde14f85f495eb 0x2be624380c30901 0x299a2cec27f0b39 0x4640a24a678a72)) (q (w 0x2940da895495f7 0x32c57d49558142 0x8bc27b89ca8197 0x174441a84de9397) (w 0x51c05b814a906b 0x2a40de801a95f7 0x7ec0ff85f695fb 0x2c060d8819a95ff))) (q (q (w 0x1662581c81b104d 0x15ea582c27d0b72 0xdac3c74b0783f6 0x21541e386909613) (w 0x1e840e0884c9617 0x13d420e83e70a66 0x13c43a7878f09a6 0x1f4041843d09e6)) (q (w 0x12c00689830046 0x223c1d1840900d2 0x215434888ad156e 0x2c361f3852c909b) (w 0xda43c84b0f927e 0x2c4642d82130302 0x1e3c20e87a10462 0x1a403e80830e9e)))) (q (q (q (w 0x1e7c3ce89810812 0x213421e84d1161e 0x1a4442a83a5125a 0x23fc3d34b13915a) (w 0x1c4c38e89270b0e 0x54c3bb4b158bfa 0x1e7c4588b14962f 0x13443328231161e)) (q (w 0x213458987a10f3a 0x1d3c3c7841d07ce 0xf9403e8083090e 0x1e8c4c084090816) (w 0xe944968427087a 0x2c3e42a8691115a 0x17dc3168323061d 0x107c3484b13962a))) (q (q (w 0x23a64748482962b 0x24d258cc48110a9 0x842014935866a 0x24d258dc3a5125a) (w 0x3043c9859f1162 0x146c08488550246 0x231c4768920963b 0x340928793066a)) (q (w 0x146c29d84cf163a 0x4243ce88550bfa 0xc3c2d089aa963b 0x3043c9859b066a) (w 0x13440e0800d0246 0x1e7c51d853312c2 0x1ddc2448109163a 0x2c6424584a107d6))))) (q (q (q (q (w 0x24143d388190f1e 0x1e8444788550bfa 0x22b43488b151636 0x17d438c89e49357) (w 0x14843d383230dea 0x14e40e589350e1e 0x47c1f887930eee 0x109c084847d024a)) (q (w 0x1a4403c84048deb 0x1f4201470f962a 0x122442a4935874a 0x88c27a857893cb) (w 0x1ba4458821109b6 0x133c340859f1132 0x1e7428d81cb118e 0x19f439986848d03))) (q (q (w 0x7042cd830f0b42 0x2914342c53309a2 0x12041f586810f3e 0x46c3c98777066a) (w 0x279408481230182 0x1fc482878f0f4e 0x1004202839300d2 0x223c42a843f1356)) (q (w 0x1a064568b150d22 0x24d4340870f0019 0x1a0658a8691115a 0x1c3e1d2807d080d) (w 0x1e8a4d5c49f0909 0xf1c3404b158b3e 0x23a2340c8550d22 0x215434888ad1306)))) (q (q (q (w 0xf94025848291d3 0x2c6e1ea84010812 0x100458d83e511d1 0x1a444568463078e) (w 0x130449048e990aa 0x8742bd44c18836 0x1e4c19a84c10f42 0x1e7c3d385fd0246)) (q (w 0x1ddc0a983e50916 0x1a043a788550942 0x101404283eb0912 0x1a0442a8b1907ca) (w 0x22b447483a5001a 0xf944b0421d8d22 0xa9c10e869113ca 0xf1c42a8691043a))) (q (q (w 0x15a210ec69110aa 0x237c27b85870e7e 0x32153c5fd0f4a 0x2c4239fc0810106) (w 0x88c26d86eb0cca 0x1e3c4ad857b09ea 0x121c034808107d6 0x21a41e58961080a)) (q (w 0x13541c983a5001a 0x10f4458843f0f3e 0x1a444568855043a 0x21541e384008dd7) (w 0x1bac20e88e98d22 0x8458746eb8d22 0xcd424d84c093cb 0x49408f87930eee)))))) (q (q (q (q (q (w 0x2c3c3b1800d02ae 0xf94243845f08ca 0x1d3c34885fd078e 0x215421f87a70d02) (w 0xa9c47487a1115a 0x14ec340874f0836 0x1bac3d0879f0f4e 0x215421e87a31162)) (q (w 0x117410e8427115a 0x2a3a10ec8ad043a 0x22b41d2800d07ce 0xa9e47e86910a5a) (w 0x14b415383e7127d 0xa9e21f843d09a2 0x23f442a8691115a 0x1a441f2882a8983))) (q (q (w 0x1a1429645fd90aa 0x3043c9833514e2 0x17f44b0800d0246 0x122408484a10eee) (w 0x23f4260882b1306 0x1a4445687a7043a 0x2412091c4d510aa 0x1a4445688fd054e)) (q (w 0xf94243421d90aa 0x2794006804b054f 0x10fc34884010812 0x1aa2260c8ad10aa) (w 0x8c458945fd8c8a 0x102c43483e70f42 0x11408484270dea 0x121c09287930396)))) (q (q (q (w 0x1e8c3cf86810e9e 0x135410e843d1162 0x127c21f83a5001a 0x22b434884c10246) (w 0x66c110421d90aa 0x66e1ae816f03f6 0x17dc1b683670b7a 0x25841f385f1121a)) (q (w 0x49408f821d0f1e 0x127c24380510096 0x1a4426083a5001a 0x10f421f812309aa) (w 0x1e5210ec855115a 0xf1c10e44c186c6 0x241210ec8550d22 0x48c42a8691078e))) (q (q (w 0x21341534123843a 0x1a444568b0b111e 0x48e42a81230f3a 0xa1a10ec2090a41) (w 0x1a062cf85970546 0x118a342c53f0bc9 0xa8c2cf4691875a 0x236a354c43d0b2e)) (q (w 0xa1c2cf46eb83d6 0x65a354c43d0d52 0x1bd627584f30362 0x14b2415c4c30a49) (w 0x148a426c53712ea 0xe8c279465d8cba 0x21a61c984e090ab 0x1bd2456c2a70809))))) (q (q (q (q (w 0xf4c29b48e98746 0x60c0bd88da91fb 0x260e56285f492eb 0x14ca4f2c26f0b15) (w 0x1872585c3b70a72 0x1c5c2c546558caa 0x2c3e332820e8b17 0x26ba588c26f0571)) (q (w 0x210c39549af845e 0xe8c27848438746 0x8c01284f29627 0x1b6e22386da9633) (w 0xc2a58dc50b09d9 0x1fba58ec265065e 0x13142c44b1f898a 0xa7c18b85349643))) (q (q (w 0x153c2f885f307be 0x16dc2cc8597018a 0x14bc1f08536862f 0x8e44df87a68a6b) (w 0x26fe3a78611082a 0x1d643f5823910d5 0x180c4bf486b937e 0xea423449bf8fba)) (q (w 0x340f0819309e6 0x31418d828702e6 0x1bd422e83aa9647 0x2c9600381dd151e) (w 0x22343c9886b137d 0x2c8c083814d0f42 0xa8414e81c104c6 0x26041d4812b004e)))) (q (q (q (w 0x2c6410b801f0146 0x1c9424381270212 0x784006819309e6 0x31418d828702e6) (w 0x145459281e106ce 0xf9c1f083ef0a96 0xa1c0b9817107d6 0x13d406285350636)) (q (w 0x15ec279851490d7 0x78422e8217043e 0xf341e883dd1382 0x5cc2eb886b0a5a) (w 0xc6c143829d02e2 0x165c06283170a6a 0x1bc3a742178b32 0x1e52435c797043f))) (q (q (w 0x18c054488d845e 0x1bce379878e937f 0x2c8e3cd848f0f4d 0x14ba593c49b0975) (w 0x10441fd4b298a9a 0x2cb60aa87769657 0x183c4b64b2f8f2a 0x28ec24389c092db)) (q (w 0x1922598c05500a2 0x2cce195891b9236 0x132a32cc6210cb1 0x16643d14b358c96) (w 0x1ca639485ce966f 0x1f3a59cc3a70055 0x17c23e7c7d30732 0x253c23e8a6f94de))))))) (q (q (q (q (q (q (w 0x2cf62a8852e9677 0x106c3f24b3f83aa 0x12443c64b418826 0x1940544b43891e) (w 0x55c20d882480cb 0x2d1635783fa904b 0x13225a3c5490aed 0xfe25a4c6250dc6)) (q (w 0x11043484b4b8772 0x2d3e1798174969b 0x2d0c3c0849b0fed 0x23e647c87e68f03) (w 0x168c2d388bf0ff9 0x2d462db85f29687 0x1e8a4e7c5a1139d 0x7e40ba4b539326))) (q (q (w 0x914120817496ab 0x2d660ea8b2896af 0x265e2e189970bad 0x12f25adc11f090d) (w 0x13dc2b54b5d8822 0x1e8a5b0c22f16bf 0x155c35d4b63941a 0x240235dc5750afa)) (q (w 0x17da4f9c54913e6 0x142c2bb4b6587ca 0x2c1e2ab8b0696cf 0x102c09186131065) (w 0xd6c3bb874f02a2 0x155c5b283550f2a 0x2da6248883082a3 0x5425b5c053024d)))) (q (q (q (w 0xd1c2f941518846 0x295e52b83eb0b7a 0x2aaa5b6c1b30afd 0x15d25b7c3e50a22) (w 0xf945b785d70bd6 0x102c2ba45eb8a22 0x48c349887d097e 0xdfc111857696df)) (q (w 0xd343bb815516de 0x184c2aa85f70646 0x5d426085eb0a22 0x15242f944c194ae) (w 0x28fe2e98a3e8bd7 0xd443ca88e113f5 0x1e6c3bb85550be6 0x28fc24f84a507ca))) (q (q (w 0x14442e981750246 0x15d2470c4c10f26 0x27ee47083e50aaa 0x148251fcaab0bad) (w 0x184c0e58973122a 0x48c3c787951162 0x14e45ab82550f3a 0x15d42be86bb09da)) (q (w 0x1e7c51f85b709a6 0x12fa35dc79310da 0x48c0ad8613112a 0x1e542058b650646) (w 0x282412a85730e9e 0x175a2b9c6bb0446 0x15542bb46bb85f2 0x238426081750ae6))))) (q (q (q (q (w 0x17d415285d68983 0x23844fd84c10b7a 0x15ce1dc879a8983 0x11e2458c8b10f39) (w 0x7543c748e18772 0x180c29d89ec93f7 0x28fe1ac85f493db 0x17562ea81bb0a31)) (q (w 0x19bc0c3816b04e9 0x4c05986210ca6 0x83c108830b061e 0xdec34588230cfa) (w 0xe4187416b8396 0x1a2c411867d0422 0x5ae0e5837b02d6 0x203a337c1cb0a41))) (q (q (w 0xedc25885ff0d66 0x153c4b28a0d0f36 0x13343d2899d0c12 0xa1c005884c92cb) (w 0x20b40ba818d0312 0x13342cb859f0b72 0x164c598800c94af 0x2c940064593818a)) (q (w 0x1d1e3a384549557 0x6345558443027e 0x164c2cc85b902ea 0x133429a8a57084e) (w 0x180c2a983e70f32 0xf24506854f0f4e 0x164c2cc4a578f42 0x295c27645938b2e)))) (q (q (q (w 0x133452185930ba6 0x14d41d383a30726 0x143c2764593899a 0x2aae35e845494af) (w 0x1ddc24a85e30e66 0x30c3cd813f0292 0x52621387990886 0x522547ca8f0019)) (q (w 0x27042d085c50552 0x267454784430176 0xfbc1f3854f0f4e 0x2834304853907d6) (w 0x133452183c90f42 0xe8c1d385930f4a 0xe4c4b240bb8726 0x14343d080bb0f2e))) (q (q (w 0x5d40f0818909da 0x26720a4c055099a 0x5240fb8a2b0bee 0x14a426680c504fe) (w 0x17dc3a2857a8293 0xdb40f045938a1a 0xa1c2c9851902de 0x1c944ce89c10b76)) (q (w 0x263c2948a2b07ba 0x1540a4800d0752 0xc6c1e684cd0176 0xeac00484448293) (w 0x1c961d488208b27 0x1c943a2c3cd0b25 0x133402a81490b3e 0xf6400641498176)))))) (q (q (q (q (q (w 0x13340a485349043 0x153c22e899c8293 0x283405d80070756 0x26724b2c4cd0292) (w 0x13343928a438a9e 0x290a547c149141a 0x259454784cd0b26 0x164e0a48a0d0176)) (q (w 0x10542b48aab0e0d 0x6dc21380a30e9e 0x1e8428c899d0c12 0x285c1f783e70a9e) (w 0xeac27a8b19003e 0xe4c3cc812b131e 0x14e43d280bb0f2e 0x164c2668149141a))) (q (q (w 0x24940288a8e8257 0x52429b85930256 0x88c051412b899a 0x52610a820f10d6) (w 0xff420a857d0f41 0x87e051874f043e 0x14d4506850f16a9 0x13343928745131e)) (q (w 0x105609585b90176 0x13b401481891311 0x4ac26681750a1e 0x28f4014883c8b27) (w 0x5bc0ea85d309da 0x4ac2dc85350b26 0x105620a84cd0b3e 0x164e2cc827b042d)))) (q (q (q (w 0x1d14426483d899a 0x1664062828706da 0x85a3a2c4cd0b2e 0x1c9441e87450502) (w 0x133420a85970b32 0x14d2140c12b0176 0x9ec4c5817503b6 0x1056266812b0502)) (q (w 0x16e4143882d0a69 0xa040058007099a 0x105410b84150256 0x52210bc12b099a) (w 0x6b40d7821f0cc6 0x11c0ba83e70f1e 0x1e5c0e081f903ba 0x133429a404782ee))) (q (q (w 0xe4c09180468293 0x15450688f30176 0x76c0ba850f09da 0x16642dc82810292) (w 0x11e266812b042e 0x16e405dc54b0a31 0x1bd40ba827b0b32 0x1540ee81db141a)) (q (w 0x133427981b1000e 0x32095c047103e 0x16640f080c50326 0x5262dc8b050b2e) (w 0x9f4006819303c1 0x85e2cb8599018a 0x7e40ba81490175 0x207c26684f30362))))) (q (q (q (q (w 0x78205dc12b008e 0x83a0c8c19106d2 0x2bc13b866b15de 0x199433b82bd0572) (w 0x1e5416885cd0e5a 0x1e3c0f0830106c6 0x5dc40f84f50b02 0x18042d0828f0382)) (q (w 0x6443c887a50f4e 0x5cc0a482170b76 0x133402384f30256 0x87e24784748323) (w 0x87c364881b0b95 0x225c220879b027e 0x18040c88193001a 0x16ec4ce87a7084e))) (q (q (w 0x52410b87a50b42 0x13d426684f302e6 0xedc0958047103e 0x3209fc0bb141a) (w 0x64606281498e0a 0x6442cc85d30b89 0x5d42ec81d90256 0x133427981b1027e)) (q (w 0x1bd20c8c047103e 0x13cc0a480090506 0x85e0a8857a8293 0x6443d385b70a32) (w 0x7640a485990b3e 0x4fc0ba81f503aa 0x13cc0d8812b0176 0x14d4023881f099a)))) (q (q (q (w 0x14c0964047899a 0x4ae03f84048177 0x4fe302860b1019 0x526252835b0bf5) (w 0x56430982cf1391 0x131441d85fe8323 0x75638385688363 0x233210fc0470f45)) (q (w 0xda43c9427d8a22 0x10560ad874e8503 0x1c1c24589190ad9 0x198e20888290e7a) (w 0xab2335c54f0bed 0xf9c5b246c98b42 0x1c9620a87948e0b 0x249a3a2c607149d))) (q (q (w 0xd14065480d8c06 0x207e3008a908197 0x2b02416c6031241 0x12c4397483b895e) (w 0x20f62558a468e5f 0x2d7244bc60115d5 0x18245b049198c1e 0x249e30789ee9243)) (q (w 0x20fa4b2c4b11469 0x18044a2483f8c12 0xe6e259839a928b 0x220239ec60f0e79) (w 0x181c57648818952 0x267e305899e9313 0x27322d2c5a51685 0x12a44b149cd8c1a))))))))) (q (q (q (q (q (q (q (q (w 0x198e256866292c7 0x21e04380070111 0x20f2044c60f0e21 0x12ac4f147118c0a) (w 0x278e2578ac2907b 0x24624f7c4ad1655 0x18444d74919895a 0x1cf6256873c935f)) (q (w 0x19d24a4c4b11291 0x184c44046758c0a 0x28ce3038a329103 0x272a51ac6071665) (w 0x12bc36f49cb8c22 0x1b7e3098a6c895f 0x198a32bc6130cad 0xca440946638c1e))) (q (q (w 0x104c03783fc9487 0x1662255c4ab0732 0x844fb45998b8a 0x1c004812693ef) (w 0x291e2458484824f 0x22b2527c4c509b9 0x139c5804a6d87a6 0xe6426f44e78052)) (q (w 0x1fac1cc87fc89bf 0x2a4628c84ec951f 0x7824dbc49f136d 0x2aae297852d00aa) (w 0x175a283ca210a0d 0x278c3cd4ac18552 0x13dc2eb87a49587 0xd742fa4aeb89ea)))) (q (q (q (w 0x2bb61d584f286bb 0x2c0600383d711c9 0x85a592c3b90a49 0x155c2fb4b2b8aae) (w 0x2cce2e08a789663 0x121a31cc0050c71 0xc40ba4b438242 0x185c4064b5d814e)) (q (w 0x8cc3504617905a 0x2dbe2e085f296c3 0x28da458c8b10b11 0x8c43a74a37868e) (w 0x2dce29c892a96e3 0x207a523c427148d 0x179a39ac6010e6a 0x1b2c3998477139e))) (q (q (w 0x1e5a4e7c8511052 0xe6421d4b758732 0x277641489dc8877 0x11e3d180470f3d) (w 0x2dde17c850f1595 0x2b9e3008ae70b95 0x2d3a5bcc26f0575 0x1ec235dc5d70d76)) (q (w 0x15f23f0c7e10302 0x1302563cac70e0a 0x215a563cac7049e 0x28f232ec1cb0cba) (w 0xd542604b4f8a16 0x16dc2eb4ac7958e 0x244e0e5891296f7 0x2df60a9814f0e95))))) (q (q (q (q (w 0x1dda5bfc60b1065 0xedc2914b81821e 0x2c3c3244b838a72 0x15f25c2c181161f) (w 0x10f44a14b878842 0x2e2e30185fe9713 0x84c107803b0dd5 0x2e36163838e8dd7)) (q (w 0x218426e85a1126d 0x206c31386e70b9a 0x2cf60ec8b3c926f 0xafa5c7c22f06fd) (w 0xa640b64b9184da 0x18c0a04b938346 0x279621889e4972b 0x9d42d886710e45))) (q (q (w 0x1d443eb4275852a 0x6043fc4671923e 0x1d4610988570f6e 0x201a5cbc1b304b9) (w 0x19ba5ccc6110c1a 0x6d412e4b9b8a76 0x27225cec0a50142 0xe641fe49c985a2)) (q (w 0x2e862a48874973f 0x51a341c68308f1 0x125c34f4ba38916 0x26f619b89bc974b) (w 0x74a5d3c5ad13f9 0x90c0ba4ba98076 0x125c3504243847e 0x83c5d482129757)))) (q (q (q (w 0x168c2d78b489753 0x2ebe0d58506975b 0x4c0c34bb1882e 0x6120c3c20f0422) (w 0xb2c3124017802e 0x4640064bb385aa 0x15ac2e485e4976b 0x2ee602c8140976f)) (q (w 0x61a4f4c12113d1 0x13725ddc61d0c9e 0x1f44624bbd8302 0x2efe37b8520918b) (w 0x26025e0c48f0979 0xf542024bc387a6 0x142c2eb4bc580f2 0x295e0c48a56978f))) (q (q (w 0x19222a1c6450a85 0xf242994ad395a6 0x14ca5e5c54b1793 0x2f3e2a58bcd879a) (w 0x227a5e8c4450b3d 0x2e940b64bd386a6 0x180c20d8bc097ab 0x2d1e2868b469783)) (q (w 0x16d25ebc49115b9 0x193c30e45b5889a 0x2f662db85f48c9f 0x10125edc3310c39) (w 0x12443154bdd87ca 0x2f86261866e97bf 0x14225f1c39314b5 0x2f9626e84e10766)))))) (q (q (q (q (q (w 0x2f9e2a584231359 0xae25f4c259170d 0x23625f5c2d502f2 0x70c0e4817f02f2) (w 0x246e0e5891a97db 0x1b8c00a84cb09c1 0x16242da858c97df 0x192c39184c70b6b)) (q (w 0xc5a5f8c61d0c4a 0x169c2c44bf3899a 0x2fd6370816d098e 0xa1a5fbc1c3041d) (w 0x15242bd4bf9818a 0x23cc02888ac97f7 0x2e945784bfd8a6e 0x25d4114820e97ff))) (q (q (w 0x7fc2994c0190be 0x15642bd4c0383ea 0x72c18545598846 0xc2c0598a94980b) (w 0x10341fc4a95861e 0x1ab435083c5072e 0xf1603080a4872f 0x15ea356c4c50b19)) (q (w 0x37c0064c0796ca 0x29fe53f8b7a9813 0x283a605c4a517b1 0x281c2a34a0f84f6) (w 0x30361db8402940f 0x189413987230b69 0x18c403a4c0f92ea 0x24542924c118c36)))) (q (q (q (w 0x2f92609c4c512e6 0x28ca60ac6250dde 0xee44884c17845e 0x1e242d1878c9223) (w 0x1de616887788f13 0x23d23c6c9b504ed 0x166c3d148f5845a 0x1e36059878c9833)) (q (w 0x179a32dc22d0cb5 0x154c2994c1b891e 0x30761cc88ea8aa7 0x307e10181fb16cd) (w 0x154a2acc2510ab1 0x10443ae4c2183b2 0x13c23accb410eb2 0x123c4ee475d8a1e))) (q (q (w 0x144412b857c93bb 0x1ee43b24b418842 0x248c3b347658ee6 0x35c3b147678ee6) (w 0x1ee611788128ee7 0x2f22491c5b71381 0x8bc3d04bc98a9e 0x2116422856e9847)) (q (w 0x278a44dc1811135 0x38c6044c258726 0x6041cc81b09813 0x1d7c1688752984f) (w 0x1d4e1bf837d045a 0x261a3afc4f514c9 0xf642994987845e 0x261c36c891894cb))))) (q (q (q (q (w 0x104455e89188db3 0x126624c86a0957b 0x25f2614c5b70f45 0xd6c5984c2b84c6) (w 0x1f7c087877e9663 0x30b61d88a128fbf 0x1e943c882d113bd 0xf1612883c493bf)) (q (w 0x38c03e81951671 0x1840a34b39805a 0x30c64de8baa985f 0x30ce00380090259) (w 0x2ea617c35b185d 0x41a61ac3f115f6 0xd640a24c37819a 0xed454f4c39819a))) (q (q (w 0x183411789c8953f 0x1ee630887b89877 0x25f261acc35028d 0x3646084c3d84de) (w 0x18dc08a4c3f81b6 0x310605a81158c36 0x1d32621c4f10f39 0x1382622c15502b6)) (q (w 0x6043ce4c478986 0x7045c24c498572 0x312e20684b6970b 0x313635786bd0875) (w 0x174226fc18109bd 0x6fa627c61305a2 0x14ec3f2419d833a 0x1de43c54c518fc6)))) (q (q (q (w 0xbf428785d68ef3 0x314e25185f685fb 0x163262ac1550efd 0x29262bc26f0862) (w 0x81262cc22300d2 0x6bc398420580c2 0x200c24787ee8e63 0xd7c10081428fdf)) (q (w 0x2cae0fd8b2a98b7 0x2f1a62ec9110f3d 0x44c3104c5f8b72 0x158c11d4c618222) (w 0x3196034840298c7 0x1a62633c5b90bad 0x12443be46998856 0x23560db88d498d3))) (q (q (w 0x2cca635c181149d 0x237c2c44c6d86aa 0x18143d34c6f84de 0x31ce1a8898298e3) (w 0x1e7a5b8cb710f41 0x72c3ff4c7590b6 0x2c5c3a74c778f8a 0x31e640687a6962f)) (q (w 0x2f4a63dc4110f41 0x5643eb4bd385e2 0x5643b14c7d8ede 0x1d8c0a7877698ff) (w 0x2abe2a48aae9903 0x1d32641c39309e1 0x1d365be876102ae 0x1d8657081f91419))))))) (q (q (q (q (q (q (w 0x28363a781570ec5 0x1dfe3b4814f0efd 0x53e3b7814f0f0d 0x1fae3f58c510bd1) (w 0x2df60b1824d071d 0x1e7a628c3d31099 0x5cc63648e791ce 0x32162a48aaa98db)) (q (w 0x15a643c4111065 0xd4c5be4c8987be 0x223c1f0857a96fb 0x2012645c42104b2) (w 0x2102402c809128a 0x72c4014c8d8746 0x20144034c8f8f96 0x1b4c2098b44900b))) (q (q (w 0x21e64148878968b 0x21e2541c3551505 0x17045414c9189ee 0x20a42ed81d49927) (w 0x104427b883f0e7a 0x325621e87a283ab 0x325e12a850d1199 0x9e01384610755)) (q (w 0x32660b08a73071d 0x22247bc4f711ed 0x19e432383910a82 0x21e42d685af05c6) (w 0x1c1c27b8727104e 0x13dc42242e39052 0x211626289068a83 0x13b2483c53b0e6d)))) (q (q (q (w 0x29f264dc18d036e 0x5841c74a7d879a 0x81c3384c9d8686 0x2e7e2598b9e8ce3) (w 0x2f5a5a5c4b11695 0x2b1c6364bd78952 0x324e0b98c9298db 0x213a5bbc17116ed)) (q (w 0x12b44b7484f8c22 0x2d7e3048b5e92df 0x312a5e0c4a91781 0x182447b4c4b8c16) (w 0x2cce0b98b3291ef 0x277255fc60f157d 0x12cc61349dd8c0a 0x327e3028830984f))) (q (q (w 0x25ba626c4b31899 0x12b4625496f8c16 0x306e3028c1a9897 0x2af2258c4b111c1) (w 0x18444c348e18c1e 0x23d630688f4930f 0x269a4e4c60d1391 0x12a44ee49a78c06)) (q (w 0x1b6630886d88953 0x10ea1cbc4ad072d 0x104c1fd443b8966 0x12ce22489f6895b) (w 0x2ae2445c10f1115 0x1bc25649dd893e 0x78a256c7550f7a 0x135c2e541e383ea))))) (q (q (q (q (w 0x10ac13488be957b 0x19bc52c85890a7e 0x17fc37b85a3098a 0x1e7245fc7430e32) (w 0x16142924b7596ea 0x328e40f87a69943 0x2e6c43388651691 0x43c3f64b498a76)) (q (w 0x2c8c4184ca58f06 0x179424d8788994f 0x25dc3bd47898bd2 0x864202477b8f96) (w 0x274456e42198a66 0x2b7633e8889061a 0x1e72654c43d0901 0x32ae3d087a5107e))) (q (q (w 0x1e6a656c4910fe9 0x10445cf4caf9702 0x32c663f8794973f 0x662659c93b0f29) (w 0x4ec0514cb5835e 0x2234107413b814e 0x32de2458830911b 0x2e944de8af11025)) (q (w 0x2be265cc8311756 0x70452f4cbb87a6 0x14ec10784dd0faa 0x219c0bd822b0a72) (w 0xb8c45e88990dd2 0x1f4c3ee84f71716 0x15bc20b8ada85c7 0x1c1c27b883f16be)))) (q (q (q (w 0x324416f87a71052 0x3c4171822f0f3a 0xb8e3c782af06ca 0x11aa433c0791601) (w 0x2a1a171c36d05c6 0xb8c3d04b01823e 0x32f62a0879c85c7 0x1e5265fc48f1059)) (q (w 0x14e42fc4cc186ca 0x168424589211987 0x20a441f88310e0e 0x1012490c7b90646) (w 0x30ba662c07907ae 0x33265ce8cc7894a 0xd943ca89210f39 0x3322490c2e30f1e))) (q (q (w 0x332602c8079083e 0x33243cb84111979 0x8bc0aa87250eee 0x24840a6878f0f2a) (w 0x51265ec2e306ca 0xc42528c2f1422 0x3240af81069993 0x33360648cc89997)) (q (w 0x1c943bb80df1996 0x21e4163800d1962 0x5543ce84f7029a 0xd9465e8cc11242) (w 0x12942fc4cbd85c6 0x14e40528b9d03f6 0x1c1c2a08b5f0816 0x32d405145f99052)))))) (q (q (q (q (q (w 0x16842fc4ccf92e2 0x1c94094879d1956 0x24840a6878f045e 0xd9417183690f2a) (w 0xb8e65e804b008a 0x554171811f0eed 0xd9465e87951242 0x11dc22686a685c7)) (q (w 0x46c3cd45f988f2 0x72c2fc800d0eee 0x105c3658ad30392 0x21441ba84b50822) (w 0x1e4c6558c910a82 0x8bc08482e30f3a 0x1e5449081550f1e 0xb8e1b28369197a))) (q (q (w 0x1e822fcc4570f31 0x57c0a042e385c6 0x31a663487d09243 0x2cba171c36d05c5) (w 0xa7c150814d1772 0x128c2424bb98516 0x32f666381749957 0x2cba663c033020d)) (q (w 0xb8c3d24bb5976a 0x29a61418a6885c7 0x2a32464c9791191 0x10c4356405580aa) (w 0x1f644a287dc8d5b 0xe040f7837c92f3 0x20bc345880b0b4a 0x25e441486d110f2)))) (q (q (q (w 0xb7c27e8cb88b4b 0x168c4a288970b96 0x20a434587431036 0x7cc2398ad292f3) (w 0x13143378525140e 0x1f743fe82db05be 0x323c40585a50fde 0x1b444b989150f96)) (q (w 0x122c55c45a59062 0x112434847ef9062 0x2ae636887a6951b 0x33463cb89490f3d) (w 0x2dfc20589bb1571 0x15244954cd385c6 0x2404362886c99ab 0x2dfc40d848b0816))) (q (q (w 0x1e9a362c7431062 0x12fc20582e31376 0x335e41486d10da6 0x321447d81f71665) (w 0x10041f0892a99b3 0x335e66b879a99b7 0x2bc465c86ab1859 0x28cc24b88970452)) (q (w 0x20a434588331062 0x28e2616c8510d82 0x321251cc8290d16 0x2ab265cc8fb03ee) (w 0x2ab62e585e509ea 0x1f52512c5a31449 0x1c6448a8cdd908a 0x1d0c4b986c50916))))) (q (q (q (q (w 0x1b163e987d91062 0x11541ec8a1d0f31 0x296426284d70faa 0x122c2428487084e) (w 0x1c9c2d188310b96 0x1f7442886c11052 0x335a26bc7d30fb2 0x304c4014cdf879e)) (q (w 0x2ffa670c979191e 0x1f043fe8745112e 0x1f1c616880a99c7 0x11541d88ce319c2) (w 0x1a2c41988310f32 0x287441488510d82 0x121c21383b719be 0x11b4418848b090a))) (q (q (w 0xd941b484d70f1e 0x25e43f347c799ae 0x2a3c1d88ce30732 0x121c21383d308aa) (w 0x1a2c360848b090a 0x20a442888311066 0x20823f3c78f0f32 0x32dc2428487087e)) (q (w 0xda426b87c70fce 0x135e1b6836519ae 0x1dac3b888450ed9 0x34c07385f88ed7) (w 0x66645b81988bf3 0xa2c3b8c2a315ed 0x66416280c50f8f 0xb1c170876b0bf2)))) (q (q (q (w 0x102c2428a39084e 0x1b1441888330916 0x1c6442886c119ae 0x33644b989150e86) (w 0xda417184d709a2 0x33743ec40c586ca 0x21143cf44d78fa6 0x3161b680c48bf3)) (q (w 0x1e641cc8ce30f9d 0x1f3461687bc8d8b 0xec4362864d151e 0x20cc34586c108aa) (w 0x11b441488511062 0x1f32326c78f0f32 0xdb432646c58f9e 0x109c221843d06d2))) (q (q (w 0x16041b28485090e 0x193665b8cd7018a 0x121422189b70019 0x32dc66b80c50c9a) (w 0x193620e8400818b 0x1fb43f989790fed 0xda43c785a50fa2 0xdb4171855f06ca)) (q (w 0x1f7424d877c8b4b 0x323c4bb87848ed7 0x1dac3468ad30396 0x47c4d8877b1062) (w 0x168c55647cf8212 0x69c0f4885f0f4e 0x2b4c1be82910446 0x102c346897d1026)))))))) (q (q (q (q (q (q (q (w 0x1a2c39387330ed6 0x20a43bd88311066 0x1f3c00680ab0236 0x169454c8109055e) (w 0x169606282e306ca 0xb7c2a187890f4d 0x25f41be81e90522 0x1dac3468ad31026)) (q (w 0x20c43bd868b0e66 0x3408d851b1052 0x329c26888ef0212 0x157c1b285a506d2) (w 0xb8a2d2c0c505c6 0x336a2d2c5a50fde 0x664162476b875e 0x12c472477b858e))) (q (q (w 0x30c2cf478980a6 0x334c3cd47e78182 0x1fb454b80c48fdb 0x1f3e3e7800c8fdf) (w 0xb144a78b3b06b9 0x34c3628a39058e 0x1204213845708aa 0x34029811f0f12)) (q (w 0x1afc205848b0332 0x283c3a188331062 0x1fbc3cc87cf099e 0xd9406285a50fda) (w 0x32dc240435d85c6 0xd7421e800d00a6 0x169426787ed0fce 0x1dea1aec36d018a)))) (q (q (q (w 0x1b16419882f0816 0x14c028854b0a65 0xd7417180c5001a 0x166c2d086c486bb) (w 0xd7406080bd0186 0xdb42d280c505c6 0x1e7c2588796818b 0x1e8c4b2879686bb)) (q (w 0x1daa2d2c79b0f3a 0x1c943cc85a50842 0x31417183650b4b 0x237c19584a88d8b) (w 0x1e8c3ca87a70f26 0x2824392476b8f36 0xb9c5dc82c48ef7 0x294667877b06d2))) (q (q (w 0x2a3402c842100f2 0x2cbc392814d001a 0x32f23c4ccb101ce 0x332466582e705d6) (w 0xda43b580c901ce 0x1c9459786c50f12 0x53417183651962 0x4745da46c5818a)) (q (w 0x10844b0476b965e 0x39c392800d151a 0x1dec5c347899962 0xb1417382eb0a2e) (w 0x30c34884210332 0x169407387890182 0xd943628cb10e4a 0x1a420ccc0c505c6))))) (q (q (q (q (w 0x11dc1db842715d2 0x33122d2c48f12be 0x14fc60046c58842 0x1dee19581cb1236) (w 0x60c1ce8c470a59 0x312c23a83bb076e 0x1b143488797084e 0x16b429c877b0f3e)) (q (w 0x12a42f481110b5e 0x2c8c3d3832b0b4a 0x20a439986d30b02 0x192433287430dce) (w 0x1e6c01b89730d8e 0x169621089ba8307 0x17c41fc85a11579 0x149429c848b096a))) (q (q (w 0x109c1dc89111292 0x72c2d286910f2e 0x245441487270f3e 0x1e6c2ff86b312e6) (w 0x60c21189ba87f3 0x119c07387950f26 0x32c417182af001a 0xd94062879d0e4a)) (q (w 0xedc089847a8b4b 0x18cc2108401000a 0x1e6c3c980dd0f2e 0x115c1c9839f0732) (w 0x109c220879908aa 0xa0c06f80c9018e 0x1afc36385a50156 0x3c41b4874312e6)))) (q (q (q (w 0x32c43928b2f0f3a 0xb8c1b282af0f1e 0xfe22d2c199018a 0x33043c9818310de) (w 0x2ec028846701ce 0x32c417182af001a 0x3143b5879d0e4a 0x2ac42e740bb86ca)) (q (w 0x32d40834183858e 0x2dc0618183058a 0x1c9c05d80c1017a 0x1694658878f1052) (w 0x3140a683650332 0x2ee1e78a86816f 0x1e5c21083d50801 0x3205ec3930732))) (q (q (w 0x31405b8b2f0176 0x336426b418386ca 0x2ab20ccc4d10946 0x50c191809b0132) (w 0xb1c66584a1028a 0x6643ee85a3128a 0x1c9c3998719122a 0x1f64414874312e6)) (q (w 0x32406f8725029a 0x60c1b48b2f1962 0xd9417180c5016e 0x1c040f38aaa8137) (w 0x17943cf84970a72 0xcac27e88bf0e6a 0x157c46f87a70b96 0x1e3c41487330e4e)))))) (q (q (q (q (q (w 0x33642fc41998f26 0x120a1fcc7a30946 0x10fc2458691078e 0x66419587990e6a) (w 0x1c6448a83f90f4e 0x1e8c3c9874312e6 0x60c06f83690136 0x2cbc65882e309a2)) (q (w 0xd9406280b70f3a 0xf64267899c8137 0x60e24284890946 0x10f43cc80bd0e8d) (w 0x2cbc3928183084e 0x37c51740bd8f3a 0x2f400684430506 0x2cbc65882e30136))) (q (q (w 0x221c1b280c5016e 0x3141b280b7165e 0x1df40a987568137 0xdb404d40b7988a) (w 0x2f621a86988137 0x782062c4211789 0x54e2bd85331806 0x60e00484491259)) (q (w 0xb120ccc0090965 0x21542ca84f10baa 0x12ce46187a087f3 0x28c226bc00b0db5) (w 0x49424345a587c2 0x1a343c945d5879e 0x135e1ea84d68bf3 0x1d3a346cb110f25)))) (q (q (q (w 0xdac3c942398472 0x1b163b987988d33 0x263a36dcb7110ed 0x14ec29147478a16) (w 0x13b40d6827c8ee7 0x23c213ecb4f0a16 0x1d9c3d7477b874e 0x1e2609189de8ecf)) (q (w 0x1e523e7ccd10f35 0x280439c47d98e8a 0x1b7434a87d88e73 0x20b23ecc1230976) (w 0xcac3d084110e72 0x1ce63cf87950246 0x1fb60918c2b139d 0x28ca3f7c8c70eed))) (q (q (w 0x270c23a47f38246 0xee40e58c050a4a 0x48c37888890cfa 0x1bc5a284bc8cfb) (w 0x1a0a037c1230826 0x88c3f946838772 0x198410a47f78af6 0x27f2330c1230302)) (q (w 0xfac515480b9896 0x15ec28889689043 0xf9443148458afa 0x4442d6880a90df) (w 0x1f3c3f684a910fa 0x202e091858110a2 0x7c426d85c90d11 0x312c1dd8701073a))))) (q (q (q (q (w 0x1b9c08885ad0bd2 0x252c34a889d10fa 0x21443a187ed0952 0x1e943ce864912e6) (w 0xe76091832b0f2e 0x109c29284c31339 0x72c4b987cf122a 0x48c3cf848b10ee)) (q (w 0xeee3cb879f0772 0x22de1f283eb1255 0x22fe1ef8c0310dd 0x1faa461c25910dd) (w 0x18ba3f5c7cd0656 0x43c3f6462f8246 0xcac3ca494f866a 0x1ffc63b868292bf))) (q (q (w 0x18aa341c1230602 0x1fc609187f10c06 0x1e543d2832b1015 0x306a405c93908a2) (w 0x122c40549698e66 0x202e3cd87971042 0x1da43f581591445 0x1ce409189390f9a)) (q (w 0x2084405846513aa 0x1fae49c83e50916 0x267421389390f9d 0x27f41ce480b899e) (w 0x4442d68c4b0f2a 0x21443f684a910fa 0xe7609189390b02 0xe723f6c2b109c1)))) (q (q (q (w 0x14b4261845112be 0xe763d2851b0abe 0xe743ce81d50f41 0x1e5c09189390f4a) (w 0x1e6c1ef83eb0916 0xe763f5848b1016 0x165c21389ff0f3d 0x88c444857f0ba6)) (q (w 0x32c425d87d90da6 0x1e6c091848b0f2e 0x122c26787970e72 0x1fac49c83eb07ca) (w 0x1fc239cc39d08ca 0x7c443185430822 0x26242f48223034e 0xcac36887451496))) (q (q (w 0x1b7434a851b07ca 0x122c25d86d5113a 0x1e5c65887950246 0x24e41ce84650e72) (w 0xe7430283ba873b 0x1ce601880a88777 0x24421ddc3bb0f35 0x283441847d98a76)) (q (w 0x1fae091848b1186 0x1b4c37887d90f3d 0x1e3c3d08411096e 0x1fac091860506ce) (w 0x1194302848b0f2e 0xeee1ce83bb0f36 0x1e5c3f8c73d0f41 0x1fc24bcc92b10c7))))))) (q (q (q (q (q (q (w 0x119430287970fd6 0xfac41089790916 0xe741dd848b07ca 0x12c43cf439d8f4e) (w 0x25cc363879b1702 0x1f5a1ddc7970246 0x1e5a3f5c8a31732 0x8bc1bd47f198f6)) (q (w 0x183c30987d69147 0x122c45283ba92f3 0x1e7c0e583108777 0x2e0423b86cd0c5a) (w 0x2e0418646cd8246 0x267662a87cc9313 0x1e3a45bc821116d 0x5543c3421b8436))) (q (q (w 0x20c44ce873d0fae 0xe023f5c7eb0246 0x2e041ae49c38eca 0xeec252839c93bf) (w 0x21f43f884b68777 0x22dc09188bb10a2 0x1e3a1ddc3bb0916 0x1104143836d0d9a)) (q (w 0x165c131829f084e 0x122c4d684cf1142 0xe742db89830602 0x1b361dd83eb07ca) (w 0x18b433e87df061d 0x19f60e586dd0da6 0x12dc4ce841118f9 0x1f7e09189790976)))) (q (q (q (w 0x2e044c489d108ed 0x1b4c44486dd0c5a 0x1f7e3ef88bb8246 0x260c19184650d9a) (w 0x122c1ce83bb0b6e 0x1dfc33e84ba8d9b 0x2b723bfc1230fc6 0x1b4c33e8785021e)) (q (w 0x10440a7467d8246 0x48c3bf84bb096e 0x1e1c0878682829f 0x19f40a7860f0fca) (w 0x122c3668ac710ee 0x16dc4c1832308ca 0x12943cd83bb073a 0x2304260414f873a))) (q (q (w 0xc8c23285b70fbe 0x22ec3f884b88cfb 0x16dc33e8ac71902 0x1e6c091832308ca) (w 0x53c2db898307be 0x12941dd848b073a 0xe763c9814f873a 0x11aa1ddc3b900dd)) (q (w 0x53c34c44b993aa 0xe40368c408cfb 0x22241fd84750962 0x104c25e86d30d5e) (w 0x1e7c3a781230772 0x1f541dd875680db 0x48c41843bb8f9a 0x11941f284b88d07))))) (q (q (q (q (w 0x2d45d3882e8973 0x1b1c36984b11896 0xb444b988291292 0x1e9c3cf87a50f22) (w 0x122c3ca812308a2 0xda43cb89390b02 0x12e43cd814f0f26 0x12c4245880a8963)) (q (w 0x15fc504806c8973 0x1f3c21385970ba6 0x122c49c8797099e 0xf94582812f029e) (w 0x129c25c839d07d6 0x32c2036c4b1099e 0x15640ba44a788ca 0x12e4253806c8963))) (q (q (w 0x230c256406d8f36 0xee430285ff0d66 0x1ef43e187cb0f1e 0x53c1b383630246) (w 0xd8c3df44ad80da 0x1b6036814f095a 0x13ca0c4c1890eb9 0x26ba0c9c3a90326)) (q (w 0x1ec43b48159144e 0x56609187cd0fca 0x48c25e88950775 0x1b424588628777) (w 0x12b6168893680db 0x312225cc8b700d9 0x1bcc3ce46998c4e 0x1b3639e88068d5f)))) (q (q (q (w 0x34020800f0f19 0x109c220847508ee 0x16042d082950b36 0x1b343f444778246) (w 0x20bc23b86ae8d9b 0x77c18d86cd05a2 0x1b1c24587910a66 0x4fc3a1862712e6)) (q (w 0xfac1ef87950246 0x1b4410839d029e 0xe741b1867d0972 0xe7209fc39d06d2) (w 0x31fc418447786d2 0x48c49c879508ca 0x2e1209fc13f0916 0x21bc299878f0446))) (q (q (w 0x48c1ef83eb06ce 0x12e439e87c48973 0x1f2c3e087ad0c0a 0x20840a7848b0f7a) (w 0x4fc1b1806d027e 0x2722036c79b08ee 0x1e94091886f0446 0x122c3f58b2f0f2a)) (q (w 0x4fe03684a50f22 0x4fa0a7c123128d 0x1e7a09fc39d06c6 0x6cc53f44778ae6) (w 0x5664bc81588973 0x1d6449d83bb0fa1 0x48c33889790e9a 0x14445b68b7a8777)))))) (q (q (q (q (q (w 0x2a41dd46af82ea 0x143c5bd8b970372 0x22821ddc1670f1e 0x28dc1dd84cf0626) (w 0xd2c1f283ed0d5e 0x260c19185ef068e 0x4fc2db839d0916 0x4fc232867d00da)) (q (w 0x24ec47087d68777 0x48c0ac86710e9a 0x19f6288857482b3 0x56627a8afd02b1) (w 0x6e405486711965 0x19f425c815916f6 0x5d42328b2f02ce 0xd1c1a583e507da))) (q (q (w 0x1e3c4c183230bde 0x16dc1ce848b06d6 0x1b409f83bb1042 0x12941ce83630246) (w 0x1b61ce836900da 0x1ca209fc8f90fd1 0x48c22a41598246 0xe7609184be8373)) (q (w 0x11e21ddc1230975 0x48c23a44558246 0x11e609184bc88eb 0x116225bc123096d) (w 0x48c22d44598246 0x115e091845688b7 0xfea23dc12308f5 0x48c1fe43fb8246)))) (q (q (q (w 0xffe09183fe87fb 0x251225cc1231279 0x48c34b44bb8246 0x12fe0918828897b) (w 0x19222f7c123105d 0x48c3a146498246 0x1abe09189728d2f 0x17fa366c12310a1)) (q (w 0x48c4bf45ff8246 0x1ca60918a128de7 0x19d236fc1230dbd 0x48c32b46758246) (w 0x1d0e0918a8a8caf 0x28d23a6c1231065 0x48c4f647578246 0x6c609181b08ebb))) (q (q (w 0x267a3bfc12314b1 0x48c41247878246 0x64609181908f1b 0x18aa3d8c1231485) (w 0x48c41f462b8246 0x1cde09187368fbf 0x2afa39ac1230e69 0x48c4be47e38246)) (q (w 0x1fa609189ce8fcb 0x2dfa3f5c1231391 0x48c5c5480b8246 0x2096091891a9043) (w 0x305a414c123134d 0x48c409482f8246 0x20c60918bde9027 0x327a419c1231825))))) (q (q (q (q (w 0x48c587483f8246 0x218e091889a90a3 0x30ea444c12315a5 0x48c3dc48958246) (w 0x226e0918c3c8f73 0x201245bc1231921 0x48c48348058246 0x75609181d49177)) (q (w 0x21e2460c123164d 0x48c4bb48798246 0x23860918a249187 0x232204dc1230135) (w 0x48c17148c98246 0x23e60918c8685c7 0x15022b3c1230acd 0x48c5b445418246))) (q (q (w 0x48e0918a38920f 0x5c428882f91595 0x1b0422c491b958e 0x1b163628790926f) (w 0x197214ec2c10539 0x300c2bd42c18772 0x1534267465d8a9a 0x24ee1db84749273)) (q (w 0x83a49ec0590285 0xbac51449458346 0x255a4a3c18d0a1a 0x2d9a4b9c9ad03fe) (w 0x1d142a2454d8a9a 0x25145dd47458396 0xb24192837a92ef 0x70c0e4862102da)))) (q (q (q (w 0x84c108817902fe 0x12da4bcc6950cca 0x25f630586cd10fa 0x2a24bfc3e50285) (w 0xf9c299499d87ca 0x269e44e86ae933f 0x27260a181010151 0x72c37949cf80c6)) (q (w 0x275619d8b8e93a3 0x11ea4f6c431029d 0x80405449fd8862 0x13043d2420183f6) (w 0x2806485817493ff 0x283e20e89ad1329 0xdba509c0691819 0x7b41874a1d858a))) (q (q (w 0x1d943b34a2383e6 0x1d9e13782be8ecb 0x1e7a512c4bf1459 0x28a63c98a2790ae) (w 0x1d443e088630f59 0x28b60b984c08ea3 0x2d92519c43108b5 0xf742964a358a92)) (q (w 0x22fc0fb85f69473 0x17fa45fc55711f6 0x12544a74a43917a 0x253e360845a892b) (w 0x15ea2c5c58b0d5d 0x276c3244a598842 0x1ec01680a693b7 0x24be49785fe94ff)))))))))) (q (q (q (q (q (q (w 0x15f2545c48f0775 0x108c0544a8d8a1a 0x3240a14a8f80c6 0x2a661528ac0952f) (w 0x9760b8817304b9 0x17fa556c2f318cd 0x12fc4bd4ab18dee 0x10124bdc53b0c06)) (q (w 0x11e255ec41f078e 0x2bc30f4abf8836 0x2b4e149861e9583 0x115256ec4110739) (w 0x16f44c14ae98922 0x1bb60d486ec95ef 0x1b32587c2b117c9 0x12844f44b278d6a))) (q (q (w 0x24be1dc892e93d3 0x10024d3c9a70bd1 0x2c9c3974b3b87be 0x181424d862a8e5f) (w 0x2ba60878ae8968b 0x24de1cc89370d99 0x1cda4d3c32b134d 0x25640dc47378b46)) (q (w 0x2db620c866c96d3 0x12125bfc3df0809 0x1aba5b5c48116d6 0x9fc3d14b859106) (w 0x2ac6558852484ff 0x1f263e482d10f75 0x2e2e3ca87eb0f49 0x2e5e4418a250f29)))) (q (q (q (w 0x16225c5cb8b0f21 0x155c45c4b998b46 0x9bc3794ba782de 0x2ee6117820e976b) (w 0x2f163328b710421 0x7925efc42708f5 0x88402a81f90a52 0x7e62a58a0e83cb)) (q (w 0x269c2f2844f0b61 0x16c625f87330656 0x792314c629130d 0x2964202840709ce) (w 0xdb4125807f170e 0xf4c5fe41e58842 0x283e1ee8a1a89cf 0x21b2314c629171d))) (q (q (w 0x50250dcbfb036e 0x108c5fd4be58232 0x30060b280a897fb 0x1e82606c4111051) (w 0x1c5c4584c138c1e 0x1e9a458c7a3170a 0x1e7c3cb87a1124e 0x1a0c5238456982f)) (q (w 0x2032523c6970d7e 0x239c2b5480d845e 0x28ca615c7a10f4e 0xf744cf4a338732) (w 0x2c865908784933f 0x14ca616c8830d99 0x27c3924c3b87a2 0x2b1c6384c3d829a))))) (q (q (q (q (w 0x2ebe1da8bae9883 0x1162174c2e918bd 0x49c2434c4581ae 0x311e58c8084824f) (w 0x118a624c07f080d 0x3a61d1844101d2 0x59a625c49f1501 0x28e05280a3005a)) (q (w 0x2cba0b3c22f18ed 0xbdc1c74c559956 0x16dc2cb4c5f84a6 0x7660ec8b2898cf) (w 0x2302594c16518bd 0x181c52548c18c0a 0x2e3e3088b8e9497 0x2afa4a3c257128d))) (q (q (w 0x18145454abf8c1e 0x2b763078adc9517 0x169204dc60b0135 0x18444ea45a587d6) (w 0x566305815893ab 0x18a2317c6030c5d 0x180c45d46298c26 0x181630288c28c07)) (q (w 0x27c245dc60111c1 0x18242a046118c22 0x230e0af89ce8a83 0x159a0eac60f03a9) (w 0xfe44ae45678c26 0x1d160f6874487f3 0x241a256c60d0959 0x183409148e182aa)))) (q (q (q (w 0xdc4441837e8247 0x26e2e3809a86ff 0x1cda304c609116d 0x181c4d346018c02) (w 0x183630788f88c0f 0x23821fcc3a307f1 0xf9c4ab460f8c26 0xfac5a8461396ce)) (q (w 0x240c3c847378bea 0x238611286ec916f 0x10121d0c4d90741 0xccc34248f987ce) (w 0x240e1a88ace8d0b 0x1e843ce8b751155 0x2e8a483c7990f4a 0x11d623d84750212))) (q (q (w 0x6e24d3c5410f39 0x2c8c31549cf96ea 0x15ec46a857493e3 0x235629a854b1472) (w 0x52a51ccab90f35 0x1160968129008a 0x17ba094cc5b0289 0x22043ca4acf85ae)) (q (w 0x22063cd87930f4e 0xf6a5d1c04b0259 0x51c5974c5b809e 0x22dc3d24c5f829a) (w 0x1f263e487ac98e3 0x1e3263bcb811111 0x1d8c3d0874f05ae 0x1e363ce87910f4a)))))) (q (q (q (q (w 0x31ee5ec82031325 0xfea63ec2d11495 0x1e8237cc51f0df2 0x31fe3ca82398472) (w 0x38466548819102 0x15ec0db8574990f 0x31e07080c6991f 0x512648c5bb147d)) (q (w 0xe640dc4045808a 0x329e2238488993f 0x32ce2968b550a6d 0x256a580c3d51601) (w 0x10443e6495b87ca 0x10443e247cd8fae 0x32de1b38724996b 0x2eaa2c9c5b90b25))) (q (q (w 0x32f61dd839d081a 0xc2c01f81e903a1 0xb843d241d1861a 0xca44c44cc98ec6) (w 0x406e4ccf8eee 0x2eb429040018006 0x2f960648be48007 0x334603d802d14ed)) (q (w 0x23b62f488ed061d 0x1d3c39281cb0cb5 0x1a439f88d30f1e 0x133c2cf465b8f2a) (w 0x3a6141844101d2 0x167e1b888830cb5 0x167a32dc2391025 0x3a43ca87930bf2)))) (q (w 0x3a63cf836506d2 0x248a2cfc50b12b5 0x1e8a39fc7a3099e 0xee41fd4b5196a2) (w 0x335e0e5888899a7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1252030384833749003),(1,60150102410084754279964678472482504744),(2,220453289410566),(11,10847144907794660253719),(13,62870636630567371377090700),(19,13826056343),(34,544759510679549847462585991314),(35,15503081578),(42,114363102224523),(50,7674638263316085088392),(54,1094496220117393614),(55,38689020784402751794970641),(67,113261375783055),(68,1657386792527913033),(77,126456119214201),(81,515041091276016251770177159303),(91,105563586428961),(93,120407060594827),(94,4243142995755342577670),(98,1085487920612253835),(99,64987511238522682488291475),(101,8117409665079062012051),(104,121508719665298),(116,623995230677417861499212497039),(138,2139948428184489377798),(145,9335043359739870642208),(147,8117553791813754781831),(148,5111711971772808855189187672096916),(149,936862535503962257),(157,62871116281940435107168392),(159,9298276038911934242894),(164,1139544861982433437),(167,576511335945879578),(168,139104395862189),(169,596758434229817130051825942666),(172,544999332760715296),(179,72544183090809514660061227),(181,174243515532930815350438074963846827999279),(182,222104838832168),(190,13208413748962376736809),(193,8929206034605582499975),(195,747804643539490373091471999016),(196,1121523314097250473),(200,35737819283481),(201,1040455773166362759),(204,1089990971020664967),(205,313091682872998208164800610350533086134406),(206,4706088536082561923127191480107142),(216,4722884455657577693222),(220,188022327492678),(231,13355924648406880313355),(232,6368939076971017257972522568499240),(234,563016481458937935),(236,1085496717980688557),(241,1053939631262097546),(242,1085481322133446801),(252,1121528814138736847),(256,7674696810111240904840),(258,71333560125763489681875089),(267,1139543212715016365),(268,71335294263840300300902575),(269,11879637038),(270,109411771653782901061181479),(271,15772475506),(281,1842034374364004401),(284,131951059542065),(289,98967926202513),(301,7084346957107501006992),(302,1080969475833340078),(303,1080969475564880016),(304,8634112159971199967296),(314,36272091640008663909163026),(318,9187564043226314096814),(319,99517816004722),(320,1499194),(334,102266997989522),(339,120410550648986),(352,267427390608980068933149515790),(369,9150666050926625734784),(372,9187573055923462529205),(374,1121530463137489065),(382,1121530463137374361),(395,9335174031210683580598),(430,12766200854575686836250),(447,1441187618913386528),(456,26911342664),(458,3210111814629635276810),(459,1010260021273981789725478477834),(461,12619077196526933065735),(462,193522637078560),(464,98531328466168114862940166),(477,193522637176864),(482,72845455256526777952116878),(508,601711403165235841136890003606),(509,1504246261309063182),(510,1504246261309030414),(511,1504245711217672206),(522,9664208929),(540,34458149440711615975153682),(541,6937411062853300212681509058510927),(554,1558296054712582170),(555,188022327492630),(556,188022327394326),(557,1540278906820018198),(570,856711332602670283501880361034),(571,128657490829387),(572,1585337443753263136),(573,1558295504352788506),(586,8965694149300729634845),(588,224306613780509),(590,4575211414528975241244),(595,136903627636769),(596,68727262109756),(597,12322888959833657434129),(598,1042418959786412277015595376678),(599,124829265653053476420935767),(600,132503232118929),(601,72540161407894961882193994),(603,193522637176912),(604,193521630052369),(605,68727597850680),(606,576491542320398358),(607,3383424),(608,139104932995244),(619,8929210537655454359691),(623,108202698242195238399959087),(627,1058470171944542347),(643,36271648864101102147436584),(666,15772434602),(672,544997684231667760),(673,4132561623147929239592),(678,9187564045425672847533),(681,129206173671594),(684,16174653585),(691,544997681681334304),(697,119853948723275),(709,576524531696025650),(713,1121529913650462901),(716,9298276039463032750258),(718,9003105606938620502163),(719,136905372786909),(722,133056813555926),(728,7545373322991838050063339166851124),(730,921139219441970303187357696050),(746,120960977428619),(757,1139544862318485692),(758,136355885326525),(759,70376865300536),(764,1135009371148263485),(766,181972664418344),(767,3473536),(768,563016481593196636),(769,563013732679901276),(770,8388870173),(771,563009333223759931),(772,66528037625912),(774,7583948832),(775,6107439133),(776,34155991687204313848217632),(777,136905372786864),(778,213856219643910),(779,37783101309053563100954672),(780,216055242899462),(781,218254266155014),(782,213308745809960),(783,34456525915544702910005266),(784,222652312666118),(785,224851335921670),(786,224853617901608),(787,3449143),(788,34156139256653304165687328),(789,70374918848544),(790,3547451),(791,309519165923766794971811274812),(794,3318039),(796,155582103371782),(797,3318043),(800,3318049),(801,216057524879400),(802,218256548134952),(803,220455571390504),(804,3539072),(805,3187043),(806,132505044336838),(807,162181455118376),(810,164380478373928),(811,616566985867709920896671514656),(812,164378196393990),(813,8855085744100032872480),(814,1085496716772851885),(816,4722830383870988599310),(817,1139514067401695280),(818,3547439),(821,139103993299132),(822,26038927432),(823,13355929156955920621615),(824,1080969473349263407),(825,1697887849535553558),(826,4612172451171568713757),(827,3547447),(830,1121528814205796521),(831,3416379),(832,8966135548799832473746),(833,8590688288),(834,114852675792886373519155245),(836,11806479192865622130736),(838,11437819058456290058278),(840,8486470663288824971398),(842,3547457),(843,3440768),(844,15533194368767754649647),(845,26642907208),(846,3187015),(847,27179778120),(848,27381104712),(849,3318091),(851,3911088088881111302154),(852,73450582456316567458594962),(853,3318099),(854,111829881547431942942285874),(855,3408000),(857,3481935),(858,3514703),(859,22750593096),(860,1090000867430719627),(861,1121530463204679852),(862,3383639),(863,3449175),(864,3514711),(866,117659959230487),(867,3416411),(868,6936804533563976482933),(869,3514715),(870,3506304),(871,222108463186019),(872,8389353504),(876,34156139315207796238442528),(877,131954348523569),(879,616566985867709920896671506464),(882,3383655),(883,3449191),(884,3481959),(885,6125438744705404038538038238920710),(886,33853797224871843798065196),(888,3383659),(889,576493191252230170),(890,8523413684433464967302),(891,3481963),(892,32644945174223510810738702),(896,4132561623150076952620),(898,16980254908),(900,936862532081139847),(902,139102985822269),(903,968388282986668167),(904,1585335794150318160),(906,3121523),(907,3416435),(908,3449203),(914,12886081569),(916,103375628089504463476916294),(917,1040449725315760270),(919,38689574294820702671994959),(920,126455515504777),(922,563016481593065532),(923,1139547611298947260),(924,62870636635070971071570060),(926,7584055375),(927,76473745623142773930246258),(928,55616491349509745386070151),(929,103375185313601849316196424),(930,7383589410299977604659731608461344),(931,9187564043226314358990),(932,96718788228419618752167965),(934,8590589984),(936,6125867125761287662362824324538382),(937,6490985146439458115534816635379744),(939,562985691509047338),(940,131955220938833),(942,563012083009781840),(943,132502963167313),(944,1094503917571096749),(946,1116998272919207993),(947,11437499272096353927190),(949,864793943195303969),(952,139102986346675),(953,13356005721448724906026),(956,9150404801458388541468),(957,8671010166567827783815),(959,576524531696156754),(960,138553096110173),(963,544999333566218272),(964,9150404786065225777184),(966,9150666050926558773392),(980,1504246261309063238),(981,1080959577744744497),(984,4722659249284238802973),(985,8486484158686758821927),(988,508942496047685664),(995,9335142493365619548306),(996,9150449853955188408377),(998,1080977173152145472),(999,8634058124473125273682),(1004,896306371543924372040243961903),(1007,66528239034471),(1008,8486430115490425069607),(1009,508963935718998033),(1010,576493741612089370),(1011,133605830647955),(1012,601692661014597148005957599258),(1013,544971292731113504),(1014,108202661326179745518772275),(1015,94906432786908168847745050),(1016,16107814993),(1017,562985691509030944),(1019,72846488431801645016768544),(1026,9298276038914215903288),(1029,8120827936),(1030,111225787599529898595065903),(1031,1504264403250921542),(1032,968358042658816138),(1033,576496490458251296),(1034,783720353071489158),(1035,113813010653326),(1036,113813010899089),(1037,3449209),(1038,3088705),(1039,14020088512500852293692),(1040,28455182449),(1041,3383599),(1042,4722848401019082522671),(1043,1693419988130340967),(1044,563012083009585200),(1045,1630427866859126826),(1046,14020088508102268911676),(1047,4612194960923368480800),(1048,576510785451458589),(1049,4722884455657577725994),(1050,38690090808164962095530022),(1051,16107307089),(1052,37783101318056363772248104),(1053,1540294300586926102),(1054,1540278906819895321),(1055,8389361696),(1056,1117024664487215302),(1057,127008023109774),(1058,9187564045424129376432),(1059,4575283480919106191404),(1060,4575283480916958478376),(1061,11142297321521979711530),(1062,8670987639222433071242),(1063,11806425149669892284448),(1064,576487143736950822),(1065,13893157006),(1066,1040455773166624934),(1067,11142315338119512449038),(1068,11142671148878353784846),(1069,11142671185715952746510),(1070,1094477525801844870),(1071,34456378341592113233592338),(1072,11437526296992653131814),(1073,4722830383871055749134),(1074,14020088512500382261301),(1075,8671005660219421368459),(1076,1612398074918617126),(1077,113259361722383),(1078,1139543212648366288),(1079,16175046832),(1080,1139547611231568050),(1081,106115288629401),(1082,1085497266528592017),(1083,1581102),(1084,70376865202232),(1085,103914385932352),(1086,3514721),(1087,2892097),(1088,623994323392653745829706334240),(1089,1572993),(1090,986374640459989126),(1091,120407060603014),(1092,576493741612023834),(1093,4722776355519672352797),(1094,11142698173774585741350),(1095,1040449725382910154),(1096,120960977592474),(1097,139102919450778),(1098,4464621008333423632416),(1099,11806479223652350337056),(1100,3481903),(1101,4722884429816101527578),(1102,3416445),(1103,869296444989079705),(1104,1139547611231699122),(1105,96718788444595699669467183),(1106,2031745),(1107,139104395591825),(1108,8486340029205837258813),(1109,13208413754460270542886),(1110,986402131404865678),(1111,128650578813027),(1112,8929278100444950724658),(1113,8080394566547161645196),(1114,1139505824017891476),(1115,105565331071033),(1116,9150670557827942449320),(1117,4612231017210392838176),(1118,3481969),(1119,1139543212648317101),(1120,193522435358749),(1121,66498594717059124198318225),(1122,1040445877024596103),(1123,94905289007684416478355482),(1124,4722659247634904252433),(1125,6494024117452704669832),(1126,16175136944),(1127,64987400504012844940984455),(1128,932325396946477190),(1129,113809252556943),(1130,132506923581620),(1131,103916265439409),(1132,17833685210871661313736710),(1133,1918659564040838266886),(1134,32340684347767820887670790),(1135,138555109056627),(1136,277330306866150151540777033775),(1137,11142315338119445266446),(1138,8486466158039661658246),(1139,131957099831405),(1140,69823804979453883109982342),(1141,13208332681418425950255),(1142,316950432973831391612175204378),(1143,129207784136843),(1144,1058466322848465038),(1145,129207784038539),(1146,96718529974000387191210001),(1147,13577348635934461386769),(1148,130306021081230),(1149,1139543212648317098),(1150,1058470171944542378),(1151,139104060407925),(1152,1139544862318485724),(1153,1139544311153041589),(1154,139102919475402),(1155,108208011521560239842902054),(1156,139100838338653),(1157,139104060407989),(1158,1139547061408858332),(1159,11585073225236054728730),(1160,109411771653779054783848495),(1161,32644945066126123295170586),(1162,3416427),(1163,851282596369686674),(1164,1585329197416046624),(1165,1121529364297031849),(1166,1058466323049865370),(1167,1080943079768596527),(1168,56825306493165181198278796),(1169,9335174031210079535318),(1170,1094495120404332698),(1171,13577366650333239771215),(1172,7084252354570109820987),(1173,1117025214578606288),(1174,968389382498336903),(1175,4722852930459380867114),(1176,1914056233065988110),(1177,138555110105277),(1178,7933036814230610911367),(1179,576517382991372310),(1180,1085497817761079469),(1181,1558357077675171922),(1182,66496823744058005491163275),(1183,1058466322915647686),(1184,118209782145162),(1185,14698561690),(1186,11142090152090762821673),(1187,8892371075658583056529),(1188,4722848418613416312911),(1189,68725584314442),(1190,11806479192865420607517),(1191,1932092074401251350),(1192,1085497268139204777),(1193,13356005721448725102666),(1194,62871485144761566481203340),(1195,1121528813870252208),(1196,3357699280217284100102),(1197,16175136989),(1198,1040449725517127830),(1199,105561505374267),(1200,114363102093451),(1201,316947410585495395788709806112),(1202,4722884453457749270607),(1203,139103993348303),(1204,1855551773738754108),(1205,136902151184556),(1206,1657386792527921231),(1207,1585333594590093344),(1208,1035925232752582790),(1209,1121528813870252205),(1210,31131758528153741401669642),(1211,6125540257300004097690147737665578),(1212,8782600290678451883182326737420302),(1213,563013732679901244),(1214,8120926288),(1215,7711459685072970612876),(1216,114363102478471),(1217,16980541628),(1218,1035945575999725770),(1219,13577312604387052888111),(1220,11585257889863274291250),(1221,1121523315976364201),(1222,1121529913046130869),(1223,1044962122311319758),(1224,1040455772629557383),(1225,1139547611231781084),(1226,1058472370632261839),(1227,623997044361407791257462669479),(1228,136903560470711),(1229,129207382008018),(1230,8154253602084701175944),(1231,15772295338),(1232,1612416766616289350),(1233,1085473625149415592),(1234,132506990280809),(1235,1035894442332651568),(1236,12322934004626561294410),(1237,139102919475354),(1238,1121528814205984976),(1239,96718234826095207838384153),(1240,1499182),(1241,132504104632497),(1242,168776242905094),(1243,139102919016587),(1244,1035948325181456591),(1245,1139547061341700304),(1246,1842040971433844776),(1247,7674638256169058181256),(1248,1099011914909565142),(1249,792356585258758943291015036960),(1250,195164521971718),(1251,4206317070394803175430),(1252,4462645149058349939759838223540364),(1253,36574175471409690399072288),(1254,72846488431799445993488416),(1255,1540357530223042642),(1256,4722848400468722704410),(1257,32341865051987325881770024),(1258,96718677764131256539545629),(1259,120960976576539),(1260,1040449725516660871),(1261,576496490458316832),(1262,1139547061408899291),(1263,104580717400719211002290235),(1264,1139544860908806301),(1265,1540294300586926150),(1266,111829918476942290041921591),(1267,3911169165215450349574),(1268,1058466322848374941),(1269,869298643475431581),(1270,4722884447410435317786),(1271,1504264403250921486),(1272,1135026961455382560),(1273,1139543212648267957),(1274,66497856865312223794495628),(1275,118211594018951),(1276,129758144512221),(1277,129204227498030),(1278,12765664862997775466522),(1279,139104395559032),(1280,1139540462862172328),(1281,139104060145821),(1282,1666456664415027250),(1283,4575296993365108031528),(1284,132503232192657),(1285,1085495067505336465),(1286,10201727009),(1287,914318695018381448),(1288,1139514621117661341),(1289,936862535234707471),(1290,986374640459923590),(1291,132506923581659),(1292,968389381894381703),(1293,1139543212648169641),(1294,58035302359057819988443286),(1295,8892199941622528737425),(1296,198465338834984),(1297,1414190210337841178),(1298,576496490189815840),(1299,11142887295272188502030),(1300,11142887365091176865806),(1301,1094504467595583709),(1302,139104932995253),(1303,63475173277808086433841299),(1304,1089992070801309898),(1305,103367400792108542871592982),(1306,1139543212648177852),(1307,139100906021032),(1308,16913219616),(1309,129207784677578),(1310,8560329705972183711912),(1311,1139544860908757149),(1312,132506923630737),(1313,3022976),(1314,8670987639222433071259),(1315,8080367529001981575190),(1316,1139539913106604205),(1317,11806479192865622130720),(1318,1094495670428213395),(1319,13208386729564038815782),(1320,1139540462862344349),(1321,1139531664957087853),(1322,1139547610493149365),(1323,1121523315976298665),(1324,1085497266461343889),(1325,1612416766616059942),(1326,1139539913106366621),(1327,129758144053347),(1328,1062978719843696715),(1329,139100905865373),(1330,1062978719373934731),(1331,132502963200081),(1332,1094498968963309715),(1333,1139547611231781083),(1334,1058466322848104590),(1335,139104597278893),(1336,15906595026),(1337,106115557032093),(1338,1139547611231641815),(1339,53199119357155448965939336),(1340,1139544862318100653),(1341,1139547611231822044),(1342,1090000317608321238),(1343,62870636662092568835793031),(1344,1089992070801309903),(1345,1139544861915488429),(1346,8929282601847367581903),(1347,120410080518298),(1348,13651153627726985224245),(1349,193522435842080),(1350,1085494517749383337),(1351,8892123365033888587912),(1352,9150666051479267508390),(1353,139101174472872),(1354,6368958884011645846577117779017768),(1355,66496823744058005826723980),(1356,136904768463029),(1357,1612398074985767010),(1358,819750800968704143),(1359,36272091640020210794766388),(1360,1094495119531794579),(1361,129206508986510),(1362,132506722107595),(1363,1121528813870309583),(1364,129206576603334),(1365,8707921672960638042284),(1366,1121529913448865973),(1367,9335137998015349399721),(1368,576519582752784426),(1369,1666430276136091730),(1370,1044962121035997319),(1371,1040449725315375251),(1372,16912179232),(1373,130306088231110),(1374,120410415964302),(1375,1585329197415661585),(1376,34456525915544702910005271),(1377,1540350927046369350),(1378,139104597287100),(1379,139104932995265),(1380,139104395952316),(1381,9298280542513306992820),(1382,139104597410001),(1383,576527280541982745),(1384,1139544312226742453),(1385,34456636623030742931537938),(1386,1950089428668301334),(1387,1139547611097432272),(1388,136355549880497),(1389,37783396502006285545832488),(1390,193521630437408),(1391,32038674276311596202786826),(1392,1094503917571096746),(1393,114852675792881974466011165),(1394,118211392684167),(1395,930968692939103469410059976756),(1396,1558295503815794717),(1397,1098979471732318311),(1398,8523413693231168536710),(1399,1747432393037717551),(1400,1819489987075645487),(1401,129206509232273),(1402,932356186829086859),(1403,139104932561077),(1404,120960977551507),(1405,8117414157133615882380),(1406,70427603630808318149271692),(1407,139102986313901),(1408,120410416062603),(1409,1896081971362013287),(1410,1121529913046163637),(1411,1139543210836074669),(1412,1531950),(1413,129204025663563),(1414,129207784579274),(1415,59822521210098784730594229708680224808),(1416,11437499272096421175334),(1417,1044962121573064870),(1418,124258908258418),(1419,10470162465),(1420,127008760782983),(1421,1121528813870399654),(1422,11585118260682304167978),(1423,8634058074443668545626),(1424,916146356987535491015058538524),(1425,16913219677),(1426,13355924648408021327914),(1427,2744448),(1428,869298093518168209),(1429,139104395698349),(1430,10469515297),(1431,12886179873),(1432,1139543211641249949),(1433,9335169527061702738093),(1434,213862662881379),(1435,134155586650226),(1436,8523328107792261324935),(1437,121509995208902),(1438,1139539913509134509),(1439,1139539913509036205),(1440,1121528812259319953),(1441,990912328102273181),(1442,68724845707293),(1443,9335137998015349260457),(1444,4237642543515028428393852329292736487647207468),(1445,12322906976431257542726),(1446,73450730012249808406995078),(1447,75264524642109965081100456),(1448,1139547610761625714),(1449,1139547610761887858),(1450,130304208887976),(1451,132503232192687),(1452,1085496717980590253),(1453,990912328102027403),(1454,515037464498629473723766415502),(1455,13577348635934797389872),(1456,4169342502613838889009),(1457,1062978720179503218),(1458,139104060317884),(1459,1121528814205984944),(1460,103366515276324964273307654),(1461,8117553796211801292946),(1462,213310893596689),(1463,9335169527061367193780),(1464,131951059410991),(1465,1117025214175772781),(1466,126457662332999),(1467,9298280542513239957673),(1468,11437499272096421175318),(1469,1139547611231748280),(1470,869295894763380881),(1471,121509995208846),(1472,85768014356507),(1473,1630433370859986986),(1474,3408064),(1475,1085495067438088337),(1476,133605361377434),(1477,1116998272918356000),(1478,869298093987987513),(1479,11806425149670160719904),(1480,11437247068317056942099),(1481,1819518574713471015),(1482,6936696433977169445009),(1483,105556874756128),(1484,13651153631026661310514),(1485,109412398870107956040917039),(1486,4868293345967603203088656224075916),(1487,12322934004626561294350),(1488,9335137998013805895825),(1489,981886983751221391),(1490,222659493994568),(1491,9335169526511208628397),(1492,747805852612901954708832616486),(1493,224308761436232),(1494,37783396502000237560561704),(1495,36271648864106050285371436),(1496,297139765457171046425019449388),(1497,1842038771873669164),(1498,4722884429266077171738),(1499,63145794043468081231188187460934246448),(1500,11142342363015744405542),(1501,6125540256393235927987932551790632),(1502,13208337187768711438383),(1503,1914089222441812010),(1504,12987070839973459787793),(1505,1058466322915647623),(1506,15975961310911032279054),(1507,1121530463808970936),(1508,139103993192618),(1509,132506923425962),(1510,129758144454826),(1511,132506923524266),(1512,8966135553199758000274),(1513,869298644347756697),(1514,4612104892778641981480),(1515,1558295504352665629),(1516,1139547611231649980),(1517,14314948153214964662301),(1518,121509928059022),(1519,1558361475654434842),(1520,13356465085861937504303),(1521,1612416773058781222),(1522,56826413324833400894414988),(1523,1121528814138876049),(1524,1085495067438227601),(1525,11437526291494759424041),(1526,2176963526717933445159),(1527,1010267275124060900622499700743),(1528,61479310120983581885907971940762877992),(1529,9335174031210683621558),(1530,8195009592078595304595239553302568),(1531,11142099159290017587238),(1532,950361788171845811),(1533,1139543212648169648),(1534,1139543212647907473),(1535,37782363281649782474809391),(1536,62871263855890825760309384),(1537,129206173704365),(1538,11585037196439035723823),(1539,1139543212715114672),(1540,100615582834826),(1541,1139547611231387805),(1542,563012083009577008),(1543,33798608172834084745915700856586253414964740284426),(1544,2877773149089082458118),(1545,1966209),(1546,7261399777570449922909246547361830),(1547,13577938677313427849320),(1548,134154512908402),(1549,1711436585662898236),(1550,108202661326189092844003375),(1551,1121528813870096557),(1552,129206173786285),(1553,131945757810735),(1554,1540340481685938263),(1555,316947410622438421332469669935),(1556,139104933027954),(1557,111230473644551595707138096),(1558,3506368),(1559,76472675437228434505547921),(1560,4612104892779514535976),(1561,119859250946183),(1562,4787193425973211648683455378858124),(1563,55617266144289887205113992),(1564,76472675473257231524511897),(1565,129758144053387),(1566,7084342435913606955041),(1567,26297014516404308202872842),(1568,136905372475521),(1569,127556637737062),(1570,1540278906014588953),(1571,8523413671236775043210),(1572,936862535235526801),(1573,1139543761330290895),(1574,1022572930636017774983180320847),(1575,1693419987324641335),(1576,71032730817082911062605962),(1577,1139540462795194525),(1578,9335038905077034336289),(1579,111829881506892948957519927),(1580,7674566190327541407759),(1581,1053962173398212751),(1582,109416420237789229218226223),(1583,8117432186925086769185),(1584,1824007880823758854),(1585,752700490988200218579823820816),(1586,936862535504150543),(1587,1139547611231699154),(1588,981890282352779328),(1589,108203104088588605979025455),(1590,1139543762806513837),(1591,111834936590322284357967927),(1592,136352328237113),(1593,139104597057717),(1594,11142887365099632590862),(1595,5755960661781489606698),(1596,13577938607485915627568),(1597,1139547611231649965),(1598,96718677800160054364004384),(1599,131954281414705),(1600,10470228001),(1601,127558852329543),(1602,76473450479738993033724076),(1603,64986551913254707258335368),(1604,8154226577188200743051),(1605,8892371093253319565457),(1606,9150666051479267893455),(1607,132506990543017),(1608,1139544311152943261),(1609,9335169527061300125869),(1610,120410953375858),(1611,132506654875817),(1612,7121271971551621914777),(1613,1040455771018895529),(1614,7121285486749087408281),(1615,1540287703248683087),(1616,109412029908191688335450154),(1617,14020660469653528346684),(1618,8486484144393913065499),(1619,8929210537655118545042),(1620,1094495670428688586),(1621,1139531116342124698),(1622,1117012562409136157),(1623,119857236893723),(1624,12886147105),(1625,1058470170803470504),(1626,1080966170586767418),(1627,11745230881),(1628,76473450479738993235148974),(1629,1058466873409659027),(1630,15054128501592961966112),(1631,14020088508102268903484),(1632,1499200),(1633,1139544860908814445),(1634,1058460275534078091),(1635,455612715245090992391564951686),(1636,136349642924089),(1637,55616380669045303061651592),(1638,626446022704158281875865084041),(1639,11585257889863609835570),(1640,435807790716356108556700885127),(1641,12322906976431257542670),(1642,9335169526511544615120),(1643,4722848401019082498074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x279266cc2551519 0x1c5c33f890f0e1a 0x33761228b4699b7 0x196e441865b0f29) (w 0x97a66fc22f0ad9 0x2d3212fc1fd0142 0x2fdc30e4b4d8012 0x2fde16482cd15de)) (q (w 0x33860e480710cc1 0x13725c8c0d91721 0x21aa671c1ab0346 0x1f9a672c06910a6) (w 0x325c4d14ce7899a 0x1a2c15886889347 0x72c25f882510a2 0x13143e04c978656))) (q (q (w 0x72c4254ce98f86 0x33b635a83fe99d7 0x1a5c28e86e71839 0xe6459383ff0cc2) (w 0x10f621e89f687ff 0x2d3a28ec54913f1 0x27e658d8b67035a 0x21b2677c1bd0065)) (q (w 0x123c4be4cf1946a 0x104c0ab874c99e7 0x33d61b28cb082af 0x15ba54dc4f51535) (w 0x17f41e04a439486 0x88c51243c183e6 0x33de1b287248bfb 0x1e743cd86ad0f3d)))) (q (q (q (w 0x1e9411789a699f3 0x308c51249a78f42 0xa7c56287709847 0x16dc39b47718546) (w 0xf941ef89808e6f 0xf9c1f08980958b 0xa2c2db8ac50be2 0x1d3a2dbc0090ee2)) (q (w 0x1c943d587a10fc6 0x13d42678b39178e 0x33041b285d71382 0xf241e382ef06da) (w 0x1f8e3f987a68ee3 0x1f8c3df86d10f95 0x1f446180a28fc7 0xd7a051c223123e))) (q (q (w 0x105462f802d0402 0x15d405187e3029a 0xf8c61987710ba6 0xd944c083c707c2) (w 0xdb42db878f1982 0xbbc162827b06d2 0x220c3a640a381c6 0x107c1b287250816)) (q (w 0xf2442640a38146 0x317c11187e28403 0x26041f083e30af6 0x134c4c88515083a) (w 0xda46198cc106ca 0xf244cf89808ee3 0xa7c0f085d70ee2 0x2a040b881730546))))) (q (q (q (q (w 0x1c00480a30516 0xdb407182c50b6e 0x28e562836905de 0x28c014802310a5) (w 0xd944418c228147 0x1f1c16242a38f1e 0x101c5ec80290b6f 0x1d34341840b0916)) (q (w 0x1c2400483651106 0xd94441874d0816 0x8401185b68053 0x1a0c245802917b2) (w 0x241b288830646 0x1ee43d0402986d2 0xcac01487a68b6f 0x1e3c66082810b6e))) (q (q (w 0xb1c151402986da 0xa61b68cc10052 0x1e9a140c50b1569 0x8442942a39496) (w 0xe9c4294021874e 0xb1c30887a08e13 0x16540518cb1058a 0xf1c4c084810816)) (q (w 0x10f43388cc1158a 0x1e3c010870900fa 0xa044c8836506da 0x8655a819509ea) (w 0x13d44418a430f41 0x1e3c338893f0816 0xd9403e82810106 0x134c55a83a711e2)))) (q (q (q (w 0x60a010c9910042 0x654003894107f2 0xfe605184688107 0x8614080210106) (w 0x30cc067814301d1 0x133c4c98369131a 0x2aa41f083e30892 0x11941ef8169078e)) (q (w 0x24b4572870f1302 0x241fc80eb074a 0xa420e802106ca 0x33d423280a28043) (w 0x283c49a40218042 0x534016807d083e 0x20e1738c368053 0x8467b802908cd))) (q (q (w 0x28e20e8c8e8053 0x33d2067c0eb1259 0x15429940298052 0xfac2bf40e987ae) (w 0x15402b40eb87ca 0x1e44b083cb00b6 0x18ac2b2860680ab 0x49c006405b8fe6)) (q (w 0x8bc512412795f2 0x13b40dd8a9082d3 0x1a842d685ee8377 0x12fc345837b137a) (w 0x12fc383856b0a02 0x213c43f8adc8503 0x1e9c3ae87a085cf 0x245c2f6859a87f3)))))) (q (q (q (q (q (w 0x15ec10c81e08c23 0x2f2c1e4854b0cba 0x11042ce4219883a 0x138c05f84628b3b) (w 0x2f422cbc5970b36 0x1c8c2d8427b84f6 0x1d5c11985830b37 0x1bdc29d8b1d0a42)) (q (w 0x25ec324862d1042 0x8cc2cd45b18656 0x160c54f856a8467 0x2c7429087570b62) (w 0x18b441086f7117a 0xcac4bd844f0c92 0x274a2c1c53b0c0e 0x15ac1668583076a))) (q (q (w 0x208445e86891052 0x25ec22786490d2a 0x160e29d86070656 0x10a624984291291) (w 0x28922cdc4e718a1 0x272216ec22905ba 0xe6422c45b182be 0x19c616b82bc8cbb)) (q (w 0x2fea350c2f50559 0x6b42784709946a 0x17742c4475d836e 0x9ac217858c8ee3) (w 0x1bf437f86150d36 0x6a42b18547140e 0xecc01e801503e2 0x1994527821510a2)))) (q (q (q (w 0x1c5c2ff86e90c92 0x9ae2628ab10d5e 0x25ea217c3350e69 0x2c9c5a5469b8b46) (w 0x1ea425a84548dfb 0x1ea6246866c8dff 0x255239bc7370f45 0x1f1e20f885300c6)) (q (w 0xc2a18bc3170f45 0x1f8e1378b110412 0x162a48fc5390c0d 0x24b61378bb513ae) (w 0xe7249ac80b0f49 0x99c46e460b8c16 0x2ab4269494184e2 0x25561b2850b04fa))) (q (q (w 0xc2a4c8c9df0f35 0x161458a499391b2 0x31ca2c2c4270986 0x28ac3d149c98b76) (w 0x275e1b18aaa93a7 0x304a4efc48b19b5 0x1e8a441c8831882 0x287c506487190e2)) (q (w 0x220c4524a1f829a 0x22965a687a29107 0x31c43ca8239172d 0x15bc1bc88788473) (w 0x12fc3838501081e 0x20e45db440f9106 0x220c1bd82db05be 0x1e9c34487929457))))) (q (q (q (q (w 0x220c4514a9f8f2a 0x2c9e4418a429147 0x69c13782c903a1 0x2d2e126886a9673) (w 0x239a5a6c4cd0b25 0x16243d384c31556 0x14e42eb85a10b7a 0x1fc4521856d09ea)) (q (w 0x1a5c38c82070f42 0x1e4413782f31106 0xd8c3c984bf0e0e 0x2c9a179c88306ca) (w 0x9641794a438822 0x21ac3d18b4b0446 0x2d2e2d085ea85e7 0x220c56789090d05))) (q (q (w 0xa2e2c0828a9213 0x1e8a2dcc5b90f45 0x13343d145bb8b76 0x17062c085c0899b) (w 0x1e8a2e1c5810b85 0x1604269485d90ba 0x16462c887a289a7 0x1e8a2cac5950f45)) (q (w 0x220c1c0458f8b1e 0xdee441837a8703 0x1122144c5810511 0x220c1ce44498b02) (w 0xeee44183ba873b 0x17422e7c8830b9d 0x220c2e545d19106 0x173644185cc8b97)))) (q (q (q (w 0x1e8a223c581088d 0x11043d144438886 0x15b6441856c8883 0x178a2b4c8830ad1) (w 0x220c2f445e39106 0x15ae441856a8bd3 0x11e22f2c8830bc9 0x220c25b44799106)) (q (w 0x179e44185e6896f 0x1e8a146c5810519 0xa0c3d14285850a 0xdf6441837c8507) (w 0x1ae22b7c8830add 0x24943d146b98b02 0x13462c084d0924b 0x12f2341c8830d05))) (q (q (w 0x160448644bd9106 0x12fe44184be921b 0x19222f7c8830bdd 0x220c34b46499106) (w 0x1abe44186ae8d2f 0x17fa366c8830d99 0x220c4a445ff9106 0x1bce44186f29293)) (q (w 0x28c253aca750f45 0x27043d14a318b02 0x2a8655087a29383 0x2a124b2c88312c9) (w 0x29343d14a858b02 0x258e4418962949b 0x1d32354c6a90f45 0x2c143d1474d9106))))))) (q (q (q (q (q (q (w 0x6c644181b0960b 0x1dfa4cbc581132d 0x22843d1477f9106 0x5ae441816a9143) (w 0x1ec22ccc5990f45 0x220c31547b19106 0x2cce2c08b328c57 0x2dda5b7c58116dd)) (q (w 0x2dec3d14b778b02 0x1a0634087a296f7 0x1f92535ca6b0f45 0x1fa43d147e59106) (w 0x2e243d147e99106 0x209644188249713 0x1e8a409c8831025 0x302c3d14b9797b2))) (q (q (w 0x26364c687a2976f 0x20c25e8cbf30f45 0x2b843d148319106 0x20ce441883295c3) (w 0x1e22428c88310a1 0x220c43147899106 0x2226441888890c7 0x20d25ecc883184d)) (q (w 0x1d843d148359106 0x226e441889a8ec3 0x324a402c5811009 0x16044ee4bf38b02) (w 0x222e441888a93bb 0x21e2605c58118d9 0x220c57148799106 0x29f62c08a7c95c7)))) (q (q (q (w 0xb8a464c8831191 0x29a43d142e39106 0x16962c085a494d3 0x60a0ccc5810331) (w 0x160426b41838b02 0x1f9e3f387a289af 0x1e8a037c88300dd 0x220c330406d80da)) (q (w 0x270e44189c28cc3 0x1e8a609cca90f45 0x220c0a744ad895a 0x1f3e44187ce829f) (w 0x12563d188830929 0x246a09fc581027d 0x220c4f6491b8b02 0x28964418a2493db))) (q (q (w 0x1d424bcc88312f1 0x248c3d147519106 0x308e63387a29247 0x2ed253dca7b0f45) (w 0x220c3a44bb59106 0x1d4e44187528e93 0x1e8a49bc883126d 0x220c5584aad955a)) (q (w 0x24be441892e9563 0x1cba540c5811501 0x220c523472f9106 0xba617487a2948f) (w 0x2b2a2dfc5810b7d 0x220c6154acb8b02 0x30ae2c08c4a984f 0x162a458c5811161))))) (q (q (q (q (w 0x220c342458b9106 0x30de2c08ca68d0b 0x1e8a620cc7b0f45 0x32443d149039206) (w 0x164e2c987a29897 0x27424edc88313b5 0x220c47649d19106 0x2b3e4418ace91db)) (q (w 0x27c2628c8831979 0x220c63b49f19106 0x31b64418ce098cf 0xb722fec8830bf9) (w 0x16743d142dd9106 0x9ee13d87a28b3b 0x1e8a639c88319ad 0x165c3d14c7799ce))) (q (q (w 0x184630887a28b2f 0x16a0b4c88302d1 0x220c1ff405b9106 0x160e441858287ff) (w 0xa0263dc88319bd 0x220c64b42819106 0x55e4418156991f 0x10a2119c8830465)) (q (w 0x10f43d144299106 0x9ae441826a887b 0x24b237ec8830df9 0x2b443d148839106) (w 0x27264e487a2925b 0xbca3d1cb4d0f45 0x57c45942f38b02 0x22ce2628b248b03)))) (q (q (q (w 0x276a568c5390bd1 0x13145df4b25859e 0x133c4c64b4d8bfe 0x6c43e04bbf85d2) (w 0x20dc2b64c918f86 0x22bc3374c938f42 0x51a64bc79d0f3e 0x15aa653cafb025a)) (q (w 0x1eb25d7c56d175e 0x32a63e187c118d6 0x1236246841716c1 0x12320a4c55b0291) (w 0x276c3a68683064a 0x31ac3d7448d944a 0x2d8638f85b48ab7 0x156e3e9855b0fa9))) (q (q (w 0x17ba65ec26f13a1 0x10ba66bcc190b42 0x127c518442f8936 0x1afc34b4cdb879a) (w 0x4040504cdf9076 0x339e0fd835e99c3 0xe3a152c2a505fd 0xf345a142ff90e6)) (q (w 0x33de247862a99eb 0x1a0a67dc2d10f49 0x94412784a5016e 0x30a42f6848b180e) (w 0x127c59585f68bdb 0x1e243ca4cfd8aae 0x340624583ba99ff 0x2dc681c4bf0da6)))))) (q (q (q (q (q (w 0x2cae5958b329a0b 0x1e2e3ed81550f15 0x341e0b9834b16dd 0x301a684c557180d) (w 0x1c94685c557049e 0x34341288d089a1b 0xd6c1aa8b2e9a13 0x12945984d099a12)) (q (w 0x2d9c1208b4e9a1b 0x122c315424182de 0x34463f587949a1f 0x17fa689cd030bed) (w 0x345e26e8d158dd2 0x16d2685c3551a15 0x189438f86ef161e 0x2c3e16482cd0c8e))) (q (q (w 0x17f44ed8323180d 0x79c2ec855f161e 0x1c643738d090aae 0x8a460a45fd8d2e) (w 0x17cc2e9895a9a33 0x17f4674834b0bee 0x134445f85c70aae 0x1eea1a5cd0b0f2a)) (q (w 0x341c3e4832313b6 0x1e722fec5571666 0x342415785fd0696 0xca444d434b9a16) (w 0x17f665287830fa6 0x70447d8b1f161d 0x243c18582d1021e 0x17642af83290e92)))) (q (q (q (w 0x9bc2688d0903ce 0x1b9c324862d0d2a 0xd2c2fe86970e32 0x1e5467e8d0d1a16) (w 0x13143c2410f9a16 0x168445f8b208e93 0x2c3a3c1c5570be6 0x276c47d82d10e92)) (q (w 0x1df43c1832303ee 0x1b9c38c85fd021e 0x13441a5826f0d2e 0x34240f385d90abe) (w 0x43e67e8d0b1a1a 0x204c3bc822316cd 0x33c4269434b93b6 0x155c120850b183e))) (q (q (w 0x173440e837c8483 0x43c1208b2a8bfb 0xb442fe410f855e 0x904656834a8483) (w 0x33f4157862b18d2 0x13d46858d0d1a12 0x2e9c2bd840b0aee 0x2c1c5a842418aae)) (q (w 0x90462083e50aae 0x43c2f64241821e 0x9040fd85f70be6 0x21f423c410f8aae) (w 0x7ec10b42418d26 0x43c2d0855714f2 0x342c1288d04821f 0x34342fb83e50af6))))) (q (q (q (q (w 0x43e2ab810f0646 0xae210bc2490e11 0x2a200bc2bb002e 0x229a124c25100c2) (w 0x2cbc58b82bb84b2 0x1294640434b894a 0x262424f879a88f3 0xd8c3c983230aaf)) (q (w 0x18b42ab87928bdb 0x2f243cb45578c92 0x5fc15f45fd8cc6 0x1e7c0e085fc8cc7) (w 0x155c09889d1176a 0x1ddc178838f0446 0x1e84324862d0bda 0x1e4c13783670f1e))) (q (q (w 0xd943c8834b06c6 0x4c60a68479165e 0x60426981bb0f39 0xbec5888bf302ee) (w 0x5d4126838f058e 0x18b42f68b290262 0xd9c3c786490cee 0x1e441b1879304de)) (q (w 0x5341a58b2f06ca 0x327a098cb1708f2 0x1af42088c4d089a 0x1aa43f38b888377) (w 0x155e2a48a6a88f3 0x17b6215844f0efd 0x1ea434e84310e85 0x1a7612586128bfb)))) (q (q (q (w 0x41a354c2d70975 0xb441be402f805e 0x1d0e218858a8d7b 0xdee324869506f5) (w 0x1d262fc89290fb9 0x226c4f685df0b15 0x1aba3bcc26f0862 0x1e0e416877d913a)) (q (w 0x74a3c2c53b1699 0x122c48c47a983da 0x22fe1118862903b 0x1c92487c36713ad) (w 0x1afc22b48d191a2 0x1e6421384578d2e 0x1e6248cc45f01a6 0xf2c326445788ae))) (q (q (w 0x1f140b487ba9253 0x12402981429313 0x253e4a786cc8093 0xdfa49ec15f1279) (w 0x17e43dd49d78f56 0x5840a145f98e92 0x29e65b88c928e93 0x2c1e59186030f4d)) (q (w 0x2cba58fc4f5164d 0x5a2024c14d0092 0x2c863d0879518e2 0x214a595c3d51159) (w 0x6043b3446188c2 0x189c3ce87910f26 0x223c30887678d2e 0x5043a4897f0686)))))))) (q (q (q (q (q (q (q (w 0xf2c3c7816106ca 0x12c23043cb80be 0xd9c07c84650796 0x3b407780d31232) (w 0x30621e5c365000e 0x1141ab89171266 0x112308c36500da 0x27c1f2825313d6)) (q (w 0x12c02f8b7d0142 0x157248cc11d023e 0x1141f8835706a6 0x27ac24584b693d7) (w 0x1344366887d0a6e 0x2102212c759084a 0x1441f58c3b09a6 0xc8c44d879293d7))) (q (q (w 0x1e4421289eb008a 0x42402f83650c22 0x474028811f00a6 0x14e23281611232) (w 0x15c32481c11789 0xd9c3c7808710d6 0x109602f874907be 0x5d421282531801)) (q (w 0x5044bf834f06a6 0x3f407d805f00a6 0x3bc013845f01f2 0xd9400380ed02c2) (w 0x112403640538796 0x17c644814681fb 0xff43f08212884b 0x1b3432486b50cca)))) (q (q (q (w 0x1846137879288bf 0x3dc022806d097a 0x23323f0c0d3058e 0x19843ce491984aa) (w 0xf4429981c10f22 0x1d9c2cc497f8a96 0x2a3c435897f099e 0x119448c850d037a)) (q (w 0xd8c143838f06ae 0xd940b882f704aa 0x9561b3878f02c2 0x52c35c811f00d9) (w 0x145c02f86f50282 0x1c2b8802708ca 0x17c0a54027819a 0x5d401380cd12b6))) (q (q (w 0x5841b28c99049e 0x1e42013ca7306ce 0x1740a0811f0fc2 0x9c07b887306c6) (w 0xf2c029825514e6 0x1c07780ed02c2 0x2044013c0d306ca 0x17649c88b880a7)) (q (w 0x28c2076c4a101f9 0x2a9420240ef879a 0x18541968bda81ef 0x9bc086810b104a) (w 0x3f60bc817f197a 0x1162127c0d70ce1 0x13d4621425581b6 0x21e40bb839309b2))))) (q (q (q (q (w 0x1d8c16b824f188a 0x1b3436086490cee 0x1e5463f837e8797 0xf2e1e5879889b3) (w 0x2892286c45d075d 0x25544d14517856a 0x46c0a2459996ce 0xc8c38446718942)) (q (w 0xb441c086bd0446 0xf4c1d1864c8ecf 0x1524553890c8fc3 0x22e60f58ade9023) (w 0x2d8a48cc3e5111d 0x1b453d493987ce 0x25fe211857a92ab 0x268e1e98b0d1785))) (q (q (w 0x15162a28bb30e05 0x281a440c8371101 0x27ae0f8822f0452 0x28c603980710c29) (w 0xa4e149829b0e85 0x2cda28ec51d13e5 0xd6c10249f38b42 0x147628e88d4840b)) (q (w 0x323256fc41f1989 0x69c54a4b0d88ca 0x1a54316837f06fa 0x14163778504952b) (w 0xc2a377c0631241 0x128407749218646 0x23a42138a0496c7 0x93e0c0824e940b)))) (q (q (q (w 0x19225b3c441018d 0xdac0f24ad595aa 0x9e005802683cb 0x6e25d3c44912b9) (w 0xf542048bb38726 0x1afc0258799084e 0x1ec25e2cc950d2e 0x1d3c3c98777045a)) (q (w 0x1ec63c78b2f0f2a 0x1e4c3d3822d0fe5 0x1e541b4878f0e9e 0x2043d884a311a2) (w 0x2c00380c5115a 0xf54243836906ca 0x2f6e5808b2e8f63 0x275c345882318e9))) (q (q (w 0x22b403480790f56 0xdb42fc83eb01d2 0xda44db82a71602 0x121c6608bdb0f62) (w 0x2daa3d5c36507aa 0x47c0258bc517ba 0xf5400583690f56 0x208e1d189288f63)) (q (w 0x1e543a7822d18e9 0x20432486650f1e 0x24a6062836500d2 0x26de1ea841d0809) (w 0x1dda494c3691252 0x14e43d387930cea 0x258435c80b70816 0x208c26b8c37023e)))))) (q (q (q (q (q (w 0x31449484e709a2 0x1ec41b283d50016 0xd942db8794816f 0x1e3c05b85b6818b) (w 0x1e541b285f906da 0x2c041b28b2f06ca 0xc8c06240b786d2 0x258447c841d16ca)) (q (w 0x2dc1b283d5165e 0x1eac025811f0f1e 0x66c2fb40b786da 0xdac24f88f91216) (w 0x2dc0288367023e 0x20400383d50e56 0x324444d8790818b 0x1eba0cdc39302ee))) (q (q (w 0x88c40987bb1136 0x1344273819b0442 0x3142fc810915ea 0x1441b38b2f06d6) (w 0x2041ea872b016e 0xf9460940c5823e 0x2041ea8405018a 0x31604083d5115a)) (q (w 0x204202841f0cb5 0x47c2fc8b2f07aa 0x101420e8367024a 0x29aa0cdc3d50102) (w 0x10140cd83e71856 0x31606283d50102 0x1074202841f0471 0x2cbc1ea8081080a)))) (q (q (q (w 0x2dc062811f06ce 0x2061ea8081115a 0x1e543d389d50eed 0x1f0c63e8800818b) (w 0x66e40187b70faa 0x1e92110c8370c55 0x1e843a7879d11ee 0x2dc441b8c788473)) (q (w 0x2c5a26bc7a10f3e 0x16de59580791602 0x1e9a03cc07916e1 0x122c2db8893107e) (w 0x14ca2dbc3d5090e 0x12c02883d511f2 0x2d143d346b98b6e 0x12c4db472b8eee))) (q (q (w 0x4422c47ab8b6e 0x8ac3cc88d9073e 0x214423c81ef0d82 0x1bcc63986cd0cc2) (w 0x1e840e58181197a 0x1e443cf879d0f26 0xdc35c87ab099e 0x424040878f016e)) (q (w 0x2c5a01bc5b7024a 0x16dc025811f157a 0x1bce38b86ae8d73 0x109c48286750f4d) (w 0x130c29c86f30b1a 0x9bc3cf84e70a66 0x424040878f197a 0x1ae4202840b00a2))))) (q (q (q (q (w 0x12c1ea80b70f22 0x4943c9811f0eee 0x23e42fb40518b6e 0xc8c19a87a7093e) (w 0x1e4c028804718e6 0x424040878f0eee 0x12c01b8125023e 0x3201bc3d50b6e)) (q (w 0x283a028c0371976 0x34545274081805a 0x152c0748218816f 0x2f7c58a40e9883a) (w 0x73e1de81ce824b 0xc36185803f0619 0x321decbc300a1 0xd6c0a543d5918a))) (q (q (w 0x12ec21d44e780c2 0x1b3435a86c118e2 0xc454745b799e6 0x9143928cb1165e) (w 0xdd41854245829a 0x1924313862d16f2 0x2d3233ac26f0d2e 0x33b436646b984d6)) (q (w 0x77453247ab8732 0x1ebe25d87a683bb 0x1ec624585f71645 0x2b723dbc4650ec5) (w 0x24243b148238da6 0xd642528ac891ef 0x48e24581229253 0x18024dbc2571519)))) (q (q (q (w 0x8f439249d5891e 0x46c48e423d847e 0x2fa43d0423f887e 0x275e43c860909ea) (w 0x107c38780350151 0xbe44b58061049a 0x2aa201ac14d141a 0x13cc2698a4f883e)) (q (w 0x5dc0c0879d0746 0x3cc15f4a65941a 0x19dc079c26f1622 0x2b42532ca650c92) (w 0x14cc191887b1646 0xe3c11f83c91792 0x218c47182230f3e 0x15403488d303c2))) (q (q (w 0x2df41b8841f0f8e 0x12fc399879d040e 0x306211fc6490cca 0x8fa13fc27f0b72) (w 0x6bc589879d0302 0x5d412980a915fa 0x1f1c469844104fe 0x21dc532841f00c6)) (q (w 0xd8c3c9803516fa 0x1e440a68a0d1902 0xff201ac46b06ca 0x2c9c35a84f51906) (w 0x2c7c55641af8d9a 0x8fe3d0822302ea 0x1e741098177035d 0xbcc32488630cca))))))) (q (q (q (q (q (q (w 0x88c3d087f1047e 0x29cc0ba838f143e 0xd43cb83650f22 0x25ac0a68c8110ee) (w 0x604079403588d6 0x2ddc324879d0cee 0x17920d7c3650f22 0x29042d087a10ac6)) (q (w 0x130c26e84f50bae 0x238c0e0879f0a6a 0x12fc39988630cc2 0x1a5c37386490cca) (w 0x1684254423f8302 0x6f460985d70f36 0x29404f83e507ba 0x175c2d0897a837b))) (q (q (w 0x184c28780470f42 0x6f4034823f0f3a 0x32045068063029a 0xc8c1ab887b035e) (w 0x25ac01a8253071e 0x1e4c1b2879106e2 0x2834640887706c6 0x27d201ac14d08d6)) (q (w 0x6c20584b70916 0x18412684bf0da6 0xd40b9816f06a6 0x6e0a68a0d1902) (w 0xd612982f9071d 0x236a00dc01b0ec5 0x320d7c1c30392 0x2c8c39a4027804e)))) (q (q (q (w 0x1b4c59184b6837b 0x102c1ee82a7097e 0x4d4068813d0b62 0xd5c6438053020e) (w 0x94c594803105ee 0x5d2029c14d0036 0x52a068c0c909ce 0x29ca09ac0610206)) (q (w 0x14c0ba413d80a6 0x53409e838f05e2 0x128409a423f8036 0x4f41c7801b047e) (w 0x4144ce4135829a 0x2c0ba8061194e 0x4141f289be827b 0xbc409e8103008a))) (q (q (w 0x14c0a6801b071e 0xd8c0298a73026a 0x4f60728740826b 0xab42df8b7f00d9) (w 0x2bec0a084a50182 0x26404e84650ce2 0x25e0668c87012e 0x2661f2896100d9)) (q (w 0x26414685bf0559 0x52c232811f094a 0x25c00680590282 0xd9417880cd027a) (w 0x53400d836302ea 0x29cc09a824d00a6 0x1c14032405380a6 0xb1c66b4065820a))))) (q (q (q (q (w 0x9bc2c54097853a 0x11c304879c8133 0x126c25d83350f06 0x27403287a6813b) (w 0xbec3d28777058e 0xd8c3c9824d071e 0x6c5948175029a 0x165c2bb406580a6)) (q (w 0x14e42d0805d012e 0x2b8c2f38479192a 0x12fc24a87330f36 0x1e9c24d8335085e) (w 0x1e4c03287a11a12 0xbec3bb87a506c6 0x2ca40ba824d071e 0x14c00d8365029a))) (q (q (w 0x1622032c38300bb 0x1e9446f881f0e2a 0x1e7c29784c308ca 0x25e1378877104a) (w 0x306448b80c11711 0x1e6c2f38c950b42 0xc8c25f84950e66 0x1e4c24d8097020b)) (q (w 0xd040fb82030f4e 0x6c1b2879106aa 0x14c3bb805d0646 0x4d6289819c812f) (w 0x300438783e3111e 0x94c1b2840b0fe2 0xf343cf419d8062 0x1e6c6398c950902)))) (q (q (q (w 0x12dc24584910266 0x229c0ce84bf0da6 0x1e4c3bb832308ca 0xd8c1b0887706ce) (w 0x174029817504a6 0x8fe00d8065012e 0x226c3698133096d 0x1ddc191819d097e)) (q (w 0x5d41b183670f26 0x19404b805d00a6 0xd943c8823f0036 0x321455784d080cb) (w 0x4cc23280648267 0x8fc13788250f3e 0xd843c9836710ee 0x1e4404b817506c6))) (q (q (w 0xc8c029801b06ca 0x1df42f4405d80ba 0x1e04211857b0a72 0x1802032cc19192a) (w 0x14e43bb87a50936 0x119403284230af6 0xc8c154829f0f4e 0x9641c7835100a6)) (q (w 0x1740a6801b05e2 0x126c217810480cb 0xd943bb87930f4a 0xe3c1a884650f4e) (w 0x1741788053029a 0x105c41c40978036 0x16b404e854105aa 0x11c2f485e70f3a)))))) (q (q (q (q (q (w 0x12fc3c1842f0e66 0x119424d83350f4a 0x6c14783650f22 0x130c548879c813b) (w 0x168429c858916be 0x9bc09885f50bee 0x4163d283650f22 0x17d40cb82ab0279)) (q (w 0x1c644e48131020a 0x119425f86970e0e 0x1e4c04e87a706a2 0x25c11182470eee) (w 0xbc40b88365029a 0x1943d0801b00ba 0x1b22029c36300a6 0x131c0558589051a))) (q (q (w 0x189430e86e30c2a 0x11c0bc817f17da 0x215c10981c90386 0x1a5c33287190422) (w 0x218c3c9879d0c92 0x9a02ec28f0f22 0x2b94663402781c2 0x334034886b08c2)) (q (w 0x17417881710f1e 0x3341b2878f06c6 0x2c5c1a7838f0446 0x53400d82f100a6) (w 0xbc0ba405d86ce 0x6a017c0e510e6 0x9e0298b17004e 0x32da032cbd3162d)))) (q (q (q (w 0xd8c619409780a6 0x41c0da838e813b 0x19c0ba410585ee 0x52c04e8027020a) (w 0x2c5c00d814d028a 0x135a082c05d00a6 0x15fc29984bf0e0e 0x6761f183e907de)) (q (w 0x30c06081bd1831 0x17143d2819d0286 0x1e9c0f081b508ca 0xd9c3c7800b14e6) (w 0x33bc1a183570646 0x2c5c0828353005e 0x53400d805d00a6 0x2c8c0de87e8833b))) (q (q (w 0xc8c1b8887b0f36 0x50c0848b1706ae 0x245c23287a500be 0xd0c1b2819d001a) (w 0x2c5c0828353005e 0x53400d805d00a6 0x17c032810680bf 0x4141a9802f004e)) (q (w 0x14c58b801b029a 0x221c58b405f80ba 0x1d241f18a86820b 0x5341a9802f020a) (w 0x1740298b170036 0x19c017419d80be 0x6740a2814b020a 0x2c5c00d814d00be))))) (q (q (q (q (w 0x2c5a02fc05d00a6 0x19e02f80530942 0x4162458759096d 0x21429980790ea1) (w 0x2f7448c8069102a 0x19243698665020a 0x1e3c1f580eb097e 0x6d404b8c9d07be)) (q (w 0xd94677803305ee 0x17c0298b170036 0x2f744b080848067 0x5041ef83e506ce) (w 0x19458b805f07da 0x14c0138033020e 0x4fa032c14d0036 0x1b42f788050e7a))) (q (q (w 0x19c245857f00ca 0xfac25283e5058e 0x2c5c02f82fb0f4a 0x5340138033020e) (w 0x1462032c01b00a6 0xbec17b80650af6 0xcc1f583e5020e 0x17c00d8027029a)) (q (w 0x9c01981070712 0x502019c01b029a 0xd4c03381fd013a 0x2c5c0a6805d005e) (w 0x19600d803300a6 0x2b1416384bb00d9 0x17c25287a700ce 0x1941c782fb0f4a)))) (q (q (q (w 0x174019802f06a6 0x14c00d814d162e 0xce081838e805f 0xa1c60c8c951645) (w 0xbc064836506c6 0x1740298b170036 0x102c25b405f8bb2 0xc8c01940658af6)) (q (w 0x1ccc03285390bd2 0x5344d984bf0da6 0x17c02e801b005e 0x17142f780338b46) (w 0x17e02e85c70bb2 0x17642e385c50065 0x26942e5403380ba 0x1ccc01985e50a72))) (q (q (w 0xe3c19184bf0e4e 0x1744d9805f058e 0x227c1c74033829a 0x2c5c0a683571a12) (w 0x11943d2405f9366 0x17402f87a70066 0x6a019c0530036 0x394013405f88ca)) (q (w 0xf2460140278036 0xac27880870ea2 0x1924332821302ee 0x1e3c111836519ca) (w 0x21ac22f4065847a 0xe4c1d483a50eb2 0x9c1b2836300ca 0x17c01985190202))))))))) (q (q (q (q (q (q (q (q (w 0xe3c11e878f0446 0xbc0ba8353029a 0x6c0298b1700ba 0x135c1e88c02804f) (w 0x1e3c2ec84bf0e0e 0xe3c013800d047a 0x1740a6817506a6 0xcc58b802f0192)) (q (w 0x8e2013c0530036 0x13b202ec86b1626 0x87c2ed85890986 0x1e7464984b717da) (w 0x84c3a7841b0f26 0x135c02e88630422 0x1c1c33287190f42 0x12fc32486970da6))) (q (q (w 0x176411181b7035a 0x106c58f81be80bb 0x1994109874f02ee 0x1745b887a10c92) (w 0x17c08083650f22 0x1e3c0298363005e 0xcc00d802706ce 0x2b94421813480cb)) (q (w 0x174032806910d6 0x1e441b183670f1e 0x14c02f803306ca 0x9c017801b0202) (w 0x6e00d802f0206 0x14e42b684bf0e0d 0x129441b8b710bee 0xd9c3c780330f42)))) (q (q (q (w 0x6c3d38b1706ae 0xfa404f401b80a6 0x2043924027814e 0x6c0a68c131962) (w 0x6c59784a1087a 0x6c2508b2e805f 0x14e4208856c8067 0x14e4fb847f07e2)) (q (w 0x95c3a8808302e9 0x14c26887a1109a 0x8c072800709e2 0x7fc25f8707004a) (w 0x19944fb847f07e2 0xbc03e87970c92 0x88c03d878f0242 0x2a401980a100d2))) (q (q (w 0xb40a68b2f00c6 0xbe00d87251962 0xfc4017857115b1 0x119401989f708fe) (w 0x2cbc03180a10152 0x1c94658802d029a 0x27bc3d0402f8036 0x1b3435a8a87076e)) (q (w 0x3340fd817504ae 0x1e5c0178581028e 0x284054806900fa 0x2cbc019814d00c6) (w 0x6c6588725005a 0x2a446b8146805f 0x4f4152814a8067 0x95c0ba80cd0106))))) (q (q (q (q (w 0x2a423280e50492 0x2cbc031814d005a 0x1e4a029c01b0e4a 0x165429a879f104a) (w 0x7ec16281e104c6 0x4b465380330646 0x8c004800706d2 0x1ec054825d0f1e)) (q (w 0x2cbc031814d0142 0x12b432f40338e4a 0x13dc0c087950426 0x27843c9405d80d2) (w 0x19940ff855d10ae 0xf6c324858f07e2 0x1e7410f84ef0f3e 0x1e84019879100ba))) (q (q (w 0x664076805315b2 0xbc004800713ee 0x1a423287a501ca 0x2a411180250046) (w 0x28403e807b0f1e 0x2cbc031814d005a 0x6c658801b0e4a 0xce00d8724805f)) (q (w 0x6c019802d1961 0x1e74111854080a7 0x53401283a9004e 0x11943d280530816) (w 0x1c9465884230f42 0x32c2012c01b005e 0x1e9a02ec01b1432 0x1e5c23287a503aa)))) (q (q (q (w 0x32c421187a1083e 0x17e00d802f0e4a 0x13bc26185730df1 0x5bc03480230a32) (w 0x14ec673835f004e 0x87c0a1879f019a 0x102c0a68449025a 0xfa42328b2f00a6)) (q (w 0x108c3d0841f0f2e 0x1e7400387a70e4a 0xf941f385f100be 0x9402e8009005e) (w 0x2102013c01b1962 0x304c2d1877f0986 0x1e9c02f879d004e 0x9402e84270be2))) (q (q (w 0xf7423287a507ca 0x1c94658842307ce 0x172a012c01b005e 0x13bc27a84bf0e4e) (w 0x32c423287a5031e 0xea4231858f0036 0xd6c0ba87df0f3a 0x168415489330b82)) (q (w 0x1e940728b2f004a 0x32c421187a108ca 0x9600d802f0e4a 0x1ad41178cd30fa1) (w 0x1e3c03486cd1052 0x63c1b5879f0056 0x7543ce83a91272 0x11943d280530816)))))) (q (q (q (q (q (w 0x107c3cb84230f42 0xf741f28b430e4a 0x3941a687a7005e 0xd141a481751962) (w 0x9e00d8b2f004a 0x9c3ce844913b1 0x2d0c1a687a703aa 0x3945978009004a)) (q (w 0xf7423287a507ca 0x108c3d0841f0f2e 0x6c01787251962 0x1b343658474804b) (w 0x112449c879f0772 0x1e741d48463084e 0x2d0c3d3879b03aa 0x1e9407280090bee))) (q (q (w 0x1e841f383dd08ca 0x1c9420f87970846 0xfa40a683e5004a 0x6c6588b2f005e) (w 0x1e4404c87c8804f 0x13c402e8195084e 0x172c3ce84f50752 0x1c9c25d85a303aa)) (q (w 0x17042fd84bf0f4e 0x3340138ca71826 0x1e5c3d080250296 0x107c1ee83e907ce) (w 0xf9423287a50846 0xbc6588b2f0e4a 0x1e00d814d000e 0x9621f811b0905)))) (q (q (q (w 0x1c0128b5b0019 0x2cbc250801b165e 0x31543d340278036 0x6c597843f0236) (w 0xac1e7800c8057 0x339a015c027000e 0x16449e8147019a 0x51414f8128805f)) (q (w 0x32421f80c70942 0x1c0a683cf001a 0x176400d8b2f1962 0x2cbc013802b110e) (w 0x1e7a013c0070036 0xae3d287a10d36 0x1122029ccaf1135 0x1761f283e9152e))) (q (q (w 0x9c3cd840b0df9 0x28aa02fc3930f2e 0x1c1c39983790926 0x12fc25d87350d2a) (w 0xcac3d0840f0c92 0x1e7c10f890d0f4e 0x108c1f387a500be 0x1c9465883e508ca)) (q (w 0x1e5c013879b0f26 0x17e00383ad0036 0x17602e80c30891 0x87c3cf8b230c5d) (w 0x1e743d384270f36 0x1e9c19587a103aa 0x6c65884650f4a 0xb4447f85ee80cb))))) (q (q (q (q (w 0x119400382e280cf 0x210203cc01b1962 0x1e4403c85f10b1e 0x118c02e806500ce) (w 0x11943d28b2f029a 0xf9c392842307ca 0x30f202ec01b1962 0xc8c5d1837b0446)) (q (w 0x1e44022814305a2 0x3ec07380e101f2 0x2cbc013814d00ba 0x1e9402f87970f26) (w 0x32c41f483e508ca 0x11600d87950036 0x11400d841f0e49 0x17603f878e808b))) (q (q (w 0x26a02fc1e50f1d 0x14d2032c7a5000e 0x198427081c10986 0x2a8c55480690726) (w 0x19e0c086970dce 0x1e7c6758c5911c5 0x1943c8818100ce 0x5343c786490cca)) (q (w 0xcc031879d0f26 0x19600d8b2f008a 0xaa42ce84b30f4d 0x8f4653817506b2) (w 0x133c1db80310496 0x2840528b7f0f3e 0x19403f8af31032 0x1c0a68055001a)))) (q (q (q (w 0x18c3d2879d004e 0x6c59780450066 0x32c2019c01b1962 0xdb43c840658036) (w 0x72c13780678f1e 0x1e7c26288b30b12 0x168c5c28717122a 0x2aaa03cc01b0f4a)) (q (w 0x1e842bf824b04a2 0x1142e587df09ea 0x14e42d1872509a2 0x1e9c3d289d500f2) (w 0x1e5c3ce84bf0e4e 0x1e4c013879b0066 0x90c05240798036 0x30d41f8835918b6))) (q (q (w 0x147c0e585390f1e 0x1e7c26283b91166 0x1e5c3cd8793029a 0x1ee597872500c6) (w 0x129403d854f1219 0x1e745c2891500f2 0x114013801b165e 0x38445240798066)) (q (w 0x1e9c0ea87a080f7 0xf441f8854f0a96 0x88c1bd40818f4a 0x42404d88c318e2) (w 0x11d423d87950646 0x534040879f0772 0x1e7436686cb000e 0x6c39280590f4a))))))) (q (q (q (q (q (q (w 0x1b40228691084e 0x343cb80270f36 0x1c019806500f6 0x20600d8079165e) (w 0x90c03488630f1d 0x3d405480a10446 0x282043c059019a 0x21c0a18ba301f6)) (q (w 0x16404080e70f22 0x534392879d001a 0x6c5978045000e 0x1e403d802700da) (w 0x129a019c03300ca 0x21ba019c0330036 0x122c39e87a10496 0x1cd2032c9190f2e))) (q (q (w 0x11943d2807992be 0x1e9c1ef891900da 0x9c00d84a50f26 0x10e203dc48b0066) (w 0x115423d851f0896 0x1b345c286cb122a 0xf6c1dc83f10a72 0x2c26a8c770f3e)) (q (w 0x1e5c3cd81090156 0x1e9c2aa8b9c8103 0x1e441b689d50116 0x53429c82031136) (w 0x21e00d8323000e 0x1b3435a86cb0dfd 0x20404383f1076e 0x1e9423187970726)))) (q (q (q (w 0x30c55b87930f36 0x50c0a584650212 0x534228807b00c6 0x2c02280270036) (w 0x1c94064803301c2 0x1ee00d8b2f0036 0x1e3a040c2430f1d 0x25e48980878496)) (q (w 0x317c0a58ba319c1 0x2663928b2f029a 0x12943d3848b00f1 0x6c23287a5165e) (w 0x2641ef891900da 0x9c3c98033008a 0x1c03d800d00b2 0x1e600d8725165e))) (q (q (w 0x2cbc24584a51945 0x14e42a78c5c8133 0x2641f888c3005e 0x5345c28915113a) (w 0x1c9459780590f26 0x14e411182c0805f 0x2b841f888c30f3e 0x1e5c3c7802f00da)) (q (w 0x13c02680771746 0xcc022806911a2 0x1e94013879b0f26 0x1ec006805908ca) (w 0x6c3928b2f000e 0x157203bc0790646 0xfc41dc8539012e 0x24f4024879f0212))))) (q (q (q (q (w 0x1643cd806d043e 0x6c3cb8725165e 0x26629c89d4812f 0x2cbc02c804907e1) (w 0xbc3c740498e4a 0x1241ef813900ca 0x298c3d380970132 0x1e5c018810103f6)) (q (w 0x1dc42180a1014a 0x1e9402c80790646 0x1c943c9879b001a 0x53403d8465165e) (w 0x11401380070036 0x9e00d8cb10066 0x6c59781211711 0x1b40a3402f804e))) (q (q (w 0x53408e8adf00b2 0x3245b34033804e 0x1c006885d0232 0x6c5978cb1004e) (w 0x1e7445f80a8808b 0x15c57083e700d2 0xdac3c783d10a66 0x1e440ef8059029a)) (q (w 0x5d4018811d06d2 0x1140198349068a 0x32c40138b2f005e 0xfc2019c01b0e4a) (w 0x1c02b88d100da 0x16408e802f0016 0x1c940138b2f008a 0x227465f40498036)))) (q (q (q (w 0x1242058cd30d62 0x1e7c3cd87a10aba 0xc8c3cb80690066 0x317c1a687a70692) (w 0x1c02b88d100da 0x16408e802f0016 0x2cbc0138725008a 0x95c05440498036)) (q (w 0x5d401880490846 0x1b462f8349068a 0x1c0a6805711a2 0x474005802f1962) (w 0x2cbc0228059004e 0x502024c01b0e4a 0x1e9a02bc0cd068a 0xc8c1a68b230c2e))) (q (q (w 0x1e8420f806d18be 0x28411182570816 0x1340ba80311196 0xcc3cf802f03ae) (w 0x474392805900ae 0x6c6588b2f008a 0x282017c14d004e 0x1092019c03107ba)) (q (w 0x13c01981750692 0x16402b802f0092 0x9c0a68045023a 0x6c3928b2f1962) (w 0xce1448320805f 0x4740eb804586d2 0x1841a48be5001a 0x9c003814d02e6)))))) (q (q (q (q (q (w 0x6c3928b2f1962 0x15c0224049805e 0x2a3a022c14d004e 0x2643cd404f84ae) (w 0x1a6c3cf80bb1876 0x11943d2804f0f42 0xc408e802f029a 0x1c94658804902ea)) (q (w 0x9c1a687a70646 0xbc022801b165e 0x2cbc08e80570016 0x534013801b1962) (w 0xf9418a8c5e805f 0xc4017804d0142 0x53408e805702ea 0x1c945978cb1004e))) (q (q (w 0x2672017c0490036 0x5d40188c870366 0x46406480570286 0x1c0a6802f001a) (w 0x1c945978cb1004e 0x1c9403180490036 0x1872003c01b165e 0x18343b7401b9462)) (q (w 0x9e00384650ed2 0x502017c54f16a5 0x32f43cf4045853e 0x22d2024c78f0f26) (w 0x2e413c81750182 0x7bc2f4404d801a 0x15a42b5816d096a 0x13e2d68adb0d3e)))) (q (q (q (w 0x105c4be85db0ad1 0xb5416585cb009e 0x21e444e87070e4e 0x2312027c6af097e) (w 0xe4433c4057883e 0xa642f3406185ca 0xe72030c061052e 0x1965d584590762)) (q (w 0x1de3a6875f10f1 0x70c423407985ae 0x20c41fa8ae880f7 0x16cc14a84bc812f) (w 0x6c204cc69f0e42 0x2ac204ec013002a 0x251201fc03f0082 0x130c4d040a9834e))) (q (q (w 0x30e0c4878e8173 0x1612063c32b1649 0x60460e82bf04c6 0x396091868281c3) (w 0x25da073c40b1399 0x177c4ed40eb864e 0x3b617086830bde 0x1b044f183b10bf9)) (q (w 0x3d636686830e9a 0x1e743cb89650f35 0x88c4ab40f98f32 0x1adc39440fb8816) (w 0x1d3435f8497081a 0x2a0a080c6970d06 0xdcc59c41039852 0x1de1118076820b))))) (q (q (q (q (w 0x1e9463885670f41 0xddc3ca411d8f2a 0x292a091c26f0616 0x12fc34587f3020a) (w 0x13a082c6af0cfe 0xcac3c1412989ee 0x4b63ca87a71646 0x17aa09acb2300b5)) (q (w 0x25fa09cc5bb06b2 0xcac3c4413d8496 0x37c08d8a2e827f 0x50600684430506) (w 0x5a0a3c54f14d5 0x89454a40178c9e 0x6264e284ca82df 0x84a0c7c2630571))) (q (q (w 0x28020b3c21502ce 0x7dc65341999662 0x20441ef8918833b 0x6ce34a837e835b) (w 0x2d1c2c382230e3a 0x6d60cc85a10646 0x6de5988c4b02e9 0xf5c13d876102e9)) (q (w 0x2aa20dec4cd0016 0x6ca0dfc86d09c6 0x1d6c19186dd045a 0x102c2108a350c16) (w 0x6ce3fa87d1037e 0x101c0bb806911c5 0x5bc3f941bf89e6 0x15240cc416f8c92)))) (q (q (q (w 0x756066893c8333 0xb640ebc62518a1 0x57c21183c483cb 0xc9411a801683ef) (w 0x10740a941fd864e 0xdc1e9854906da 0x2ad427a878682a7 0x7fe1de80510816)) (q (w 0x122c25085f91175 0xef20ffc5a303fe 0x2232101c41d093e 0xcac40f421582ee) (w 0x8f6245834b0f4e 0x8fe21084a10779 0x2b9a121c4a100a1 0x168c2c485ed04d2))) (q (q (w 0x1a5c38c84bf0e4e 0x7f60fe86bc848f 0x50a124c1c70615 0x12fc399823d00c6) (w 0x32c40648793029a 0x1084462800d0236 0x50e59780370e4a 0x4241db8ca113a1)) (q (w 0x109c0e589ab120a 0x9362618b36847b 0x1a1429f85a10a42 0xc2415f4253838e) (w 0x97603f8abc84af 0x7f2139c27312e9 0x9bc3f582d1112a 0x12fc34587fb0f6a)))))))) (q (q (q (q (q (q (w 0x14820fec6970c4e 0x148213dc1c70a7e 0x1c8c2da83030a8e 0xc9419386250e06) (w 0x148213fc6970e32 0x2da0e3c1c703e2 0x289413f81a90342 0x2122143c4c513b6)) (q (w 0xb7c1b98b5f03e6 0x122c39a41f385b6 0x16242138305090a 0x1a5c38c85a30efe) (w 0x107420342898212 0x17dc2c78cb8851b 0x26ea14ec5491202 0x33c00642a5883a))) (q (q (w 0x33e5348037192a 0x127c1ee829d0901 0x4f43c7429d97f6 0x122c20583bc827b) (w 0x17a2154c3bb0c16 0x1e0c3cf84551616 0x41c17580d0855b 0x32466680df1872)) (q (w 0x534014800d0236 0xdc3928b2f1962 0xb062118a1a820f 0x1c1c38581bb1605) (w 0xb66211886c8377 0x5d41258a55169d 0x142c4b98957136e 0xbd42eb424b8846)))) (q (q (q (w 0x164450e42e18b72 0x8d611a838085d7 0xbc63df8cf70f95 0x8d2179ccb50f79) (w 0x88c3094235859a 0xbde51d848685eb 0x262c4c683cd1965 0x47c05d42f9899a)) (q (w 0x32140fa87088177 0x1fca0faccb911f6 0x134c125434185ea 0x200a125c50b05b2) (w 0x1d5c3fe42d9820a 0x109c53885f08687 0xd262c4858d0b42 0xd3e0e589c71561))) (q (q (w 0x9f21a8c7e103f1 0xd4e1b284d306ce 0x4c2077c95b01dd 0x6bc10841318946) (w 0xe3a0d7c6490cca 0xd5611182091242 0x27c53b813705fd 0x13240e3409f805a)) (q (w 0x108455d8a58826f 0xbfe2518a50838f 0x128c17f8b83090d 0x8ac11388d886bf) (w 0x88c5c682bc86c3 0x19821b5cceb0302 0x20921b6c18104ae 0x24aa134c269065e))))) (q (q (q (q (w 0x122c2058c130a4e 0xcbe23c86830e9a 0x53a1c0c7850d71 0x14ec247808912b2) (w 0x23721c1c4bf0e0e 0x9c41338381073e 0x32a415f8c9109f6 0x1f0c3d687c10302)) (q (w 0xe0634b86e70c4e 0x21321c8c623072d 0x234c03f844309a2 0xdc1e9891d14da) (w 0x27c42b285e8872f 0xe3c1ab887b1646 0xc2418382b9058e 0xdc443186610446))) (q (q (w 0x12fc39986490cee 0xe963ce8181195e 0x17a21d6c0111821 0x2e8429c87a71646) (w 0xc1c3d0842114b2 0x218c33083a50446 0x44c1b3878f075a 0x2b43c9879d0f36)) (q (w 0x23425f873307e6 0xd843128bee860f 0xc2442580a9044e 0xaf415f829104de) (w 0x44c3c7836d0302 0x1e743cd87a106ce 0x192433b86650f26 0xafa054c6970dce)))) (q (q (q (w 0x2c8c0c085e9060a 0x2e843c785390f4e 0xd9c12c842114b2 0x192433b80a90f3a) (w 0x146c3c984bf0e66 0x2a60848397060e 0x1fc2c684c30b35 0x1fe48e8a6d084e)) (q (w 0xc1e06d89e718ad 0x1e644ae81831409 0x9bc26a80d3060e 0x162414c81ae8307) (w 0x1b8c31884c700ea 0x5fc1aa86230c36 0x2de415f82c70346 0x44c1b3878f0306))) (q (q (w 0x9bc03f879b0222 0x146c05484d5008e 0x1924316867706ca 0x2343c986970e32) (w 0xeb203ac10907e6 0x22b203fc039015a 0x72c3308069078e 0x1e7c3c983670f1e)) (q (w 0x12a2054c1090f3a 0xc14137887b13e6 0x1fc15f836b04c6 0x1e3c0e581810cc2) (w 0x2a43cd8caf06ce 0x19941b8879d099e 0x2343c986490cee 0x6be03a879f07e6)))))) (q (q (q (q (q (w 0x188411d80410ee5 0x2c74321816d0cce 0xa6444987a68533 0x5fc15b8c0503de) (w 0x1fc42d88e30342 0x19941f98371015a 0x1abc48a86490c5a 0x1e3c0e58109011a)) (q (w 0x12f41638354815b 0xa62182c6490c5a 0x98c059826f04a6 0x238c0d0817f060a) (w 0x18b4332837110b6 0x245425f87330c92 0xa663c781cb0d5e 0xa64184c0691579))) (q (q (w 0x1abc48a835f0f4e 0x4243c9878f0396 0x1b8c09b4299811a 0xc1407e862311b2) (w 0x216c47181a102fe 0x1abc48a86490cca 0x43408583090f1e 0xd9c05682990eee)) (q (w 0x43626a879f0f26 0x134c14988550f31 0x19bc2b2862a8527 0xa4c1a784c908e6) (w 0x19a40f7823b02da 0xadc6308c050dc2 0x238c0d0817702fe 0xfcc1b8807f10b6)))) (q (q (q (w 0x2454324862d0cca 0x44426a879f0d5e 0x4da03fc78f0226 0x318446c826f0dc2) (w 0x238c0d0817f060a 0x2454324866510b6 0x4de3c781130d5e 0xb1c1c78a8b10f5)) (q (w 0x5fc10782bd0446 0x72c03f81371822 0x44408983670f1e 0x1354086879b195e) (w 0xdc403a879f035e 0x19dc33286cd10fa 0xfcc04687930c92 0x1ddc52683d480eb))) (q (q (w 0x1d34460848b0816 0x32ea03fc0370776 0x24fc469840b1a1e 0x1694299413791e2) (w 0x11c1d18bb50382 0x166c26188eb0f3a 0x146c34b86e70f1e 0x6be1c9879307a6)) (q (w 0x83e03a813706ce 0x198411dc1c11791 0xd9c3c78aa300d2 0x2a2c3d342938f3a) (w 0x1b3443e82930533 0x1e62149c20f0f36 0x60c05580d9174e 0x222c19f418381a6))))) (q (q (q (w 0x252c14b86450d0e 0x1a8c31083c3086e 0x5fc0d1829702da 0x7240c182bf16f2) (w 0x226c1378bb50386 0xd9c3c78293008e 0x19dc1f9836506e2 0x146c34b87190c92)) (q (w 0x1d4107879b0f26 0xbec4eb87a48307 0x88c15986c5071e 0x133c675836b08f2) (w 0x19dc33283650f3a 0x17320d1c7930c92 0x1e94333866f18c6 0x21c432184c30b42))) (q (q (w 0x6841588b151832 0x216c471844303de 0xdc455e806911a6 0x12fc39386490cca) (w 0x1e3c04686af122a 0x7be3c9826504c6 0x1fe366887d00fd 0x1e9c29c859911cd)) (w 0x41f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252030384833749003),(1,60150102410084754279964678472482504744),(2,220453289410566),(3,1761313),(11,6287799533827022899667315317899304),(13,23878203610465966420541455),(16,136903090692231),(18,8117553798961654112403),(19,1121528263040679960),(20,113811735502881),(21,9150666053121756520508),(23,1139547610694778994),(25,465521978768795551508016021619),(26,9187347846800874930321),(27,14698537099),(31,58830448975883),(34,54710497992602620552970380),(35,15503081578),(36,8633913991691990655002),(38,76471310405192975809331334),(39,4612231016111686475809),(40,1058466873409659014),(41,8043483040905179914295),(42,114363102011531),(43,127007485730951),(45,4612194975767178207264),(46,113809185431598),(47,132505043869742),(48,63140865398117378243453529961108144152),(50,1010265470147132339188943552534),(51,442414),(54,995415378846400626),(55,3394556734618204373009),(58,512565513797853290744533745691),(59,1085434034408267808),(60,8892123343586565816345),(61,307042076882446892401496023083),(63,69823546688973965471137824),(64,98967925956654),(65,55315034689386229911437448),(67,132503030603822),(68,1657386792527913033),(75,104575441059910245935218717),(76,307044495029234026838997000214),(77,126456119214201),(78,517972787932028935),(79,3914940856761426606044960391282823),(81,132506990534825),(84,579425459700792065353339822107),(86,298121751112098648485137286337339962122263),(91,517972787999858726),(92,1612416774937829446),(93,14698127499),(94,4243142995755342577670),(97,1121523314097201198),(98,96723363592960381536296992),(99,4611978784842451255321),(101,8117409665079062012051),(103,8338914727846504489074),(104,5131994377749018893908951772061841),(112,7261870192064704909931283600498710),(114,1139477230540750880),(115,72846488039964288179699744),(116,132506923425978),(117,411078048215947592297046454630857218318378),(118,563016478237130777),(119,8892389116998483361907),(121,93695994037013331371630617),(122,4243210554148806836256),(123,1085495067505451150),(124,1035947775425626227),(125,1121528813869211697),(126,34760565182894980355907613),(128,37783138125977768008663072),(129,9335174026809818062962),(130,309519770349661499355042267168),(131,76472675644419858236891169),(134,38884604655607539057746875747093897243),(135,139104395567159),(138,2139948428184489377798),(142,1117024661869608992),(145,777484377353577194408106082337),(146,104580422126690152271659034),(147,8117553791813754781834),(148,4612231016111619366945),(149,936862535503962257),(150,9298140903429081227323),(152,1139532216457388065),(153,5132046387854321353888271600787571),(154,76170369979149855561834528),(155,8670956116774625615904),(156,9335137998011993661554),(157,62871116281940435107168392),(158,132506990026798),(159,9150404784415958327328),(160,66195440839381188409868402),(161,40047679151919340409644197334930169889),(163,1139547610694770802),(164,139104596893853),(167,50583642456090),(168,139104395862189),(169,76473450479735146152411319),(171,5301805073),(172,544999332760715296),(179,747788327911460495553596801038),(180,508942495779250208),(181,18943669410322057190275958781503733807),(182,222104838832168),(183,2535583470432674313464720629514272),(190,13208413748962376736809),(193,581894387496574756215618723872),(195,747804643539490373091471999016),(196,4206335084793312657414),(199,1396214294534086694),(200,35737819283481),(201,1040455773166362759),(204,9335137998014610997405),(205,6490995069910369124448569723273248),(206,4462669910881929874801519177597066),(209,175120599693590833663948973332090502476640011944353839),(214,76473450479741743759220851),(215,581898014790600995257763422234),(216,517972787932479526),(217,2821381867769869709634385576698989368016494624),(218,189339458024678531891439124430393008558415888438009888),(219,9335137989764784038002),(220,188022327492678),(221,913636323205020597602648514639),(222,4766938251050645703121184612245618),(223,6125859696912937899834266526113839),(227,1085481322938761361),(231,13355924648407215857675),(232,6368939076971017257972522568499240),(234,66497598507309101627875467),(235,106390084167918755579756576),(236,1085496717980688557),(238,1062978719373975691),(241,1053939631262097546),(242,7139717689373892605146036376436761),(247,2821342389365235926052753498807906656542187571),(249,7464233779847732975262144062267449),(250,9335137998015013798062),(251,8892109852585470599310),(252,1121528814138736847),(254,4868347812305061599175295669592096),(255,2810213798825664936547013186906911613482065952),(256,8670987641971212140682),(257,1139543212648259791),(258,76473265746556739791331473),(263,76171514168239664714334317),(266,11142698203465828917290),(267,9335137998012799221935),(268,1085496716705611914),(269,11879637038),(270,109411771653782901061181479),(271,15772475506),(272,131951059763232),(281,2535598340524442603861469882122289),(282,11806425149669825126432),(284,13577920662914649423919),(285,139103993192491),(286,896345061080897821393639923759),(287,8892389109850852008081),(288,176477790928928),(289,1058466322848129158),(290,1085473075057991713),(291,2535600816706752634047420825264187),(292,11585037196439035723821),(293,9335174030110902853747),(294,134152364900451),(295,93696215596118192817561625),(297,940943844211168035737010921517),(298,1540278906014588935),(299,93693927983656080322551830),(301,7084346957107501006992),(302,120410416210065),(303,4868293345967713892567445568340104),(304,8634112159971199967296),(308,4612203991212367454255),(309,2515303550009019421672902249234470),(313,2332732137901609417499431710023690),(314,36272091640008663909163026),(317,13356005718149585920045),(318,9187564043226314096814),(319,492749472769627473792103522737424108576808),(320,309521583996838996413316988968),(321,100617327632498),(322,102816350888050),(323,492749472769627473792103545255422111186976),(324,66193300854918158110646299),(325,837768498751094899),(326,132505044304014),(332,193530958667808),(334,626470506329990305735010271346),(337,11807051150018298183712),(338,1139547061341700303),(339,120410550648986),(340,12987566294214372171808),(342,7708172355278779772847694530707482),(349,139104395731089),(352,1139543212647850129),(364,5111746610819134821233990375424032),(366,292759817054060569),(368,1121523862712033394),(369,1117024664419754118),(371,4169319980766807318560),(372,9187564043223428407410),(373,4969752435707797175567501195657330),(374,1121530463137489065),(376,9298140900128331350048),(377,1080977172749492282),(378,136905372786737),(379,1058470171944501402),(380,9187537021628080119922),(382,1121530463137374361),(383,1139540462795235485),(387,503637012845616319352831089184251855388682),(390,1414163272303001611),(395,9335174026812032729202),(407,41210956511948211891989041007848996896),(416,75264524642054431891218464),(417,76170812597398444479758378),(420,111834973357766817956511794),(421,139104395960353),(424,9187564045425673199823),(425,9187564044875917172851),(430,12766200854575686836250),(431,896345061081249129657130639402),(437,422000317253775142589311178457241469968406),(445,35738154893360),(446,1441187618913452064),(447,1441187618913386528),(448,38884584291486334148847883814657450006),(449,2535581007247903412781444795285510),(456,6774587282041147069572430128300038),(458,3210111814629635276810),(459,71032878391035500738855057),(461,12619077196526933065735),(462,23622975520),(464,98531328466168114862940166),(470,2877795668186798088202),(477,23623073824),(480,269898132273184108093777444874),(485,117657945710647),(508,1135039054674198608),(509,1504246261309063182),(510,1504246261309030414),(511,32342566095827116572925966),(519,4464621016031213133857),(522,9664208929),(532,4612167953621134778447),(541,6937411062853300212681509058510927),(545,120410684416114),(547,117661905338483),(554,1558296054712582170),(555,14361968662),(557,1540278906820018198),(571,128657490829387),(572,8338914727845095194738),(582,4169374023962537164832),(586,563012631691485213),(588,224306613780509),(590,4575211414528975241244),(596,68727262109756),(597,12322888959833657434129),(599,124829265653053476420935767),(600,132503232118929),(603,23623073872),(604,193521630052369),(605,68727597850680),(606,30790016974870),(607,413),(608,139104932995244),(614,129208120270962),(616,15436898419),(617,15705333875),(619,13577938677313427341359),(620,11806997176647462387744),(623,108202698242195238399959087),(642,15053047625036465766440),(643,36271648864101102147436584),(646,126457998794886),(651,2398324453952643661847),(654,139104396075234),(666,15772434602),(672,544997684231667760),(673,4132561623147929239592),(674,37481165011069979452694572),(678,9187564045425672847533),(681,129206173671594),(683,9335174030111171895410),(684,16174653585),(685,7261682063566002567025611843829807),(693,1657386792527921200),(694,1657386792527724592),(695,1657386792259289136),(705,2535598340221989594370845293576240),(709,63779392602162),(713,1121525514999603314),(714,124808731189362),(717,8670987648569691291822),(719,136905372786909),(731,41209962542624250877056778399652642895),(732,136905640812658),(737,138554908246131),(741,206716307144808),(742,1693419988130267192),(743,206716307144760),(744,206716307046456),(746,120960977428619),(753,1711436585663037532),(754,1711436585663037500),(756,1711436585126035516),(757,1139544862318485692),(758,517967839459205205),(759,8121122872),(767,424),(769,563013732679901276),(770,8388870173),(771,563009333223759931),(772,66528037625912),(773,193522167316512),(774,7583948832),(775,6107439133),(776,102262299353139),(777,136905372786864),(778,213856219643910),(780,216055242899462),(781,218254266155014),(782,213308745809960),(783,34456525915544702910005266),(784,222652312666118),(785,224851335921670),(786,224853617901608),(787,3449143),(788,34156139256653304165687328),(789,6174670880),(790,3547451),(794,3318039),(796,155582103371782),(797,3318043),(800,3318049),(801,216057524879400),(803,220455571390504),(804,432),(805,3187043),(806,132505044336838),(810,164380478373928),(811,616566985867709920896671514656),(812,164378196393990),(813,1080969473349353504),(814,1540287703248658454),(816,463901001343385614),(817,11437229051170372370439),(818,3547439),(821,139103993299132),(822,26038927432),(823,13355929156955920621615),(825,1697887849535553558),(826,34759015656392788417978390),(827,3547447),(830,1121528814205796521),(831,3416379),(832,8338874179505261527154),(833,753696),(834,14020088509751536082989),(836,11806479192865622130736),(838,11437819058456290058278),(842,3547457),(843,420),(844,15533194368767754649647),(846,1121528813869981841),(848,75264635128894884081246356),(851,3911088088881111302154),(852,563016481592762393),(853,3318099),(854,111829881547431942942285874),(855,416),(857,3481935),(858,3514703),(860,307043890308155370335036063782),(861,1121530463204679852),(863,3449175),(864,3514711),(866,117659959230487),(867,3416411),(869,3514715),(870,428),(871,222108463186019),(872,8389353504),(876,34156139315207796238442528),(877,131954348523569),(879,616566985867709920896671506464),(882,3383655),(883,3449191),(884,3481959),(885,6125438744705404038538038238920710),(886,33853797224871843798065196),(887,6936682921528952782993),(888,3383659),(889,371),(890,8523413684433464967302),(891,3481963),(896,4132561623150076952620),(900,1139543212648005808),(902,139102985822269),(904,1585335794150318160),(907,3416435),(908,3449203),(914,12886081569),(916,103375628089504463476916294),(917,138548934737952),(919,3948067152569081397327),(920,126455515504777),(922,563016481593065532),(923,139104932561010),(924,62870636635070971071570060),(926,7584055375),(927,76473745623142773930246258),(929,522480784801194034),(930,7383589410299977604659731608461344),(931,9187564043226314358990),(934,655392),(937,792356585258722879859044245536),(939,562985691509047338),(942,127006882013353),(946,1116998272919207993),(947,792358098593123057195991621664),(949,864793943195303969),(952,111830250518345513156714546),(956,37783175023969513712836634),(957,8671010166567827783815),(959,63779392733266),(961,563012083009683516),(965,1116998271174115361),(966,9150666050926558773392),(977,1121525515335147634),(980,10994750418568285085706),(981,463918595677175822),(983,138546586214456),(984,129757003350109),(985,8486484158686758821927),(987,16711868440),(988,508942496047685664),(998,1080977173152145472),(999,1053962173397303378),(1004,896306371543924372040243961903),(1007,66528239034471),(1008,8892389116448727556303),(1009,6369444173129812637842476311650351),(1010,32989308665882),(1011,124255217016946),(1013,544971292731113504),(1014,108202661326179745518772275),(1015,94906432786908168847745050),(1016,16107814993),(1017,562985691509030944),(1019,72846488431801645016768544),(1029,8120827936),(1030,111225787599529898595065903),(1031,1504264403250921542),(1033,35738154827808),(1035,113813010653326),(1036,113813010899089),(1037,3449209),(1038,1585388572453232672),(1039,14020088512500852293692),(1040,28455182449),(1041,226506979270688),(1042,481918149437308975),(1043,1693419988130340967),(1044,563012083009585200),(1045,1630427866859126826),(1046,14020088508102268911676),(1047,4612194960923368480800),(1048,50033148035101),(1049,517972787932512298),(1050,4464580496828504932390),(1051,16107307089),(1053,1540294300586926102),(1054,1540278906819895321),(1055,8389361696),(1057,127008023109774),(1058,9187564045424129376432),(1061,11142297321521979711530),(1062,8670987639222433071242),(1063,11806425149669892284448),(1064,26391433527334),(1065,13893157006),(1067,11142315338119512449038),(1068,11142671148878353784846),(1070,842271545871089778),(1071,34456378341592113233592338),(1072,11437526296992653131814),(1073,463901001410535438),(1074,14020088512500382261301),(1075,8671005660219421368459),(1076,1612398074918617126),(1077,113259361722383),(1078,1139543212648366288),(1079,16175046832),(1080,1139547609016713330),(1082,1085497266528592017),(1083,1581102),(1084,8121024568),(1085,103914385932352),(1086,3514721),(1087,2892097),(1088,76171182054767302957727776),(1089,66499000275189672045895722),(1090,986374640459989126),(1092,32989308600346),(1093,409872650027139101),(1094,11142698173774585741350),(1095,1040449725382910154),(1096,120960977592474),(1097,139102919450778),(1098,4464621008333423632416),(1099,11806479223652350337056),(1100,3481903),(1101,517946946456313882),(1102,3416445),(1104,1139547610090455154),(1105,11806425149670160793647),(1107,139104395591825),(1108,8486340029205837258813),(1109,13208413754460270542886),(1110,986402131404865678),(1111,128650578813027),(1112,8634112159971267207218),(1113,109412029908202684592807978),(1115,105565331071033),(1116,32038784983802034270830602),(1117,4612231017210392838176),(1118,3481969),(1122,1040445877024596103),(1123,94905289007684416478355482),(1124,292764765259038737),(1126,16175136944),(1127,64987400504012844940984455),(1129,113809252556943),(1130,132506923581620),(1133,1918659564040838266886),(1134,32340684347767820887670790),(1135,138555109056627),(1136,277330306866150151540777033775),(1137,11142315338119445266446),(1138,8486466158039661658246),(1139,131957099831405),(1140,69823804979453883109982342),(1141,13208332681418425950255),(1142,37782916774041237999403034),(1143,129207784136843),(1144,1058466322848465038),(1145,129207784038539),(1146,96718529974000387191210001),(1147,9334899261597983105056),(1148,130306021081230),(1149,1139543212648317098),(1150,1058470171944542378),(1152,1139544862318485724),(1153,1139531664957284466),(1154,139102919475402),(1155,108208011521560239842902054),(1156,9334899244551123501081),(1157,139104060407989),(1159,1062978719843885228),(1160,109411771653779054783848495),(1162,3416427),(1165,1121528811319795827),(1167,1067421837338091579),(1168,1414234190802993194),(1169,9335174021863693795442),(1170,986406529451376754),(1171,13577366650333239771215),(1172,139104395632797),(1174,1139540460714762354),(1175,486447589735653418),(1176,1914056233065988110),(1178,16643653664),(1179,56630687948822),(1181,1558357077675171922),(1183,1058466322915647686),(1184,284758549830683712087677796358),(1185,14698561690),(1187,8892371075658583056529),(1188,481935743771099215),(1189,68725584314442),(1190,11806479192865420607517),(1191,47834259308566),(1192,1085497268139204777),(1193,13356005721448725102666),(1194,76473745654661374050680946),(1195,1121528813870252208),(1197,16175136989),(1201,34760528438045414534004768),(1203,139103993348303),(1204,1855551773738754108),(1205,136902151184556),(1206,1657386792527921231),(1207,1585333594590093344),(1208,1035925232752582790),(1209,1121528813870252205),(1212,1072075721242671580855396352014),(1213,563013732679901244),(1214,8120926288),(1215,132506990280849),(1216,114363102478471),(1217,16980541628),(1218,1035945575999725770),(1219,13577312604387052888111),(1220,72542633564303475236790304),(1221,1121523315976364201),(1222,1121520564311597170),(1223,1044962122311319758),(1224,104580717454789898616406075),(1225,6368825186185023938097789209231366),(1226,1058472370632261839),(1227,623997044287575753677314777203),(1228,136903560470711),(1229,129207382008018),(1231,15772295338),(1233,1058470171944542343),(1235,9150666050919712956463),(1236,12322934004626561294410),(1238,1121528814205984976),(1239,96718234826095207838384153),(1240,1499182),(1241,132504104632497),(1242,168776242905094),(1244,1035948325181456591),(1246,1842040971433844776),(1248,1099002568523825266),(1249,96723215973969593341706272),(1252,139101174407282),(1253,36574175471409690399072288),(1255,1540357530223042642),(1256,481917599077490714),(1257,1062978720179658866),(1259,7637821320966550904888),(1261,35738154893344),(1262,1139547061341610099),(1263,8458391237142673787398800298926106),(1264,1139544860908806301),(1265,1540294300586926150),(1266,111829918476942290041921591),(1268,1058466322848374941),(1269,4575283458376970149935),(1270,517964540790104090),(1272,138553095487520),(1276,75264524664630714949877934),(1277,129204227498030),(1278,12765664862997775466522),(1279,139104395559032),(1281,139104060145821),(1283,4575296993365108031528),(1284,132503232192657),(1285,1085495067505336465),(1287,914318695018381448),(1288,1139514621117661341),(1289,936862535234707471),(1290,986374640459923590),(1291,132506923581659),(1293,1139543212648169641),(1296,198465338834984),(1297,1414190210337841178),(1298,35737886392352),(1299,11142887295272188502030),(1300,11142887365091176865806),(1302,139104932995253),(1303,63475173277808086433841299),(1304,1751943688910684175),(1305,103367400792108542871592982),(1307,139100906021032),(1308,16913219616),(1309,129207784677578),(1310,8560329705972183711912),(1311,1139544860908757149),(1312,132506923630737),(1313,62129386938416),(1314,8670987639222433071259),(1315,986372986628210710),(1316,1139539913106604205),(1317,11806479192865622130720),(1319,129206509420689),(1321,1139531664957087853),(1322,1139547610493149365),(1323,1121523315976298665),(1324,1085497266461343889),(1325,1612416766616059942),(1326,1139539913106366621),(1327,129758144053347),(1328,1062978719843696715),(1329,139100905865373),(1331,132502963200081),(1332,1017933924591100018),(1333,1139547610761879666),(1334,1058466322848104590),(1335,139104597278893),(1336,15906595026),(1338,1139547609620996210),(1340,1657456613932236847),(1341,1139547611097432178),(1342,1058470171944599667),(1343,62870636662092568835793031),(1344,990912328907743347),(1345,1139544861915488429),(1346,8670987648570161225843),(1347,120410080518298),(1348,13651153627726985224245),(1349,193522435842080),(1351,8892123365033888587912),(1352,9150666051479267508390),(1353,139101174472872),(1356,136904768463029),(1357,1612416773058781282),(1358,819750800968704143),(1359,11807051219845809373232),(1360,986399381619105906),(1362,132506722107595),(1363,1121528813870309583),(1364,129206576603334),(1365,8707921672960638042284),(1366,1121523863517569138),(1367,9335137998015349399721),(1368,58830449360938),(1369,1666430276136091730),(1372,16912179232),(1374,120410415964302),(1375,1585329197415661585),(1376,34456525915544702910005271),(1377,1540350927046369350),(1379,139104932995265),(1381,9298280537012527595635),(1382,139104597410001),(1383,66528238559257),(1385,34456636623030742931537938),(1386,30790016876566),(1387,1139547611097432272),(1390,193521630437408),(1391,129206508986507),(1393,14020088505352482938909),(1396,1558295503815794717),(1397,1098979471732318311),(1398,8523413693231168536710),(1399,1747432393037717551),(1400,1819489987075645487),(1401,129206509232273),(1403,139104932561077),(1404,120960977551507),(1407,139102986313901),(1410,1121520564580032626),(1411,1135026960650346603),(1412,1531950),(1414,8855477611153751400601),(1415,4126125166683064173642484422395012804478689324),(1416,11437499272096421175334),(1417,1044962121573064870),(1418,124258908258418),(1419,10470162465),(1420,127008760782983),(1421,1121528813870399654),(1422,11585118260682304167978),(1424,9150666030035836985376),(1425,16913219677),(1426,292766964819165209),(1427,62129386946608),(1428,869298093518168209),(1430,10469515297),(1431,12886179873),(1433,9335169526508390031475),(1434,213862662881379),(1437,121509995208902),(1438,1139539913509134509),(1439,1139539913509036205),(1440,1121528812259319953),(1444,4237642543515028428393852329292736487647207468),(1445,1139543212648005749),(1446,517973337956999210),(1447,75264524642109965081100456),(1448,1139547610761625714),(1449,1139547610761887858),(1450,130304208887976),(1451,132503232192687),(1452,1085496717980590253),(1454,515037464498629473723766415502),(1456,990463861641951598581708652594),(1457,1058466323317891187),(1460,103366515276324964273307654),(1462,213310893596689),(1463,9335169523759611019379),(1464,131951059410991),(1465,1117025214175772781),(1466,126457662332999),(1467,9298280536463375671411),(1469,1139547610493157490),(1472,85768014356507),(1474,3408064),(1475,1085495067438088337),(1477,1116998272918356000),(1479,11806425149670160719904),(1480,11437373171306787553299),(1481,1819518574713471015),(1482,6936696433977169445009),(1483,1139547609687883890),(1484,13651153631026661310514),(1485,109412398870107956040917039),(1486,4868293345967603203088656224075916),(1487,12322934004626561294350),(1490,222659493994568),(1492,747805852612901954708832616486),(1493,224308761436232),(1494,37783396502000237560561704),(1495,7464223873909382567510261274902572),(1496,297139765457171046425019449388),(1497,188029843726418),(1498,517946396431958042),(1499,1139547607540146290),(1500,11142342363015744405542),(1501,6125540256393235927987932551790632),(1502,13208337187768711438383),(1503,9187564044872695849074),(1504,12987070839973459787793),(1505,1058466322915647623),(1507,1121530463808970936),(1508,139103993192618),(1509,132506923425962),(1510,129758144454826),(1511,132506923524266),(1512,9335174026812368273522),(1514,4612104892778641981480),(1515,1558295504352665629),(1516,34760565381070958293868591),(1520,13356465085861937504303),(1521,1612416773058781222),(1523,1121528814138876049),(1524,1085495067438227601),(1525,11437526291494759424041),(1528,61479310120983581885907971940762877992),(1530,8195009592078595304595239553302568),(1531,960732746783178471124440047654),(1532,950361788171845811),(1534,1139543212647907473),(1535,37782363281649782474809391),(1538,11585037196439035723823),(1539,1139543212715114672),(1540,100615582834826),(1541,1139543209829310579),(1542,563012083009577008),(1543,33798608172834084745915700856586253414964740284426),(1544,2877773149089082458118),(1545,990912328974811250),(1546,7261399777570449922909246547361830),(1547,13577938677313427849320),(1548,134154512908402),(1549,1711436585662898236),(1550,108202661326189092844003375),(1552,129206173786285),(1553,1139547610090717298),(1554,1540340481685938263),(1555,13577938677313427013680),(1556,139104933027954),(1557,1139531116610969715),(1558,3506368),(1559,76472675437228434505547921),(1560,4612104892779514535976),(1563,8080637785666051260531),(1565,129758144053387),(1566,7084342435913606955041),(1567,26297014516404308202872842),(1568,1139547609687761010),(1570,1540278906014588953),(1571,8523413671236775043210),(1572,936862535235526801),(1573,1139531664151781490),(1575,1693419987324641335),(1576,1837662170402906144),(1577,1139540462795194525),(1579,111829881506892948957519927),(1583,8117432186925086769185),(1584,1824007880823758854),(1586,936862535504150543),(1587,702611573675876394),(1589,108203104088588605979025455),(1590,3800385095994014294027),(1591,111834936590322284357967927),(1592,136352328237113),(1593,481918149437284378),(1597,13577312604387119996975),(1598,96718677800160054364004384),(1601,127558852329543),(1605,8892371093253319565457),(1607,37782879758955350617096239),(1609,1657456613932236848),(1610,120410953375858),(1611,109416420787241579843117103),(1613,1040455771018895529),(1615,1540287703248683087),(1619,544759510679549847462585925770),(1620,7261682063565781206096727329161263),(1621,1139531116342124698),(1623,119857236893723),(1624,12886147105),(1629,1058466873409659027),(1630,4243233054552609906714),(1633,1139544860908814445),(1634,1058460275534078091),(1636,136349642924089),(1637,55616380669045303061651592),(1639,11585257889863609835570),(1640,435807790716356108556700885127),(1642,9335169526511544615120),(1644,1085494517749522601),(1645,1139539913039593587),(1646,9335137998015349252265),(1647,63228026216470),(1649,1612345298024603689),(1652,8634112156672665083962),(1653,91277847448039477437923375),(1657,68727597654096),(1658,1058466873409495197),(1659,68725584298016),(1660,111834272426527463511351346),(1661,136343804387383),(1663,1116998272918454304),(1664,23624130592),(1665,1810464),(1670,139104395567261),(1672,864757652599996448),(1673,139104060145696),(1675,57181517660198),(1676,487304290122605574295806762269036482232358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68c0f7807f0f4d 0x32f44e88c730646 0x1e3c3cf80750f26 0x49203fc18306ce) (w 0xdac33083ad077e 0x72c65e879d099e 0x4964e8826d04c6 0x7be29185390f61)) (q (w 0x238c1d683bf08aa 0x9b40e5879b056e 0xeec23781ee8527 0x2c4a0f7c79b08ae) (w 0x322c4218519153a 0x24243b18b2903de 0x7be3cf83650f4a 0x2e5c213848b029d))) (q (q (w 0x1b3443e81ef10e2 0xa643cd86af122a 0x98c19181250526 0x32f40e589d118e6) (w 0x1b2c1f987930f36 0x19dc33286cd10fa 0x23435789150c92 0x1fc43b82070f3e)) (q (w 0x21203ac18300ea 0x18ac2058bc306ce 0xdc53684870916 0x109c538407f87a6) (w 0x14dc29984c30b1a 0x1c641378bb50382 0x2161e987930d2e 0x49610188370e99)))) (q (q (q (w 0x6bc49f840b0e99 0x1fe03f810906ce 0x1e7464b84c50ee1 0x1984049874c829f) (w 0x1d3c049c79d19d6 0x24a0c1c7930396 0x19243c981cb0cca 0x1a0c2458890835f)) (q (w 0x21da101c10903df 0x311c47c4293997a 0x19bc29184c3076e 0x344c0e582070a72) (w 0x21dc63981830646 0x1abc48a86490cca 0x1932159c793006e 0x148c00683b7074e))) (q (q (w 0x2d242f0811b0f42 0x1ccc383868303de 0xdc3578915097e 0x1e9c3c983330396) (w 0x9f453c411b89aa 0x1e94107866f0986 0x231c0d787770236 0x1e9c43b820718e6)) (q (w 0x1e7c10182930566 0xd943c9874f00fe 0x12fc38386490c5a 0x1fe03a86af122a) (w 0x15b43bb848b14a5 0x1e845b888310c56 0x46e25f8707106e 0x4cc54987b10d05))))) (q (q (q (q (w 0x1e6c08d85491816 0x21dc14c8133840e 0x1fc3cd86cd10fa 0x10742ba41af80ea) (w 0x7d426184dd09ea 0x1a5c373811b0a92 0x87c3ce8181040e 0x21f40d788770532)) (q (w 0x1d403f879b0d9a 0x60413588ea835f 0x1b9c3ce8c97098a 0x72c35789150d2e) (w 0x148c2d08cc283df 0x122c23884730b16 0x72c34186af122a 0x18b41378c050646))) (q (q (w 0x21dc51c87930c92 0x1e7c3cd87930526 0x1e4c0e580928407 0x5d420e8cd88127) (w 0x24c341848b1206 0x1924332811b021e 0x21dc14c874f0f36 0x1e6c0d7879f0406)) (q (w 0x1fc03a86cd10fa 0x315c63086ce80eb 0x20dc49a407f8ef2 0x1e845e087a68127) (w 0x243a08dc79b0e9e 0x102c1ce41af8a92 0xd9403a87908407 0x6be08781ae80eb)))) (q (q (q (w 0x1e5a135c2f305e1 0x188c62842938c1a 0xa4c50b87a08567 0x18343d042b789a2) (w 0x2ae2179c79705e3 0xadc3cd82f30a3a 0xbca15bc07509a2 0x2d2c2c4430580ea)) (q (w 0x2abc0d784c31526 0x1b845d28682835f 0x25bc46f8589098e 0x1e9c34b87190f4a) (w 0x1532184c6cd10fa 0x16845e386bb0712 0x142c5a784c30b12 0xc140d7830916ee))) (q (q (w 0x1e5c13786970e32 0xadc26a83670f26 0x6be03a83650a36 0x9bc412814f03dd) (w 0x1abc48a86970e32 0x42c00d88e2829f 0x32f407e832d0662 0x1924332826f104a)) (q (w 0x244429c8a028037 0x4240e5835f0f36 0x209419186af122a 0x9a419981d68217) (w 0x6c3bb810b0f4e 0x9bc4128cbd17d6 0x192433b86cd10fa 0x1e9448d8b4e8037)))))) (q (q (q (q (q (w 0x1e4c3cb814f0036 0x134c182836710ee 0x1d41b281af0f3e 0x36c070894e8037) (w 0x30746368b910312 0x19dc28d81810732 0x42e34b86e70c92 0xa744d983851259)) (q (w 0x4020d7c3670a92 0xcbc3cc81d796ea 0xd94236821f0f2e 0x26cc437899a853b) (w 0x130c26e84f5155a 0x42c3cc8479192a 0x1e9c34b86e7053a 0xd943cb8793035e))) (q (q (w 0x21dc10f879d0302 0x1b44a881b6835f 0x25c3cc84f50eee 0x130c4758c1d09ba) (w 0x1e5c3c9854903ea 0x1e6c10f879d0302 0x1a5c37386cd0d96 0x1e6c366887d0532)) (q (w 0x21dc1b382f3035e 0x104c15d874e80db 0x1fba04bc7970e9a 0x304c49284a10212) (w 0x11e42618ab1076e 0x18b43c981cb06ca 0x2ac20d7c7a70c92 0xfd41cc86e10992)))) (q (q (q (w 0x1d341dd8101174a 0x6de366887d12de 0x2f820ebc1d70f2d 0x1e940eb827d041e) (w 0x1e9c0d78799036e 0xd9c1b2846d012e 0x245443b81cb0f2e 0x301a04bc7930d5e)) (q (w 0x6be1ab892d1366 0x1bc20588750e9d 0x6bc3d38b2319ee 0x24bc57485390eee) (w 0x1b2c04b879b08ee 0x1e7c0e582f30d9a 0x21dc3c9879700da 0x40200dc0750036))) (q (q (w 0x6c3c8406f8da2 0x424042401b86ca 0x340c03ac3d3090e 0x10c21686a6810b) (w 0x2ba45eb8bb5082e 0x1b2c3bb8b811062 0x4cc43b40438d9a 0x21f402181630236)) (q (w 0x146c1f9801b0d9a 0x2143cd87a10f26 0x21625c874e8087 0x2afc24583c7024d) (w 0x1e840b281610e9e 0x25e01b86cd10fa 0x1ddc07e80ad057d 0x192433b826f02c6))))) (q (q (q (q (w 0x2b63c98cbd040e 0xe8c0568c4710a5 0x1e7c43b820703de 0xdc2ec879309a6) (w 0x4246248048815b 0x291c1c9840b106e 0x1e643628c45073a 0xd9404b8763015a)) (q (w 0x10c366887d0d82 0xedc09540978036 0x20c457480490816 0x1e4c0b18777195e) (w 0x2143cd86cd0d96 0x1b3443e87a1012e 0x2b8a024c01b0086 0x1b6c64940858936))) (q (q (w 0x239c042877702c6 0x1c1c39980490f4e 0x10c00d8793097e 0x12629d80848087) (w 0xbca04bc4c70b19 0x1c3444140438086 0xd9c3c781cb104a 0x20c43cd40ad84de)) (q (w 0x58441b81250eee 0xb5c4eb40fd82ca 0x1d8c3ce878d0203 0x3f41b2821f0f4a) (w 0x2ef207ec0430036 0x1b9c3d0879d15d6 0x1a5c43b84c30716 0x3f45e883171852)))) (q (q (q (w 0x1b4021801b06ca 0x20dc1ce40fd8086 0x181408dc77702c6 0x21f407e801b0f4e) (w 0x59453c40fd8d9a 0x17dc48485390ec6 0x1a0c383848b070e 0x1e3c00d87a5097e)) (q (w 0x58c049412586ce 0x1e843d380490eee 0x12fc399879f0f26 0x24e07e801b024a) (w 0x4964508bf91845 0x24c00d83870e6d 0x12408d40438086 0x1ccc3c987a10f4e))) (q (q (w 0x10c36684bf10fa 0x10e07e879f0036 0x7d40e08921042d 0x152413784d10a5e) (w 0xe341c387088093 0x212049c0430036 0x58c3bb872b14ce 0x12fc39987a704b2)) (q (w 0x1d8c35487a481fb 0x122c03a87968237 0x1b4434181570f36 0x3f43a787a70ec6) (w 0x6c02187930126 0x3f6302877680eb 0x24c3d3807502c2 0x3a403640758036))))))) (q (q (q (q (q (q (w 0x23da036c0750086 0x21da03ac16106ae 0x1e7c32486650306 0x4043b1409380da) (w 0x43c4ff809302ca 0x4063ce80430036 0x212095c14f10ed 0x58c52c87770a72)) (q (w 0x4043d3809304b2 0x6c3c984bf0e66 0x104c3a640938086 0x1e5c00d81650e9e) (w 0x13d450541018126 0x55c43c840b0e9e 0x4043b182d7126a 0x10c0878ac713fe))) (q (q (w 0x3f2080c0930f2e 0xe74209874f02c6 0x1b3443e81010f4e 0x24e049801b0f2e) (w 0x6c087807513fd 0x277448140758086 0x24d42058cd902ea 0x1a0c24584910f36)) (q (w 0x104c49a40fd958e 0x59403c87628203 0x3f4049407984b2 0x1d43bb8043021e) (w 0x21dc2ed866e80eb 0x1d8c08d84c9159e 0x1ddc5b681610c96 0x1d3c24d8497126a)))) (q (q (q (w 0x6c3d280790d06 0x1d43d384d50f3e 0x1b404986af122a 0x255a00dc0430f26) (w 0x142c55689b30406 0x1b3443e801b06a6 0x6e021806d0126 0x10e3cf812b0f25)) (q (w 0x31ba036c9df13d9 0x1c643c9879d115e 0x14c24a40758d2e 0x14e3bb83350f36) (w 0x65a03cc53914c1 0x81c0f04093840e 0x46e103836e81fb 0x1e3a045c2070115))) (q (q (w 0x81c51e412b9032 0x55e1038a448267 0x21320b0caf30f1d 0x81c37a4163840e) (w 0x60e10388e882cb 0x1e3a0cbcb570f1d 0x81c5ce41b796b2 0x7861038aaa83af)) (q (w 0x7d20f7c2070b35 0x81c4b841f5840e 0x85e10387308407 0x1e3a12cc20704f9) (w 0x64c3c7427d94ae 0x96e103825a8327 0x1e3a14cca7f0f1d 0x81c0f1429d967e))))) (q (q (q (q (w 0xade668878e83c7 0x27e212fc20704bd 0x81c10042bb840e 0xb5e34e878e8403) (w 0x1e3a0eec1dd0f1d 0x81c1754245848a 0xc1666e878e85d7 0x1e3a103c207041d)) (q (w 0x1c3cc420f84ba 0x6040f7890684bb 0x134434b86e710ee 0x2f22184c79d000e) (w 0x209c2d08a8301fa 0x130c26e86e50e4e 0xdc43b818103de 0x1e743d287a109ee))) (q (q (w 0x6042a28834865b 0x25b42b781f110ee 0x1e5c5ba87f10376 0x97428d85d9065a) (w 0x1e743d287a109ee 0x6ee00d830908da 0xe3a094c1290f4d 0x2ba4111877710f6)) (q (w 0x58c29c83b70ad6 0x219c26180fd0a5e 0x60411c89071a2e 0xb1c2d088771506) (w 0x1f7c38386e70d8e 0x12fc34b86af0c12 0x4a42ec81bb0f36 0x5341b887a109ee)))) (q (q (q (w 0x1e943ce8793000e 0xb040ba41638036 0xd2c17f890b162e 0x6ee00d810f0a92) (w 0x2c421580db0721 0x162c49b8c6d0d6a 0x21dc0f787970d9a 0x1e4c268826f11be)) (q (w 0x8e6236851b0f3a 0x8660b180370431 0x21dc60e8c6d0311 0x273c49b80b101b6) (w 0x1afc37382190f2e 0x146c3ce87930d2e 0x9740b181bb0472 0x25fc58b41bb8036))) (q (q (w 0x12448581af1366 0x18b43c985490696 0x12600d81630c92 0x345a0d7c8df13c9) (w 0x57427a863d166a 0x8661b8808d17d2 0x24604a80910425 0x86427a84df0f2d)) (q (w 0x604048874f1416 0x102c0d78877092a 0x1c6402487a719e6 0x1a5c07886650dce) (w 0x6ec3cd83cb0c92 0x97400387a502c6 0x146c3ce87930036 0x2560038cda8093)))))) (q (q (q (q (q (w 0x130c4b58aeb1a2d 0x40e61483170206 0xd9443b8181012a 0x1e84024801b0f3a) (w 0x188c5d5806082c7 0x2c445c884fb09f2 0x21dc0c084df00e6 0x26a46228711007a)) (q (w 0x1e5c5ba87f1173e 0x1c1b884d1150a 0x1ccc36985c70f3a 0x1afc3248677097e) (w 0x1b3435a86970dce 0x1863d387a104ba 0x1a4431841f16e1 0x23ac1c988f1127e))) (q (q (w 0x42c3cb81ef0986 0x1e4c0b1806110ee 0x97434b86e70f3a 0x17d2030c0490036) (w 0x1684657887b094a 0x9741b889e500da 0x40c036c5d90f36 0x1abc1b288770302)) (q (w 0x15ba081c6970e32 0x57427d82370836 0x186c33d863f05ca 0x2c4415f80db18c2) (w 0x4442d588770302 0x1de44f2883d0226 0x9741b8826f0862 0x107c4ca4163825e)))) (q (q (q (w 0x20dc25b41af800e 0x21dc0858797035e 0x1e9c591805302c6 0x1e84030879b0206) (w 0x1b4c2e3879d0f26 0x192433b84bf0e0e 0x97434b87190d7e 0x285a030c0490036)) (q (w 0x58e030810389a2 0x6be08580e90f2d 0x1e743c9825d02c6 0x58e00d806110ee) (w 0x18f40ae8091096d 0xafc08980db0c2a 0xdc4137877901e6 0x2e4433284bf0da6))) (q (q (w 0x19dc3ce88770302 0x4bc591879b0c92 0x1e9c3c9816300a6 0x9740248061158e) (w 0x18443b81af0036 0x1e743c9801b04ba 0x14e1c988528093 0x238c48388ab00d2)) (q (w 0x1c3d088770302 0x1924332879f0f3a 0x12400d86970dce 0x2392030c7a50f26) (w 0x22b43a78127013e 0x1d8c034808f076e 0x33ac12788e30a46 0x14e443b81810396))))) (q (q (q (q (w 0x1c0a680370146 0x19943cf879d0f26 0x1abc48a86490cee 0x240c0ba89b304ba) (w 0x30458a4091821e 0x273c2138681090a 0x133c1b2834b0122 0x10c3d286970d7e)) (q (w 0x6c12e804900c2 0x1d3c21089b88087 0x60467588e3011e 0x1e7c3ce800710ee) (w 0x1e4c02486490cca 0x17a2048c0610036 0x188c0f883331756 0x2c7427e84ff11b6))) (q (q (w 0x72c67584df18da 0x197405880db10ee 0x1e9c0488797139e 0x1ccc3cf879d0086) (w 0x19243168665097e 0x12434b86e70d7e 0x6c12e87a50f26 0x29c00f83ae8087)) (q (w 0x23c3a78421038e 0x33ac471822300d2 0x1c0a688770302 0x1924332879f0f3a) (w 0x7e00d87930092 0x1c45b4406180c2 0x1eac1cd8877081a 0x1e5c5ba83b90e5e)))) (q (q (q (w 0x1e74021879b00c2 0x1ad434b86bf0f3e 0x12400d825d0d9a 0xc3c19181a28087) (w 0x192431680a913a2 0x1e7c3c9814f0396 0xd944e4812480c3 0xf41d6836a811f)) (q (w 0x14ec41685230646 0x18404787a71646 0x238c5c88b710462 0x6040e58ceb029e) (w 0x1e740a683f310ee 0x12fc39984cf0f3e 0x245432486770cca 0x9743c980490d5e))) (q (q (w 0x1863d080430036 0x8ac1c783231325 0x33ac0398223044e 0x1d8c17d88770396) (w 0x2e7c4d48c45007a 0x1e84030879716ea 0x19943cf879d029a 0x1a5c35f86490c5a)) (q (w 0x6c12e86cd0d6a 0x10e02187930092 0x13d4466401f803e 0x33ac26f822300c3) (w 0x10c00f879710ee 0x192434b86650dce 0x1e4c3ce80490f3e 0x1b200fc01b04ba)))))))) (q (q (q (q (q (q (q (w 0x1a5c357871919b6 0x2d8a021c21f000e 0x24610f8049800e 0x14e418581c11799) (w 0x1ddc24d8ae3066a 0x1ccc324862d0122 0x10c13787a7097e 0x7c10f801b0f26)) (q (w 0x27e28580ee8123 0x1de406c8113060d 0x1c64048879b19be 0x146c26a825d0d2e) (w 0x1e4c10f80430f4e 0x2092021c01b003e 0x246199825304c6 0x28e00d800708cd))) (q (q (w 0x29aa054c1310159 0x23c261866f0a72 0x24543cf87930152 0x305a054c01b0d5e) (w 0x2ddc086813309ea 0x130c12c8707197a 0xd9435789150cde 0x2b63c984bf040e)) (q (w 0x5e416980d70579 0x1b8c320862502ba 0x2b426480910dc2 0x130c12c84d7011a) (w 0x81c58e866f010a 0xd941b880a90f4e 0x1e7c0e584d5029a 0x12fc39987070f26)))) (q (q (q (w 0x2454324862d0cee 0x97402188770d5e 0x21600f80a30036 0x1a5c38c806d0d5d) (w 0x12941918c6680db 0x19bc29c8b5316a2 0x72c036808f0986 0x1abc48a87930f3e)) (q (w 0x28c00d804310ee 0x1d8a036c0850f36 0xe3c1c982fb188a 0x309c20582230802) (w 0xd409984f507f2 0x1e5c1db825909ae 0x24bc29183230986 0x2c8c10385e90cde))) (q (q (w 0x2143cd806d0f4e 0x1ccc35f89150146 0x12fc34b86af0e0e 0x1e4c021879f0396) (w 0x6c12e814d06ca 0x2e6200dc877003e 0x135402384c704de 0x1a1446f84c8803f)) (q (w 0x14ec432816d04f6 0x1c645d286e1003e 0x1bdc28085030e66 0x208402784bf0d2e) (w 0x1e8426a87970e7a 0x133200fc7a50f4e 0x1e4201ac4c318ae 0x1e8200dc3650036))))) (q (q (q (q (w 0x1e741578c710c12 0x1472021c01b0f4a 0x1a2a027c04309a2 0x25fa036c767097e) (w 0x2cb439281391412 0x1a2c3b385490f2a 0x1e94021804f097e 0x276a027c01b0f2a)) (q (w 0x1e4c3d3832b0252 0x1e4a042c01b0f2a 0x23e00d8795027e 0x10841cb8bc31429) (w 0xdc0478b2d0e4a 0x1c02047c01b0f2a 0x181c0f885ad09fa 0xcac1bd84a910f2))) (q (q (w 0x146c047879b1646 0x1e9c638879d0f4a 0x6c3d087950f26 0x12d448f8578811f) (w 0x17bc22685b70816 0x88c6278c9f09ea 0xdec39386c104ba 0x1e5c25f86cd13b6)) (q (w 0xcac04287a1011e 0x1e54638804f0f4e 0xabc3c987a50f3a 0x39c305404f8036) (w 0x122c205897c810b 0x168427a890110da 0x276a047c5ef10f2 0x8941bd40a38656)))) (q (q (q (w 0x110c51740a98672 0x30600d8794815b 0xba06bc4d112cd 0x35c25f86d31a02) (w 0x2e5a073c2f3009e 0x15b2077c48b0646 0x14b40e085390246 0x1fc44d483b70a6e)) (q (w 0x97426881610f2e 0x2e1433f87930e4a 0x1b3435a84bf0e0e 0x6c073879d0f42) (w 0x436252802e81e7 0x6c0738b2f01e6 0x36c37540e7809e 0x3ce0c082bf1722))) (q (q (w 0x6c08d41238606 0x39c099c2af0253 0x212c01d88b881cf 0x2fc209cc7c110c6) (w 0x4e4137832701e6 0x1ee411a8169052e 0x199425f868b045e 0x1a5c38c86490cee)) (q (w 0x4e6191898281e7 0x2d4209fcc290f72 0x53e3dc83230a9e 0x7ac0e980af0cb1) (w 0xae415e803b0022 0x604431884b1622 0xc940bc8bf082bb 0x1f0413783271622)))))) (q (q (q (q (q (w 0x58e11788a302ba 0x576117815d1145 0x2e4415f80110c29 0x2fc430e818110c6) (w 0xb24186830b0386 0x8bc0b18375059a 0x1e9a0b1c26f04ba 0x68e0608105820a)) (q (w 0xf4c4d18a3b00a1 0x1e8441787a6835f 0x1e620e9c0c10377 0x3cc3ba81f188ca) (w 0x1a2c2e3882f135e 0x70403c4207897e 0x2c8c3ab894b0c0e 0x9743cd84310f2a))) (q (q (w 0x14d203cc26f0f4e 0x1e543ab82198382 0x6c3c9826f0f4e 0x25a113c4d101ce) (w 0x187430a86e3086a 0xc3430a40978c4a 0x2fdc15f8b9101b6 0x136443481368457)) (q (w 0xb240e882b10f3a 0xcac3f98a4b034e 0x146c0d784c30f4e 0x192431684bf0d16) (w 0x1e9a0d3c6970dce 0x4d43d041af81ce 0x39c00d81a7035e 0x1e5a0d3c7930182)))) (q (q (q (w 0x69c17941af95ba 0x8c60e98792834f 0x1f420d3c0e7034e 0x8de3ee87cd19ee) (w 0x69c00d81610e49 0x1fc4388843a8473 0x12fc369846d04ba 0x1e9c36686c10d6a)) (q (w 0x1cf2127c7970f3a 0x1e5c12787a11646 0x8e40d3822701ce 0x102403e82428473) (w 0xf4c26184e10726 0x95c156407d83de 0x218c0e081c9075a 0x1e84591822f1772))) (q (q (w 0x6045c88725011a 0x1e9c195879b04ba 0x42c3cb807d0f2a 0x1e743c987250302) (w 0x89c073801b165e 0x12fc39981a704ba 0x1b2c32486770cca 0x8e434b86e70d9a)) (q (w 0x48a073c0e900fb 0x28944258297059a 0x192433b86651026 0x40e081807c8217) (w 0x147428d81a30f25 0x1e4a091c07d09a2 0x40c28e812300f2 0x40e268807d0036))))) (q (q (q (q (w 0x7443ce8b750fd9 0x1fcc52582cd0592 0x285c26187a70656 0x1a2c28d84650f32) (w 0x1b9c324862d097e 0x30407387930d2e 0x40c027807d0aae 0x1e9c06387628247)) (q (w 0x155c06087930246 0x48e081804f00fa 0x1e6a0d1c10f0981 0x68c51c41a78da2) (w 0x48e027807d0246 0x36406d8639022d 0x18b425e87e5061a 0x6dc0ba41d18c92))) (q (q (w 0x13d452041b78b26 0x6dc26184db044f 0xe6434b86e7048a 0x9743ce87250f2e) (w 0x1f400d81030246 0x13e09980e7009e 0x1f600d82af0239 0xc9c19281a1002d)) (q (w 0x19dc4ed8a251622 0xc3200bc26f0c92 0x194430c8643064e 0x140c2d3868d030a) (w 0x19fc33b80db01b2 0x192425e88790bde 0x39e137801b170a 0x39a081c4a11975)))) (q (q (q (w 0x22dc03e825d09aa 0x1e4c3d082af0f4a 0x47600d804f0f2a 0x2163b3887f0109) (w 0x22dc047c08f0f5d 0x47400d82af0f4a 0x188401c8bb4823b 0x2fac4bc816d041a)) (q (w 0x36419383251622 0x9741bd867701b6 0x8bc1378649097a 0x1e843c9879502d2) (w 0xabc00d87a5116e 0x18b43f186888247 0x61619586950cee 0x1e9a091c1230239))) (q (q (w 0x1a2c3d2876718fa 0x3040918793097e 0x6de06d86628343 0x4bc3c58beb17e9) (w 0x186c3108637022e 0xc2c18681c3036e 0x16842f583230fca 0x163401a8589086a)) (q (w 0x1a5c33b862d0e32 0x97426a851b0c92 0x4740fa84c304de 0x6c09181a10f26) (w 0x70c04b4123809e 0x19240c287a6812f 0x3040918c710343 0x1e4c08e801b055e))))))) (q (q (q (q (q (q (w 0xa4a08ec04f043e 0x30a091c7a112ce 0x292400681750752 0x7744858127004a) (w 0x46c2a7849f079a 0xabc00d811d009e 0x129451f402599b6 0x1d8c1678016824f)) (q (w 0x17ca0e1c4d508ca 0x7762de83590a9e 0x14ca061cc250185 0x27ec1ad87b11276) (w 0x77406181750aa2 0x18b436086cb199e 0xd4218871d0e36 0x1e6c13781c30f32))) (q (q (w 0x30409180250f26 0x6c08e804f0236 0x16f45664025855e 0x1524182886d02ea) (w 0x46c012850b021e 0x13c08e82af0036 0x48e117856a804b 0xa7459781dd02e9)) (q (w 0xabc08d41c384fa 0x6c09981c28473 0x70e012804f023a 0x5d42a889fb0409) (w 0xd438d86c10186 0x77404080950f36 0x6c3c98725165e 0x9412e804f023a)))) (q (q (q (w 0x2562de8126804b 0x6c3dd80350fa1 0x46c01240c3809e 0x96157801b0386) (w 0x23bc0ab81930019 0x29f417b8a3b15f2 0x122208dc04f079a 0x2ed42c68109084e)) (q (w 0x1e4c34b871904de 0x14cc26181c10a56 0x1632093c3cd0236 0x109c34b87190c22) (w 0x46c261812714e2 0x1e401a879a8237 0x6c0828236806b 0x1e6012826b0a36))) (q (q (w 0x1a5c38c803504b9 0x220201ac04f0036 0x9408d81610036 0x41600d81610e4a) (w 0xd63c980250069 0x1e608d810500f2 0x4163c9802503a5 0x1fe3ee807f0fa1)) (q (w 0xb34185830d012d 0x1fc0d083750592 0x19dc3168719036e 0x9bc12e86490d2e) (w 0x1e401a810480ff 0x2c8c36f40358236 0x6c3ca80798f4e 0xd408e811b004a))))) (q (q (q (q (w 0x1c9204bc793009e 0x6c04b810585ae 0x49e08e804f006a 0x30a0abc00703f1) (w 0x2f9c3aa40c38de6 0x146c03f416182b6 0x1d1c061816109aa 0x25c003825d02ae)) (q (w 0x6c08d8035024e 0x96012811d009e 0x320a01ac1bb0f25 0x9410f407f82ee) (w 0x2c1004025809e 0x22bc6818348809f 0x943ce86970e32 0x2f5204bc79304de))) (q (q (w 0x16c2d5827b0112 0x22bc45887a711ce 0x1e5416c82350f3a 0x12fc383868b0f42) (w 0x25c13786af122a 0x226012801b0f26 0x119424682cf0ec5 0x1e843cd8cf90f32)) (q (w 0x22403e801b0f2a 0x1a5c38c879304de 0xde40e84089804a 0x1e543d0832b0b06) (w 0x162462b85a30b56 0x9bc34b8719098a 0x4c41a4409784ba 0x315c3cd80970f4e)))) (q (q (q (w 0x2cbc262826f025e 0x9743cf879d0f26 0x1a5c38c801b0112 0xcac26c4089804a) (w 0x9c45b040978f4e 0x274061c8dd0c8e 0xb240b38bb903d6 0x60427b84fb171e)) (q (w 0x1f0c3dd87c51312 0x6c3e08ce91952 0x199425f868b055e 0x1a5c38c86e70c92) (w 0x19ba08dc089004a 0x9842ad8ceb0ac6 0xabc3e987d70faa 0x1db407981f0823b))) (q (q (w 0x22408d811d0ffe 0x1a5c37386af122a 0x6c01286490cca 0x22544d788010b8e) (w 0x47425f868b0ffe 0x1abc48a80890236 0x192433286970dce 0x2c42079c01b004a)) (q (w 0x20940c08ceb06e6 0x314c3d9412784de 0x5b40bf853918c2 0x5a411a8bb9175e) (w 0x1fec0fe88a9045e 0xc8c1928327024e 0x3cc0e58cbd104a 0x6c08d826f023a)))))) (q (q (q (q (q (w 0x12fc383868b055e 0x1b9c32486770cca 0x9435789150d2e 0x1eea079c5d90112) (w 0x1924332801b023a 0x1abc48a86970dce 0x1dfa08dc089004a 0x114c46e858d052a)) (q (w 0x13ec06d80d91772 0x1f141c0818111d6 0x1f046748ca90f86 0x1b9c3248665055e) (w 0x22401286970e32 0xb440ae411d8236 0x1a2c3ff87f902c6 0x18b433b8665097e))) (q (q (w 0x9434b87190c92 0x4742ec811b0112 0x1e720abc0f304ba 0x97408e8157024e) (w 0x192433b866501e6 0x1ef2079c11b0112 0xfdc20580690806 0x20340b38393076e)) (q (w 0x1f2c0c088eb12a6 0x1f0467487c30f8a 0x192433284bf0e0e 0x1abc48a86970dce) (w 0x3cc08d8089004a 0x1ffc103819a823b 0x12fc34582af0036 0x3cc08d8089004a)))) (q (q (q (w 0x49c1a14157823a 0x9720b0c26f0396 0x61419581810456 0x58440187f902ae) (w 0x46c079811d04de 0x199433b862d0112 0x31c2044c0250c92 0x135400b82af0036)) (q (w 0x17425c874a81e7 0x9c58688430ede 0x5c16784bf0da6 0x3cc01284d309aa) (w 0x5e04480c10f26 0xfcc61580f50f35 0x1e840d780278f32 0x135425f86d3002e))) (q (q (w 0x39c3d040178112 0xabc00d87a518e2 0x974060808909aa 0x2b0a073c0170f26) (w 0x105402e8c2b00a6 0x1b0412e80070182 0x2212079c0170d9a 0x5d40408c2f056e)) (q (w 0x1e6c098809501a2 0x32c45978415029a 0x44c1ca880e812b 0x252406c89fd089e) (w 0x10c44f28cdf0772 0x1e5c13e87a1012a 0x134c00d879f01ce 0x1ad412e80c10112))))) (q (q (q (q (w 0x5c3c986cd0d96 0x3cc01286970e32 0x16c55e8b22802f 0x1e9c04b87a100ba) (w 0x12fc345801b05e6 0x16e3c980c1002e 0x1e4c19580250055 0x4b2015c0170f4e)) (q (w 0x160c1bc81d108da 0x4bc12e897b0b56 0x9bc3d3832b165e 0x30401585c70f42) (w 0x5c012801b0f3e 0x2c8200bc05b0f26 0x2c34013402b8036 0x22426a84d30ec6))) (q (q (w 0x5c25f868b135e 0x1e5a013c0c1004a 0x1e8425f80271046 0xb2419c8bb0804f) (w 0x213c3dc880d0246 0x1f0c3e287cb0a76 0x12fc383868b09aa 0x22401585c70182)) (q (w 0x5c01382af004a 0x30400b80270376 0x5140648446804f 0x236a015c4a31956) (w 0xc9419380d902f2 0x209401c86751772 0x1e7c51381cb197a 0x19dc13781b70cca)))) (q (q (q (w 0x8bc12e80250c92 0x5c06087930f42 0xa7c57b4017804e 0x5c15788a1024a) (w 0x21f440e8b52804f 0x2e3c31486930a72 0x122c29c86d880b7 0x16c1918b9716a2)) (q (w 0xce43838bae80b7 0x5a43dc84bf0592 0x20fa02ec895045e 0x1ee420b82cd1862) (w 0x226117882902d2 0x25617e8a63176d 0xf8409540979852 0x1684068c4a50be2))) (q (q (w 0x20439c40e78bde 0x312c03183e702ea 0x122c0a68a6f0be2 0x168407387970e7a) (w 0x32c43d28c710bde 0x5c1578b2f0e4a 0x25f2040c01b00fa 0x16cc337844f0ac2)) (q (w 0x191c325871f0992 0x17bc19283270c3a 0x31c462788a30a06 0x1a2c15787950f4a) (w 0x1abc48a84bf0e4e 0x3ce488849c81cf 0x19b442b80d91461 0x113c07985630132))))))))) (q (q (q (q (q (q (q (q (w 0x199443c85ef0a02 0x26635789150c92 0xe8401e8b690781 0x174433785250a02) (w 0x189437186a50992 0x245436686c10e4e 0x5e411788570d5e 0x19940e58bb902fe)) (q (w 0x228c19383250c92 0x3ce25f868b05a2 0x20204cc0990e79 0x6c2ec879301ce) (w 0x1e7c00b804309aa 0x196a040c7a1004a 0x1e6a073c22101de 0x3443bb860f041e))) (q (q (w 0x1e5407382931852 0x1e8404080170036 0x2cbc04a8cb081a3 0x5c614801b01a2) (w 0x940408027099e 0x16c3cb40278266 0x2d2202dc7950f42 0x2063ee87db0122)) (q (w 0x1e7c096820f0e49 0x1e4c013801b00fa 0x10c00f87a1004a 0x7e03e80270f26) (w 0x3ca040c0810fad 0x1e941178c8f0132 0x2040aa8cfb04ba 0x1abc48a804309aa)))) (q (q (q (w 0x7c25f87070e66 0x1e4c01380250f3e 0x24603e801b002e 0xfc31083b304a9) (w 0x2bc41368bad0dda 0x173c112822918e6 0xcac58e8757189e 0x2444048807191e)) (q (w 0x30b436081cb04ba 0x20467d862d0e4e 0x1abc48a804309aa 0x1e7c25f87070e66) (w 0x192400b879300fa 0x7c00d8025004e 0xfe01387a6803f 0x10e3cc839900dd))) (q (q (w 0x171c11985650e99 0x276c16487a10fe6 0xfc00b801f0656 0x74201fc7930182) (w 0x20a41bc823304ca 0x14ec3c184b5091e 0x1e8412e832b02aa 0x7c2e3879f0f4e)) (q (w 0x9400b8793004e 0x1e9a00bc03f0182 0x9e67d801f8146 0x31c401fc0e50f49) (w 0x1f6060801b055e 0x21e427a84230af9 0x31c43d28725010e 0x5c00d82af00fa))))) (q (q (q (q (w 0x93203ec01b0472 0x14e4412866f04c6 0x2062fa85f10646 0x212a048ca210a11) (w 0xaea04ac1c5044a 0x3ec51240998aaa 0x29d44aa40a38e9a 0x2d605a811681a3)) (q (w 0x27fa073c249161d 0x68c00b40ef821e 0x9fc073407d80fa 0x1b9c324862d098a) (w 0x1c6413786af122a 0xc32073c2cd0d2e 0x2e44085861506e6 0x2fdc232879901b6))) (q (q (w 0x60409382bf0eda 0x192431686770cca 0x1d2079c2cf04de 0x1ff203ac02500fa) (w 0x2d42c640e781ce 0x1e7445786d10c0a 0xc340f4816d0c76 0xcac3f987571136)) (q (w 0x7c16482cd01ce 0x18b42af879505b2 0x1c6413785c70c92 0x5c00d87930d2e) (w 0x7e03a802500fa 0xdf451283371a31 0x1a5c37384bf0d16 0xb241668c14816b)))) (q (q (q (w 0x1f2c0c08095016a 0x1f0c3dd8ce90f82 0x199400b855f0036 0x1f434b86e70c92) (w 0x3cc0c240b5804a 0x1e540b088030ff2 0x1d42e3801f016a 0x6c32486650cee)) (q (w 0x45a00fc02500fa 0x6c444d8b930c76 0x73c1cc832b03a2 0x16343cb8795086a) (w 0x4bc02f827b0b12 0x2cbc39284c50d5a 0x5c00d87a70f3a 0x1c6400f879f04ba))) (q (q (w 0x1f435789150d2e 0x7e3c9826f004a 0x1e4c00f81610f29 0x6c32486650cee) (w 0x7e012879f00fa 0xaf419b82291581 0x1a2c1be8a250572 0x1d63248677097e)) (q (w 0x10141c98a5b1549 0x9a05ac41d051a 0x11944c2402780fa 0x39e20e857b07c2) (w 0x39c23c80430f2d 0x1b443b182230f36 0x1e9c3ce80c70fe6 0x133c15780c1004e)))))) (q (q (q (q (q (w 0x1e4c012807d003e 0x10744dc4027802e 0x2ec221800c8087 0x108c09e829914e2) (w 0x21c6588b2f029a 0x18c05240c78e4a 0xee420587ab00d2 0x1e5c063879b0e5e)) (q (w 0x1c943ce805f010e 0x1e7c12e814d165e 0x9400f80170036 0x28c41d6401f804e) (w 0x9b45778039057a 0x6043308c7306f2 0xcac6478757163a 0x1c943d3879d011a))) (q (q (w 0x72c324862d0cee 0x1e7c0608793003e 0x9c012807d0036 0x1c9c0308c4e803f) (w 0x1e9454f8223097e 0x1a2c00d82af18e2 0x30403e8017097e 0x21e40d48850804f)) (q (w 0x1ca201cc2d502f2 0x2bc437686ab0766 0x26f4282405f844a 0x5c05180c080c3) (w 0x30c2063c027003e 0x1a0c40987550832 0x184c11180870e9a 0x1f43e580c7059a)))) (q (q (q (w 0x7c01380170182 0x2c6c10d8612810f 0x7c00b802509a6 0xa8c0604025804e) (w 0x21c03e84bf0d16 0x16e40cb861280fb 0x9c03e82c7178e 0x414012801f002e)) (q (w 0x9c00b801f0036 0x19c00bc2af0252 0x1e4c09a87a6803f 0x9600d87a10f2a) (w 0x26a013c0170f21 0x1c1c0f940678052 0x20bc3dc8169097e 0x1e943c987950f3a))) (q (q (w 0x146c00f801b0f42 0x21e03387a480fb 0x119a03ec02700fa 0x20dc01680e3119e) (w 0x5dc42b806905c6 0x150466488510cca 0x8bc0b481cb0c92 0x1e4c3cf87950f3a)) (q (w 0x7c00d87a10f4a 0x9c043802700fa 0x102c66a8b2280fb 0x1e943a683bb0552) (w 0x31e03e86cd10fa 0x26041db8b730a45 0x2e1448a874d0816 0x1e443d2807d0136))))) (q (q (q (q (w 0x31c3cf81cb002e 0x1f600d8793003e 0x5c03e80870f21 0x17243a2812280fb) (w 0x1b8c38184c70b12 0x1c645dd86250606 0xb7c34587070cca 0x192434b8325064e)) (q (w 0x8bc3dc8169097e 0x2c8c19588ba810f 0x87c0d687e10f4e 0x1ddc0da8900818f) (w 0x258c445848b0f62 0x54c26181b30862 0x1e641f981f50a92 0x87c04387a1018e))) (q (q (w 0x7c26a87910a36 0x1e943c98795002e 0x2c8a043c01b00fa 0x1e9c19588bb03fe) (w 0x1e9403e821f010e 0x5c3c887950f26 0xc9407540878036 0x19243dc81690cca)) (q (w 0x13543d080c7845e 0x20aa073c79f0396 0xe8c44781bf076e 0x8f40dc40f38396) (w 0x3d40df879b0726 0x1b0426a83f309a6 0x245432486650d9a 0x204a07ac79f0d5e)))) (q (q (q (w 0x172c1da88e101d6 0x20407285a105b6 0x157c0e584d501ea 0x192433284bf0e4e) (w 0x202c20586af122a 0x408b40818f3e 0x189431a863b00ca 0x8941148af10166)) (q (w 0x2a2c302889718e6 0xcac3f980ed0eae 0x3cc3cc80810f4e 0x199448a848b0816) (w 0x202c360887d0d16 0x12fc32486af0d06 0x39c3cf81cb0d9a 0x7c3c98795010e))) (q (q (w 0x6c3d2807d002e 0x8440e480048003 0x101c06e80690c66 0x337c4f183930032) (w 0x3405581030f36 0x1c94078841f198a 0x1e4c6588b2f0052 0x8bc03e821f04ba)) (q (w 0x199436686c10f2a 0x1e44000801f0c92 0x662032c01b002e 0x20600d8b2f0696) (w 0x237c19584af12d1 0x1e6c04087a71646 0x1c942108947047e 0x5c3c88cb1165e))))))) (q (q (q (q (q (q (w 0x412e87950f26 0x1943d0807d043e 0x102c59340658036 0x326c01884f5014e) (w 0x205a043ca9109da 0x21c2618ab1076e 0x8bc0a68cb10e4a 0x1e845dc806902ee)) (q (w 0x192433287950396 0x1f43d0822f1452 0x192433287950f26 0x400f80650f3e) (w 0x21e00d80170f22 0x134c4f18393037d 0x229c6258a0881cf 0xd2c083879b01ce))) (q (q (w 0x199436686c104ba 0x1084597879f0c92 0x39c3cd40ed8e4a 0x1e543c9814301cf) (w 0x199436686c104ba 0x7c032879f0c92 0x21c00087250842 0x3ce00d87a500fa)) (q (w 0xdc0068c090159 0xb7c1148a9e815b 0x181c14a853f10be 0x2b43cd8b230952) (w 0x98c08480b301e6 0x1e9c195875718e6 0x32c4597802901da 0x72c3ca87a500fa)))) (q (q (q (w 0x1e7c25f868b0f26 0x1e44000801f00ca 0x6043801b002e 0x13440f780d70049) (w 0x53c00f4029803e 0x30401487a10002 0x3040dd801e8053 0x142014c0290f26)) (q (w 0x8ec0634051893e 0x1e8400f84d5002e 0x8c401480c10f26 0xebc5274029803e) (w 0x19639280070042 0x9c59780210485 0x3f203ec01b0002 0x2f2420f805514ba))) (q (q (w 0x12da043c01f094a 0x21f408986a7082e 0x252c36689ed0b52 0xcac3d08b230952) (w 0x10c404387a70182 0x2cbc12e851b07e6 0x1f43cd87930e4a 0x32043c01b0052)) (q (w 0x13344c5804f037a 0x6c032807d010e 0x40138021003e 0x1dda014c029000e) (w 0x325c194853918a6 0x1ee448a83230f26 0x7c014801b170a 0x30401a80c10f42))))) (q (q (q (q (w 0xefc6074035803e 0xa5c193817b0e2e 0x204c4288b851562 0x1e7c11781cb144a) (w 0x1e843ce88af0f36 0x6c2ec80c10f26 0x7c01480010b8e 0xd4012404f806a)) (q (w 0x4fc3d34025809e 0x1e4c3ca87a1105e 0x7c000801b004a 0xa0c2218870804b) (w 0xd60108037001a 0x31a027c41f00a9 0x1e543d0879f0396 0x6c01284d50f26))) (q (q (w 0x9600f8029002e 0x284201ac0351245 0x30a45db82ed0292 0x32c401b814080fb) (w 0x13a459d8ca6810f 0x2e5420f87e700c6 0xa0c06f80c9058a 0xbbc392814d001a)) (q (w 0x8401280871962 0x13c00d80270002 0x13e00d80250e4a 0x72c29d848f11d9) (w 0x20cc1db88e4815b 0x72c01380210f3a 0x28a403487930f3e 0x9400386490cca)))) (q (q (q (w 0x1e8411780290002 0x31e00f801b0f2a 0x2c9c615840b01cd 0x31c27684f5184e) (w 0x1c1c360866502ee 0x12fc366864910a2 0x9412e800709a6 0x6c3ca87a1045e)) (q (w 0x7c014879f0396 0xd409640c78f26 0x1e7c3d08007099e 0xd60108b2f010e) (w 0x28a45dc80131821 0x1cec08981110cca 0x2c8c191882d015a 0xd403e804f0f4e))) (q (q (w 0x23406380870f36 0x841f98b2f0e4a 0x8bc0128001004e 0x72c00d87950f42) (w 0x1e4c00f80290f3e 0x122c2058ad68027 0x400986830e9a 0x5d420e8972804b)) (q (w 0x29540fc84d31316 0x4a014caa70a16 0x107459d403581d2 0x133c611850d14f6) (w 0x40138021006a 0x33c021404f8026 0x29c44d64087899e 0xdc0068443083a)))))) (q (q (q (q (q (w 0x26645bd40ad8042 0x2a02063caa70a16 0x33e482849f087e 0x33c3d3841d0fed) (w 0x860108037001a 0x843cd80251571 0x2d345588539076e 0x40098027115e)) (q (w 0x72c3ce801b0f2a 0x1e4c00f80350f3e 0x1e9c04381a68043 0x9c01a8021009e) (w 0xd043d340218026 0xa63ca8029004b 0xa405680c700f1 0x6c3c987950042))) (q (q (w 0x8600980270002 0x2612014c32b02dd 0x12c201ac833076e 0x1e7c0e58035177e) (w 0x1084003879d00ca 0x52a01ac7251682 0x5d415580631532 0x142c4b98bc712b6)) (q (w 0xbbc2108b41006a 0x32c459787250f26 0x4c00f80270036 0x6010814d0002) (w 0xff2009c17710a1 0xbca010c21300fe 0x269c00f40278002 0x6c00087950fe2)))) (q (q (q (w 0x17b4123807a806b 0x13ac0bb84c310a2 0x2f40dc839309e2 0x13d4010807100e6) (w 0x7c1178987164e 0x1c1c44c86b30d82 0x17fc366840f12fa 0x1e4c28d821f097e)) (q (w 0x1fc43cb801b0f2a 0x13e013825d0002 0x2eec16d832506f5 0x72c593853d0a06) (w 0x226400f822f130e 0x13c3cf85ff117a 0x1e4c3d280170fe2 0x400d87970f2a))) (q (q (w 0xd63d0803509aa 0x13e10b82031879 0x1e6c21383d90911 0x1b041cc8a33129e) (w 0x112032c25d0d9a 0x34c162828b0542 0x23bc479804f00ca 0x2cbc0008797029a)) (q (w 0x1e4465882ef0f3a 0x6c00684d1002e 0xedc08f8c36808b 0x72c45988330f36) (w 0x3402c80450f3e 0x2cbc0008797000e 0x1e742ff86f70f26 0x129457f40458036))))) (q (q (q (q (w 0x62c4cb8175187a 0xa2c16280630046 0x114071802d0106 0x32c41778b2f029a) (w 0x5c01387910036 0x9e45654045806a 0xc41628515009a 0x2c06f8ccb042e)) (q (w 0xbbc59780450012 0x9c3c8801b1962 0x11600f8035002e 0x1e7c2988539130d) (w 0x13840e081cb0986 0x1e5c1cc8793111a 0x13612e801b0002 0x98c3ab820d173d))) (q (q (w 0x24da027c5ff0d66 0x1e9a032c2c501a6 0x2cbc12e810d009e 0xc8c5db87a6809f) (w 0x1e7c0e588250eae 0x5dc0328263009e 0x3044d483b7009a 0x1acc374801f008a)) (q (w 0xbbc2ff88bd1132 0x32c459787930f3a 0x1e4412e801b0f2e 0x401a8017004e) (w 0x13600d8724808b 0x130c559404f804e 0x75203ccaed058a 0xfac0eb81750096)))) (q (q (q (w 0x70461d899f0aa6 0x1e40bb818d111a 0xf4405d879b0862 0x7c1778007029a) (w 0x1a5c38c85ff1132 0x5c3c8800104ba 0x32c401a87a1008a 0x6c0138b2f00b2)) (q (w 0x13d4521404b809e 0xb0c06084f1045e 0x1e5c00f800d0096 0x11400b87910756) (w 0x1c000804f0f42 0x2d8c3cd404b804e 0x1c00080790862 0x37c12e82ef165e))) (q (q (w 0x6c65880170f22 0x170c1ef866a80b3 0x175c0b9855303f6 0x267c27281d7014a) (w 0x5dc44681c10a6a 0x2c045806300b2 0xbbc597814d0096 0x1c642ff8899003e)) (q (w 0x5c3c880010d2e 0x13c01a87a1008a 0x2e013801b1962 0xb416280830515) (w 0x534004819501c6 0x13ca004c0170f22 0x1e7c26981cb042a 0x226400483ab0016)))))))) (q (q (w 0x13c02280070bfe 0x1e840008793165e 0x1e4400d8cb105de 0x7c01a8017004e) (w 0x274c0ed819c8017 0x14d44c58b5502ea 0x53417c84cd0f46 0x249a025c0170f22)) (w 0x22340bb84f109ea 0x1bec37886650e0e 0x72c3d380010f2e 0x16600d87930f3e))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695930),(1,60150102410084754279964678472482504744),(2,220453289410566),(3,1761313),(4,4685697187754530698436630998310945),(5,16107651187),(9,91812442529834),(11,1523767),(13,1581242),(15,1523758),(16,6775072593529606585026371066912782),(18,76171514199764853515051040),(19,16107651104),(20,309519466605546557306485162016),(21,5131991912145547659635698408038515),(23,1139547610694778994),(25,465521978768795551508016021619),(26,16644964538),(27,14698537099),(28,544965794636054569),(31,1139547049529114656),(33,1085493968732078287),(34,1080990366889549937),(35,15503081578),(36,1058466319492341793),(37,616565172479255254269340565537),(38,12483428385),(39,16107651216),(40,1139539913039536262),(41,13892698183),(42,114363102011531),(43,127007485730951),(44,898820639481938468088897740847),(45,626472924366038432229672476704),(46,309519165960705304820040720416),(47,3813582616319374351706124824762384176768229423),(48,309518863618569940569451634728),(50,55617340012335919782355023),(51,1035941726030602273),(54,76473450479681260552118304),(55,4612199476618966122528),(58,20771499789783863402317223239897890848),(59,1085434034408267808),(62,9335174024610123587698),(64,9335137998012329295905),(65,55315034689386229911437448),(66,5132046388158102042500213548441632),(68,37783101309038718016151584),(71,1085496710933667896),(72,36271907132028932963270696),(73,819747502366441519),(74,91277847448042775972798509),(75,9335174024608378724466),(76,76473745654668521614262319),(77,126456119214201),(78,517972787932028935),(79,75264524660127114853007475),(81,9187564043215508537376),(84,562985691307696173),(90,13208954238095219023910),(91,517972787999858726),(92,1612416774937829446),(93,14698127499),(97,33798608172834084827045338062267115496124772057094),(98,96723363592960381536296992),(101,8117409665079062012051),(104,9335174030109829611634),(112,7261870192064704909931283600498710),(114,1139477230540750880),(117,411078048215947592297046454630857218318378),(119,139104395132983),(123,1085495067505451150),(124,1035947775425626227),(128,136344743706641),(134,1139547610694262898),(135,139104395567159),(138,2139948428184489377798),(145,13577312604388730609711),(155,8670956116774625615904),(156,16980541501),(157,62871116281940435107168392),(159,76473745082646486946537504),(163,1139547610694770802),(168,139104395862189),(172,544999332760715296),(174,435612943369210359391100203294945976967215),(178,8523413684433464639535),(180,508942495779250208),(181,18943669410322057190275958781503733807),(190,13208413748962376736809),(193,69823804979453883109654575),(195,747804643539490373091471999016),(196,4206335084793312657414),(199,1396214294534086694),(200,35737819283481),(209,139104932995127),(211,14630756384),(216,517972787932479526),(227,1085481322938761361),(231,13355924648407215857675),(236,1085496717980688557),(240,8707921672960638025775),(241,1053939631060500527),(242,7139717689373892605146036376436761),(250,9335137998015013797935),(251,8892109852585470599310),(252,1121528814138736847),(268,15772434475),(270,109411771653782901061181479),(271,15772475506),(275,132506922917993),(282,11806425149669825126432),(288,176477790928928),(293,9335174030110902853747),(300,9187564043226314096687),(301,7084346955458032042031),(302,704545),(303,4868293345967713888056697907380271),(308,4612203991212367454255),(313,2332732137901609417499431710023690),(314,36272091640008663909163026),(317,13356005718149585920045),(319,492749472769627473792103522737424108576808),(320,309521583996838996413316988968),(322,102816350888050),(323,492749472769627473792103545255422111186976),(324,66193300854918158110646299),(338,1139547061341700303),(339,120410550648986),(340,12987566294214372171808),(345,106390084167907758718402566),(366,292759817054060569),(368,1121523862712033394),(371,4169319980766807318560),(372,9187564043223428407410),(373,4969752435707797175563102075109423),(376,16106774560),(377,16107814944),(378,136905372786737),(421,139104395960353),(424,9187564045425673199823),(430,12766200854575686836250),(445,35738154893360),(446,1441187618913452064),(447,1441187618913386528),(449,2535581007247903412781444795285510),(461,12619077196526933065735),(509,1504246261309063182),(511,32342566095827116572925966),(532,4612167953621134778447),(545,120410684416114),(554,1558296054712582170),(557,1540278906820018198),(588,224306613780509),(597,12322888959833657434129),(603,23623073872),(605,68727597850680),(607,413),(608,139104932995244),(614,129208120270962),(616,15436898419),(617,15705333875),(623,108202698242195238399959087),(643,36271648864101102147436584),(651,2398324453952643661847),(666,15772434602),(673,4132561623147929239592),(684,16174653585),(693,1657386792527921200),(714,124808731189362),(719,136905372786909),(741,206716307144808),(742,1693419988130267192),(743,206716307144760),(744,206716307046456),(746,120960977428619),(753,1711436585663037532),(754,1711436585663037500),(756,1711436585126035516),(759,8121122872),(767,424),(769,563013732679901276),(777,136905372786864),(782,213308745809960),(783,34456525915544702910005266),(784,222652312666118),(786,224853617901608),(787,3449143),(790,3547451),(804,432),(810,164380478373928),(811,616566985867709920896671514656),(816,463901001343385614),(818,3547439),(823,13355929156955920621615),(825,1697887849535553558),(827,3547447),(830,1121528814205796521),(833,753696),(842,3547457),(843,420),(844,15533194368767754649647),(848,75264635128894884081246356),(854,111829881547431942942285874),(857,3481935),(858,3514703),(860,307043890308155370335036063782),(863,3449175),(864,3514711),(866,117659959230487),(867,3416411),(869,3514715),(870,428),(872,8389353504),(883,3449191),(884,3481959),(885,6125438744705404038538038238920710),(887,6936682921528952782993),(891,3481963),(900,1139543212648005808),(907,3416435),(908,3449203),(914,12886081569),(922,563016481593065532),(923,139104932561010),(927,76473745623142773930246258),(929,522480784801194034),(931,9187564043226314358990),(934,655392),(937,792356585258722879859044245536),(942,127006882013353),(946,1116998272919207993),(949,864793943195303969),(957,8671010166567827783815),(961,563012083009683516),(980,10994750418568285085706),(981,463918595677175822),(987,16711868440),(988,508942496047685664),(999,1053962173397303378),(1004,896306371543924372040243961903),(1013,544971292731113504),(1016,16107814993),(1017,562985691509030944),(1030,111225787599529898595065903),(1033,35738154827808),(1037,3449209),(1039,14020088512500852293692),(1042,481918149437308975),(1050,4464580496828504932390),(1051,16107307089),(1053,1540294300586926102),(1057,127008023109774),(1058,9187564045424129376432),(1061,11142297321521979711530),(1063,11806425149669892284448),(1064,26391433527334),(1065,13893157006),(1068,11142671148878353784846),(1070,842271545871089778),(1071,34456378341592113233592338),(1072,11437526296992653131814),(1073,463901001410535438),(1077,113259361722383),(1080,1139547609016713330),(1084,8121024568),(1086,3514721),(1092,32989308600346),(1097,139102919450778),(1099,11806479223652350337056),(1100,3481903),(1102,3416445),(1104,1139547610090455154),(1105,11806425149670160793647),(1107,139104395591825),(1111,128650578813027),(1115,105565331071033),(1117,4612231017210392838176),(1122,1040445877024596103),(1124,292764765259038737),(1126,16175136944),(1129,113809252556943),(1130,132506923581620),(1133,1918659564040838266886),(1134,32340684347767820887670790),(1135,138555109056627),(1136,277330306866150151540777033775),(1139,131957099831405),(1141,13208332681418425950255),(1146,96718529974000387191210001),(1149,1139543212648317098),(1150,1058470171944542378),(1162,3416427),(1172,139104395632797),(1176,1914056233065988110),(1178,16643653664),(1179,56630687948822),(1184,284758549830683712087677796358),(1185,14698561690),(1187,8892371075658583056529),(1189,68725584314442),(1190,11806479192865420607517),(1193,13356005721448725102666),(1195,1121528813870252208),(1197,16175136989),(1201,34760528438045414534004768),(1203,139103993348303),(1207,1585333594590093344),(1209,1121528813870252205),(1214,8120926288),(1216,114363102478471),(1217,16980541628),(1219,13577312604387052888111),(1222,1121520564311597170),(1223,1044962122311319758),(1224,104580717454789898616406075),(1238,1121528814205984976),(1240,1499182),(1242,168776242905094),(1246,1842040971433844776),(1248,1099002568523825266),(1249,96723215973969593341706272),(1253,36574175471409690399072288),(1255,1540357530223042642),(1261,35738154893344),(1264,1139544860908806301),(1268,1058466322848374941),(1269,4575283458376970149935),(1270,517964540790104090),(1272,138553095487520),(1279,139104395559032),(1283,4575296993365108031528),(1284,132503232192657),(1287,914318695018381448),(1289,936862535234707471),(1291,132506923581659),(1293,1139543212648169641),(1297,1414190210337841178),(1298,35737886392352),(1302,139104932995253),(1304,1751943688910684175),(1307,139100906021032),(1308,16913219616),(1312,132506923630737),(1317,11806479192865622130720),(1324,1085497266461343889),(1327,129758144053347),(1329,139100905865373),(1332,1017933924591100018),(1341,1139547611097432178),(1342,1058470171944599667),(1347,120410080518298),(1348,13651153627726985224245),(1351,8892123365033888587912),(1356,136904768463029),(1357,1612416773058781282),(1360,986399381619105906),(1363,1121528813870309583),(1364,129206576603334),(1368,58830449360938),(1377,1540350927046369350),(1381,9298280537012527595635),(1382,139104597410001),(1385,34456636623030742931537938),(1386,30790016876566),(1391,129206508986507),(1398,8523413693231168536710),(1399,1747432393037717551),(1400,1819489987075645487),(1410,1121520564580032626),(1411,1135026960650346603),(1412,1531950),(1420,127008760782983),(1425,16913219677),(1426,292766964819165209),(1427,62129386946608),(1431,12886179873),(1433,9335169526508390031475),(1437,121509995208902),(1438,1139539913509134509),(1440,1121528812259319953),(1446,517973337956999210),(1448,1139547610761625714),(1449,1139547610761887858),(1454,515037464498629473723766415502),(1463,9335169523759611019379),(1466,126457662332999),(1474,3408064),(1475,1085495067438088337),(1477,1116998272918356000),(1479,11806425149670160719904),(1483,1139547609687883890),(1485,109412398870107956040917039),(1492,747805852612901954708832616486),(1494,37783396502000237560561704),(1497,188029843726418),(1500,11142342363015744405542),(1501,6125540256393235927987932551790632),(1505,1058466322915647623),(1508,139103993192618),(1509,132506923425962),(1511,132506923524266),(1516,34760565381070958293868591),(1521,1612416773058781222),(1525,11437526291494759424041),(1528,61479310120983581885907971940762877992),(1534,1139543212647907473),(1535,37782363281649782474809391),(1542,563012083009577008),(1544,2877773149089082458118),(1546,7261399777570449922909246547361830),(1548,134154512908402),(1549,1711436585662898236),(1550,108202661326189092844003375),(1552,129206173786285),(1553,1139547610090717298),(1554,1540340481685938263),(1557,1139531116610969715),(1558,3506368),(1566,7084342435913606955041),(1567,26297014516404308202872842),(1568,1139547609687761010),(1575,1693419987324641335),(1576,1837662170402906144),(1583,8117432186925086769185),(1586,936862535504150543),(1589,108203104088588605979025455),(1592,136352328237113),(1593,481918149437284378),(1597,13577312604387119996975),(1611,109416420787241579843117103),(1615,1540287703248683087),(1624,12886147105),(1636,136349642924089),(1637,55616380669045303061651592),(1642,9335169526511544615120),(1647,63228026216470),(1649,1612345298024603689),(1657,68727597654096),(1658,1058466873409495197),(1663,1116998272918454304),(1670,139104395567261),(1672,864757652599996448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e6c53480bb0019 0x1645cd87d90986 0x5c3c880070756 0x1e4c59780010f2e) (w 0x9c00d879f0f4e 0x1c4c316831080f3 0x88c153856b0212 0x13d461e80a1141e)) (q (w 0x1c0a6898f1632 0x2cbc03180010f26 0x38c1628263005a 0x65400d8cb105de) (w 0x16203dc0170f22 0xbac33785d709c6 0x32c417787930986 0x1e7c29d80170f22))) (q (q (w 0x9c00d87a70f42 0x1ec2e989c080b3 0x6540718059131e 0x1e7c0e5853b00f2) (w 0x1f43d380630096 0x2cbc3c9801f0016 0x1e4400380011962 0xd43d08045002e)) (q (w 0x2e027801b004e 0x225c1958bff103d 0x282454740278fe6 0x26c01680e30106) (w 0x5c3c887a50016 0x2ccc4948174806b 0x2c00b8791128e 0x25bc01387a714c6)))) (q (q (q (w 0x12fc43e868b0e66 0x1e4c3d2801f185a 0x251c00087970f2a 0x5c00d8791006a) (w 0xa43d340278016 0x6c3ca8793002e 0x289414780ea8053 0x229c1118a091026)) (q (w 0x2c00b85ff1132 0x72c26a801b0f2a 0x72c0148793008e 0x1e4c01380471362) (w 0x9e00b8791006a 0x33243d280771449 0x1e5400580270053 0x57c01440278036))) (q (q (w 0x6c3ca800b004e 0x1d3c0808796804f 0x1a0a013c0270002 0x894312896f0932) (w 0x204c43e82db05be 0xca43d28c2d13b6 0x6c3cb87930f2a 0x7c01387770002)) (q (w 0xddc0208888804f 0x72403882110f56 0x2c406e8633000a 0x24dc3608665193e) (w 0x5c00d8c2d0c92 0x1e9404d800f04ba 0x1e543c980170f22 0x7c01380010f2e))))) (q (q (q (q (w 0x32c4078801b0f3a 0x263a002c01b004e 0x21e404784f509a6 0xa63d2800b0002) (w 0x134c0e5801315d9 0x4e00380010f3e 0x288c0f084c30511 0x2c8c2a1853903ce)) (q (w 0x1e9c46f87350bca 0x24009851b0102 0xb1c1bc82db05be 0x1e4c3d2855f0052) (w 0x18b425f87330f2a 0x251c59780070c92 0x5c00d87910e4a 0x65427640098016))) (q (q (w 0x23c27a84d30026 0x241bb837510f2 0x1e443ca87930016 0x2600d87a5002e) (w 0x2cc112822910bd 0x2094639816b052a 0x2eec0d288508027 0x4c193832506ee)) (q (w 0x192433285ef10f2 0x2cc31040138396 0x31cc03880730ca6 0xb7c42c8187104a) (w 0x72c009837906ea 0x1e9400b8009008e 0x199426a87950f26 0x400d87970c92)))) (q (q (q (w 0x32c4002801f004e 0x281a002c01b004e 0x338c13f88250522 0x1e7c4578c97050e) (w 0x176426081f503ce 0x1e4c2e3800b0abe 0x2e1448a879d0f2a 0x13442ff86e90036)) (q (w 0x292c11281e48013 0x2406840138fe6 0x21f434580130f4e 0x1e4c61684bf05ba) (w 0x43cb801b0f2a 0x2c002801f0f6e 0x9e0e782728027 0x22bc13488250362))) (q (q (w 0x1e6c1128a7d0f3e 0x1e9c368832b0fe6 0x1e543c984d10012 0x7c00d8b85122a) (w 0x43cb800516ea 0x2600987990f3a 0x122c422849f1321 0x31040a88d0d04a2)) (q (w 0x2c00084c102e6 0x1e9a014c793000a 0x1d3c004802900de 0x1e743cb801f0956) (w 0x2e14363879916ea 0x4c2ff86b30036 0x5444b940098002 0x9400580138982)))))) (q (q (q (q (q (w 0x1e4c00280090016 0x255a004c01b0f2a 0x2a012ca090846 0x34342604029942e) (w 0xa62688028806b 0x106000800701f1 0x9a413d80271049 0xa43cf88af0362)) (q (w 0xd43d3832b0082 0x1e543c9800b165e 0x24545ba879d0f2e 0x97400d8001170a) (w 0x7e00f80050012 0x2a6406680630295 0x2cbc1778acb0b3e 0x1e440a6801b1962))) (q (q (w 0x92c28580170012 0x7e002800b003e 0x5d2013c34b14f5 0xa61748559128e) (w 0x156452080b903c1 0x1ba41cc89b10a96 0x1e7400087970bfe 0x5c3c88cb10052)) (q (w 0x1400d804d003e 0x106004825d0016 0x282400e80230275 0x26340328c5f001a) (w 0x97405d84a114d2 0x5c3c88cb105de 0x2c2118b2f00c6 0x6c0008797009a)))) (q (q (q (w 0x306c2148274803b 0x98c059801d0f36 0x133c63988250212 0xcac39980410f3e) (w 0x1e744d88795097e 0x1e4c01387a70052 0x13400f87971962 0x171c004825d0f22)) (q (w 0x400b801b000a 0xb6c4f540018016 0x262228c22800b 0x2005c3010001) (w 0x6e3ca801786c6 0x200ecb090001 0xd14000401f868e 0x9e0ef80008047))) (q (q (w 0x2014c85d0001 0xc6400040418242 0x12e08c8000808b 0x2026c3210001) (w 0x2c13b404f869a 0x1961b4800080b3 0x203bc31b0001 0xc7c0004079863a)) (q (w 0x1f6189800080f7 0x203fc3150001 0x2a840004081850a 0x21e06580008107) (w 0x2ea2045cb050001 0x3084000408f8016 0x29651b80008137 0x2056c00b0229))))) (q (q (q (q (w 0x1dac00040b38baa 0x2ee4f480008173 0x187a05ecb3d0001 0x76400040c18016) (w 0x32e4f08000818f 0x2067c00b0f51 0xcc00040d199ea 0xce0058ad28003)) (q (w 0x2e5a005c00b00e9 0x1e42022c04508fa 0x2a6c20340759a22 0x1dda069c4c501ee) (w 0x22dc3ca87a7129a 0x11461140d78f4a 0x1a6434b40459142 0x37e131804c81bb))) (q (q (w 0x38e00080ab0dd5 0x23e0f58655011d 0x1e440c0884b046a 0x2264345851b0f3a) (w 0x1ee40b482970bfe 0x7425f801b045e 0x70404e80e281cf 0x6044258863046a)) (q (w 0x39c3ce87910f3e 0x5a41178323052e 0x1a2c44c801b0f72 0x38e00e84bf0bfe) (w 0x33a05ec0bd02e9 0x1e82067c1ed0caa 0x2ac00040e381c6 0x1e5a055c6eb0382)))) (q (q (q (w 0xb2415c40e798ca 0x2fc66540e984ce 0x2f402680010062 0x2ee40ae81c1058e) (w 0x1e84268851b0f2a 0x17fc44c84bf0d16 0x32c439286970c4e 0x1e740c08b2f009e)) (q (w 0x13ec4a040018f22 0x2dc35686b9073e 0x1e6c000879f0362 0x1e74027802b0302) (w 0x5342ec8b2f1962 0x1e843c8825d000e 0x17a2000cb850e2e 0xec0678c7b096a))) (q (q (w 0x2ee41098375059a 0x6040ae822f01d2 0x146c3ce87a70f2a 0x2e1444e87a10f22) (w 0x226425f87070d16 0x7434b86270bfe 0x2dd42058a12816f 0x8bc4a982130726)) (q (w 0x22bc0c081b1101a 0x1e743cf87a70f2a 0x1c1c44c8001016e 0x2e1425f85ff122a) (w 0x1e843c8825d003a 0xaa000c01701c6 0x5345978cb1009e 0x2ff43a9402b800e))))))) (q (q (q (q (q (q (w 0x12fc409868b0446 0x2dbc1918795003a 0x2de00080170a92 0xc8c409800506f9) (w 0x17645a6853916de 0x37a002c4bf0d16 0xae419180bd8382 0x22dc67f8181000a)) (q (w 0x1e743c887a50f3e 0x2dc34b86270f2a 0x1e42002c01d002e 0x400285c701de) (w 0xb4439385ce800b 0x2e1c5188796816f 0x2fe02681c10cc2 0x218427a826304e2))) (q (q (w 0x1c9c313861d0b9a 0x8943a78323066e 0x67c25f86970446 0x60403a88c913b6) (w 0x1e9c45b879502ea 0x743ce88df0f4a 0x134400080c7000a 0xae206fc791002e)) (q (w 0x236a071c2670596 0x2ac404e853f007a 0x24d201ec661169a 0x218c111857d0816) (w 0x9c401e88dd002a 0x23ac2c480e309ea 0x22bc0c08c6b02fa 0x237c3d2879f0f4e)))) (q (q (q (w 0x189c2ff86e90f3a 0x5600e86970e32 0x1400080df0f22 0x1e5c47e89f0807b) (w 0x14dc20583b707f6 0x198411181c1108a 0x2aa06fc79d10c6 0x8b41bf88510646)) (q (w 0x226425f868b01d2 0x6c34b86270bfe 0x2ae0cf8b410e9e 0x2d04055806b0e9d) (w 0x21ac50488cc80d7 0x1b3435a80df00d6 0x1e740ba81810a22 0x14268801d018e))) (q (q (w 0x242035c001007a 0x218c33081a9038a 0x17fc37480b48123 0x15fa055c0690f3a) (w 0xfdc28f85390846 0x2ac43587971412 0x13d41d98a890122 0x22bc0c08c6b11d6)) (q (w 0x1c643ce879f0f4e 0x17fc34b86e90dee 0x142af801d00d6 0x1e44000803d0b8e) (w 0xf626888d4800b 0x36446e84bb0d71 0x38c0be88b7057a 0x1a5c31385ff0dd2))))) (q (q (q (q (w 0x1ae0c081b1073e 0x1a420384210e49 0x1e5403580e90122 0xecc3cb8393002e) (w 0x22bc6358bd90362 0x1ba4313803d0f3e 0x1e740c085ff0d2e 0x74002825d0f22)) (q (w 0x2ee2000c0010abe 0x1ee442782cd011e 0x1e540c08005845e 0xa3c00b879d0f42) (w 0x226425f868b0002 0x1e4428d801d0bfe 0xafc058858c807b 0x218c04e88dd04e2))) (q (q (w 0x5c3ca822f1772 0x22bc0c08c6b09f6 0xa3c3ce87a10f3e 0x189c2ff86e91132) (w 0xf43c886970e32 0x214201ec001003a 0x24c42ff406b8302 0x2c610c806a811f)) (q (w 0x134429a40b5803a 0x10842948404818f 0x1edc3cc40df94b2 0x9c415f80d901aa) (w 0x1a406f87971462 0x1d3c06381c10cc2 0x2d4111822d15de 0xf4000828f09a2)))) (q (q (q (w 0x1e7434b86270302 0x2d600b8795003a 0x9c43a784f5017d 0x17341118aef04c6) (w 0x2e2c43088f50046 0x1e9463880d711be 0x41478795016a 0x1a2c0c08017007a)) (q (w 0x1a5c31384bf0e4e 0x1aa05ac01d0f3a 0x23ec38481c10446 0x743ce80b5003e) (w 0x2d601e800109a2 0x1e4205fcbe3170d 0xb3c3db40b5816a 0x1e643ca80c7944a))) (q (q (w 0x6c40558b75002e 0x1e740c088630f3e 0xf405a8015003a 0x8a41128c148157) (w 0x2ac00b88af0f2a 0x414780150b8e 0x17fc374803d0abe 0x743ce8181016a)) (q (w 0xae45168c70802b 0x70400b804d04c6 0x60434b862700d6 0x6446e401f803e) (w 0x218415e86b904e2 0x1e7c4ff8c710362 0x5c51687950452 0x60400a85d9003e)))))) (q (q (q (q (q (w 0x414781730f3a 0x2d434b8627007a 0x1e7200ac791003a 0x1e44268801d0162) (w 0x1a40298796803f 0x6044318bd90362 0x7412e879d0f3e 0x7e00a8791003e)) (q (w 0x2cbc01180cd0ddd 0x1d3c31382bd0d8a 0x60411683790d2e 0x7400b879d0f2a) (w 0x543c880070002 0x168c05b4001803e 0x1e6c5918454802b 0x42429b88fd076e))) (q (q (w 0x1d3a00fc4d10002 0x88c116806901be 0x7c0e0806b0cc2 0x116a00fc79d003a) (w 0x364159402381c2 0x134403d8534807b 0x9c446e40538002 0x2442d1817d0b12)) (q (w 0x1a5c38c8a890cc2 0x31ac0c081b10766 0xaf2055c5ff0dd2 0x24405588b70032) (w 0x1a5c38c8a890c4e 0x31ac0c081b10766 0x2e2a055c5ff0dd2 0x1e64292820b018e)))) (q (q (q (w 0x214c3cb8b7507ee 0x1bdc2af80ab00d2 0xe4c2ff87a7115e 0x1e740c0879f0362) (w 0x102c07340ab8f2a 0x203443183b707ee 0x2ac3d0822f12a6 0x6c41c980170f2a)) (q (w 0x1e7c45787a70302 0x1bdc25f87070f3a 0x2ae00e80530bfe 0x30a058c6b90361) (w 0x82c3f58a250356 0x1b9c6358719013a 0x3a405881c50d2e 0x27632486770302))) (q (q (w 0xaf413880190c41 0x2bc404882d110c2 0x3a404e8213045e 0x73432486770cca) (w 0x1b9c63583b30162 0x6c0c081b10d2e 0x17643ce879f115e 0x1e44029801d0156)) (q (w 0x8d411786ea8033 0x199425f868b0f72 0x2c640c140538c92 0x84a048c01d1086) (w 0x337c3cd409d8a2e 0x1e541178c2b013a 0x1e5c04880170f32 0x134c00c87a105e2))))) (q (q (q (q (w 0x2ae00e86490cca 0x134c04c8c7101c9 0x1e5400e810f13fe 0x2ac04cc019002e) (w 0x2c604c82f28157 0x4415a80d900a5 0x10c4429839308b6 0x213c61582c90f36)) (q (w 0x24400b87990f2a 0x1a404c87a10162 0x1b3434586c10156 0x134c00c801d097e) (w 0x1b44ff40118f22 0x4400b8795021e 0x141588bf080a7 0x1a2c332871903d6))) (q (q (w 0x1a5c04782cd0592 0x289425f86490f72 0x135400e822f0fd6 0x5c3ca851b0bb2) (w 0x14c3d080190022 0x24602982f280db 0x337a028c77b00a1 0x210c00287990a2e)) (q (w 0x1924164868b0cca 0x1443cd8a25097e 0x8bc03680690122 0x743ca80530f42) (w 0x6400880170a36 0x297c2c440118f22 0x23c10982b10382 0x5a43dc85390bba)))) (q (q (q (w 0x1924332805d045e 0x1e8400d86970e32 0x4426a801d0f4e 0xb3c05140518032) (w 0x1e54232876300a7 0x1e6a036c019002e 0x1b34360809f1076 0xbd404e408f8f32)) (q (w 0x5c3ca806d011e 0x64324866500a2 0x543ca4051803a 0x5600b87a5097e) (w 0x14600887a700a2 0x1b43cc803d011d 0x1b3443e807300e2 0x443d3801d0f2e))) (q (q (w 0x5402882f30032 0x6a01ec0110f4e 0x13543d088e700ba 0xf400e80518032) (w 0x52036c0110f4e 0x64036801584b2 0x1e9c01e801d09a6 0x4dc41b403d8022)) (q (w 0xe8c368874d0f36 0x1a5405d80c480db 0xf4008801d0c92 0x1d0a047c7a1002e) (w 0xcdc2ee80050562 0x1a5402e8b8f02d2 0x1e6c00d86490cca 0x1e840368799011e)))))))) (q (q (q (q (q (q (q (w 0x1e9c01e84d5003a 0x6e28d80190022 0xa5c19e81ab0a85 0x22ec0ac85e30b96) (w 0x1b5c24d889d1036 0x2ec15487770daa 0xf41a888df0f4a 0x146c00c80110f4e)) (q (w 0x56202ec01b0abe 0x2c8c46f87a518e2 0x4400c8aa7002e 0x6e02e801b007a) (w 0xf41f98b2312c5 0x6c3cc851b0022 0x14400dc05d0f36 0x5400e80110f4e))) (q (q (w 0x743d3801b09a6 0x463c880110032 0x8a40f289bd06f9 0x1a2c3698c51044a) (w 0x460328010802b 0x440158041165d 0x1d1c52084d28033 0x104543401b8a16)) (q (w 0xfac043800c8057 0x26b44b9817500aa 0xf621088c51682 0x29c12f875d02e9) (w 0x1e7c024801080a3 0x2cbc00c87a7181a 0x743ca822f0022 0x24c5d984f08033)))) (q (q (q (w 0x12636686c10862 0x53400e83ab00a1 0x2c8c4f64051800e 0x16841388acd015a) (w 0x263c26185870b1a 0x1c643cd8431000e 0x156008825d0d2e 0x1240b8803100a1)) (q (w 0x1a43cd8cb10e4a 0x84038807300aa 0x1b3435a86490cca 0x12fc38389870a72) (w 0x8bc12e8b2709ea 0x1e443cb87f10032 0x440aa801d0f42 0x18c05040318f2a))) (q (q (w 0x53402a8031005a 0x5546588b2f0e4a 0x1c1c4c385390f22 0x1cc0388069097e) (w 0x1ad432486650042 0x6459384f50d9a 0x1e8411787f10022 0x19400e87970f2a)) (q (w 0x1c02080f88033 0xc603280008043 0x4459783c70055 0x3406486ee8057) (w 0x107c56f88c50172 0x32c45978725009e 0x309420040498022 0x252c1db84b70816))))) (q (q (q (q (w 0x1b0402487a71646 0x1e6c21886cd10fa 0x126008825d0056 0x15c0b283931585) (w 0x1b04392804909a6 0x974015801d0d9a 0x6600c80650022 0x8659780210061)) (q (w 0x20ea015c0190022 0x1e6c0078c1101b2 0x1ac02080b90076 0x2cbc3c8800110c6) (w 0x1b043ca822f02b6 0x97400e87a10d9a 0xfcc00c879d0022 0x32a00cc0650056))) (q (q (w 0x1e9c2d0802b8696 0x22da018c4bb0b9e 0x6c3d2803100ca 0x6e00384bf0e4e) (w 0x31c425f87270061 0x2cbc00d803d0f4a 0x440a680190e4a 0x44010801b80ca)) (q (w 0x1e7c46980d28043 0x1e44000801f0096 0x2cbc3ca8065006a 0x1a5c37386cd0d96) (w 0x84210801b0f3a 0x600887250032 0x1e940338c710061 0x12fc39380210002)))) (q (q (q (w 0x4459780190036 0x96400e4001802e 0x661cc80228023 0x1e9200dc001043d) (w 0x7e3d0879d1396 0x2894010c2250015 0xfa011c7a70302 0x1d8c3c882cf0026)) (q (w 0xc417387a08063 0xb3c3cb8cb1003a 0xc63b187950f22 0x1e9c25f80150321) (w 0x1d8c1678ad4802b 0x3741128032806b 0x35416e8b250322 0xc43ce8181006a))) (q (q (w 0x32c400e8001002a 0x1e543c882cf0f2e 0x2a00ac0650ec6 0xdea018c3390302) (w 0x1174554403380c2 0xbe000802f07ca 0xbc438807d0e6d 0x1fc5e4402f8002)) (q (w 0x1e942e785a11306 0x270c347881b005e 0x1e841178065005e 0xbc3b28795003a) (w 0xbe234801500ca 0xd600084cd12cd 0x15245a8807f1795 0x107466a403d8002)))))) (q (q (q (q (q (w 0x1e9201ac035007a 0xf62a48791010a 0xbe00a8035005d 0x1e8400e813f0f29) (w 0x5a43ca40358002 0xd40328765003a 0x2a9c01f40498f42 0x19455387650f2a)) (q (w 0x2cea01fc0150092 0x107453d8c2308ba 0xfc26782a50002 0x11a401780150092) (w 0xbe0b487a0802b 0x5201fc0451125 0xb3c01740159962 0x743ca87630f22))) (q (q (w 0x14c3c8402f80ca 0x19401787950ec6 0x20c5e1800c805f 0x401b83d3083a) (w 0xb3c0188b24808b 0x743b1879d0f4e 0xbc3ca87910002 0x872017c01500ca)) (q (w 0x245400585dd175a 0x12fc5c28225016e 0x1e9c5c58cff05ba 0x1d8c3c880470f4a) (w 0x1d9400a801d09aa 0x1e540008065005e 0x7401080748017 0x604010c7910002)))) (q (q (q (w 0x1e443ce87a50f4e 0xbc3b287950016 0x32c400a8065003a 0x6400e400b802e) (w 0x660008146802b 0x902017c4650015 0x1ddc06287f10936 0x6400e87a10f4e)) (q (w 0xc625080d08033 0x1ec29940198032 0x2604023c3e7054e 0x40418037001a) (w 0x84200cc01907a6 0x1b0c050866500d2 0xb435089cf01fe 0x96c2e9842707da))) (q (q (w 0x250c24381750446 0x3433e857b0aea 0x9c03b807b00fe 0x26c04180470382) (w 0x2c2a583cd179e 0x1e6400e80450002 0x6600d8019005e 0x226434582c90009)) (q (w 0x1e54638801e800b 0x7e00c801b003a 0x31c43ce803d0045 0x7c00e80010f2a) (w 0x1943c8801b0032 0x5a40c080048033 0x1e743d084bf0bfe 0x7400d87950f22))))) (q (q (q (q (w 0x286a002c0650a36 0x2d445a980a507ca 0xf200dc5490002 0x1400d879518e2) (w 0x1400c8a38800b 0x4086400580ca 0x6e33985d08033 0x7e2a4834b0bed)) (q (w 0x84c425803b1821 0x36c06c83990cca 0x313c00d88350e5a 0x31c4117818109ee) (w 0x1e843ca821f0f3a 0x13c00c87a5003e 0x2340008b2f003a 0x1412e87910e4a))) (q (q (w 0x140188b2e8033 0x1cc06c81888037 0x400e8015183a 0xdd406785e8802b) (w 0xaf200fc2cd0592 0xec00a801f187e 0x9741178bb910c6 0x137a00ac01d0302)) (q (w 0x87c3ce801d044e 0x7e43cb401f8002 0x226400a87a1003e 0x227431386bf0dce) (w 0x2c8c5c286970bfe 0x234003851b0036 0x1e9c12e87910e4a 0x1e743ca80050032)))) (q (q (q (w 0x302002c001043e 0x218415e80af0152 0x17bc31384ff0b5e 0x1e94638869710f2) (w 0x87c3ce8181000a 0x1e4400c87a70f2a 0x160328001003a 0x42ca80791285)) (q (w 0x126c19d8656802b 0x142c17080248033 0x2e5a00dc00b0002 0x2200fc04f0946) (w 0x4450808108ca 0x2243d340098016 0x743d080350047 0x143cf87910f2a))) (q (q (w 0x78c4ad80b2804b 0x204c191804d0c26 0x4400e8041002a 0x1d3c11681a70a16) (w 0x1e9c00c87770036 0x1e5400e80250026 0xfc0044011800a 0x400284cf00b6)) (q (w 0x743d08023003a 0x26002879f0f2a 0x10c5ba806f0f2d 0x1e9c000802f0f32) (w 0x1e9c0d387910346 0x1e4400880090346 0x2dc2ee80028013 0x6041048225122a))))))) (q (q (q (q (q (w 0x33fc5c284bf02f2 0x743d3802100ea 0x1e9463887910f2a 0x1e9407280050f3e) (w 0x194004879518e2 0x7c04b873e8007 0x459780070016 0x3062004c0050006)) (q (w 0x3401485a10886 0x12d401b88c50c06 0x1e84406840b0fe2 0x1e5400087250036) (w 0x243d384bf0e0e 0x7400180050f3e 0xdd40c7804c801b 0x12d40e087830646))) (q (q (w 0x12fc383880d1772 0x7dc5ae4011803a 0x28243cb83ff00d2 0x443d080430846) (w 0x133c3ce808b0302 0x5340058041001a 0x1e7c0008b2f000e 0x189c3d387950e4a)) (q (w 0x242ff88990d2e 0x74001825d0f22 0x2e40084007800a 0xce4283805702f2) (w 0x48c14d87f1082e 0x239c583880d0f06 0x1c9426a801b0f42 0x12fc38387950b8e)))) (q (q (q (w 0x1a5c313879f0f4e 0x1400e85ff1132 0x1e4400480071646 0x3c1c1400b8006) (w 0x2ee408480b9039a 0x1a5c313879f0022 0xc12e85ff1132 0x3600e8181000a)) (q (w 0x10cc1cd80710159 0x1f3c1ae83b907fe 0x2cbc097879f0f2e 0x1a5c35f8b850d8e) (w 0x7412e85ff0d66 0x2c8c001879b000a 0x2fc0e3400f8012 0x343d08a09001e))) (q (q (w 0x133c3ce808b0302 0x1b9c003879b0016 0x1e5400487a70d2e 0x1400e87250002) (w 0x228a003c0030f22 0x1a2c3ca87a10272 0x31c42f785a1097e 0xac00387a5003a)) (q (w 0x31c459785ef0b42 0x2600180070f4a 0x239c11785030501 0x2e43c87950f42) (w 0x1845f580bd0071 0xc8c2ef897d076a 0x11b4020805f06f6 0x189c43c8001003a))))) (q (q (q (w 0x16bc2d686970d7e 0x36c4da400d8bde 0xaf40578059039a 0x740bc8beb0072) (w 0x3e34b86270002 0x33cc1da88e10065 0x1e54597800d0f36 0x3c005855f10f2)) (q (w 0x243d385ef0b5e 0x1e4400387a518e2 0x974002879f003a 0x2bc060400b8006) (w 0x60404a8861057a 0x22642d7800f0016 0x1a5c2ff85ef0c4e 0x1e5463880090f4e))) (w 0x43c880070f4a 0x74001879f04ba 0xb8065000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h59 h61 h79 h95 h102 h108 h112 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u97 := (R u102 (R u98 Z1731 98) 102)
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u114 := (R u102 (R u98 Z1740 98) 102)
  have u38 := (R u102 Z1905 102)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4160,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1119 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3265 63)⟩,⟨Z342,Z1274,(R (R Z2323 u111 111) u125 125),Z3594⟩,⟨(R u108 Z606 108),Z1447,Z2664,Z3816⟩,⟨Z935,(R Z1631 u31 31),Z2912,Z3951⟩⟩,⟨⟨(R u65 Z125 65),(R Z1178 u119 119),Z2047,Z3325⟩,⟨Z401,(R u82 Z1322 82),(R u102 Z2364 102),Z3641⟩,⟨Z654,(R Z1498 u125 125),(R (R Z2722 u55 55) u61 61),Z3848⟩,⟨(R u18 Z971 18),(R Z1769 u33 33),Z2965,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z212 1),Z1212,Z2106,Z3473⟩,⟨(R u65 Z449 65),(R u95 Z1368 95),(R u48 (R Z2461 u44 44) 48),Z3722⟩,⟨Z718,Z1528,Z2768,Z3882⟩,⟨Z1023,(R (R Z1874 u33 33) u38 38),(R (R Z3015 u106 106) u114 114),Z4059⟩⟩,⟨⟨Z287,Z1233,(R u108 Z2205 108),Z3540⟩,⟨Z542,Z1413,(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨Z815,Z1551,Z2871,Z3918⟩,⟨(R Z1070 u81 81),(R u102 (R u98 Z1937 98) 102),Z3197,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1130,(R (R Z2010 u111 111) u119 119),(R u63 Z3269 63)⟩,⟨(R Z351 u79 79),(R Z1285 u81 81),(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨Z618,Z1464,(R Z2673 u50 50),Z3827⟩,⟨Z950,(R u95 Z1637 95),(R (R Z2934 u59 59) u61 61),Z3958⟩⟩,⟨⟨(R u65 Z130 65),Z1187,Z2065,Z3335⟩,⟨Z405,(R u82 Z1332 82),(R u63 (R u48 Z2385 48) 63),Z3665⟩,⟨(R Z667 u79 79),Z1503,Z2736,Z3860⟩,⟨(R u18 Z983 18),Z1792,Z2971,Z4019⟩⟩,⟨⟨(R u65 Z227 65),Z1217,(R (R Z2115 u97 97) u106 106),Z3493⟩,⟨Z486,Z1395,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3737⟩,⟨Z722,Z1534,Z2781,Z3886⟩,⟨Z1037,(R u102 Z1881 102),Z3086,Z4063⟩⟩,⟨⟨Z300,Z1242,(R (R u108 (R (R Z2271 u100 100) u106 106) 108) u112 112),Z3550⟩,⟨Z554,Z1424,Z2636,Z3789⟩,⟨(R (R Z828 u79 79) u112 112),(R u127 (R u95 Z1592 95) 127),(R Z2880 u55 55),Z3928⟩,⟨(R u18 Z1077 18),(R u102 (R u98 Z1944 98) 102),(R Z3201 u61 61),Z4112⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1153 u31 31) u55 55),(R u48 Z2019 48),(R u63 Z3273 63)⟩,⟨Z362,(R u18 Z1290 18),(R u48 Z2333 48),Z3617⟩,⟨Z637,(R (R Z1473 u31 31) u61 61),Z2691,Z3831⟩,⟨Z961,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u38 38) u50 50),Z2947,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z184,Z1192,Z2076,Z3385⟩,⟨(R u1 Z421 1),Z1343,(R u63 Z2396 63),Z3682⟩,⟨Z674,Z1508,(R Z2749 u119 119),Z3868⟩,⟨(R u82 Z1000 82),(R u34 Z1800 34),(R Z2989 u50 50),Z4038⟩⟩,⟨⟨(R u65 Z237 65),Z1224,Z2170,Z3500⟩,⟨(R (R Z510 u66 66) u106 106),Z1401,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩,⟨Z791,Z1539,Z2788,Z3900⟩,⟨(R Z1046 u17 17),(R u102 Z1888 102),(R (R Z3096 u44 44) u59 59),Z4069⟩⟩,⟨⟨Z316,Z1251,Z2283,Z3561⟩,⟨Z565,Z1432,(R (R Z2645 u119 119) u123 123),Z3801⟩,⟨(R u82 Z907 82),Z1606,Z2898,Z3937⟩,⟨(R u18 Z1089 18),(R u102 Z1955 102),(R (R Z3224 u125 125) u128 128),Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1158,(R u48 Z2029 48),Z3319⟩,⟨Z391,(R u18 Z1303 18),(R u48 Z2342 48),Z3632⟩,⟨Z650,Z1479,(R (R Z2699 u100 100) u114 114),Z3837⟩,⟨(R Z966 u81 81),Z1763,(R (R Z2960 u123 123) u125 125),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z205 1),Z1202,(R Z2088 u33 33),Z3446⟩,⟨(R u65 Z440 65),(R (R Z1363 u31 31) u59 59),(R u48 (R Z2457 u44 44) 48),Z3704⟩,⟨Z707,Z1515,Z2753,Z3878⟩,⟨(R u82 Z1010 82),Z1866,Z2995,Z4048⟩⟩,⟨⟨Z275,Z1228,(R (R Z2195 u44 44) u59 59),Z3524⟩,⟨Z528,Z1406,Z2604,Z3762⟩,⟨(R u48 Z796 48),Z1545,(R u102 Z2795 102),Z3906⟩,⟨Z1058,Z1898,Z3177,Z4076⟩⟩,⟨⟨Z330,Z1264,(R Z2300 u61 61),Z3585⟩,⟨(R u108 Z595 108),Z1438,Z2653,Z3808⟩,⟨Z922,Z1623,(R Z2908 u119 119),Z3944⟩,⟨(R u82 Z1109 82),(R Z1979 u55 55),(R Z3228 u125 125),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4161,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1120 82),(R Z2006 u111 111),(R u63 Z3266 63)⟩,⟨Z345,Z1277,(R Z2324 u111 111),Z3595⟩,⟨(R u108 Z607 108),Z1452,Z2665,Z3817⟩,⟨Z936,(R u95 Z1633 95),Z2921,Z3955⟩⟩,⟨⟨(R u65 Z126 65),Z1182,(R u102 Z2053 102),Z3327⟩,⟨Z402,(R u82 Z1323 82),Z2365,Z3642⟩,⟨Z663,Z1500,(R (R Z2724 u55 55) u61 61),Z3849⟩,⟨(R u18 Z972 18),Z1789,Z2966,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z213 1),Z1214,Z2109,Z3488⟩,⟨(R u65 Z450 65),(R u95 Z1384 95),Z2488,Z3724⟩,⟨Z719,Z1529,(R (R Z2776 u38 38) u50 50),Z3883⟩,⟨Z1025,(R (R Z1875 u33 33) u38 38),(R (R Z3016 u106 106) u114 114),Z4060⟩⟩,⟨⟨(R u102 Z288 102),Z1235,(R (R Z2222 u111 111) u123 123),Z3542⟩,⟨Z546,Z1415,Z2623,Z3774⟩,⟨Z817,(R u127 (R u95 Z1583 95) 127),Z2872,(R (R Z3919 u15 15) u79 79)⟩,⟨(R Z1072 u81 81),(R u102 (R u98 Z1938 98) 102),(R Z3198 u61 61),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4166,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1132,Z2011,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R Z352 u79 79),(R Z1286 u81 81),Z2329,Z3614⟩,⟨Z624,(R (R Z1469 u31 31) u61 61),Z2678,Z3828⟩,⟨Z951,(R u95 Z1638 95),(R (R Z2935 u59 59) u61 61),Z3959⟩⟩,⟨⟨Z139,Z1189,Z2067,Z3337⟩,⟨Z406,(R u82 Z1334 82),(R u63 (R u48 Z2388 48) 63),Z3668⟩,⟨(R Z668 u79 79),Z1504,Z2745,Z3861⟩,⟨(R u18 Z985 18),(R (R Z1794 u97 97) u100 100),Z2972,Z4030⟩⟩,⟨⟨(R u65 Z231 65),Z1218,(R u34 Z2122 34),Z3495⟩,⟨Z491,Z1398,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3739⟩,⟨Z723,Z1535,(R u102 Z2782 102),Z3895⟩,⟨Z1038,(R u102 Z1882 102),(R (R Z3092 u44 44) u59 59),Z4064⟩⟩,⟨⟨Z306,Z1245,(R (R u108 (R (R Z2275 u100 100) u106 106) 108) u112 112),Z3553⟩,⟨Z558,Z1428,(R (R Z2641 u119 119) u123 123),Z3792⟩,⟨(R u18 Z891 18),(R u127 (R u95 Z1594 95) 127),(R Z2881 u55 55),Z3934⟩,⟨(R u18 Z1081 18),(R u102 (R u98 Z1948 98) 102),Z3220,Z4113⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1154 u31 31) u55 55),(R u48 Z2020 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z363,(R u18 Z1293 18),Z2335,Z3618⟩,⟨Z638,(R u95 Z1474 95),(R (R Z2694 u100 100) u114 114),Z3832⟩,⟨Z962,Z1746,Z2948,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),Z1197,Z2077,Z3427⟩,⟨(R u1 Z423 1),Z1344,(R u63 Z2399 63),Z3684⟩,⟨Z675,Z1509,(R (R Z2750 u119 119) u125 125),Z3873⟩,⟨(R u82 Z1007 82),(R u34 Z1802 34),(R Z2990 u50 50),Z4040⟩⟩,⟨⟨(R u65 Z238 65),Z1225,Z2185,Z3505⟩,⟨Z512,Z1402,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3758⟩,⟨(R u48 Z792 48),Z1540,(R u102 Z2789 102),Z3901⟩,⟨(R Z1048 u17 17),Z1892,(R u108 Z3111 108),Z4073⟩⟩,⟨⟨Z319,Z1254,Z2285,Z3572⟩,⟨Z571,Z1433,(R (R Z2646 u119 119) u123 123),Z3803⟩,⟨(R u82 Z910 82),Z1617,Z2901,Z3938⟩,⟨(R u18 Z1094 18),Z1958,(R (R Z3225 u125 125) u128 128),Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u95 Z1160 95),(R u48 Z2031 48),Z3321⟩,⟨Z392,(R u18 Z1306 18),(R u48 Z2345 48),Z3635⟩,⟨Z651,(R u95 Z1484 95),Z2700,Z3840⟩,⟨(R Z967 u81 81),Z1764,(R (R Z2961 u123 123) u125 125),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z206 1),Z1208,(R Z2089 u33 33),Z3447⟩,⟨(R u65 Z441 65),(R (R Z1364 u31 31) u59 59),(R u48 (R Z2458 u44 44) 48),Z3706⟩,⟨Z711,Z1516,Z2755,Z3879⟩,⟨(R u82 Z1011 82),Z1867,Z2998,Z4050⟩⟩,⟨⟨(R u102 Z277 102),Z1229,(R Z2196 u59 59),Z3536⟩,⟨Z532,Z1407,(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨(R u48 Z797 48),Z1546,(R u102 Z2799 102),Z3908⟩,⟨Z1059,(R Z1904 u97 97),Z3194,Z4077⟩⟩,⟨⟨Z332,Z1265,(R Z2302 u61 61),Z3586⟩,⟨(R u108 Z600 108),Z1439,Z2654,Z3809⟩,⟨Z924,(R Z1628 u31 31),(R (R Z2909 u119 119) u128 128),Z3945⟩,⟨(R u82 Z1113 82),(R Z1982 u55 55),(R Z3229 u128 128),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4162,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1126,(R (R Z2008 u111 111) u119 119),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R Z347 u79 79),Z1280,(R (R Z2325 u111 111) u125 125),Z3596⟩,⟨(R u108 Z611 108),Z1453,(R Z2670 u50 50),Z3823⟩,⟨(R Z940 u17 17),(R u95 Z1634 95),Z2932,Z3956⟩⟩,⟨⟨(R u65 Z127 65),Z1184,(R (R Z2062 u100 100) u112 112),Z3328⟩,⟨Z403,(R u82 Z1325 82),(R u102 Z2375 102),Z3651⟩,⟨Z664,Z1501,(R (R Z2726 u55 55) u61 61),Z3854⟩,⟨(R u18 Z974 18),Z1790,Z2968,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z225 65),Z1215,(R (R Z2112 u97 97) u106 106),Z3489⟩,⟨(R u65 Z452 65),(R Z1391 u123 123),Z2499,Z3733⟩,⟨Z720,Z1532,(R (R Z2778 u38 38) u50 50),Z3884⟩,⟨Z1027,(R (R Z1877 u33 33) u38 38),(R (R Z3017 u106 106) u114 114),Z4061⟩⟩,⟨⟨(R u102 Z289 102),Z1236,(R u108 Z2259 108),Z3543⟩,⟨Z547,Z1420,Z2624,Z3784⟩,⟨Z820,(R u127 (R u95 Z1586 95) 127),Z2875,Z3923⟩,⟨(R Z1074 u81 81),(R u102 (R u98 Z1942 98) 102),(R Z3199 u61 61),Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4167,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1141,(R u48 Z2016 48),(R u63 Z3271 63)⟩,⟨Z353,(R Z1287 u81 81),(R u48 Z2330 48),Z3615⟩,⟨Z626,(R (R Z1470 u31 31) u61 61),Z2680,Z3829⟩,⟨Z952,(R u95 Z1640 95),(R (R Z2938 u59 59) u61 61),Z3960⟩⟩,⟨⟨Z172,Z1190,Z2070,Z3339⟩,⟨(R u1 Z417 1),Z1337,(R u63 (R u48 Z2390 48) 63),Z3670⟩,⟨(R Z670 u79 79),Z1506,(R (R Z2747 u119 119) u125 125),Z3864⟩,⟨(R u82 Z997 82),(R (R Z1795 u97 97) u100 100),Z2977,Z4034⟩⟩,⟨⟨(R u65 Z232 65),Z1222,(R u34 Z2125 34),Z3496⟩,⟨Z497,Z1399,Z2525,Z3741⟩,⟨Z777,Z1536,Z2783,Z3896⟩,⟨Z1039,(R u102 Z1886 102),(R Z3093 u59 59),Z4067⟩⟩,⟨⟨Z307,Z1247,Z2276,Z3559⟩,⟨(R Z559 u79 79),Z1429,(R (R Z2642 u119 119) u123 123),Z3794⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u127 (R u95 Z1597 95) 127),(R Z2883 u55 55),Z3935⟩,⟨(R u18 Z1083 18),(R u102 (R u98 Z1949 98) 102),Z3222,Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1155 u31 31) u55 55),Z2021,Z3317⟩,⟨Z373,(R u18 Z1297 18),Z2339,Z3619⟩,⟨(R Z639 u15 15),(R u95 Z1475 95),(R (R Z2696 u100 100) u114 114),Z3833⟩,⟨Z963,Z1751,Z2958,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),Z1200,Z2080,Z3428⟩,⟨(R u1 Z424 1),Z1349,(R u48 Z2450 48),Z3686⟩,⟨Z703,Z1510,(R Z2751 u125 125),Z3874⟩,⟨(R u82 Z1008 82),(R u34 Z1811 34),(R Z2991 u50 50),Z4044⟩⟩,⟨⟨(R u65 Z239 65),Z1226,(R (R Z2191 u44 44) u59 59),Z3517⟩,⟨Z515,Z1403,Z2594,Z3759⟩,⟨(R u48 Z793 48),Z1541,(R u102 Z2793 102),Z3902⟩,⟨Z1053,Z1893,(R u108 Z3117 108),Z4074⟩⟩,⟨⟨(R Z322 u15 15),(R Z1259 u17 17),(R Z2297 u61 61),Z3575⟩,⟨Z593,Z1436,Z2647,Z3805⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1618,(R (R Z2906 u119 119) u128 128),Z3939⟩,⟨(R u82 Z1103 82),Z1959,(R (R Z3226 u125 125) u128 128),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u95 Z1163 95),(R u102 Z2040 102),Z3323⟩,⟨Z398,(R u82 Z1316 82),(R Z2354 u38 38),Z3637⟩,⟨Z652,(R u95 Z1485 95),Z2719,Z3841⟩,⟨(R Z969 u81 81),Z1765,(R Z2962 u123 123),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z207 1),Z1210,Z2102,Z3469⟩,⟨(R u65 Z443 65),(R (R Z1366 u31 31) u59 59),(R u48 Z2459 48),Z3716⟩,⟨Z714,Z1520,Z2757,Z3880⟩,⟨(R u82 Z1012 82),Z1868,Z3004,Z4053⟩⟩,⟨⟨Z281,Z1230,(R u108 Z2198 108),Z3538⟩,⟨(R Z533 u15 15),Z1411,(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨(R Z798 u15 15),Z1547,(R Z2801 u114 114),Z3914⟩,⟨Z1065,(R u102 (R u98 Z1932 98) 102),Z3195,Z4078⟩⟩,⟨⟨Z333,Z1268,Z2309,Z3589⟩,⟨(R u108 Z601 108),Z1440,Z2655,Z3810⟩,⟨Z926,(R Z1629 u31 31),(R (R Z2910 u119 119) u128 128),Z3946⟩,⟨(R u82 Z1114 82),(R Z1983 u55 55),(R u63 Z3235 63),Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4163,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1129,(R (R Z2009 u111 111) u119 119),(R u63 Z3268 63)⟩,⟨(R Z350 u79 79),(R Z1282 u81 81),(R (R Z2326 u111 111) u125 125),Z3601⟩,⟨Z612,Z1455,(R Z2671 u50 50),Z3826⟩,⟨(R Z941 u17 17),(R u95 Z1635 95),(R (R Z2933 u59 59) u61 61),Z3957⟩⟩,⟨⟨(R u65 Z129 65),Z1186,Z2064,Z3333⟩,⟨Z404,(R u82 Z1331 82),(R (R Z2378 u106 106) u112 112),Z3661⟩,⟨(R Z665 u79 79),Z1502,Z2732,Z3858⟩,⟨(R u18 Z981 18),Z1791,Z2969,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z226 65),Z1216,(R (R Z2114 u97 97) u106 106),Z3491⟩,⟨Z455,Z1394,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3735⟩,⟨Z721,Z1533,(R (R Z2779 u38 38) u50 50),Z3885⟩,⟨Z1032,(R u102 Z1880 102),Z3071,Z4062⟩⟩,⟨⟨(R u102 Z293 102),Z1239,(R (R u108 (R (R Z2270 u100 100) u106 106) 108) u112 112),Z3546⟩,⟨Z548,Z1423,Z2630,Z3787⟩,⟨(R (R Z826 u79 79) u112 112),(R u127 (R u95 Z1588 95) 127),Z2878,Z3925⟩,⟨Z1076,(R u102 (R u98 Z1943 98) 102),(R Z3200 u61 61),Z4111⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1151 u31 31) u55 55),Z2017,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z361,Z1288,(R u48 Z2332 48),Z3616⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),Z2682,Z3830⟩,⟨Z953,(R Z1658 u128 128),Z2946,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z175,Z1191,Z2074,Z3341⟩,⟨(R u1 Z420 1),Z1341,(R u63 Z2394 63),Z3680⟩,⟨Z671,Z1507,(R (R Z2748 u119 119) u125 125),Z3866⟩,⟨(R u82 Z999 82),(R (R Z1796 u97 97) u100 100),Z2978,Z4035⟩⟩,⟨⟨(R u65 Z233 65),Z1223,(R u34 Z2134 34),Z3498⟩,⟨(R (R Z509 u66 66) u106 106),Z1400,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3745⟩,⟨(R u48 Z790 48),Z1538,(R u102 Z2787 102),(R (R Z3897 u15 15) u79 79)⟩,⟨Z1043,(R u102 Z1887 102),(R (R Z3094 u44 44) u59 59),Z4068⟩⟩,⟨⟨Z310,Z1248,Z2281,Z3560⟩,⟨(R Z564 u79 79),Z1430,(R Z2644 u123 123),Z3800⟩,⟨(R u82 Z906 82),(R u95 (R Z1600 u79 79) 95),(R Z2884 u55 55),Z3936⟩,⟨(R u18 Z1087 18),(R u102 (R u98 Z1950 98) 102),Z3223,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u95 Z1157 95),(R u48 Z2028 48),Z3318⟩,⟨Z385,(R u18 Z1299 18),(R u48 Z2341 48),Z3620⟩,⟨(R Z640 u15 15),Z1478,(R (R Z2697 u100 100) u114 114),Z3835⟩,⟨(R Z964 u81 81),Z1752,(R (R Z2959 u123 123) u125 125),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z194,Z1201,Z2083,Z3445⟩,⟨(R u65 Z437 65),Z1355,(R u48 (R Z2456 u44 44) 48),Z3697⟩,⟨Z705,Z1513,(R (R Z2752 u119 119) u125 125),Z3875⟩,⟨(R u82 Z1009 82),Z1852,Z2992,Z4045⟩⟩,⟨⟨Z244,Z1227,(R (R Z2193 u44 44) u59 59),Z3521⟩,⟨Z522,Z1404,Z2597,Z3760⟩,⟨(R u48 Z795 48),Z1542,Z2794,Z3903⟩,⟨Z1057,Z1894,(R (R Z3119 u123 123) u128 128),Z4075⟩⟩,⟨⟨Z329,(R Z1260 u17 17),(R Z2299 u61 61),Z3579⟩,⟨Z594,Z1437,Z2652,Z3806⟩,⟨Z917,Z1620,(R (R Z2907 u119 119) u128 128),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u82 Z1107 82),Z1971,(R (R Z3227 u125 125) u128 128),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u95 Z1166 95),(R u102 Z2041 102),Z3324⟩,⟨Z400,(R u82 Z1319 82),(R u102 Z2363 102),Z3639⟩,⟨Z653,(R u95 Z1487 95),(R (R Z2721 u55 55) u61 61),Z3847⟩,⟨Z970,Z1766,(R (R Z2964 u123 123) u125 125),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z211 1),Z1211,Z2103,Z3471⟩,⟨(R u65 Z446 65),(R (R Z1367 u31 31) u59 59),(R u48 (R Z2460 u44 44) 48),Z3719⟩,⟨Z716,Z1526,Z2762,Z3881⟩,⟨Z1021,Z1872,(R (R Z3012 u106 106) u114 114),Z4055⟩⟩,⟨⟨(R u102 Z282 102),Z1232,(R u108 Z2200 108),Z3539⟩,⟨Z541,Z1412,(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨Z814,Z1548,Z2859,Z3916⟩,⟨Z1069,(R u102 (R u98 Z1936 98) 102),Z3196,Z4104⟩⟩,⟨⟨Z336,Z1271,Z2320,Z3591⟩,⟨(R u108 Z604 108),Z1442,Z2656,Z3813⟩,⟨Z934,(R Z1630 u31 31),(R Z2911 u128 128),Z3949⟩,⟨(R u82 Z1115 82),(R Z1984 u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
