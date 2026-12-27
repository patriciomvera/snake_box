import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2564326 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133052584837166) (lf 155655) (lf 155655)) (lf 7583703087) (lf 63228026183699) (lf 66528306077753)) (node (lf 10671562887) (lf 66524279136297) (lf 119311441764505) (lf 3309861)) (node (lf 86441664369572614550798350) (lf 4094042145) (lf 6375989279) (lf 3490135)) (node (lf 11342766217) (lf 128656686547147) (lf 130307900137643) (lf 3383707))) (node (node (node (lf 13356032135) (lf 128655343566906) (lf 13356032135) (lf 13356032135)) (lf 11289668611578937106450) (lf 1744981) (lf 7852499005)) (node (lf 963870386017157254) (lf 1116994424494424216) (lf 50033349713947) (lf 3277107)) (node (lf 6509830173) (lf 47834057990151) (lf 194621209362531) (lf 3514795)) (node (lf 10994736881380184383498) (lf 15906513101) (lf 130307833036972) (lf 1884262))) (node (node (node (lf 9961593097067773902854) (lf 133055269191766) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1482805) (lf 16443482325) (lf 3285391)) (node (lf 50031738707987) (lf 846779546229620890) (lf 6510321755) (lf 3375425)) (node (lf 30239724216359) (lf 1035945575462789254) (lf 127558852821190) (lf 3391851)) (node (lf 11879686315) (lf 114912858300559) (lf 1085497268139327664) (lf 131951596797976))) (node (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 9002857885867424759956) (lf 53332287348809) (lf 3522841)) (node (lf 1286173) (lf 103916332548268) (lf 123709890928797) (lf 3342663)) (node (lf 127005875364007) (lf 15638012041) (lf 13282196226605859799080) (lf 3342709)) (node (lf 11142112670088899674126) (lf 12396644407632502292552) (lf 2007157) (lf 100066161770526)))) (node (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 132503030849709) (lf 120410953392339) (lf 1693419988130267192)) (node (lf 14429659271) (lf 3825541145) (lf 136903762043081) (lf 3162411)) (node (lf 88521357615247) (lf 1441185969645944864) (lf 53332555735073) (lf 3359067)) (node (lf 15637881001) (lf 5436448843) (lf 129758144315562) (lf 3506559))) (node (node (node (lf 5033287691) (lf 119860592590926) (lf 5033287691) (lf 5033287691)) (lf 100617462112403) (lf 6241853525) (lf 208914457788476)) (node (lf 10330573028833030774804) (lf 33539064422427) (lf 12765570287405265141786) (lf 3408183)) (node (lf 123705863954589) (lf 12027736546106405347334) (lf 16242229475) (lf 3309923)) (node (lf 129205167055019) (lf 15906480269) (lf 62129722499121) (lf 2031736))) (node (node (node (lf 113811198697607) (lf 128657491050586) (lf 113811198697607) (lf 113811198697607)) (lf 4094107701) (lf 48934106587207) (lf 3416479)) (node (lf 120407194837147) (lf 4094124077) (lf 6510321749) (lf 3506497)) (node (lf 56628540203047) (lf 7047028807) (lf 127558852591782) (lf 3309933)) (node (lf 12685025453) (lf 936862535504150670) (lf 63228563054643) (lf 100066027552796))) (node (node (node (lf 1728659) (lf 133057014022256) (lf 1728659) (lf 1728659)) (lf 1396149973103861810) (lf 66526426882073) (lf 3490077)) (node (lf 121506572230805) (lf 516143) (lf 1008927827197264028) (lf 3359055)) (node (lf 1035923583082487942) (lf 58829979639883) (lf 136904835915977) (lf 3424633)) (node (lf 97318524510351) (lf 123709085573321) (lf 7852679253) (lf 119857371365406)))) (node (node (node (node (lf 4764852231) (lf 128655075131446) (lf 4764852231) (lf 4764852231)) (lf 131953275011240) (lf 133604958691475) (lf 16712114393)) (node (lf 14429905043) (lf 101717107974297) (lf 123709622395033) (lf 3359023)) (node (lf 1318945) (lf 1745097) (lf 12986944728738332016672) (lf 3539291)) (node (lf 32438747504683) (lf 7315529805) (lf 7584194667) (lf 1294366))) (node (node (node (lf 13691617421) (lf 131955220676686) (lf 13691617421) (lf 13691617421)) (lf 133602810945683) (lf 6241820693) (lf 2040033)) (node (lf 32437673631771) (lf 11584834534455803985946) (lf 120960977617098) (lf 3211577)) (node (lf 123156108116120) (lf 127008023060679) (lf 56631493189671) (lf 3457383)) (node (lf 1417261) (lf 44535523139599) (lf 1657386792527724592) (lf 100065759117336))) (node (node (node (lf 113261375774854) (lf 126458870415456) (lf 113261375774854) (lf 113261375774854)) (lf 7852236853) (lf 1540282755446358086) (lf 3547567)) (node (lf 102815008776339) (lf 4094124077) (lf 6510321693) (lf 3195205)) (node (lf 10847144912192706764806) (lf 7047159881) (lf 62129454243913) (lf 3457393)) (node (lf 15906218125) (lf 1712209) (lf 1666395090623021106) (lf 119857237147676))) (node (node (lf 10182981059645553156114) (lf 12416639143) (lf 66526963769417) (lf 3473695)) (node (lf 6936696433977169445004) (lf 4228341791) (lf 6510338135) (lf 3539279)) (node (lf 3825541159) (lf 12175256455500821782538) (lf 1117024664621220008) (lf 3219847)) (node (lf 96768768688270) (lf 1080987069898653896) (lf 13724918087124272185396) (lf 131951999451166)))) (node (node (node (node (lf 11208351879) (lf 117660227125306) (lf 11208351879) (lf 11208351879)) (lf 63225878454323) (lf 133605361344659) (lf 16711884985)) (node (lf 14429905031) (lf 136901614297241) (lf 1794139) (lf 3506479)) (node (lf 53328528793625) (lf 47834058006599) (lf 1013430876934635680) (lf 3375457)) (node (lf 58827831894059) (lf 14832738507) (lf 7584194605) (lf 1687630))) (node (node (node (lf 43433863536651) (lf 123159664394326) (lf 43433863536651) (lf 43433863536651)) (lf 133603213598867) (lf 16443416787) (lf 3187075)) (node (lf 50029859659795) (lf 102816351084699) (lf 120410617757850) (lf 3473723)) (node (lf 1482921) (lf 127007486173319) (lf 1612345298024710182) (lf 3228009)) (node (lf 4094042157) (lf 12322848423588720623630) (lf 16175177905) (lf 119856968712216))) (node (node (node (lf 3422773267) (lf 136354475212896) (lf 3422773267) (lf 3422773267)) (lf 16443154611) (lf 118761685926086) (lf 3178773)) (node (lf 837756402579759250) (lf 499757) (lf 123709890977997) (lf 3342661)) (node (lf 100616656707719) (lf 15638012103) (lf 66528037642313) (lf 3391859)) (node (lf 26941189349391) (lf 62127843434569) (lf 134156727894226) (lf 131951865233436))) (node (node (lf 954862087250813074) (lf 3825655861) (lf 103972048106303450790821912) (lf 3178789)) (node (lf 8117414155484147122316) (lf 4228358201) (lf 6376087631) (lf 3342675)) (node (lf 7046832169) (lf 129206509478091) (lf 1630362445917470794) (lf 3473789)) (node (lf 3288719405) (lf 63228026200147) (lf 134706416484532) (lf 113261375242286))))) (node (node (node (node (node (lf 141838208024582) (lf 136351119769646) (lf 141838208024582) (lf 141838208024582)) (lf 7583703085) (lf 12470404365078758055954) (lf 66528305946681)) (node (lf 12282224793) (lf 66524279136281) (lf 123709622509769) (lf 3326245)) (node (lf 10551960982613844549646) (lf 3825606689) (lf 1843297) (lf 3539287)) (node (lf 15637749927) (lf 128657491853515) (lf 129207851638955) (lf 3408255))) (node (node (node (lf 110512261243017) (lf 131953878499386) (lf 110512261243017) (lf 110512261243017)) (lf 11289920813158069854226) (lf 5973385299) (lf 208914994790492)) (node (lf 963870386419859590) (lf 1531963) (lf 12765570287955625001034) (lf 3309875)) (node (lf 6509830169) (lf 56630151012359) (lf 194621209395299) (lf 3539297)) (node (lf 102816082665643) (lf 14027432077) (lf 131957301805228) (lf 1917034))) (node (node (node (lf 9961593105863866925062) (lf 136353804124246) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 3825639475) (lf 14832803989) (lf 3293443)) (node (lf 50031738707979) (lf 102816283967642) (lf 6241869909) (lf 3408193)) (node (lf 56628003282983) (lf 1646665) (lf 127558852821158) (lf 3457387)) (node (lf 12684992683) (lf 114912858267791) (lf 1990771) (lf 133051108442136))) (node (node (node (lf 14161191059) (lf 131957099724906) (lf 14161191059) (lf 14161191059)) (lf 1499191) (lf 66526963769431) (lf 3244315)) (node (lf 51131384602653) (lf 103915929829532) (lf 123709890863261) (lf 3162443)) (node (lf 127005338427527) (lf 1663051) (lf 136905372803303) (lf 3252619)) (node (lf 11142112670088899641358) (lf 12396716465226540220488) (lf 8121131123) (lf 102265185058846)))) (node (node (node (node (lf 1006706695) (lf 119858981978166) (lf 1006706695) (lf 1006706695)) (lf 132503030849705) (lf 133605092925651) (lf 1693419988130136120)) (node (lf 14429905049) (lf 8120639529) (lf 119311441666201) (lf 3244331)) (node (lf 10805829775) (lf 1441185969377509408) (lf 12986944728738600517712) (lf 3391835)) (node (lf 15637749897) (lf 6241755211) (lf 1062978719843958954) (lf 3539327))) (node (node (node (lf 2885902347) (lf 123159127523406) (lf 2885902347) (lf 2885902347)) (lf 133602945179827) (lf 7852466261) (lf 778303)) (node (lf 10330573028833030774792) (lf 32439015923739) (lf 121510733439179) (lf 3424567)) (node (lf 123705863954585) (lf 118211393167559) (lf 16242262243) (lf 3342691)) (node (lf 102266259734699) (lf 8707854109071898132620) (lf 62129454063665) (lf 85772107743256))) (node (node (node (lf 113811198828687) (lf 131956025983066) (lf 113811198828687) (lf 113811198828687)) (lf 3825639445) (lf 12617996333166656897094) (lf 3449251)) (node (lf 102814874558611) (lf 4094124061) (lf 53332555767837) (lf 3522881)) (node (lf 56628003266567) (lf 5973352521) (lf 127008761233574) (lf 3285391)) (node (lf 15906250925) (lf 114363102478478) (lf 1666395641519816786) (lf 102265050841116))) (node (node (node (lf 12013756563) (lf 136355548954736) (lf 12013756563) (lf 12013756563)) (lf 1396149973103861798) (lf 66526963769429) (lf 3359007)) (node (lf 121508719730843) (lf 516127) (lf 995415378645057692) (lf 3440975)) (node (lf 1035927981128999046) (lf 50033081278475) (lf 136904835915945) (lf 3449251)) (node (lf 96218744414351) (lf 132505178595529) (lf 7852679221) (lf 123155906297886)))) (node (node (node (node (lf 4765048839) (lf 131953610063926) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 133605361377491) (lf 16712114361)) (node (lf 12282224775) (lf 136901614297269) (lf 9150593986187843240136) (lf 3408175)) (node (lf 2214846493) (lf 1745101) (lf 15101305049) (lf 3244381)) (node (lf 58827026571307) (lf 5436448781) (lf 7315742797) (lf 1425454))) (node (node (node (lf 1171471) (lf 133054732320846) (lf 1171471) (lf 1171471)) (lf 102816619585683) (lf 7852433429) (lf 1974497)) (node (lf 50029859676187) (lf 11584834533905444192282) (lf 990912328639266970) (lf 3326265)) (node (lf 368681) (lf 127007083520135) (lf 1612345848116297798) (lf 3506535)) (node (lf 3288703019) (lf 44535523106831) (lf 1657386792259289136) (lf 102264782405656))) (node (node (node (lf 1204243) (lf 128657893703776) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 14564384979) (lf 3383707)) (node (lf 120407194820755) (lf 4094124061) (lf 6241820701) (lf 3227973)) (node (lf 100617059377319) (lf 7047028745) (lf 62129454243881) (lf 3482023)) (node (lf 8707709976289488486540) (lf 53331750412365) (lf 134706483716307) (lf 123155772080156))) (node (node (lf 86321931657363) (lf 12282388647) (lf 53332287234073) (lf 3490079)) (node (lf 8117288054694580748428) (lf 4228309039) (lf 6510338127) (lf 3244369)) (node (lf 7046766631) (lf 12175328513094859710474) (lf 1925227) (lf 3375485)) (node (lf 96768768655502) (lf 1728595) (lf 136905641320661) (lf 133051511095326)))) (node (node (node (node (lf 13355835527) (lf 119859250413626) (lf 13355835527) (lf 13355835527)) (lf 32439284424723) (lf 981902380739747986) (lf 1121530463204868280)) (node (lf 819742003801768070) (lf 136901614280857) (lf 51133398278219) (lf 3522863)) (node (lf 6509830175) (lf 56630151028807) (lf 1859683) (lf 3408225)) (node (lf 58827026554891) (lf 15906480331) (lf 13429734148749316948012) (lf 1753174))) (node (node (node (lf 25840603750407) (lf 126458199326806) (lf 25840603750407) (lf 25840603750407)) (lf 837769598330101906) (lf 14295916693) (lf 3195139)) (node (lf 32437673615371) (lf 103366643826858) (lf 1810525) (lf 3506491)) (node (lf 1482925) (lf 127008023044231) (lf 128108608643271) (lf 3309929)) (node (lf 3288702989) (lf 12322848423588720590862) (lf 16175145169) (lf 123155503644696))) (node (node (node (lf 5570256915) (lf 128658296356966) (lf 5570256915) (lf 5570256915)) (lf 12685090997) (lf 1777753) (lf 3277077)) (node (lf 981871590655615122) (lf 499741) (lf 123709890977949) (lf 3162439)) (node (lf 127005875314855) (lf 14564335817) (lf 66528037642281) (lf 3424627)) (node (lf 26941189316623) (lf 62128917192783) (lf 134156727894194) (lf 133051376877596))) (node (node (lf 10671562899) (lf 3825655849) (lf 103972048137830297449857048) (lf 3195173)) (node (lf 1302559) (lf 4228358193) (lf 6376087583) (lf 3359063)) (node (lf 7046897705) (lf 129207314784459) (lf 1630362445917470762) (lf 3506557)) (node (lf 62125695688749) (lf 63228026216531) (lf 136355885252788) (lf 117659421818926))))) (node (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 7583703081) (lf 12470512451469814947858) (lf 66527500640313)) (node (lf 14429708441) (lf 3825639449) (lf 136904298930391) (lf 3162407)) (node (lf 10551960982613777399822) (lf 1441185969646010416) (lf 53332555800657) (lf 3211609)) (node (lf 12416589993) (lf 128657491869899) (lf 129758144512202) (lf 3441023))) (node (node (node (lf 1812062219) (lf 136351925076026) (lf 1812062219) (lf 1812062219)) (lf 11289920815357093109778) (lf 6241820755) (lf 208914994790460)) (node (lf 963870386419810438) (lf 33539064487979) (lf 12765570287955625000986) (lf 3326259)) (node (lf 10625756950164884652056) (lf 56630687883271) (lf 133606435250403) (lf 3162467)) (node (lf 129204361732267) (lf 15906611405) (lf 1974385) (lf 1966192))) (node (node (node (lf 96217938911367) (lf 123159932829786) (lf 96217938911367) (lf 96217938911367)) (lf 4094074931) (lf 1761367) (lf 3326211)) (node (lf 85232590957988797898440714) (lf 1548349) (lf 6241869901) (lf 3440961)) (node (lf 56628540153895) (lf 5436416071) (lf 1044962122311188646) (lf 3506539)) (node (lf 11611234445) (lf 113813078204559) (lf 64329148555315) (lf 136349643374616))) (node (node (node (lf 1269907) (lf 133056611369066) (lf 1269907) (lf 1269907)) (lf 31339772796967) (lf 53332287348761) (lf 3326235)) (node (lf 85837127663781805736280084) (lf 516155) (lf 1008927827197329612) (lf 3244363)) (node (lf 127005875298439) (lf 50033081294923) (lf 132506789404873) (lf 3375481)) (node (lf 11142112669538808283150) (lf 123709085573325) (lf 66528306159701) (lf 113260301500446)))) (node (node (node (node (lf 2617319431) (lf 123157516910646) (lf 2617319431) (lf 2617319431)) (lf 131953275027628) (lf 133605361361107) (lf 1693419987324829752)) (node (lf 12282224787) (lf 8120639513) (lf 136903762043033) (lf 3309867)) (node (lf 10671579279) (lf 178126521466952) (lf 12986944728738600517664) (lf 3473755)) (node (lf 8560118009301034123400) (lf 7315497035) (lf 129207784521898) (lf 1245208))) (node (node (node (lf 5033385995) (lf 126457662455886) (lf 5033385995) (lf 5033385995)) (lf 102816485367955) (lf 5973385237) (lf 25636356158)) (node (lf 7969822190145161560200) (lf 11584834534455804051498) (lf 121510733373595) (lf 3506487)) (node (lf 123705863938201) (lf 127007486189767) (lf 1892455) (lf 3359079)) (node (lf 128654538801323) (lf 1695823) (lf 1657386792527921232) (lf 86871619387416))) (node (node (node (lf 95668115988614) (lf 133055537627226) (lf 95668115988614) (lf 95668115988614)) (lf 7852204085) (lf 1540282755513507922) (lf 3482023)) (node (lf 120407060603027) (lf 499771) (lf 6510321741) (lf 3547567)) (node (lf 56628540137479) (lf 7047094345) (lf 1908841) (lf 3375473)) (node (lf 12684992653) (lf 114363102445710) (lf 1666395641519816754) (lf 113260167282716))) (node (node (node (lf 14161240211) (lf 136355683172466) (lf 14161240211) (lf 14161240211)) (lf 1396149973036711974) (lf 53332287332377) (lf 3408159)) (node (lf 121508719763613) (lf 4228341815) (lf 1008927826794610844) (lf 3457359)) (node (lf 1384489) (lf 58829174300683) (lf 1117024664621465800) (lf 3506553)) (node (lf 792729753094504590) (lf 132506252353743) (lf 8121131093) (lf 126454441230366)))) (node (node (node (node (lf 1122439) (lf 136351656640566) (lf 1122439) (lf 1122439)) (lf 32439284441139) (lf 120410953375891) (lf 16712016089)) (node (lf 14429708423) (lf 101717107875993) (lf 9150562459341049888920) (lf 3440943)) (node (lf 53328528793629) (lf 14228750536) (lf 15101304993) (lf 3293533)) (node (lf 58827831877675) (lf 7315628109) (lf 7315742765) (lf 1490998))) (node (node (node (lf 25840603750411) (lf 136353267253326) (lf 25840603750411) (lf 25840603750411)) (lf 133603213631667) (lf 14564368595) (lf 16644964576)) (node (lf 50031738724379) (lf 103916399648939) (lf 120960977617050) (lf 3359035)) (node (lf 160532187676712) (lf 127008023109831) (lf 1612345848116297766) (lf 3178857)) (node (lf 4094009387) (lf 43435743043599) (lf 16175177961) (lf 113259898847256))) (node (node (node (lf 1812111379) (lf 131956428636256) (lf 1812111379) (lf 1812111379)) (lf 12685058227) (lf 14564384967) (lf 3211535)) (node (lf 120409073901723) (lf 499765) (lf 105180088500219139439820828) (lf 3260741)) (node (lf 96218610196615) (lf 14027399367) (lf 66527500755017) (lf 3506545)) (node (lf 1433647) (lf 62127843434573) (lf 134706483716275) (lf 126454307012636))) (node (node (lf 99516339626131) (lf 101167352135846) (lf 66526963769369) (lf 3522847)) (node (lf 8117414157133615939732) (lf 4228309023) (lf 6510338079) (lf 3260753)) (node (lf 3825606697) (lf 12175328519691929477130) (lf 59930565173323) (lf 3391869)) (node (lf 96218677297294) (lf 50033618231379) (lf 136905641320629) (lf 136350046027806)))) (node (node (node (node (lf 1368199) (lf 123157785346106) (lf 1368199) (lf 1368199)) (lf 63225878470707) (lf 1089988771796639890) (lf 7852630109)) (node (lf 963857191877623942) (lf 136901614182553) (lf 51133398278171) (lf 3211569)) (node (lf 2214830105) (lf 56630687899719) (lf 63229100089443) (lf 3440993)) (node (lf 10994520702001000833034) (lf 13758980237) (lf 132507057873101) (lf 1785946))) (node (node (node (lf 43432789794823) (lf 128657222615126) (lf 43432789794823) (lf 43432789794823)) (lf 1089971177462849682) (lf 14832836821) (lf 3227907)) (node (lf 50029859659787) (lf 103366643826842) (lf 53332555817045) (lf 3522875)) (node (lf 12081004712) (lf 963883583378350214) (lf 128108608413863) (lf 3342697)) (node (lf 7315267629) (lf 12322848423038629232654) (lf 16175145137) (lf 126454038577176))) (node (node (node (lf 5570453523) (lf 131956831289446) (lf 5570453523) (lf 5570453523)) (lf 16443187381) (lf 53332287348821) (lf 3375385)) (node (lf 981886983818403986) (lf 103916399665309) (lf 121510733455517) (lf 3211591)) (node (lf 127004935774343) (lf 15638077641) (lf 13282160193960348811304) (lf 3506547)) (node (lf 25841409253391) (lf 62128917192781) (lf 134156727763122) (lf 136349911810076))) (node (node (lf 12282175635) (lf 3825655833) (lf 123709622509781) (lf 3227941)) (node (lf 18144022454287) (lf 4094107697) (lf 6376054863) (lf 3408215)) (node (lf 11879653543) (lf 129207314800843) (lf 1630362445917274154) (lf 3539325)) (node (lf 3288719401) (lf 50033618214931) (lf 2039929) (lf 119858445107246))))) (node (node (node (node (node (lf 1196166) (lf 113261912113206) (lf 1196166) (lf 1196166)) (lf 11216124826914795126824) (lf 12470512453668838203410) (lf 1693419988130267224)) (node (lf 12282175623) (lf 8120639541) (lf 123709622509721) (lf 3309863)) (node (lf 10805829787) (lf 1441185969646010400) (lf 53332555800609) (lf 3342681)) (node (lf 15637815465) (lf 1679437) (lf 129758144512170) (lf 3473791))) (node (node (node (lf 2885804043) (lf 117661569302606) (lf 2885804043) (lf 2885804043)) (lf 102816619602099) (lf 7852433491) (lf 208914994659388)) (node (lf 1253401) (lf 33539064487963) (lf 12765570287955624935450) (lf 3359031)) (node (lf 88521357631641) (lf 12027664488512367419398) (lf 15705358563) (lf 3228003)) (node (lf 129205167038635) (lf 14832738445) (lf 62129722695729) (lf 1982578))) (node (node (node (lf 113810124955783) (lf 126458467762266) (lf 113810124955783) (lf 113810124955783)) (lf 7852171315) (lf 52232775721043) (lf 3350935)) (node (lf 102815008792731) (lf 4094124085) (lf 6241869853) (lf 3473729)) (node (lf 30239724199943) (lf 5973286983) (lf 1044962122311188646) (lf 3244397)) (node (lf 15906218155) (lf 114363102478534) (lf 64329148424243) (lf 86871887822876))) (node (node (node (lf 1466515) (lf 136355146301546) (lf 1466515) (lf 1466515)) (lf 11437260579666835947558) (lf 66526426882121) (lf 3391773)) (node (lf 85837127663781805736280076) (lf 516151) (lf 1008927827197329564) (lf 3342667)) (node (lf 819750800968704134) (lf 58829979623499) (lf 132506789404841) (lf 3408249)) (node (lf 97318524510375) (lf 132505178595533) (lf 66528306159669) (lf 117658348077086)))) (node (node (node (node (lf 2617368583) (lf 126456051843126) (lf 2617368583) (lf 2617368583)) (lf 131953275027624) (lf 120410819158163) (lf 16712114409)) (node (lf 14429708435) (lf 94300641405253634983526424) (lf 123709622493337) (lf 3326251)) (node (lf 87971601793166) (lf 1679561) (lf 12986944728738600452128) (lf 3490139)) (node (lf 1400875) (lf 6241787981) (lf 1941613) (lf 1277980))) (node (node (node (lf 11544002701) (lf 128656685744206) (lf 11544002701) (lf 11544002701)) (lf 133603213615283) (lf 7852499029) (lf 2040049)) (node (lf 1269787) (lf 11584834534455804051482) (lf 120410684874907) (lf 3522871)) (node (lf 123156108132504) (lf 113812943986823) (lf 57731273482279) (lf 3424615)) (node (lf 128655344107691) (lf 44535523139655) (lf 1657386792527921200) (lf 95667712540696))) (node (node (node (lf 113260302033030) (lf 136354072559706) (lf 113260302033030) (lf 113260302033030)) (lf 4094074901) (lf 1540282755513507910) (lf 3514795)) (node (lf 120409073885339) (lf 4094124085) (lf 53332555702301) (lf 3178821)) (node (lf 10847144907794660253702) (lf 5436416009) (lf 66528037642343) (lf 3408241)) (node (lf 15906349229) (lf 113813011087502) (lf 1666395641519685682) (lf 117658213859356))) (node (node (lf 14161436819) (lf 12416639155) (lf 66526426865689) (lf 3440927)) (node (lf 121508719730837) (lf 4228341807) (lf 6510338139) (lf 3490127)) (node (lf 3288670247) (lf 58829979607051) (lf 1080992019110232232) (lf 3187075)) (node (lf 96768768688294) (lf 1080978823360118984) (lf 8121131061) (lf 128653464518686)))) (node (node (node (node (lf 1171591) (lf 113262180548666) (lf 1171591) (lf 1171591)) (lf 63225610018867) (lf 133605092909203) (lf 16712016057)) (node (lf 14429905055) (lf 136901614297257) (lf 9150593986187708924056) (lf 3457327)) (node (lf 2214846489) (lf 1630279) (lf 15101206689) (lf 3318163)) (node (lf 32438747488267) (lf 14027432139) (lf 7584194637) (lf 1523770))) (node (node (node (lf 43432789794827) (lf 119861129461846) (lf 43432789794827) (lf 43432789794827)) (lf 133602945163411) (lf 14832804051) (lf 3162371)) (node (lf 32437673615379) (lf 103916399583387) (lf 120960977551514) (lf 3391803)) (node (lf 1417385) (lf 118211393151111) (lf 1612345848116068390) (lf 3211625)) (node (lf 7315234859) (lf 12322848423588720623686) (lf 16175177937) (lf 117657945423896))) (node (node (node (lf 3422724115) (lf 133055940280416) (lf 3422724115) (lf 3422724115)) (lf 12148170901) (lf 14430134471) (lf 3244303)) (node (lf 120409073868947) (lf 4094009373) (lf 123709890978005) (lf 3293509)) (node (lf 127005338443943) (lf 14564270279) (lf 66527500754985) (lf 3359091)) (node (lf 26941189349415) (lf 53331750412361) (lf 133605898215603) (lf 128653330300956))) (node (node (lf 99516339658901) (lf 1515577) (lf 66526426767385) (lf 3244321)) (node (lf 8117414157133615939724) (lf 4228243487) (lf 6376087639) (lf 3162451)) (node (lf 3288670217) (lf 120410416455883) (lf 58830516477995) (lf 3416479)) (node (lf 1450033) (lf 63227757764691) (lf 134706483601589) (lf 100067235512366)))) (node (node (node (node (lf 1630343) (lf 126456320278586) (lf 1630343) (lf 1630343)) (lf 63225610002451) (lf 1089990970954113170) (lf 7852630077)) (node (lf 963870386419859602) (lf 1116994424628740264) (lf 51133398212635) (lf 3162419)) (node (lf 53328528777241) (lf 56630687948871) (lf 194620672491619) (lf 3490145)) (node (lf 10994736874783114616842) (lf 14832771277) (lf 132507057873069) (lf 1835104))) (node (node (node (lf 43433863667727) (lf 131955757547606) (lf 43433863667727) (lf 43433863667727)) (lf 1089973376486105234) (lf 16443449557) (lf 3260675)) (node (lf 50031738740763) (lf 103366643761306) (lf 53332555817037) (lf 3350935)) (node (lf 1368103) (lf 1035941177416278150) (lf 127008828350631) (lf 3359083)) (node (lf 7315365933) (lf 114912858300615) (lf 16174948529) (lf 128653061865496))) (node (node (node (lf 1220755) (lf 133056342933606) (lf 1220755) (lf 1220755)) (lf 16443220149) (lf 66526426882133) (lf 3490073)) (node (lf 981886983952621714) (lf 103916399599773) (lf 121510733389981) (lf 3293511)) (node (lf 100617059360903) (lf 15638143177) (lf 13282196222757367775272) (lf 3309941)) (node (lf 11142112670088899674150) (lf 62128917192777) (lf 133605831098546) (lf 95668115193886))) (node (node (lf 14429659283) (lf 8120639543) (lf 136903762043093) (lf 3260709)) (node (lf 10551960982613844549658) (lf 4094107681) (lf 6376054815) (lf 3424599)) (node (lf 12416524455) (lf 119860593524939) (lf 1630361895557480490) (lf 3359103)) (node (lf 62125695688745) (lf 63227757748243) (lf 66528306077785) (lf 123156980039726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeda437c2010f25 0xc52438c3db09e6 0xf441e5487386b6 0xf3c1aa83ca90eb) (w 0x1b043c0872c90ef 0x19ae3c0866a8e5b 0x1dac34a48798d82 0x153c42c46958e5e)) (q (w 0x1e04360487b90a2 0x21fe43c830890fb 0x21ac42a84750f81 0x1b2e32886ca9103) (w 0x1b22441c4750f19 0x2216339830b0c9e 0x1da2443c0af0579 0x222e36288898ed6))) (q (q (w 0x2072441c8830f51 0x14942a0488d817e 0x122e2458314911f 0x1fda448c7810d21) (w 0x1c723fbc2e905ce 0x14423b4c7690ed6 0x181a449c11b09ea 0x2fc40f48958a9e)) (q (w 0x5c0034897908e 0x1c6244dc0671133 0x227e081889d8cd6 0x193c450c7890c59) (w 0x18b2451c1030ce6 0x1d94452c6530efe 0x22a63c08764914f 0x1dfa455c7810e31)))) (q (q (q (w 0x18b4456c7190f02 0x1ad2458c511115f 0x193439846b58f02 0x2252459c5390e63) (w 0x21f434848b5914e 0x22a645486a68d23 0x15c245bc37d0961 0x60c2b848b986ba)) (q (w 0x22f600b83cc9177 0x22fe1e6839710e5 0x23063bf87810e99 0xd02461c3ab0629) (w 0x19d2462c3cf10ee 0x6a40fa46758ca2 0x23260a481de918f 0xaea465c8910e99))) (q (q (w 0x80418548cd846a 0x229e453860a919f 0x234634b87530ce1 0x5aa469c2cb0fb1) (w 0x23560f881f502fa 0x40246bc0d30969 0x22fc1e748d9817e 0x15240c48274917f)) (q (w 0x6640f048db82b6 0x237e08d879e91bb 0x1522470c6050b65 0x8e400348e382c6) (w 0x1a7e3b7869e91cb 0x88e09a82230cf2 0xc12473c27f04cd 0x9742fd48e9859a))))) (q (q (q (q (w 0x7fc2ad85ae91d7 0x23be468810091db 0x40a443c2c5110d 0x8ea478c2f50232) (w 0x1ad436048f384a6 0xb3418382ad0d6b 0x1d8c36948f58236 0x135418687130da7)) (q (w 0x23de0b085428e27 0x23e63ba87770e35 0xc2247dc04b021d 0x1c8438f48fd85ca) (w 0x143c480c6c911ff 0x1bb63a986ec9207 0x1a64377c7210ddd 0x192e32586aa8d33))) (q (q (w 0x1b0a355c89d0a1d 0x1a482c7750eee 0x32c0034907819a 0x242e3c087089213) (w 0x193c35d490d8e32 0x1ade3bb86b68d77 0x1aec387490f8cda 0x2424483881a8d77)) (q (w 0x244e48587729223 0x1a0c18686470db1 0x245e1f48314922b 0x245a48cc335078d) (w 0x1e14316491b89b2 0x122e240848a8f0b 0x1a5a48ec41308b1 0x9dc135491f8c9a)))) (q (q (q (w 0x248e1f283149243 0x182a353c7810d4d 0x1a9c36049259116 0xaba494c26b124f) (w 0x193c356492b8426 0x1bfe3b586fe925b 0x1e0437d492f8cde 0x19ba498c7650df7)) (q (w 0x19405249338c96 0x1a5c3a98786926b 0x24de0f186978c5a 0x205234dc6510d35) (w 0x24e6406880908c6 0x1dd249dc6fb0e31 0x193c339493d8eee 0x24fe0c1813c8ce7))) (q (q (w 0x2506406827f10b1 0x4d435887710cf5 0x193c38f850e8d63 0x250e02581f08c9f) (w 0x19fc11286410d41 0x19fe367830c8c83 0x191e09a86470d05 0x92e186824b0db2)) (q (w 0xc22341c8910e31 0x34400349459202 0x25260d48588928f 0x1ba24a5c5250b0d) (w 0x253638c86e98f02 0x177a4a7c7770e15 0x172429c49518a4a 0x2556376867092a7)))))) (q (q (q (q (q (w 0x255e0ab85670a91 0x15224acc04d0799 0x5840fa495b82c2 0xc2443e877e92bb) (w 0x258616d895f8c5a 0x1f7a4b1c2db0fad 0x14da3efc2eb05d2 0x221408149658a9e)) (q (w 0x1ac4147488585d6 0x259e28e87ee8d63 0x147442949698fe6 0x1f4c059884492d7) (w 0x1fb405887d492db 0x1c843c4496f903e 0xd6c1cb83f08f13 0x1d424b8c3cd079e))) (q (q (w 0x118c40149738c9a 0x131c42247fb8ff6 0x73c2c449758fa6 0xc4c1f849778386) (w 0x1e0439f49798622 0x25f603d800692f7 0x13c43cf497f8102 0x260e19c83cc9303)) (q (w 0x261616981990561 0xaec15f806b0479 0x1d6e3b5875a930f 0xf3c4c4c3970705) (w 0x1e043ab498b879a 0x1e0643e873e8eaf 0xa7e09b813b053d 0x12d425c83990701)))) (q (q (q (w 0x263611982bc90fb 0x1e6a4c7c047000d 0x241418349819302 0x211a4c9c6271323) (w 0x1e424cac80b0292 0x25ec3b9499789ea 0x1aa24cdc5791333 0x1e7a4cec7590eee)) (q (w 0x1d943064997932e 0x26860478006933f 0xf441e649a3812a 0x269e04a8006934b) (w 0x96c15e49a980ca 0x35408749ab84a6 0x26be0e0813c935b 0x26c618386b5055d))) (q (q (w 0x7d40d181850279 0x70c0d649b383e6 0x18da4dac2bd0586 0xc33c89b78ede) (w 0x64c0cd89b9826a 0x17962f2860a8337 0x1fd24ddc4750c15 0x1ddc3ac49bd8bc6)) (q (w 0x19243548268937f 0x182a324c62b0eb2 0x173c22382691152 0x792223c62b0c92) (w 0x12400346498332 0x1d6613f88668d53 0x27060f086910611 0x18de31c86370005))))) (q (q (q (q (w 0x24c31cc08d000d 0x194c39f857a9387 0x1d3e49e874e8e7f 0x173a4e2c01f0799) (w 0x22a430649c78bc6 0x7040d749c984d6 0x4f24e5c1f503e6 0x9fc3e249cd85ba)) (q (w 0x1ad415849cf84fa 0x18ac16683070d6b 0x20940cc880293a3 0x275606a84b493a7) (w 0xc524ebc2550479 0x19400349d987d6 0x194632886bc93b7 0x26ea35ec5e30c4d))) (q (q (w 0x52429c49bb8506 0x277e1be83ce93bb 0xc2a223c5e3088d 0x153c30649e184fe) (w 0x193632686c693c7 0x1b1e31582cb1361 0x1936185864d0ea1 0x1a363c21d0d8d)) (q (w 0x105425c4751808a 0x249c13449b181ae 0x12d24f3c30713cb 0x1d4c3a149e981ae) (w 0x70c0e481f08e87 0x27ae0be81f08ea7 0x1d024f6c21d055d 0xfac1e647418eee)))) (q (q (q (w 0x27c628e857e93df 0x7824f9c6510559 0x1dbc37b48cb9196 0x1e4a4fac6cf0def) (w 0x1dbc37149f78096 0x246e26b891a8dc7 0x1e924fcc4f70f39 0x21bc3d249fb8402)) (q (w 0x27fe2c8862893fb 0x176a500c18f0585 0x1a446b4a038bf6 0x281e28b83cc940b) (w 0xa82504c06d000d 0x104c25c4a0b84ba 0x283e2c885b0941b 0xf3a397c76b0e5d))) (q (q (w 0xcac18a476b866a 0x284e26c83149423 0xf2a50ac43d0629 0x19425a4a178096) (w 0x286e09d82109433 0x11f450ec4830629 0x288621b8314943f 0x182a511c4d71425)) (q (w 0x4dc1064a2588d2 0x1454087420d841e 0x289e1df8458841f 0x15f24cdc99b0c51) (w 0xfa44914a298e86 0x232e46585b09247 0x1e72515c04b079d 0x18a2516c79909f2))))))) (q (q (q (q (q (q (w 0x1b3a329c6530ee6 0x1b3e1868003136e 0x26de10a821b1371 0xb0a517c25f0bf5) (w 0x13f43cc4a31846a 0x245648a81349467 0x1432519ca330f35 0xc4c2744a35928a)) (q (w 0x1c843aa44e789ce 0x1d5622085d889d3 0x1a51bc40d096a 0xdf41e34a398032) (w 0x9a4493830a9477 0x19063208134947b 0x24451fc099000d 0x12e41cc84b49483))) (q (q (w 0x291627f80fe9487 0x19b2523c2350bbd 0x178c4534a498eee 0x22be457850c9497) (w 0x128c526c94f0f05 0x13bc2608a4f8c5a 0xd941b586ce94a3 0xd741aa854894a7)) (q (w 0x295e1c084b094ab 0x296613489330205 0xc1a52dc2db060d 0x35415e4925924a) (w 0x128c329870894bb 0x1c262c885788ca7 0x297e227893b0a21 0x298605f82f101fd)))) (q (q (q (w 0x1bca385ca490e15 0xf861f0830d0da6 0x1b4e1fe83f50d9d 0x123e248848f0629) (w 0x1bce1b480b3094d 0x1442524c163000d 0x2c407f4a63913a 0x10241bf4a6585e2)) (q (w 0x27ac0fa4a67862a 0xf3400c895893d7 0x1294486850c94d3 0x13a6274871e94d7) (w 0x176a38fc2050b5d 0xf7c2d64a6d846a 0x156c38f4a6f8aa2 0x29c6064810e8e3f))) (q (q (w 0x3fa496c92d0e01 0x159c2a14a6394c6 0xf5c2884a7382b6 0x18b43c4870094eb) (w 0x143253bc44f0f13 0x1e0c3164a798e36 0x29f60e381aa94f7 0x22ba53fc4d1115d)) (q (w 0x1ddc3c14a818982 0x1e0e31687758eea 0x1b641864a838c46 0x2a163b986248db3) (w 0x2a1e2d181c70b19 0x1dfe3bf88ab0a15 0x18a2380c7210e01 0x29da3bac62d0eea))))) (q (q (q (q (w 0x19443c548ab85ea 0xace31682b314ef 0x2a2639186cb14b5 0x1e2c357c6cd0d5d) (w 0xa0c545c62d04d2 0x2a3e00f8458951b 0xf1a548c123115d 0xf3a549c3cb0036)) (q (w 0x142a54ac337002e 0x168a54bc5ad09d2 0xcfc22c4a998276 0x2a4c1a0433f951e) (w 0xf6c2d84a9b878e 0x9d400e8168953b 0x2306460862c82d3 0x14ca54fc2970279))) (q (q (w 0x1bfc2264aa18a9e 0x56c2a14aa38e3a 0x176a553c56b154b 0x188a554c5f50456) (w 0xcf2555c5ad0e9e 0x1504556c5430042 0x2ac619c854a955f 0x22ee2a088bb0a95)) (q (w 0xc5449183791535 0xdec26c84b09567 0x2ade05f84a6956b 0xc3255cc02906e9) (w 0xdec25846d78dae 0x2af627d862c9577 0x17ea55fc51b0bb1 0x2b062ec85df04b2)))) (q (q (q (w 0x17c2561c7690c0d 0x5cc2b0475f8ebe 0x18b20b9c5330a72 0x27d4186477f8efe) (w 0x1c3e390870e93eb 0xfba53bca770c59 0x11f419f4ac58626 0x2a26544850c958f)) (q (w 0xaba564c37f0b09 0x22b42874a7794ee 0x1292456c4c1157a 0x29342524abd815e) (w 0x135c45b4a4d8c5a 0x2b3618f88709597 0x1162567c067000d 0x9f41854ad1866a))) (q (q (w 0x2b562208a2e95a7 0x2982478c4f511e1 0xb944744a6189f6 0x239e17388e691d3) (w 0x23d256bc2f501fd 0xbd452c48f585d6 0x297e2788a5e94b3 0x298a56cc4ef1501)) (q (w 0x13bc5354a6389ea 0x22b627a88ac94d7 0xa321c6430005 0x18ec00146458c8a) (w 0x18f631e80028c77 0x4d2001c63f0005 0x19ec09a463f8cf2 0x19ee33e81348cf3)))))) (q (q (q (q (q (w 0xc3209ac6810269 0x1b54186467d8da2 0x1a063c5862c861b 0x199a316c7870c59) (w 0x1c8432f46678eee 0x19a639086688cbf 0x1c92330c6cd0cc1 0x1dbc36d46cd8ede)) (q (w 0x1a163b786848da3 0x18ea344c76f0d11 0x1dc433c463b8ee2 0x19f63b8867c8cf3) (w 0x1ce236ac7630e4d 0x1d8c31e46db8ec6 0x19ee3b1867a8c7b 0xa37ac74b0de9))) (q (q (w 0x1d2c18640038e96 0x1b7e38b86de861b 0x190a38ac7170e29 0x1c5c36b46438e2e) (w 0x199635f86648daf 0x1a92347c6bf0d1d 0x1afc35946a58d7e 0x191635f86448d67)) (q (w 0x261235fc4ff15ad 0x13fc45542ef85de 0x119c22f86d68e2f 0x1c96130813c8e43) (w 0x1c9e3c286ff08a1 0x1a39cc5f50279 0x9bc479474b8042 0x189417e860884df)))) (q (q (q (w 0x25cc49e87650b5e 0x1d8e3168a7b114a 0x24523b7c1c90279 0x155c48a47718696) (w 0x5c05047778aaa 0x1e2e03689b48f0f 0x16c2455c8a50d81 0x190c35148f39182)) (q (w 0x2b5e1028134930b 0x1afa56dc3771535 0x10dc3aa4add8166 0x176c21c85de8eab) (w 0x2b861c183c695bf 0x1b3a571c2d90c8d 0x29ea572c3210632 0xfcc55f4ae7929e))) (q (q (w 0x2ba6034841a957f 0x1caa575c06f0835 0x22ac1854aed8c8a 0xc2c445860c95df) (w 0x2bce32286f895e3 0x245257ac3f30bb9 0x16443ba4af7832a 0x23ce2c888f28eeb)) (q (w 0x12c257cc3f30969 0x19cc07f4afb872e 0x1b2c1834afd9142 0x2c063b9862695ff) (w 0x2c0e2c883690ca5 0x188a582c8ab060d 0x24f425185cb0aea 0x2c1e2e386268aeb))))) (q (q (q (q (w 0x1612584c1c70b45 0xc645294b0b950e 0x1cea587c321161b 0x1b5c3a44b118dae) (w 0x2c4e0df87498b36 0x19e458ac7370ab9 0x2c660438006962f 0x12bc58dca93000d)) (q (w 0x19e434e8206963b 0x16642cb8914840f 0x230646085ac8d3b 0xca258fc5910b59) (w 0x12da590c6450dc2 0xdf45854b23815e 0x2c9605786be9617 0x293a202c9f50809))) (q (q (w 0xf436749f586d2 0x2c9e47f850a949f 0xc1a594c3db0efd 0x16443114b2b8246) (w 0xc5c1f98458965b 0x21c64388b2f8946 0x1502598c7470b35 0x2c52599c3310aca)) (q (w 0xcc42a04b158cfa 0x2cde2928b32966b 0x2b0259cc2d90269 0x14942c24b3b8a4a) (w 0xe3c1c583b6967b 0x2d060348006967f 0x17342e5805d0805 0x16741bd85848807)))) (q (q (q (w 0xeec55c83b69687 0xe541c585789573 0x2d1e323873c968b 0x14325a4c33108b1) (w 0x2d363138b4b91f2 0xc1c5a7c9010a19 0x2d4e3aa8ac096a3 0x53a5aac5e31659)) (q (w 0xd642a14b578d0e 0x190c5ab43598a96 0x2a8e551850c96af 0x149459e83991591) (w 0xb0c4eb82be96b3 0x1aae35580fe93af 0x1a5adc6c10615 0x2d7e0448b5d80fe))) (q (q (w 0x2d8625b806d0839 0xc4c26c837b156a 0x1774057892a96c7 0xa2c4744b65896a) (w 0x22ac47e4b67840a 0xc7c2254b69859a 0x2db6301862696d7 0x10743c5c06f0f15)) (q (w 0xa2c102830496df 0x189c2f785ed0d3a 0x165c2d64b718c52 0xd8c25b4b7387aa) (w 0x2dde1c084b696eb 0x2de652b841d00da 0x1d825bdc23504e9 0x5c5a04b7d8c8e)))))))) (q (q (q (q (q (q (q (w 0x137c26e831496ff 0x16341d28b089703 0x1a2c0cf4b098b0a 0x19fa0cfc1b30cf6) (w 0x2282345cab90dc6 0x2c442af464f8c9e 0x2c4647c86288dc7 0x150c2a0802102cd)) (q (w 0x2e161ff84509707 0xc525c3c59d0b09 0x1502244c48908fe 0x15a459a4b898ad2) (w 0x132422e850a966b 0x15041ab8aae9717 0x10f41cf8872955f 0x2d865b084b090e7))) (q (q (w 0x12d25c6c2cd060d 0xb3447e4b8f819a 0x2e4e06b80069723 0x1b9a5cac5a90c51) (w 0xdc01e8b978c8a 0xc7c5c283bb1572 0x18fc344819c9573 0x1e143ad85ca9733)) (q (w 0x2e762a685409737 0x1c224c6c98d000d 0x8cc0034b9f92f6 0x2e8e1668a349743) (w 0x2daa5d2c2270279 0x177a3c4c78907f6 0x164454b4b6b8832 0x242c4384a9787b6)))) (q (q (q (w 0xb1457f48718dd2 0xe941cd84b095ff 0x2ea61cf8314974f 0x2c7a5d5c2350579) (w 0x8bc2ee4b1f87b6 0x2e5c1ba4bad8bea 0x176457585da86eb 0x2e5e11a816895d7)) (q (w 0x2d8259ac5251669 0x2ebe5858b090626 0x22da5d8c3350a81 0xddc5b04bb3886a) (w 0x2ede1bc8314976b 0x22da45ec3371179 0x113221cc4410872 0xc4c5da4bb988ca))) (q (q (w 0x178413b861a9777 0x2ebe1be8bae977b 0x12da5dfc25f0579 0xfec2264bc19702) (w 0x2ece21e8bb29787 0x2e1a5e2c32d078d 0x1b458e4b8786f2 0x2c761be88b7096e)) (q (w 0xc9a3b4c7690a19 0x14d433e80130dba 0x1b7633e86dc8027 0x2f1e10182050c8d) (w 0x2f262ab81450a69 0x1d7a5e5c2430445 0xe6450a475f8dae 0x2f362a68548942b))))) (q (q (q (q (w 0x1d7a5becb7d0be1 0x17625e7c2510856 0x2f4e2058bd18be6 0x2f3e3148bcf0c45) (w 0x2f5620c80d70971 0x24624ecc3e713b1 0xc4c2494bd78706 0x163c2e04493861e)) (q (w 0x2f6e11c82c297b3 0x882510c3991441 0x195c0214bdd8d42 0x84c2e84bdf8c7a) (w 0x2f8e10985da97c3 0x12d25f2c339079d 0x8744f34be7881e 0x2fae0b28ab097d3))) (q (q (w 0x15225f6c419171d 0x2fc60b28bef8672 0x22ea5f9c06915a1 0x14425fac54106be) (w 0x1c043ae4ac39586 0x2e261968b888ebb 0xc2a5fbc3a10629 0x1b04288860d0b56)) (q (w 0x1e1445288ff1112 0xcbc1e645ab9142 0x3d40e6803097f3 0x178c4924bfb81e6) (w 0x2ffe195845897fb 0x300611086a50db1 0x1a72601c6510561 0xc2602c5ef0bda)))) (q (q (q (w 0x149445d439d873a 0x2a6654c85fa980f 0x149a604c01d1681 0x302e0d481f302c6) (w 0x303631f86890341 0x92a5d1c4c11745 0x5d40dd8393085a 0x782072c0e701ca)) (q (w 0x1a425c40e7831e 0x92e2688a888377 0xe4e16d84d11469 0xb0a216c28d1029) (w 0x14942c64a358352 0x15642ad869c9513 0x11d41468b50981f 0x304616f89cc96a3))) (q (q (w 0x304e05b80bb0c89 0x305614382d5060d 0xb54183824d0c4d 0x7e40fe863e982f) (w 0x1ad635a8b909833 0x306e05c80bd0c85 0x307627184e10629 0x307e1638285060d)) (q (w 0x30860fc81fd0269 0x308e15f82550585 0x309627182db0f91 0x17625cec51b1739) (w 0x1af2613c43f086a 0x6a415f4c29859a 0x30b62928c269857 0x7d2617c4350835)))))) (q (q (q (q (q (w 0x10f45094c318042 0x12dc03684b09427 0x30d60ab85429867 0x30de0638129021d) (w 0x2ba261cc04b0799 0xe6c1bf4ae9886a 0x30f62c68c3b8b0e 0xaf2396c72d0a69)) (q (w 0x32c07a4c3f8472 0x310e17588a09883 0x2bc2620c0751881 0x5aa578c2010a9e) (w 0x14945434c458306 0x17d42ed4a87967a 0x17fc3114c47845e 0x2afe55f87089893))) (q (q (w 0xaea625c15703dd 0x402626c2bf00d6 0xc52627c0b309f6 0x12343dd4c51865a) (w 0x152a629c27d1282 0xb6c3e34c55827e 0x31661f583c698af 0x1b9262dc5e10c35)) (q (w 0x302422c46e58cf6 0x153409f89c898bb 0x7824e4c5410a96 0x9f43dd4c5f8d36) (w 0x18ac13e89e698c3 0x318e12a82e293cf 0xb2c4f34c658392 0x28f613e8a3c98cf)))) (q (q (q (w 0x2ea2494c9290615 0x2ea625c84b7086e 0x177c2ec82590475 0x28ac4c483cc98d3) (w 0x31ae2ca86249313 0x177a636c4130bbd 0x96620985d904b2 0x104c12c823b0bbd)) (q (w 0x28f63158a3c84b3 0x24a2637c3551751 0x60c0b3492984fa 0x148a638c5410a96) (w 0x314c4064aed95da 0x163453e858498a7 0x31ce4d087b694fb 0xf2a63ac3350a95))) (q (q (w 0xc52637c3cf18de 0xcd46384c778662 0x31ee047898e98f3 0x26064cb89a31301) (w 0x50e0a581431371 0x173a4cbc6890c7d 0x1a6c0ef4c7d937e 0x320610e826698ff)) (q (w 0x10631d86550081 0x77a31dc20115a5 0x73c2d146558d22 0x6400d854a8d23) (w 0x320e2f1860895a7 0x1e5a642c213138d 0x78c3c94c87859a 0x322e00f854a9913))))) (q (q (q (q (w 0x84c44880e70585 0x18ac31d8a3d0d82 0x87422340e78402 0x9d40498ace888f) (w 0x323621b841c947b 0x21424cdc5911335 0x2040034c8f8292 0x324e03485dc9923)) (q (w 0x150a4f7c32f13dd 0xb3c15645638ac6 0x260a167c2ed042a 0x281c4c04c95808e) (w 0x319e10e8c66940f 0x173264bc5e11249 0xe6c2c64c998a3a 0xfc3c84c9b8b0e))) (q (q (w 0xeea64fc799193b 0x1a5c0f24ca1863e 0x328e01f88a28d2f 0x1f4a647cc8f1019) (w 0x136425b4ca585b6 0x2c43ec4ca786f6 0x1432654c8230fe2 0x167c2c34cab89a2)) (q (w 0x32be1ed83b8995b 0x326c2c38691057d 0x27ce4f986808d23 0x190c3464cb1859a) (w 0x28e40f74cb3833a 0xbd43ca4a3983e2 0x68c09e4cb58f22 0x32e66268a38996f)))) (q (q (q (w 0x1b342914cbb8346 0x32fe1758790997b 0x23ae2ed8adf11d5 0x3306104875103e5) (w 0xcf23b4c7690c15 0x14942a54cc386b2 0x331e2928542998b 0x7ba664c25b0575)) (q (w 0x4f40bfc18502fe 0x333618b854a9997 0x272a667c4370835 0xafa668c1f5034a) (w 0x1e52669c1a30ea6 0x94c6644cd585ce 0x335e0af81f49993 0x1e4a66cc9471039))) (q (q (w 0x11d43d54cdb8346 0x11d43dc4cdd8fba 0x334409e4cdf909e 0xbb6176879499c3) (w 0x191c671c72b0a41 0x339e1b483b699cb 0x173a674c4c114d5 0x8f415e45cf8eae)) (q (w 0x13443e84ceb9356 0x178c4194ced8982 0x33c62f187a699df 0x2b02679c62b0ed1) (w 0x226c15e4cf5984e 0x6144d74cf7821e 0x33e628e880e935f 0x1e4267dc31f101d))))))) (q (q (q (q (q (q (w 0x251c0874cfd85ea 0x34061d3803099ff 0x30f2681c751021d 0x744634c3d8352) (w 0x341e0d4858c9a0b 0x7ca57ac5e115e9 0xb9c4054d09803a 0x3436034887c9a17)) (q (w 0x343e187831109d5 0x1fba4bacced12e9 0x2a3c04d4ced8b22 0x344e0b181f29a23) (w 0x5c6844d1595a6 0x345e104813c9a13 0x72c65d4d198416 0x6946564cbb839e))) (q (q (w 0x9241c787709a37 0x188c2d681b902ea 0x143a3b8c5af0c4a 0x6bc0bf4d1d87b6) (w 0x153c2d7417f826e 0x2a42690c2011a3f 0x348e281898105ce 0x12d2692c369094d)) (q (w 0x16444604d27819e 0x140c4c08ba29183 0x34a60cc857a9747 0x223a695c4c10fd1) (w 0x150a696c35f06ae 0x15c45c14d2f8ad6 0x34ce09b81a51a63 0x34d619e80050835)))) (q (q (q (w 0xc5234cc69903c5 0xf2a2cec59d0aca 0x9f45774d3786fa 0x22cc3164d398246) (w 0x1fec3ff48b38a3a 0x209423487b28ff7 0x205423487b08fff 0x118c23487ba9a77)) (q (w 0x1f1423288589a7b 0x11d43db4d3d9a7a 0xc4456247b79072 0x34f43db8842958b) (w 0x1ed423288268f6f 0x35063a685ac9a7f 0x1efa6a1c091000d 0xdca6a2c85308ca))) (q (q (w 0x19c11f43738dca 0x118c3f3423f84ea 0x35261f68c9e9a8f 0xfec5e1875d0ba1) (w 0x61c0c181f28ebb 0xc3c1c188769a97 0x353e56782bc9a9b 0x354625d84b512e9)) (q (w 0x1e42371c3190dc5 0xf6c4034d5391be 0x1dc0564d559026 0x356601f88069aaf) (w 0x356e36c80350c89 0x2ba2509c4831425 0x34c0dd4ae988a6 0x2ade27d8ab68377))))) (q (q (q (q (w 0x1132620c2dd1881 0x13dc5e14d5d89fe 0x1bce27c86f29787 0x23625c5c4f11715) (w 0x13fc5c248d989f6 0x307e1728c1e970b 0x310a6afc4ff0205 0x13e43c44c4389ea)) (q (w 0x18ee173863a8f13 0xe4a633c11d18cd 0x34c68643938242 0x1b8e18f86e29ac3) (w 0x2a5a56dc30f15b5 0xba44e04a9789e6 0x2da61728b689383 0x32c2494c2e71251))) (q (q (w 0xb9c69c42e585ca 0x2bc61748af09963 0x2ae2393c5010e4d 0x140514ab98a02) (w 0x13c45dc409f813e 0x236617888d88147 0x32ba5dcc2f51abd 0x13cc68e4caf89e6)) (q (w 0x2ca62798b289a3b 0x2d424fac4f913e9 0x12c4c44b518246 0x34e6165895e9313) (w 0x280a256c4ad0705 0xb6c4c94a0395be 0x359625d84b49ac7 0x2ab644785251559)))) (q (q (q (w 0x14d26b3cd4b0279 0xdf46374d698a3a 0x35b618f85369ad7 0x15ea54fc293153d) (w 0x35341a04d6f8b22 0x35360f887928683 0x35c62a183590ae1 0x161a176c9c305d9)) (q (w 0x2d1c2af4d738356 0x28f40af8006968f 0xbc41768790947b 0xbc602489c485db) (w 0x35d62c38c9b0b45 0x35de42f854f10d9 0x35e642d854f10cd 0x2102661ccc30a95))) (q (q (w 0xda42bf4d7b8bc6 0x36e03280da9afb 0x1e5a597cb2f076d 0x19415e4d7f85da) (w 0x360e17b87909b03 0x287a6c2c23511d5 0x178c4344d8789c6 0x1fa417a880a9b13)) (q (w 0x36362f188149b17 0x1822404cd3b1011 0x1245f24d3b8a9e 0x16444a4881097cb) (w 0x104c2ec4d8f8b1e 0x364e2098a8e9b23 0x283a6cac0cf096d 0x2e923a7c9ff0e9e)))))) (q (q (q (q (q (w 0x365e16182bf05be 0x1b626ccc01d16f5 0x5c4ed4d9b978e 0x367e68480069b3b) (w 0x3686293833b0a91 0xaea6d1c15b0279 0x26fc2e64da58466 0x35d40e585869b4f)) (q (w 0x36a61b184b88397 0x35926d5c16104e9 0x1e0c35e4dad87e6 0x129457a86269b5f) (w 0x2294387877315eb 0x23e435e4db19142 0x35c51c48f98a1a 0x36d618f87e49b67))) (q (q (w 0x2a6a6dbc31f089d 0x22945804db986fa 0x303c23386069603 0x8741344dbb8d3a) (w 0x332e6648cca9b7b 0x26025dfcbbf14d9 0x1bbc1de4dbf8c66 0x2fcc0034dc19142)) (q (w 0x116425583c697e7 0x111404a8c729b87 0x31360d18c4c98e7 0x37164168149100d) (w 0x1e8234ac6950a69 0x9d26e3c7950292 0xda442242298452 0x47c3c64dc99056)))) (q (q (q (w 0x32061768c80823f 0x372e05a80bf0f8d 0x15f26e6c0b30f95 0x4643cf4dcf8e82) (w 0x1a0e34181e09ba3 0x218263fcc7f0d01 0x1b3a6e9c8150292 0xd1402d8425071e)) (q (w 0xd541ad891c9bab 0x347401f889e86b7 0x375e176862c913f 0x348253bc2ed14ed) (w 0xc12326c2010c9a 0x160c523472d8e5a 0x35c5ea84190586 0x36143098a6c9a43))) (q (q (w 0x376e0d388cc9bb3 0x43a682c0171a09 0x8041844ddd802e 0x161c2dc81ca9bbf) (w 0x378e10d826c9bc3 0x168a649cacf1925 0x93409a43a98752 0xfc4154de582e2)) (q (w 0xc7c1b4885a9bcf 0x34a26f4c3bb0772 0x45c3f64deb8b22 0x9fc5774ded8f7a) (w 0x37be11a85dc95df 0x279613e89e50c75 0x18926f8c15503e5 0x132436b4df3837a))))) (q (q (q (q (w 0x37de1468b2a9beb 0x1d82571c2d515c5 0x8e45b54df9978e 0x37f601381a09bf7) (w 0x1b625cacb950c9d 0x17c26ffc4cd0992 0x2f8a6fcc24d1bf2 0x37f40f14be38bc2)) (q (w 0x30245bd4dfd83be 0x29d62388a749c03 0x8fa6fac4cd1be9 0x1ca42904e038b86) (w 0x178c2f78ce49c0b 0x2ac60b18ab099cb 0x5425a3c17b168d 0x5460ef81e1001e))) (q (q (w 0xaf2703c5671869 0x9d2704c0cb045a 0x6246cfcd9f00ce 0x23dc0b08d71030e) (w 0x150c6a58d709c17 0x3126624850a9c1b 0xaf2707c18f059d 0x18043124e119212)) (q (w 0x4a467b4e138b5e 0x23947084e15818e 0x182430f85ae9c2f 0x34de0198d369c33) (w 0x54631f868502a1 0x386e2a781490a69 0x15ea70ec41913d1 0x11c434e4e1f8e86)))) (q (q (q (w 0x7c6614e2188d6 0x272a712c54b1c47 0x57c0f94e278092 0x38a2715c0491c53) (w 0x2db44574e29802e 0x191c6ff88a50ee6 0x1c6460a830714ea 0x38b645286c1114a)) (q (w 0x1772717c37d1525 0x6f43a44e318832 0x38d605d86369c67 0x1494697c1571a5d) (w 0x2cc633d8b309c6f 0x38e62c88e1f1bad 0x2c12601cc030d01 0x14ca71dc4f50236))) (q (q (w 0x2b7c20d4e3d868e 0x253c57a4e3f8bbe 0xcc0f94af5927a 0x2b6e1f28ada9c83) (w 0x2ed2721cdf50269 0x7b25dac31309b2 0xf942474e45827e 0x366e1ee8d9a9c8f)) (q (w 0x2292622c0191889 0xbb44f64e4985da 0x14e41a4856093db 0x80447445398a6a) (w 0x2dc10d82b28ac3 0x5044dc4e4b85da 0x2ec168826d028e 0xb3c72582b3055a))))))))) (q (q (q (q (q (q (q (q (w 0xbb434086510d5e 0x38d605b8e348567 0x11c42854e4b8c7e 0x393e26086269c9b) (w 0x27ce176819913e5 0x4d428f85e70b99 0xd43214e518e52 0x6440ef4e538076)) (q (w 0x16bc1a6855e9cab 0x157e0dc81bf0b62 0x2bd272bce530269 0x304a72cc4c1017e) (w 0x14946614e5b807a 0x397e6fa8c209cbb 0xbb405f892b1cb1 0x19f438284789257))) (q (q (w 0xab402c8bca88f3 0x367a33ec2ed0562 0x14742e8470582c2 0x367e03e80069797) (w 0x2a9272cc4bb115d 0x1d042bf4aa58312 0x14e2730c51d14f6 0x39963238e638e7a)) (q (w 0x95612a825b04e9 0xe5412dc1bd1661 0x39a618d85329ccf 0x2362735c20116d1) (w 0x394c6104e6d807e 0x39c613f87c89cdf 0x892739c3fb138d 0x13044274985930a)))) (q (q (q (w 0x39de60d81349ceb 0xaf416181c305c5 0x18f433180c49cf3 0x1b5c1c886288cc7) (w 0x79273dc2791842 0x7ca468c10311a2 0x359c3c94e7d8092 0x31433286f89acf)) (q (w 0x198a062c05b080e 0x6a43c9466587fe 0x3a060f987929cff 0x7dc019813f03b6) (w 0x261602c89849d07 0x1e72689c0491a25 0x317c3404e858982 0x3a1e0f7879298bf))) (q (q (w 0x2772744c2db0f99 0x9e431f4e8b863e 0x3a3e66987929d1b 0x3a4601b803d0cc5) (w 0x7d2749c2db0f1d 0x118c3d44e958092 0x1e3a74cc50d1d2f 0x3a6674c8e9b89a2)) (q (w 0x3a763cc83db0f49 0x306a74fc56b0a91 0x8bc3d34ea18076 0x2c062608b009d47) (w 0x1ec26accd590fc1 0x1e32216c9cf085a 0x2b643ce4ea588ca 0x3aa601f81029d4f))))) (q (q (q (q (w 0x24da755c20112bd 0xec6ad49378292 0x3ab613f87a89ab7 0x1132757c15d06b1) (w 0x22bc57e8701093a 0x9fc3ca449d9142 0x2a72759c7a91d63 0x13a468e4a9d8402)) (q (w 0x4043c844e9953a 0x3ade16d87d89d6b 0x3ae63ec80b31095 0x132e26784cb0db1) (w 0x2bf2267c28b15c5 0x1a646504ebb817e 0x84c53b46998292 0x8fe0ad823e9d7b))) (q (q (w 0x300c33981d911b1 0x2fc16688a116d2 0x3b0605c86ce9d7f 0x2c4a761c673189d) (w 0x2c4e31186270722 0x402762c3470651 0x233c75b4ec79836 0x2b8c6ff4ec9860e)) (q (w 0x3b365dc87949d97 0x37a767c2db0fb9 0xb140e94ed1800a 0x3b4e05f879683a7) (w 0x1d7a4e9c9d310cd 0x8045774ed5869a 0x3afe1758ebe9daf 0x29da76cc51b1999)))) (q (q (q (w 0x84c5454edb843a 0x3b7e090878e9dbb 0x367a770cc9f03c1 0xf5c7264ee3810e) (w 0x35b60a48d6c9c9b 0x3b9613f84630c19 0x3b9e41785911061 0x20d2738ce710fb9)) (q (w 0x34e2774c80704fe 0x13044244d398242 0x30406186429dd7 0x5760ae854a9ddb) (w 0x12a21fbc3f70d9d 0x35a2777c0bd06de 0x2ee43c84ef18292 0x1e3a77ac7951de7))) (q (q (w 0x19d475a4ef7822a 0x1fd405882ee9d6b 0x1e4277cc8250fba 0x6644314ef79dee) (w 0x24f43134efb9046 0x205c01f87e29dfb 0x45608a8a649dff 0x232e0c7858f1195)) (q (w 0x1f023bac7750fad 0x48c3d64f018246 0x119424e4f038236 0x3c1618f885c893b) (w 0x3c1e3da84751069 0x1e3a441c8830a19 0x13443e6411f823e 0x3c2e26887d89e13)))))) (q (q (q (q (q (w 0x143c78383db1101 0x1ef2440c5030a1a 0x33c46794f0d88ca 0x3c3e773862899e7) (w 0x210e4218d7b0c4d 0x3c407b844300f1 0x1b7636e83288887 0x220a788c3db1161)) (q (w 0x3b4c3ce4f139d0a 0x3c5e18984969e2b 0x21a277ccef910cd 0x22e41e64f199496) (w 0x2fd46048ad09e37 0x8fa78ecd71066a 0x3c64435423f8272 0x267e452899e9e33))) (q (q (w 0xcd445f4f1f8a9e 0x229430e8d409e43 0xf6c2a788b51652 0x376c2938d849a83) (w 0x3c96045879a9e47 0x29965328a610fa1 0x150a793c5911505 0x782794c15b030e)) (q (w 0x134466e48ef91de 0x1f04232883e99bb 0x3cb64ff884a9e57 0x3cbe1e883cd1d39) (w 0x2062798cd451079 0x1f3a799c7b308ca 0x12b23e7c7ab08ca 0x7441d444ad8732)))) (q (q (q (w 0xea60428c7283a3 0xaba639c2dd1c11 0xbb415842af85da 0xab617682ac8563) (w 0x328246ec2ed11b9 0x13e46734ca189fa 0x45627a811499cf 0x3602704c4fb1ddd)) (q (w 0x89c5df4d8180ce 0x29d62798a74977f 0x324a690c2391a41 0xbb45d14c93800a) (w 0x24de17989369747 0x1aaa76bc2f31dad 0xbcc4f244f589ea 0x279627b8de88d57))) (q (q (w 0x227a577c2e715dd 0x4cc2af489f89e6 0x157e2808ca28267 0x3702601c2ed1805) (w 0x13c474c4ca389f2 0x2d961768b6489e3 0x1762495c4ef1255 0xbd41354dc18a4a)) (q (w 0x36f61768dbc9bd3 0x3932467c2e9119d 0xbd413444f389e6 0x13e627c8d2485eb) (w 0x193227bc4f70eb9 0xbdc44f464d85d2 0x227e1758e3a8ebb 0x92a277c4ef1601))))) (q (q (q (q (w 0xbdc2af424b8242 0x1a6617986988abf 0x2dda27ec4fd1b6d 0x21f420e84370626) (w 0x1dfe74e877e9603 0x15d25bbc59110a5 0x1e322bac94f137e 0x36d43f64d2588d2)) (q (w 0x349669287a89b6b 0x260a6dbc0b10f2d 0x1ffc40c4e3b802e 0x3a66263878e9c9b) (w 0x2f0c777c31f108d 0x73c6ba4f35889e 0x20f423487be9e6f 0x3cee0b08d709e73))) (q (q (w 0x206640c84631039 0x35da001c00317b9 0x1ef25eec99f1496 0x1e4a6bbc83b08d2) (w 0x1c143c94f3d9e76 0x3bde77b879e9e7f 0x1a5eecbdd1e31 0x1a743b84f19803a)) (q (w 0x31d40c18f1c8ee3 0x104c2584f1d9762 0xb4c05882ae9e83 0x2d265a483149e87) (w 0x21ac41f846310a9 0x206640c88249e8b 0x272a7a3c08b0f19 0x2b3c13a4f49827e)))) (q (q (q (w 0x2bc61468af09e97 0xa3417c86bd0f85 0x3d3609187b285f3 0x208c3e082cd1bed) (w 0x3d461be8c329e9f 0x3d4e2608b4b1c9d 0x3d561be8b091865 0x1eda7abc5030c69)) (q (w 0x3d6604b85030106 0x27027adc0c719ed 0xb0c15e818f058a 0x195632a83089ebb) (w 0x12dc1f984bb1545 0xdf453e4aa38972 0x3d8611982c29ebf 0x46c3f24f638352))) (q (q (w 0x3d9e08d87ec9ecb 0x2da416684c11729 0x2e5617688a50ee6 0x20ca5b5c23716d5) (w 0xe446004f69863e 0x15d454185cd0802 0x29ec4218d7b05aa 0x22943b987850eb6)) (q (w 0x22c3d545759082 0x300631c87de9087 0x130428e85750c9d 0x11c441d8841107a) (w 0x98c56c846308d6 0x2f2e1fd8bca8aeb 0x350c2bac2a30ae9 0x2c4c3274f6b9802))))))) (q (q (q (q (q (q (w 0x11ac2388d7b0982 0x22943b98ad908c6 0x3d5c2d28f6b0ae6 0x33ca600cd431802) (w 0x143438d893d05f2 0xbac3c880831d0a 0xbe617587911eb2 0x1a679cf59197d)) (q (w 0xbe42ba4f599ec6 0xbe66a18c011eb2 0x1e6c2f084631ea5 0xb146a180071926) (w 0x1e7417c8235057a 0x113c7b4885e85f3 0xbb456c45759786 0x2a061768a8090bf))) (q (q (w 0x25c0458ebb0f59 0x2a0423184750f36 0xbe617c879705da 0x2892540cd430f35) (w 0x54c0f74c01851a 0xbe43ce4f538416 0xbac4e1879085f3 0x38b67168cee9ec7)) (q (w 0x181c312854d17b1 0x15f41198a0097b3 0x178c30e8865000e 0x1dcc3a081f717b2) (w 0x29ec4af83d10eca 0xd8c45788b1114a 0x26341628f57096e 0x28067b18e5905f2)))) (q (q (q (w 0x2d3425d8b410969 0x20044c685e3058a 0x1a425a480185d2 0x2f641be8e2c969b) (w 0x7dc0fc81fd096e 0x12ec1e887650ee6 0x22bc45888a512be 0x20044c682c50f26)) (q (w 0xbe47ab8a011eb2 0x1f7c04b87fa9003 0x257a3fdc50305d2 0x305416286271cbe) (w 0x11c4231898d1af6 0x350c45287730d82 0x1fee40087fb0f26 0x147425d8af91735))) (q (q (w 0x21046bd883d1b5e 0xb146798d431076 0x200423182f9131a 0x20047ac87fa9003) (w 0x20062318a808ff7 0x2b8c3238df312bd 0xa2c303834d1bfe 0x292c3b28773050e)) (q (w 0x178c45288af1162 0x20043fd8d7f0f4e 0x12d420c80068ff7 0x22ba17cc2f90ff6) (w 0xbe617c84bb1002 0xbe617c8639197d 0xbe23fdc9d9078d 0x1b42ef42f993b6))))) (q (q (q (q (w 0x48c3c6406b80d6 0x1f92400c08300db 0x354a420c7ef09f2 0xbe617c85031002) (w 0x1ea2400c75509c9 0xffc1fb4a0185f2 0x1adc166892a87ef 0x1e4427f879a95f3)) (q (w 0x2f66318898089ff 0x14a2679c09309fd 0xdf44ef8a7d0672 0x35fe6c28d989af7) (w 0x389a6c2ca1f1301 0x14043cc4df382be 0x45c3da45018f22 0x33ce04c8cf29c5b))) (q (q (w 0x13ee3c884fb0f39 0x13fc0468cf3000d 0x397e0fa87929cb3 0x33ce72c8cf31a85) (w 0x177a72ccae91581 0x19327b1c237082e 0x289c258464d8b22 0x18227b4c409144f)) (q (w 0x34c5f34f6b99e2 0x281650280069edb 0x27a27b7c20103c5 0x8042d74f71882a) (w 0x3dd620489229ee7 0x2fa211fcaa5047d 0x26443124aa58c56 0xfcc2e749918c56)))) (q (q (q (w 0x287c3058ab50eca 0x2a922e7c98108b6 0xb342e785190222 0x9fc2f18981043a) (w 0x295e57d8a568b9f 0x2862552c377143d 0x2bee0038a19882a 0x2bea5f4c9db0969)) (q (w 0x2bee27f8501117a 0x2bec1f28d85144d 0x2bec7ba85011302 0x13ec27f85011302) (w 0x2bee6de8796944f 0x13642898a111b85 0x1404508c98109ae 0x246c4c04d85944e))) (q (q (w 0x361451385011b87 0x123c3c644ff89fe 0x13ee27f84fa8a03 0x1d545608a211611) (w 0x362475b892489ff 0x13ec09481110c56 0x5244734a279302 0x361606a8cf691cf)) (q (w 0x18ac6c4ccf11249 0x3ddc08e878c9eef 0x269a7bcc78f05b6 0x3dee51684fb1ac2) (w 0x16241d581c5005d 0x329c0648f788757 0x2ad420984fb1302 0x287c4c0848708b6)))))) (q (q (q (q (q (w 0x26046798487085a 0x1f7408e86c69ef3 0x354064886d104a 0x2ad46538413015e) (w 0x1e547bc8a1d0f8a 0x121c27d8cf3085a 0x28b47bd898108fa 0x28766798eb08d8f)) (q (w 0x2ad608882db1eed 0x164428f840310c9 0x19fc4c886cd0dee 0x165c201c5ff0a9e) (w 0x1e947b585ff1322 0x1b0436287571112 0x11143158a5b05b6 0x2ad423784770932))) (q (q (w 0x178c4c8446f8222 0x1f0c23bc59105b6 0x44423787bf0f82 0x11be4c084fb0256) (w 0x104c083c1070969 0x18cc094878f08de 0x287427d89810a32 0x1ea44c08a230d8e)) (q (w 0x444678899088df 0xeae1bd83aa8def 0xc52083c10709f5 0xb6c37b858f0756) (w 0x41c2048129143a 0x11bc4c084fb0a32 0x3543e543ab8d8e 0x1f6c18a85cf194e)))) (q (q (q (w 0x4a467987950756 0x1464083840909f6 0x104c363846f1302 0x1b1c4c08519020e) (w 0x28b43d489811446 0x1c06e8ddc820f 0x41e0838a3281bb 0x1e3a1d5c4690f69)) (q (w 0x10b452d446f823a 0x260431581110256 0x21722e7c4fb19e6 0x13ea363c81311ce) (w 0x22f43edc007011e 0xf2a473c10710cb 0x12b627d810f095a 0x18ac6788d630f1d))) (q (q (w 0x12dc08483ca9ac7 0x3254003410989f6 0x31a27bbc5271d63 0x33cc2068a3701aa) (w 0x11c4e24f7989f6 0x3dee18a8f6d000e 0xc5246bc41911ad 0x36e456d85271ef2)) (q (w 0x260451188d71d62 0x41c473879b13f2 0x2ed47bd4db989f6 0x260427d8a231b72) (w 0x239c3cd89f9020e 0x1f6c04a84fa820f 0x27e4432879a8fb7 0x358c3d44865945a))))) (q (q (q (q (w 0x28b63ed8a3291cf 0xcac27d810b0799 0x1462085c107145a 0x2604241810b1422) (w 0x42e5168865020e 0x260427d81291d25 0x284616d89fe8907 0x120c4f38be31249)) (q (w 0x1e6c088862b08d2 0x1eba5f1ccf30f2a 0x1ef4326832f1872 0x2f8c3df87c1000e) (w 0x4ac21681110216 0x4241be8f7719e6 0x219428a88d71d62 0x28b44c08633020e))) (q (q (w 0x31c2326c7a909f6 0x33cc1968c951872 0x1ebe516810709f6 0x18ac23484831b11) (w 0xb6c4c844838222 0x1f0423b87aa9323 0x44424187bf0f86 0x260427d812b0252)) (q (w 0x14745cf86c088ef 0x2184433886b0b9e 0x1ebc23b886d0fba 0xd8c1be864d0a56) (w 0x18cc3cd85150212 0x4a40858a2d10ca 0x260427d812b085a 0x1784649410999e6)))) (q (q (q (w 0x22243cd8a2508ef 0x1e34237830b0d8a 0x42c679862b085a 0x12d431989fd09b6) (w 0x1ebc7bb80d30832 0x219461c89811476 0x28b427d8107065a 0x193603d84fa8907)) (q (w 0x219c43582db1335 0x18cc32684830fba 0x106425a84bb09b6 0x146c1b18f7701a6) (w 0xcb43d78a3b078e 0x28b408384fb1302 0x1064050448390ca 0x149c2568ac1008e))) (q (q (w 0x41c18884fb19e6 0x2194084810b145a 0x6ec58d410b8906 0x219427d810b06fa) (w 0x263c45f410b945a 0x260428c88d706ae 0x28b4083831109f6 0x42e08588650212)) (q (w 0x13ec0ddc98f0959 0x2c6a241c109145a 0x193428c848306fa 0xc3c4c0810b091e) (w 0x21940848a2d020e 0x42c2378d628217 0x21944c084db0976 0x12c07388028907)))))))) (q (q (q (q (q (q (q (w 0x209406a810f0066 0x21ac3ee8c67023a 0x10b4241881510da 0x42451684fb19e6) (w 0x260426d810b1b7e 0x2812073c78d10ca 0x14641ab88bf008e 0xc4427d898101ce)) (q (w 0x4245168865020e 0x14a458581ba81cf 0x123c32685191d62 0x4246df810b01ce) (w 0x41c1878865145a 0x26e2073c4fb1302 0x31dc48e4107829a 0x42e2c8857c8213))) (q (q (w 0x1f2c4108a111045 0x120e50888128377 0x2642073cbd901cd 0x11bc47344ad823a) (w 0x1f6c3cd464d885a 0x288c52b47af93f2 0x39c4c0835b0826 0x36fc3d2435b8f5e)) (q (w 0x165c26984028f87 0x2ad437b86bd0ab2 0x4443d784991ed6 0x13ec094878f05b6) (w 0x1d5c3d387a91302 0x2224361893d0d82 0x10b43c785cf0d8a 0x13ec095812919e6)))) (q (q (q (w 0x100e3e184451302 0x1d9c49e8c870c49 0x1ea42c885e30c16 0x1e32269ccf3085a) (w 0x12ec26d80850c9a 0x1ebc27d8cf31302 0x3243c745cf86b6 0x1e3400384ad1bba)) (q (w 0x21427d85910bc6 0x28743d787a309f6 0x295c20a87a70f52 0x100c3d780e70b9e) (w 0x39a1adc7c306b6 0x287c7b444039b86 0x26041f483e5062a 0x1ebc1ad840301ce))) (q (q (w 0x28cc1adc9810c62 0x1ebc26b89170807 0x12b6073839f1302 0x84c20685e10bb9) (w 0xb6c4f38a27124a 0x1f643e089cf08d2 0x18ac08881290256 0xd6c41f87af09f6)) (q (w 0xc54679881310d6 0x26041f283e907da 0x3a522e7c40301ce 0x63c0cc8793003a) (w 0x15fc28d8f788c57 0x18ac15886b90e86 0x32441187d905a6 0x12d41b180af01aa))))) (q (q (q (q (w 0x1c431840d0962 0xf941f483151eda 0xfb427d87af095a 0x193607389810806) (w 0x26041f6827f1025 0x208a35cccf301ce 0x21a435c8447135a 0x3db400380470c9a)) (q (w 0x12b43d784fb0b9e 0x204c435835b107e 0xfa41f6831519e6 0x2604073840307ca) (w 0x134c22388208b9f 0xd6c3cd85cf0f4e 0x18ac4e8464d84fe 0x1e342378797000e))) (q (q (w 0x103425a80af0192 0xf9418a84fb1eda 0x1e8c073898107d2 0x12b43d7840304fe) (w 0x3242315ccf30f2a 0x13ec07389231eda 0x1ebc31586b99302 0x18ae3d48403095a)) (q (w 0x10b43ff84470f4d 0x33cc1ad879b0c9a 0x20242698810888f 0xd6c67984470f4e) (w 0x1eba1adc62b0b9e 0xd6c20184ad0d72 0x281c087435b8f52 0x35425b83c1077e)))) (q (q (q (w 0x12b43d784fb06b6 0x260431880e70806 0x1e6031807886b7 0x2a1c559840d1595) (w 0x1f6c3cd89f906fa 0xfa41f683e506b6 0x100e0738981145a 0x1c023833913bd)) (q (w 0x2c2c2948a231866 0x13ec20187af06fa 0xfa41f683e506b6 0x39e0738981145a) (w 0x1e321adc3a10b09 0x39c45243a188de 0x111e79688488807 0x39c49e894f094a))) (q (q (w 0x12b6089878e88df 0x1fa43f289f50fdd 0x39c05f84a489a7 0x1eec6e887ea89f7) (w 0xfc49b45cf9e06 0x19367b2882a8c57 0x27fa35cc11b10a5 0x1fac1668ab71226)) (q (w 0x215442288531b92 0x1b161768b8c8d7b 0x1fba37bc11b0fd1 0x242c27c47578d72) (w 0x1ebe05784f88ecf 0x2b9a3e1c8ab0d89 0x4743e847db81ce 0x44c3e8411d8f72)))))) (q (q (q (q (q (w 0xaa44ff47ff8fd2 0x1c3c3b9857d09f2 0x375c45088a50e86 0x200e073859105da) (w 0x2df241fc1230f7d 0x18a40ba84270b2a 0xb3460b86c51c9e 0xda42518ba305da)) (q (w 0x1c6448587230d96 0x39c286871b127a 0x21961668446884f 0x1dea436c2ed115d) (w 0x21941ed877b964e 0x21b2455c0e71096 0x1dec4ff486d81ce 0xb3408d87f107b6))) (q (q (w 0x140c436875701ce 0x21b610487928ef7 0x39c1768ebd1b61 0xe943aa84ea91af) (w 0x2da2473cb590a4a 0xc44272491381ce 0x10b43e14917861e 0x21404b80e705da)) (q (w 0x1b43cf47c38c5e 0x1f0c4c0c08500db 0xb3446b47c38c66 0x13e24cdc0bf1323) (w 0x24f45b6470b8e16 0x39c53d88af113e 0x39c0a48696935b 0x13cc2c984048d2f)))) (q (q (q (w 0x279e37b884493a3 0x2d6429283a51001 0xf5c60b875e9003 0x1b2c49e842b07a6) (w 0x29ec2778ad90c9e 0x235a4fcc0e70d02 0xb343c88a05817e 0x17b44e88628940f)) (q (w 0x13bc49e88ff0182 0x29ec45084d311ae 0x39c3f782ed0b86 0x281e25d8a0693a3) (w 0x2fc27d86bb0561 0x14cc30088e88d77 0x294c3a48323037a 0x3042f6862909e6))) (q (q (w 0x1b2c49e88ff0e5e 0x1e1446b84ef14a2 0x1fb43408a7b1142 0x1aec3f587e50fea) (w 0x180607382ed059a 0x26b235dc7c3140d 0x1fa437b884f059a 0x12ec31786bb108a)) (q (w 0x1aee3e1863305da 0x3c3a37bc51b16a5 0xda440147c3859a 0x24f43e187a50f46) (w 0x12ec35d82ed14f6 0x39c581480381ce 0x30741a18b70940f 0x200c3c18864943b))))) (q (q (q (q (w 0x39c35d82ed0976 0x1ba418b8ce690cb 0x27fc1f9877308b2 0x235a513c3db140e) (w 0x230205ac2d3016a 0xf6c5948f270bfe 0x28743e642d381ce 0x29ec05a86cb127a)) (q (w 0xb3417684bb0d02 0x2876418883501ce 0x1d241c68391165d 0x204c13f88e9037a) (w 0x2fc2f687f1012e 0x235c31486270686 0x15cc3ec82cd183a 0x12ec05a8865143a))) (q (q (w 0x24f44a786810d96 0x1aec45086ef14f6 0x1f223a4c0e705da 0xc6c04b8537020e) (w 0x3046e585990bde 0x189c5b8854f0186 0x2d9c3ea88d70c52 0x219450e88e7059a)) (q (w 0x1a0436584bb016a 0x1e143978a7b127a 0x39c3a482ed0d76 0x30741a1869c820f) (w 0x189c2f785ed16ce 0x1a0436584bb0c52 0x39c1768a7b127a 0x1ea40838749059a)))) (q (q (q (w 0x1fc40428f4e820f 0x1d2615182ed10aa 0x214450ec4f31809 0x20340a68964945b) (w 0x4d4279831b1dda 0x128c1b98a2d180a 0x30c04b833f07e6 0x39c2cb85990bde)) (q (w 0x1f9450e87ea8187 0x1d245b380bf0186 0x235c3148627017e 0x24f44a786810d96) (w 0x1cbc45088ff14f6 0xb3407382ed0f0a 0x1fd404287c48187 0x29ec5ca8af90246))) (q (q (w 0x347218dc0e705da 0xc6c43543738e36 0x245c40080c310b2 0x15cc35d84bb020e) (w 0x51413540c390ca 0x30c3ce41078502 0x239c60e88008187 0x5160618803166a)) (q (w 0x1b12140c99b0fc9 0x44409389f918c2 0x39c17686810d96 0x1d266ee80068637) (w 0x1e543a4831b0f31 0x129405780970bfa 0x29ec4a7833f07e6 0x23c16680e705da))))))) (q (q (q (q (q (q (w 0x245c27385c30976 0xc6e06181450c62 0x91c3af83511cd1 0x162428d818f055a) (w 0x2ca4277842b0b0a 0xd8c1b283a5059a 0x13943f687f10fd6 0xfcc21b84fb0946)) (q (w 0x39c2fe82ed0976 0x245c18d8281067e 0x253c39788030c62 0x1a0453d87850ca2) (w 0xbb42e184bb028a 0x30e07380c30d76 0x15e458f83171739 0x1ba44bd897319ce))) (q (q (w 0x16441ed87730ef2 0x9ba0a2c36913fe 0x39c724426f80ce 0xc6e35b892a8503) (w 0x1fc2215c1190eb9 0x30c3ce44fb99da 0x1aee07388708187 0x2742374c5130185)) (q (w 0x1d763fa87eb059a 0x1d7235ec77b0d79 0x29e23aec991017e 0x21643fa8af90236) (w 0x1114042875c8ef3 0x125c40084bb0f32 0x30c3748917087a 0x48c5a5475d8f3a)))) (q (q (q (w 0x39c41587b50f86 0x1f0e5bb88548ef7 0x3c02401c8ab1089 0x2caa213c427028a) (w 0x142c39186cb04fa 0x109c43187bf07b6 0xb3404b87950f3e 0x18bc3bd86bd1006)) (q (w 0x20043ae85fd091a 0x116c17685c30976 0x109e07386e90186 0x125a35ec5271cb1) (w 0x1faa3aec43d010a 0x1014300477b940a 0x23fc06085ed09e6 0x1dec45088d709de))) (q (q (w 0xb3407382ed0b86 0x39c3bc40c1888a 0x146c0c780c08c03 0x15cc2d285850b12) (w 0xb343bd40c18c02 0x29ec57c87f08ef3 0x1de442f8f671a82 0x39c30082ed0182)) (q (w 0x116c25d87990eba 0x1e741cc83a5070e 0x10f427289170d7a 0x30621386e90186) (w 0x123422d806d10bd 0x30c37480c10f3e 0x1ee45488844884f 0x116c17684bb084e))))) (q (q (q (q (w 0x30c060848d0dd2 0x39c3bf40c181ce 0x20a41ed884a8187 0x1f0408c87f0884f) (w 0x180607388af1652 0x214a35ec3690e11 0x1aec38c46e9907e 0xf6c3f8475d9a3a)) (q (w 0x80418247798fca 0xd6400e8c708ef7 0x1ed23bfc5250662 0xc2a401c8071a46) (w 0x39c4af483f885a 0x219c37987f490bf 0x2bbc48588350fba 0x10b41858c250d82))) (q (q (w 0x139a379c0e70976 0x146c35e48658c66 0x1dcc1f9897b1582 0x208c16d81bb140e) (w 0x6ee40b88210f96 0x21c6073842d1609 0x3adc6128ed71d9d 0x27d43eb48ab81ce)) (q (w 0x253c25280b30f9a 0x39c65a84d314f6 0xb144a38cf691af 0x25c04a8cd510e2) (w 0x16446e78a7a9257 0x3a2416d87d706d2 0x7dc3c98cb9031e 0x1bcc4558eb7058a)))) (q (q (q (w 0x29040738cd510e2 0x21940dd84eb1256 0x139c28a84bb0182 0x145427341bb8742) (w 0x39c3c18f0e8de7 0x22ae0738afc90e3 0x22ac75c80b30ee9 0x1c223bac0e70f22)) (q (w 0x3c9c102874119ca 0xb64577836914f6 0x3a2416d87dd0fae 0x33543ba8c251d6e) (w 0x22c07384e70976 0x235a4c8c0850a5a 0x264419f83f30116 0x21424384eb1a1e))) (q (q (w 0x12ec27388650376 0x1fc43c18a10890f 0x1e0e07381130fde 0x27d43a085e1157d) (w 0x235e1b48a7b1e4e 0x1e0c3e687d70fb2 0x22c3c1c0e719aa 0x12ec0dd8085090e)) (q (w 0x266450841bb90ca 0x20843e588230d7a 0x24ac6884487902e 0x39c454587c88faf) (w 0x1f5c042877505b6 0xe823bac0e719aa 0x1bcc3ba8783010a 0x19c10984871bde)))))) (q (q (q (q (q (w 0x1d5423e85dd0a36 0x21940dd84370882 0x6ee27380c10976 0x2b1a23ec0c10f2d) (w 0x27ec62f4487886e 0x18cc2c4818f193e 0x11f44a487df0f26 0x121c27583a50732)) (q (w 0x6ec68784e711ce 0x377a0ddc9a301ce 0x6ec3ce448785d2 0x13ae07388d68377) (w 0x1a5a379c905090d 0x18c40dd4775807e 0x8bc65b41bb89ce 0x139e0338d10845f))) (q (q (w 0x268c3198b5f025d 0x101405c84f88f07 0x11ac238870f07a6 0x2b64621864f13ea) (w 0x23c68147d781ce 0x1f5c3d44865818e 0x1e7c3cc87910f46 0x235e65a87d7888a)) (q (w 0x8be15f822f0579 0x21942e184bb11ad 0x6ec319878308fa 0x21946a9862f1482) (w 0x6ec319878308fa 0x3b7416148658f3a 0x1e543fb89cf035a 0x33dc04b808505be)))) (q (q (q (w 0x1e8a46bc0e7018e 0x1c2e07381010e16 0x170c46b87df0fad 0x12ec3cb86330c5e) (w 0x21943c181bb0182 0x1f5e47289b48f07 0x2eaa202c46b0809 0x305c48a47df9212)) (q (w 0x11c41e9893d0d82 0x22940fe81f908d6 0x2bbc457864f14f6 0x39c42782e91016) (w 0x25c4d687e891af 0x235c04c87df058a 0x1ff4174881b109e 0x20a431988450c5e))) (q (q (w 0x6ec06084bb0f06 0x18cc4c0478390ca 0x1e0c3198d530f06 0x1ff64fa88528f07) (w 0x2144406862b0fd5 0x1c7c672462b81ce 0x1d0c3b986bd0c46 0xb64386890b12e6)) (q (w 0x16441b48a070946 0x361c5a4471f81ce 0x2c7a432c4e109c6 0x23fc3a687731892) (w 0xf6c2c8874512f6 0x1bdc35e48d781ce 0xfcc432881d11ae 0x208441188250e3e))))) (q (q (q (q (w 0x1bde29684bb102e 0x29ec15e894f1579 0x1c7e0738871058a 0x1b04252888716e1) (w 0x29ec452894f127a 0x1c7c4fa886710c6 0x12ec2eb8c1d0686 0xd62432c0e707e6)) (q (w 0x144c60e833118ba 0x144c66a8b4910ca 0x18d427184e11482 0x3040dd87830dee) (w 0x1bde1ed88628a27 0x1d3468e8301141d 0xf6c3a2897b11fe 0xac3b3874c8e8b))) (q (q (w 0x1a3c5e3819d141e 0x1c242be85210e56 0xf6c16c82d50e8a 0x20741b481450b22) (w 0x14b440b88211046 0x2f45cc414583aa 0x3fc2bd82790406 0x19d44bd83070612)) (q (w 0x1df43b9816d0d96 0xb1416f8f0f027a 0x7545d68a8f1c2e 0x20c4773882f0a36) (w 0x1c923b3c0e705ce 0x3a40d186170ad6 0xaf415d833b11c6 0x63c39f40e99c2e)))) (q (q (q (w 0x3ac78782c30ee6 0x175c2e980e9058a 0x201c32687e50ece 0x268c28d882f1dce) (w 0x12ec2e18631028a 0x1af44cc89fe8e4b 0x1e9239fc85310aa 0x26cc30d475d8eba)) (q (w 0x40c72780330bc2 0x1c8c38d8675127a 0xda43f788631a3a 0x1cfc6a980e70eba) (w 0x385c29f853b058a 0x12ec5d68a8f08b2 0x14fe4d1851b0c62 0x3a62e985d701d1))) (q (q (w 0x29242b58da1000d 0x3a416e82df027a 0x32d429f40e9882e 0x51407489a30e4a) (w 0x14fe25d85c30c62 0x1c2e9c33b11c5 0x184430a85dd0472 0x18c40a280e90a7e)) (q (w 0x2dea29fc4bb0b86 0x14fc6f781610c26 0x170c318814501d2 0x3b9c2bd40e98976) (w 0x1c2c3c8453f905e 0x1c2e0ab8e9e8c23 0x1c9619d81630a95 0x385c16f8d2f0279)))))))))) (q (q (q (q (q (q (w 0x5140748c470e4a 0x1e0c06085c30976 0x3a60dd85130c62 0x8041ed87450e9d) (w 0x208c40e87930d7a 0x1a0a2c8171042 0x51454787459b02 0x1e0c31880e90a36)) (q (w 0x1d7628984bb0182 0x1ed40918b4f0c75 0x39c4158831100e 0x1af43c088ce8ecf) (w 0x1df6429885518a6 0xef41dd83690ded 0x327c30846f781ce 0x184625d80af1aa6))) (q (q (w 0x3aa43f786bd0fe1 0x1c8c38c867512f6 0x110c088877d0a1a 0x2543c987670c22) (w 0x385c00280990fee 0x116c2468489074e 0x146c0a28bad0eba 0x6ec289863101d2)) (q (w 0x39c25d80c10f06 0x218c21587be8c23 0x1d7649e8bce8857 0x193431d84730d86) (w 0x20c440387b50ece 0x3ad23bec82b1dce 0x12943888d53193e 0xaf407384bb015e)))) (q (q (q (w 0x2643fb8793012a 0x18441f985d71c22 0x18c4074851b028a 0x3043c181bb0a26) (w 0x10ac42046118976 0x3a743a7442b89f2 0x20bc41887f90402 0x1b2c18247119056)) (q (w 0xc5c13b86f70de2 0x175c2ea84590c36 0xcc0d682c313f6 0x1e4c28d873f021e) (w 0x1d3e27389b48def 0x63c4fd8c9f1381 0x5143a785d70586 0x1cfc78187930182))) (q (q (w 0x3d723a7c4bb0a36 0x17544fd8d53193e 0x1bdc3a7829d0c36 0x1c442b587f70f26) (w 0x12ec28d80c1028a 0x2a7c0ad8274853b 0x51414e85d5846a 0xa7625d80c10a36)) (q (w 0x12343b380c30e7d 0x3ac162829d08b6 0x17543fb879301da 0x184416f82dd027a) (w 0x6ec318851b028a 0x144c25d80c10f06 0x123435d40c381d2 0x283c274874d1e9a))))) (q (q (q (q (w 0xda410083db0b22 0x2084411881d0f26 0x240c31d4145902e 0x33dc3da81111d3a) (w 0x39c41880c7010a 0x175637989fe853b 0xa743be80891c2d 0x20ac2fe85c3100e)) (q (w 0x2643ef429d8ff2 0xb14388429d853a 0xa7631884bb053a 0x12ec3188e170289) (w 0xcec62e854a8c23 0x26042ea46118c22 0x143a35dc85310aa 0x1ba2379c0e7128a))) (q (q (w 0x3a743798f01144e 0x1e4c04289fb0d76 0x21546a985d48d77 0x1e8a374c79310a6) (w 0x1aec37487a5144e 0x4f235dc2c50fee 0xb7c62386bb154e 0x5141c3829d0c22)) (q (w 0x1f5a14ec4bb0c62 0xfc44246119212 0x215462987eb0402 0x3aa43f846bb81ce) (w 0x45c35d46e981ce 0x10aa35dc7eb0f76 0x1aec781850d121a 0x116c3b380af018e)))) (q (q (q (w 0x254097442b81ce 0x2643c9842b0886 0x18c425d8611000a 0xe9e2468c47074e) (w 0x4fc0f18efd0d25 0x27ec2b585e10a8e 0x1154574813d0bb2 0x1e4c623810f0066)) (q (w 0x19d424386e88857 0x3c0c28687230d96 0x1fdc3c9842b0d76 0x39c388848d08b6) (w 0x10ac5748a468857 0xb1407582df01da 0x13940a2829d074e 0x18c407480c30eaa))) (q (q (w 0x6ec06084bb0a26 0x347a061c79d0f06 0x128c386897305f6 0xda42c88a0713ea) (w 0x20844118825103e 0x3a607384bb102e 0x201c1738edd0e3d 0x51607384bb1dd2)) (q (w 0x306c16c82d515ad 0xd0c2528b711c32 0x1d343b2854f04fe 0x30744a7893d0d82) (w 0x219c42d881110c6 0x134c4fa8a7b114a 0x35fc0a28e15196a 0x3a425d8e170012)))))) (q (q (q (q (q (w 0x149c3aa8ac107e6 0x3040dd87830186 0x3014431414581ce 0x5b4314862710ce) (w 0x4f449e89f50686 0x335453d8871183a 0xb7416f8ad514da 0x2b041f984bb058a)) (q (w 0x51407385270eaa 0x1d5456083f301d2 0x3043c180c30a4e 0x1e0c31a40e98376) (w 0x41c57140e981d2 0x17b41ea84470db2 0x2304405893d0c96 0x35fc53d87851506))) (q (q (w 0x164470a8e17197e 0x213c425854f1092 0x22920a2c0e70686 0x111c53687731a16) (w 0x39c25d82c515aa 0x149c25d8c1d028a 0x29b46c54145908e 0x2aac66f85e1010a)) (q (w 0x211416983db152e 0x211c2c8854f028a 0x206c424884b109e 0x30425d80e91052) (w 0x30c29387830376 0x3a647282c28183 0x19320a2c6310181 0x2f3c40188af010a)))) (q (q (q (w 0x229449e874d14de 0x20b440382e714f6 0x39c4158ee71062 0x2154780850c853b) (w 0x39c45084eb11fe 0x214a169c45b196a 0x116c24682d30c02 0x32d44fa42d3996a)) (q (w 0x1ae41ed88ac85cf 0x1ff426982e710c6 0x32d4169833f07e6 0xe1c14e89171346) (w 0x514293875509ca 0x1e0c06180c10bfa 0x28fa14ec4bb0b86 0xa7429382d39ec6))) (q (q (w 0x15445e7429d8186 0x29ec59488c1127a 0x39c1ed85911a16 0x1394422838705a6) (w 0x1d542e184bb028a 0x212c42488290bfa 0x30414e88470f06 0x3a2060c0c30a4e)) (q (w 0x32e2061c0c7012a 0x3a618381f7058a 0xaec54785d71879 0x2b20a2c1a91c2e) (w 0x28fc2eb84e70046 0x2f6c161813d1996 0xb7407782df0d22 0x1454061814501d6))))) (w 0x138c3198a1f062a 0x3040d481bb09c2 0x47 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17531416866987303042629638),(9,59485062437019035034756677438475403335),(17,601706869324490920001766121647),(32,2877827193384122531846),(53,133605830647955),(54,15033630753),(60,954879131560116373),(79,117659959279768),(81,1540284404713799705),(90,1094425293093298205),(96,8966171583646313144526),(98,282277532887434866873424109578),(109,119857371906203),(110,8043618173639657226386),(114,386576056749472643801173466243810168381466),(115,95),(116,792338148881836431672972025888),(131,11437526317883843862569),(132,73450766923757856256327884),(133,1630365194696343594),(138,1288082823701585949),(142,981870490875019297),(143,85772108308513),(153,111234457600773039487164461),(154,222104838832168),(161,31131758528153741401669642),(168,50180425800181033961131493015947657256),(174,1040455772025462919),(180,8486331036855090659496),(185,891425031574052344718489616454),(191,1053944579802652841),(205,32340684347767820887670790),(207,32038452901873012317683722),(221,8966113035201688486044),(229,1080993118353236138),(232,16108069005),(233,8707655931444491026493),(259,4132304886632685076520),(262,16107577518),(263,1013431422864801934),(273,34456378341592113233592338),(276,828762948898177171),(279,8965964399368870363290),(287,8929264587446643253417),(293,3579091737047298670621),(298,103916131229862),(300,73450582456316567458594962),(301,33853944816841031007215656),(311,12483764403),(320,3383355),(335,136351858475181),(342,1414163272303001642),(343,1414163272303001626),(344,1414163272302936090),(345,28411933724469953783218207),(359,1414162722278776874),(370,51681006338090),(374,516155),(375,11585037195888474431514),(376,114363102257287),(378,1396146674501828639),(380,74961887142613322434355294),(390,220457719136328),(397,126039482249344109966221343),(415,8486475169637500305608),(416,579425459663930110100766834822),(428,127008761258150),(429,1058470171273437386),(441,15348200029416728420384),(442,32039854976035745423245318),(457,3579091737047298605085),(462,13624508557),(464,10470228001),(468,14429708312),(469,7600743172038122463310),(496,3542153209056389070920),(507,34759827421229969580310534),(513,3383358),(514,2454453841690544221455374980022290),(531,8855419053355559501905),(534,136351656902713),(540,1103511116020621519),(545,465519862336850895076083253388),(567,1032514536947242088814227193882),(571,16308658293),(572,36271058496239748084465688),(574,8966113035201688486074),(577,114856808120259114409836573),(579,1441214007192444960),(580,136903762043084),(581,119311441690777),(583,123709622419609),(585,1117015867454570701),(590,240188780735823985785763520537),(598,10469253151),(613,1837521980522823709),(615,224858248552505),(628,34156139337732942140399648),(631,522470889196339260),(632,12987624806367529459744),(633,12987052816778924777545),(634,29319845686886377241960474),(635,4243192539750364536882),(636,12765628834750780792858),(637,1080992564033462302),(638,1540287703315832911),(639,74962367014719950027464904),(640,123709622419480),(668,891425031574052344718489354278),(671,109416642166234889975349290),(687,43433863675935),(688,1441214007125409839),(689,1121528813870399654),(698,846824135369716860208856891479),(718,8892398125847945208020),(725,299615645240557876847072182304),(743,123155906756641),(745,1044962121572802695),(746,4169446096400049102880),(754,13872496542212319518776),(789,569520124632499810040642142255),(790,28454928446),(795,213856219643910),(796,12282224774),(797,11806425144171730042905),(798,218254266155014),(799,213308745809960),(800,34456525915544702910005266),(801,222652312666118),(802,224851335921670),(803,224853617901608),(804,91277847263391892178780174),(805,3449143),(806,1008919576832491553),(807,3579091739247529934880),(808,3547451),(809,32644465531862044113453116),(810,18740564029514220810059808),(815,3514649),(816,3547417),(817,27202970889757340920266758),(818,2332699959924212464562009437978630),(819,3416349),(820,3514653),(821,3383583),(825,3514655),(826,3547423),(828,216057524879400),(829,218256548134952),(830,6368958884011645846577117779017768),(831,213310893555784),(832,28991799358),(833,13023680565607273938958),(834,3186983),(836,3186987),(837,55497418992198156086805039802011418694),(839,3350827),(840,8855495625550381531290),(842,1364647868610920486),(843,3800308532600788828174),(844,2089320948200596116642836349575182),(845,3547439),(846,4169455099202062680104),(847,3186995),(850,3350835),(851,3383607),(852,113811198722191),(853,4169211886128809115673),(855,3547447),(856,36269877760486248263516184),(857,3350841),(858,18740564079054366466899994),(859,3416379),(861,39881383670629657689274996757786910767),(862,13355951674954057736271),(863,10551929453568162258970),(866,175925820325920),(867,767595368392434643754484645935),(869,3547457),(870,3187043),(871,3099395317538511470598),(872,3187015),(873,27506272503542194532073478),(874,3252579),(875,222656742391880),(876,224306009833544),(877,3252585),(878,30830707804499984368852998),(879,3318087),(881,297137346941367964621597106216),(882,181972664418344),(886,3481935),(887,3514703),(890,3285329),(893,3383639),(895,3449175),(896,3514711),(898,1040432681274704047),(900,1630365194696540234),(901,1121523314097250473),(903,3514715),(905,29017651170518961222123548),(906,3318109),(907,396364600662482975),(912,1824024375511933004),(914,1040455773166362759),(915,3210102807430313787423),(918,257522661627055268493342933030),(919,3449191),(920,3481959),(924,1121531013698519208),(928,3416427),(929,3481963),(930,12617998470),(932,87971601793170),(933,13356032146),(936,96217938935951),(937,103915594293390),(939,1053965468711075873),(940,1117021357562339383),(941,3449203),(942,1032478264744939676290152759368),(943,36272091640008665385730100),(945,36574286196933771651694654),(947,4868332964280395761704454691864623),(948,299616551934922590019721297952),(949,1040449725315760270),(951,103915929870504),(952,517290344560671890502310452308502714417192),(954,31132754719893763979034655),(955,36573880323514957748928556),(956,8855364983771751915550),(957,11806425148020893351983),(959,73450914551753090765602990),(962,28186492990),(963,963870386017157263),(964,34760417753075723381891134),(965,1053958323832209555),(983,12765845015779298992207),(987,1117015867252736089),(993,1080992568462647392),(999,7895909108658951888924),(1005,2842686),(1007,8965964399369407144070),(1019,12215238719),(1021,1085484072322023622),(1023,981871590655082529),(1024,73450914551758039910400206),(1028,9150548930945954291766),(1036,9150593984536695742522),(1055,96723215973969593140379680),(1057,968374535667810328),(1071,34088887386144),(1078,132503030833198),(1079,11677868081),(1081,14832836817),(1082,113813010628689),(1083,113813011112078),(1084,2629919),(1085,9150621011627119288416),(1086,1053962723422486682),(1087,1292567181942718496),(1088,7140022271288023457882377219178528),(1089,106394622395748403294994464),(1090,3468240113826955255822),(1092,3449209),(1093,3088705),(1094,8264979067335235330075),(1095,1094503917638443206),(1096,3383599),(1097,1585320401054597151),(1098,13872496542763753201752),(1099,8486484160886587252763),(1100,1196175),(1101,1466511),(1102,2892063),(1103,53330340937759),(1104,28723363902),(1105,423372451981025294),(1106,27716730942),(1107,4464634535077439062072),(1108,3088695),(1109,34087008198682),(1110,3579078221850369851423),(1111,3579091739248066805792),(1112,3579091737048506679328),(1113,34760565381074805980643366),(1114,36574286196931022201487422),(1115,1058466873409683663),(1116,1117024664621293736),(1117,9150666051479267770566),(1118,118211460325511),(1119,977397681265098894),(1120,4169446102999400841278),(1121,71334740879533037279838348),(1122,8486466158039661658246),(1123,1058448728514674830),(1124,91277699689437103546294314),(1125,586835264369383258416033947662),(1126,1094478076094898346),(1127,1441214006924009504),(1128,232751467470038633439159377934),(1129,1080949679992578107),(1130,8486322025257252274310),(1132,10551947470165694996494),(1133,1040440377856114857),(1134,11142315338119512449038),(1135,15032655903),(1136,111225640025567413313937456),(1137,1044962120431952007),(1138,133603213598854),(1140,175925820325936),(1141,1117026313418776754),(1142,13577348635934796931113),(1143,1906700021816972425492386522808334),(1144,10551974489564368805902),(1145,4169446097500903030832),(1146,3578934093467349237791),(1147,1044962122311065775),(1148,299616249703467686362427654176),(1149,932341340871843994),(1150,1441184870067208224),(1151,3514721),(1152,2892097),(1155,120407060603014),(1156,102814874558598),(1158,2892123),(1159,2580767),(1160,707150362641645626),(1161,3959816224),(1162,3099395317540793450536),(1163,123160135155913),(1164,1040449725382910154),(1165,1013431426891784399),(1166,1094495120471548102),(1167,3481903),(1168,1396217593471623206),(1169,123709286916303),(1170,36574286084318489246892064),(1171,2629943),(1172,247724370334842905),(1174,2810167),(1175,2810143),(1176,3088727),(1177,2547999),(1178,963870386419884166),(1179,3800452647788931833870),(1180,9150593984536427307062),(1181,2892119),(1182,3416445),(1183,128105185640615),(1184,1117015865104793657),(1185,932341891634380959),(1187,102815008776326),(1188,1062978718233223343),(1189,1094504467595583658),(1190,2892111),(1191,3416411),(1192,1094503917571162290),(1193,108203104070562660382826534),(1194,2744607),(1195,1085494517078286505),(1196,7674777888649368551558),(1197,1044962120432017583),(1198,1040432130981970062),(1199,423372453860212768),(1200,423372453054775325),(1201,128653330300989),(1202,13208413754460270542886),(1203,8633787858466026315806),(1204,8929278060856559296542),(1205,8634085096041432768608),(1206,8265123215508995563547),(1207,8486340030308973068315),(1208,8855446081008020537486),(1209,3481969),(1210,123159933321309),(1211,129206173802669),(1212,131956429463761),(1214,10671562886),(1215,1302681),(1217,1040445877024571527),(1218,34456525915544701768908806),(1219,8929070911221921120426),(1220,8634058125027579388063),(1221,1053962173465280654),(1222,846779546565034118),(1223,113810124980367),(1225,4280058990355221512224),(1226,8486484158686758821927),(1227,164380478373928),(1230,3039543),(1231,4464580491881910616120),(1232,14429708422),(1233,1761439),(1234,113812742193233),(1235,14429708434),(1236,14429708443),(1237,102816753819802),(1238,36573585126058086793216031),(1239,101716906614955),(1240,986406529451647123),(1241,6899915548466227757198),(1242,1053945129088696474),(1243,17833685210871661313736710),(1244,1918659564040838266886),(1245,13872496542762679066649),(1246,1116979576859156510),(1247,3416435),(1249,1499295),(1250,114363101986951),(1251,1666398390298755122),(1252,571996609764109550678333390903),(1253,1053944579131490446),(1254,851283145454321821),(1255,136349642858551),(1257,9150639005139001606187),(1258,990912328639144095),(1259,8929066404872709161106),(1260,132505379938511),(1261,1269894),(1262,13208332681418425950255),(1263,1058466322848465038),(1264,11806461176817576706080),(1265,13872496541113814548536),(1266,827014676888993628745944915982),(1267,1008926173902356513),(1268,990912328639144083),(1269,96218677321870),(1270,11585073225236054728730),(1271,1085481323139809415),(1272,13355960682153647882282),(1273,3948026603128125538351),(1274,3948017612972844769342),(1275,113810124955694),(1277,16106528815),(1278,16107552817),(1279,1711429987989159996),(1280,9150620989088540139614),(1281,1117026313418735794),(1284,14161240198),(1285,1117027410178801816),(1286,1094495120404332698),(1287,1657386792460615728),(1288,1711429987989159965),(1289,1013431426891849943),(1290,121510599155912),(1291,936862535503962271),(1292,120960977658003),(1293,131953543487656),(1296,121510196502728),(1297,123709890977992),(1298,13872496542762007986201),(1300,1914089222441615402),(1301,932356186829086879),(1303,136355885252797),(1304,1094477526070542490),(1306,1058448728716075162),(1307,1094498968963555482),(1308,96768768688274),(1309,1058466322915647686),(1310,828762948495466642),(1311,14429905042),(1312,1761463),(1313,120410617782426),(1314,10551929457416452956186),(1315,1094498968359362743),(1317,4464630031477811691576),(1318,3468402267056396288026),(1319,207997805689110650529914150922),(1320,436899197137535038),(1321,27506161805062804009533446),(1322,127007620407462),(1324,28411823044005510519185422),(1325,1441185969377378333),(1326,986391685037965471),(1327,3579064714900986708000),(1328,1288079525166710815),(1329,29319698112933787565547546),(1330,86446239585475346231984159),(1331,7933050324479871901896),(1332,7674777888649368625310),(1333,29319845736440270149648410),(1334,1099011914909311159),(1335,13577312604388663763017),(1336,986376289995956366),(1337,1085494518957400233),(1338,12987052816778052313120),(1339,423371354281492506),(1341,27918057534),(1342,1058470170803519662),(1343,3579091737047298474013),(1344,12282019926),(1345,522476936711864382),(1346,226507180834876),(1347,8966198612941531087050),(1348,1094503917571096746),(1349,423372453591834674),(1350,4464535438291236175897),(1351,118761685926023),(1353,114363102478471),(1354,118211393175687),(1356,9150688574425945243852),(1357,8486466158589753508040),(1358,13577312604388260962351),(1360,13208413754460270772294),(1361,542278793642921174728488706080),(1362,8302021240799134081227),(1364,1121529913046130869),(1366,73450914556265487358607560),(1367,8560329705974532849870),(1368,1040455772629491847),(1372,465561775549407417097021457150760446427167),(1373,1058466873409683661),(1376,1117026313418997970),(1377,299616552193190518950048956448),(1378,131955691233486),(1380,8707921672962785788108),(1382,100949475365906288218857546),(1383,1466502),(1384,1040450275608510671),(1385,127008760782983),(1386,136355885326525),(1388,436899197540089888),(1389,8486515704233438339277),(1390,86441553801710807428620317),(1391,133605831123122),(1392,8634058125577939419334),(1393,27448025128),(1394,26297235985448724523532298),(1397,9003105606939157643476),(1398,4206335084793312657414),(1399,544987235649716256),(1400,36574175471422334178689049),(1401,186368428949510),(1402,1032515441575013017177448480794),(1403,264944558653512676857186967592),(1405,1396218146784215095),(1407,1950162546661457952),(1408,73148646149317541103878290),(1411,14020043460559512240179),(1412,1080993118353596618),(1413,8855495625552529318092),(1414,225331384385924658206408327174),(1415,27506272508047443628711954),(1416,194071050813500),(1417,940869492838205937824014409800),(1418,33853797224878442478633000),(1419,33853797224871843798024232),(1420,12282175634),(1422,1058466873409667279),(1423,13577312603838975057999),(1424,30830486416546749686562822),(1425,120960977551387),(1426,10552235715936553009183),(1428,4169401060405654708286),(1430,1711431637659377756),(1432,33853944816841031007174696),(1433,1085494518957662409),(1435,8966203116541158547657),(1436,222105442877480),(1437,9150679564477508780242),(1438,1094504467595583690),(1439,12322848430735546228806),(1440,1728646),(1441,1085496717980950733),(1442,1630361895557636173),(1443,36271648864101102483046444),(1446,120960977158291),(1448,36573585135081778856820761),(1450,14020070494803673833564),(1451,30829305680793252013359110),(1453,1855517135095595040),(1454,14429659270),(1455,1761433),(1456,8929215044004330766538),(1457,8929282601297611768013),(1458,777500098112323837167787278395),(1459,1441218408795824169),(1461,1094498968963309715),(1463,73148646126798443791212718),(1464,940931148387079202435282485308),(1465,1657386792259280973),(1466,120960977158219),(1468,599233709292125307270466224332),(1469,1094477526137757862),(1471,1728655),(1472,121510733349021),(1473,8560329705972183711912),(1474,12618090908207934595091),(1475,1085496717980852429),(1476,1121523315976560841),(1477,1585320400987529296),(1479,990912328638898323),(1480,175925820260384),(1481,120409073868934),(1483,73450729886136926427529384),(1484,17531343052985563827470346),(1485,4280162592940142247998),(1488,102816619585670),(1490,842273747646120104),(1491,130306826453197),(1492,986403230916870298),(1493,1094478076094898330),(1494,1121529911972421813),(1495,73148867582310617599099087),(1496,1044962122311327951),(1497,1058466323519676623),(1498,8929237562002467578061),(1499,1058462474557808840),(1500,10551929453568162258958),(1501,8929215044004330725581),(1502,1121523865060548665),(1503,8966135536155247419546),(1504,986399382491603098),(1505,1540294300586934359),(1506,1040445877025063113),(1507,224857711607857),(1508,13208413748962376736809),(1509,111829881547431942942285874),(1510,127006881923177),(1511,940870701837821535947617566792),(1512,1121529913046376658),(1513,1121529913046393045),(1514,1094495119531794579),(1515,70730683825120790760251596),(1517,1094477525197996179),(1518,5030636817228663613330864235593784),(1519,2877899250978160459782),(1520,1666430276136091730),(1522,1040445326933483655),(1523,990912328840200339),(1524,120960977617030),(1525,1040455772629557383),(1526,1094495670428213395),(1527,1044962121035858055),(1528,1044962121035997319),(1529,1040450275608486022),(1530,9150666051479267909830),(1531,130306356682952),(1532,936862535436583047),(1533,8117486214727653867668),(1534,36574249190830341827788832),(1535,972895731106570441),(1536,1693419988130127897),(1537,423371354281426970),(1538,4464639049123836264488),(1539,74962367014719950362837190),(1540,1728679),(1541,68613440138143526198296711),(1542,32038674276311596202786826),(1543,4464621032526035189812),(1544,103916399558813),(1545,1842004685268148230),(1546,1441218405373222944),(1547,14020966698481713848352),(1548,213308745850927),(1549,1824007878944710662),(1550,123709890822301),(1551,1441184319908610073),(1552,222104838873135),(1553,102816485294234),(1555,133605831155925),(1556,1711434386572542011),(1557,1058449279075868826),(1558,1094503917571219669),(1559,981904030141407378),(1560,896312544523829383),(1561,120960977551507),(1562,1044962122311000233),(1563,1013412731167154318),(1564,936862535235526815),(1565,8670987648019868508330),(1566,8670987648019868377263),(1567,1094478076094660755),(1568,8117409665079062012051),(1569,28723388447),(1570,1049465169229701263),(1571,1121529913046163637),(1573,1040428282691272873),(1574,846779546028318867),(1575,86441553689108172293513230),(1576,1040448076048335047),(1578,127008761233447),(1579,86871888076830),(1580,1085481323207401670),(1581,1121523865061097589),(1582,118761685827751),(1585,103915862720668),(1586,103915862761628),(1588,8966135548799832473746),(1589,1711431637256339501),(1590,1094498968963571890),(1591,986402131404865678),(1592,8523413684433464967302),(1593,102816485187731),(1594,1040455773166624934),(1596,69823804979453883109982342),(1597,118211392823439),(1598,1878064824006098994),(1599,3468267135425726201894),(1600,11437499272096421175334),(1601,1693419988063158328),(1602,1666430276538884178),(1603,1523773),(1604,11142617080943813640206),(1605,127008760971399),(1606,1089992620221554834),(1607,8486511180284925698087),(1608,10671562898),(1609,16376553619),(1611,74051170959812730758299680),(1612,13651113095330943262770),(1613,129207784546474),(1614,86866720579599),(1615,113260301246479),(1616,12322888959833724805134),(1617,3357663246472329019406),(1618,123155772080189),(1619,1058469622188712090),(1620,8855274911783164182555),(1621,12986944728738331623453),(1622,1085496717980573866),(1623,12322934001327489499150),(1624,436900844592824345),(1625,17531121683048928624328710),(1626,12215107647),(1629,130304678682797),(1630,213862662881379),(1631,1294399),(1632,8892118868581690892434),(1633,8523413693231168536710),(1634,1094503917571063974),(1635,1094503917638443174),(1636,102816753819818),(1637,842274846889312426),(1638,127008760971335),(1639,995415378779332754),(1640,837765749569536142),(1641,842269349196808334),(1642,1491007),(1643,824254950485901447),(1644,8264857502583775559738),(1645,102815948431406),(1646,9150287705671201431641),(1648,6862999539571422969998),(1649,224308023312483),(1650,4464639043075850993704),(1651,12322906976431257542726),(1652,3579078226249758539802),(1653,73146948904731627220058258),(1655,1089984367642452046),(1656,16241336437),(1658,1117026313419038930),(1659,846779545021571226),(1660,8486321992267675230262),(1661,8486321976872633163830),(1662,10603716663),(1663,842261101919977606),(1664,14832468109),(1666,129205167054983),(1667,1058470170803527855),(1668,11812593799),(1670,1053962723153625235),(1673,1040445325188653191),(1674,1040455770549117063),(1675,1085466478122492072),(1676,132503232192687),(1677,1085496717980590253),(1678,12987016787981905813536),(1679,13577348635934797389872),(1680,8966176086144348250259),(1682,136349643120727),(1683,990912328639144093),(1684,13355929156955920621615),(1685,981871586695684126),(1686,1094503917571219657),(1687,1121523315976298665),(1688,614090803558139179633424580776),(1689,5030631863957386563715866889134251),(1690,65894353330339971014918343),(1691,1058466322915647503),(1692,3579091722753446117405),(1693,13872496542763753201720),(1694,1117015863091470423),(1695,7896134288640320413774),(1697,14429905030),(1698,8634085116382599127127),(1699,7895918098815776399390),(1700,8892344068353730928655),(1701,128104850071694),(1702,96768432914478),(1703,103366643630214),(1704,1008921775722152029),(1705,15033679905),(1706,8855364996965891448886),(1707,65288783476248604570755208),(1708,7600878300365559554063),(1709,25390246441291430295126031),(1710,1540279456911474719),(1711,10551929457416452956174),(1712,1053962723153666195),(1714,120410617364573),(1715,1049437680767713326),(1716,13208386729564038815782),(1717,1058466322848104590),(1718,108202698242195238399959087),(1719,1630365194696540202),(1720,9150666051479267508390),(1721,8707921672960638042284),(1722,1080993118353195178),(1723,8486466127797655748697),(1724,9150639029324163661929),(1725,599234011486632664189098901639),(1726,13355924648408021327914),(1727,9150679559526753427591),(1728,12617998483),(1729,10603716655),(1730,986391685037818015),(1734,1116992770998689846),(1735,61057653792573687728021558),(1736,1099011914909573335),(1737,1094495120471548039),(1738,990912328102273181),(1739,6899906535768945041562),(1740,1094477526137757831),(1741,34155733450810477590773809),(1742,1269903),(1743,12282175622),(1745,1040432131317530791),(1746,846779546565165203),(1747,1878064824006230066),(1748,120410617364555),(1749,1040432681274720431),(1750,120406858768467),(1751,4464630031478080127036),(1753,8080516174183870578843),(1754,8486430102296889712670),(1755,102256661995547),(1757,7626485627525553365355790273511464),(1758,1396179110363332663),(1760,1099011915513651410),(1762,8486430115490425069607),(1763,126456051392551),(1764,8265123242997524987979),(1766,6862891406993494630427),(1769,9150620988537844391975),(1770,28110587830386968389304326),(1771,28454928443),(1772,1094498966815842487),(1773,8966176069101918019757),(1774,87971601793159),(1776,129207784317098),(1777,11437260581316103290899),(1778,1819518574713471015),(1779,8265069139324829949967),(1780,1396146674501730335),(1781,13355951674954057474095),(1782,1035914785915191329),(1783,1099011913835569335),(1784,792729753027199111),(1785,8634008573885799587975),(1786,222657614946376),(1787,11806461196059500052505),(1788,36272091640024608841080881),(1789,1094498968963342483),(1790,6126025544605040431963892701560870),(1791,224306882388040),(1792,1094490720478625975),(1793,6863017558368784269427),(1794,222109000056931),(1795,1085494518957334697),(1796,12765628834200420605963),(1797,9150666051479267631279),(1798,74962256293718159898493070),(1799,1414224295198384181),(1801,940945655496914586780666634288),(1802,1013413282802032797),(1803,1094478076094685318),(1804,931042135182631542382517485616),(1805,108203325476538538166509615),(1806,1094495670428459155),(1807,1914089222441812010),(1808,36574175498448882563973160),(1809,8523413693231168807078),(1810,1040455773099507878),(1811,8634008573885262643335),(1812,100617126535303),(1813,932345739992227975),(1814,927825091356794911),(1815,1058466322915647623),(1816,1099011914439475347),(1817,33853944816845430664527921),(1818,1751932692720738310),(1819,9187573052624927580329),(1820,4169446099700865785898),(1821,127007553347719),(1822,13208337187768711716937),(1823,8966135553199758000274),(1824,96768768655375),(1825,3579087224650907090984),(1826,792729753094307879),(1827,1013429227197423769),(1829,17833574498879822037737478),(1830,9150548933144977547322),(1832,8195009592078595304595239553302568),(1833,1823983689688825871),(1834,91276187042908412123127846),(1835,15717769847113483886411791),(1837,15089792469102649106447),(1838,73450914551752541345202310),(1839,93469629595694),(1840,34760565381074806249078826),(1841,1010267275345448851108805279782),(1842,7261399777570449922909246547361830),(1843,33853944816850376856051752),(1845,508958438899179552),(1846,86441553765684210439553055),(1847,1918682085888138297359),(1848,1116992773615460380),(1849,13651135613328006242354),(1850,1117012562409168989),(1851,27504981055796855435386886),(1852,842272098311438490),(1853,63140195989465449921002314865865793583),(1854,932341891634348167),(1855,129205167022126),(1856,96768164479022),(1857,3288653839),(1858,14630527069),(1859,96768433111086),(1860,113260167282749),(1861,108202661326189092844003375),(1862,1747427995192492072),(1863,842268248410013742),(1864,222853085496267777941774155791),(1866,932341341542989959),(1867,136345952133207),(1868,10469744731),(1869,10469777501),(1870,131955220553809),(1872,14942272553111431372815),(1873,102816485367922),(1874,83569393999959),(1875,981838050986803232),(1876,86441664446150301964304415),(1877,4169387533112218869792),(1878,16643465271),(1879,1040455772226789511),(1881,16644489273),(1883,131951865233469),(1885,3468397747512306565151),(1887,3468397745862233817119),(1888,225330477396380492665574211590),(1889,129660651740331165289259022),(1890,12027736552154121953286),(1891,8215084019594512106821850977386502),(1892,96722920708921345050009632),(1893,436900295977967656),(1894,10552357313124948500494),(1896,981886983952621703),(1897,102260688543771),(1898,297140974715045566830726447156),(1899,4464621024276342235168),(1900,127004733890631),(1901,4243174508307478405146),(1903,10469777441),(1904,91281500151065700232192042),(1905,1499289),(1906,13872496536165609562167),(1907,1080992567254687822),(1908,1117005969499996217),(1909,1053962166686457949),(1911,8486484108109022879815),(1912,108203104088588605979025455),(1913,10552249226735435120654),(1914,10552357352161302282254),(1915,123155906789409),(1916,777501306705948902544131424303),(1917,8855491099955487432747),(1919,7600896314764337471503),(1921,86871619936289),(1922,8855473044873370263623),(1923,9150512885652569923662),(1924,927827291655610446),(1925,1080949679992873053),(1926,8486186877131357364311),(1927,114856808354500720858873916),(1928,34155733495850322625019936),(1929,106394622693016215472554016),(1930,119859249930267),(1931,9150593986187239162008),(1932,1368210),(1933,74962256302714915336290446),(1934,9150666051479267893455),(1935,36574175471425635465281592),(1936,8523373161384681005198),(1937,614091710215439258525422248109),(1938,12282175574),(1939,4280153590688689913918),(1940,1040455771018895529),(1941,8855401009271242760281),(1943,1080972771750322257),(1944,8634085150470546735193),(1945,7896044216647773003834),(1946,846820508149126330986011484239),(1947,8855504637700055998634),(1948,8634040080387332194393),(1949,74962256293718160435437736),(1950,74962256293718160435380270),(1951,1040432681274703918),(1952,1094495670428688586),(1953,1414162721943052317),(1954,9150666047630171045977),(1955,14429904920),(1956,1053944579131293735),(1957,101167352037510),(1960,1058466873409659027),(1961,1085468127255675049),(1962,8855495625552529318035),(1963,16644964449),(1964,8670811988390866796678),(1965,846779545021571229),(1966,56523849801454888566390798),(1967,8670987648569691291822),(1968,842273747041992851),(1971,1035914782559707169),(1975,11142342361366476931086),(1976,990912328974688403),(1977,1657386792527921199),(1978,8302021239699354034383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564326,get4 s2564326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x30e1d283991291 0x3be21b843d067d 0x245c40080c309ca 0x8e23e80c10046) (w 0x516292877f09fd 0x80414ec54f1c31 0x20c44168ee916e2 0x1d343608a7b127a)) (q (w 0xb4e07388a50eca 0x21ac6e9803f1edd 0x1d22173c8350fea 0xaea17dc0c7011e) (w 0x7940c782c301d6 0x1b1c0a4803f0426 0x3ae42e88130fe2 0x2c2428d8e1b0f41))) (q (q (w 0x1e1439780c106fe 0x3b1c09a43a781ce 0x78c14582ff0296 0xb542a7803f1c32) (w 0x203c3f08b7105b2 0xb4c0758201074e 0xd0c271847d0976 0x29ec49e8793183a)) (q (w 0x1d3436088a10ce6 0x1e1432588a50eca 0x18cc0a2862d123e 0x39c0dd80c10046) (w 0x18b448f879305ce 0x3040118633028a 0x11f428a82fb01ce 0x290401187f70376)))) (q (q (q (w 0x5166a9830681d7 0xb140a280890859 0x1c05782bd012a 0xfcc20b85d7094a) (w 0x29ec4a784bb067e 0x51607388a50d82 0x37140a48f670c55 0x17040fb8c7f15de)) (q (w 0x39c13f899f0a9a 0x1fd408d88ae8297 0x2143ca814b10b2 0x12ec0a2845b092e) (w 0x16140c780e701de 0xe7c1d283990b12 0x245c23e80ef09ca 0x200401187f70f26))) (q (q (w 0x3ac31a80c101d6 0x21628d86948047 0x18c4011ca410045 0x37141008c7e81d7) (w 0x257a0a2c0e71062 0xafc16289fd00da 0x36020a5c0e7018e 0x254087800701da)) (q (w 0x52440940ed818e 0x78410082d390ba 0x63c076803303ca 0x1a0434d87930296) (w 0x1a0a076c7f701ce 0x1dd43f8414b807e 0x23ba173c85d1026 0xfc08d8f5d015e))))) (q (q (q (q (w 0xb9c100862b0f22 0x175c0038095028a 0x1fdc3c9833f082e 0x34720a2c0e7031e) (w 0x80478187910296 0x1d9c07682e70d76 0x12ec0a2845b091a 0x16240c787f70f26)) (q (w 0x11f4061862f0b0a 0xe641d280230376 0x30440080ef09ca 0x1e7452080eb122e) (w 0x30607387848047 0x1d1a061c0e90615 0x46c3fa40e98daa 0x39c52640eb90b2))) (q (q (w 0x3be256879081db 0x1da20a2ccef1069 0x39c07f414b81ce 0x40e073810281ff) (w 0x14420ddc0e70895 0x39c28642e781ce 0x406073810085f7 0x129a082c0e70209)) (q (w 0x39c252433f81ce 0xe9607384a28733 0x142a1d3c0e70a1d 0x39c227442b81ce) (w 0x111e0738450887b 0x12a2225c0e70899 0x39c1dc444d81ce 0xeee07383ba8773)))) (q (q (q (w 0xef21dbc0e7076d 0x39c45143bd81ce 0x11460738884889f 0x194a23ec0e712c1) (w 0x39c457449781ce 0x12960738a4a8947 0x2a32253c0e71515 0x39c45344a981ce)) (q (w 0x1396073876289a7 0x29ea273c0e70d01 0x39c45044eb81ce 0x142e073862c89ff) (w 0x1a2a286c0e7167d 0x39c5a8450f81ce 0x144e07388b08a23 0xe4a172c0e705c9))) (q (q (w 0x39c460439381ce 0x151e07388b28a2b 0x2b0a2ecc0e71735 0x39c658460181ce) (w 0x18ae073864e8c23 0x2a0a316c0e71169 0x39c6d7464f81ce 0x1a060738a768ca7)) (q (w 0x375a341c0e715dd 0x39c71c468b81ce 0x1a5607389f28d27 0x39aa35cc0e711e5) (w 0x39c57a46bb81ce 0xace07382b28d8f 0x31fa36ac0e71cc1 0x39c75d46e981ce)))))) (q (q (q (q (q (w 0x1bde07389368de7 0x92a34cc0e70d31 0x39c601424b81ce 0x1c4607388828e1b) (w 0x34e238fc0e71101 0x39c75f473f81ce 0x1276073849c8e8f 0x29623a4c0e71dad)) (q (w 0x39c755474f81ce 0x1d8e0738eda8eab 0x3c7a3b4c0e717b9 0x39c793477581ce) (w 0x1dfe07388d08efb 0x29923c0c0e71e69 0x39c655478381ce 0x1f5e0738f128f0b))) (q (q (w 0x29fa3fbc0e7133d 0x39c47c47f981ce 0xbe607382f88ffb 0x3c422bac0e70ae9) (w 0x39c2d5480181ce 0x200e0738ea88b57 0x2802420c0e71545 0x5c66b40e781ce)) (q (w 0x21c676184fe90cb 0x2baa440c7010879 0x4fc74047398e72 0x221649784469107) (w 0x5aa443c31f088d 0x31140f848a18032 0x279441e48a383de 0x29846e648a586d2)))) (q (q (q (w 0x4fc29c48a781fe 0x22c61bb8918915f 0x1b62459caff0e45 0xb9a236c46d08e6) (w 0x3cfa239c30b1202 0x121c183827703ee 0xe542d848b58612 0xf7438c874d074e)) (q (w 0xf4c25f83a69183 0x235e25d89fe91a3 0x365a473c0b10201 0x1c6417348ef819e) (w 0x5c40ef48f38cd6 0x10c402a86ce91f3 0x240e33a81028863 0x542482c94d074d))) (q (q (w 0x15407f415191f2 0x19d427340558152 0x2dc2485c10511f3 0x139c20186cb0ee6) (w 0x13aa48bc2ed059a 0xba43aa492b927a 0x24be16d84868eab 0x231a49bcd830939)) (q (w 0x194161494582be 0x219404e49498466 0x8cc15c8b00929b 0x257e06b8d0c8467) (w 0x152a46bc2c511ad 0x178c512496182c2 0x161c2cf869092f7 0x26461fd80ec9303))))) (q (q (q (q (w 0x11324ccc3d1076d 0x1474433499b87f6 0x27061058792933f 0x274637886750201) (w 0x1e4a4f2c90f0d7d 0x1a0c3d449f39472 0xac2500c79513f3 0x1e4a158c1bf036e)) (q (w 0x231c3c94a0591ee 0x28763a889ca940f 0xee250fcd190f25 0x5fc3c949d193a2) (w 0x28b62018b5a944f 0xe62519c8dd0f45 0xfec223439987f6 0x1e0c453881a9473))) (q (q (w 0x229e20186c08f07 0x12ec1d34a49860e 0x293610982f49497 0x142a52bc9271bd1) (w 0x11a42254a5992e6 0x28b44b988e094cb 0x131c05a48e18a16 0x1b1e26386c6816b)) (q (w 0x111a53bc1171489 0x22941dc4a798e02 0x29ee63e84ea914b 0x130c2268e091d81) (w 0xc8418c894f098a 0xda439384eb13ea 0xfc082431987f6 0x4141da844694ff)))) (q (q (q (w 0xdf425c4a83889a 0x28a6514850a9517 0x1e4a546c4c105f5 0x12ec07a4a919be2) (w 0x28245d64a97858a 0x2a7e3a1850a9413 0x2a162c884031509 0x22860f888a103dd)) (q (w 0x9aa551c06f0479 0x1902553c4e70d5e 0x6a40614aab848a 0x2ace1ed82e68187) (w 0x286a55ac1631d29 0x5e458b4a1b8272 0x2af637784fe956f 0x1132514c3691451))) (q (q (w 0x2b0e1fd8abf86d2 0x2b1e40588071022 0x1fa43f78ac30fe5 0x24ac3144ac38fca) (w 0x2b5e1c483709597 0x1b62573ce950f25 0x203a574c45d08c2 0x2b3a577c81513c6)) (q (w 0x2bd64638a35003a 0x18aa57cc1b9156d 0x220427f4afd89a2 0x26e2581c31f15ff) (w 0x5dc00581b9049e 0x2ac18580550152 0xb3456540558206 0x93e2f1864e82ef))))))) (q (q (q (q (q (q (w 0xf2c1e683571429 0x36606c84b486af 0x291a02ac055060d 0x2dec0b08c090a4e) (w 0x32fc2754acb8352 0x2c5e089847c960b 0x209254fca9f0afd 0x44c3ee4b1b84fe)) (q (w 0x212c05f8822964f 0x2cbe2f185cc9657 0x1e4259ac20103bd 0x243c7a14b3f8206) (w 0x2d2e1058c4a9693 0x2d3e6de89270d89 0x10f42238423080d 0x189421785f096a3))) (q (q (w 0x100c3b982cd02ee 0x129c71a8e8c8be3 0xf45a9c9b71156 0x113c164827b006e) (w 0x100c36083090616 0x99c152830696b3 0x21f20b7c16f02ea 0x2fea5adc0d70f16)) (q (w 0xdf443b406380c6 0x114613e845096d3 0x231a578c46915e1 0x2db60d481f102fa) (w 0x3a025bbc03f0779 0x2ee25bec1f70402 0x3a743cf4b8d910a 0x3d4c68b81ee972b)))) (q (q (q (w 0xf6c35c4b9b844e 0x32fc4fd8ee0973b 0x20b45e58826973f 0x20ce4148833105e) (w 0x112a4b5c96b10a1 0x22ac37f80350cca 0x11943fc80c1089e 0x1ee43f48837108a)) (q (w 0x2c7c3f846659b06 0x1f925d1c7ef0fca 0x11944008513134a 0x2f666c187ad0fe2) (w 0x1bfc2518dad0895 0x8045074bdd8182 0x1efc1e88f2b17c7 0x11941e783cd06fa))) (q (q (w 0x2bc4b98bdd1a7e 0x2f64455855f0a16 0x5c317879b1e06 0x360c00f8099010e) (w 0x300e3cf8ba10126 0x3c0c5ee8a0f1a89 0x25cc1e885b10f86 0xae4119850b05e2)) (q (w 0x1e6c43287a503ee 0x1e4c463862f1c52 0x9cc11a8c03197e 0x26404380170126) (w 0x164477542339742 0x3c0c1ed8d1d0b62 0x13fc47f850b12e6 0xc644294865997e))))) (q (q (q (q (w 0x21943f58857108a 0x152c060875b1066 0x38a43d2852b03ee 0x1e6c65f88c71316) (w 0xb541448e7690af 0x80451688ab05b2 0x211442a81170eaa 0x219665f87eb0f76)) (q (w 0x2e4546864515d1 0x1996332884c941f 0x2a3479583dd141d 0x23fc4558665115a) (w 0x3c0c227803509fe 0x21947818bd9197e 0x18bc3cd88570f26 0x2413982a30426))) (q (q (w 0x7c04c8087002e 0x2e8404982350466 0x1fc427d85ae8467 0x213618f8a388ccb) (w 0x8ca42bca590b65 0x326442442338c62 0x22b617484fe90cb 0x22b2507cf2b10a9)) (q (w 0x1e0441448819102 0x296675b83089473 0x1faa5ecc2011061 0x25545bb4c039a56) (w 0x130441449559006 0x309601f87ec96ef 0x1faa622cc030c55 0x369c5824c499156)))) (q (q (q (w 0x1fce3f987ed12d2 0x161a1d1c3a30791 0x10ec20e49698352 0x236647c88d898a7) (w 0x38fa62fc34d168d 0x318611a8a4700d2 0x3342633c3630e11 0x31de0b08cc315a6)) (q (w 0x242e07d8cfd1215 0x23ea63ec4650879 0x270c66a4c7f80ca 0x5843c94c958f22) (w 0x325407d8cbe9933 0xf3c1cb83cc992b 0x32c6692879a9957 0xc5c65bc3f30375))) (q (q (w 0x178446d86fb1bde 0x37dc492813d0d82 0x1f7c16282df05ba 0x1f34091823505f2) (w 0x3b8c3da828d0496 0x18cc415882708c6 0x32e664a862f106a 0x33c51885831081)) (q (w 0x1f94293849d1052 0x62400f80930a92 0x36640918c9502b2 0xfcc6748828893b) (w 0x26ac6f780af019e 0x35fc24e82a104ba 0x92c3e68cb91b32 0x3b8c3da8123051a)))))) (q (q (q (q (q (w 0x20ac64a882708c6 0x127631788350c66 0x104c6934cb98132 0x144425d84c11052) (w 0x92c3e687df058a 0x144664a8475051a 0x32e4288808b0f69 0x18cc4158835093a)) (q (w 0x367c3db449d8c5e 0x325a288c62f1a86 0x1f464982771e06 0xb140b0808d16f6) (w 0x149463047df9756 0x11143ef89b51a42 0x367c3e247df846a 0x276c048879b0fbe))) (q (q (w 0x39c288862f000e 0x2492288c79f0c5e 0x276c5d582c508ee 0x48c23a828d000e) (w 0x1e7c288862f0f52 0x5c2dd898288ef 0x14460b283390a92 0x48c3c680811aa5)) (q (w 0xb9c45988cc8fbf 0xf341e783d10b06 0x21c04c80170f6e 0x1f7c00f8d9904ee) (w 0x18bc6bf85110a4e 0x18cc24e879f08ee 0x185c2b84477992a 0x127646d854914aa)))) (q (q (q (w 0x3664288c5271bb1 0x229e45383048fbf 0x24c4a6879313f6 0x160c46682c5010e) (w 0x22ce6cc8277000a 0x22cc3ef81650939 0x8d41e683cf0132 0x12766cc8dd9003e)) (q (w 0x185c41a84690fed 0x376429385490a9a 0x1ed44138277192a 0x20b457888348fbf) (w 0x70c09e88db052e 0x2bc5188bab1356 0x233c360866b14ee 0x45c3ef88c70f26))) (q (q (w 0x24c3da88270fca 0x8d464a80870132 0x5c6cc8277003e 0x21459a47df9062) (w 0x332412e818f14da 0xb1428d872c810b 0x21409e8f231bb2 0x9dc64a88350a9e)) (q (w 0x1f32042c201105a 0x34fc1258ddb05be 0xa64415813d18ba 0x21431882930c32) (w 0x20c46cc8277003e 0x57c3c98159027e 0x5c24e87df02ca 0x5942888477192a))))) (q (q (q (q (w 0x366400b849d0fbe 0x3602042c477192a 0x1f920e1c9490386 0x12b43f844779c5a) (w 0x291c6ec8e00893b 0x160c02688c48a23 0x2b2c0ad81ad009b 0x25240468a4116f6)) (q (w 0x324c12f81c3027a 0x18663a28511000e 0x1360d685250099 0x1cb633586c1060d) (w 0xcc5fd8111167e 0x17ec189804d1366 0x9dc138861315aa 0x70c12f8e790c32))) (q (q (w 0x2524032808d00be 0x144452080071926 0x2143cc8745058a 0xe4a026c235192a) (w 0x1e7c3c6878f08ca 0xadc6d9405f8f36 0xcdc1bb83ce810b 0x118c17d41c38092)) (q (w 0xe4e23182e684e3 0xa5c119c23304e9 0x80477d451182b2 0x1f360d38cac8c33) (w 0x23223efc2f71005 0xbac53b480385e6 0x232617688e69167 0x2cd2228c11708a1)))) (q (q (q (w 0x32ec4b448e785d2 0x1cfe176873e9293 0x1bca17bc2f70efd 0xbac58b46f385da) (w 0x5de17681768eff 0x24da32ac2e90ca9 0xba4764493781f6 0x240e1758902929b)) (q (w 0x40a536c2fd1cf5 0xbe243fc2eb10fe 0xbcc34b42f98bfa 0x1a5e08c893685e7) (w 0x26b249bc1a91301 0x17f43b442eb85d6 0x73e0e785a08ed3 0x6324c0c0491be1))) (q (q (w 0xccc47149ad802a 0x112c74b879e8667 0x250e4a1879294ef 0x3c6a0a5c4630295) (w 0x238c68981870092 0x52c3f54acb8672 0x2c5e13f87e095e3 0xc1c59ac90104e1)) (q (w 0x255c3c94b3f8fd6 0x325e7418de892af 0x30d2656c1f71c81 0x246261ac13d1a96) (w 0x3c8462e487390e6 0x31e463a8ad3066a 0x21dc5fb83ca9233 0x2fde1688c6a90ef)))))))) (q (q (q (q (q (q (q (w 0x20da4ccc3631331 0x229645283bb1dde 0x1f3a0a9c1530f25 0x128a3e7c51315fa) (w 0x9bc2ee4c6b9d36 0x119426087b89973 0x22b265dc2e7074e 0x168c5644cc98ce6)) (q (w 0x1ecc146882499af 0x33a614184d299bf 0x1f9441480bf102d 0x2afe05f8abe99db) (w 0x177a677c5110279 0x13a679c4170472 0x23e40804cfd800a 0x311665a8c449a07))) (q (q (w 0x20ac42987c31451 0x90c4c24cb5908a 0x342e00886368487 0x3bda686ccbf10bd) (w 0x1fd207bc11101ee 0x2c6c4024d0f962e 0x204c13f886a9637 0x1fb469d87f49a23)) (q (w 0x348e13c8bc69a2f 0x402692c27f0d89 0x31143f548f391e6 0x34e66f387ea988b) (w 0x1ed26a0c28d1459 0xfc4184d638c22 0x8e47184d838fe2 0x6ee18f81ba9b0f)))) (q (q (q (w 0x16cc2d783db1dcd 0x12dc64684b89b13 0x1b463688734991b 0x362e46380d10e95) (w 0x20c26d0c9790835 0x3b7c3cf4da79e0a 0x36c601983bc9b5f 0x2fa26dcc3db1045)) (q (w 0x143a5f4c413151e 0xf5c6ff4dbf8716 0x67a6e1c2fb05ce 0x67e15782ad0056) (w 0x1c4a072c34b01c9 0x8ac68c4dcb872a 0x2bba115c7051b56 0x27844334aef9012))) (q (q (w 0x1f6c27c49e19022 0x34661b483b88fb7 0x373618f851d1541 0x1c326e7c199105d) (w 0x312c3c94dd18332 0x375e13e87b89897 0x1ee26a5cd4b0f25 0x300641b884f1802)) (q (w 0x15226edc01f0679 0x377e0ad8b7b0312 0x16c26f3c32116a1 0x37344234def8402) (w 0x20de4278849106e 0x14ca45ec8bd17e5 0x45c3c640138026 0x7340e288cc97e7))))) (q (q (q (q (w 0xe9c07282fa838b 0x224c23084ca839b 0xa343d544cb874e 0x306472a863e9127) (w 0x15e26f8c27904f6 0x14d21c8c3890722 0x14026fbc17b02e2 0x14063c88d53022e)) (q (w 0x2b7a700c52500d5 0x9944744e09959e 0x100c34a86e90d82 0x207a708c2cd0332) (w 0x204270dc8210a3a 0x118c2894cf999f2 0x38c6010898a9c5b 0x38e602581f511aa))) (q (q (w 0x1e4a720c34f0861 0x1bbc1de41e983d2 0x393e02487929c93 0xdd272ac8e51469) (w 0x27ea1bac02d0712 0x29c46a94e5987da 0x1632538c1111b5e 0xcca465c5851196)) (q (w 0xc0470c8e170a9a 0x1dcc3cb8b71058a 0x245c360874d0eca 0xd0c75987a90806) (w 0x3862199cc1d0976 0x1d943b98b710602 0x153c20186c10e9a 0x2b845348cc49cc3)))) (q (q (q (w 0x331a534c923065a 0x1af40f187a3027e 0x14845348799193e 0x15342ad8ae30e56) (w 0x247c3a183051c32 0x142c360874d0eca 0xccc3c9886f0806 0x30741a18e610f42)) (q (w 0x1e9465f87a91d66 0x138427184bb0c66 0x3bc6a984db0f3a 0xfa428c43338b86) (w 0x18545fa44918922 0x34b418a44e18a82 0x238c3c944e3985a 0x103c5c08b8e8c2b))) (q (q (w 0xfec05f844c94d3 0x2516024894495c3 0x26ac06780ef1459 0x7cc0fb82771366) (w 0x11ce14684729367 0x2e3e3de886110a2 0x219c3df847310a5 0x354c69e8b8f0daa)) (q (w 0xf3c1e883ed06c6 0x844043801f05e2 0x68c0c78c950272 0x1240f981f71d2a) (w 0x1344a2852b17d6 0x11ce0af8233075a 0x1245c7c01f079d 0x1ef46f68d40983b)))))) (q (q (q (q (q (w 0x16cc6bc86d510c2 0x1d3404382f107a2 0x4f410587a50806 0x68c0c78c9508e6) (w 0x1240f981f71d2a 0x1344a2852b17d6 0x1e9c0af8233075a 0x32544d98c1d06c6)) (q (w 0x134024815f0126 0xdc2239c79b075a 0xdc61c681bf0dca 0x14740a882d70fa9) (w 0xa40b883710af6 0x139c34d81e10dd2 0x92464a850b0e86 0x66c6fb87a08053))) (q (q (w 0xaec10985d107fe 0x1cc4014818f0aee 0x92427589bf0a16 0x325442f82c5145a) (w 0x2f82014c0ef0f4e 0x63c0cd82bb07fe 0x1cc428e86d51bee 0xb5e27589bf0a16)) (q (w 0x9243cd87a70f42 0xa442f82c5145a 0x33c06a879b01de 0x1e9a014cc950932) (w 0x6c43cd815105ae 0xb1415f818f035a 0x98c516885f0492 0x6c6273869b0f26)))) (q (q (q (w 0x136c25a8c5317f5 0x6c40888d5301de 0x3234049836306ee 0x2fac00482630052) (w 0x325423987930a56 0x1e42014c3ad009a 0x33c06a80ef1156 0x6c664a8c8d015e)) (q (w 0x29c42c98c150eed 0x27641e087a90842 0x153431985c10c5e 0x15e40eb858f0a6a) (w 0x14740d883630daa 0x27ec0fc87a70f42 0x139c365802903ee 0x2fac28587430e62))) (q (q (w 0x325423987930a56 0xa63d183ad009a 0x2bc0d8cc951155 0x323406780ef05af) (w 0x134014879106fa 0x1c22014c093075a 0xdc642a885312d6 0xa21c6c2db0fa9)) (q (w 0x185c1194029800a 0x21ac23484f68843 0x1f0410988691096 0x27ec04388db10ae) (w 0x15341e885bb1172 0x1e6c71d81650842 0x146c29589450f26 0x325419c8bf117d6))))) (q (q (q (q (w 0x11ce01483ad009a 0x13de2b685110add 0x15b63ce8e730f51 0x16ec27b456f8f4e) (w 0x5c00f83cd06ba 0x17e430d44f788e6 0x5a44b88979044e 0xeb402685110c62)) (q (w 0x89e00b801f079a 0x13ac4df856f0f35 0x89c1d6804d192a 0x25140b4821309ee) (w 0xf3c0148cab0706 0x5a62398017003e 0x8340b481591359 0x32ac1c1894509ee))) (q (q (w 0x5c00f83cf0052 0x9d40c68ba482b3 0x16fc3e6801d002a 0xf341e7838302b2) (w 0xa400b801f1956 0xeb402684730a52 0x7c4c5415989ee 0x636024894502d3)) (q (w 0x354a106ce9715b1 0x8343ce42278126 0x18cc31782270f3e 0x26f468b420d992a) (w 0x1ea414e87a089ef 0x1d343b283050f4a 0x27ec27384030d96 0x18c4113429d992a)))) (q (q (q (w 0x1e4c4fe829d145a 0x56413b820d031a 0x11cc0148c950f36 0x21841c988508053) (w 0x27f451641599076 0x1f1408b87f4831b 0x57c0148ce0841b 0xe8c018429d8092)) (q (w 0x3b4402f8443073a 0x7c09789df05c2 0x325414e8185147a 0xa44e58cd1000a) (w 0x1240af81f303ee 0x12410881f280bf 0x3344317815f0272 0xa402f804902be))) (q (q (w 0xde453e405f810e 0x207435d8854825f 0xb860148796853b 0x1fc459588b30f81) (w 0xe4e16682ae86f3 0xe8e23288ab0f59 0x325428983d11389 0x1eb46098ae88887)) (q (w 0x283c23283a31182 0x5c22143a38806 0x1e6c00482fd0746 0xe8e0498087192a) (w 0x7e460f8e4b1489 0x217c3e087f103fa 0xe8c27386cb0eaa 0xb840c6829d0126))))))) (q (q (q (q (q (q (w 0x19cc043879b0012 0x325402f8793115a 0x1c04225405f8052 0x1b1443c8a6085c3) (w 0x110e00b89c48747 0x18bc318809900bd 0xc1c0fb81d280bf 0x89c02f41d38616)) (q (w 0x35c7b0405f8c62 0x1945454473800e 0x16a40bb451180d2 0x30aa2b7c9130c56) (w 0x1e4a2bbca3518c6 0x277c6d045f99a12 0x185e3178631079a 0x3532372cae315d1))) (q (q (w 0x28b23e2c1f70402 0x238428948698402 0x2e32459c20105d2 0x150a470c3170066) (w 0x2b4c0f989458b7a 0x28dc560497182c6 0x2a3a4d6c06b0832 0x7464549b399ea)) (q (w 0x2b4c0b18e0c937f 0x150c0c48d70938b 0xd840c585708313 0xc2c64b8bb88317) (w 0xd8636586750d5e 0x28f625d8c3312e9 0x17b426984290c45 0x1b041828ae30db2)))) (q (q (q (w 0x16bc2ac84030ee6 0x18922f6c4030e9a 0x1dc2311c3050b4e 0x1816143828b0c0a) (w 0x1dc646789011565 0x224e449897b0f55 0x161a4bdc27f05e9 0x25246ba4a459e6e)) (q (w 0x200c7298e049293 0x148246ec19911ba 0x4d43668e5305e6 0x23740fd81ff0c7e) (w 0x31a2179c1991bd6 0x31e246ecc7108ae 0xc525d2cc75003a 0x31ec7904be19956))) (q (q (w 0x104c4d48a42983b 0x2f8619a8be09353 0x186a486c90d0749 0x26a406c4c1f9972) (w 0x147c2ec40d98826 0x190c52987290bd2 0x21424d4c36b06d2 0x388c4b04a539e1a)) (q (w 0xcc1dd4c2d82c2 0x214c3ed882a9867 0x318e260862a98a7 0x17142f8c7610be1) (w 0xb3c2bd82e5178e 0x194434587430b22 0xbb41668a8509ce 0xbb45e385f08ec3))))) (q (q (q (q (w 0x171476a85ae8be3 0xb3c2bd82e50ec2 0x1944345874312e6 0xb34542842f09ce) (w 0x16440bb838f05da 0xb3c1a68af6859f 0x1ae42d7827b071e 0x1b2c345897311d2)) (q (w 0xb34542842f09ce 0xb3e2c8817705da 0x169c2d48e210c01 0x17160ca8ce485db) (w 0x1e123b0c1a91291 0xf5c36c478588c6 0x11b42518513097a 0x252627f88ff11a2))) (q (q (w 0xa260fe82891459 0xee257bc0b91155 0x12d41b184bb120a 0x292c25849058972) (w 0x274433583630e32 0x274648280af0202 0x2bf4524866901c9 0x39626884ff0ff2)) (q (w 0x9aa334c2a71309 0x243c4644a4b8506 0x31e61ed8afc921f 0x98263dc4690879) (w 0x2a0a03bc0770536 0x934524426187fa 0x9365e38ae3150a 0xa6e571827f1491)))) (q (q (q (w 0x2ada541c01117bd 0x58417c4c8b869a 0x14440034c9782be 0x31661968c589973) (w 0x5f60c3817d0a91 0x129a668c1c91995 0xa9e4558a49054e 0x7bc6d58cd10575)) (q (w 0x11a44404cd182c2 0x17743098a0a9103 0x12dc46b82be8c27 0x1c242bd8363031e) (w 0x272c3c948d78b22 0x33862f18a849417 0x339a67ac2131b55 0xc0c2d94abd957a))) (q (q (w 0x34143c94d2d8c12 0x368628e86bc9a83 0xc5c662ccc50f4d 0x1c3418086e89bdb) (w 0x12f425f867e8603 0x32040eb82ac897b 0x6641594e05843a 0x85410d82f28567)) (q (w 0xacc34d8743043a 0x422159c4e70a16 0xbce26f84dd0912 0x2fa2636cc6d0f4d) (w 0xc6c3d34e1989c6 0x1ee4234884e8637 0x388621e844707f6 0x66a6dbcdb71155)))))) (q (q (q (q (q (w 0x1702711c21f042e 0x177c3d345a18b42 0xfcc28d85c90bbf 0x7ee0fd89b68b93) (w 0x1e9a21fc43f145d 0x28bc61f49b797b6 0x8e403585db15be 0x3c46808c4097b7)) (q (w 0x4ec06582dd00ea 0x217a03ac11101de 0x3c641188d3093a 0x1a040768773160d) (w 0xc0c3fb4b078806 0x1d342ac83d90b66 0x1a7470943d98806 0x2f1c18282870516))) (q (q (w 0x46f343058db2 0x340651a87929883 0x1f8a681c03f1a05 0x2fcc3c84de791d2) (w 0x35e66bc88629cc3 0x39a61fd85e30bb1 0x193a1c9c0bf0725 0x1132735c4c50b2e)) (q (w 0x982739c0bd06d6 0x2c3c1dc42618172 0x2cec2fb8dc0961f 0x87413c819e8bef) (w 0x252c3d34e7b82ea 0x104e20987a69297 0x1e9a118c2310f4d 0x176c3d345f58bea)))) (q (q (q (w 0x17762ee87a68bb7 0x1e9a292c5250f4d 0x170c29548e591ca 0x175e2eb87a68a57) (w 0x1e9a11ec5c30479 0x10343d3440b8816 0x104620887a6881b 0x107a20ec5c30839)) (q (w 0x10643d3441f8b86 0x105e20b87a68833 0x1e9a11ac2350f4d 0x8e43d345f38be6) (w 0x8de11b87a68473 0x14a2506ca0d0f4d 0x291c3d345298b86 0x28de51b87a6948f))) (q (q (w 0x1e9a560cac10f4d 0x2cdc3d34b3b9676 0x223e44787a6966f 0x1e9a56fcadf0f4d) (w 0x2cf43d34bd397a6 0x247648e87a6967b 0x1e9a5bcc5c316f1 0x170c5b04b6596ca)) (q (w 0x2bae57587a696c3 0x1e9a5cbcb970f4d 0x170c5b14bd597aa 0x301e60387a696c7) (w 0x2eba613cc270f4d 0x2fb43d34baf8b86 0x96612c87a697db 0x1e9a543ca870f4d))))) (q (q (q (q (w 0x30fc3d34c47988e 0x33ae2e18cea987f 0x33c2475c8eb0f4d 0x280c3d34cf18b86) (w 0x2ab655687a69407 0x1e9a6c9cd930f4d 0x36643d34d919b22 0x233646687a69b33)) (q (w 0x1e9a5bdcb7b0f4d 0x31a43d34bad975a 0x2efe5df87a698d3 0x1e9a6eccdd90f4d) (w 0x37ec3d34d219a42 0x324e64987a69bf7 0x1e9a554caa90f4d 0x170c5da4e3f9c7e))) (q (q (w 0x2a2654487a6976b 0x1e9a70ece1d0f4d 0x170c3b44e379c6e 0x37066e087a68ed3) (w 0x1e9a2bac5c30ae9 0x170c6bd4b6b96d6 0x35fe6bf87a69af7 0x1e9a11fc5c3047d)) (q (w 0x8c3d3406b80d6 0x385e70b87a68047 0x1e9a741cf410f4d 0x4243d3422f845e) (w 0x2d605a87a68213 0x2dba0a2c5c30289 0x28c43d34b6f8b86 0x2c062e18b009463)))) (q (q (q (w 0x1e9a4c3c5c3130d 0x28243d347398e72 0x25464a887a69413 0x1e9a663ccc70f4d) (w 0x170c5614bab9756 0x2eee2e18bba9587 0x20ca026c04d0f4d 0x1b1c3d348338b86)) (q (w 0x275e2e189d68d8f 0x1e9a3f9c5c30fe5 0x170c6464bd197a2 0x377e6ef87a6991b) (w 0x1e9a5f4cbe90f4d 0x361c3d34cf399e6 0x7160e287a69b0f 0x1e9a06cc0d90f4d))) (q (q (w 0x138c3d34e019c02 0x237646e87a689c7 0x1e9a60fcc1f0f4d 0x38243d34e559caa) (w 0x170e2e18aa29c13 0x1e9a4d9c9b30f4d 0x31843d343338666 0x26b64d687a69547)) (q (w 0x1e9a115c22b0f4d 0x184c3d34c619cba 0xbce17987a68c27 0x1e9a70cce190f4d) (w 0x17dc3d34bdb97b6 0x1e9e4378c888bef 0x35f2437c8d31045 0x30fc00348d38a3a))))))))) (q (q (q (q (q (q (q (q (w 0x39766e483709913 0x1f6e64a84c70fb5 0x2922746c41310f9 0x10b45164e9384fa) (w 0x142c28e8e1e9d37 0x3254416882f1c3f 0x2114231884e9d3b 0x204451488069d3f)) (q (w 0x3aae2a78d689d53 0x317e2d88c5f0b5d 0x366a4d2c0331349 0x200440b4d9b87be) (w 0x129a758c823103a 0xf40824eb5843a 0x3aee1878f169d73 0x1e4a75ec2c510bd))) (q (q (w 0x4ac2164ebf808a 0x2f0c37f80c09d87 0x363e6c787929d8f 0x248a764c2130bb9) (w 0x22f622c88bd0816 0x88a5bac4db16e9 0x1d845c14ecf8406 0x3b561bd8d949da3)) (q (w 0x1bda76bc5250ec1 0x18ac3cf4edb8066 0x3b7e0fe8e649dbb 0x68e09b81a31141) (w 0x9fc304888b060d 0x228638c83a69117 0x96612c806718d9 0x8f2764c5e11d91)))) (q (q (q (w 0xaf407a825700c2 0x36bc3158cb480c3 0x3d64ba8b95192a 0x129212bcc951969) (w 0x32d6763884f0506 0x1e52770cec70f71 0x14aa65acee1196a 0x58c6604ee18352)) (q (w 0x14aa660c005027a 0x24ec1734eed918e 0x3b6676c85d09277 0x3bbe022816303e9) (w 0x1e7a77ecd3f1055 0x18bc5ca4ea59d4a 0x3c0e73a88589e03 0x4f2782ceef000d))) (q (q (w 0x3c3600380d11846 0x842788c27f060d 0x7cc2a181870b7a 0x2bfa0c3c52b0096) (w 0x26ac12f861b08b6 0x55c6c08c111cf2 0x29e427f4e7981a2 0x32545678e7894f3)) (q (w 0x14f418b852b1562 0x14ac55887a9000e 0x1f3c3cf4187830e 0x27a426b8a690222) (w 0x262c03d8c7f00d2 0xd741e88315000e 0x61c2a08c391956 0x3254025852b1562))))) (q (q (q (q (w 0x2db47778f0c830f 0x12c0c387cf8352 0x7cc4a28e0c830f 0x3c424f4c52b0096) (w 0x9ac16286a70d82 0x27a409f87951b02 0x17f403d842d192a 0x34457a8c7f0222)) (q (w 0x270c3cd81870096 0x2ad47708ab0830f 0x3c120c3c187000e 0xfec53d49e99b02) (w 0x3445678a3496db 0x61c661852b000e 0x7ac7864a35808a 0x1160228a3502ae))) (q (q (w 0x292251ac97d0859 0x292273ccc95058a 0x43c0888c95146a 0x7cc0f88163056e) (w 0x25fc2164a35858a 0x1a45804ee1914e 0x28d40fb8ee09e0b 0x166a51accd5058a)) (q (w 0x27a2074c51f01d2 0x58c3a2459b8352 0x213c1098a5c93d3 0x15343ca87f7094e) (w 0x3b1c57f83170a8a 0x25fc21687b71dc3 0x166c2958cd50f36 0x29746668e209e1b)))) (q (q (q (w 0x3b8440484a70426 0x1e6c06086ff085a 0x2040958cfe999b 0x14ac66a8f0d199a) (w 0xda4427459b8b36 0x28d44f4859a999b 0x158c108459b808a 0x158e2958d2f03e6)) (q (w 0x63c31882dd01e9 0x18bc4a38c230e8a 0x58c4a38c0910fa 0x14ac697813d0ac6) (w 0x1142cd87cf030e 0x5847768c2c81eb 0x1e4c0c3804501ea 0x3d649589fe808b))) (q (q (w 0x387a0c3cb351e21 0x155c30445638b22 0x24ae0db81a08f9f 0x14624f4c4db1a4d) (w 0x118c2d54a3587a2 0x24341d34b3584fe 0x3254019844e921b 0x44407980ee99ab)) (q (w 0x28fe0348a3e81e7 0x112a67fc8691045 0x1e6c06086ff1962 0xfcc64a809d00be) (w 0x2767718a3f00d2 0x28fe64a8b231155 0xfcc591cc9514f1 0x32c622b83170f36)))))) (q (q (q (q (q (w 0x325472c8eb31459 0x32544d58db69a4f 0x4f46758a269b6f 0x1e3c6db82e31a4e) (w 0x2b45fd829f01de 0x12bc21d840d0a2e 0x32ac48d8e471246 0x5404f8443079e)) (q (w 0x29400b801f13be 0x18c43c8809d00d2 0x1e8477887a2853f 0x18bc1f84ceb8f2a) (w 0x5c6558443053e 0xc4404e80a5003e 0x1e8a693c069083a 0x1e4c4fd87a50d72))) (q (q (w 0x391e35c87a49b6f 0x325472381f71cf9 0x36dc3d183d1003a 0x3254693840d13b2) (w 0x7c22183d113be 0x27403480a5002e 0x13fc3808a769a4f 0x349c1f98c950f36)) (q (w 0x10dc5fd429f853e 0x4b43c144378626 0xc40c280f3015a 0x34140e0821101be) (w 0x7464a8d091d2a 0x3acc1354015802a 0x543c987951b8e 0x139c33986af0c62)))) (q (q (q (w 0x33143c8843b09fe 0xf3c1898383003a 0x106c052801f002e 0x1a46178ccf083e) (w 0x325404e809f053e 0x541f88442802b 0xc4c188809d014a 0x56034829f0836)) (q (w 0x27e3cf8e85074d 0xf446a984030e32 0x543198c950886 0x27403480a5053e) (w 0xf441b1890c802b 0x5c00f8443079e 0x4b603486a8815b 0x61600a80891681))) (q (q (w 0x2b20e0c089000d 0x1e7c3ce80ad8982 0x26e04d83f30b9e 0x616034809d030a) (w 0x26a14fce850c55 0x26e0e08069013a 0x1a40c2889913bd 0x18aa0c2c01508ae)) (q (w 0x32543cf8a3f0976 0x1c04485cf0f22 0x1a45bf83c907a2 0x1ea20e0c01508ae) (w 0x3aac2a685d918b6 0x1cbc3d18ceb0a3a 0x52449081490182 0x1e843ca84e70d5e))))) (q (q (q (q (w 0xfcc1f8c7930f4a 0x6dc659478388a6 0x7542bf85798af2 0x174410f821d0f46) (w 0x13ac3a080c10eb6 0x39f40fb8610921b 0x1ef253bc7bf1243 0x25ac53b851d1242)) (q (w 0x113c4558025121a 0x31d400480890b9e 0x1e540038c950a56 0x1a41f98c950f06) (w 0x7046048c7506c6 0x104c04e81850a56 0x110c0034783802a 0x1024034878313b2))) (q (q (w 0x275c3f14783802a 0x17442bf821d031e 0x13ac4b3875b0e82 0x1f843f787ed0182) (w 0x12bc6048c750f06 0x104c29581c106c6 0x27403483f3192a 0x1e8a0c2c185002a)) (q (w 0x26a0e0c7970566 0x26e0348015030a 0x262c0c2cf750799 0x26c00a8457025a) (w 0xe0c3b583f0825b 0x248c1f683e50816 0x32541f98185079a 0x274034812d1132)))) (q (q (q (w 0x26c00a845708a6 0x7dc6438d0c825b 0x6940188e7d01e6 0x10ec1f48a2103ea) (w 0x231c06f88c71246 0xf3465583cf13be 0x3964730883e8063 0x18c420186c1192a)) (q (w 0x2d0404480310f26 0x30240968b7f079a 0x115c04e8069192a 0x21a200ac09b002a) (w 0x269a018c7f11a1e 0x27600a809b80d2 0x23ec00384af171d 0x1a404e841f0a2e))) (q (q (w 0x280a06fc0150096 0x286c2c181a90476 0x39f40fa8a2b1316 0x1a40038c09003e) (w 0xfb431880150096 0x37e49180df081a 0x1abc226899504d5 0x10b427f84e70e1e)) (q (w 0xe0c0038cc50102 0x2bc08683cf06c6 0x1e5431880dd086e 0x10ec1f2806907e6) (w 0x325406f8793002a 0x145c6048923081a 0x37418b8a7881bb 0x102c3cd83f3192a))))))) (q (q (q (q (q (q (w 0x47441f40dd9246 0x13fc360870f089a 0xf3c05783630806 0x11c6ee801f186e) (w 0x145c31880070102 0x1a41f9840d01ba 0x1e4c00a89231cb2 0x107a06ecc9501be)) (q (w 0x1a46ee809501aa 0x37400a8069000e 0x273c57d40df8a2e 0x1a427386af1922) (w 0x1e543188c95002a 0x2d0206ec0dd01be 0x2d0206ec0dd0886 0x37600a80dd0126))) (q (q (w 0x333a06fc9c30029 0x3743cf40f38956 0x112c1e8893a821b 0x1e6c05087b70886) (w 0x37c06e806907e6 0x43431780150136 0x4b646a87928137 0x20443df827d1459)) (q (w 0x391c43141858d72 0xf4464a89fb030a 0x1e475e80f8830b 0x286c1ce89790262) (w 0x23ec73e8cd303ee 0xf340c287931c4e 0x7407980dd192a 0x28400f8015008e)))) (q (q (q (w 0xe0c257809b00d2 0x106a03cc0df013a 0x1ee204dc31306ee 0x1c6437d80a3015a) (w 0xdf41e683d11976 0x11c00f809b00f2 0x43404e879b0142 0x37c00a806907e6)) (q (w 0x176a03cc01512fe 0x263c1e7409b8426 0x5403c8cb100d2 0x1a430b87b680f3) (w 0x25400f804701ba 0x1e7204ec0150102 0x253c08780af089a 0xfcc04e844b0dfa))) (q (q (w 0x1e43cd80470222 0xd8c1c18015012a 0x274257810e813b 0x11c00f83cf1956) (w 0x1e408880151682 0x1e66e386e8802b 0x27622a8481117d 0x1162051c01517fd)) (q (w 0x7b43c940ad802a 0x37e64a8cb481bb 0x108c02d8af3080d 0xf418f8b0314f2) (w 0x3ce22788ab004a 0xb1417f8a4d0579 0x4364a082f481f3 0x292442f842f1bf1))))) (q (q (q (q (w 0x2aa098ca8501ea 0x6161c780a91c82 0x8ca0d4cb0f0775 0x2b42159c293003a) (w 0xeee244839d802a 0x12468985bf1305 0xfb656a85dc87cb 0x138a1f8c2cd1e21)) (q (w 0x1fea203c525170e 0x110470c441f9766 0x2cdc5a18d91062a 0xcd420f44378a4a) (w 0x303220fc37d073a 0x12141ce443b836a 0xe7461389188883 0xcdc45f44538a4a))) (q (q (w 0x2b3c4a840498092 0x11562928ab1002a 0x12162928ed704b1 0x12d2255c20b03e5) (w 0xe722dfc37b14ce 0x32b4081461790e6 0x1bf636586750616 0x1dae0af8b931eb1)) (q (w 0x2cea159c2b319dd 0x301c62e83110836 0x1494319863109c2 0x31723c1c005198a) (w 0x1494662863309c2 0x161c0f583cc90e7 0x2a1c575837f1532 0x15c445c830f0622)))) (q (q (q (w 0x223c0c186330c62 0x1e0c2928c71198a 0x4ec501418390e6 0x2a8c00381ab046e) (w 0x1e0c2928bf518ba 0x18cc662818302c2 0x8dc00348738c62 0x2a64575489995be)) (q (w 0xdfc271859d117a 0x21cc4a58a891936 0x1e0c0c188990c62 0xdfa0c1c525111e) (w 0x326c5448315065a 0x35c22cec1830a4a 0x14942d181370e96 0x252c20886330e97))) (q (q (w 0x14942ce81831936 0x3b4463447838c62 0x4dc6b8857104e6 0x326c4a586330b46) (w 0x14942ce8adf0622 0x34c23c1c7830c62 0x168c0e581f1026e 0x8dc1bf83c50c66)) (q (w 0x326c544894b0f06 0x167456f83110306 0x2eda0e5c6310a4a 0x105c00341f1865a) (w 0x18c459d8d350676 0x7c4564830f06ff 0x7c659e81830a4a 0x8c46998c350355)))))) (q (q (q (q (q (w 0x23940038631046e 0x2b2431983c50672 0x7c4188831315be 0x72c0c18525167a) (w 0x7c63198a868357 0x72c0d585810626 0x8c41bf81828463 0x160418781f086ff)) (q (w 0x17ea0f8c1cb0356 0x2a8c0b381390c62 0xc5419c81eb025e 0x21dc292833515d6) (w 0x16040c181f106fe 0x4be11881cb0356 0x59e09c856b0bf5 0x150c0b387391ae1))) (q (q (w 0x2e1c19a812f15d6 0x8c40f8831506fe 0x60c0e581ab038e 0x2f4080412f8a4a) (w 0x55c2554167806e 0x6ae44e8a8c8307 0x1d9a0e3c9cd045d 0x1cb407f41cb96ee)) (q (w 0xa547308a4883e3 0x24246cc813d04ee 0x233416282dd05be 0x1462118c0c7197e) (w 0xd6c717437f89b6 0xbea1adcb0b06fa 0x30946e244ab9202 0x167671b87928b03)))) (q (q (q (w 0x9b46f480250485 0x19d435786bf1772 0x17ee7528ea68b47 0x1e6a396c3dd179d) (w 0x1d9e18b83350e2e 0xd7e1ce835f1761 0xa240fc82450c8d 0x18444a484a71492)) (q (w 0x280a3c1c12304fa 0x382459d48738a4a 0x208a43bc525082e 0xfc6409886b07e2) (w 0x22664188ee910d1 0x21a245cc6830f29 0x344413548bd9d66 0x192c45e881305a6))) (q (q (w 0x27ec34148bd8182 0x168a45fc86b1026 0x139c516803b03b6 0x3fa174c2e9089e) (w 0x2c82480c1031d42 0x118401280b90022 0x3b1c22788ab14f2 0xd1c303490d87f6)) (q (w 0x1e4a2aac5550a66 0x49c27849199b56 0x20ee529883a9243 0x24ee64a8e2d1069) (w 0x139a4a4cc9509fd 0x119417344e7992a 0x23e664a88f892f3 0x2af24c1cc950a25))))) (q (q (q (q (w 0x325428284bd068e 0x4dc10585a08a0b 0x16865b580068417 0x2bd2114c2291c05) (w 0x2ee435f8033015e 0x9a449980fe931f 0xcec6624933992a 0x69c4c349a7803a)) (q (w 0x76446449cd85be 0x13fc078870d0ce6 0x21bc3ec88230fe2 0x19f2078cc95093a) (w 0x194447e830702ea 0x157224ecc950d96 0xecc289473d8e7a 0x190a289cc9515fe))) (q (q (w 0xbd41368de5029a 0xf144e5486f992a 0x28ea464c96102c2 0x1ba2470cd6b11c2) (w 0x142c48f86491cde 0x45c5a74a21992a 0x32547494a2b84fa 0x299e28e8862949b)) (q (w 0xf4c18f850d0c55 0x19143438ae9029e 0x2ec01e85130c86 0x1bbc2af88ab089e) (w 0x45227fcc9509fe 0x21e45dc41159692 0x1e4a343cc951e22 0x6ac35f4879931e)))) (q (q (q (w 0x78e64a81e28357 0x77a0f0cc9503c1 0x32540f241df992a 0xc2e64a830a83cb) (w 0x3fa184cc950611 0x325408140ff992a 0x40664a81008207 0x9a2082cc950209)) (q (w 0x32541354269992a 0xc1e64a830684d7 0x9b2133cc9504cd 0x3254227426d992a) (w 0x11f664a847c889f 0x2492251cc950945 0x325452848ab992a 0x263e64a8a5a924b))) (q (q (w 0x2b62252cc950949 0x32542534a51992a 0x12a664a84a8894f 0x1c9a52dcc9514c5) (w 0x32542014727992a 0x134e64a84d28807 0x2ca2272cc9509c9 0x32540604a63992a)) (q (w 0x13ae64a84ea8183 0x27d2285cc950a15 0x32546af49f5992a 0x29e664a8b7094ef) (w 0x1e224c9cc951325 0x325460b4789992a 0x2a6664a8c14950f 0x313a564cc9517f9)))))))) (q (q (q (q (q (q (q (w 0x32544e44ad1992a 0x145664a85149393 0x17622a3cc950a8d 0x325431545d9992a) (w 0x13d664a84f48c57 0x37f2316cc950c59 0x32543274ad5992a 0x194e64a86528c9f)) (q (w 0x1ae256ccc951945 0x325442f46b9992a 0x1b5664a86d490bf 0x13ba374cc950dd1) (w 0x325412544ef992a 0x1da664a87688497 0x1df23bacc950ee9 0x32543fb477d992a))) (q (q (w 0x1fe664a87f88fef 0x16aa400cc951001 0x325441f45ab992a 0x3b664a80ec907f) (w 0x2642083cc95020d 0x32540a84991992a 0x22d664a88b482a3 0x2a9a516cc951459)) (q (w 0x32545a94aa7992a 0x15664a805495d7 0x2c0a127cc95049d 0x32545ac4af3992a) (w 0x5be64a816e95f7 0x21c218ccc950631 0x32545424871992a 0x2a7e64a8a9e950b)))) (q (q (q (w 0x30a514cc951451 0x325457e40c3992a 0x2c0e64a8bdc95fb 0x2bfa585cc951891) (w 0x325459f4aff992a 0x255664a8954961f 0x29ea590cc9518d5 0x325452c4a7b992a)) (q (w 0x23ce64a88f294b3 0x33a2524cc951491 0x32546f14b29992a 0x236664a88d8966f) (w 0x37c24f0cc9513c1 0x32541444b3d992a 0x2cfe64a8c528513 0x632434cc9510d1))) (q (q (w 0x32542b7418d992a 0x215e64a88568adf 0x232a311cc950c45 0x32542f648cb992a) (w 0x74e64a81d28bdb 0x38424d4cc951351 0x32540724b49992a 0xd8664a836081cb)) (q (w 0x2bda4e8cc9513a1 0x325463c4af7992a 0x2c1e64a8b0696a7 0x39aa5accc951739) (w 0x32541804b71992a 0x1ad664a86b48603 0x9325bfcc951a05 0x3254182424d992a))))) (q (q (q (q (w 0xa9e64a82a6860b 0x39a255ecc951579 0x32543d34b8f992a 0x2e7664a8e2c8f4f) (w 0x3382130cc9504c1 0x32543bd4bb3992a 0xf6664a83d88ef7 0xc214dcc950535)) (q (w 0x325474d4031992a 0x1e664a8078976f 0x2cd20c3cc95030d 0x32544454b35992a) (w 0x2f7664a8f109117 0x3ad22b1cc950ac5 0x32547634bf5992a 0x2ff664a8edc97f7))) (q (q (w 0x318a603cc951d61 0x325453f4c0d992a 0x305664a8eb894ff 0x387a07acc9501e9) (w 0x32543244c17992a 0x309664a8ea88c93 0x702453cc95114d 0x325467f41c1992a)) (q (w 0x292e64a8a4a984f 0x4c2079cc9501e5 0x325437e4131992a 0x59e64a81668dfb) (w 0xa7a0f8cc9503e1 0x32542d1429f992a 0x30be64a8ea68b47 0x1e0a2fdcc950bf5)))) (q (q (q (w 0x32541f84783992a 0x226664a889887e3 0x2db245ecc951179 0x32544804b6d992a) (w 0x243664a890c9203 0x402118c2311461 0x3b242534c358762 0x34461f4c3789a6)) (q (w 0x273609d89cc987f 0xcca624cd8b15e9 0x268c2cd433381f6 0x313e00a84b88b37) (w 0xaa618482a903c1 0x402629c0e70f3d 0x19cc365869b0552 0x354a154c8ad09ce))) (q (q (w 0x1d543d24c5b8c66 0x5ae09b816a98bb 0x1afa631ceb3060d 0x2c3c3fa4885910a) (w 0x24bc3e34b0f9a1e 0x2084692886698d7 0xf443154c799022 0x326e3808948992b)) (q (w 0x3bd2651cc870ca5 0x2282656c9490ce6 0x23845dc83d10cd6 0x1fac57e87c69143) (w 0x32c610f826c91c3 0x2be2659cf51000d 0x227c51683d704a2 0x46c5ce84d30fee)))))) (q (q (q (q (q (w 0x32d620984b495f3 0x9a42f2821f0d9d 0x1b3e67982588bcb 0x15e61b485791af9) (w 0xb8265fcd990e89 0x2ca425389490b8e 0x171c1344b298506 0x18fa667c27f0c16)) (q (w 0x217c51682d90516 0x334e20186c11532 0x3a42670c1f71459 0x33a6426831f170a) (w 0x28b4489863119bd 0x231c0f981f7010e 0x24c730815f002e 0x32a4078415f810e))) (q (q (w 0xab401582ae81e3 0xb441588628855f 0x112c6d682fa85a3 0x1b0436486fb11fe) (w 0x2c25f84308c53 0x2a417d82e7069e 0x1ab432f88ff0156 0x1d3c1348933004a)) (q (w 0x2f40c2434f8232 0x23c417d82e70016 0x19cc47f80ab01fe 0x29aa005c1190cbe) (w 0x89405e84bf0b8e 0x196c34f8637061a 0x15c21980710cb2 0x2ac0548353001a)))) (q (q (q (w 0x2612006c2470232 0x3c25f834d0bca 0x23c417d82e7017a 0x1984335872301fe) (w 0x9ac123800d0cba 0x1db435689bb0c1a 0x11d408c834f0016 0x20d414187b48017)) (q (w 0x15e2928c68801b 0x1f8a038c11b0fe1 0xbfc15640a98236 0x139c32586511b7a) (w 0x2742055c21d0182 0x1644514411987b6 0x6bc0b589ca830b 0xb6c072885e82d7))) (q (q (w 0xc7c724894881cb 0x1f046d38c7a835f 0xab61a88b46848f 0xc241858ab30492) (w 0x1732186c6c10e32 0x2adc304434f8a5e 0x16c40df830c86a7 0x308479f41bf8b66)) (q (w 0x240c391443183ee 0xf419183bc8867 0xd1c31b84bc897f 0x127c1db83b90022) (w 0x152a1dbc1670172 0x9aa19dc1650676 0x94c2ee449f8292 0x2b2c3c9425384ba))))) (q (q (q (q (w 0x14be141877484bb 0x9b20dbc1b71661 0x2741ce45c7827e 0x17963a88792813b) (w 0x39822c5c18f0b15 0x3d9c4284659812a 0x2a6054881c8cb7 0x7d227bc4f70fe1)) (q (w 0x19620fac1f3135e 0x321c3b140898112 0x197e22d839c8cb3 0x2fd2330c2cd0ca5) (w 0x139a356c76305fe 0x1c442a474f8d96 0x1db62f985dc8ea3 0x231e2f182cd0c49))) (q (q (w 0x129a478c6311aa5 0x2245ae49338426 0x188e3118608930b 0x1a4c2c9851cc1) (w 0x2264c2808f0112 0xea61d4827d04d5 0x1e4a4c2c0291be5 0xd1417349af98fe)) (q (w 0x13346ff8ae9087a 0xcc7a4826c9377 0x2746273844f0d5e 0x29ae00780110a8d) (w 0x2d1e015802d153d 0x13fa5aec21d04d9 0x36f413680b702e2 0xc7c41d44ff8d7e)))) (q (q (q (w 0x1c2e385879299d7 0x2932677c0f3108d 0x84c2e44cff859a 0x524745826d0b93) (w 0x2f0e5e1884e9a07 0x542289c513089d 0xb2447e4d058592 0x27164e2879291fb)) (q (w 0x1e4a686c13f1bd9 0xb7c1174af595ea 0x30c3f141c7838e 0x1fd418c88348187) (w 0x112a689c84f10ce 0x222432586ff199e 0x227644e82fa999f 0x129a693ced70f25))) (q (q (w 0x37544c14d31885a 0x113c01280110946 0x2524380844b0362 0x22d269acaff1a67) (w 0x10345e84d5f859a 0x20ac699843c9b17 0x34ce4a48af30e02 0x34cc416851310a1)) (q (w 0x36667658a4c9a67 0x1fb43f287890fd1 0x36d457f47e78fce 0x2fec51c4dab9a66) (w 0x1e4a51cc0c10dfe 0x9dc6704d079a0e 0x2236446884499c3 0x23ca17ec2fd1cf5))))))) (q (q (q (q (q (q (w 0x333c5e148f3815e 0x8fc79d4bc38dfe 0x18344548c80847f 0x143455c48a98a9a) (w 0x2ae668e83db063e 0xf6c22e84611b7d 0x36d6566831f1a3a 0x29426dbc46317f5)) (q (w 0x16ac3f84dbf88c6 0x2bca6eac7f51a1e 0x378e3cd88171032 0x21720d1c2090345) (w 0x3282104c82d1002 0x14345c2836d149e 0xc7c56683db1572 0xbf4362450d9a3a))) (q (q (w 0x1adc20186c11226 0x293e35d82fd89d6 0x30a55cc3fb1645 0x1afc56340c39a4a) (w 0x379613f82a6958f 0x214c6f6c2cd0261 0x300c2b74df190aa 0x37f64fa88349bf3)) (q (w 0x9c2470c77911c1 0x9c441a4b119622 0x3cc41a4e039a3a 0x34cc2318e0990c2) (w 0x38660fc849c9c23 0x3062334c2450cd1 0x18640f14e1f9532 0x327c485461983ca)))) (q (q (q (w 0x18ac1d8833e9c4f 0x1e7476981b09c5b 0xd4e16c83529c6f 0x19cc08084c11c59) (w 0x34944064e2d9292 0x38b440e88591c83 0x2e3c15880e89c8f 0x2afc2268365118e)) (q (w 0x2a407583fb017e 0x38dc044879b13ce 0x253c35b85a50a5a 0x3a607d8b05127a) (w 0x8ac292826f11d5 0x206443b800684df 0x223405f8a8d12e2 0x3a4292894911fe))) (q (q (w 0x253c074826f1c8e 0x139c36580fb160a 0x13cc20289f490ef 0x2a34412882104e2) (w 0x2fc05c88d10982 0x3a443b81b1111a 0x1e4a074c94911fe 0x3a607484f38abe)) (q (w 0x3a443bc0fb18b5 0x202c6fa843081d3 0xbac53a8a9904ee 0x23fc365889f17ba) (w 0x25242738913059a 0x21144f3881b109e 0x27b2074c0fb01d2 0x3a2218c815059a))))) (q (q (q (q (w 0x9dc67a40e98c66 0x19b435b83a30726 0x33b40d846b794c2 0x1e6a475c0e901f6) (w 0x36dc26084a30cbe 0x23ac3798825103a 0x3494403465f8c66 0x1292475c817106a)) (q (w 0x1e624f6c8251636 0x1adc3c940e981d2 0x37cc00346b78e8e 0x207440c8a8c94c3) (w 0x1ade35b8796957f 0x27643fd839b0b81 0x120424581f70a9a 0x22243d9830b0c1a))) (q (q (w 0x1c8c38e800b0d96 0x2e22d8a8d0496 0x2c6c00586331039 0x3aea005c825100a) (w 0xe6e1ce8bd716be 0xf9c245842d0745 0x18cc1ce84070736 0x197c1ce83350016)) (q (w 0x1902005c6b701d2 0xc2c17a8ee502f2 0x1b2c357888905b2 0x1c740c380b90bde) (w 0x13040d5814b0e46 0x1e6c40e8819157e 0x201458d8633104a 0x2c37986b70cbe)))) (q (q (q (w 0x4fc01986488017 0x1e72074c54b079a 0x244530400b8016 0x116c09f88a88297) (w 0x61e1ce8c751762 0x2e07d8c5b0015 0x2fc4a4870f1c59 0x116c1ce88188357)) (q (w 0xe8e2c1895c8737 0x209458d85ab1039 0x146c5c743e78736 0x117c36e4407847e) (w 0x2fec08283470022 0x139c33a8a7f1646 0x2524387844d0716 0x2fd21c5c99107f6))) (q (q (w 0xe2c3c9448184fe 0x2243cd852d080e 0x38dc3cb80bf0f52 0x26742b644078016) (w 0x2243cd8eb31b7a 0x101c3cb8795043a 0x16ca203c79d1c6e 0x382a186c3db061a)) (q (w 0x1bbc1db45ab8a4a 0x2524400862b0cea 0x18361ed81b109ce 0x2942320c2cd1491) (w 0xf9c411465f8736 0x1ade61d8a8887cf 0x139c34d81e1031e 0x21543c98201007e)))))) (q (q (q (q (q (w 0x4bc29285ab0c9a 0x2a1236ec11b01f6 0x1af45b3870d0b8a 0x1b2c05f8799059a) (w 0x3ec582874109ce 0x1ea429687a30b8b 0x101c3cb86dd0f4a 0x1b763ce800b1c6e)) (q (w 0x38fc09f800518c1 0x129c35782131bd2 0x4bc292894109ce 0x38dc0448795080e) (w 0x1e8c2e287a88ff7 0x1fec29687970f4a 0x2c71b811b0dba 0x4bc6a945c58f3a))) (q (q (w 0x1b7671b840701f6 0x178410980150bb9 0x2fc1668a850d02 0x1e943cb879d0f46) (w 0x1714203800b0dba 0x16f400f88e28017 0x9dc0f98229000e 0x58422786fd0066)) (q (w 0x327c22741f389ce 0x7ce07d81f30f26 0x101e1e984cd074d 0x191c236c46d1b85) (w 0x1ac4142c407050a 0x134432945c58432 0x244a36ec7cb190e 0x1bf601d8e351c3e)))) (q (q (q (w 0x1fee728899d04d1 0x1fea0f9c1f30f29 0x5e41a881b31bea 0x222c47a8ac91326) (w 0x178c0f9821d04fe 0x244c3d4852d059a 0x5e63cf85730f2e 0x1d9423882d506a5)) (q (w 0x2c6c20189ed1492 0x2f020f9c8250bc6 0xe8c11f43538b7e 0xe8e019803f0f26) (w 0x6c2186c74d0619 0xec164863f1c6a 0x113c3aa82870516 0xf6c45945bf90d2))) (q (q (w 0x2054527886a8ff7 0x22a630186049113 0x357a0bcc1790c69 0x2154471c2810d82) (w 0x1e4c77f844e91eb 0x2be24aec0fb04de 0x1e6c40c895d1636 0x2c29685a5086e)) (q (w 0x257640e882502f2 0x240c1b186f1195d 0x3ec77f82011196 0x20644c148cb87b6) (w 0x232c3c985ab090a 0x20744ae882307b6 0x12160bc85250016 0x1e6c3d484630a25))))) (q (q (q (q (w 0x232e0bc800b086e 0x1c64609840715d1 0x144c20181b1007a 0x25763cd8513889e) (w 0x2baa465c8cb0c69 0x80c1028037007a 0x1a4cecafb089e 0x23f41864a6197da)) (q (w 0x2674435430d8d82 0x250452448fd902a 0xb342af879304de 0x2a26465848502f2) (w 0x2032279c5ab09e5 0x2a2442a84f3133a 0x12160bc84851196 0x30846fa83450879))) (q (q (w 0x244c17582870e02 0xb345ce889f1886 0x13ce41a834588c6 0x1bec6e083f30895) (w 0x1b1445586c10bc2 0x1e4a455c463059a 0x22ac77484f304de 0x205c00584370f36)) (q (w 0x2b3c636426f906a 0x22ca21bc525134e 0x20ac279c835172a 0x9bc41885ab0f26) (w 0x22ae0bc84851056 0x201c12c8b350f35 0x20ac13788311156 0x5e42928485106a)))) (q (q (q (w 0x153430041798016 0x2c7465983d117e2 0x12ec64387fc84df 0x1e6c23185e304de) (w 0x2c3d4879f083e 0x2b2c65c426f82f2 0xcc1e888f2890b 0x31bc6bd89068c03)) (q (w 0x113c39f80330fba 0x20941be87930402 0x216443584850e7f 0x22ae13781790016) (w 0x113c459803310e9 0x18046bd48759046 0xaa41e88d368c03 0x21d43d282011166))) (q (q (w 0x12143c988ab06fa 0x21d6005817904de 0x31bc6bd89070fa5 0x113c3aa80330596) (w 0x1e4c43a881d10aa 0x5e41be826f090a 0x2794218426f8016 0x4543ee8bc1015e)) (q (w 0x216420f821d0f36 0x31641378825102a 0xb2e0bc800b06fa 0x333c420866f1649) (w 0xe6c402841f0f36 0x118c3fe448586fa 0x12ec43ac2cd1083 0x107c3cd8be51966)))))))))) (q (q (q (w 0x180425b48ab86fa 0x118c25d8b1d1966 0x22ac20f879b10ea 0x2c1be826f090a) (w 0x2d3a165c2cb02f2 0x107e40e880d1282 0x2282165c26f0596 0x2da425c803307e6)) (q (w 0x4543ee8b81019a 0x32cc25d86170f36 0x87439f8be5000e 0x209440a885910d6) (w 0xa04402411586fa 0x9c438c871d199e 0x12ec30b879b08c6 0x22cc45f448586fa))) (q (w 0x32cc1e88be50f26 0x107c1be8485163a 0x5e413782cb022a 0x380454541158016) (w 0x3d7c55880070832 0x2c0bc81150a4a 0x22b 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17531416866987303042629638),(5,1117019715812147231),(6,9150512885651294593079),(9,7261360160768925175141195976376392),(10,1728719),(17,995415378846400626),(20,963884132261617799),(24,74962256073004386170961950),(32,2877827193384122531846),(34,69823362131476081516896302),(36,8006855318471955570823),(38,102816619053134),(42,6491079259499060025380551220469770),(43,71032915243979706371031154),(47,136903090692231),(48,544750443698991235197847158899),(49,66498705523626005490778259),(53,124255217016946),(54,15033630753),(56,1080950779504500769),(58,842272646725001249),(59,75264635128894884081279129),(60,1035927973074952234),(66,8080525187430506422427),(68,1761313),(77,134155586125875),(78,1040449725315358862),(79,1585390228767113248),(81,118761685901513),(84,1008908581716049953),(85,517946396431958049),(86,118761685901510),(90,62678270173213),(96,420),(97,6490952957883332988625986540273694),(98,282277532887434866873424109578),(108,544759813907214513786699530354),(109,119857371906203),(110,792727004046802990),(111,74961444416261848979669079),(114,53328461668378),(115,1117019163707097185),(116,6125859696912937899834266526113839),(117,1117015863494377505),(118,50583642456090),(119,10604478497),(120,8855274911783164182575),(121,34458186293667916167774239),(122,62129588371516),(123,67707963312575267686416417),(124,93698650796005209822994463),(127,157232310509594),(128,1288047087694594062),(129,157232310509582),(130,157232243359758),(131,1396182411850997801),(132,69823546729544850863652978),(133,1630365194696343594),(134,767597786022712930380598886431),(138,74962071826276324028448799),(140,542281209981927381692559122446),(142,981870490875019297),(143,85772108308513),(150,8486322022506594091054),(151,1058472921126355058),(152,4427732050177400733728),(153,111234457600773039487164461),(154,222104838832168),(161,31131758528153741401669642),(162,1117005965138223182),(165,8634044614227892035759),(168,6125540257300004097690147737665578),(169,100616656707630),(172,871584749544235018415329902624),(174,1040455772025462919),(175,1058469619772547207),(179,10551947481160811274251),(180,1053962173464821895),(181,579425458483194356601214582918),(183,792375319070627035314632597536),(185,891425031574052344718489616454),(187,7248511035),(190,127006882013353),(191,1053944579802652841),(193,1085494515534733454),(194,508965587872505898),(195,4685796232328693161147684136353847),(196,9150666051479267647654),(197,136355549880457),(198,131953072734240),(205,32340684347767820887670790),(207,6368939076971017257972522568499240),(209,8892366574258851537069),(212,826971452515142071626267508750),(213,3579078221300412710943),(215,463918595677175822),(216,2147737626),(219,33853944816841031007166504),(221,12618036865563303231567),(223,560846487607681651636061303842872865718304),(224,8633913958152859410463),(225,8080642292017880490119),(226,842273747243212914),(227,6899870505871676227698),(229,39881383673102817684724572557071204399),(230,58491792259051910611248842437237645338),(231,130307833036989),(232,16108069005),(233,96722773211589328304013344),(239,1360113478899417126),(240,1360113478899417102),(241,1360113478899384334),(242,1360112928808026126),(244,97318255845422),(248,270246766115545114),(249,41209840848163606320439306712621916192),(250,833264898855452814),(253,2292058378761886241077369967296518),(259,4132304886632685076520),(260,72544035606949261717733408),(261,72846414752957380297089193),(262,1116979579208007713),(263,1013431422864801934),(273,34456378341592113233592338),(275,123157584338977),(276,6863017558367844589683),(277,8892371076209278574706),(279,6936818041063652671602),(280,842273747042017394),(281,1121499123901980838),(282,102816619585650),(283,100617327632498),(284,102816350888050),(286,819754100241612915),(287,614090803558139171936910303347),(289,34456525938062699905761286),(291,846823530906807084782120206423),(293,53332219985949),(294,15089945617879466836000),(295,66528171884636),(297,115461137539186),(298,103916131229862),(299,72544183262030423676157994),(300,8338914727845095194738),(301,33853944816841031007215656),(302,9150666051477992169518),(304,856757880895007686586643243027),(307,1396146674501828646),(308,170428060852274),(309,170428060852262),(310,170427993702438),(312,12987052816778924843040),(320,3383355),(322,871539107022875661303279779865),(324,25841274978329),(333,1842038771739328544),(334,8855446063958139985952),(335,119853277642784),(339,265743168031686687),(340,2176931999320511864846),(342,36271648864110448331882540),(343,1414163272303001611),(344,1414190210337841178),(345,1121499123834781831),(359,36271944034517133012926512),(360,14020939676883748233242),(361,8855473083357954695207),(363,10402136095),(368,235851150450770),(370,3959832618),(371,1585320401054597152),(372,282276625233717865230715060255),(373,4464548965583128100895),(374,2454458798287142560720491316052000),(375,11585037195888474431514),(376,114363102257287),(377,75264155662188648540119154),(378,1396146674501828639),(379,1734183115005916078094),(380,1035928528602734689),(381,1585320401323098144),(382,4243228550952982528032),(384,2176927492972508094490),(386,63145794518835847095676071233095958580),(387,175925887434784),(388,175925887369248),(389,175925618933792),(390,8356649896469834682729152777682976),(396,4243233072146943696927),(397,126034722989373092901904415),(409,9150580456140795289631),(413,1040455773166428295),(415,1558296054712582170),(416,579425459663930110100766834822),(418,36573585103538438516506655),(423,111829918476949987696984103),(425,581898317464849825274986209434),(427,995414828620832910),(428,127008761258150),(429,8855495625552529318023),(431,1040455773166624969),(432,15975272211790069760031),(440,896341132625904374340834295882),(441,15348200029416728420384),(442,32039854998553744164143110),(444,708174246064032567532456902743),(447,8302021240248908120221),(453,299616249887921613549110288410),(454,126454307012669),(456,1630361895557537869),(457,1414180314733232159),(460,12765664863547799822362),(461,74961924220789191112073274),(462,127008090284239),(464,10470228001),(465,337599989592382749747995478558539522498575),(466,1558296054712647754),(467,1585320401323032608),(468,1396234092655599654),(469,7600743172038122463310),(475,454664764074847113837390175494599036100635),(476,1504246261309063182),(477,1121523315238363340),(478,1504245711217672206),(492,4464621020979418177569),(496,3542153209056389070920),(498,1085494517682266247),(499,5030631862748202404108116278329376),(502,9150580471538992431218),(504,96723216235197071279128608),(507,34759827421229969580310534),(513,413),(514,2454453841690544221455374980022290),(515,1585320400450592800),(517,118211795902578),(518,120410819158130),(520,117112149532786),(521,120410953375858),(523,118211661160562),(524,120410684416114),(526,963886882650996851),(528,1121524412870746278),(531,8855419053355559501905),(533,1585320401323098192),(534,136351656902713),(536,94909827244530060749135898),(537,194065950040078),(539,1058472920723677298),(540,1103511116020621519),(541,32038784983802034270830602),(542,188022394642502),(543,136355885293757),(544,1121523315909517519),(545,13960339591),(547,188022327492678),(549,188022394642514),(550,1558295504352788506),(551,2147737614),(552,247724369865023502),(553,71032915266509249380204658),(554,1058472919918043250),(566,123323420545412667009138713),(567,1032514536947242088814227193882),(569,986391135013650566),(571,927828394858102817),(572,36271058496239748084465688),(574,3221487645),(576,66528171483191),(577,114856808120259114409836573),(579,1441214007192444960),(580,136903762043084),(581,119311441690777),(583,123709622419609),(584,8302025738900263403673),(585,1117015867454570701),(587,3984911101120263831612),(590,1072090530620873365907048841248),(591,1396172513092231215),(593,53332488683552),(594,66528171720760),(595,3758546994),(596,66524144877593),(597,1445708812874612768),(598,10469253151),(606,1747449987975569480),(607,12322888955435275247623),(613,1010265461108056599134906605597),(615,224858248552505),(617,66528238829624),(624,1080990919330308294),(625,1058472920589369458),(626,544999334170427496),(627,432),(628,34156139337732942140399648),(629,416),(631,63778184716348),(632,12987624806367529459744),(633,5030631860631917713608561459060768),(634,3579082725447983947802),(635,931005871798895143896989761566),(636,12765628834750780792858),(637,1080992564033462302),(638,1540287703315832911),(639,421997657215530296521655714769510531858463),(640,119310703116321),(642,117269752542751101043810383),(645,424),(646,263428914408203592401049964223101294572569326965227551),(647,6774587278111916776881606179225670),(648,129207314800787),(649,3579060206901903228959),(650,62129588469840),(658,129208120270962),(660,15436898419),(661,15705333875),(663,4464621029226359218201),(668,891425031574052344718489354278),(671,109416642166234889975349290),(675,517972787932479526),(682,113652235457531251960594505),(687,43433863675935),(688,1441214007125409839),(689,517976086736068650),(694,13651707627107141738546),(695,508960090381312032),(698,103371644007129452095668311),(699,8670811983992618975386),(700,60149737269758787654810196241998233606),(704,569514684466311547505743290383),(709,1062978719843958827),(717,614088081851533396103170089075),(718,9187537021624724111406),(720,1017933924590993522),(721,8782565635006407006921444039057414),(725,74962256311735307723989106),(735,4464621005034351755295),(737,950359589014364275),(738,3925094509587131752124828686922474286353809440),(739,170435509936178),(740,6644457523),(743,123155906756641),(745,1044962121572802695),(746,4169446096400049102880),(747,124808731189362),(748,63779392733266),(749,134155586650226),(750,134154512908402),(751,124258908258418),(754,87420973473838),(758,36574175493933735849885736),(760,36271980955053816499568689),(761,136905641074802),(762,136905640812658),(763,9150643533480057020530),(764,11812266030),(765,8265123213310039875616),(770,7708226809830834997905606192988217),(774,4169401059855294529567),(776,53330005327897),(777,7748465774756885626994),(778,1044962120431624238),(779,1040453024387555530),(780,91282754872004453815599118),(785,940948080690393990574039859256),(788,97024377391585950889074720),(789,53332488618016),(790,544999334170386520),(795,213856219643910),(796,12282224774),(797,11806425144171730042905),(798,218254266155014),(799,213308745809960),(800,3959881760),(801,222652312666118),(802,224851335921670),(803,224853617901608),(804,11142315338119445266446),(805,3449143),(806,1008919576832491553),(807,7785513052),(808,3547451),(809,66528171753532),(810,2213825487468602114080),(812,837732756569382938),(813,1035951070201561121),(815,5030609577711247799014534364479520),(816,66528171753531),(817,27202970889757340920266758),(818,111230030895630445860749342),(819,3416349),(820,4206132396422405898246),(821,3383583),(825,3514655),(826,3547423),(828,216057524879400),(829,218256548134952),(830,6368958884011645846577117779017768),(831,213310893555784),(832,32989308665882),(833,66524144861216),(834,3186983),(835,36573216047057574356574222),(836,3186987),(837,3473467),(839,3350827),(840,8855495625550381531290),(841,508965588342104106),(842,481918149437308975),(843,3579078225697653907481),(844,255041945181199821217651351566),(845,3547439),(846,4169455099202062680104),(847,3186995),(850,3350835),(851,3383607),(852,113811198722191),(853,4169211886128809115673),(854,517946396431884314),(855,3547447),(856,36269877760486248263516184),(857,3350841),(858,2213875027614258954266),(859,71032915316054894205812850),(860,62129588273200),(861,62126366777376),(862,13355951674954057736271),(863,10551929453568162258970),(866,175925820325920),(867,126037084249175721389563930),(869,3547457),(870,3187043),(871,8338914727844826472562),(872,2957639),(873,27506272503542194532073478),(874,517972787932512298),(875,222656742391880),(876,224306009833544),(877,3252585),(878,6862891423489994793018),(879,3318087),(881,297137346941367964621597106216),(882,3579069218500345569320),(884,26391433527334),(886,3481935),(887,3514703),(889,50031738748959),(890,3285329),(891,463901001410535438),(893,3383639),(894,792318197325614205942454509583),(895,3449175),(896,3514711),(898,1040432681274704047),(900,1630365194696540234),(901,1121523314097201198),(902,32989308600346),(903,3514715),(904,12987624804168506245152),(905,29017651170518961222123548),(906,3318109),(907,396364600662482975),(911,871584749913088801011032358944),(912,1824024375511933004),(914,1040455773166362759),(915,391858252860145695),(918,63140763971220427259786144653282779208),(919,3449191),(920,3481959),(924,616562451916671906465533198450),(926,15053047625036465766440),(928,3416427),(929,3481963),(930,12617998470),(931,409860004838113311),(932,544997681010171936),(933,5030631864561997069995969453637746),(935,321),(936,1080987066475348001),(937,103915594293390),(938,62126433886240),(939,1053965468711075873),(940,1117021357562339383),(941,3449203),(942,1032478264744939676290152759368),(943,36272091640008665385730100),(944,1080993118353318063),(945,517946946456313882),(947,8523328116583991533599),(948,8855473049823051710520),(949,8670956105778502951079),(950,1121513419297931378),(951,103915929870504),(952,34155733468823775514845216),(954,544997684231733304),(955,36573880323514957748928556),(956,8855364983771751915550),(957,1441214007192518703),(958,63779258589276),(959,3221479453),(960,103371644061172647422779471),(961,3579078221300144398361),(962,12987052816778588848157),(963,963870386017157263),(964,4243215057748501389391),(965,1053958323832209555),(979,1360182752561119246),(983,12765845015779298992207),(987,1117015867252736089),(993,1080992568462647392),(994,93468018745393),(998,1085496717980688557),(999,13872496542763081728041),(1003,12987624840456080990240),(1005,481935193209544730),(1007,1288072927291637791),(1011,569518312424578215683681878046),(1017,70730646661362233630933022),(1019,66527433523256),(1020,53332219789341),(1021,4464621025927220289568),(1022,36574249231379233027620896),(1023,981871590655082529),(1024,508960090113040416),(1025,11142297321521979711530),(1028,9150548930945954291766),(1036,9150593984536695742522),(1049,7505070978810781986970028349177906),(1051,59487983428382150590640564383324520527),(1053,8486511197880870289497),(1055,11807033199947459985440),(1056,36574249231379232960512032),(1057,968374535667810328),(1062,12618090917005437362255),(1067,62129386946608),(1071,4026925088),(1074,916146359274931756155043266610),(1076,62126165450784),(1078,132503030833198),(1079,6287836686233079832536956297953290),(1080,409845160357371918),(1081,9150643533478043730034),(1083,16173506591),(1084,708172733762614003680923615263),(1085,9150621011627119288416),(1086,1053962723422486682),(1087,270242368069033998),(1088,544983388365643801),(1089,96766553079847),(1090,26297162157928485549760538),(1091,1540287703248683087),(1092,614090801749880832115041853472),(1093,4464634540573118095392),(1094,8265123232001669980187),(1095,1058473471284658290),(1096,3383599),(1097,113644783112539811334512668),(1098,13872496542763753201752),(1099,8486484160886587252763),(1100,74962256181103973447884832),(1101,1466511),(1102,1292586425544015904),(1103,53330340937759),(1104,2620635682577669083426277507141292302430101518),(1105,8597218666330316988586),(1106,827014676889565655717609332750),(1107,4026990640),(1108,940945655496914576336916906041),(1110,3506223),(1111,891425033308082321392344514600),(1112,8523382168583667310797),(1113,4464621025927287398432),(1114,11806956639300933353504),(1115,1058466873409683663),(1116,100063678693408),(1117,9150666051479267770566),(1118,9150666050926557913120),(1119,9150666024533581226016),(1120,15200626076826045120544),(1121,71334740879533037279838348),(1122,8486466158039661658246),(1123,1711434386572673083),(1124,579425762190501391540126408879),(1126,846779546565165170),(1127,1441214006924009504),(1128,12986944727088460570656),(1129,109412029908202684592807978),(1130,8486322025257252274310),(1131,940943845724080294948726726754),(1132,409860003831472142),(1133,1040440377856114857),(1134,4685796232327918672648607036915826),(1135,15032655903),(1136,594278926303651164063239766046),(1137,1040432126820311072),(1138,102816350781554),(1139,1360149213027319846),(1140,175925820325936),(1141,96723216082074683948253216),(1142,13577348635934796931113),(1143,8080516178031825715357),(1144,16711401505),(1146,72544072581546732583084064),(1147,1044962122311065775),(1148,287),(1149,932341340871843994),(1150,614090801749880812320678215711),(1151,3514721),(1152,14943150779229098213407),(1153,238046415151118),(1154,542281211494560396289652293646),(1155,120407060603014),(1156,102814874558598),(1157,30238650351630),(1158,284757040223115861970487869471),(1159,11621714496409299034126),(1160,707150362641645626),(1161,3959816224),(1162,3099395317540793450536),(1163,544997683493404731),(1164,1040432681274720302),(1165,1013431426891784399),(1166,986407080079966322),(1167,3481903),(1168,871584746998291568732192563232),(1169,123709286916303),(1170,53332421525578),(1171,2629943),(1172,247724370334842905),(1173,10994750418568285085706),(1174,2810167),(1175,1441214006319906845),(1176,3088727),(1177,12012945463),(1178,963870386419884166),(1179,8670987630975357657242),(1180,9150593984536427307062),(1181,74961001311562375147143200),(1182,3416445),(1183,128105185640615),(1184,1117015865104793657),(1185,932341891298746414),(1186,1085494518957351078),(1187,102815008776326),(1188,428),(1189,1062978720179241074),(1190,11806997156850347401248),(1191,3416411),(1192,1058472920119394418),(1193,108203104070562660382826534),(1194,2914918868504595922975),(1195,1085494517078237230),(1196,7674777888649368551558),(1197,1044962120432017583),(1198,7895643356146212012063),(1199,1053962723153895571),(1200,1040455772025577647),(1201,128653330300989),(1202,13208413754460270542886),(1203,8633787858466026315806),(1204,1062978719843836079),(1205,8634112177563386011744),(1206,8265123215508995563547),(1207,8486340030308973068315),(1208,1085494518957334663),(1209,3481969),(1210,123159933321309),(1211,129206173802669),(1212,12986944724889504055321),(1213,1396182408629731359),(1214,10671562886),(1215,1302681),(1216,932341891634372743),(1217,53332220182560),(1218,8634040110628063273095),(1219,6936818044912748806259),(1220,8634058125027579388063),(1221,1053962173465280654),(1222,846779546565034118),(1223,175925618802717),(1224,517964540790104090),(1225,522468138336845856),(1226,8486484158686758821927),(1227,164380478373928),(1228,1504317188130594886),(1229,12765664862997775466522),(1230,4169319977468205203487),(1231,9150638968851158327395),(1232,14429708422),(1233,1761439),(1234,113812741693455),(1235,1058472920454586482),(1236,2332729671694044334416522490560518),(1237,102816753819802),(1238,1117016967099867250),(1239,932333094467428398),(1240,986406529451647123),(1241,9150602992287317287026),(1242,1053945129088696474),(1243,842266599142613106),(1244,1918659564040838266886),(1245,123323421648804472460861472),(1246,1116979576859156510),(1247,15503999111),(1248,132503030800430),(1249,1499295),(1250,9150666051479267237934),(1251,1666398390298755122),(1252,69823804902845404135489591),(1253,1053944579131490446),(1254,8670811987840976789619),(1255,136349642858551),(1256,70729023424411401388818463),(1257,9150639005139001606187),(1258,990912328639144095),(1259,6899902032168378056819),(1260,132505379938511),(1261,1269894),(1262,13208332681418425950255),(1263,1058466322848465038),(1264,96723216208173269390852128),(1265,13872496541113814548536),(1267,1008926173902356513),(1268,1013430326775996573),(1269,96218677321870),(1270,9150422830153904881722),(1271,1085481323139809415),(1272,13355960682153647882282),(1273,96768432947246),(1274,481935743771099215),(1275,113810124955694),(1276,136343133224992),(1277,16106528815),(1278,16107552817),(1279,1711429987989159996),(1280,136351656050720),(1281,1117016964482875506),(1282,1044962122311065646),(1283,1058448727910498350),(1284,9187320821353880273010),(1285,1053944578527313966),(1286,986406529451376754),(1287,8855446079355061403737),(1288,1711429987989159965),(1289,1013431426891849943),(1290,121510599155912),(1291,936862535503962271),(1292,120960977658003),(1293,16107610289),(1294,8633913992245169873042),(1295,132503232192558),(1296,264937001981583770549313855506),(1297,123709890977992),(1298,13872496542762007986201),(1299,1053944579802603566),(1300,486447589735653418),(1301,517946396431867929),(1302,3758489632),(1303,136355885252797),(1304,842273747041992818),(1305,11142887295272188502030),(1306,1013430876934242385),(1307,1017933926604423282),(1308,8486484171882576412759),(1309,1058466322915647686),(1310,1008917377675583581),(1311,990912328101003295),(1312,1761463),(1313,120410617782426),(1314,1080993118353334442),(1315,1017928977057505394),(1316,4026990624),(1317,1396182408629633049),(1318,32989040082969),(1319,4243260101989165883424),(1320,53332421574688),(1321,8486511163792654278743),(1322,127007620407462),(1323,1445686270402805791),(1324,11806997156854105505824),(1325,3579064711049474465818),(1326,986391685037965471),(1327,3579064714900986708000),(1328,990912325081940082),(1329,508960090381549647),(1330,1540297598853333017),(1331,8855491060922825105507),(1332,986405429805555859),(1333,517972787932028935),(1334,7707543455745294179808203487191087),(1335,13577312604388663763017),(1336,123160000315425),(1337,1085494518957400233),(1338,12987052816778052313120),(1339,1288077324331507726),(1340,114859759324594629203525692),(1341,63779392602162),(1342,1058470170803519662),(1343,1288072927291629594),(1344,12282019926),(1345,2878011856362208878602),(1346,63779258589244),(1347,1711543786435682336),(1349,1058466323049865370),(1350,1585320401255989280),(1351,118761685926023),(1352,792726452680319022),(1353,114363102478471),(1354,118211393175687),(1355,5903665253400881897533),(1356,175929981050912),(1357,8486466158589753508040),(1358,13577312604388260962351),(1359,58830449360938),(1360,13208413754460270772294),(1361,8338910223695779127410),(1362,8302021240799134081227),(1363,3758546982),(1364,1121520564311597170),(1365,34456636623030742931537938),(1366,71032952232058840738758770),(1367,8560329705974532849870),(1368,1040455772629491847),(1369,12987016787981637378080),(1370,1040445325121503367),(1371,33853797224871843798065196),(1372,63228026216518),(1373,1058466873409683661),(1374,481935193277063238),(1375,871584749322829038140640411680),(1376,1117016966630621298),(1377,7018293144695921463842028973703194),(1378,131955691233486),(1379,470998320466051795553780915749505871372314),(1382,100949475365906288218857546),(1383,1466502),(1384,10551947455322220896270),(1385,127008760782983),(1386,747805852612901954708832616486),(1387,12175256457150223441930),(1388,409871001766641678),(1389,8486515704233438339277),(1390,86441553801710807428620317),(1391,124259109585010),(1392,104576326557677776622018591),(1393,27448025128),(1394,26297235985448724523532298),(1395,932338592495231022),(1396,1837521980254511180),(1397,146093548989188213655050731526),(1398,4206335084793312657414),(1399,7626800098753644282063944331755574),(1400,4543650976844674457477683794411550),(1401,56630755123279),(1402,1058448727105191982),(1403,50029926801427),(1405,2914851306263915266079),(1406,53331682918429),(1407,5906292806),(1408,70730241085243671794827379),(1409,8080367511959618904096),(1410,3408030),(1411,4243165518150721036314),(1412,1080993118353596618),(1413,1008893184392298522),(1414,225331384385924658206408327174),(1415,5030592233855168493473991294713886),(1416,36573990976962201026789408),(1417,940869492838205937824014409800),(1418,33853797224878442478633000),(1419,819742001720664094),(1420,12282175634),(1421,1116994974383554617),(1423,13577312603838975057999),(1424,85768417247264),(1425,5839142982),(1427,1116978477548183583),(1428,4464630028179209642009),(1429,8855419042361449373723),(1430,1711431637659377756),(1431,1666398390298886194),(1432,33853944816841031007174696),(1433,1085494518957662409),(1435,1396148323769171987),(1436,222105442877480),(1437,9150643533480191475826),(1438,117276946601783268303298598),(1439,70730425516595134570651674),(1440,1728646),(1441,1085496717980950733),(1442,1630361895557636173),(1443,58830448975883),(1444,481917599413043247),(1445,1085494515534741673),(1446,120960977158291),(1448,103375628089504463476801554),(1449,508960089508675613),(1450,14020070494803673833564),(1451,30829305680793252013359110),(1452,508965588275159088),(1453,8634062628076712738963),(1454,1396179110363324454),(1455,1761433),(1456,8117553798412569755763),(1457,8670983144970533838963),(1458,777500097263769101223275757627),(1459,1441218408795824169),(1461,1017933924591100018),(1462,522480784801194034),(1463,70730056608798486438461555),(1464,63779258458189),(1465,1657386792259280973),(1466,1013430323218956363),(1467,981897974974750798),(1468,579422437386274564424498511987),(1469,842274297670320242),(1470,91268995489841),(1471,355810211233259546),(1472,121510733349021),(1473,8560329705972183711912),(1474,12618090908207934595091),(1475,1085496717980852429),(1476,1121523315976560841),(1477,1585320400987529296),(1478,26297162157928485549760526),(1479,544998783407841367),(1480,175925820260384),(1481,120409073868934),(1482,131956429406289),(1483,69520134538887693346340978),(1484,17531343052985563827470346),(1485,72844680538322124993282214),(1486,544988887064903712),(1487,11142914397691439341610),(1488,102816619585670),(1489,911196413097220814963944988702),(1490,8523413693780991590574),(1491,130306826453197),(1492,986403230916870298),(1493,846779546565034098),(1494,1121511768487010418),(1495,72544220164526320643596403),(1497,544998784414605372),(1498,8302021239149329752179),(1499,1116992773346951200),(1500,10551929453568162258958),(1501,8117553798412234236019),(1502,1121523865060548665),(1503,8338770595064497520754),(1505,127248593081348227167084599),(1506,1040445877025063113),(1507,224857711607857),(1508,13208413748962376736809),(1509,111829881547431942942285874),(1510,127006881923177),(1511,940870701837821535947617566792),(1512,1121520566325100658),(1513,1121520566459342962),(1514,986399381619105906),(1516,1080977165501472815),(1517,1117016964952383602),(1518,1441218405239021600),(1519,2877899250978160459782),(1520,8523364152535823220878),(1521,1657386792460615727),(1523,990912328840200339),(1524,990912329042026610),(1525,1040455772629557383),(1526,990912325082046578),(1527,1044962121035858055),(1529,10200817695),(1530,63225878478903),(1531,1711431637256331309),(1532,936862535436583047),(1533,63228026224727),(1534,123151476981792),(1535,972895731106570441),(1536,113648177610738079072419930),(1537,1008926173902381086),(1538,4464639049123836264488),(1539,72543814246066556087255072),(1540,1728679),(1541,68613440138143526198296711),(1542,53332421509152),(1543,4464621032526035189812),(1544,103916399558813),(1545,1842004685268148230),(1546,1288072926217846791),(1547,517973337956999210),(1548,213308745850927),(1549,1824007878944710662),(1550,8523373161384681005215),(1551,75264635327072511286788210),(1552,222104838873135),(1553,102816485294234),(1554,70729761325728686972256298),(1555,8855274856800871374880),(1556,1711434386572542011),(1557,1058449279075868826),(1558,8523413693231168676015),(1559,119853277708320),(1560,896312544523829383),(1561,1504280895992488006),(1562,86441184830811531334901786),(1563,7748177509190992330807),(1564,936862535235526815),(1566,8670987648019868377263),(1567,846779544954364018),(1568,103375628089504463476875271),(1570,67707889498577370117046302),(1571,1121520564580032626),(1572,8670866033785418539150),(1573,1040428282355720238),(1574,846779546028318867),(1575,120410416431258),(1576,1040448076048335047),(1577,1117019166458962054),(1578,127008761233447),(1579,86871888076830),(1581,16174530593),(1582,131945422250016),(1583,7464223873909382567510261274902572),(1585,1441288232414707744),(1586,103915862761628),(1587,1630414673122517090),(1588,8338874179505261527154),(1589,96719895442921293625950238),(1590,1017933926738837618),(1591,986402131404865678),(1592,8523413684433464967302),(1593,102816485187731),(1594,1040455773166624934),(1595,571996610354788220889556443309),(1596,96723216208175473514856480),(1597,1540297598853234713),(1598,1540284404713701401),(1599,932341340871843987),(1600,11437499272096421175334),(1601,1693419988063158328),(1602,1666430276538884178),(1603,1523773),(1604,846779544618713202),(1605,33853797224876791600390188),(1606,8080637785666051260531),(1607,8486511180284925698087),(1608,10671562898),(1609,16375767154),(1610,114905475416096),(1611,824254950284402785),(1612,127005875298350),(1613,343),(1614,86866720579599),(1615,113260301246479),(1616,12322888959833724805134),(1617,102262702497884),(1618,123155772080189),(1619,1058469622188712090),(1620,8855274911783164182555),(1621,113813212414094),(1622,819741999438757902),(1623,12322934001327489499150),(1624,1396179110094749715),(1625,1058466873409659014),(1626,990912328974418034),(1627,1540347076943732806),(1628,129207314800774),(1629,106393515591103980252037152),(1630,213862662881379),(1631,846779546632380530),(1632,72846303838287613058605191),(1633,8523413693231168536710),(1634,1058472919313989746),(1635,1058473471284396146),(1636,2351151),(1637,842274846889312426),(1638,9150566911256583331915),(1639,15532703508846179180599),(1640,8523238035801391882410),(1641,213313376354336),(1642,9596829727),(1643,72544220164525770350887084),(1644,8264857502583775559738),(1645,102815948431406),(1646,9150287705671201431641),(1647,1116994972370288697),(1648,12416589856),(1649,224308023312483),(1650,4464639043075850993704),(1651,12322906976431257542726),(1652,56826829551951518652948250043458215951),(1653,569520125813064405312535650375),(1655,569518308734706944349917413407),(1656,8121131123),(1657,1017931725836279922),(1659,846779545021571226),(1660,8634112154473641828406),(1661,8486321976872633163830),(1662,113260302065807),(1663,32439284269081),(1664,1058448728715903022),(1665,886458763679773548575596142639),(1666,50180425797706665224329715836525076522),(1667,1058470170803527726),(1668,11812593799),(1669,1751939288917991434),(1670,1058472913676066855),(1671,1116992773749678110),(1672,1117024661197946937),(1673,614088989689704316686761353303),(1674,1040455770549117063),(1675,931005871429635980159749652510),(1676,12322906976431257542670),(1677,1085496717980590253),(1678,12987016787981905813536),(1679,13577348635934797389872),(1680,8670956105778502721650),(1681,1842034373827158065),(1682,1441218405171912736),(1683,8855495628299160141870),(1684,13355929156955920621615),(1685,981871586695684126),(1686,931042135182645058132087799841),(1687,1121523315976298665),(1688,1116992773347008562),(1689,69521499696976107013406751),(1690,436897548205293599),(1692,8265069173412978876431),(1693,13872496542763753201720),(1694,1117015863091470423),(1695,7896134288640320413774),(1696,129205166727214),(1697,14429905030),(1698,8634085116382599127127),(1699,7895918098815776399390),(1700,8892344068353730928655),(1701,128104447197230),(1702,96768432914478),(1703,103366643630214),(1704,1008921775722152029),(1705,15033679905),(1706,8855364996965891448886),(1707,65288783476248604570755208),(1708,7600878300365559554063),(1709,25390246441291430295126031),(1710,1540279456911474719),(1711,11806956639300933345312),(1712,1053962723153666195),(1713,7600743158843244470320),(1714,120410617364573),(1715,1049437680767713326),(1716,13208386729564038815782),(1717,1058466322848104590),(1718,108202698242195238399959087),(1719,1630365194696540202),(1720,9150666051479267508390),(1721,8707921672960638042284),(1722,1080993118353195178),(1723,8486466127797655748697),(1724,9150666053128802877545),(1726,13355924648408021327914),(1727,9150602976892342558834),(1728,12617998483),(1729,8855364983772758269967),(1730,986391685037818015),(1731,1098998718152204402),(1732,911196413097220790224933363760),(1733,1121520566727778418),(1734,1116992770998689846),(1735,61057653792539602598674478),(1736,1099002568590942322),(1737,986407080079450226),(1738,990912328102273181),(1739,6899906535768945041562),(1740,29319882544341879888281625),(1741,4169401056007138213937),(1742,1269903),(1743,12282175622),(1744,109412029935226482185691215),(1745,1040432131317530791),(1746,846779546565165203),(1747,8855473096552094556231),(1748,120410617364555),(1749,69521499697014589987938336),(1750,120406858768467),(1751,15033663521),(1752,1504280895925338182),(1753,8080516174183870578843),(1754,479173070185680136428511368532915827367968),(1755,544998783340732503),(1756,8855274878243026100282),(1757,7626485627525553365355790273511464),(1758,1396179110363332663),(1759,544988887333396512),(1761,15054128484548048707616),(1762,8486430115490425069607),(1763,126456051392551),(1764,8265123242997524987979),(1765,32946770778245046251094044),(1766,886401642377635721902182555727),(1767,8634004010904221769771),(1768,481918149437284378),(1769,9150620988537844391975),(1770,614090801750051959004069101598),(1771,981868287690743863),(1772,1017916332539568242),(1773,117661570236615),(1774,87971601793159),(1775,8523287577596651708530),(1776,129207784317098),(1777,74961665921335613148946490),(1778,544967994196099103),(1779,11806753963569981030430),(1780,1396146674501730335),(1781,13355951674954057474095),(1782,4427732050177400725536),(1783,1657386792527724591),(1784,594281949282111827414069239840),(1786,222657614946376),(1787,1612345298024603689),(1788,554663029886699447825213947934),(1789,1017933924859535474),(1790,74961001415156162498355282),(1791,224306882388040),(1792,1058472916428152946),(1793,871584748658291338996532043808),(1794,6369444173129812637842476311650351),(1795,1085494518957334697),(1796,5030607096387792982256306088050719),(1797,9150666051479267631279),(1798,74962256293718159898493070),(1799,1414224295198384181),(1800,41210733378200633430070590747286175775),(1801,940945655496914586780666634288),(1802,1013413282802032797),(1803,846779544820039794),(1804,8782565626846194613513293222199328),(1805,8634112156672665083962),(1806,990912327095312498),(1808,103372308143979643743690822),(1809,284758549830683712087677796358),(1810,1040455773099507878),(1811,7600770157349183938586),(1812,100617126535303),(1813,932345739992227975),(1815,1058466322915647623),(1816,8634058125025498742919),(1817,33853944816845430664527921),(1819,119859249938463),(1820,579425459663898571157869510815),(1821,127007553347719),(1822,13208337187768711716937),(1823,8338910223695174844530),(1824,96722330530237014933463072),(1825,3579087224650907090984),(1826,792729753094307879),(1829,17833574498879822037737478),(1830,9150548933144977547322),(1831,113809051148334),(1833,1823983689688825871),(1834,8670811983991410835570),(1835,15717769847113483886411791),(1836,1013424829015400495),(1837,15089792469102649106447),(1838,60152435166997779535108069646391926880),(1839,93469629595694),(1840,10604445729),(1841,1010267275345448851108805279782),(1842,7261399777570449922909246547361830),(1843,33853944816850376856051752),(1846,86441553765684210439553055),(1848,1116992773615460380),(1849,12765556771658379026443),(1850,1117012562409168989),(1851,27504981055796855435386886),(1852,12684034080),(1854,932341891634348167),(1855,129205167022126),(1856,96768164479022),(1857,990912328974811250),(1859,96768433111086),(1860,113260167282749),(1861,108202661326189092844003375),(1862,8634062633025789968498),(1863,842268248410013742),(1864,222853085496267777941774155791),(1867,136345952133207),(1868,10469744731),(1870,70730646877534465519370282),(1871,9150593986729276547159),(1873,102816485367922),(1874,123155503587415),(1877,108203325485551235583762470),(1878,16643465271),(1879,1040455772226789511),(1881,16644489273),(1883,131951865233469),(1887,87420772081710),(1888,225330477396380492665574211590),(1889,9150598470542459920441),(1890,12027736552154121953286),(1893,436900295977967656),(1894,10552357313124948500494),(1895,282284483103953391133275783186),(1897,102260688543771),(1898,8670960626971792859293),(1900,111834161457776018038775858),(1901,644071375254192175),(1903,59485386977857125768472550465236992038),(1905,1499289),(1906,13872496536165609562167),(1907,1080992567254687822),(1908,1117005969499996217),(1909,1053962166686457949),(1911,1040427732599824519),(1912,108203104088588605979025455),(1913,10552249226735435120654),(1915,123155906789409),(1916,777501306705948902544131424303),(1917,8855491099955487432747),(1918,8265105228602035347534),(1919,7600896314764337471503),(1920,136904231731281),(1921,1117015867520909405),(1922,70730241085246424063623283),(1923,9150512885652569923662),(1924,927827291655610446),(1925,1080949679992873053),(1927,114856808354500720858873916),(1930,119859249930267),(1932,1368210),(1934,9150666051479267893455),(1938,12282175574),(1940,1040455771018895529),(1943,1080972771750322257),(1944,8634085150470546735193),(1945,7896044216647773003834),(1948,8634040080387332194393),(1950,74962256293718160435380270),(1951,1040432681274703918),(1953,1414162721943052317),(1954,9150666047630171045977),(1955,14429904920),(1957,101167352037510),(1962,8855495625552529318035),(1963,16644964449),(1964,8670811988390866796678),(1965,846779545021571229),(1967,8670987648569691291822),(1976,990912328974688403),(1977,1657386792527921199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e651f84bb1945 0x21aa137c6330229 0x20c2165c82511c6 0x5e4165441f8d76) (w 0x113a0bcc00b04de 0x5e413788170746 0x7bc67082288597 0x5840af8583000e)) (q (w 0x27f415441ef847e 0x4541d181ef0f26 0x1e64165817904de 0x7be444882482f3) (w 0x7bc3cb84810f29 0x5e62b9817904de 0x1e520f7c21f1d21 0x4dc6b942cb9bca))) (q (q (w 0x5946628d710e96 0x2dac53e800706f6 0x9bc0b2c5ab0a4a 0x15a137c1790016) (w 0x149451b840d1c02 0x121613f8a488903 0x18cc3cb82cb11f9 0x111a165c11504de)) (q (w 0x1a9c37d8de91a1a 0x201c77488eb0d82 0x120459d83f30596 0x149413782590f36) (w 0x2f120bcc00b02f2 0x22da137ca231236 0x9be1be826f002a 0x456005811502f2)))) (q (q (q (w 0x2c8c225845f15c9 0x2ec05b84b507e6 0x1c043398a7f015e 0x2e0465941799292) (w 0x16ae46f81148597 0x4fc5b083a30f4d 0xd5452a8ac512b6 0x146448f83ef06ba)) (q (w 0x1e943cb85010d16 0x136c43b81110f32 0x2245b180fb01de 0xe8e2d5800b022a) (w 0x3acc1f7cbf50f2d 0x9bc1d186018f2a 0x37a2137c00b0b56 0x2c8c325831718aa))) (q (q (w 0x1e542928eb30182 0x15c1f980890f36 0x136c5f6887702ca 0x3ec08a85ab01de) (w 0x207202bc26f0016 0x3be208ac8250dba 0x9dc38287930ca6 0x217c524865103ee)) (q (w 0x15c64380fb09ce 0x194c21841658976 0x29243288e710162 0x12ec08a8c8709ce) (w 0x9c440e411582ca 0xfc3244165904a 0x1922137c83510ce 0x9bc13888531a72))))) (q (q (q (q (w 0x139c38c869b02ca 0x23dc09f87930806 0x2ccc2b283590f36 0x27b20b2c52b01f6) (w 0x144c42c426f9032 0xe8c1388e408747 0x100c360871911d6 0x2ccc0b2879b04de)) (q (w 0x1e4a0b2c0570a56 0x22c38f426f92c2 0xcc44b08793053a 0x9c4701886a8863) (w 0x21645aa88548b57 0x10c43cd85ab10a6 0x14ac20187190ee6 0x34745aa88588863))) (q (q (w 0x1dcc47583f118f2 0x10c420186c10e32 0x2c08a8b8102ca 0x3aa08ac4bb00ae) (w 0x12ec08a80a90cc2 0x2ccc5bc411581f6 0x13c4e541658622 0x14ac19d80fb192e)) (q (w 0x1c3437e844e8677 0x157c4178199059a 0x272a218c4030d82 0x20ac25983631b62) (w 0xcec057831708ae 0x1e4c0d8896102c2 0x45429587a90862 0x15c4a486ef0016)))) (q (q (q (w 0x115e5748dc28677 0x25821d1c3a31069 0xe8c21887931bb6 0x1e5c295833b0f36) (w 0xc3c0b2433b80ae 0x15c295800b0676 0x8747a14115822a 0x59641288150fba)) (q (w 0x5d413c8195040d 0xb34362869505ca 0x209440a821d15f6 0x1b0463c88eb0b4a) (w 0xcee08a80570806 0x207440281f30d05 0xe8e145820683e7 0x178c3628a9917ee))) (q (q (w 0x100c3b986c10abe 0x31e419d81f31226 0x1b042d2852d11d6 0x45602b81150806) (w 0x804186889103c1 0x216443589d3007e 0x7ce3c98835104a 0x205c40e87fb1045)) (q (w 0x157c2df88308677 0x16fe69c844e8863 0x1e4c0f984310675 0x15c295852d047e) (w 0x344415341f3822a 0x22a4362433b9026 0x29d468e88010852 0x1dcc3a687190d82)))))) (q (q (q (q (q (w 0x201a19dc33b0806 0x192c19d8ee91b7a 0x25046de433b8182 0x1ea43cb833b101a) (w 0x4540f980c10c96 0x7ce2648e32822b 0xcee3ca894117e9 0x45607d8d530229)) (q (w 0x29d436c846b1b85 0xd3458a4431880e 0x129426486070516 0x128c4c1838f0bc6) (w 0x1694296881d0736 0x350a324c4030eca 0xd34719466197d6 0x244c26486070c4a))) (q (q (w 0x1dcc3b282cd0bc6 0x12ca353c38f0806 0x232418b80af196e 0x252438089610362) (w 0x3a418b8afe8dbb 0x12ec35386dd0f26 0x118c5ce827107a2 0x1c64273869b0b4a)) (q (w 0x1e6c3d486490806 0x15c29581150cc2 0x322a074c79f0016 0x134c3fb81b90bce) (w 0x2c6c4c1868317ba 0x14b440e839b100a 0x1e5413f81868373 0x118c6678794830f)))) (q (q (q (w 0x14ac0c3879b0737 0x3a40dc833b0182 0x16943d484e70d96 0x3412074c11500ae) (w 0x9243c9882513a6 0x1e4c35d8796830f 0x3a40dcc23f0f4a 0x30219dc0570a56)) (q (w 0x87417a439b8736 0x1ea41cd880d1282 0x304325833b07ce 0x14ac0748f1d0f36) (w 0x1a074c11500ae 0x3a208ac1610452 0x32d2074c0fb1aa6 0x128c0d884bb015e))) (q (q (w 0x1e3c05881f08453 0xa8219dc22b04ee 0x8ac0bf82530116 0x22743ef417f8826) (w 0x137426f810908b6 0xa8604c8a610976 0x2924058828d1085 0x1e5c3d48c870362)) (q (w 0x12ec78382fa8737 0x100c65a87190116 0x5fc3c982a1120e 0x2c04c80570736) (w 0x243c177408b81d2 0x2c419d87931a72 0xa8616680fb0fa6 0xcc42a4813f05ed))))) (q (q (q (q (w 0x2e0469c81990aca 0xa840bf8a610f26 0x3ec04c808b10a6 0x1e5c074800b00ae) (w 0x5fe166889e8117 0x1e4a115c22b04ee 0x3a4115c22b068a 0x1ea4045879b0f2e)) (q (w 0x80435a408b8f3e 0x22e04586348543 0x22a177c0fb0b7d 0x1fda045c0fb1aa6) (w 0x9fc0bf42f7956e 0x22c3d487970f2a 0xcc62af881682ff 0x5fc40e89410c81))) (q (q (w 0x1dec0a7408b8116 0x18fc37c86851882 0x229c1018205178e 0x252438084030d82) (w 0x22e46f808a82ff 0xcee0d880af1605 0x29043cd822b0f2d 0x8ae07487a90f3e)) (q (w 0x1e6c1a2c4630675 0x1ea40058a410737 0xf9c47a881c87cf 0x89c6cf422b8456) (w 0x3ec11582278b9e 0x116c13f8c368457 0xe6c1ce87950826 0x22c3d4800b01d2)))) (q (q (q (w 0x3794406408b8456 0x1ea4115808b103a 0x6c2045c0fb1aa6 0x8a2074c44f1cb6) (w 0x22a114c39d08b6 0x157c41a422b8c66 0x40c37e81b08737 0x252433984030d82)) (q (w 0x3ec35d8d8287cf 0xe6c1f3833089bb 0x14ac115823f0f26 0x284c08443e780ae) (w 0x272a26cc4d709b2 0x12720b0c16119aa 0x8040fc8efb059a 0x1e4c19884dd0552))) (q (q (w 0x15c273863302c2 0xaa61f382630116 0x208c77f820103c5 0xfc6e7830087cf) (w 0x3ec1f3861901fa 0x4d2180c4e70d36 0x17bc26a81950e2a 0x3d43498b45085e)) (q (w 0x146c1668b67150a 0x1e943d187a90f2e 0x3bc07084991c16 0x2c143a084030d82) (w 0x17b417f8e1287cf 0x8045f188ed07aa 0x209441088230b22 0x100c3b9874d102e))))))) (q (q (q (q (q (q (w 0x219c6f5886a87ab 0x34a42c98178893b 0x2243cd883110c6 0x139c34d8a3282f3) (w 0x77429f44d58402 0x12740bc84d5007e 0xc041ea8b050e82 0x21dc28183e70f26)) (q (w 0x2c07d80ef09b6 0x5e602b82a90116 0x4fc0bc851b1c49 0x140c1f387930602) (w 0x22c15488770112 0x5e602b80fb0016 0x1c1968a690929 0x2fac28c84e1091e))) (q (q (w 0xaa626d8f1d1776 0x8ac02b852b0371 0xaa608882a88373 0xf446f785910f45) (w 0x1e9425682a90603 0x100c3a6852b10ee 0x6e443b823f0f26 0x2c04580570a56)) (q (w 0x32a408041b982f2 0x25243608673116a 0xf3401980fb0806 0x246c5118c87065a) (w 0x2c0bc808b09b6 0x22d4078423f8456 0x100c0b086c10f26 0x321c02b822b01f6)))) (q (q (q (w 0x244c1668e1881e3 0xaa627388231df6 0xa3435d8b190f65 0x22d410088cf030e) (w 0x1b0434d87930552 0x14b420184e702c2 0x8fc0788bed04c6 0x8ac00581b900ae)) (q (w 0xc0471d800681e3 0x100c1f3874d0f26 0x1e9426d8bed0a06 0x6e407884ad10ee) (w 0x15c00580fb02f2 0x7bc40b40f18116 0x2fd4253844f0362 0x2ecc0b2416181c2))) (q (q (w 0x9fc0b04165990e 0x31e40b287950f52 0x139c360865107e2 0x2c24c822b0806) (w 0x8920b0c0f100ae 0x1a7c134814f0002 0xb64102863f0d0a 0x1a0c5ee8aa71532)) (q (w 0x20944028b1b0662 0x30432581610a5a 0x8ac20186c107e2 0x37943d4400181e2) (w 0x3c40008795029f 0x12dc2908c668003 0x6c407480af0e56 0x5965528e8282c3))))) (q (q (q (q (w 0x139a0bcc0f10f29 0x1e6c58d818786c2 0x5e429580011e3a 0x53c02b80f10456) (w 0x13640b2414f82f2 0x1645ef4165873a 0x6c4253800f004a 0xeb455382e9089e)) (q (w 0x5943cd8ead054e 0x22c005814f02f2 0x3ab41f740018002 0x5e60788600829f) (w 0x1e643d282cd02fd 0x1e5c10a80890f36 0x304253864b1bd2 0x21dc75684990a5a))) (q (q (w 0x2c000879502f2 0x97400341b981e2 0x21dc5f687a50382 0x5e407d80ef09b6) (w 0x15c04580f10f2a 0x600581b90002 0x7b2005cb3f1089 0x3c63c9808b831e)) (q (w 0xbe20bcce450f25 0xf445ce41b98132 0xbe40dc8e2f0f36 0x87413f82688383) (w 0x7b6060864b101e 0x16cc2bf81f70115 0xbbc1d983b50f26 0xcc201874d1056)))) (q (q (q (w 0x29d42358b128117 0x178c2608c0d14a2 0x1c64412881b102e 0x20d20f7c4030ee6) (w 0x6da112c84f0356 0x1894609870d0516 0x10c416686c51532 0x1b042d285e3080e)) (q (w 0x6de20187730e32 0x240db8b771851 0x16940f7822505f2 0xe8a0dbc4030ee6) (w 0x1b144898a990562 0x21644158e6d118e 0x1b04422888d103a 0x252433984030ee6))) (q (q (w 0x202a115c4e70ca2 0x89447581ab1a4a 0x169411581ef036e 0x6ae00084030d82) (w 0x201458d87cf0535 0x378c2f184310372 0x1c64412881f102e 0x6de00084030eca)) (q (w 0x20d468485131501 0x29ea0dcc91303ee 0x17ac10c8a871b5a 0x7e405782850d62) (w 0x5d40dc879316fe 0x1b0441a86c51226 0x98c20187730e32 0x189c0f986248373)))))) (q (q (q (q (q (w 0x178c20382cd1226 0x1c642d2857314ea 0x96a0f7c4030ee6 0x7ce312828b099a) (w 0x1b144898a990c4e 0x6e40f78145059a 0x1dcc36085a50ae6 0x157c17e41b98806)) (q (w 0xa2c12d41ef902a 0x1b1454c82258c4a 0x244c2f18407059a 0x6dc0dc88eb03de) (w 0x1dcc38c86c10b4a 0x6ae2b981ab0806 0x189c312828b1ccd 0xb3436289131532))) (q (q (w 0x6de40e88590bc6 0x100c36087730356 0x2c1a0d5c5a50ae6 0x6e64278e75017e) (w 0x5dc71584bb1965 0x161417e858f102a 0x6e47af837d03aa 0x2094166891303ee)) (q (w 0x11c458941b98ae6 0x13046068a5108d6 0x3b2a0f7c4030ee6 0x2f74304824f0aae) (w 0x201458d858f08e2 0xdf40e0858513da 0x207c2f181ef1036 0x1d9436085730a52)))) (q (q (q (w 0x7cc17541c18806 0xb3448986c51532 0x100c3b986c10bc6 0x15cc29481b90382) (w 0x1b043b981b70002 0x6ac2d285730806 0x11c430286088357 0x1d343b2877308d6)) (q (w 0x153c2f184030c5a 0x6de4128823103e 0x1a0dcc1ab1ead 0x1eea0e0cf5506b6) (w 0xa1c1468dbb1e4a 0x20343b282050852 0x100c48986531492 0x153c16684e51116))) (q (q (w 0x214442a85e30c5a 0x6ac0dc881d10b2 0x164c1f141ab8002 0x37d4218824f0c56) (w 0x1a8435186a50dea 0x1ddc1c8862a8373 0x182416c8ecb08d6 0x9fc5ee8bc913da)) (q (w 0x1740dc822104c6 0x1d0454c85550b9a 0x23fc3b2872f0eb6 0x30458285a50d96) (w 0x178c4a485d90806 0x207c70d81b709ce 0x17320dbc8251042 0x15ea0dccbf70b8a))))) (q (q (q (q (w 0x1ac20f9c1950b2a 0x6e60dc82850bd6 0x191c110c9bb0f35 0x173431382190122) (w 0x8ac2f582068457 0x1d6c0ea8e2b000e 0x8ae0ba81f70182 0x2dc10c81431441)) (q (w 0x274c6e886950176 0x20d20a1c8670f26 0x1d6c13181b90456 0xb3452481750182) (w 0x9e410341b99226 0x7540dc88150433 0x1d040ba81f30286 0x292438088ff0ee6))) (q (q (w 0xa0428e8b051226 0x169443088671292 0x40d581b7059a 0xa1c112414381f6) (w 0xbac5248773099a 0x6e616684031226 0x26e2112ce2905f1 0x392c6e8422b816e)) (q (w 0x6f40dc82250f26 0x7dc143828b0c4a 0x100c4898a490ee6 0xb342d282f90012) (w 0x203c2aa8914844b 0xa1c1458bf719f2 0x1cbc26684c904fe 0x29240dc87650ee6)))) (q (q (q (w 0xb3420180c105d6 0x50c2f182250bc6 0x40d581b70b4a 0x29bc6ff414381f6) (w 0x89612685910373 0x2184433886b13fe 0x8fe20187730e9a 0x1552127c2ed10c5)) (q (w 0x2ecc42e89150a3a 0x133426481bd049e 0x178c54c82eb0c4a 0x244c3628175047e) (w 0x1d943b9872f059a 0x50c20180c10d82 0x6ac00080fb036e 0x6de21289148287))) (q (q (w 0x15545fb8175168a 0x1d0452486531532 0x1b043b287730e5e 0x2c1416689130bb2) (w 0x21442f182810182 0x25ac429881d10b2 0x407d81ab0286 0x16cc43141438c66)) (q (w 0x1c8479241ab9af2 0x165c2cc8135047f 0x2a6458d8cdf0516 0x1b043b2860909ca) (w 0x208c31684030a9e 0x181a127c5e3103e 0x21742d38135047e 0x36ec792423f837a)))))))) (q (q (q (q (q (q (q (w 0x8fc59888950852 0x9fc0ba87650f2a 0x194c1ca8a49050e 0x100c3b98625037a) (w 0x244c3d485e3059a 0x17642aa81b6847f 0x8fc2c8885d0a3a 0x18941ca81bd0f1a)) (q (w 0x1cbc0ba8287051a 0x292432987650ee6 0x178c20180c11226 0x50c3d4824f059a) (w 0x7dc07841438002 0x6de1db8d1c81e3 0x1ed20dec63310a1 0x2baa11fc28d010e))) (q (q (w 0x2bec01b82050406 0x96e0c787c4849f 0x347422d84bb17d1 0x1264079428b9566) (w 0x18dc6108cd28553 0x1b0454c80351ca6 0xdd41de42b18806 0x384442c42eb9942)) (q (w 0x35ac0198a7685db 0x19cc057849905da 0x274c70c42ef9292 0xc0600389850f26) (w 0xbbc2938b6b05da 0x244c3cd82630932 0xbb61668a4109ce 0x3cc41a837d0601)))) (q (q (q (w 0xbb426d8bed096e 0x98c24c88610fba 0x139c489879b015e 0xbb616680b11482) (w 0xbbe0798e1110a1 0xbbc415823f05f1 0x40a11fc2cd1492 0x126411f8d6b0066)) (q (w 0xbbe4a48673015e 0x2c8c00882b117bd 0xfcc11f83ad089e 0xbbc2938a371582) (w 0x2dc05d80af0932 0x8fe52082ed0f36 0x6f40cf8ecf10b9 0x29240ba80f30fbe))) (q (q (w 0x139c32889490ce6 0x136c0b041bd84c6 0x3ec079896f10ba 0x126431981bd0932) (w 0x2c143a08913016e 0x140c524828701f6 0x372c3134161859a 0xd1c22f86030c4a)) (q (w 0x2b041f98b230896 0xcc6b58527146e 0x25243808499089e 0x5843cc84030ee6) (w 0x2924176823f0a06 0x2bc0588a410f36 0xb3471b81430002 0x3a42058c1b10f2e))))) (q (q (q (q (w 0x50e253844f00b2 0xb6402c81071555 0x30452484a70c96 0x29247568814820f) (w 0x5860588797059a 0x1b040b08d250f29 0x2c605887970806 0x35aa0b0c31b0d85)) (q (w 0x21320dec0af0066 0x2c211fc9490e02 0x213441a42ed91be 0x1c043cd8861109e) (w 0x1e82177c0891292 0x8fc3ce43018002 0x2243cd83010637 0x34b2198c7990162))) (q (q (w 0xf443d28cf10a9e 0x2fcc24886331536 0x12ec1b180890222 0x2243cd89911336) (w 0x1c3c20187650e9a 0x1ea43d0879d1292 0x2c400083311e2a 0x21dc3d2433185da)) (q (w 0x2bcc23386d286b7 0x11340d7803d006e 0x2c8a1bac0890f36 0x1c3c26283750936) (w 0x2243cd831f1292 0xe561c785ac86eb 0x414369800f12c9 0x347a082c4670892)))) (q (q (q (w 0x22543ba861d0606 0x1e6c23383d88747 0x17bc31143b78112 0x2bcc3cd4287850e) (w 0xd6c05843bd8112 0xdac08283bc86b7 0x1d34044879b16e6 0x1cbc2a786730806)) (q (w 0x1c3c19f80ed0182 0x1ea476987991292 0x4161ad80b10602 0x119c16682870609) (w 0x130c1ba83a3102e 0x1b043cd8105098a 0x100c3b987650e9a 0xc043d4835b1da6))) (q (q (w 0x88a082c0b10112 0xa1c18e84670e2e 0x2d9c1c9891705a2 0x3b41fe8797059a) (w 0x100c3b987650d82 0x34b2111c4e70ca2 0x119c1f085ad0c3a 0x88c26284c30746)) (q (w 0x1d943a6811b0f36 0x153c1d680890806 0x3b4c43b81050f4a 0x2c418083310f52) (w 0x266425841058f3a 0x111c22d83f306fe 0x44418f84db087a 0x1c0437780890f36)))))) (q (q (q (q (q (w 0x3bc18087991292 0x41405882ed01f6 0x1e8c1668a848447 0x1ea42f187a50f2e) (w 0xb460448529175e 0x103469685e116c9 0xb341bf831507a2 0x1e5c28084910a9e)) (q (w 0x1d340888e610f4a 0x139c32884030eca 0xb4456d87a909b6 0x3bc43b82230f42) (w 0x404480fb05da 0x2d42058c1050162 0xbac37c86eb0dfe 0xc7c07e80b71826))) (q (q (w 0x2c2082c0890f36 0x23fc04f42238c5e 0xa7a175c6c905a3 0xbb63cf8223172a) (w 0xc2a180c03d049d 0x303440d430b840a 0xcfe6dc88168663 0x40a185c27b0615)) (q (w 0x15345de435b807a 0xb3428a8a850d8a 0x1e6c230850c86d7 0xb340b08b9086eb) (w 0xcc619f833082c3 0x2aa43c98c770279 0xef658484b68747 0xf56520895d0f2d)))) (q (q (q (w 0x88c1ea88e31061 0x29041ba43d58f2e 0x10a438c86ef0e02 0x18ac4c184031292) (w 0x126440f8823067e 0xdd4520895c86eb 0x1e641ea82ed0446 0x144c079881e86eb)) (q (w 0xf5424c8a410f36 0x1e7c3cc82ed06ea 0x50e0a181b081e7 0x19141fb83d30995) (w 0x2e14591803719d2 0x2ee435f835b08c2 0x205c4028dab063e 0x100c38c80fb103e))) (q (q (w 0xdd64a487010ce6 0x2524339821d09fd 0x8621e9c0c10c96 0x1b1428e81f302ea) (w 0x4fc6e280f08433 0x2d7448982e50066 0x144c403821d1772 0x217a078c79b06ea)) (q (w 0x6fe201874d037e 0x8aa1bac0f30f29 0xabc13d82790366 0xb3436282e50ec6) (w 0x194420186c115f6 0x2524339835b09ce 0xdd43cb822b843a 0x12346cd836a87ab))))) (q (q (q (q (w 0x1b1426487b504f2 0x28ac527856f1226 0x1b041ea88171062 0x2c411183750806) (w 0x50c6918ae886eb 0xcfc5a98407037e 0xf5620187191046 0x2f7a1e9cd3507a6)) (q (w 0x2d7426e80b7001e 0x1afc01283d3102e 0x19cc32587951772 0xdd43cd89490182) (w 0x126405885fd0a5a 0xdd611180f305da 0x11e21a9c2d706a5 0x20821e9c4291b32))) (q (q (w 0xd0c2a8851506a6 0x34743e584bb07a6 0xcfc5a984070616 0x17f440f8c071046) (w 0x111420187190d82 0xdac52743538f2a 0x200422d84030d82 0x1e54115835287b3)) (q (w 0x6e612681b88457 0x15bc489830b0449 0x20b440b8831149e 0x1d3436087950456) (w 0x19cc32580f10806 0x88c1ba89490182 0x3c607982ed0162 0x19427a84bb01b1)))) (q (q (q (w 0x42452180af1222 0x247429d8c1f0be6 0x96420984991b26 0x290c0578a5a81b3) (w 0xcfc06c845b0912 0x93c08c40d98826 0x2524339835b0f4a 0x37b441741098826)) (q (w 0x18bc06c81091062 0x17f43ca82590a4a 0x2c407880f305da 0x42628983d481b3) (w 0x244c2b78d231375 0x42440b8831054e 0x100c4a487190e02 0x1e6c11187950676))) (q (q (w 0x12642fe852d01b2 0x36605880f305da 0x27a084c17116ad 0x2a342134171972a) (w 0x3c24251422385ce 0x2dc084826c844b 0x260a084c21d1b7a 0x8ae3b3844f134a)) (q (w 0x93e1ce847f17c1 0x1fda12cc3430629 0x1e7a153c13f179a 0x20d20b2c1650452) (w 0x124c27142298756 0x5456785de85cf 0xd0e128875e8677 0xd4e59183fb1d3d))))))) (q (q (q (q (q (q (w 0xc521bac51b165d 0xeae29284811686 0x23520fdc1ff03f5 0x21ba0ffc3cf1862) (w 0x87428e886503e6 0x1d04060875b0c96 0x2fc05b80bb09d6 0x37fc68e8042816f)) (q (w 0x10e31e86450cae 0x9b205fc3630da9 0x200a1eac55f1b8a 0x20b441882ab03f6) (w 0xcc01d8d6b07aa 0x2bc05d844f0abe 0x139c34d80c10c96 0x12ec45041fb8362))) (q (q (w 0x2a2c01984b707e6 0x2f7a155cd6b06fa 0x2d1c0ea89d1043e 0x20842278a6b1c36) (w 0x388a1eac3ad103e 0x192c227826d0076 0x90c13543e18182 0x940a4803b04da)) (q (w 0x4040168cae8487 0x122c056402d806e 0x40a056c3150656 0x19d435780ff0486) (w 0x3411489e28487 0x36418882d106a 0x208c3d9852f1049 0x12ec315432b903e)))) (q (q (q (w 0x207432f881a87c7 0x31fc78c89ca87cf 0x178c0f7404b8096 0xfbe55f881a83df) (w 0x3a0a1f8cc7f000d 0xe7e4588377073e 0x18aa1fecb950c55 0x88a212c7791806)) (q (w 0x11262d58f0308c6 0x1e6a23ccb951275 0x303223fc28b1b6a 0x36d44004491972a) (w 0xc7c6818b228927 0x30439784e70d5e 0x20d45bb8270892b 0x12765ca8cba8937))) (q (q (w 0xc7c3948521153d 0x9c457f8df5075e 0x23fc53a8b9d08c6 0x285c3c943af9292) (w 0x132e55880068963 0x1c42266c51f0ba1 0x1f7226acb2119ba 0x36a454f44d99126)) (q (w 0x3043ad85d107e6 0x32041a7860889bb 0x2ca21a7c21d0bc6 0x393419544e188d2) (w 0x138e2a782468657 0x1e4a259c3f30965 0x58c3c941a5834a 0x5560aa879282c7))))) (q (q (q (q (w 0x6b2028c1d500a1 0x7ac3c941ad83aa 0x55e0ab879283d7 0x25620f3c1e70f25) (w 0x1d4c3c944f583aa 0x14064f5879289ff 0x2e0a281c1d50f15 0x7545cb450d83aa)) (q (w 0x145660587928a27 0x1e4a28fc1d514f9 0x754638452f9312 0x155e61e87928a77) (w 0x1e4a2bdcd1b0f25 0x30e43c9457f8d52 0xbc617887928b0b 0x1e4a2d5cc4d0f25))) (q (q (w 0x381c3c945c59996 0x18066d987928bcf 0x1e4a301c1d51ebd 0x8bc3c946059eb2) (w 0x181e6978792845f 0x1e4a30ec1d51369 0x174c3c946238e4a 0x18b645187928ba7)) (q (w 0x1e4a31ec1d516dd 0x24dc3c946499856 0x197e47d87928caf 0x2d6a330c9690f25) (w 0x2d2c3c9468583aa 0x1a5655a87928d27 0x1e4a042c0850f25 0x70c3c9469f9736)))) (q (q (q (w 0x1a864c087928387 0x2e92351cc490f25 0x7540c646a583aa 0x1a9e0ea88dc831b) (w 0x1e4a354cd150f25 0x30b43c946b59c72 0x1b7650e87928d93 0x1e4a375ce550f25)) (q (w 0x15dc3c946f58ec2 0x1bee4b887928aef 0x1e4a37ece7d0f25 0x38343c9470599a2) (w 0x1c4655887928e1b 0x1e4a0d1c1a30f25 0x3bbc3c947159982 0x166e2cd87928e3f))) (q (q (w 0x114a1f2c3e50f25 0x11543c941d583aa 0x11563b5879288a7 0x1e4a0c1c1830f25) (w 0x82c3c941c7838e 0x12602487928417 0x1e4a061c0c30f25 0x5ac3c941f583ea)) (q (w 0x57e0af879282d7 0x1e4a1eac3d50f25 0x12c3c94115822a 0x132e26587928097) (w 0x1e4a1f8c3f10f25 0x52c3c941ff83fe 0x1c96044879a8297 0xc7c63e897f0f65)))))) (q (q (q (q (q (w 0x1cfe40f881d102e 0x43a08fcc91023d 0x1d2e04481110f0e 0x1a153c317054d) (w 0xfcc2ee47538e3e 0x289410985e10896 0x1d943cd8f390952 0x1efc4a487010806)) (q (w 0x1d8605887908953 0xc123b3c97f00d9 0x3246b5476b8bde 0x148c4ee40c993ee) (w 0x9fc32087968eef 0x1e2e0a48aa68f0f 0x1ea43b087670f0d 0x30141ca83048f27))) (q (q (w 0x81448b8d17050e 0x25cc49e86c10eca 0x100c453845f08ce 0x153c3ba868b160a) (w 0x1e4a182c2cd0fda 0xd3c6bb43958c66 0x1da43b286af0eb6 0xcac14084e70182)) (q (w 0x224131897f085a 0xe82140c7610f0e 0x2dcc3b540c98192 0x1dd469d845f059a) (w 0x1d34360827f09c6 0x91c20187730eca 0x5fa271c9490e02 0x1ef41668a4b050e)))) (q (q (q (w 0x3412383b709c6 0x1d943b986af0e02 0x100c27389490d82 0x12644bf832b0192) (w 0x1d843c387250112 0x23a2064c28104fe 0xcac20181f70d82 0x4441f880810bf2)) (q (w 0x9fc3b087870112 0x91c1db84e282ff 0x2244bf832b001a 0x1d943b087870e4a) (w 0x5fc4a487010806 0x130c26286d6801b 0xedc1018a79026a 0xb345b388e9050e))) (q (q (w 0x207c42e8847105a 0x1b043b28773001a 0x1e1c064817f0806 0x363c9863304fe) (w 0x1e5c45382a503bd 0x524133869b13f6 0x3413f84e70d5e 0x207c2b0885c8193)) (q (w 0x100c360827f0192 0x363d48395001a 0x1bdc40180270875 0x52413640c9903e) (w 0x3ec59b804082ff 0x193440b8325004e 0x3a2c4ee86f71006 0x139c357869b0292))))) (q (q (q (q (w 0x9e39280c10e5e 0x1d5418582790191 0x1b044118c270402 0x326273869b0806) (w 0x77e3cb857305f9 0x3172123c6bb0fe1 0x3260648281859a 0x3da152c1df0ae6)) (q (w 0x163c0e881770976 0x63c0578587148a 0x87416682e50ec6 0x3de15285290152) (w 0x63c096807b0bc9 0x98c036808105ca 0xa9407b8797043a 0x1cac1ff84cc81ef))) (q (q (w 0x746323863f0c6e 0x9ec13c8149028e 0xabc0c884a704da 0x1e5c10e82cd05ca) (w 0x30435786510eb6 0xa9439280f709ce 0x3de00686310ae6 0x1e440d881bd089d)) (q (w 0xa960088536837b 0x225c2f88bdf0b4e 0x113c0d880251656 0x9e448980c10e5e) (w 0xc9620186c10d8a 0x1fc4195cdf90fd5 0x99410d8325076f 0x1b140ba8279033e)))) (q (q (q (w 0xeb40de82cd1226 0x1e5c07b85fd0ae6 0x139c32884030d82 0x11fc40041bd801a) (w 0x169c152882c864b 0x1cbc2f8899d17be 0x113c13c89130182 0x1b0436281b10176)) (q (w 0x2bb473142a58806 0x2174418835b01d2 0x19d40d880bb054a 0x86c13280c10e5e) (w 0x139c3288279033e 0x1b04362891302ea 0x882074c2cd0806 0x1f945e3856f0516))) (q (q (w 0x9e407487f10fd6 0x1b042b989130d8a 0x252438084030e32 0x5d621287ea81d3) (w 0x17f40de80e905da 0x3a63cb80f7001a 0x6f635d87471095 0x3a43cb824703f6)) (q (w 0x3a6006863104c6 0x1c0fb80211d01 0x277c64380d310be 0x205a010c9f71ad6) (w 0x207440f8823064a 0x1bbc20187190ae6 0x1e82069c4991292 0x169c39585230a6a))))))))) (q (q (q (q (q (q (q (q (w 0x1cbc2b985f1178e 0x67c13287a50182 0x244c362827b04f2 0x15cc01080d3059a) (w 0x1b0407480f70bfa 0x3427386510806 0xcec2c188c48043 0x3a0409f801d0752)) (q (w 0x1e5c48981f71286 0x1abc07480f713ee 0xcc440e40d389ce 0x2144606884681d3) (w 0x169c39585230a6a 0x1cbc2f88bc70b52 0x9943d289130182 0x1b1413d8279033e))) (q (q (w 0x34c07482cd1226 0x139c36086510042 0x342fe85730806 0x18c42b980c901ee) (w 0x3266a98021801a 0x31a41e785831cbd 0x26bc00a801f003a 0x98c06483f113ee)) (q (w 0x34e010811101ee 0x11840bb85970a1d 0x1de45c584fd0a0e 0x1c9418f811b00e2) (w 0x1c4c55d825881d3 0x189431385970976 0x7ee24c85e10be6 0x1a04136814d0209)))) (q (q (q (w 0x108c0fd85dd0426 0x1fac38b8b2307e6 0x126416680e910aa 0x100c3b987190ae6) (w 0x1c0437784e70d5e 0xc7c07780e11292 0x3a6392864d0cb6 0x11842c48e0f0ebd)) (q (w 0x2e2c1b183650b1e 0x13bc566817714c6 0x46c0388d2b0ef2 0x194420187190e4a) (w 0xb344a486ef09ce 0x1c1c2a8847a80e3 0xfd401b86450a66 0x2c8c4858c150b92))) (q (q (w 0x22341c982610e2e 0x279c03888550fd6 0x1934053831f01d2 0x17f432d80a90b9e) (w 0x19d4010872501ee 0x1c3c38084e70ca2 0x34060872f1292 0xde010876701a6)) (q (w 0xc5c1818edb079d 0x1cbc0a489dd154e 0xdf428d87a10182 0x1c601b80210c06) (w 0x3244a487010e7d 0x29e010872500e2 0xc0c59e8cbd004d 0x1a6c2b98149154e))))) (q (q (q (q (w 0xdc03880a709ce 0x10f2013c0f70042 0x9e434e86e306a2 0x2e2c2d9859704f6) (w 0x8041ed8a9d0ef6 0x9c428885d105a 0x17f403880a7059a 0x1c6436080210e4a)) (q (w 0x252438084030e9a 0x1dda013c037001a 0x2cf402086cd0022 0xc0c40186f7032e) (w 0x1a6c0a48b37154e 0x30439784e70d5e 0x15cc3d0804181f6 0x8407b8797075a))) (q (q (w 0x162a038c0c9006e 0x239c2c783630a36 0x52454e8acd1d16 0x207440f8823102e) (w 0x139c34d84030e9a 0x30439789490dde 0xdc010872500e2 0x15cc24a8040814f)) (q (w 0x11843af40418e4a 0x2e2c215859704f2 0x2a743bd84c109de 0x2174423882d07b6) (w 0x1b0439285fd0082 0x100c166874d0e32 0x214424a882a8083 0x9c03880a70082)))) (q (q (q (w 0x3dc00680370192 0x3431880210e4a 0x9e1b183ce8043 0x161c1b1858f092d) (w 0x18bc01040378b1a 0x118c6ea400d801a 0x1faa010c7f50fd6 0x9fc25340419baa)) (q (w 0x2c5c5fa87e280e3 0x32613180a78fea 0x23a2069c6bb10d5 0x1b2c35786511c0a) (w 0x29b41d340e9859a 0x3ee0a3826c81ef 0x9e4157819103a1 0x139a082c2e504f6))) (q (q (w 0x23c35340e981d2 0x14ea0c8c525134e 0x65e040843d062e 0x3d140fc82c705ed) (w 0x9fc43486831492 0x2e741a687f683a3 0x21a40e888551e8a 0x330a0e8c27f0f36)) (q (w 0x4f422985f71812 0x1bec2f38007011e 0x4ba0fdc5250af6 0x271431a8007135a) (w 0x205a0fdc52503f6 0x118c0e888230ee2 0x86e13f829d0f36 0x86c30181d107cd)))))) (q (q (q (q (q (w 0x7ec0c885250a5a 0x15c0a7879104c6 0x34c41241d1801a 0x15c3c881fb03a2) (w 0x21ca069c00d029e 0x143409c81d18476 0xeac59d85650832 0x1e440fd85250902)) (q (w 0xb341f7421b80ae 0x100c13f87191492 0x15c3c881fb0322 0x340a780d30436) (w 0x1174536422184c6 0x244c524877308c2 0xb342018a51181a 0x1dcc07b83088477))) (q (q (w 0x216207bc6c10e32 0x213c78188250476 0x1e6c069821b0442 0x15c3c881fb0322) (w 0x34e131800d029e 0xdec18a8c0906b1 0x4bc2408b3b0a3e 0x15c3c881fb01a6)) (q (w 0x53c131800d0a4a 0x178404d826681a7 0x26e27384d30d5e 0x1fdc09f854d198d) (w 0x143204dc5250136 0x14940c58cc70302 0x65c496826a8303 0x65a0c5c263027e)))) (q (q (q (w 0x331c2a68ee51262 0x1494231806d0316 0x62e13f82630e4a 0x100c16686c10ef5) (w 0x9fc0c5881d10aa 0x15c3c881fb01a6 0x7420c5c00d029e 0x229c13b8d5700f6)) (q (w 0x484166806d0fba 0x209443588590402 0x7ec08881810316 0x22417380570f22) (w 0x53c131800d01a6 0x1c94231809a8243 0x15742f786088303 0x49433b86db0cf6))) (q (q (w 0x229c3b281f903fa 0x119c1668403016a 0x1694296872508d2 0x604422809b103a) (w 0x15c3c881fb04fe 0x53c090821b01a6 0x26e3d48263001a 0x147c00384af1bb9)) (q (w 0x4bc2408b3b0832 0x34c08881fb0136 0x15c0a787910a4a 0x354a02bc00d04c6) (w 0x3c43f1409b8ece 0x8040df40b5903a 0x34e4118817067e 0x77a054c0a90169))))) (q (q (q (q (w 0xa043cb409b8136 0x3a417f8104816b 0x1abc328875b01f6 0x87439284e70182) (w 0x14b42b980b50f2e 0x15c317809b001a 0x2d605786ac8137 0x26e02b86310135)) (q (w 0x114a074c41117a1 0x14940e08797037a 0x3ee006809b0f22 0x20aa082c0d91039) (w 0x48622788550602 0x1e4407d810501b2 0x1a7462f40d9801a 0x9ec1ef874d08ba))) (q (q (w 0x100c52882d505b2 0x8043aa8869181a 0x17f429688231036 0x8ea07dc00d00ae) (w 0x3ec35d884b0982 0x114c0c8879b053a 0x98c00685250382 0x177a07dc0d90136)) (q (w 0x1c10981058832 0x9e413d86a9033e 0xb3448986c503ee 0x100c36085250ae6) (w 0x252a092c4e70ca2 0x17c439c858f034a 0x1c04787a501d2 0x1b140fb82790d52)))) (q (q (q (w 0x100c36081251226 0x1e5c292859d0bfa 0x36404d800d00ae 0x9e4323845681d3) (w 0x244c36281f903fa 0x1c64069841f080e 0x1e6c14e84030d82 0x36407d80e90322)) (q (w 0x15c04d85fd0a5a 0x15c3188263001a 0x1b206ccd5301a7 0x3ee00380e980f6) (w 0x3429280d9137e 0x15c31880d30136 0x29a006c0570c5e 0x1afa02bc2630162))) (q (q (w 0x139c33a87e307aa 0x116204dc79b001a 0xcdc0e180150912 0x1ef40dc87ba814f) (w 0x164467f891302ee 0x1d3436082fd0616 0x1c3d2807f0806 0x1fe02b80a70f2e)) (q (w 0x6544f8409b8136 0x2314575810906c6 0x2d7401980bb001e 0x1abc33a8bb90d7e) (w 0x1e6c275874109ce 0x34e5378e42801f 0x13ec2b785eb03e6 0x1fb43f589670fe6))))))) (q (q (q (q (q (q (w 0xbf4185800f01b3 0x100c3a686c10f4a 0x3e10e84eb0e82 0x424575851d03e5) (w 0x1abc33a86bf0176 0x426275874109ce 0x1d34360830b01b2 0x87427587410806)) (q (w 0x5bc08440d985fa 0x3643f8891305ca 0x1abc20186c105fa 0x3a06cc21d09ce) (w 0x1e6c04d80d90012 0x482007c00d00fe 0x1de41ec407f81e2 0x1fc3f587f10fca))) (q (q (w 0x3e02b800f0152 0x15e00680b70361 0xbf402b88970361 0x1e5c1db8797001e) (w 0x2ec356400f801e 0x87427386af10de 0xb3c18184a680af 0x17ac02b87f100ff)) (q (w 0x13ac3a085e303e6 0x14742e883ff0b9a 0x1c9410e80c10eb6 0x3c3ab865b0f2e) (w 0x7b4430400f801a 0x26e057865880af 0x344fb85c71415 0xd8c25d84b28153)))) (q (q (q (w 0xd3c3d440b78ba2 0x1d941318ead00ae 0x1d6c27386af0806 0x17ac06940bb8182) (w 0x17340f985910ade 0x13ac3a0874d0a3a 0xc2c060875b043a 0xab2069c4030d82)) (q (w 0xc3413c8b1f0406 0x34c5fa8209105a 0x17f417e84030e9a 0x36613d820681a7) (w 0x34c42e82191225 0x1d0420186c10176 0x1abc05482fd09d6 0x1e5c10e800f09ce))) (q (q (w 0xdc405b81768153 0x26c05487c312d6 0x13ac3a080c10eb6 0x26e3cb821d001a) (w 0x1ad44c5801f02d5 0x3c006826313ee 0x2a472e40b78136 0x1e5c04d80b705fa)) (q (w 0x26e00684eb0e82 0x2a66b085e514e1 0x2d608880b5021d 0x2d40198b951149) (w 0x1d6c4a486ef1066 0x2a410e80890182 0x26c08887970096 0x2172007c00d001e))))) (q (q (q (q (w 0x18c402b404b94ce 0x33fc3c6405784c6 0x18c405889bc8137 0x3043ad851d0b9a) (w 0xbf40078057043a 0x25fc04d400f8f2e 0x1ea2007c797001e 0xb3c3d1405797ba)) (q (w 0x1e946de830304f2 0x139c357814f0bfa 0x3e006800f0f2e 0xf4401983c9102d) (w 0x186418b8363076a 0x5244ee870917c6 0x207c70d88211046 0x139c34d84030e9a))) (q (q (w 0x13ac3a080c10e5e 0xb9204dc00f001a 0x2de10e80a98332 0x87405b817f10b5) (w 0x139c357800f0136 0x4064400f801a 0x26e07485e48003 0x874131897d1a61)) (q (w 0x63c2e38e86816f 0x1abc48982e503ee 0x2ee3cb821d09ce 0x3263d28bb30f51) (w 0x1e5c166800d0f46 0x2a142f5807e81a7 0x17f43a8821d059a 0x1e5c00687a301a6)))) (q (q (q (w 0x4007407f8176 0x2d2000c07f0c62 0x2da03fc7970136 0x2ec00080b51d7e) (w 0x403f86310f2e 0xb6462f40018176 0x1d2413c807f8b22 0x208c10088cf0eaa)) (q (w 0x1b04007852d1042 0x3400084030e9a 0x2a45278862801f 0x34000800f043a) (w 0x1e8c0cc80aa801f 0x3c0008797001a 0xb643a68c5e8003 0x21a43aa840304f2))) (q (q (w 0x128a007c7490402 0x9ec3b98ecb179e 0x1d5420183df07ba 0x1d2410086b910d2) (w 0xc4c60e40a98b22 0xe72055c3bb073a 0x3ab436240b5891a 0x21a205bc4030d82)) (q (w 0x37b43d140bb9d5a 0x431a87a50bfa 0x2d22069c00d0f2e 0x129a074c86313f6) (w 0x1ae418185f1042a 0xb342c880f50a12 0x17f43cf87a30f4a 0x3400087970c6a)))))) (q (q (q (q (q (w 0xa9c63d40d381a6 0x18c405b879681e3 0x1b0436240b781a6 0x18c406941098cd6) (w 0x1b642ac87f68243 0x10bc6728b450e42 0x80c5428bc7026a 0xb3414389ff0a5a)) (q (w 0x1fbc1828de716ce 0x2c468787f50fe2 0x24f43a0879704c6 0x100c3b286c1160a) (w 0x18c400680b70e4a 0x34e4bf80b181a6 0x17842ee80690bc9 0xb344748a8516fa))) (q (q (w 0x129c1358213027e 0x22400080d30952 0x1ea43cb8ead0162 0x139c35784030d82) (w 0x4843d2800d016e 0x8045a487a28003 0x3a4000800d0f2e 0x600687970002)) (q (w 0x360c981f91005 0x3b7a058c62f0001 0x1b041838a2d05aa 0x2de060872f0806) (w 0x1d82069c27b1cc9 0x1a42ef40e98c5e 0x4960448e3f0243 0x292a0a7c78b0f41)))) (q (q (q (w 0x139c357828301e2 0x1cf2078c9490e02 0xe54000416b95c6 0x58c5f740018162) (w 0x1fc419587e28163 0x5de000879482df 0x43b089c30f29 0x60602f8d4282ff)) (q (w 0x62e01988d90f39 0x23141b18ae10f39 0x1e5c0c581810f36 0x17c582816f129e) (w 0x5dc0bf85290382 0x64e4e181768323 0x37dc0dc41958322 0x65e2c889130ade))) (q (q (w 0x6060bb818102fd 0x6664318eeb0add 0x6642b1825b1225 0x12ec0578b4c833f) (w 0x1e94003856f0362 0x67c42341a580be 0xdc457081a51096 0x1c3c02f88c506c6)) (q (w 0x1e5c27587411292 0x1e6c0bf819502ee 0x19d453b419f8302 0x1e6c0cf803309ce) (w 0x65c32041818302 0x1fb43f587ef12ce 0x1cbc3cb81810fe2 0x65420180c10e9a))))) (q (q (q (q (w 0x19f20c0c1771386 0x81410187c5031e 0xde416689130d8a 0x139c36086750ca2) (w 0x1e5c03e80010806 0x2443cd88c506fa 0x5fc02f8181000e 0x29bc396419582ee)) (q (w 0x16442608c0d14a2 0x208c40f881d1036 0x100c3b9874d1042 0x37b4379884a832f) (w 0x5bc0cb8df10332 0x17f40ca85270b42 0x5fc0c0817700be 0x65602f8cb882df))) (q (q (w 0x17c0ca85270b41 0x1e440c58796832b 0x5fc0c08177032a 0x6060c9816f82de) (w 0x1e5c08a82770c81 0x5fc0c0817700be 0xeec187824e822b 0x246451386128317)) (q (w 0x1c11b841900fa 0x11741a1419580be 0x4c43be834b07ba 0x206c2608c0d14a2) (w 0x65e4108823103a 0x5dc64c84531415 0x40a0ccc1150302 0x8dc48c82770212)))) (q (q (q (w 0x66401987910afe 0x52c3cd85fd032e 0x5fc08a8453032a 0x282a084c18102ee) (w 0x3264229810913ee 0x4260c0811502ee 0x4243ca89c31aa5 0x270c3b086310002)) (q (w 0x18c43b0410982ee 0x52e1a0898a822b 0x5dc4e180e90211 0x426208876c81d3) (w 0x1e3a0c0c62f02fd 0xa04074419581ca 0x22ec1f483cc832f 0x16240c782a08333))) (q (q (w 0x33464384ed174e 0x10640848a8b015e 0x32cc3d28007046e 0x5fc02f80e906fa) (w 0x3340b0879c819b 0x1e5c3cf80e90402 0x1e443d2819102ee 0xb2c53b8c6a819b)) (q (w 0xf2c51d8033065a 0x100c1e886730d82 0x1e6c14e862b1292 0x32cc3d284bb0c2e) (w 0x5dc02f80e906fa 0x3a2066c0cd02fe 0x91c3cb80cd037a 0x5fc31880e90f2e)))))))) (q (q (q (q (q (q (w 0x3360bf86311aa6 0x1dcc4608bcf05f5 0x92403f41098e32 0x22d4100886900ff) (w 0x14b42fe88211046 0x3a4201874d0d82 0x3340b7819702fe 0x354c0bf863102ee)) (q (w 0x5fc317817f0c62 0x3cc3c840cd8326 0x11e2074c177019a 0x3a2079c79b019a) (w 0x34fa04bc177012e 0x25fc52941618106 0x260c0b08c0d1b6a 0x252437784030e32))) (q (q (w 0x6460668b9482df 0x5bc0418d5f1e65 0x100c36081911306 0x25c3cd80e9019a) (w 0x260a0cbc1770ae6 0x3a45ca80cd02c2 0x586066809702ee 0x2d646ff82050499)) (q (w 0x200468e846102de 0x100c38c816107b6 0x14ac04b879b0d92 0x5dc07480cd032e) (w 0x3ca0b0c79f0f4a 0xb2435840f3812e 0x5ec124881908ca 0x1d5440088b310ae)))) (q (q (q (w 0x407983db10d2 0x58410080970f36 0x80445981be81e7 0x107c40b417b87b6) (w 0xa3a0cbc161019a 0x6fc57485530d66 0xf6c400885712f2 0x21a43aa82491182)) (q (w 0x65c0cfc2010806 0x3cc2fe88ad11fe 0x58400080970f36 0x1e5a079c79f0f4a) (w 0x260c0b7845b06d6 0x1e6c20181910d82 0x25c0bb8f57019a 0x16741d1416181d2))) (q (q (w 0x23436e80cd0a4a 0x5dc7ab81611932 0x23607980e9012e 0x445688ff033d) (w 0x23406684f28003 0x584296808d02f6 0x33435d881681d3 0x17f400040cd811a)) (q (w 0x25c3cd80e9019a 0x63cf87a5011a 0x37340a28ee709c9 0x23628587310a9e) (w 0x25e41482290ae9 0x60c981150001 0x5fa035c06b000d 0x1d9a066c00111e2))))) (q (q (q (q (w 0x5fc00080cd0c62 0x1ea404982f88003 0x1e0418f8d76819b 0x1ef204bc0971c42) (w 0x3a63da87b9109a 0x3ce25c80691919 0x1e6a08ac2251055 0x24e452841619606)) (q (w 0x5de18b8b2282df 0x5fe201871909e1 0xa8c000c1810001 0x429486f48303) (w 0x7fc5ea857e8323 0x1340008e7f06fa 0xeb41be8d070a52 0x65e3cc81938002))) (q (q (w 0x175c5ca89050f3d 0x64c57a8d010066 0x3504003419f8002 0x1bd40cb819f01ae) (w 0x6466a980010322 0x320a0cbc56310c1 0x20444338d790eb2 0x21aa0cfc4030eca)) (q (w 0x1f0c60b41a5832e 0x2d4c3ea41b990a2 0x21f20dec563105a 0x461182c30b86) (w 0x7461b18c6e8387 0xddc5c0848917fd 0x1c4d88f71082a 0x15f20efc001014e)))) (q (q (q (w 0x2ee42c8803303a2 0x139c33a8563101e 0x7463cd850b0e86 0x7440f6c5630fd9) (w 0x63c06781df0f4a 0x12ec50841df8002 0x29c3c780071ee2 0x7ce00084030ee6)) (q (w 0x63c0f982d703a1 0x1fc20efc1df0f4a 0x1e8c0ef81ed83da 0x77e0c786350322) (w 0x196a0dcc1b910a5 0x7ce3d287a30ac6 0x77e0c7819103be 0x20ffc22d0001))) (q (q (w 0xb7400042059d46 0x69e0d38000840f 0x2104ce7f0001 0x35c000421591ca) (w 0x33e067800081af 0x206ac0d50001 0x31c00042198572 0x3460688000818f)) (q (w 0x2065c0cb0001 0xafc000421b8576 0x8861608000843b 0x2112c2bd0001) (w 0x6040d042298586 0x6760c0819c8343 0x2116c2350001 0x8e4000423599b6)))))) (q (q (q (q (w 0x8e615a8000846f 0x211dc2df0001 0x6044884247856e 0x93e4a38000849b) (w 0x212cca470001 0x144c000425b8a06 0x9965ea800084c7 0x2133c5150001)) (q (w 0x1a440004281936e 0xa2e62380008507 0x3362147ccf70001 0x155c000429d8302) (w 0xa8e50380008543 0x2152ce8f0001 0x353c00042a79356 0xabe6cb8000855b))) (q (q (w 0x2e6215acd8f0001 0x233400042b78302 0xaee5bd80008573 0x215ec18115a9) (w 0x350400042bf975a 0xb0e5df80008583 0x2163cda50001 0x376400042c98b56)) (q (w 0xb362e280008597 0x2167cc730001 0x37ec00042dd9a42 0xb96300800085bf) (w 0x198a173ce1d0001 0x2e4c00042ed8302 0x3160c080c485ef 0x217dc9090001)))) (w 0x35fc00042fd9822 0xc064c6800085ff 0x2181c6050001 0x3059c2e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,186),(1,17531416866987303042629638),(5,70730425570698803507068954),(6,11142315362309238022189),(7,4169450605496899067936),(9,7261360160768925175141195976376392),(10,1728719),(16,614090803299686581121765867550),(17,995415378846400626),(19,113812742193227),(20,963884132261617799),(22,827030388608137522873677111307),(24,74962256073004386170961950),(27,71032730596343301026758716),(32,614090803299686581121832976414),(33,58488323967003641029886833213271261190),(34,69823362131476081516896302),(36,8006855318471955243054),(37,8855491124144945102947),(38,102816619053134),(40,113259295326255),(42,6491079259499060025380551220469770),(43,1441288224227385376),(47,136903090692231),(48,544750443698991235197847158899),(49,66498705523626005490778259),(53,124255216910450),(54,15033630753),(56,8120623154),(58,842272646725001249),(59,75264635128894884081279129),(60,1035927973074952234),(63,911160140858074423098671046704),(66,8080525187430506258478),(68,1761313),(69,33068972508494168070093288055569003944754427453455),(70,41210936227055470990817930188734390359),(75,56829527426905171605481103130853531735),(77,1008893737302343713),(78,1040449725315358862),(79,1585390228767113248),(81,118761685901513),(83,9187464955237143470126),(84,34458555305116079971754016),(85,1121523315238363295),(86,968390482010407065),(88,1044962121035604014),(90,1121523315238363289),(91,2434166482140456045197816488050720),(93,1116954833686224928),(95,914293953456300074),(96,420),(97,6490952952744032903467831902076958),(98,34457706651298199509360650),(99,10671595675),(100,1117024656701612092),(101,10537361555),(102,1117019163707301985),(103,14698127515),(104,10671579283),(105,59485386977857125768495071762244272166),(106,14698143899),(107,14698111123),(108,33852026125760589877067820),(109,119857371906203),(110,792727004046802990),(111,74961444416261848979669079),(114,53328461668378),(115,1117019163707097185),(116,846820508149536190439751344152),(117,1117015863494377505),(118,50583642456090),(119,10604478497),(120,8522940745993075220505),(121,986405979695562867),(122,62129588371516),(123,68457209404461078993900458213510602784),(124,93698650796005209822994463),(125,123155973718049),(127,157232310509594),(128,1288047087694594062),(129,157232310509582),(130,1017933924255555698),(131,299615947693211562209639137307),(132,68457675954360090751401372893263036448),(133,1630365194696343594),(134,767597786022712930380598886431),(138,8265069172312930631712),(140,542281209981927381692559122446),(142,981870490875019297),(143,716158112457564193),(144,124256760520818),(146,1017933374499471393),(150,8486322022506594091054),(151,1058472921126355058),(152,4427732050177400733728),(153,111234457600773039487164461),(154,222104838832168),(161,222853085496380382776201043996),(162,1117005965138223182),(165,70730646931632093517693062),(167,126447595741231),(168,6125540257300004097690147737665578),(169,100616656707630),(170,92919940833326),(171,127004935774254),(172,871584749544235018415329902624),(174,1040455772025462919),(175,1058469619772219438),(176,8080637759273946513440),(177,127004801294382),(178,69823546725036846611693599),(179,10551947481160811274251),(180,1053962173464821895),(181,4132543606551738818600),(183,614085967227473207596039979040),(184,12987588814962026987552),(185,891425031574052344718489616454),(186,72543814300120751429386270),(187,13355376722),(188,792727002435403815),(189,4169423581151966388256),(190,127006882013353),(191,1116978476005122080),(192,59),(193,1085494515131858990),(194,508965587872505898),(195,391843957598060575),(196,9150666051479267647654),(197,1121523315238363278),(198,131945153814560),(200,72544220182543468267290670),(201,1058472370967797806),(202,85768416788506),(203,74961886858876100012761130),(204,614090803558139193378997846158),(205,32340684347767820887670790),(206,1342097980676988938),(207,74962256307231158273204330),(208,1342130966025822218),(209,8892366574258851520558),(210,74962256289156282127835178),(211,15772000427),(212,826971452515142071626267508750),(213,911198831170347113478928072752),(214,128654404575279),(215,463918595677175822),(216,2147737626),(219,3925385819705789048481302547171431579302223899),(220,72544183289055313868357674),(221,12618036865563303231567),(222,4665464287288419999254205520232480),(223,297139765346468063436345835552),(224,1080993118353580239),(225,70730241049201681710137459),(226,842273747243212914),(227,6899838974626769027118),(229,39881383673102817684724572557071204399),(230,58491792259051910611248842437237645338),(231,130307833036989),(232,2564883820745492200061779200658953569944469535),(233,96722773211589328304013344),(234,71032915266509249379713071),(239,39881505382419649997557779445113053230),(240,1360113478899417102),(241,1360113478899384334),(242,1360112928808026126),(243,97318256042030),(244,97318255845422),(245,94019452526638),(246,72544035390783627100241950),(247,36574249298940924623806496),(248,270246766115545114),(249,594281949503941154850361131041),(250,833264898251276334),(253,9150643533476633919534),(255,12148170899),(258,12148170866),(259,12685058205),(260,15771983918),(261,72846414752957380297039918),(262,1116979579208007713),(263,1013431422864801934),(266,12013584498),(268,12013887643),(269,12617924778),(270,12617859226),(272,103366039781530),(273,106394327545140722933628960),(274,12617924762),(275,123157584527393),(276,11946770586),(277,69823103471688896651460639),(278,12282388594),(279,6936818037214422122542),(280,842273747042017394),(281,1121499123901980838),(282,11611234350),(283,12013690994),(284,12685041835),(285,12684992669),(286,819754100241612915),(287,517970588104056911),(289,1072090532207288853196399968287),(291,12684976283),(293,53332219985949),(294,86322065752154),(295,10671579270),(297,115461137539186),(298,103916131229862),(299,72544183262030423676157994),(300,124258908299378),(301,128657021624367),(302,9150666051477992169518),(304,856757880895007686586643243027),(305,8486331036854419079215),(306,120410080436338),(307,8375614537016328380462),(308,170428060852274),(309,170428060852262),(310,170427993702438),(311,1040455772025577518),(312,12987052816778924843040),(320,93468824330354),(321,1080993118353178778),(322,871539107022875661303279779865),(323,114861826256151609975734325),(324,25841274978329),(325,136904365744242),(327,103364831731866),(333,1842038771739328544),(334,1008893738108371040),(335,119853277642784),(336,1058470171877425198),(337,129203757498414),(338,95118091730990),(339,12416622746),(340,66192894945468348769763359),(341,4766908537162942745316768503562271),(342,12617728134),(343,824252201572737178),(344,36571740181417692946882566),(345,1121499123834781831),(346,7453304323040562561070),(347,1918668573440794230794),(348,103366375325810),(349,101167352037490),(350,91284894117780385517895718),(351,136903292002418),(352,15771689006),(353,1017914133247639666),(355,103366375325843),(356,103365704048686),(357,124257230577778),(358,101716369686574),(359,12147990675),(360,1932167400074641440),(361,8855473083357954695207),(363,10402136095),(366,1058466321237434482),(367,124259511984242),(368,235851150450770),(370,986385086827159598),(371,120960977100914),(372,282276625233717865230715060255),(373,1445778640318627872),(374,3320540048901900681222),(375,74961887300278891743961121),(376,114363101929518),(377,75264155662188648540119154),(378,1396146674501828639),(379,14698111110),(380,1035928528602734689),(381,10537361542),(382,12684951709),(383,1117016964683849842),(384,103366375194758),(385,1058446528081870894),(386,103364630200434),(387,175925887434784),(388,175925887369248),(389,1441214006856851488),(396,4243233072146943696927),(397,981847947598291023),(409,9150580456140795289631),(418,8080218893171848118303),(425,74961665939299977369673798),(427,995414828620832910),(428,127008761258150),(429,1288072926284996615),(431,1040455773166624969),(432,15975272211790069760031),(441,15348200029416728420384),(442,1666456664817950770),(447,8302021240248908120221),(453,299616249887921613549110288410),(454,126454307012669),(456,1630361895557537869),(460,12765664863547799822362),(461,9150512868057027969055),(462,127008090284239),(463,8523382168583600185458),(464,10470228001),(466,1558296054712647754),(471,299615947840961172228823924768),(476,1504246261309063182),(477,1121523315238363340),(478,8855495625552529277082),(489,19940387560789041385337679253787181088),(496,2332742040212813377453618920423455),(497,121502545084448),(498,1085494517681938478),(502,9150580471538992431218),(504,932333094467321902),(507,34759827421229969580310534),(510,8855446074953323741216),(513,413),(514,2454453841690544221455374980022290),(515,1585320400450592800),(517,118211795902578),(518,120410819158130),(521,120410953375858),(523,118211661160562),(524,120410684416114),(526,963886882650996851),(528,1121524412870746278),(530,594278926746589195713894416414),(531,8855419053355559501905),(534,136351656902713),(536,15054128497742792220704),(537,194065950040078),(539,1058472920723677298),(540,1103511116020621519),(542,188022394642502),(543,136355885293757),(544,1121523315909517519),(545,13960339591),(547,188022327492678),(548,7140022271288687837966529754488864),(549,188022394642514),(550,1558295504352788506),(551,2147737614),(552,247724369865023502),(554,8670956105778502885422),(566,123323420545412667009138713),(567,1032514536947242088814227193882),(569,986391135013650566),(571,927828394858102817),(574,3221487645),(577,114856808120259114409836573),(578,66524480462880),(579,1441214007192444960),(581,119311441690777),(583,123709622419609),(584,8855446074953323733024),(585,58492806419150407278871016666481418272),(589,871584749101432031530571120672),(590,7140002459412134578421847812661280),(591,1396172513092231215),(593,53332488683552),(594,66528171720760),(595,3758546994),(596,579420621525262547955529220151),(597,1445708812874612768),(598,10469253151),(600,936862535503831086),(606,1747449987975569480),(607,12322888955435275247623),(613,1040455772629254190),(615,224858248552505),(617,66528238829624),(618,12987624806371220529184),(620,113648177331480814831722524),(622,66194370739048437453832234),(624,544998782669348889),(627,432),(628,34156139337732942140399648),(631,63778184716348),(632,12987624806367529459744),(634,7674777888648294613039),(635,931005871798895143896989761566),(636,12765628834750780792858),(637,1080992564033462302),(639,103915459821614),(640,93469830922286),(642,117269752542751101043810383),(645,424),(648,129207314800787),(658,129208120270962),(660,15436898419),(661,15705333875),(663,8634058125027579256878),(668,891425031574052344718489354278),(669,8523413684433464639535),(671,109416642166234889975349290),(675,517972787932479526),(682,113652235457531251960594505),(687,43433863675935),(689,517976086736068650),(694,13651707627107141738546),(699,8670811982342277775406),(700,60149737269758787654810196241998233606),(704,569514684466311547505743290383),(706,936862535235395630),(717,614088081851533394453029871662),(721,8782565635006407006921444039057414),(735,67707446668599122955862047),(737,950359589014364275),(739,170435509936178),(743,123155906756641),(745,1044962121572474926),(746,4169446096400049102880),(747,124808731189362),(748,63779392733266),(749,134155586650226),(750,134154512908402),(751,124258908258418),(754,87420973473838),(755,1085494518957285422),(758,36574175493933735849885736),(762,136905640812658),(764,11812266030),(765,8265123213310039875616),(771,1121523315976249390),(774,4169401059855294529567),(776,53330005327897),(778,1044962120431624238),(782,1053945129088532527),(785,1040455773166034990),(788,97024377391585950889074720),(789,53332488618016),(790,8597218666330316947502),(795,213856219643910),(796,12282224774),(797,11806425144171730042905),(798,70730056608798486437978159),(801,222652312666118),(802,224851335921670),(804,1058449279075696686),(805,3449143),(806,1008919576832491553),(807,7785513052),(809,66528171753532),(810,2213825487468602114080),(811,8670987630975223283758),(813,1035951070201561121),(815,932333094467485742),(816,1062978719843835950),(818,111230030895630445860749342),(819,3416349),(820,4206132396422405898246),(821,3383583),(825,3514655),(826,3547423),(828,216057524879400),(831,213310893555784),(833,66524144861216),(834,8634062628076712517679),(835,36573216047057574356574222),(836,3186987),(839,3350827),(841,1085494515199189038),(842,1040445324785672238),(843,3579078225697653907481),(844,255041945181199821217651351566),(845,3547439),(847,72844680538322124657705006),(848,932341891231440942),(849,8670866033784344657966),(850,8523413693780991590447),(852,1040455770548789294),(853,4169211886128809115673),(855,3547447),(858,579425459663898571157533876270),(859,71032915316054894205812850),(860,62129588273200),(862,13355951674954057736271),(863,10551929453568162258970),(867,126037084249175721389563930),(869,3547457),(871,8338914727844826472562),(872,2957639),(873,27506272503542194532073478),(874,517972787932512298),(875,222656742391880),(876,224306009833544),(879,3318087),(882,3579069218500345569320),(884,26391433527334),(885,8670811972445196402734),(886,3481935),(887,3514703),(890,1080993118353317934),(891,463901001410535438),(893,1085494518957006894),(894,932341891030114350),(895,3449175),(896,3514711),(898,8523238035801391841326),(900,1630365194696540234),(901,1121523314097201198),(902,74962256293718159294316590),(903,3514715),(904,1040455772629164078),(906,72846303838283764163731502),(911,1040424983082360878),(914,704545),(915,391858252860145695),(919,3449191),(920,3481959),(928,3416427),(929,3481963),(930,12617998470),(932,544997681010171936),(933,6715330999843625779233),(935,321),(937,1040424983082450990),(938,62126433886240),(940,1117021357562339383),(941,3449203),(942,1032478264744939676290152759368),(947,15033688097),(951,103915929870504),(956,8855364983771751915550),(957,1441214007192518703),(959,3221479453),(961,3579078221300144398361),(962,12987052816778588848157),(964,4243215057748501389391),(965,56628607377455),(983,12765845015779298992207),(987,1117015867252736089),(993,1080992568462647392),(994,93468018745393),(998,1085496717980688557),(1003,12987624840456080990240),(1005,481935193209544730),(1007,1288072927291637791),(1011,569518312424578215683681878046),(1017,70730646661362233630933022),(1019,66527433523256),(1020,53332219789341),(1022,36574249231379233027620896),(1023,981871590655082529),(1024,508960090113040416),(1025,11142297321521979711530),(1028,9150548930945954291766),(1049,7505070978810781986970028349177906),(1051,59487983428382150590640564383324520527),(1053,8486511197880870289497),(1055,11807033199947459985440),(1056,36574249231379232960512032),(1062,12618090917005437362255),(1071,4026925088),(1076,62126165450784),(1078,132503030833198),(1080,409845160357371918),(1084,708172733762614003680923615263),(1085,9150621011627119288416),(1086,1053962723422486682),(1087,270242368069033998),(1088,544983388365643801),(1089,96766553079847),(1090,26297162157928485549760538),(1091,1540287703248683087),(1095,1058473471284658290),(1100,74962256181103973447884832),(1101,1466511),(1107,4026990640),(1110,3506223),(1111,891425033308082321392344514600),(1116,100063678693408),(1117,9150666051479267770566),(1118,9150666050926557913120),(1119,9150666024533581226016),(1120,15200626076826045120544),(1121,71334740879533037279838348),(1127,1441214006924009504),(1128,12986944727088460570656),(1129,109412029908202684592807978),(1131,940943845724080294948726726754),(1133,1040440377856114857),(1136,594278926303651164063239766046),(1139,1360149213027319846),(1142,13577348635934796931113),(1143,8080516178031825715357),(1144,16711401505),(1148,287),(1151,3514721),(1152,14943150779229098213407),(1153,238046415151118),(1157,30238650351630),(1158,284757040223115861970487869471),(1164,1040432681274720302),(1166,986407080079966322),(1167,3481903),(1168,871584746998291568732192563232),(1169,123709286916303),(1170,53332421525578),(1171,2629943),(1172,247724370334842905),(1173,10994750418568285085706),(1175,1441214006319906845),(1177,12012945463),(1178,963870386419884166),(1180,9150593984536427307062),(1182,3416445),(1183,128105185640615),(1184,1117015865104793657),(1185,932341891298746414),(1186,1085494518957351078),(1188,428),(1190,11806997156850347401248),(1191,3416411),(1192,1058472920119394418),(1193,108203104070562660382826534),(1194,2914918868504595922975),(1195,1085494517078237230),(1199,1053962723153895571),(1201,128653330300989),(1203,8633787858466026315806),(1205,8634112177563386011744),(1206,8265123215508995563547),(1210,123159933321309),(1211,129206173802669),(1213,1396182408629731359),(1214,10671562886),(1215,1302681),(1219,6936818044912748806259),(1221,1053962173465280654),(1223,175925618802717),(1224,517964540790104090),(1225,522468138336845856),(1226,8486484158686758821927),(1227,164380478373928),(1231,9150638968851158327395),(1232,14429708422),(1233,1761439),(1235,1058472920454586482),(1236,2332729671694044334416522490560518),(1240,986406529451647123),(1241,9150602992287317287026),(1244,1918659564040838266886),(1245,123323421648804472460861472),(1246,1116979576859156510),(1247,15503999111),(1248,132503030800430),(1249,1499295),(1250,9150666051479267237934),(1251,1666398390298755122),(1252,69823804902845404135489591),(1254,8670811987840976789619),(1255,136349642858551),(1258,990912328639144095),(1259,6899902032168378056819),(1260,132505379938511),(1261,1269894),(1264,96723216208173269390852128),(1267,1008926173902356513),(1268,1013430326775996573),(1271,1085481323139809415),(1272,13355960682153647882282),(1273,96768432947246),(1274,481935743771099215),(1275,113810124955694),(1276,136343133224992),(1277,16106528815),(1280,136351656050720),(1281,1117016964482875506),(1282,1044962122311065646),(1284,9187320821353880273010),(1286,986406529451376754),(1287,8855446079355061403737),(1289,1013431426891849943),(1290,121510599155912),(1292,120960977658003),(1293,16107610289),(1295,132503232192558),(1297,123709890977992),(1300,486447589735653418),(1302,3758489632),(1303,136355885252797),(1304,842273747041992818),(1306,1013430876934242385),(1307,1017933926604423282),(1308,8486484171882576412759),(1310,1008917377675583581),(1312,1761463),(1313,120410617782426),(1314,1080993118353334442),(1316,4026990624),(1318,32989040082969),(1320,53332421574688),(1322,127007620407462),(1323,1445686270402805791),(1324,11806997156854105505824),(1326,986391685037965471),(1327,3579064714900986708000),(1330,1540297598853333017),(1333,517972787932028935),(1335,13577312604388663763017),(1337,1085494518957400233),(1338,12987052816778052313120),(1341,63779392602162),(1343,1288072927291629594),(1345,2878011856362208878602),(1346,63779258589244),(1347,1711543786435682336),(1350,1585320401255989280),(1351,118761685926023),(1352,792726452680319022),(1353,114363102478471),(1354,118211393175687),(1355,5903665253400881897533),(1359,58830449360938),(1360,13208413754460270772294),(1361,8338910223695779127410),(1362,8302021240799134081227),(1363,3758546982),(1366,71032952232058840738758770),(1367,8560329705974532849870),(1372,63228026216518),(1374,481935193277063238),(1376,1117016966630621298),(1377,7018293144695921463842028973703194),(1379,470998320466051795553780915749505871372314),(1383,1466502),(1384,10551947455322220896270),(1385,127008760782983),(1387,12175256457150223441930),(1388,409871001766641678),(1389,8486515704233438339277),(1390,86441553801710807428620317),(1391,124259109585010),(1393,27448025128),(1394,26297235985448724523532298),(1395,932338592495231022),(1396,1837521980254511180),(1399,7626800098753644282063944331755574),(1400,4543650976844674457477683794411550),(1401,56630755123279),(1402,1058448727105191982),(1403,50029926801427),(1406,53331682918429),(1407,5906292806),(1408,70730241085243671794827379),(1409,8080367511959618904096),(1410,3408030),(1413,1008893184392298522),(1414,225331384385924658206408327174),(1415,5030592233855168493473991294713886),(1416,36573990976962201026789408),(1419,819742001720664094),(1420,12282175634),(1425,5839142982),(1427,1116978477548183583),(1430,1711431637659377756),(1436,222105442877480),(1440,1728646),(1448,103375628089504463476801554),(1449,508960089508675613),(1450,14020070494803673833564),(1452,508965588275159088),(1455,1761433),(1461,1017933924591100018),(1462,522480784801194034),(1464,63779258458189),(1466,1013430323218956363),(1467,981897974974750798),(1470,91268995489841),(1474,12618090908207934595091),(1475,1085496717980852429),(1476,1121523315976560841),(1478,26297162157928485549760526),(1479,544998783407841367),(1482,131956429406289),(1486,544988887064903712),(1487,11142914397691439341610),(1488,102816619585670),(1489,911196413097220814963944988702),(1492,986403230916870298),(1493,846779546565034098),(1497,544998784414605372),(1498,8302021239149329752179),(1499,1116992773346951200),(1500,10551929453568162258958),(1505,127248593081348227167084599),(1508,13208413748962376736809),(1509,111829881547431942942285874),(1511,940870701837821535947617566792),(1513,1121520566459342962),(1516,1080977165501472815),(1517,1117016964952383602),(1518,1441218405239021600),(1519,2877899250978160459782),(1521,1657386792460615727),(1523,990912328840200339),(1532,936862535436583047),(1533,63228026224727),(1534,123151476981792),(1536,113648177610738079072419930),(1537,1008926173902381086),(1542,53332421509152),(1543,4464621032526035189812),(1547,517973337956999210),(1548,213308745850927),(1549,1824007878944710662),(1553,102816485294234),(1554,70729761325728686972256298),(1559,119853277708320),(1561,1504280895992488006),(1562,86441184830811531334901786),(1567,846779544954364018),(1570,67707889498577370117046302),(1573,1040428282355720238),(1575,120410416431258),(1576,1040448076048335047),(1577,1117019166458962054),(1579,86871888076830),(1581,16174530593),(1582,131945422250016),(1583,7464223873909382567510261274902572),(1585,1441288232414707744),(1586,103915862761628),(1590,1017933926738837618),(1591,986402131404865678),(1594,1040455773166624934),(1597,1540297598853234713),(1602,1666430276538884178),(1604,846779544618713202),(1606,8080637785666051260531),(1607,8486511180284925698087),(1609,16375767154),(1610,114905475416096),(1612,127005875298350),(1613,343),(1614,86866720579599),(1615,113260301246479),(1618,123155772080189),(1619,1058469622188712090),(1621,113813212414094),(1622,819741999438757902),(1623,12322934001327489499150),(1624,1396179110094749715),(1626,990912328974418034),(1629,106393515591103980252037152),(1631,846779546632380530),(1633,8523413693231168536710),(1634,1058472919313989746),(1635,1058473471284396146),(1636,2351151),(1638,9150566911256583331915),(1639,15532703508846179180599),(1642,9596829727),(1643,72544220164525770350887084),(1649,224308023312483),(1651,12322906976431257542726),(1653,569520125813064405312535650375),(1655,569518308734706944349917413407),(1656,8121131123),(1657,1017931725836279922),(1660,8634112154473641828406),(1661,8486321976872633163830),(1662,113260302065807),(1664,1058448728715903022),(1665,886458763679773548575596142639),(1669,1751939288917991434),(1671,1116992773749678110),(1672,1117024661197946937),(1673,614088989689704316686761353303),(1676,12322906976431257542670),(1678,12987016787981905813536),(1679,13577348635934797389872),(1683,8855495628299160141870),(1689,69521499696976107013406751),(1692,8265069173412978876431),(1694,1117015863091470423),(1695,7896134288640320413774),(1698,8634085116382599127127),(1699,7895918098815776399390),(1700,8892344068353730928655),(1701,128104447197230),(1702,96768432914478),(1704,1008921775722152029),(1705,15033679905),(1706,8855364996965891448886),(1708,7600878300365559554063),(1709,25390246441291430295126031),(1710,1540279456911474719),(1712,1053962723153666195),(1713,7600743158843244470320),(1714,120410617364573),(1715,1049437680767713326),(1716,13208386729564038815782),(1717,1058466322848104590),(1718,108202698242195238399959087),(1719,1630365194696540202),(1722,1080993118353195178),(1726,13355924648408021327914),(1728,12617998483),(1730,986391685037818015),(1731,1098998718152204402),(1732,911196413097220790224933363760),(1733,1121520566727778418),(1734,1116992770998689846),(1736,1099002568590942322),(1737,986407080079450226),(1738,990912328102273181),(1741,4169401056007138213937),(1742,1269903),(1744,109412029935226482185691215),(1745,1040432131317530791),(1747,8855473096552094556231),(1751,15033663521),(1754,479173070185680136428511368532915827367968),(1755,544998783340732503),(1757,7626485627525553365355790273511464),(1759,544988887333396512),(1763,126456051392551),(1764,8265123242997524987979),(1766,886401642377635721902182555727),(1769,9150620988537844391975),(1771,981868287690743863),(1773,117661570236615),(1775,8523287577596651708530),(1776,129207784317098),(1780,1396146674501730335),(1786,222657614946376),(1787,1612345298024603689),(1790,74961001415156162498355282),(1791,224306882388040),(1796,5030607096387792982256306088050719),(1802,1013413282802032797),(1808,103372308143979643743690822),(1811,7600770157349183938586),(1816,8634058125025498742919),(1822,13208337187768711716937),(1823,8338910223695174844530),(1831,113809051148334),(1833,1823983689688825871),(1835,15717769847113483886411791),(1836,1013424829015400495),(1839,93469629595694),(1840,10604445729),(1848,1116992773615460380),(1849,12765556771658379026443),(1850,1117012562409168989),(1851,27504981055796855435386886),(1852,12684034080),(1856,96768164479022),(1859,96768433111086),(1860,113260167282749),(1861,108202661326189092844003375),(1862,8634062633025789968498),(1867,136345952133207),(1868,10469744731),(1870,70730646877534465519370282),(1871,9150593986729276547159),(1874,123155503587415),(1877,108203325485551235583762470),(1879,1040455772226789511),(1881,16644489273),(1883,131951865233469),(1887,87420772081710),(1888,225330477396380492665574211590),(1889,9150598470542459920441),(1890,12027736552154121953286),(1893,436900295977967656),(1894,10552357313124948500494),(1898,8670960626971792859293),(1900,111834161457776018038775858),(1905,1499289),(1907,1080992567254687822),(1908,1117005969499996217),(1909,1053962166686457949),(1912,108203104088588605979025455),(1913,10552249226735435120654),(1915,123155906789409),(1918,8265105228602035347534),(1920,136904231731281),(1922,70730241085246424063623283),(1924,927827291655610446),(1925,1080949679992873053),(1927,114856808354500720858873916),(1932,1368210),(1934,9150666051479267893455),(1940,1040455771018895529),(1943,1080972771750322257),(1944,8634085150470546735193),(1950,74962256293718160435380270),(1951,1040432681274703918),(1955,14429904920),(1957,101167352037510),(1963,16644964449),(1965,846779545021571229),(1977,1657386792527921199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564326 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2186ce150001 0x3d6c000422f845e 0xcae30e8000864b 0x2196c63d0001) (w 0x28c400043319b2a 0xcfe4c380008677 0x21a0c6490001 0x275400043439a02)) (q (w 0xd3e32b8000869b 0x21b2c95f0001 0x2824000436b91de 0xde66c2800086e3) (w 0x21c9c6610001 0x1a1400043959756 0xe9e6c080008747 0x2026c04d0001))) (q (q (w 0x8cc0004085810a 0xea634f80008467 0x21d5c7450001 0x1f3400043b793ae) (w 0xf5652e80008793 0x21eccddf0001 0x361c00043e799e6 0x7160e2800087d3)) (q (w 0x21f7c6a30001 0x11cc00043f58dd6 0xe0c080028823 0x220fc6f50001) (w 0x1084000442b8aee 0x10be55180008843 0x2014c0290001 0x2f6c000443b91ae)))) (q (q (q (w 0x115e382800088a7 0x222ccc230001 0x184000407580ea 0x119e0c0892a80c3) (w 0x20d1c1a30001 0x27a400044699912 0x11e62cd800088e7 0x2022c0450001)) (q (w 0x3e4000447b9daa 0x11fe693800081f3 0x222ac4550001 0xacc00044819742) (w 0x71e0e380008567 0x2118c2310001 0x2bd400044899362 0x125e0c085a2892b))) (q (q (w 0x2174c18105d1 0x273400044af90f2 0x13160c085788967 0x2266ccbf0001) (w 0x6040834001987e 0x50e0c08142820f 0x1e8a0c0c1810485 0x12ec19842438322)) (q (w 0x3a742be8d1d06c6 0x100c38c81bd0b22 0x30d20dec50b0e86 0x12ec10f862b05da) (w 0x384067833109ba 0x139c33a835b0932 0x138e54f836d06c6 0x29644c78a8701b1))))) (q (q (q (q (w 0x165427187d91e16 0x20c442e804b182e 0x1dcc36081bd1026 0x90c0dc81ed0806) (w 0x7cc0ef818f0322 0x4f206cc191031e 0x19c1db41bd8a02 0x33c0f6c22903bf)) (q (w 0x29c66a812c83e7 0xa9615281bc8487 0x2bc01984e388b2 0x120a272c6bf1772) (w 0x203440887c909a2 0x7cc121879b09ca 0x139c33a84030ee6 0x1e440c8863501b2))) (q (q (w 0x90e16b81c283e7 0x120e42a80e50fb1 0x33c12188e10fd5 0x64406c81f30386) (w 0x33c28e843a81b3 0x1e943d18ef70cb6 0x142c3b9874301b2 0x41206cc1910806)) (q (w 0x1f22082c007042a 0x219a0f9c8150f0a 0x41c35f42438216 0x204c42e886b1a22) (w 0x18aa083c4e70cea 0xcbc79780151aca 0xcbe6378377062a 0xd8c42987c30af9)))) (q (q (q (w 0x142c3a18c6f065e 0x13ae16b8790865f 0x393c6c5818f065e 0x149c31a82df000e) (w 0x3a32197c0d90322 0x3822276cc6d0432 0x1fba279c499068a 0x13cc3f287f5075e)) (q (w 0xaa441543af831e 0x1e7a154c7eb10a2 0x149c276879b075e 0xebe0c880d9065e) (w 0x13ce42d8db5105d 0x15f429883b51059 0x125c27985910876 0xfcc5918da70022))) (q (q (w 0x2ee469980af10fa 0x1dcc38c84990d7e 0x1bb427386750806 0x3b2a1dac50b0e86) (w 0x2e8c0988d1d0aa2 0x1fc43f287ed0fde 0x1d3438c8795076a 0x1e6c0c782a90806)) (q (w 0x4f40b685fd09da 0xebc29382350516 0xaa606c8191065e 0x104c36789b3000d) (w 0x33c72784e2865f 0x1020f9c1f3000e 0x12ec17381f309ca 0x1063d4846304e2)))))) (q (q (q (q (q (w 0x10440684e50fd5 0x1c6433a832f0f36 0x644293840309ce 0x852020c2a901b2) (w 0x1e52053cc6d014e 0x139c33a879109ca 0x149c02080a70f36 0x10615480d90322)) (q (w 0x452053c03302f1 0x364c22d8b0b1002 0x3a3405780cf042a 0x64429387a518da) (w 0x34ca08ac04101b2 0x1ea43cf879108c6 0x29c13641798f36 0x29e35786751772))) (q (q (w 0xb140f9c1f70611 0x1fc409887ee875f 0x204c0988810876b 0x84c1d783b5014e) (w 0x17f410e8229058a 0x4c607287c8814f 0x1b043cd84eb014d 0x4540bc84e70806)) (q (w 0x3640c882a90082 0x26401440419aa6 0x2a7c1b18c4e814f 0x3d5c06b885312d6) (w 0xeb402680a7000e 0x290441c40d9831e 0x1cc442988511b9a 0x29943dd41158a16)))) (q (q (q (w 0x13b404383f31072 0x4545b58259000e 0x216441589490e02 0x64429380d91eae) (w 0x104206cc0410f4a 0x4043c84115814e 0x139c33a81798066 0x4fc045844e8553)) (q (w 0x21ec4b58eab1542 0x1fac42c885110a6 0x142c39887431eae 0x21c69e408b8f4a) (w 0x214400388390376 0xfcc4a487011eae 0x8b45b5825918da 0x36408a808b009a))) (q (q (w 0x22e0c880410a4e 0x36614b81530465 0x35443cd8ea50945 0x1f404880690372) (w 0x35c5b5813d059e 0x63c11a82b3000e 0x22c06c81910a4e 0x17c20841158082)) (q (w 0x1e3c5a987988323 0x3640c8836b0f4a 0x6e61548e5e8323 0x10404581150321) (w 0x10602082270f3e 0xf3425a83d107c5 0x1a82045c3370812 0x221c41a41159382))))) (q (q (q (q (w 0x1e6c225846310c2 0x1b041628c628323 0x89e11281bb8806 0xaa667c8d8d0b95) (w 0x6521d7c1f713f1 0x89c3cf80af019e 0xc52204cacf07c7 0x22e63783770116)) (q (w 0x564208c6d510cd 0xf441784159973a 0x63c201871902b2 0xd8c045879b0412) (w 0x10247278c6f13de 0x22e02083e30432 0x566429896b09b9 0x178c204c99f10c1))) (q (q (w 0x30453d875b0ba2 0x564045887d07e6 0x8641098209031e 0x6443cf408b87c6) (w 0x21f427683f31936 0x22c10a822f022a 0x149c1f182190472 0xeda045c0410412)) (q (w 0xb9208ac49519fa 0x14a41c981150b72 0x4560c9808b0082 0x1a0acc6cb0611) (w 0xe4e06b81918582 0x287c4f943e38452 0x4541f18205046e 0x82a08ac08b0082)))) (q (q (q (w 0x12e4521862d0782 0x1bc50f813d037a 0xedc0e184590452 0xebc40641bd8346) (w 0xf041d781308783 0x6f405780cf05ca 0x45608a808b0082 0x214098c1f710bd)) (q (w 0x21610d8229058a 0x4f47438155000d 0x2141028237143e 0x1040d1808b022a) (w 0x18bc02040859aa6 0x6546524085810a 0xea2045c4e702b2 0xe4c104834308aa))) (q (q (w 0x5560538c52822b 0x56604280410c5e 0x45443e8a411e09 0x8b41618a02832b) (w 0x45429381950c5e 0x456042804102b2 0x45406b85f9000d 0x1c6477184d482b3)) (q (w 0x1dfc3e941958806 0xb1410d41a38fd6 0x7dc0ca81a28587 0x4540678ef702b2) (w 0x10604280410c5e 0x2167278e310df9 0x4565d98bdd1025 0x8720acc563101d))))))) (q (q (q (q (q (q (w 0x393c1524195858a 0x68e1408459000e 0xa966aa8c0d1015 0x90c41a8ccd10cd) (w 0x63c10482568727 0x202c4698806875f 0x234c41843c1901e 0x1f821f1c85d1096)) (q (w 0x20dc42544558d06 0xfec15084d59052 0x6dc40044dd8a52 0x1c64273867507b6) (w 0x6de4a486ef0806 0x534492895304d9 0xf7c1e5804306c6 0x262c18b8c0d07a2))) (q (q (w 0x139c357844f0066 0x142c39884030e32 0x2f405c8529083e 0x10e3d087950f3a) (w 0x18dc18b873502e5 0x113c0198a6b1316 0x218c6068a510696 0x2f4021885d0096)) (q (w 0x142c39885fd0172 0x6c43ce8529083e 0x10e31a80410f22 0x36c0a6c2c105f5) (w 0x82427581a282e7 0x12454741a38086 0x2f4c1f38007002a 0x2c8c1c386d28093)))) (q (q (q (w 0xf2c00483170706 0x2ee4019814b1316 0x2f3a1c1c4e70cea 0x204c40883dd0b22) (w 0x1afc05e83828797 0x13041e884610796 0x19d43ce8c0d14a2 0x1e6c58284e7127a)) (q (w 0x12629385fd0092 0x128c1ee83df0eb9 0x300c62284fb160a 0x10c0d180490fe2) (w 0x10e31a85fd0082 0x6cc33f86890339 0x16445ac84c914de 0x101c68e802d0ac6))) (q (q (w 0x20a442588471092 0x1d3438c84e70cea 0xb64a486ef0806 0x218a024cee71d39) (w 0x68e02483db07c6 0x17a415b85530025 0x1474009c1b504a2 0x3b9c4178f0f0c9e)) (q (w 0x107c0db83dd105a 0x1cc420187730a52 0x2f42608c0d0a16 0x218c1ad84c48367) (w 0x2f40d9804b1062 0x107c22281b10172 0x1d0c27386750a52 0xec454141b78a16))))) (q (q (q (q (w 0x2e405e83a5088e 0x1e6c56383fb1772 0x13041a581a3036e 0x1d0c111802d181a) (w 0x19d438c87010e1e 0x100c4a4850b054a 0x14a4212841f09ce 0xf4c1a88e3c8173)) (q (w 0x20a442384071a3a 0xc2c28587310e32 0x124420184e70d96 0x146c20187190446) (w 0x17f43d28445083e 0x18d40208043054a 0x1e6c47c84ae8347 0x10c02082a50346))) (q (q (w 0x2bc01984948347 0x311207fc0ff0206 0x3b9c5e741038ef2 0x13041a583db07ba) (w 0x1e943ce8a8d181a 0x100c3b987190bfa 0x88e6778828836f 0x2e408181a3036d)) (q (w 0x354c31a80410086 0x19d407f40438f3e 0x3fe29482a08173 0x30a05cc0b909cd) (w 0x1f843fa8d0f0e9e 0x354c021862f0172 0x30e16283a68173 0x1c27386cb17ba)))) (q (q (q (w 0x1a0c0fb80850207 0x1e5402080b90f52 0x68e6a980430c5e 0x14742188bc915c5) (w 0x213c423884917ba 0x139c365880b1052 0x142c39884030e32 0x7dc2fc8102836f)) (q (w 0x100426241038d06 0x10244fa835b02ce 0x40c73a883510ce 0x142c3a184e70cea) (w 0x1a3c0ce4103836e 0x59c21884ef036a 0x20544038d8d0782 0x19d40db81031022))) (q (q (w 0x1d0c201871909ce 0x2f2414d41038a16 0x1fd43f289670862 0x1c6408187e10fda) (w 0x10428587310806 0x50a081c0b90346 0x20a4427827f131e 0x8ba0a1c4e70d96)) (q (w 0x1c05780171522 0x118c3cd83e70362 0x2f740fb82c514a2 0x139c36585270d06) (w 0x108c1eb8ec0833b 0x59c46884f913ea 0x219c5288c0d06b6 0x50c0ce8e75106a)))))) (q (q (q (q (q (w 0x100c38c84e70cea 0x10120a1c9490e1e 0x294457b892508c6 0x201c1b488d114ea) (w 0x50c40888151016 0x40c3c884030e32 0x1e7c05c81a30082 0x10e6a980430c5e)) (q (w 0xa8405cc0a701cd 0xdc1fd883881cf 0x86c16289750122 0xc0c240800705f6) (w 0x14a41048043014e 0x39c1508041108a 0xde02180410a52 0xdc19d823101b5))) (q (q (w 0xde02180410412 0x347206dc1550085 0x209a073c82f1dd6 0xfe44fa41039b6e) (w 0x191431b86d9097a 0x23440b38a7515ee 0x19d43d1879d0206 0x40e201871909ce)) (q (w 0x2640818d470fcd 0x1ea46a982f90012 0x36c01b80430082 0xf41918ad88207) (w 0x1c9457b8167098a 0x25ac6e4882b047e 0x1fac428884510a6 0x142c33a87430206)))) (q (q (q (w 0x10401b80db09ce 0x36e520842e807b 0x10401b8527007a 0x18bc20f40378086) (w 0x40e29487a3007b 0xdbc1b383df0025 0x30342b180f5165a 0x100c3b984c10e12)) (q (w 0x147428587430e62 0xb1405782208027 0x84c0768143831e 0xfec260856301ea) (w 0x1d6c1d680131796 0x40c3d2879d0182 0x366c62f8a2c8027 0x2cb454382d90bd2))) (q (q (w 0x1304606859101ea 0x1dcc3ce81030026 0x139c20186cb0e9a 0x354c31787a50bfa) (w 0x8ca009c041006e 0x8d40f5813d0526 0x4c3cf40f581b2 0x8d415980068027)) (q (w 0x20bc426883c8207 0x2524380885b1092 0x6c453781b282ab 0x1d342228ee70092) (w 0x1d0c28e86bd0806 0x1c64073802d0a16 0x183441640e78806 0x39e212802d01ce))))) (q (q (q (q (w 0x84c78781430731 0x209c4198b770092 0x141457b8d0a8287 0x2af40b38d1d1a32) (w 0x1d6c0a183db1002 0x1c643b986ef0e1e 0x39c0aa802d0cea 0x139c20189490182)) (q (w 0x4c02087a5084a 0xb601b8529007a 0xda428e84bf0989 0xdc317802c81cf) (w 0xc7c1fd8726805b 0x196c4f3864d0f22 0x59c07341438e4a 0x142c33986ef0e86))) (q (q (w 0x214c415894915ee 0xb43f58851108a 0x14a401e80130286 0x1f12009c0370082) (w 0x404184802d8066 0x1b2c33a86c70fd2 0x25d468e87230e36 0x8c43c780af058a)) (q (w 0x13410483430572 0xf631787a5045a 0xb144ba846f06e5 0xcec15c8231015e) (w 0x96404883f30206 0x10401e8527085e 0x4c31787a5009a 0x2b4201ec043006e)))) (q (q (q (w 0x1b0c3368309005a 0x1e3c05782c50d8e 0x8241a182b90462 0xb631787a5045a) (w 0x2114016852701b5 0x4c020803d0fd6 0x71a016c043006e 0x173c77b808705f6)) (q (w 0xdc06c8013005a 0x77c1a140138086 0xde06a8209005b 0x1c7201ec41110c1) (w 0xf42318271199e 0x12ec31a81bd031e 0x543ca8363096a 0x3543cd89f718de))) (q (q (w 0x10600989a3006e 0x1bfc3d484630895 0x10443e80c107e6 0x268c01b80d50f36) (w 0x2c02020c79f0026 0x104088865f1ac2 0x4c4d180d5006e 0x3fc6f08942806f)) (q (w 0x14ba020c5290412 0x27dc021c14b003e 0x268c01b804101b7 0x7bc43340e78026) (w 0x4041b489248203 0x11242d281b707f6 0x100c38c879b0936 0x20aa080c9a30082)))))))) (q (q (q (q (q (q (q (w 0x40e4288845109a 0x39c06086ff0202 0x4c4d180370f36 0x36e4d180da81cf) (w 0x10406d8a390f35 0xfec6fe41019346 0x40474f84630a0e 0x39c06d87a30f36)) (q (w 0x4c01b89a30082 0x36c06086ff0206 0x268c3cd80370082 0x3afc24a40378026) (w 0x3a5c58140e787ea 0x4c06a89a30f36 0x35842f241018f3e 0x197c0a1c10f0207))) (q (q (w 0x35407381010222 0x8920aac0370026 0x10b425382131cf2 0xb1402b41678102) (w 0x1b0401b816708d2 0x13c201bc0130806 0x1e6c3ca8037018e 0x4c4d184030e32)) (q (w 0x26c08740378f3e 0x4c01b81678222 0x36c16083f0833b 0x31c068811e81b7) (w 0x6760098037033a 0x1c0463d897f0f75 0x36c4158949063e 0x4440ce885110b2)))) (q (q (q (w 0x268c3cd8155006e 0x1edc5fd40378026 0x2e442288390106 0x20e4d183ad009a) (w 0x12541a18ebf0901 0x14cc2ff85d88173 0x147439883fb0f12 0x149c429850b085e)) (q (w 0x20e4428831f108a 0x2e4049829c82ab 0x33442c882b02aa 0x4c4d181010106) (w 0x93c0874083806e 0x20c088809b0126 0x20ea01bc013006e 0x2c0c3a18f3113e2))) (q (q (w 0x1ec2ef879b0a16 0x4b40038acf031e 0xd8c0c985271346 0x35400a89f718de) (w 0x325417840838026 0x5425a84bb0106 0x35d2041c01301aa 0x39c294834f0c5e)) (q (w 0x4c06a80370412 0x4c6b080068137 0x1a05cc0830136 0x33ac69f40cd86ca) (w 0xfcc3cd8b231606 0x26c05c808110fa 0x4c06a89a30106 0x125402140838f3e))))) (q (q (q (q (w 0x39a021c9a313ee 0x28e205cc04301fe 0x3c0431540ff88ca 0x25f4074410192ea) (w 0x2524380879b01fe 0x4c04180431346 0x1ec10a8e3e81d3 0x8dc09040ff9346)) (q (w 0x268c07480ff0142 0x4c04180b90a4e 0x204317849c8143 0x10c20180a10e32) (w 0x4c4d1879b006e 0x25d431540438106 0x27dc1f7858507a2 0x212405f84b08143))) (q (q (w 0x18ac4c883d1108e 0x1ad40c789a30f36 0x1ad410c89751c7e 0x20c4d180a10a4e) (w 0x10c06880c7015e 0x40401b40a18026 0x4c02180c70106 0x40a01bc79f0142)) (q (w 0x35432f810f0136 0x10e01b81110026 0x20e0098167006d 0x344063811f006d) (w 0x1e8a04dc0130106 0x211441582c10fb6 0x31c04d829d0fa6 0x10c06d8083015e)))) (q (q (q (w 0x270c00980370222 0x28c51140138026 0x4c2448a19154a 0x1d9458b84f6806f) (w 0x1e940d2840303a2 0x1c01b8633033e 0xde0c98013031e 0xdc22c81bb067d)) (q (w 0x15f42c887a4806f 0x18cc2858743033e 0xedc637818f06c6 0x64c01b80051c9e) (w 0x105443e40378026 0x65a021c209000e 0x18cc3d2819f17ba 0x1d6c11282c50552))) (q (q (w 0x3041f9806f0d82 0x824003887d0806 0x20e0098037031e 0xd3c17185c308e5) (w 0x70c22c833f0452 0xdc29480130106 0xb1464282248107 0x1b040cf81a5022a)) (q (w 0x18cc060875b0806 0x82443e809b87e6 0x20c00283b7031e 0xc5201bc013006e) (w 0x12d2041c92317f2 0x20a050c4d7081a 0xcbc0828adb1c9e 0x4c05081930a4e)))))) (q (q (q (q (q (w 0x2b041fa85268107 0x104c65a8a13151e 0x11ca051c0130142 0x287c215841f0bae) (w 0xfd400c8e870392 0x12541a1834108b2 0x1a00cc0130412 0x149c08240b98502)) (q (w 0x32b205fc0370032 0x116c17040e98066 0x28bc2ed40ff9292 0x149c05082250203) (w 0x40e01b80130032 0x12ec5e785ff1659 0xd8c1c4834b096e 0x16442be85b10b5e))) (q (q (w 0x1d0c08389e10896 0x1b043a687730e02 0x100c4a4850b0f22 0x4f4548863303ee) (w 0x21f41f98103040a 0x6405f8235031e 0xdc04180a30f36 0x28c3cd80e90026)) (q (w 0x25ec3ca4037806e 0x1ea43c884e70d5e 0x2fe75982f48147 0xdc11482130145) (w 0x14a4319841e806f 0x1fb42b187ee8147 0x67c08a81a48207 0x1b040c78225058a)))) (q (q (q (w 0x2122082c0a30806 0x21c208fc8470ac6 0x2b3c08241218066 0x22e40d241058026) (w 0x41404281f7033e 0x63c00980370146 0x1e82082c0130c66 0x142c3a187a31b42)) (q (w 0x1e9408f81050092 0xdc00980a3031e 0x41631980128093 0x47c42540498092) (w 0x5567188ae6823f 0x1ea40cf81950229 0x28c02484030d82 0x12600986330026))) (q (q (w 0x52a051c2b51849 0x25ec3d4411581d2 0x59e27386af0f2a 0x1c1f381150f35) (w 0xdc10485270092 0x2d44250810a822b 0x9402d86450df2 0x19cc35f8bb91646)) (q (w 0x142c3a189490e02 0x100c36089e1020e 0x42c22a87f48217 0xc5c19b879b0f2a) (w 0x393c042898b03ee 0x63c02481150012 0x3ba2042c209006e 0x1abc6f4849706b6))))) (q (q (q (q (w 0x42c01988828217 0x28c405410b9772 0xf9c3d2879b0216 0x8241c2818f000e) (w 0x42e11c81008147 0x19cc04285f90145 0x82429384e71292 0x28a2051c0370092)) (q (w 0x1fbc3f287e909f6 0x64e162885e822b 0x2d7c41f419d88d2 0x9e459c41a383ee) (w 0x306c1858309145a 0x1e6c08386bf0446 0x1e540ce80090346 0x21408a80a303ee))) (q (q (w 0x100c4a486c10ce6 0x8240c78049006e 0x1e52004c0130c66 0x1ea410e82c5090a) (w 0x56440940098012 0x40c3f840379022 0x2162b187a08093 0x26e2051c7a50f46)) (q (w 0x3784172410386da 0x2ecc40941078a52 0x220acc8151022 0x4b2004c79105ae) (w 0x40410d412d82aa 0xd043198a448203 0x8240098529020e 0x55606780ee820f)))) (q (q (q (w 0x84c038c0710f29 0x3ba0cec7a90686 0x536004819d029a 0x1240cb80f91765) (w 0xb1454241978f4a 0x1ea410e85e30f4a 0x139c3578197031e 0x65e3ca8633033e)) (q (w 0x63c0cf80850f49 0x65c00440858c66 0x3ba0cbc14d0026 0x2140968e4f05f6) (w 0x240a6819702aa 0x393c0b440858026 0x149c0418453000e 0x4b20b4c085029a))) (q (q (w 0x38fc00382191c9e 0x5a407780cf0196 0x149c0048089010a 0xc644164085829a) (w 0x9fc04684f7108e 0x1e54392819f0f4a 0x55417784030eca 0x2400981970c66)) (q (w 0x1462046c14d010a 0xfcc1c0839701fe 0x4c26d84730662 0x21407787250222) (w 0x2fa042c009029a 0x1e442298e3f0426 0x22404284e70d5e 0x53429380090f2a))))))) (q (q (q (q (q (q (w 0x171c06e4009811a 0x1abc22780330f2a 0x113c3c8408589ce 0xb140c7821c811b) (w 0x4c3188008817f 0x83c00a84b48013 0x26a06ec0d513ee 0x3740e1887d031e)) (q (w 0x2400980d5020e 0x4ac18b8e208137 0x1043cd80db0a5e 0x36e4d189490e02) (w 0x67c14782c50191 0x4c31980090082 0x31c74c89908193 0x263c26c40dd815e))) (q (q (w 0x32409581291d86 0x1cc406d84d501ba 0x100c28586c10eca 0x4c04d80410c66) (w 0x10600489a30f36 0x263a04dc0d50285 0x3263c784e70d96 0x6404d81291d86)) (q (w 0x2400980d50106 0x3440c840198082 0x20e020800901ce 0x4ac03d85e5021d) (w 0x36e57788128137 0x84c11282c5060d 0x26c21680db04d2 0x100c36586af0eca)))) (q (q (q (w 0x2400989a309ce 0x20412740dd820a 0x84c71f40e78012 0x36c27386af04d2) (w 0x39c2018765085a 0x149c00c80411346 0x2406e80d10106 0x4a00cc0130c66)) (q (w 0x492020c0090136 0x1043a58365012e 0xd0c29389490e02 0x43c3d48ebf159e) (w 0x244d1879b0cbe 0x39c020c0190222 0x6406383a08107 0x18c400480830082))) (q (q (w 0x18c400940098026 0x4c0af83028033 0x57c17b40418012 0x5cc02080090026) (w 0x194c01e40418082 0x12e425a83630976 0x63c18082c500d2 0x29c2408229000e)) (q (w 0x10400483ad009a 0x3d2a01ec0130c62 0x292413b813d02a6 0x29c16282070476) (w 0x20e00480a70602 0x47c02481210295 0x8a40c780070122 0x104053878f0902))))) (q (q (q (q (w 0x241d6804d007a 0xa347a3403d8106 0xa5473040499492 0x8e409e815304ea) (w 0x20c24082288107 0x12b418082070476 0x24053803d0f22 0x10a01ec0130c66)) (q (w 0x122041c0090132 0x1ea4024c21d058a 0x20e00480890106 0x25e01e80410199) (w 0x25c0028b0105fd 0xf404185270012 0x104051403d8082 0x2b7c0854083831e))) (q (q (w 0x24041822d072a 0x1e6a04bc0410a4e 0x26e10980998ada 0x122051c1951491) (w 0x8a2024c7a90112 0x3043ad80490136 0x2401e80970676 0x4c31980130c62)) (q (w 0x20c17f806a807b 0xf402085270012 0x3532024c0130c66 0x19cc42f81f702f2) (w 0xf405782c31292 0x21c730406b8092 0xf40658009000e 0x1ac3c881130f1e)))) (q (q (q (w 0x1ac053848080d7 0x26f43f940838012 0x25c16b803c812f 0x25e020806b0426) (w 0x55426e89c705dd 0x20c04b80890e4a 0x1cc43ad806b0426 0xf601e850b0182)) (q (w 0xf41168adf0201 0x12402085270012 0x4e00c80130c66 0x2600989c30011) (w 0x4e0ab81f31d01 0xd8c0ac8bdd0485 0x1b2c3a180e918de 0x1e6c0c784e70a16))) (q (q (w 0xd0c29580091e3a 0x3aa00cc225058a 0xb1400c87a31766 0x661a187a5044a) (w 0x39c474f8add1271 0xc5c00982fd087a 0xb140748a491316 0x252438086730042)) (q (w 0x3c743cd84e70d96 0xd4c21e40138a56 0x864a487010f36 0x354c1a180130449) (w 0x1fba009c0090032 0x18c23940199766 0x3c745da80ef09b6 0x4441a1852b0012)))))) (q (q (q (q (q (w 0xc5c55c879c807b 0xb3c09e81570a96 0x3bc29582350012 0x4c1138343007a) (w 0x14ac0048f1d0f36 0x352c2b840138686 0x393c1e6854506ba 0x1c01ec1630672)) (q (w 0xd0c004852b0026 0xb9c20c83ec8027 0x1d0c6b787a28083 0x114c28d87a50a16) (w 0x24009825d000e 0x562009c18f0686 0x2714003404980ae 0x15e1a1852b0012))) (q (q (w 0x80c121835b0205 0x2f74774875904f2 0x5641858a4910be 0x19cc0c782c50f22) (w 0x1d0c27386cb1292 0x14c1a180130a16 0x1e72031c0570f4a 0x1ae3d18799030a)) (q (w 0x2d52031c0630449 0x1cc3d28bb3152e 0x1e8c2e78ef701d6 0x330a039c1110686) (w 0x6413f8de9027e 0x66044852b0012 0x1fd41218b75164d 0xb1403583430032)))) (q (q (q (w 0x1d0c27386af031e 0x1e9411283430a16 0x14031879500e6 0x4c201877300ae) (w 0x15e20c887c8033 0x18e3d1843b00d5 0x1d0c2018773031e 0x280c28d83430a16)) (q (w 0x1e9411280ef040e 0x8a40098019044e 0x1c340198ef28027 0x1c0ff813d02ae) (w 0x1e6c11a8013138a 0x19cc29580091e3a 0x202a00cc2091292 0x12ec1f983fb096a))) (q (q (w 0x204c4088b55138e 0x643b9875b102a 0x4c10984030182 0x14ac0048f1d0f36) (w 0x132c00440198412 0x262035c2090a56 0x84c00386231602 0x1d6c29580090026)) (q (w 0x1ce10480190182 0xe4a041c10d1019 0x1bc3d2887d00e2 0x64285874300e6) (w 0x824009818f0426 0x1ae033806a8033 0xbd43d2827f0725 0x2240c78b01022a))))) (q (q (q (q (w 0x142c3a184e70d5e 0x25ec08a40718412 0x1bc3d2887d0726 0x142c357874300e2) (w 0x643ca806b09ce 0x4c104818f0426 0x21f40b381148033 0x85412e89c50bae)) (q (w 0x240c782090032 0x4a00cc0130426 0x122035c01903be 0x1e42024c21d058a) (w 0x7240098213010a 0x2802037c019043a 0x1bc09e8c4b03ee 0x240358013040a))) (q (q (w 0x6c052406f8032 0x8ec09e8c4b02fa 0x138c037808901de 0x1ac1408205043a) (w 0x4e00480130032 0xd7c2448a151431 0x28f45874019873a 0xcc3d483c50d0e)) (q (w 0x295a035ce810a96 0x1ea4037cbdd04fe 0x1fd4231824a80e3 0x4fc03887eb1a1e) (w 0x4f4167878f00d6 0x8d4104852b0bce 0x13443fe406b858a 0x20543e48939101a)))) (q (q (q (w 0x240f3894480e3 0xb3c035807080e7 0x82429585e7027a 0x1ae3cd82c5046a) (w 0x1c00c80730c66 0x4c104852b0e22 0x7ac4c540738012 0x216104833518ea)) (q (w 0x210413f896d03e1 0x2cc442409792ea 0x25c42787dd07f6 0x2c3c0f4898b062e) (w 0xb3c4ba807100d6 0xb1411a85e7027a 0x82429580850f36 0x1c11280730c66))) (q (q (w 0x82429580090e22 0x14f44c5406b8026 0x1aa039c2091d02 0x4f4388800703fe) (w 0x8d400980090bce 0x2c02035c2090a56 0x14ac00480070c46 0xecc59140978412)) (q (w 0x216441a8afd089e 0x4fc03740998fea 0x14ac3c78cc30132 0x81c162879100e2) (w 0x82429585e7027a 0x1054319879b046a 0x21f41f98097000a 0x82403580130012))))))))) (q (q (q (q (q (q (q (q (w 0x213c05980e480d7 0x25d4329806f90b2 0x81c04dc6330f1e 0x894162879100d6) (w 0x82429585e7027a 0x1ae11a80090026 0x202c3e480b30fb5 0x2963f08811100e)) (q (w 0x7fc053c6fb000d 0x4c29585e7027a 0x82403582350012 0xb4035c01318b6) (w 0x1f1c2638992805b 0x33668787e9137a 0x2c3a06dc06b0451 0x12ec31980710d0e))) (q (q (w 0x6425a823b0f36 0xb142e1813d0066 0x116427183b70f52 0x14ac34981c3043a) (w 0x8ec04d80cc8033 0x87422c82c5027a 0x203200cc0190d26 0x36a038c79b1b6e)) (q (w 0x1ac00480130032 0x660098c5b005a 0x105c1ce843f0bb9 0x4f412f8c92805b) (w 0x1304588406b846a 0xfcc5c6880b101a 0xc4c2c78a2f0bba 0xc5c1e1820b0b82)))) (q (q (q (w 0x159c4e089570066 0x824319806b0306 0x104016879b058a 0x300c587406b8f52) (w 0xb43cd804100d6 0x1c2348215058a 0x2400c863307ca 0x5dc30a402d8026)) (q (w 0x1a1c01982670b7a 0x24e43fc880c8083 0x18cc0e3878f0082 0x1e6c11282c50f22) (w 0x60c00d89568083 0x10404c878e80d7 0x1c085806b038e 0x15c1f9840d0f36))) (q (q (w 0x24319887d1d1a 0x894104802d0026 0xbc46140418032 0x174c2b285b50b76) (w 0x177420b840b000e 0x8d4004820704be 0x60c035804e805f 0x24011802f027a)) (q (w 0x6411282350026 0x1ba011c209070a 0x1e443c780a5090a 0x13e0e785c0805f) (w 0x1ac19e830f14aa 0x55c2b389c112ae 0x8c0178207027a 0x18cc11282c50082))))) (q (q (q (q (w 0x8d410480130012 0x1ac1174023805a 0xb60048239042a 0x18cc0168d530045) (w 0x852011c0130032 0x8a450f8e8702c6 0x4c00c802308b2 0x131c4c840138012)) (q (w 0x8e27580128033 0x4c004862313b5 0x1ffa016c2090a56 0x35c065878f0032) (w 0x2bc004803d000e 0x6639282090a56 0x9fc6f4813f0e19 0x2b0c689890b0066))) (q (q (w 0x139c38786af02aa 0x1c943ca80191292 0x4c05780090046 0x29a00cc2090a56) (w 0x824295801301ae 0x3a7a017c0090032 0x19bc5e1894f0732 0x202a01ec6bf0cda)) (q (w 0x25d401e881500e2 0x315c587403d8f36 0x32c3198975007a 0x1c4404280070f36) (w 0x14ac00980af0012 0xf601780190412 0x6c46878c0315e1 0x1e6c3198d130bc6)))) (q (q (q (w 0x2bc017803d005a 0x316c00c82090026 0xc1407740198032 0x1e72016c00904ba) (w 0x146c29f87a31afa 0x2240c780cb1c7e 0x82410c850b0e86 0x4c0aa8247005a)) (q (w 0x316c00c802301de 0x1a5400340198046 0xcc046402d8012 0xf62de8614805f) (w 0x1060b180171cbd 0xbea02bc1630371 0x4c01180ef0082 0x3cfa009c0190012))) (q (q (w 0x326479e81891e52 0x82444d84568033 0x326400c852b0546 0x324a00cc0090026) (w 0x376c0038311145e 0x4f40fa83d9002e 0xeb415d8395054e 0x32645208235009a)) (q (w 0x106c0aa8a2c8047 0x152412985710622 0x7c0fa8b7d07b2 0x8c0328007002e) (w 0xaec22b82771482 0x32643d28019045a 0xeaa00cc0090026 0x9bc09e801f04aa)))))) (q (q (q (q (q (w 0x82411a852b14e6 0x2400980191932 0x21b416689188083 0x32640208e870752) (w 0x10600480130032 0x1c00f803d0bf1 0x8b422b802300ca 0x2400980190082)) (q (w 0x103c6a88bfc8027 0xf3465583d1062a 0x15042a581eb00e6 0x181c09e82cf0c62) (w 0x240098b89046a 0x2f9a00cc2090a56 0xddc30d831506ae 0x3a04637853d077e))) (q (q (w 0x97c153802f0012 0x4f400381ff044a 0x4c5c482350c0e 0x116c57f40238012) (w 0xbc039403d8f36 0xcd4011803d0c36 0x97c1538019062e 0x4f400381ff044a)) (q (w 0x4c104852b0c0e 0x1f0a00cc2350012 0xecc2d6402395d2 0x94322802317be) (w 0x2c8c22581b10022 0x252438086731d9a 0x1faa008c4030e9a 0xc541c380111746)))) (q (q (q (w 0x4c004854d0ad2 0x186a008c4030e9a 0x103c3cd8011155e 0x21f43d2804307e6) (w 0x97c153863100a6 0x4f400381ff044a 0x24009852b0c0e 0x461048019046a)) (q (w 0x18ac21380b30361 0x444ba8115075e 0x18c4167878f0032 0x181c09e8007031e) (w 0x2400982090a56 0x286c09e4011846a 0x4c00882350c0e 0x4600482090a56))) (q (q (w 0x20c44258b9519cd 0x1bbc3a68d8910c6 0x7dc4a48403075e 0x16442d740198412) (w 0x2c8c1fd88491096 0x153418b84030e9a 0x152c04b879b03ee 0x1c4431186a90a86)) (q (w 0x14ac004800502c6 0x1d400840238412 0x181c09e8023000e 0x2400982090a56) (w 0x7dc0454011846a 0x33c06b80070d52 0x18c405782090a56 0x8e00980090022))))) (q (q (q (q (w 0x152c2a683170031 0x58c38886a90a86 0x8c4ed82090a56 0x4c00480110c62) (w 0x4600986311aa6 0x8ec10e401983da 0xf656783428047 0x4c4ba8f0117f9)) (q (w 0xb6032802c8083 0x5d2021c0190022 0xbdc31880af0362 0x6600980190086) (w 0x84450d81c9067d 0x397c743801b0e16 0x23c4009404382c6 0x4c00880430032))) (q (q (w 0x4c474040118012 0xed4162844f0066 0x55c16285fd0033 0x24008847f0026) (w 0x8d409e801108d2 0x89416280188087 0x95a00cc5fd0bae 0x21f2029cb95053e)) (q (w 0x10c19c80530032 0x4f4303870b02ae 0x4c318818f046a 0x66004801108fe) (w 0x1dba021c0110172 0x58c00d8e870e16 0x6410e84e30086 0x24d200cc0090026)))) (q (q (q (w 0x1c2c2b580b1066a 0x14a021c0090026 0x11fc318800701ae 0x10c0048013031e) (w 0x33c04540658022 0x6c13381f700a6 0x181c385804300ca 0x18c40c78235027a)) (q (w 0x24008847f0026 0x6200dc019015e 0x86a016c01b005a 0x1a021c2e3042a) (w 0x102029c1c90592 0xbec021805305ca 0x6c00c80130c62 0x6c02b8011005a))) (q (q (w 0x354c0048019015e 0xafa00cc0130c62 0x4400980191682 0xb60c9822e8037) (w 0xb40fb802f04cd 0xa2c09c84590036 0x6e00880130032 0x6c1b88a1b0bf1)) (q (w 0x6e00880130032 0x3bc2e7820700ed 0x6410285f50036 0x18bc00980110c62) (w 0xabc63240118026 0x281200cc3430682 0x3a1c00c852b0842 0x7d407a833b01b2))))))) (q (q (q (q (q (q (w 0x4c64c82330526 0x7d46ce80110012 0x326400982330526 0x5f2008c0090022) (w 0x27141338013803e 0x178454240199d7e 0x10b43d48c930952 0x1e943ca89a300f6)) (q (w 0x11a41628209000e 0x24008823508f2 0x2411a813d0032 0x13fc10e40198022) (w 0x1c7c01e401b93ee 0xb600480110032 0xb420186c10091 0x1ec1d0402d8032))) (q (q (w 0x8c0168007005f 0x6438f89a3008a 0x1c7c05c80110012 0x6600880090032) (w 0x4440878c930bc9 0x97c20186c118c6 0x4ec23c822f058a 0x4400480190272)) (q (w 0x2411a87528033 0x4f2011c01101a2 0x271475f82670026 0x8c06880070e3e) (w 0x286c00880090032 0x1c7c75f89c504ce 0x2400c80d1000e 0xee441540138022)))) (q (q (q (w 0x35444a4862b0dde 0x170c1b18033172a 0x12cc4bb84950c62 0x8d400d833f0686) (w 0x664d180450276 0x70c4a488ff02e1 0x6c00980190c62 0x268c02282350046)) (q (w 0xba00cc0090022 0x6410e80070476 0x11411a80230e3e 0x6600889a30012) (w 0x3a0415681f70325 0x55c00889f70162 0x30cc740401b8012 0x1bbc3a181f70a7e))) (q (q (w 0xb144a4850b10be 0x1b400d8b95031e 0x7c003846900f6 0x55c2b5851b062e) (w 0x18c409e86070e16 0x2400c847f0026 0x18a00dc2350022 0x142c3a184030ee6)) (q (w 0xafc28d80150f4a 0x4c0c7801b0516 0x56004801908fe 0x2400a871f0171) (w 0xeba00ac0190022 0x359c6d780b107fa 0x18c406a89750046 0x3afc0048013018e))))) (q (q (q (q (w 0x4400a80d1000e 0x38fc75f82671436 0x3444d18219000e 0x4400a801901aa) (w 0x2400a80d10ea6 0x10b405140138022 0x268c022823500f6 0x87411d83a0802b)) (q (w 0x1c54003801500f6 0x4dc11a80230c5e 0x268c00480450276 0x200ac0130022) (w 0x1c1878a55009e 0x255c03589f7067a 0x55c0c185671382 0x7ec4d18235027a))) (q (q (w 0x4400480150c5e 0x34414040018026 0x44000871f000e 0x2502000c0150012) (w 0x23fc1628a4909e2 0x8bc10386331292 0x44d1879b0272 0x4c00880150c5e)) (q (w 0x18cc11782071b5e 0x409c8013002a 0x2c6d7817e8003 0x1c319897507ca) (w 0x2bc06a80c701a2 0x5431781fb0002 0x268c004879b0026 0x600889c30022)))) (q (q (q (w 0x37a2004c5fb0f3d 0x2e3f882d31a22 0x239c0f088030b01 0x3f41c540118402) (w 0x200c6e989950fda 0x247c10088e703c2 0x43ca87250a16 0xdc3a488be8027)) (q (w 0xaf200ac19f034a 0x211a00cc1b5132e 0x7040d882d91cee 0xc2c3aa88030022) (w 0xec43482790d82 0x247c2018201089e 0x154c1f040118a16 0x7e03f885a8037))) (q (q (w 0x218c00680d3016d 0x63c114400d8096 0xb66e380008047 0x9b447382130045) (w 0x142c48f8795005a 0x1e9400080c10c96 0x524759826a8047 0x4016c0c10c96)) (q (w 0xde7598de8805f 0x182401ec35102d5 0x9fc5ee816d094a 0xbc430813d0bc6) (w 0x169420186c10eca 0xbe29480230792 0x2f74304803d0c15 0xf613f86c10eca)))))) (q (q (q (q (q (w 0xf2017c02f0f29 0x21842f1868303fa 0x420185a5005a 0x9146ff8652805b) (w 0x18cc0018645101a 0x174227803b006a 0x20546c685cd0aaa 0x203c3f082a919f2)) (q (w 0x1d94398875b005a 0xbc201850b0182 0x27a001c0230002 0xbe1e683d11a92) (w 0xf601980011ad6 0xe011862f0005 0xa020c9970341 0x42001c02318b6))) (q (q (w 0x11640c787a50a52 0x239a008c0010006 0x1d54467827b0032 0x1fc40a480198402) (w 0xc12080110fda 0x142c48f84030d82 0x463ca85730002 0x142c398801b1de1)) (q (w 0x5445f801b8292 0xd40204015833e 0x239c22781b50036 0x1b043aa88cf04f6) (w 0x524285891f0806 0x52400a85fd001a 0x142c398891f0482 0x233c13f801e801b)))) (q (q (q (w 0x3442e82010eaa 0x36201874d0d82 0x1bdc5358cb10335 0x3bc42a9820111ce) (w 0x1fb43f887ef0292 0x1cc448f8241001a 0x1e54060864b0a16 0xe00180010022)) (q (w 0x36285891f03c1 0x1e54001862f0059 0xb5c001c02318b6 0xac43d440118f22) (w 0x6e6818446802b 0x8e37788ff0925 0xb639d81330269 0x3572020c1db04d5))) (q (q (w 0x394c1ff8b851d8a 0x1c043a6802d0dbe 0x2524201827b04f2 0x1d2401d88690eaa) (w 0x11635780408087 0x1264e784e7176e 0x13e0008c9f0119 0x14e60c8279131d)) (q (w 0x40c5809d0091 0x1260198011009e 0x1e9400083ad0085 0x113c29680490f36) (w 0x11f2021c011009e 0xfec176863700a6 0xc5c3cd8b85088e 0x1b2c057803d0092))))) (q (q (q (q (w 0x139c0d8870111fe 0xd402780431292 0xf6000844f0076 0xd14041821f0561) (w 0xec27386af0f52 0x14ac352879b089e 0x126319862f0002 0x1243ce8af70029)) (q (w 0x10c317844f0076 0x4008804f007a 0xcc43e440118f22 0x347426883630976) (w 0x5639186f1195e 0x9c2008c0110f29 0xf7c03f855b1d96 0x2f8c46787551ee6))) (q (q (w 0x1b2c4a488ff0402 0x1644201874d09ce 0x10e17d8300807b 0x12614b815b0465) (w 0x1fa029cae308d9 0x100c43487550e9a 0x292202ec82f00af 0x23fc203828500a6)) (q (w 0x1b4419340539292 0x151c6b485390692 0x113c28e803b03b6 0x18e060872f03fa) (w 0x19e41198737115d 0xb6416a82771bee 0x1cbc2fe885f145a 0x157c00040658182)))) (q (q (q (w 0x1644e3406b8f32 0x113c01d82b100b6 0x166060875b0362 0x292202dc03b0561) (w 0x8cc60b82770c3e 0x1cdc29c813f03ae 0x1cbc2fe85eb0cf2 0x1940fe81f90182)) (q (w 0x1c617b8d6a80df 0x1ce42a890d1095 0x24bc16280430f1d 0x1e6a021c0010eaa) (w 0xcc0c5807100e6 0x18c41d6852d089e 0x17c27386cb0086 0x1f450740718c5e))) (q (q (w 0x212c0038a510122 0x215403885290382 0x17c27386cb0086 0x4402786310c5e) (w 0x80403f87a28087 0x1d342fe88690eaa 0x1e94038c0010806 0x1ce021862f0a5a)) (q (w 0x239c0c782c7000d 0x9dc1628233027e 0x1d600088690eaa 0x305c18e859307ed) (w 0x76403185d90a8e 0x12c032806f03b6 0xec03a886310ba 0xeb4000844f006a)))))))) (q (q (q (q (q (w 0x139c34d805f0bfa 0x4402780730c5e 0x120419540118086 0x2a3442740438002) (w 0x443d4404b90b2 0x463c8800100b2 0x87c1ff8ed91709 0xac09f814705da)) (q (w 0x34e453f800d03c6 0x252438086730c9a 0x3043ad84e70d36 0x46c24c86310e4a) (w 0x443d282010226 0x119c2d7402b8002 0x190c2a4868d0a9a 0x2c8c09f8147062e))) (q (q (w 0x98400681e3017a 0x279c69c8a7f07f6 0x1c3c38086730c9a 0x1d34273869b1292) (w 0xac31887250806 0x1e543d2811b0402 0xae2b980010022 0x20d2027cb7115c9)) (q (w 0x229a02cc8290716 0x1e944a0820101f2 0x139c357811b0f2a 0x4f40ae853a80c7) (w 0xc5c2e182290b06 0x18459184b3040e 0x11cc26d83f30662 0x4443c780cf00c6)))) (q (q (q (w 0x44c01580010e4a 0x2f402740618022 0x178c22f8a7f04c2 0x8432687a513ce) (w 0x1c04339808901d6 0x3045e189490e1e 0x28d2010c7250f2a 0x26a41d283b90976)) (q (w 0x98459183470642 0x44401f879d07f6 0x1c3c38086ef0ce6 0x2f0c22d80011292) (w 0x17b2027c7250182 0x117c10b8141181e 0x129c6f48b710c12 0x20c40a28829106a))) (q (q (w 0x840278ee917b2 0x30435787651786 0xac03084e70806 0x14b400887250f2a) (w 0xe8c1db402b8002 0x34e4067800d031e 0x1e9410086311dee 0x4008802b0236)) (q (w 0x1e3c067806280c3 0x96c58040638226 0x1e3c067806308e6 0xac044800100c2) (w 0x279a030c0110226 0x1e8c318864d0632 0x17b2031c0110e4a 0x20c44148ee716e2))))) (q (q (q (w 0x37a40a0804f17b2 0x84689827f0bc6 0x139c357806100c6 0x1c943ca80010056) (w 0x42010c52d0022 0x316c010402b98b6 0xe3c1d240218022 0xc845728b0d0352)) (q (w 0x47138794809f 0x860108003015e 0x63c1b580490c69 0x215469c8201001a) (w 0xee2024c11b1dee 0xf443cc8061807e 0x444225845b06fe 0xcc41b1847307e6))) (q (q (w 0x252438086ef09b6 0x4402480ef0e4a 0x8ca024c0010042 0x4fc31a80638532) (w 0x215469c820103c6 0x46c273869b0b9e 0x400880210c62 0x1be256801080cb)) (q (w 0x22460083190f7d 0x291410d40738e4a 0x3428d8213031e 0x8045c7807316da) (w 0x8343e087b90bc6 0x45c39284030eca 0xe7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,1035927980457803891),(4,1008926173499678752),(5,6288161067935538878933655857061935),(6,26391433527310),(7,4169450605496899067936),(8,10604142624),(9,5030607100016858035537462841131041),(10,8762543221525022813224502368141326),(12,6491118823108328266932630055075872),(13,7261949482789720653150695157325871),(15,7464506159599862629362946181374000),(16,927841589400592415),(17,8701433526455779793781003018428448),(19,113812742193227),(20,117661637206151),(21,16174530675),(22,1000366777345719348529937678376),(23,58490920415055204805552838854291226639),(24,74962256073004386170961950),(27,11438098318466759311391),(30,34156102466765542174089248),(32,11437233557518913232911),(33,128655142633606),(34,15975132599651462930447),(36,72544072559041382991159327),(37,106394622720074098663948320),(38,12281856078),(39,471006292933317554560609689136071692107786),(40,113259295326255),(41,3579024158862155710489),(42,6491079259499060025380551220469770),(43,36271944034540772043120672),(44,41210489944692044690588680305120632858),(45,4464323752614464471055),(46,4746593914822620467886495006842912),(47,136903090692231),(48,12322785372643845857311),(49,136901479940249),(50,9187559525878227427359),(53,13824688159),(54,15033630753),(55,86871888519199),(56,1121524957659840544),(57,337599989247401031823757309674564515782670),(58,11142954917442091884576),(60,1035927973074952234),(63,911160140858074423098671046704),(68,1761313),(80,1013430326977052786),(84,34458555305116079971754016),(85,1121523315238363295),(86,968390482010407065),(90,1121523315238363289),(93,1116954833686224928),(95,10335264811),(96,420),(97,1204285),(98,34457706651298199509360650),(99,10671595675),(100,10469441568),(101,10537361555),(103,14698127515),(106,14698143899),(111,74961444416261848979669079),(114,53328461668378),(118,50583642456090),(119,10604478497),(120,8522940745993075220505),(121,986405979695562867),(123,68457209404461078993900458213510602784),(125,123155973718049),(132,68457675954360090751401372893263036448),(140,542281209981927381692559122446),(142,981870490875019297),(151,1058472921126355058),(154,222104838832168),(167,126447595741231),(168,6125540257300004097690147737665578),(176,8080637759273946513440),(178,69823546725036846611693599),(181,4132543606551738818600),(183,614085967227473207596039979040),(187,13355376722),(189,4169423581151966388256),(192,130870426294833415283015711),(195,391843957598060575),(197,1121523315238363278),(198,131945153814560),(204,614090803558139193378997846158),(211,15772000427),(213,911198831170347113478928072752),(214,128654404575279),(215,463918595677175822),(216,2147737626),(223,297139765346468063436345835552),(224,1080993118353580239),(226,100616924930162),(229,39881383673102817684724572557071204399),(230,58491792259051910611248842437237645338),(233,96722773211589328304013344),(234,71032915266509249379713071),(241,1360113478899384334),(242,1360112928808026126),(247,36574249298940924623806496),(258,12148170866),(259,12685058205),(266,12013584498),(268,12013887643),(272,103366039781530),(274,12617924762),(276,11946770586),(277,69823103471688896651460639),(278,12282388594),(280,100616723734642),(281,136901547188390),(285,12684992669),(286,819754100241612915),(294,86322065752154),(295,10671579270),(301,128657021624367),(304,856757880895007686586643243027),(305,8486331036854419079215),(306,120410080436338),(309,170428060852262),(312,12987052816778924843040),(321,1080993118353178778),(323,114861826256151609975734325),(324,25841274978329),(325,136904365744242),(327,103364831731866),(338,72543592885135473153327136),(341,4766908537162942745316768503562271),(348,103366375325810),(349,101167352037490),(357,124257230577778),(359,12147990675),(360,1932167400074641440),(363,10402136095),(366,1058466321237434482),(367,124259511984242),(372,34457595844717575797997599),(373,1445778640318627872),(377,75264155662188648540119154),(381,10537361542),(384,103366375194758),(390,123707675893917),(397,981847947598291023),(402,103364831731869),(405,128654807089199),(406,8634040113378720899119),(407,9150602994486676471922),(408,120960977551517),(409,9150580456140795289631),(422,120960977617055),(428,127008761258150),(432,15975272211790069760031),(442,1666456664817950770),(444,120409141018783),(447,8302021240248908120221),(454,126454307012669),(456,1630361895557537869),(461,9150512868057027969055),(462,127008090284239),(463,8523382168583600185458),(464,10470228001),(465,1053962723153567791),(466,1558296054712647754),(475,819748601005752435),(477,1121523315238363340),(478,8855495625552529277082),(484,132506923581613),(490,120409141166239),(499,124259243548786),(500,134155116634226),(513,413),(518,120410819158130),(521,120410953375858),(526,963886882650996851),(534,136351656902713),(537,194065950040078),(539,1058472920723677298),(540,1103511116020621519),(542,188022394642502),(544,1121523315909517519),(545,13960339591),(549,188022394642514),(550,1558295504352788506),(551,2147737614),(552,247724369865023502),(553,136354609651826),(563,1342132619454013450),(569,123709756686493),(571,927828394858102817),(573,1058466873409642653),(574,3221487645),(576,12282388614),(577,8855446047466539188250),(579,1441214007192444960),(580,120410953302163),(581,119311441690777),(583,123709622419609),(587,1072090531616979522691956727814),(591,1396172513092231215),(593,53332488683552),(595,3758546994),(597,1445708812874612768),(614,103366442541170),(615,224858248552505),(617,66528238829624),(624,544998782669348889),(627,432),(628,34156139337732942140399648),(632,12987624806367529459744),(634,7674777888648294613039),(637,1080992564033462302),(645,424),(648,129207314800787),(658,129208120270962),(660,15436898419),(661,15705333875),(669,8523413684433464639535),(687,43433863675935),(735,67707446668599122955862047),(746,4169446096400049102880),(749,134155586650226),(750,134154512908402),(758,36574175493933735849885736),(776,53330005327897),(788,97024377391585950889074720),(789,53332488618016),(796,12282224774),(797,11806425144171730042905),(805,3449143),(806,1008919576832491553),(807,7785513052),(810,2213825487468602114080),(813,1035951070201561121),(818,111230030895630445860749342),(819,3416349),(820,4206132396422405898246),(821,3383583),(825,3514655),(826,3547423),(833,66524144861216),(839,3350827),(843,3579078225697653907481),(844,255041945181199821217651351566),(845,3547439),(850,8523413693780991590447),(853,4169211886128809115673),(855,3547447),(859,71032915316054894205812850),(860,62129588273200),(863,10551929453568162258970),(869,3547457),(875,222656742391880),(876,224306009833544),(882,3579069218500345569320),(884,26391433527334),(887,3514703),(895,3449175),(896,3514711),(900,1630365194696540234),(903,3514715),(914,704545),(919,3449191),(928,3416427),(932,544997681010171936),(933,6715330999843625779233),(938,62126433886240),(941,3449203),(947,15033688097),(956,8855364983771751915550),(957,1441214007192518703),(961,3579078221300144398361),(965,56628607377455),(983,12765845015779298992207),(987,1117015867252736089),(993,1080992568462647392),(1003,12987624840456080990240),(1007,1288072927291637791),(1019,66527433523256),(1023,981871590655082529),(1028,9150548930945954291766),(1055,11807033199947459985440),(1071,4026925088),(1076,62126165450784),(1087,270242368069033998),(1088,544983388365643801),(1095,1058473471284658290),(1100,74962256181103973447884832),(1107,4026990640),(1110,3506223),(1117,9150666051479267770566),(1118,9150666050926557913120),(1119,9150666024533581226016),(1120,15200626076826045120544),(1127,1441214006924009504),(1133,1040440377856114857),(1139,1360149213027319846),(1142,13577348635934796931113),(1151,3514721),(1152,14943150779229098213407),(1153,238046415151118),(1157,30238650351630),(1166,986407080079966322),(1167,3481903),(1168,871584746998291568732192563232),(1171,2629943),(1172,247724370334842905),(1175,1441214006319906845),(1177,12012945463),(1180,9150593984536427307062),(1183,128105185640615),(1184,1117015865104793657),(1188,428),(1190,11806997156850347401248),(1192,1058472920119394418),(1194,2914918868504595922975),(1201,128653330300989),(1210,123159933321309),(1215,1302681),(1224,517964540790104090),(1226,8486484158686758821927),(1232,14429708422),(1233,1761439),(1235,1058472920454586482),(1236,2332729671694044334416522490560518),(1245,123323421648804472460861472),(1247,15503999111),(1249,1499295),(1252,69823804902845404135489591),(1260,132505379938511),(1277,16106528815),(1280,136351656050720),(1286,986406529451376754),(1287,8855446079355061403737),(1302,3758489632),(1303,136355885252797),(1307,1017933926604423282),(1313,120410617782426),(1316,4026990624),(1318,32989040082969),(1320,53332421574688),(1324,11806997156854105505824),(1327,3579064714900986708000),(1338,12987052816778052313120),(1350,1585320401255989280),(1353,114363102478471),(1354,118211393175687),(1363,3758546982),(1366,71032952232058840738758770),(1383,1466502),(1385,127008760782983),(1387,12175256457150223441930),(1391,124259109585010),(1393,27448025128),(1396,1837521980254511180),(1401,56630755123279),(1403,50029926801427),(1409,8080367511959618904096),(1410,3408030),(1420,12282175634),(1425,5839142982),(1436,222105442877480),(1455,1761433),(1475,1085496717980852429),(1482,131956429406289),(1487,11142914397691439341610),(1492,986403230916870298),(1521,1657386792460615727),(1533,63228026224727),(1537,1008926173902381086),(1542,53332421509152),(1559,119853277708320),(1576,1040448076048335047),(1581,16174530593),(1582,131945422250016),(1606,8080637785666051260531),(1607,8486511180284925698087),(1614,86866720579599),(1618,123155772080189),(1619,1058469622188712090),(1626,990912328974418034),(1629,106393515591103980252037152),(1633,8523413693231168536710),(1634,1058472919313989746),(1635,1058473471284396146),(1636,2351151),(1643,72544220164525770350887084),(1649,224308023312483),(1656,8121131123),(1661,8486321976872633163830),(1671,1116992773749678110),(1678,12987016787981905813536),(1679,13577348635934797389872),(1698,8634085116382599127127),(1705,15033679905),(1708,7600878300365559554063),(1709,25390246441291430295126031),(1713,7600743158843244470320),(1717,1058466322848104590),(1718,108202698242195238399959087),(1733,1121520566727778418),(1736,1099002568590942322),(1745,1040432131317530791),(1751,15033663521),(1757,7626485627525553365355790273511464),(1759,544988887333396512),(1763,126456051392551),(1771,981868287690743863),(1780,1396146674501730335),(1786,222657614946376),(1823,8338910223695174844530),(1833,1823983689688825871),(1835,15717769847113483886411791),(1836,1013424829015400495),(1840,10604445729),(1849,12765556771658379026443),(1860,113260167282749),(1861,108202661326189092844003375),(1862,8634062633025789968498),(1871,9150593986729276547159),(1879,1040455772226789511),(1881,16644489273),(1883,131951865233469),(1905,1499289),(1907,1080992567254687822),(1908,1117005969499996217),(1915,123155906789409),(1918,8265105228602035347534),(1924,927827291655610446),(1925,1080949679992873053),(1932,1368210)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2564326 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x21c10983751985 0x93203bc0890452 0x63c09f8077010e 0x213c100800d03c6) (w 0x1d6c273869b1096 0x10a41d240778182 0xd1c190804f1352 0x1c3c3778bfb1646)) (q (w 0x98473983fb1292 0x14b4039807707f6 0x252438787010ce6 0x124032806f0e4a) (w 0x1e6400880210002 0xfc07e8058809f 0x40248065009e 0x316c29680110e4a))) (q (q (w 0xd8c07940498022 0x1934067803f035e 0x1c94044865b1dee 0x1660778010809f) (w 0x1c043806108ed 0xd8c21a837f07a2 0x11cc0798069083a 0x25243778059019e)) (q (w 0x440448111009e 0x8600080490042 0x84392831b0f41 0x863cc80110092) (w 0x22ea024cd530021 0x96c18880070672 0xcc41be852b065a 0x164318847309b6)))) (q (q (q (w 0x8400880890002 0xa4021404f8092 0x70402c80cf0006 0x44044804f0a52) (w 0x8ec11040438042 0xcc013404f834e 0x2524387890b089a 0x2cc26380ec804f)) (q (w 0x1c943ff878f07f6 0xf1a02cc0110086 0x63c2c1800d1cb2 0x146c2e882130452) (w 0x14ea030c0c10eb6 0x14aa032c19915a6 0x2bc07e806500c2 0xfec5918317004e))) (q (q (w 0x1c943ca80010f3a 0x4401086310086 0xfec0bb40278092 0x196008872500c3) (w 0x4f42e8821311b5 0x368c2a5406f8a36 0x8ec103806500de 0x1d6c04480290602)) (q (w 0x9c3ce83fb0182 0x1c94010804300b2 0xa402c82fb0022 0x440448021004e) (w 0x242c0ee8036804f 0xc0058013015e 0x9c27386af0f2a 0x4431880430002))))) (q (q (q (q (w 0xa1c6dd40038092 0x33c468f86270986 0x5b44fd87a10f52 0x13c180813d058a) (w 0x1e9424080cb059e 0x1d943a686cb000e 0x1c9427384030ee6 0x43ce80890052)) (q (w 0x4e5f181aa8017 0x4c1e8806109e9 0x1e7400589fb0f4a 0x18c402c80030052) (w 0x1d3401080890092 0x1c9400080270806 0x1e4401580430022 0x43c00b80508007))) (q (q (w 0xedc0c780788017 0x8f409d81ac8023 0xa009c32b076e 0x8600180951342) (w 0x8943d282c50ea9 0x22013c001159e 0x2044df8583191a 0x1e6c0138005076e)) (q (w 0x3b9a004c0030042 0x1d343d285b1037e 0x2e544fd84030f3e 0x24000852d0bfa) (w 0x63c56782288013 0x44fd800900f2 0x464fd80108043 0x40048021000a)))) (q (q (q (w 0x3a2468e8ca48013 0x252424188ff0eaa 0x2bc06a80c712ea 0x2600180010012) (w 0x139c34d80750f49 0x2400180930012 0x8602b88528013 0x9e10080c310bd)) (q (w 0xa600080070f4a 0x152c2958583076d 0xce400e8047079e 0x240018029000a) (w 0x1f0449787aa803b 0x2014c94d04fa 0x2008c01d0022 0x4600887a5004e))) (q (q (w 0x26443aa82db0fa1 0x2543cd89750906 0x93c06a80c7015e 0x4600080030022) (w 0x9cc473818f0441 0xb1413b8233027e 0x1a6c000875510d2 0x93c00887a509ce)) (q (w 0xc004801100be 0x43c00b80fa8013 0x4600481110006 0xc00880c71b5d) (w 0x5ec4a040098012 0x22f4296889910d2 0x1e9200ec0010023 0x27ec50040118022)))))) (q (q (q (q (q (w 0x260048634804f 0x1edc0b0402b8c5e 0x1c03d802b011e 0x1edc3cd80df0006) (w 0x1c03d802b011e 0xfcc1a640438006 0x128c38084bb0896 0x13843dd40499292)) (q (w 0x1e6c0218859101a 0xac003807b011e 0x25400140438006 0x49c3db8b02809f) (w 0x2c4a488ff09e2 0xc000804f0f36 0x37a027c02b0086 0x2a028c79b0f6e))) (q (q (w 0x2543cd80511242 0xac027894911fe 0x1e7c02180030002 0x13c4e18002809f) (w 0x1e7c0f7879c809f 0x1c288802b0f52 0x15cc02780090b4a 0xf4416889488013)) (q (w 0x240238d6b0886 0x4a004c04f0006 0x40048043000a 0x2431c80028013) (w 0x2600180090126 0x1f42009c31f0035 0x25d44c8884501ca 0x93c004401b8f36)))) (q (q (q (w 0xae00180950006 0x35406380af0035 0x1d9c01580030012 0xdf424440098006) (w 0xae6e3826a8037 0x632021c6310011 0x1e343ca863304fa 0xc31c80010012)) (q (w 0x4a421680c8809f 0x10c00480010016 0x145c221400b8006 0xc0058047021e) (w 0x13c049804f0012 0x25fc001400b8006 0x27ec006400b8016 0x8a40c78633001b))) (q (q (w 0xcc0048001159e 0x2c088810f002e 0xc127800b8006 0x27ec23e878e802f) (w 0x431980c70742 0x26001800b0012 0xc0048081002d 0x1343ef80008007)) (q (w 0x4c3de40098006 0x1bfc325800104fa 0x3c6415d400b8e5e 0x14944a882cb00d2) (w 0x8c2009c003045a 0x4fc17181e5031e 0xaec2668139026e 0x5e000800304c6))))) (q (q (q (q (w 0x10e3c88e6100d5 0x11e04789a7000d 0x4f2027c9a30085 0x69c00383151d5e) (w 0xa2c16f8a3706f6 0xc29283bd0506 0x1b43aa800080a3 0x16602183d5058a)) (q (w 0x11943558cfb14bd 0x1e6c000878d07b6 0x1eec355880c80bf 0x84c033874b00be) (w 0x10c06a800100b2 0x18a431d40598f4a 0x201c77e88310246 0x14402c882b0f6a))) (q (q (w 0x13c3cd800101aa 0x15ac556405f8086 0x69c66b813d061e 0x149435b85250516) (w 0x1b2c00588ce80c3 0xa9465d84e70e3a 0x2e03683db0002 0x2034647827d154d)) (q (w 0x400580658f76 0x19e3c1884a8017 0x2c40988550f82 0x3bf40e5400b8002) (w 0x17c030800b1056 0x4001804f0f36 0xbac467404f8c6a 0x3a3202fc3db0112)))) (q (q (q (w 0x30346eb406981aa 0x17e04483db00be 0x1eec035c27d10d1 0x1bc02f8d6280df) (w 0x1e94100879500d2 0x13c00080430112 0xf6c0df405f8006 0x804010406f8402)) (q (w 0x84037805c8043 0x7e4029405d8402 0x21543e086110512 0x2a029c8311026) (w 0x14c02e852d00b2 0x402785fd00da 0x20ba005c05f0f36 0x1e54005882b0152))) (q (q (w 0x4001806d00a6 0x124033400b809e 0x20c440988550f82 0x1e6c03687b710d2) (w 0x4005842d00be 0x127c3d0400b8086 0x139c357800104fa 0x14e0328000809f)) (q (w 0x11a02cc62f0015 0x1e2c3de40478006 0x1e540008047009e 0x1c6404487d6808f) (w 0xc034879f0806 0x10c02c842d008e 0x134c3108270808f 0x1c640258a4900a6))))))) (q (q (q (q (q (q (w 0x24cc1ea404f8806 0x1642168a49058a 0x1763ca804300da 0x1eec3da8a7502d5) (w 0x14b402580f10fee 0x28b4027871903fa 0x42d284031492 0x1edc036805d0f2a)) (q (w 0x16421680470f36 0xac000400b8016 0x11e318800a8057 0x14942298f1906b1) (w 0x3540508ca7062a 0x249c015404b8006 0x421689fb107e 0x13e51783e88057))) (q (q (w 0x2c023804b0055 0xae00586330086 0xc000812f1179 0xac023800b0c66) (w 0x284027874a8057 0x44400180d506f2 0x13e216814e8097 0xac025812f0002)) (q (w 0x11c00580430006 0x1d2c013402b8f2a 0x354000802b0746 0x2c31980470086) (w 0x258c3d7828e8097 0x202cc2c51d12 0x176023842d031a 0x4743c780e300b1)))) (q (q (q (w 0x1e943bd82c5061a 0x100c4a486c10e1e 0x2c021805d0222 0x10b402580010056) (w 0x2e0058633008e 0x2e00589c30085 0x1e52015c18109cd 0x10cc5464043830e)) (q (w 0x11443dd87b9008f 0xc1dd839f0882 0xe7422d818b0066 0x202c023880c8097) (w 0x11041d6804d0096 0xcc00183bb073e 0x11e1ce845b0316 0x300c3f584ab0c75))) (q (q (w 0x80402387ad0fc2 0xe743d2839f08b6 0x13400084410776 0x11e001800b075a) (w 0x15a025c5250381 0x351450780578402 0xba202cc79b0a5a 0x176000800304fa)) (q (w 0x1eb43f0806b0fe1 0x1f042c8800e80bf 0x196000805d0f7e 0xc1d6804d0f2a) (w 0x4025805f0a5a 0xeb402680470f36 0x356a033c0030016 0x2bdc1a5845d0b2e))))) (q (q (q (q (w 0x2944007844f181a 0x1743dd87c10f72 0x1a5c406405d8002 0x4bc02e87b11016) (w 0x1e6c29680010f22 0xeb4026804700ce 0x204a02ec0030016 0x17402f806500e2)) (q (w 0x13400080470f36 0x14b4001800b075a 0xac3de40478c5e 0xec01a866880bb) (w 0x293422781b1094e 0x174001800104fa 0x1343ca80030002 0x2c0238003075a))) (q (q (w 0x59400540478f22 0xd240b5405d8006 0x21a414488811492 0x1ec440a88090fee) (w 0x402e879b030e 0xeb40268047085a 0x17629680030016 0x1e942278033005d)) (q (w 0xcd420188690e32 0x2b7c628402f8002 0x13400082150a76 0x24fa019c003075a) (w 0x38fc4478cc5040a 0x1601980050672 0x197433a803500a9 0x113c3d888090d82)))) (q (q (q (w 0x1e6c174840309ce 0x10b4000805d005e 0x2c1d6804d008e 0x1a017c7910006) (w 0x6e1be801b152a 0x11422740338016 0x11600084e7145a 0x20542278af700b5)) (q (w 0xcc02280559016 0x134023842d0002 0xce001800b075a 0x202c40a847514a1) (w 0x18cc13580530f62 0x22fc516844f03b6 0x139c357800110d2 0xcbc00183ad009a))) (q (q (w 0xbc21680330a4e 0x2c1d6804d008e 0x10c3cd402f8006 0x134023842d005e) (w 0x1e44001800b075a 0x183c663402f9cc2 0x24a4109813f0bb6 0x149400082010d56)) (q (w 0x294442540338006 0x1b92021ca0f10aa 0x1d54528859704f6 0x1eec3dc800f10d2) (w 0x402580430066 0xc3cd862f0a5a 0x215402480428067 0x10e000827d10d2)))))) (q (q (q (q (q (w 0x10c3e080570f7d 0x17f4296803300b2 0x2ac3cd862f0c62 0x13401787950002) (w 0xce001800b075a 0xb1411280c70191 0x1e5421689331492 0xcc00183ad009a)) (q (w 0x1ba2019c00b005e 0x371c4fd8c5d017e 0xeb40268029018e 0x100c36080030c5e) (w 0xcc000800b005e 0xc1d6804d0f2a 0x134019804f0016 0x2c0008003075a))) (q (q (w 0x2c1d6804d0f2a 0xc941d040298006 0x1e9410088a7058a 0x43188633085a) (w 0xc1d6804d0222 0x2c017802900da 0xa601f81188017 0x139c2af81811059)) (q (w 0x2017c0010006 0x10da015c0030056 0x2d7c00540338006 0x11e6ac844e8087) (w 0x11ea011c0230e65 0x3adc0e6404989be 0x25344978a591e16 0x24bc42a404b8002)))) (q (q (q (w 0x199c36087190096 0x435f866d0cd6 0x240c00a404b8f1e 0x203440988071ab2) (w 0x14405780cf0096 0x10c3cd80010f22 0x40178046802b 0x119c32a4047802a)) (q (w 0x37d43478ae309d2 0x154c394872b0072 0x35b429186990aa2 0x5240118e8b0402) (w 0x1fb43f887e50ef2 0x5402387e10fd6 0x15cc00180430f36 0x5631a80010932))) (q (q (w 0x1e543cf82d70555 0x1e4400a801b0f36 0xc5c381843c802b 0x9fc23189c906c2) (w 0x149431780010736 0x1e4400085bf0006 0x1e5400a80330f36 0x203c49c8af28037)) (q (w 0x10c3cd802f100e 0x1e4400a862f0036 0x162410c85dc8037 0x16dc5d4840d0872) (w 0x1c54983eb13b2 0x5400d837d04ca 0x2c6400540158006 0x56001801505ba))))) (q (q (q (q (w 0x14944d383e7000d 0x1b5c01640078006 0x1d34460846108ba 0x100c115827b04f2) (w 0x14b410088690eaa 0x394c59c80f68037 0x9ec13c846108ba 0xba4115844f15ee)) (q (w 0x130400180010806 0x400d87a48047 0x1843cd87910bfa 0x119a017c003000e) (w 0x42457481510d1e 0xf7412482d9006a 0x1d54227891f07be 0x3034528820110d2))) (q (q (w 0x204c26084030a16 0x15cc000802f1016 0x1e6c3c8852d0bfa 0x395a017c003000e) (w 0x2bdc13d82790b32 0x2154174800f089e 0x1e6c017880d108a 0x42968791000e)) (q (w 0xb2017c0150006 0x640a489951202 0x1d3448f827b04f2 0x21a43aa86730d82) (w 0x15cc45684030a16 0x1e543d280010bfa 0x663c8802f002a 0xc00081d50021)))) (q (q (q (w 0x7600c801c8023 0x743a4801b10b1 0x1e44008879b0002 0x5bc405401d8032) (w 0x64008801d101a 0x6400088bf002a 0x7601588608023 0x1b62016c0010e92)) (q (w 0x21a43aa83dd099e 0x2944606847108d6 0xb4406880b102a 0x443d280310002) (w 0x4600a80010032 0x2c031807d1e31 0x18bc008c0110c6a 0x20a46df88348033))) (q (q (w 0x1c3cd855f1056 0x1e00c80150002 0x1c3528b870009 0xc00085250792) (w 0x112002c011002a 0x154003c01d04fe 0x6400280150002 0x167c0e940058f22)) (q (w 0xa4409e81c5034e 0x1b0400b8277052a 0xfc338866b123e 0x13400580010012) (w 0x1400880030026 0x4631880058f22 0x18cc00080bb0f49 0x463ca80050022)))))))) (q (q (q (q (q (w 0x63c15c82c510fd 0x24338891f173e 0xc0268c9d075a 0x18cc3c8800113f6) (w 0x354c002c011000a 0x4e771800a8023 0x1e8200ac6310021 0x1e6464e89fb0d32)) (q (w 0xd741aa83d1111e 0x123c1be831506fe 0x33c02483310142 0x1c94088800109b6) (w 0x4c00886330f2a 0xc00280ef0016 0xc09787a0800b 0x3043258036802f))) (q (q (w 0x400280170292 0x5400980110f2a 0xbcc65a40058f22 0x2008c0cf0006) (w 0x3c242ea40138052 0x1e94009882f1d12 0x2c00180b50826 0x6c74440138002)) (q (w 0x125c0ed885f14b2 0x139c22786c10076 0x4c3cd855f0806 0x4e00085fd0006) (w 0x3e3e1800f10a9 0x18bc29680010026 0x1b84571885e8027 0x2c8c24b832903b6)))) (q (q (q (w 0x9ec01280c50076 0x139c227846108ba 0x157c58182e90362 0x38429684990006) (w 0x215200ac001019e 0x17f400080150042 0x4c008879b0a5a 0xe3424340118c5e)) (q (w 0x100c01586c110ba 0x193a009c0110002 0xd8c05689551dce 0x290c18b85e10976) (w 0x24746c88cb5141a 0x4005848d0826 0x5600185271b16 0x214442d803d10b9))) (q (q (w 0x33c00a879b0056 0x18bc00880010026 0x20ba008c795000a 0x157c3aa874d00fe) (w 0x1e94100840310d2 0x14b42fe800b016a 0x2b5c38440138002 0x148431588491096)) (q (w 0x1cac37389bb1202 0x217c16c8ae3026a 0xec01a849703b6 0x1d0438c86ff0ce6) (w 0x157c227827b04f2 0x100c06088ad09ce 0x4c3cd82e9160a 0x14000852d0006))))) (q (q (q (q (w 0x440028001001e 0x7a007c62f0a5a 0x1d54201874d0056 0x1e94000820110d2) (w 0x18bc002800f0bfa 0x1a0a007c7910f2a 0x113c41a8ee90082 0x46060864b0abe)) (q (w 0x122a009c001001e 0xc009839d073e 0x9fc17440158016 0x400a879b0f52) (w 0x563ca800f0006 0xe7422d8c2f0f3d 0x3a7a009c0150026 0xba200bc22b0046))) (q (q (w 0x1e6c00880171282 0x3c00180010026 0x3c0038795002a 0x22003c7910f2a) (w 0x400380099992 0x338c1c840078f22 0x1a007c5ed15c6 0x18cc01340079aa6)) (q (w 0x4e31880068023 0x4600380010022 0x17b428c8387091d 0x2f8c2c8814107a2) (w 0x3acc3d187a91bd2 0x192c3d2833313f6 0x4c20180c10e9a 0x2c00186330222)))) (q (q (w 0x1e540028001000e 0x3c45340118022 0x1fd4687854f11da 0x1d043a686650c62) (w 0x80458284030d72 0x443f787f109f6 0x1400180010c66 0x40048005800e)) (q (w 0x63c00680008013 0x2407786330462 0xc0268001007e 0x63c88007000a) (w 0x897f0015 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  intro h8 h32 h55 h59 h61 h69 h72 h75 h95 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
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
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have good : Claims4 f s2564326 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4031,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1191 32),Z2083,Z3086⟩,⟨(R u75 Z543 75),Z1403,Z2253,Z3495⟩,⟨Z748,(R u32 Z1620 32),(R u63 Z2402 63),Z3722⟩,⟨(R u82 Z999 82),(R (R Z1901 u69 69) u97 97),Z2736,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1256 u17 17),Z2117,(R u62 Z3196 62)⟩,⟨(R u75 Z562 75),(R Z1446 u96 96),Z2294,Z3559⟩,⟨(R u32 Z793 32),Z1764,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3763⟩,⟨(R Z1048 u17 17),(R u98 Z1943 98),(R (R Z2804 u114 114) u126 126),(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4121,(R Z322 u8 8),(R Z322 u8 8)⟩,Z1288,(R u98 Z2160 98),Z3324⟩,⟨Z637,(R Z1498 u125 125),(R u62 Z2332 62),Z3614⟩,⟨Z922,(R Z1796 u97 97),(R (R Z2641 u119 119) u123 123),Z3803⟩,⟨(R u82 Z1103 82),Z1988,(R Z2908 u119 119),Z3936⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1337,Z2228,Z3439⟩,⟨Z671,(R (R Z1548 u96 96) u126 126),Z2368,Z3651⟩,⟨Z961,(R u98 Z1841 98),(R Z2673 u50 50),Z3849⟩,⟨(R Z1153 u55 55),(R Z2033 u8 8),Z2965,Z3964⟩⟩⟩,⟨⟨⟨⟨Z88,Z4039,Z88,Z88⟩,Z1212,Z2091,(R (R Z3093 u59 59) u64 64)⟩,⟨(R u75 Z547 75),(R u32 Z1411 32),Z2257,Z3517⟩,⟨Z752,(R (R u32 Z1630 32) u64 64),Z2450,Z3733⟩,⟨(R u82 Z1011 82),(R u34 Z1906 34),(R (R Z2750 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4104,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1264,(R u34 Z2128 34),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R Z588 u11 11),Z1455,(R Z2302 u61 61),Z3574⟩,⟨Z807,(R Z1769 u33 33),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3773⟩,⟨Z1064,(R u98 Z1950 98),Z2875,(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨⟨Z345,Z4128,Z345,Z345⟩,(R u18 Z1299 18),Z2172,Z3331⟩,⟨Z648,(R u32 Z1502 32),(R u62 Z2341 62),Z3618⟩,⟨Z935,(R u34 Z1802 34),(R (R Z2645 u119 119) u123 123),Z3816⟩,⟨(R u82 Z1113 82),(R Z2006 u111 111),Z2932,Z3944⟩⟩,⟨⟨⟨(R u75 (R u65 Z447 65) 75),Z4162,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R (R Z1364 u11 11) u59 59),Z2233,Z3456⟩,⟨Z704,(R u63 (R u32 Z1562 32) 63),(R Z2379 u126 126),Z3680⟩,⟨(R Z966 u81 81),Z1866,Z2681,Z3860⟩,⟨Z1158,Z2042,(R u62 Z2971 62),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4045,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1234 u72 72) u96 96),Z2100,(R u128 Z3109 128)⟩,⟨(R u75 Z554 75),Z1423,Z2267,Z3536⟩,⟨Z777,(R u98 Z1736 98),(R Z2460 u64 64),Z3741⟩,⟨Z1025,(R u34 Z1917 34),(R u62 Z2755 62),(R (R Z3897 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4110,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,Z1271,(R u34 Z2135 34),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z621,(R Z1471 u61 61),(R (R Z2323 u111 111) u125 125),Z3582⟩,⟨(R (R Z829 u72 72) u96 96),Z1780,Z2610,Z3789⟩,⟨Z1076,Z1962,(R (R Z2883 u55 55) u64 64),Z3923⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4135,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,(R u18 Z1306 18),(R (R Z2196 u11 11) u59 59),Z3339⟩,⟨Z656,(R u62 Z1509 62),(R u62 Z2345 62),Z3633⟩,⟨(R Z941 u17 17),(R u34 Z1813 34),Z2653,Z3829⟩,⟨(R u82 Z1121 82),Z2011,(R (R Z2938 u59 59) u61 61),Z3951⟩⟩,⟨⟨(R Z484 u2 2),(R u75 Z1375 75),Z2240,Z3464⟩,⟨Z718,(R u63 Z1569 63),(R u63 Z2388 63),Z3688⟩,⟨(R u18 Z972 18),(R Z1874 u33 33),(R Z2699 u114 114),Z3868⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2063 u72 72),(R Z2989 u50 50),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1242,Z2109,(R u128 Z3116 128)⟩,⟨(R u75 Z558 75),Z1430,Z2276,Z3542⟩,⟨Z784,Z1751,(R Z2483 u111 111),Z3758⟩,⟨Z1038,(R u98 Z1936 98),(R u62 Z2768 62),(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨Z316,Z4115,Z316,Z316⟩,Z1280,(R u98 Z2151 98),Z3318⟩,⟨Z631,Z1490,(R (R Z2328 u111 111) u125 125),Z3594⟩,⟨(R u82 Z907 82),Z1791,(R (R Z2620 u55 55) u59 59),Z3795⟩,⟨(R u18 Z1087 18),(R Z1982 u55 55),(R u128 Z2900 128),Z3930⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4139,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3412⟩,⟨(R Z665 u69 69),(R u62 (R u32 Z1515 32) 62),Z2357,Z3641⟩,⟨Z951,(R u98 Z1828 98),Z2664,Z3835⟩,⟨Z1132,Z2017,(R (R Z2959 u123 123) u125 125),Z3957⟩⟩,⟨⟨(R Z509 u66 66),(R u32 Z1395 32),Z2247,Z3488⟩,⟨Z722,(R u32 Z1607 32),(R u63 Z2396 63),Z3706⟩,⟨(R u18 Z983 18),Z1881,(R (R Z2721 u55 55) u61 61),Z3877⟩,⟨(R u32 Z1184 32),Z2070,(R (R Z3016 u114 114) u126 126),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4032,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u32 Z1197 32),(R Z2086 u33 33),Z3087⟩,⟨(R u75 Z544 75),Z1404,Z2254,Z3496⟩,⟨(R Z749 u11 11),(R u32 Z1623 32),Z2435,Z3724⟩,⟨(R u82 Z1000 82),(R (R Z1903 u69 69) u97 97),Z2745,Z3882⟩⟩,⟨⟨⟨Z187,Z4061,Z187,Z187⟩,(R Z1259 u17 17),(R u34 Z2119 34),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R u75 Z563 75),Z1447,(R Z2297 u61 61),Z3560⟩,⟨(R u32 Z796 32),Z1765,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3764⟩,⟨Z1051,(R u98 Z1944 98),(R (R Z2805 u114 114) u126 126),(R (R Z3913 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4122,(R Z323 u8 8),(R Z323 u8 8)⟩,(R u18 Z1290 18),(R u98 Z2161 98),Z3325⟩,⟨Z638,(R (R Z1499 u95 95) u125 125),(R u62 Z2335 62),Z3615⟩,⟨Z924,Z1799,(R (R Z2642 u119 119) u123 123),Z3806⟩,⟨(R u82 Z1107 82),Z1991,Z2912,Z3937⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4158,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1341,Z2229,Z3445⟩,⟨Z687,(R (R Z1552 u96 96) u126 126),Z2370,Z3661⟩,⟨Z962,Z1852,Z2678,Z3854⟩,⟨(R Z1154 u55 55),(R Z2034 u8 8),(R u62 Z2966 62),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4040,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1215,Z2093,(R (R Z3094 u59 59) u64 64)⟩,⟨(R u75 Z548 75),(R u32 Z1412 32),Z2258,Z3521⟩,⟨(R u75 Z755 75),(R (R u32 Z1631 32) u64 64),(R Z2456 u64 64),Z3735⟩,⟨(R u82 Z1012 82),(R u34 Z1910 34),(R Z2751 u125 125),Z3886⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4105,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1265,(R u34 Z2131 34),(R u63 Z3246 63)⟩,⟨(R Z590 u11 11),Z1464,Z2307,Z3575⟩,⟨Z810,Z1777,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3774⟩,⟨(R (R Z1070 u69 69) u81 81),Z1955,Z2878,Z3918⟩⟩,⟨⟨⟨Z346,Z4129,Z346,Z346⟩,(R u18 Z1302 18),(R Z2191 u59 59),Z3333⟩,⟨Z650,(R u32 Z1503 32),Z2342,Z3619⟩,⟨Z936,(R u34 Z1810 34),(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨(R u82 Z1115 82),(R (R Z2008 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4163,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1366 u11 11) u59 59),Z2235,Z3460⟩,⟨Z707,(R u63 (R u32 Z1563 32) 63),(R Z2380 u126 126),Z3683⟩,⟨(R Z967 u81 81),Z1867,Z2682,Z3861⟩,⟨Z1167,Z2043,(R u62 Z2972 62),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1235,Z2102,(R u128 Z3110 128)⟩,⟨(R u75 Z555 75),Z1424,Z2270,Z3538⟩,⟨(R u32 Z780 32),(R u98 Z1739 98),(R u128 Z2473 128),Z3745⟩,⟨Z1027,(R u34 Z1918 34),(R u62 Z2761 62),(R (R Z3900 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,Z4111,Z300,Z300⟩,Z1273,(R u34 Z2137 34),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z622,(R Z1473 u61 61),(R Z2324 u111 111),Z3587⟩,⟨(R u18 Z890 18),Z1782,(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨(R u18 Z1077 18),Z1965,(R (R Z2884 u55 55) u64 64),Z3924⟩⟩,⟨⟨⟨Z406,Z4136,Z406,Z406⟩,(R u82 Z1316 82),(R u75 Z2200 75),Z3341⟩,⟨Z657,(R u62 Z1510 62),(R u62 Z2348 62),Z3635⟩,⟨Z948,(R u34 Z1815 34),Z2654,Z3830⟩,⟨Z1126,Z2013,Z2946,Z3952⟩⟩,⟨⟨Z486,(R u75 Z1381 75),Z2241,Z3465⟩,⟨Z719,(R u63 Z1571 63),(R u63 Z2390 63),Z3691⟩,⟨(R u18 Z974 18),(R Z1875 u33 33),Z2700,Z3873⟩,⟨(R (R Z1180 u95 95) u119 119),Z2064,Z2994,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1247,(R Z2112 u97 97),(R Z3121 u123 123)⟩,⟨(R u75 Z559 75),Z1436,Z2281,Z3543⟩,⟨(R u32 Z787 32),Z1752,Z2488,Z3759⟩,⟨Z1039,(R u98 Z1937 98),(R Z2776 u50 50),(R (R Z3907 u8 8) u72 72)⟩⟩,⟨⟨⟨Z317,Z4118,Z317,Z317⟩,(R Z1282 u81 81),(R u98 Z2152 98),Z3319⟩,⟨Z632,(R (R Z1495 u95 95) u125 125),Z2329,Z3595⟩,⟨(R u82 Z910 82),Z1792,Z2623,Z3799⟩,⟨(R u18 Z1088 18),(R Z1983 u55 55),(R u128 Z2902 128),Z3931⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4153,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1325 82),Z2223,Z3417⟩,⟨(R Z666 u69 69),(R u62 (R u32 Z1516 32) 62),Z2359,Z3642⟩,⟨Z952,(R u98 Z1836 98),Z2665,Z3837⟩,⟨Z1135,Z2019,(R (R Z2960 u123 123) u125 125),Z3958⟩⟩,⟨⟨(R u75 Z539 75),(R u32 Z1399 32),Z2249,Z3489⟩,⟨Z724,(R u32 Z1608 32),(R u63 Z2398 63),Z3716⟩,⟨(R u18 Z985 18),Z1886,(R (R Z2722 u55 55) u61 61),Z3878⟩,⟨Z1186,Z2076,(R (R Z3017 u114 114) u126 126),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1200 32),(R Z2088 u33 33),Z3091⟩,⟨(R u75 Z545 75),(R u32 Z1406 32),Z2255,Z3498⟩,⟨(R Z750 u11 11),(R (R u32 Z1628 32) u64 64),Z2446,Z3726⟩,⟨(R u82 Z1007 82),(R (R Z1904 u69 69) u97 97),(R (R Z2747 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4063,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1260 u17 17),(R u34 Z2122 34),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R u75 Z564 75),Z1452,(R Z2299 u61 61),Z3561⟩,⟨(R Z799 u8 8),Z1766,Z2525,Z3765⟩,⟨Z1053,(R u98 Z1948 98),Z2859,(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨Z343,Z4124,Z343,Z343⟩,(R u18 Z1293 18),Z2170,Z3327⟩,⟨Z643,Z1500,(R u62 Z2337 62),Z3616⟩,⟨Z926,(R u34 Z1800 34),(R Z2643 u119 119),Z3808⟩,⟨(R u82 Z1108 82),Z1997,Z2921,Z3938⟩⟩,⟨⟨⟨(R u75 (R u65 Z443 65) 75),Z4159,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1343,Z2230,Z3449⟩,⟨Z694,(R u63 (R u32 Z1557 32) 63),(R Z2376 u126 126),Z3665⟩,⟨Z963,Z1854,Z2679,Z3858⟩,⟨(R Z1155 u55 55),Z2039,Z2968,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4041,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1232 u72 72) u96 96),Z2096,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u75 Z550 75),(R u32 Z1413 32),Z2259,Z3524⟩,⟨(R u75 Z761 75),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2458 u64 64),Z3738⟩,⟨Z1021,(R u34 Z1911 34),(R (R Z2752 u119 119) u125 125),(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4108,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1267,(R u34 Z2132 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z617,(R Z1469 u61 61),Z2311,Z3578⟩,⟨Z816,Z1778,Z2594,Z3784⟩,⟨(R (R Z1072 u69 69) u81 81),Z1958,(R (R Z2880 u55 55) u64 64),Z3919⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4130,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R u18 Z1303 18),(R (R Z2193 u11 11) u59 59),Z3335⟩,⟨Z651,(R u62 (R u32 Z1504 32) 62),(R u62 Z2343 62),Z3620⟩,⟨Z937,(R u34 Z1811 34),Z2647,Z3826⟩,⟨(R u82 Z1119 82),(R (R Z2009 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1367 u11 11) u59 59),Z2236,Z3462⟩,⟨Z713,(R u63 Z1566 63),(R Z2381 u126 126),Z3684⟩,⟨Z970,Z1868,(R Z2694 u114 114),Z3863⟩,⟨(R Z1176 u95 95),Z2045,(R u62 Z2977 62),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4048,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1236,Z2103,(R u128 Z3114 128)⟩,⟨(R u75 Z556 75),Z1428,Z2273,Z3539⟩,⟨Z781,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z2477 128),Z3747⟩,⟨Z1032,(R u34 Z1922 34),(R u62 Z2762 62),(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨Z314,Z4112,Z314,Z314⟩,Z1274,(R u98 Z2145 98),(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨Z628,Z1478,(R (R Z2325 u111 111) u125 125),Z3589⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1789,(R (R Z2616 u55 55) u59 59),Z3793⟩,⟨(R u18 Z1081 18),Z1971,(R u128 Z2896 128),Z3928⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4137,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1319 82),(R u75 Z2205 75),Z3384⟩,⟨Z660,(R u62 (R u32 Z1513 32) 62),Z2351,Z3637⟩,⟨Z949,(R u98 Z1826 98),Z2655,Z3831⟩,⟨Z1129,Z2014,Z2947,Z3955⟩⟩,⟨⟨Z491,(R (R Z1389 u95 95) u123 123),Z2242,Z3467⟩,⟨Z720,(R u63 Z1572 63),(R u63 Z2392 63),Z3692⟩,⟨(R u18 Z981 18),(R Z1877 u33 33),Z2706,Z3874⟩,⟨(R (R Z1181 u95 95) u119 119),Z2065,Z2995,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4056,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1248,(R Z2114 u97 97),(R u62 Z3194 62)⟩,⟨(R u75 Z560 75),Z1440,Z2283,Z3546⟩,⟨(R u32 Z789 32),Z1754,Z2499,Z3760⟩,⟨(R Z1044 u17 17),(R u98 Z1938 98),Z2782,(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨Z318,Z4119,Z318,Z318⟩,(R Z1285 u81 81),(R u98 Z2154 98),Z3321⟩,⟨Z633,(R (R Z1496 u95 95) u125 125),Z2330,Z3596⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1794 u97 97),Z2630,Z3800⟩,⟨(R u18 Z1089 18),(R Z1984 u55 55),(R u128 Z2903 128),Z3934⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4154,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1329 82),Z2224,Z3432⟩,⟨(R Z669 u69 69),Z1532,Z2362,Z3644⟩,⟨Z953,(R u98 Z1837 98),(R Z2670 u50 50),Z3840⟩,⟨Z1141,Z2025,(R (R Z2961 u123 123) u125 125),Z3959⟩⟩,⟨⟨(R u75 Z541 75),(R u32 Z1400 32),Z2250,Z3491⟩,⟨Z726,(R u32 Z1617 32),(R u63 Z2399 63),Z3718⟩,⟨(R u82 Z997 82),Z1892,(R (R Z2724 u55 55) u61 61),Z3879⟩,⟨(R u32 Z1187 32),Z2077,Z3071,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z4038,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,(R Z1205 u8 8),(R Z2089 u33 33),(R (R Z3092 u59 59) u64 64)⟩,⟨(R u75 Z546 75),(R u32 Z1407 32),Z2256,Z3505⟩,⟨(R u75 Z751 75),(R (R u32 Z1629 32) u64 64),Z2448,Z3732⟩,⟨(R u82 Z1009 82),Z1905,(R (R Z2748 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4103,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1262,(R u34 Z2125 34),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z565,Z1453,(R Z2300 u61 61),Z3572⟩,⟨Z804,(R Z1768 u33 33),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3769⟩,⟨Z1058,(R u98 Z1949 98),Z2872,(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨Z344,Z4127,Z344,Z344⟩,(R u18 Z1297 18),Z2171,Z3328⟩,⟨Z647,(R u32 Z1501 32),(R u62 Z2339 62),Z3617⟩,⟨Z934,(R u34 Z1801 34),(R Z2644 u123 123),Z3813⟩,⟨(R u82 Z1109 82),(R (R Z2005 u111 111) u119 119),Z2922,Z3940⟩⟩,⟨⟨⟨(R u75 (R u65 Z446 65) 75),Z4160,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R Z1363 u59 59),Z2231,Z3452⟩,⟨Z695,(R u63 (R u32 Z1560 32) 63),(R Z2378 u126 126),Z3670⟩,⟨(R Z964 u81 81),Z1860,Z2680,Z3859⟩,⟨Z1156,Z2040,Z2969,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1233 u72 72) u96 96),Z2097,(R u128 Z3108 128)⟩,⟨(R u75 Z551 75),Z1418,Z2262,Z3525⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1735 98),(R Z2459 u64 64),Z3739⟩,⟨Z1023,(R u34 Z1916 34),Z2753,(R (R Z3896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4109,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,Z1268,(R u34 Z2134 34),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z618,(R Z1470 u61 61),Z2320,Z3579⟩,⟨(R (R Z828 u72 72) u96 96),Z1779,Z2598,Z3787⟩,⟨(R (R Z1074 u69 69) u81 81),Z1959,(R (R Z2881 u55 55) u64 64),Z3922⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4131,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,(R u18 Z1305 18),(R (R Z2195 u11 11) u59 59),Z3337⟩,⟨Z654,(R u62 Z1507 62),Z2344,Z3632⟩,⟨(R Z940 u17 17),(R u34 Z1812 34),Z2652,Z3827⟩,⟨(R u82 Z1120 82),(R (R Z2010 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z3950⟩⟩,⟨⟨(R u65 Z452 65),(R u75 Z1370 75),Z2239,Z3463⟩,⟨Z716,(R u63 Z1568 63),(R u63 Z2385 63),Z3686⟩,⟨(R u18 Z971 18),Z1872,(R Z2696 u114 114),Z3866⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2060 u72 72),(R u62 Z2978 62),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4053,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1239,Z2106,(R u128 Z3115 128)⟩,⟨(R u75 Z557 75),Z1429,Z2275,Z3540⟩,⟨(R u32 Z783 32),Z1746,(R u128 Z2481 128),Z3756⟩,⟨Z1037,(R u98 Z1932 98),(R u62 Z2767 62),(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨Z315,Z4114,Z315,Z315⟩,Z1277,(R u98 Z2148 98),Z3317⟩,⟨Z630,Z1481,(R (R Z2326 u111 111) u125 125),Z3591⟩,⟨(R u82 Z906 82),Z1790,(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨(R u18 Z1083 18),(R Z1979 u55 55),(R u128 Z2899 128),Z3929⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4138,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1322 82),(R u75 Z2211 75),Z3385⟩,⟨Z663,(R u32 Z1514 32),Z2356,Z3639⟩,⟨Z950,(R u98 Z1827 98),Z2656,Z3833⟩,⟨Z1130,Z2016,Z2958,Z3956⟩⟩,⟨⟨Z497,Z1394,Z2243,Z3471⟩,⟨Z721,(R u63 Z1573 63),(R u63 Z2394 63),Z3697⟩,⟨(R u18 Z982 18),Z1880,Z2719,Z3875⟩,⟨Z1182,Z2067,Z3001,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4059,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1251,(R Z2116 u97 97),(R u62 Z3195 62)⟩,⟨(R u75 Z561 75),(R Z1442 u96 96),Z2285,Z3553⟩,⟨Z790,Z1763,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3762⟩,⟨(R Z1046 u17 17),(R u98 Z1942 98),Z2783,(R (R Z3909 u8 8) u72 72)⟩⟩,⟨⟨⟨Z320,Z4120,Z320,Z320⟩,(R Z1286 u81 81),(R u98 Z2157 98),Z3323⟩,⟨Z634,(R (R Z1497 u95 95) u125 125),Z2331,Z3613⟩,⟨Z917,(R Z1795 u97 97),Z2636,Z3801⟩,⟨(R u18 Z1094 18),Z1985,(R u128 Z2905 128),Z3935⟩⟩,⟨⟨⟨(R u75 (R u65 Z434 65) 75),Z4155,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u82 Z1332 82),Z2226,Z3437⟩,⟨(R Z670 u69 69),Z1534,Z2364,Z3649⟩,⟨Z960,(R u98 Z1839 98),(R Z2671 u50 50),Z3848⟩,⟨(R Z1151 u55 55),Z2028,(R (R Z2964 u123 123) u125 125),Z3963⟩⟩,⟨⟨(R u75 Z542 75),(R u32 Z1401 32),Z2252,Z3493⟩,⟨(R Z747 u11 11),(R u32 Z1618 32),(R u63 Z2401 63),Z3719⟩,⟨(R u82 Z998 82),(R (R Z1900 u69 69) u97 97),(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨Z1189,Z2080,Z3085,Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
