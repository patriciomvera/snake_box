import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2071452 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 63228026216531) (lf 105564793733166) (lf 9518817198302440800262)) (node (lf 10537361547) (lf 1080992019110461640) (lf 704590) (lf 10537361547)) (node (lf 97318524510351) (lf 7986798679) (lf 97318524510351) (lf 97318524510351)) (node (lf 139101174472891) (lf 9664315408) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 13355901063) (lf 66526426882073) (lf 12214517814) (lf 13355901063)) (node (lf 1318945) (lf 1135037413930598604) (lf 16241279062) (lf 1318945)) (node (lf 1466419) (lf 8389615675) (lf 1466419) (lf 1466419)) (node (lf 4722659250934311682080) (lf 105563317338136) (lf 4722659250934311682080) (lf 4722659250934311682080))) (node (node (lf 10134659219) (lf 139103053652125) (lf 12483035194) (lf 10134659219)) (node (lf 106113677861009) (lf 132507057856721) (lf 16241279072) (lf 106113677861009)) (node (lf 101167352135830) (lf 1056879) (lf 101167352135830) (lf 101167352135830)) (node (lf 1876169) (lf 10469621788) (lf 1876169) (lf 1876169))) (node (node (lf 12282159251) (lf 1941733) (lf 131954281152576) (lf 12282159251)) (node (lf 3825541159) (lf 68727597867123) (lf 136355146301546) (lf 3825541159)) (node (lf 103916399648923) (lf 8657969217) (lf 103916399648923) (lf 103916399648923)) (node (lf 14027432139) (lf 1597603) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 1597575) (lf 16443416787) (lf 11677679662) (lf 1597575)) (node (lf 12550627467) (lf 4501501008774590709802) (lf 15435874382) (lf 12550627467)) (node (lf 96768768688270) (lf 4722911483303528431672) (lf 96768768688270) (lf 96768768688270)) (node (lf 138551150198940) (lf 15369109520) (lf 138551150198940) (lf 138551150198940))) (node (node (lf 109960827576454) (lf 136354006204616) (lf 15369420854) (lf 109960827576454)) (node (lf 53328528777233) (lf 7584211023) (lf 827482) (lf 53328528777233)) (node (lf 133602945163411) (lf 8255266907) (lf 133602945163411) (lf 133602945163411)) (node (lf 106115557105825) (lf 10201284632) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 12013756563) (lf 576514084792107040) (lf 131953878499386) (lf 12013756563)) (node (lf 1859747) (lf 132506990543024) (lf 15705350250) (lf 1859747)) (node (lf 66524816023607) (lf 974959) (lf 66524816023607) (lf 66524816023607)) (node (lf 56630687948871) (lf 15369207836) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 2066179465188917542920) (lf 4353927054535982366758) (lf 1597518) (lf 2066179465188917542920)) (node (lf 102816082649227) (lf 139104933028053) (lf 138554572243056) (lf 102816082649227)) (node (lf 103366643826842) (lf 3178789) (lf 103366643826842) (lf 103366643826842)) (node (lf 15906513101) (lf 1335386) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1335443) (lf 16443416725) (lf 128654538260526) (lf 1335443)) (node (lf 10805797007) (lf 129758144315562) (lf 16643981390) (lf 10805797007)) (node (lf 35737416622097) (lf 136905574121688) (lf 35737416622097) (lf 35737416622097)) (node (lf 4362592303) (lf 133050571571216) (lf 4362592303) (lf 4362592303))) (node (node (lf 1171471) (lf 549489738181591066) (lf 133053121708086) (lf 1171471)) (node (lf 53330676293649) (lf 7449960495) (lf 16107044954) (lf 53330676293649)) (node (lf 1089973376418857106) (lf 4722929499901061201980) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 106115490054304) (lf 128653061865496) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 116558702747794) (lf 63229100089443) (lf 13087801408) (lf 116558702747794)) (node (lf 56628540203047) (lf 4501537042520552914994) (lf 16913309820) (lf 56628540203047)) (node (lf 136901614297241) (lf 8658067577) (lf 136901614297241) (lf 136901614297241)) (node (lf 15638012103) (lf 133051376877596) (lf 15638012103) (lf 15638012103))) (node (node (lf 6789122479188201341064) (lf 127558852821158) (lf 1597536) (lf 6789122479188201341064)) (node (lf 837765199679471754) (lf 1135043461982748884) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 35738222026781) (lf 83572547584016) (lf 35738222026781) (lf 35738222026781)) (node (lf 1712209) (lf 15436374118) (lf 1712209) (lf 1712209)))) (node (node (node (lf 10134610055) (lf 531472590289027094) (lf 102266795671606) (lf 10134610055)) (node (lf 1319055) (lf 139104396091627) (lf 1876054) (lf 1319055)) (node (lf 132504104607919) (lf 136904768684216) (lf 132504104607919) (lf 132504104607919)) (node (lf 1581121) (lf 10939990040) (lf 1581121) (lf 1581121))) (node (node (lf 11745239183) (lf 53332555816989) (lf 13087752250) (lf 11745239183)) (node (lf 10805780625) (lf 1974385) (lf 1876064) (lf 10805780625)) (node (lf 101717107957911) (lf 139104597278908) (lf 101717107957911) (lf 101717107957911)) (node (lf 1663171) (lf 100066027552796) (lf 1663171) (lf 1663171))) (node (node (lf 100615582834835) (lf 8929278099347788546210) (lf 12885688384) (lf 100615582834835)) (node (lf 127005875298439) (lf 134156727894194) (lf 136354877866086) (lf 127005875298439)) (node (lf 1531963) (lf 8658034801) (lf 1531963) (lf 1531963)) (node (lf 14564270217) (lf 12214255651) (lf 14564270217) (lf 14564270217))) (node (node (lf 1269787) (lf 136905372803303) (lf 16107724912) (lf 1269787)) (node (lf 4058562945784431853582) (lf 8121147447) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 68723839311901) (lf 100065222246416) (lf 68723839311901) (lf 68723839311901)) (node (lf 62128917192721) (lf 16644333688) (lf 62128917192721) (lf 62128917192721))))) (node (node (node (node (lf 1138823) (lf 116562394103954) (lf 13087653934) (lf 1138823)) (node (lf 12550643867) (lf 1117024664621449416) (lf 737358) (lf 12550643867)) (node (lf 97318524477583) (lf 7986798647) (lf 97318524477583) (lf 97318524477583)) (node (lf 139100906021021) (lf 9664380944) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 13356032135) (lf 66526963769369) (lf 12214550582) (lf 13356032135)) (node (lf 35736342732825) (lf 1135039063399366860) (lf 16643981398) (lf 35736342732825)) (node (lf 63225878470707) (lf 8255332459) (lf 63225878470707) (lf 63225878470707)) (node (lf 4722659250934043246624) (lf 13087473688) (lf 4722659250934043246624) (lf 4722659250934043246624))) (node (node (lf 12013707411) (lf 121510263619740) (lf 15369453626) (lf 12013707411)) (node (lf 1368227) (lf 132507057856689) (lf 16643981408) (lf 1368227)) (node (lf 101167352037526) (lf 1056831) (lf 101167352037526) (lf 101167352037526)) (node (lf 1876173) (lf 10469687324) (lf 1876173) (lf 1876173))) (node (node (lf 12282159239) (lf 2007269) (lf 133053792796736) (lf 12282159239)) (node (lf 7046832169) (lf 139104933028083) (lf 138554169589866) (lf 7046832169)) (node (lf 103916399583387) (lf 8657838145) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832738507) (lf 1335374) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 1204363) (lf 16443449557) (lf 11677728814) (lf 1204363)) (node (lf 1286173) (lf 130307900334251) (lf 15704342606) (lf 1286173)) (node (lf 96768768655502) (lf 4722911483302723125304) (lf 96768768655502) (lf 96768768655502)) (node (lf 138551351550108) (lf 126453501706256) (lf 138551351550108) (lf 138551351550108))) (node (node (lf 11476787339) (lf 119311240331416) (lf 126456051843126) (lf 11476787339)) (node (lf 53330676293661) (lf 7584210991) (lf 1876058) (lf 53330676293661)) (node (lf 133603213598867) (lf 8255266875) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115288670369) (lf 10201333784) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 14161240211) (lf 576514084792041504) (lf 133053390143546) (lf 14161240211)) (node (lf 10773348927599370633250) (lf 132506722107568) (lf 16108003440) (lf 10773348927599370633250)) (node (lf 94300641405253634983526424) (lf 974911) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 126457260597442) (lf 126454307012636) (lf 126457260597442) (lf 126457260597442))) (node (node (lf 3246771085906328846344) (lf 4353927053985891008550) (lf 1597526) (lf 3246771085906328846344)) (node (lf 129205167055019) (lf 1135043461982863588) (lf 136355683172466) (lf 129205167055019)) (node (lf 103366643761306) (lf 3195173) (lf 103366643761306) (lf 103366643761306)) (node (lf 495439944778072134) (lf 786467) (lf 495439944778072134) (lf 495439944778072134)))) (node (node (node (lf 1597587) (lf 531473140380483654) (lf 133052584837166) (lf 1597587)) (node (lf 1319067) (lf 129207784521898) (lf 16912449614) (lf 1319067)) (node (lf 62126769446959) (lf 136905574121656) (lf 62126769446959) (lf 62126769446959)) (node (lf 4228341815) (lf 136349106503696) (lf 4228341815) (lf 4228341815))) (node (node (lf 43433863553039) (lf 549489187821797402) (lf 136351656640566) (lf 43433863553039)) (node (lf 10805813401) (lf 7449927759) (lf 16241279066) (lf 10805813401)) (node (lf 1499191) (lf 4722929499900524331068) (lf 1499191) (lf 1499191)) (node (lf 106115489988768) (lf 136349643374616) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 1237015) (lf 133606435250403) (lf 12885540928) (lf 1237015)) (node (lf 100617059360903) (lf 4501537041969656250418) (lf 128658296356966) (lf 100617059360903)) (node (lf 136902151184537) (lf 8658067569) (lf 136902151184537) (lf 136902151184537)) (node (lf 14564335817) (lf 136349911810076) (lf 14564335817) (lf 14564335817))) (node (node (lf 7969822190145161576596) (lf 127008761233574) (lf 1876163) (lf 7969822190145161576596)) (node (lf 1053937981793255562) (lf 8121147507) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 68723839311931) (lf 85771570872336) (lf 68723839311931) (lf 68723839311931)) (node (lf 62128917192783) (lf 15704809578) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 11208351879) (lf 1777753) (lf 105565330604086) (lf 11208351879)) (node (lf 1269911) (lf 132507057873101) (lf 15435874390) (lf 1269911)) (node (lf 132503030849681) (lf 8389615731) (lf 132503030849681) (lf 132503030849681)) (node (lf 35738221944865) (lf 95667712540696) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 11745222795) (lf 68725718605853) (lf 12482887738) (lf 11745222795)) (node (lf 12953329817) (lf 4722875450107926216784) (lf 15435874400) (lf 12953329817)) (node (lf 101717107859607) (lf 139104060407996) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 102265050841116) (lf 1728707) (lf 1728707))) (node (node (lf 10268893319) (lf 860261) (lf 15369502784) (lf 10268893319)) (node (lf 819750800901554310) (lf 134156727763122) (lf 138553901154406) (lf 819750800901554310)) (node (lf 4501284810151336230954) (lf 8658034785) (lf 4501284810151336230954) (lf 4501284810151336230954)) (node (lf 15638012041) (lf 12215148598) (lf 15638012041) (lf 15638012041))) (node (node (lf 50029725442059) (lf 132506789404873) (lf 16241942642) (lf 50029725442059)) (node (lf 4058562945784431820814) (lf 7986896999) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 68723570810909) (lf 102264245534736) (lf 68723570810909) (lf 68723570810909)) (node (lf 132505178579089) (lf 16912769148) (lf 132505178579089) (lf 132505178579089))))) (node (node (node (node (lf 1204359) (lf 14564368595) (lf 11677581358) (lf 1204359)) (node (lf 102814874558603) (lf 4501501009324950700074) (lf 786510) (lf 102814874558603)) (node (lf 96218744414351) (lf 7986667575) (lf 96218744414351) (lf 96218744414351)) (node (lf 139101174472861) (lf 9664413712) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 7305658333200028598407) (lf 136903762026649) (lf 12214599734) (lf 7305658333200028598407)) (node (lf 53328528777241) (lf 7584211051) (lf 16912449622) (lf 53328528777241)) (node (lf 102816619585683) (lf 8255332443) (lf 102816619585683) (lf 102816619585683)) (node (lf 106115557171377) (lf 10201186328) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 12013723795) (lf 576514084792107088) (lf 126456320278586) (lf 12013723795)) (node (lf 1400995) (lf 132506990739664) (lf 16912449632) (lf 1400995)) (node (lf 100617260679318) (lf 1007735) (lf 100617260679318) (lf 100617260679318)) (node (lf 1876181) (lf 10469720092) (lf 1876181) (lf 1876181))) (node (node (lf 819738705199775878) (lf 1892455) (lf 136352327729216) (lf 819738705199775878)) (node (lf 1400875) (lf 136905641320661) (lf 133057014022256) (lf 1400875)) (node (lf 102816351084699) (lf 3162371) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906480331) (lf 1335382) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 1335435) (lf 14564368533) (lf 15369355310) (lf 1335435)) (node (lf 33537051025429) (lf 129758144512202) (lf 16107044942) (lf 33537051025429)) (node (lf 96218677297294) (lf 136905641238745) (lf 96218677297294) (lf 96218677297294)) (node (lf 4362592315) (lf 128652524994576) (lf 4362592315) (lf 4362592315))) (node (node (lf 11476885643) (lf 549489738181656650) (lf 128655075131446) (lf 11476885643)) (node (lf 53328528744465) (lf 7449960551) (lf 15435874394) (lf 53328528744465)) (node (lf 837769598262853778) (lf 8255135803) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 869298094524989600) (lf 15369175064) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 14161436819) (lf 576514084523606048) (lf 136351925076026) (lf 14161436819)) (node (lf 1867938) (lf 1990771) (lf 16242221170) (lf 1867938)) (node (lf 106115288719513) (lf 909375) (lf 106115288719513) (lf 106115288719513)) (node (lf 109964519030918) (lf 128653330300956) (lf 109964519030918) (lf 109964519030918))) (node (node (lf 101715631349897) (lf 128108608643239) (lf 1597530) (lf 101715631349897)) (node (lf 129204361715851) (lf 1117027414004498644) (lf 138554706460786) (lf 129204361715851)) (node (lf 102816283967642) (lf 3211577) (lf 102816283967642) (lf 102816283967642)) (node (lf 495439944778072078) (lf 1335392) (lf 495439944778072078) (lf 495439944778072078)))) (node (node (node (lf 873787397950750854) (lf 531473140380483606) (lf 136351119769646) (lf 873787397950750854)) (node (lf 10805764239) (lf 1941613) (lf 737366) (lf 10805764239)) (node (lf 62125695639569) (lf 136905573990584) (lf 62125695639569) (lf 62125695639569)) (node (lf 4228341807) (lf 138548129792016) (lf 4228341807) (lf 4228341807))) (node (node (lf 9731956875) (lf 1810525) (lf 138550679928886) (lf 9731956875)) (node (lf 10805813393) (lf 7449927727) (lf 16643981402) (lf 10805813393)) (node (lf 4353710855362368127014) (lf 139104597410012) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 106115221553312) (lf 10940022812) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 30238247673863) (lf 8634112179769926238370) (lf 12885606464) (lf 30238247673863)) (node (lf 127005875364007) (lf 134706483716275) (lf 131956831289446) (lf 127005875364007)) (node (lf 136351858475160) (lf 8658067553) (lf 136351858475160) (lf 136351858475160)) (node (lf 15638077641) (lf 138548935098396) (lf 15638077641) (lf 15638077641))) (node (node (lf 7969822190145161576584) (lf 1908841) (lf 15436636262) (lf 7969822190145161576584)) (node (lf 1053944578863022218) (lf 8121147495) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 35738221977629) (lf 10939924496) (lf 35738221977629) (lf 35738221977629)) (node (lf 53331750412305) (lf 16107462768) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 13355835527) (lf 66526963769431) (lf 13087719478) (lf 13355835527)) (node (lf 1269903) (lf 139104127639757) (lf 15704342614) (lf 1269903)) (node (lf 132504104607889) (lf 8389615723) (lf 132504104607889) (lf 132504104607889)) (node (lf 4722659250934311747632) (lf 100065759117336) (lf 4722659250934311747632) (lf 4722659250934311747632))) (node (node (lf 11745222791) (lf 68725987057693) (lf 12482953274) (lf 11745222791)) (node (lf 12953329809) (lf 4722875450107926020144) (lf 15704342624) (lf 12953329809)) (node (lf 100617327796375) (lf 1056891) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859779) (lf 105563585773596) (lf 1859779) (lf 1859779))) (node (node (lf 12282175639) (lf 1876195) (lf 126456722931776) (lf 12282175639)) (node (lf 1035923583015338118) (lf 133605831098546) (lf 131957099724906) (lf 1035923583015338118)) (node (lf 4501284810151336230938) (lf 8658034753) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 58829979639883) (lf 12483584058) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 50031738724379) (lf 136904835915977) (lf 16644595832) (lf 50031738724379)) (node (lf 4058562945234340462606) (lf 7986896983) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 68723570745373) (lf 105562780467216) (lf 68723570745373) (lf 68723570745373)) (node (lf 132505178546321) (lf 100067235512366) (lf 132505178546321) (lf 132505178546321))))) (node (node (node (node (lf 1335431) (lf 14832804051) (lf 11677646894) (lf 1335431)) (node (lf 12550627475) (lf 4501501009324950503466) (lf 1876046) (lf 12550627475)) (node (lf 96768768688294) (lf 2039929) (lf 96768768688294) (lf 96768768688294)) (node (lf 138551351550138) (lf 9664462864) (lf 138551351550138) (lf 138551351550138))) (node (node (lf 13745036271623) (lf 136903761928345) (lf 12214640694) (lf 13745036271623)) (node (lf 35736342732817) (lf 7584211047) (lf 786522) (lf 35736342732817)) (node (lf 133603213631667) (lf 8255332411) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115557171361) (lf 10201251864) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 14161207443) (lf 436899747296051232) (lf 128655343566906) (lf 14161207443)) (node (lf 1466531) (lf 132506990739632) (lf 15436914790) (lf 1466531)) (node (lf 1515577) (lf 1007679) (lf 1515577) (lf 1515577)) (node (lf 1026937276964864194) (lf 10469769244) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 1253401) (lf 4353927054535982596134) (lf 138551351017536) (lf 1253401)) (node (lf 58827831894059) (lf 139104664576213) (lf 136355548954736) (lf 58827831894059)) (node (lf 103366643826858) (lf 3187075) (lf 103366643826858) (lf 103366643826858)) (node (lf 14832771277) (lf 737315) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 1597579) (lf 16443482325) (lf 126455514972206) (lf 1597579)) (node (lf 10805797015) (lf 129758144512170) (lf 16241279054) (lf 10805797015)) (node (lf 1450033) (lf 136904835801273) (lf 1450033) (lf 1450033)) (node (lf 4362592311) (lf 131951059927056) (lf 4362592311) (lf 4362592311))) (node (node (lf 13624500363) (lf 549489738181656602) (lf 131953610063926) (lf 13624500363)) (node (lf 53330676293657) (lf 7449960527) (lf 15704342618) (lf 53330676293657)) (node (lf 1089971177395601554) (lf 2072701) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 106115490054320) (lf 126454038577176) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 86321931657363) (lf 1859683) (lf 138550948364346) (lf 86321931657363)) (node (lf 1368103) (lf 4501537042520553046066) (lf 16644874360) (lf 1368103)) (node (lf 136902151184567) (lf 576527830432464958) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564270279) (lf 131951865233436) (lf 14564270279) (lf 14564270279))) (node (node (lf 119309428072601) (lf 127558852821190) (lf 786499) (lf 119309428072601)) (node (lf 129205167022219) (lf 1135041812513980628) (lf 138555109113976) (lf 129205167022219)) (node (lf 1548349) (lf 3219847) (lf 1548349) (lf 1548349)) (node (lf 495439944778039310) (lf 1876131) (lf 495439944778039310) (lf 495439944778039310)))) (node (node (node (lf 11208302727) (lf 531473140380385302) (lf 138550143057966) (lf 11208302727)) (node (lf 1319063) (lf 68727060930667) (lf 786518) (lf 1319063)) (node (lf 106114751783057) (lf 1121530463204868280) (lf 106114751783057) (lf 106114751783057)) (node (lf 4228309039) (lf 85772107743256) (lf 4228309039) (lf 4228309039))) (node (node (lf 9731956871) (lf 68725987057755) (lf 105565599039546) (lf 9731956871)) (node (lf 12953329821) (lf 7449731119) (lf 16912449626) (lf 12953329821)) (node (lf 101717107957927) (lf 139104597409980) (lf 101717107957927) (lf 101717107957927)) (node (lf 1630403) (lf 95667980976156) (lf 1630403) (lf 1630403))) (node (node (lf 10268893331) (lf 8929260084949279064226) (lf 12885639232) (lf 10268893331)) (node (lf 127005338427527) (lf 134156727894226) (lf 133056342933606) (lf 127005338427527)) (node (lf 136352328261784) (lf 8658067521) (lf 136352328261784) (lf 136352328261784)) (node (lf 15638143177) (lf 11678277678) (lf 15638143177) (lf 15638143177))) (node (node (lf 7969822190145161560200) (lf 66528037642343) (lf 15705071722) (lf 7969822190145161560200)) (node (lf 1433647) (lf 8121147479) (lf 1433647) (lf 1433647)) (node (lf 35738221912093) (lf 95667175669776) (lf 35738221912093) (lf 35738221912093)) (node (lf 62127843434513) (lf 16241680498) (lf 62127843434513) (lf 62127843434513)))) (node (node (node (lf 11208417415) (lf 53332287348761) (lf 12214452278) (lf 11208417415)) (node (lf 87971266216078) (lf 139104396091597) (lf 16107044950) (lf 87971266216078)) (node (lf 131953275027600) (lf 8389615707) (lf 131953275027600) (lf 131953275027600)) (node (lf 4722659250934311747616) (lf 102264782405656) (lf 4722659250934311747616) (lf 4722659250934311747616))) (node (node (lf 5570256915) (lf 139103053717661) (lf 12482986042) (lf 5570256915)) (node (lf 106113677893785) (lf 4722875450107657584688) (lf 16107044960) (lf 106113677893785)) (node (lf 101167352135846) (lf 1056887) (lf 101167352135846) (lf 101167352135846)) (node (lf 1745091) (lf 13087506460) (lf 1745091) (lf 1745091))) (node (node (lf 100615582834823) (lf 1908965) (lf 128655746220096) (lf 100615582834823)) (node (lf 1035927981061849222) (lf 2007157) (lf 133056611369066) (lf 1035927981061849222)) (node (lf 103916399648939) (lf 8657969249) (lf 103916399648939) (lf 103916399648939)) (node (lf 112163810721930) (lf 12886237248) (lf 112163810721930) (lf 112163810721930))) (node (node (lf 10537361555) (lf 136905372803273) (lf 16913031292) (lf 10537361555)) (node (lf 97318524510375) (lf 7986896951) (lf 97318524510375) (lf 97318524510375)) (node (lf 106115557187741) (lf 13087408144) (lf 106115557187741) (lf 106115557187741)) (node (lf 114912656949392) (lf 102266258800686) (lf 114912656949392) (lf 114912656949392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9aa278c1110345 0x9dc26144f381a2 0x94c13744f58976 0x6440c783fc89ef) (w 0x13ee196834e89f3 0x4d227ec2a7069d 0x93227fc18f0292 0x3ac08645018162)) (q (w 0x12c411c83ce8a07 0x7e4056824c8a0b 0x14260ca84008a0f 0x142e194832b087d) (w 0x14360c6818f0831 0x143e17a82f70935 0x143c26c83010945 0xbdc18284328a1f))) (q (q (w 0x128c17c84208a23 0x39c07c45118a22 0x6440c683fe8a27 0x145610e824c87ff) (w 0xe9c11c80b30785 0x92c10e8223092a 0x5228bc0a1049a 0xc2a28cc0c70256)) (q (w 0xa64162451b84ee 0x147e06a82708a3b 0x148623583e50029 0xf6c291c03b0029) (w 0x105a1fec3fd083a 0x105e1fd847f0a46 0x113a291c18d0341 0x1102292c43f063e)))) (q (q (q (w 0x1312293c43706c6 0xd8c22b452986ae 0xfa400a452b894e 0x11fc00a43e988da) (w 0xf7c00a452d87f6 0x11c400a43df88a2 0xf7400a43ed87da 0x6240d844518872)) (q (w 0xfbe1f780148a5f 0x98c19a4531838e 0xbdc277453384c2 0xc1420d4535894a) (w 0xf6c00a453788aa 0x524251441d883a 0x51229cc4550842 0x874219453b81aa))) (q (q (w 0x130a29ec4250842 0x14fe21284590292 0x32c1b6836f06d5 0x125c17b84c286d7) (w 0x10a41ed80cc86db 0x12641f280cc86df 0x13441fd80cc87b7 0xf7422180cc87cb)) (q (w 0xfee18d833087bb 0x150606280c702cd 0x150e1308263066d 0xc522a0c541019a) (w 0x98c16c454585c6 0x6040d8454784ba 0x30c06381448a93 0x22404383e88a97))))) (q (q (q (q (w 0x153e0cb84008a9b 0x154622c818f0849 0xb622a9c119035d 0x9e4274455585c6) (w 0xd44261455789b6 0xd7c261455986aa 0xa7c164435986b2 0x11641ad8464853f)) (q (w 0xd8c1ae84c288cb 0xd6c219435d88ca 0xcb42574433884a 0x1262232c50b088e) (w 0x432285c4cf05ee 0xc6c1a7455b81aa 0x100415b84528abb 0x6dc0de82728803))) (q (q (w 0x52e1b5814a8abf 0xdae1eb84030029 0x52201c54b0029 0x13621f1c46907c6) (w 0xb5a26cc4bb06b6 0x3722a5c25d04c6 0xbec25040dd8186 0xd6c27345618602)) (q (w 0xc4a1acc359097e 0x8a22b1c25f04c6 0x502114c1c1038a 0x16602c8565824a) (w 0x74e0e981d70595 0x159e203821d0829 0xf1c262823b094d 0x15ae17083088ad3)))) (q (q (q (w 0x5722b6c179033d 0x2ac0cf456f8246 0x15ce11183088ae3 0x142150c2610541) (w 0x7640144575841a 0x20ecc07100e6 0xcca000c36706ca 0x6821b2c1af02de)) (q (w 0x9441444367821e 0x113407384148aef 0x32412e82568af3 0x15ee0a481a284af) (w 0x4d22bec299051d 0xa6419a41358246 0x1606107833a8aff 0xc422c1c2970579))) (q (q (w 0x48c168458585de 0x3b6076810c85a3 0x5215dc2970575 0x16121ccc3a30732) (w 0x5122c2c31104c6 0x9dc15f4587824e 0x162e093816c8b13 0x119a12ac25d04a9)) (q (w 0x7322c6c35506c6 0x5c4291458f839e 0x164e10f82488b23 0xd3a2cac12705b9) (w 0xd541a7459785e6 0x8be100822e8b33 0x10822b6c3570ad9 0x7b22cdc4230402)))))) (q (q (q (q (q (w 0xb2a2cec2a903e6 0x2fc0d8459f84f2 0x16860ee8288817f 0x168e13b82230615) (w 0xb622d2c2b7069d 0xf5c06645a7824e 0x2e404f43d7881a 0x8e412445a9806a)) (q (w 0x16b611b82488b57 0xd601a80bd013d 0x85a2d7c1850361 0x8f412442178392) (w 0x2fe0bf80be8b63 0x9c22d9c321069d 0x7c412545b58046 0x16e618f834e8b6f))) (q (q (w 0x7aa2ddc0ef0a31 0x2bc12441eb8392 0x8c01081428b7b 0xaf60f982bc8b7f) (w 0x4fc0a0801f01b9 0x170e0e482128b83 0x9122e2c21f0b79 0x8c0e6424583e6)) (q (w 0xc422e3c26f04e2 0xbc416b45c984f2 0x17360fd82c88b97 0x173e196807d0461) (w 0x77a2e8c0a90491 0x174e147828d005e 0x1756041817f02d1 0x4fa2ebc2790589)))) (q (q (q (w 0x95a2ecc141003e 0x10c0284257837a 0x95606482548bb7 0x36a098c0c70261) (w 0x6ec10140db8186 0xbb613182ec8407 0x962177c26305dd 0x6dc0e542598192)) (q (w 0x7360db81cc8397 0x3c2097c0c7025d 0x31407a40f1818a 0x3ce06280f281eb) (w 0x37a0efc1b903bd 0x98c17540df8186 0x4b6063812c85d7 0xa0a178c26305e1))) (q (q (w 0x984151428384be 0x163e0db858e8547 0x3b22eec14d06dd 0xd7c28340ed8076) (w 0x166618f85988a0f 0x9222efc31f0459 0xd6c2d145e186c6 0x178e182834e8b47)) (q (w 0x52065c3690195 0x32400a40c38186 0x31606280148193 0x52063c0c70029) (w 0xfdc00a436987e2 0xfd61fa801487e3 0x521dac3b50029 0xfcc00a43f787f2))))) (q (q (q (q (w 0x561ba801487e7 0x332003c0070199 0x44066400d801a 0x3361f080cc8023) (w 0x9521bac47307dd 0x97412c43e1837a 0x3260de80c884b3 0xda2066c4730199)) (q (w 0x11ec1f8436988ea 0xfc623c83f487df 0xfda1dac3bf0769 0x11dc1f943bf88fa) (w 0x561bf801487e7 0x150217cc2f909fd 0xd6c28b437f8302 0xfde1aa85ac87eb))) (q (q (w 0x80a1fcc2f50b45 0x7740f54479809a 0xab41a741eb855a 0x3400380c689ff) (w 0x168e194834e8a2f 0x3ca2f2c1dd0459 0x5cc291402d805a 0x179e0ee823281e7)) (q (w 0x82616c820905b9 0xd3a2d1c2af0b45 0xa8416245e9855e 0xb9617285c88bd7) (w 0x17b603180610191 0x6822f7c0d90285 0x1840a045f182f2 0xd9c16545f38252)))) (q (q (q (w 0xc741a7436784f2 0x177e0ee85de8beb 0xdaa2fbc325069d 0xd3a2fcc06300c2) (w 0x8042e145fb8552 0x17f6191834e8b87 0x8b22ffc11f0369 0x2ac2f04601864a)) (q (w 0x8fc12081c68c07 0xb240ea82c68c0b 0x1826129828c8c0f 0x9c22b3c5670499) (w 0x5aa0e8c27303a2 0x78c2e9460b8302 0x5b20f1c2530c12 0x2140b54609825e))) (q (q (w 0xb40b4408581de 0x183601b836a805b 0x142307c127027d 0x10603a80770082) (w 0x6d2028c1dd03d9 0x16dc1b34077823a 0xd9e0f9824a83db 0x36a2dbc14f035d)) (q (w 0x8e138826f0046 0x18c06c81310289 0x9bc0e785c68c23 0x89c11281c6839f) (w 0x18560a981b48c27 0x4ba30bc1530631 0x18660b3816b0092 0x50a30dc1250289))))))) (q (q (q (q (q (q (w 0x4941b5461d84da 0xc3e187861c8c3f 0x170a30ec079013d 0x5cc0f645c385f6) (w 0x17be02f85ee8c43 0x11e616b847905b1 0x84a311c29b038d 0x54401142138402)) (q (w 0x2a412546258632 0xc8c27f462783f2 0x18a617083fa89ff 0x5b2315c05d0281) (w 0x9e4312412b8256 0x18be09082d28c5b 0x852035c02700d5 0x88420a46318402))) (q (q (w 0x18ce11c8230882b 0xafa31ac2010459 0x82c177463783e6 0x4c231cc31305df) (w 0x18ee09f814300c2 0x92231ec3430c51 0x87c203463f8686 0x7c02380c28c83)) (q (w 0x42c06b8254808f 0x3a40b5425581d6 0x191607280f88c87 0x92a323c23d0bc1) (w 0x3ac0b646498472 0x160e15285828c97 0x1082326c0ef02d9 0x44c0d0464f843e)))) (q (q (q (w 0x180e11c86028ca3 0x107214fc1fb053d 0x4640834653801a 0x82c10282d68cab) (w 0x1966075816a8caf 0x196e058811101e5 0x432102c2050405 0x46c08540f581ea)) (q (w 0x14060fa85008cbb 0x107604480870839 0xa4c14781e503bd 0x19861b1834e8cbf) (w 0x1260b5804902cd 0x8c2318c2fd0c61 0x39c142466383ba 0xa261278288850b))) (q (q (w 0x7fa332c62f0289 0x11406341e183c2 0x19a609682dc8ccf 0x1822135c25104d5) (w 0x30c086460981d2 0x36c139466b818a 0x29e053859081b7 0x3c41494591878e)) (q (w 0x19be2b184ce8cdb 0x3ea338c0d104d1 0x39c0ad46738066 0x6c00e82728ceb) (w 0x18c03085208037 0x4fc0318666803b 0x16c1f446778286 0x74c311467980ae))))) (q (q (q (q (w 0x188e12882ce83a7 0x195e32b82e308f1 0x195c188825f0a2d 0xb6416b81bb009a) (w 0x794149465785c6 0xd4c2d941e5851e 0x19ee1fb84828b67 0x13e627c854f0835)) (q (w 0x153e21183050929 0xfba319c3470c65 0x19f6266800d000e 0x110c006800708a1) (w 0x3400383e88cff 0x31406181068d03 0x1a0e066800d000e 0x1a16074803b0211))) (q (q (w 0x6cc04f81630211 0x1a1e05d803d00b6 0x1a1c34283750d05 0x132c0ee859c8d0f) (w 0xb1c24384ab0992 0x21c04f80310ba6 0x98425c80bb00ae 0x4412e81c304be)) (q (w 0xf5a2cec0cd0d0e 0x1674343c36f032e 0x64c1ee459d829a 0xdba2cec59d0bba) (w 0x1a260a685dd8326 0x21c04f81010091 0x71423c468b80ae 0x4bc346c25d04c6)))) (q (q (q (w 0x4be06681690a2e 0x31c0b3468f8d16 0x18ca348c089018a 0x121c264863383ba) (w 0x12ac1e485d30972 0x1c12e81c304c2 0x1a3c03c80830d22 0x6ac0a680cd0d16)) (q (w 0x167434483dd034a 0x1a0a2cec14d0d0e 0x7dc2c145d38022 0x1a2600883de8d07) (w 0x1a2e22d80e9000e 0x116c003800d0d11 0x1a0e1a186828d13 0xbc616c820905e1))) (q (q (w 0x1a22347c03d07bd 0x7a415046918b3a 0x1a3a0f4c2c70596 0x2241ef42a18076) (w 0x7d412543df810e 0xd340fa80508d1f 0x1426284843680a3 0x732349c68f08a5)) (q (w 0xb74231469583a2 0x8be1a3822e8d2f 0x80a345c68b0219 0x81e19c82db040e) (w 0x4216dc58105d9 0x63409282ed8886 0xf5a19cc1450d22 0x1a6634885818322)))))) (q (q (q (q (q (w 0x9840c582430669 0x2cc13181c3038a 0x5a4082809f0022 0x874280469b82da) (w 0x1a6434d82ec8a03 0x6342ce8339026e 0x4dc08643398d22 0x9c40e5469982da)) (q (w 0x9412e81c104be 0x3a433580d3000e 0x27c03680cd0d32 0x148428083ec804b) (w 0xf8c1df80150686 0x9401e803b0072 0x544348818d0cfe 0xd0c2b340258672))) (q (q (w 0x1b6348819102a2 0x1b20e5c5a90c19 0x72c1bb81f50162 0x1a440c884050816) (w 0x1a3a036c0250672 0xedc1bb81cb8472 0x2e420584050812 0x1b404f80a10166)) (q (w 0x1a440c88343004a 0x1b60c7836e804b 0x9601283398d22 0x16c02b84290ca5) (w 0x1a440c7802500ba 0xb6e16d82ea804b 0xbae0fa81f90919 0xf5611b823907a9)))) (q (q (q (w 0x8ba176c08705d9 0x12e425584cd0472 0x34c00385870792 0x8be0c883d700ba) (w 0x100a280c0c30289 0x22404183db045e 0x63406682ed0cfe 0x17401280790d22)) (q (w 0xffc28440258672 0x10dc0c9841a845f 0x177433f42ed8a1a 0xdbc0c9844287ff) (w 0x88c28344038022 0x142614c82c68a0f 0xf401c803b0029 0xf2431984b88acf))) (q (q (w 0x194e1a185aa8c1b 0xf4150818f07f9 0x160434442a181ee 0x102c0cb842487fb) (w 0xf1411e84b68b03 0xd0c184467f87aa 0xb8c19b43098696 0x1a7601981ee8d37)) (q (w 0x1a7e1a68343057d 0xdde1bb819706f1 0x15d603a857500e1 0x1a8608c84cb000d) (w 0x118408d85d106f9 0x174634383430d42 0x1a861a1824508a5 0x71411480170081))))) (q (q (q (q (w 0x6c40b18007021a 0xf402d859d013e 0x10412283a48083 0x1a1c1a185d10d42) (w 0xe5c02083bc8453 0x1a5a114c6870452 0x1a4403a82050b86 0x114c1d0845508ba)) (q (w 0x5940b181b308ae 0x5c00f80d7013e 0x14084810b04aa 0x1a1c114803d0012) (w 0x8a62b180068213 0x9412ac3ad000d 0x19fc08482298452 0x8a40204109831e))) (q (q (w 0xecc10e83a68b3b 0x1a2a020c2290082 0x16c3488075002e 0x42410d80410742) (w 0x106343818f007a 0x10422c859d0755 0xec2020c18f0d0e 0xe5c1d583a50c66)) (q (w 0x4260d880250752 0x114c22f82390cc5 0xd1c22c83bd08ae 0x1e407581630212) (w 0x8a401281548213 0x15d20aac1810362 0x5c0aa83a10d22 0x1404d8109021a)))) (q (q (q (w 0x1a1c0c78041007a 0x27c02d82548083 0xdbc343803d0082 0x5b402181d88083) (w 0x5b434685168137 0x3c04480e90c12 0x33433541098d0e 0x58e343810902ab)) (q (w 0x8a60438057013d 0x31c0b6416382c6 0x95601d8101019a 0xfcc3418549082d) (w 0x46408083f10cbe 0x3241f181b5021e 0xce407b82a10ace 0x26a1cbc6870076))) (q (q (w 0x2a40e5409b8202 0x116422b845306fa 0x15c04d81b5077a 0x58c01c8397010e) (w 0x26e34383430672 0xec0b1c0110731 0x26c0848398872f 0x44020836f031e)) (q (w 0xdbc0c7809b075a 0x11409740418082 0xe5a04dc09f02d2 0x20c0bf809b007a) (w 0xe741d6818f0742 0x762097c0410d0e 0x4bc19c8057009e 0x1a1c01c803d0082)))))))) (q (q (q (q (q (q (q (w 0x9540bf81ac809f 0x20c01e804f0542 0x4bc19c80410d0e 0x42402d8154809f) (w 0x13c0418229013e 0x1063438041025e 0x5aa027c06d0d11 0x26c02bc1b30202)) (q (w 0x1a1c041804f02fe 0x426075865e80db 0xfb41f4805107e6 0xec2b383e30192) (w 0x4be3438031007a 0x132424381f50b05 0x3ac25c83890996 0x45c08c83e5000e))) (q (q (w 0x7c085810d021e 0x27c04d818100ca 0x19c3438343025e 0x87c31f401f8082) (w 0x108204dc45500cb 0x154404d818f00ca 0xee40c783bc8137 0x26e11c809a825f)) (q (w 0x108a0aac55108ae 0x2940aa818f0136 0x7c04dc551025e 0x16aa00fc06d0082) (w 0xd0c2a88155843e 0x1084211841b0146 0x2940aa41ad8082 0x115422b855102ab)))) (q (q (q (w 0xd0c09781ad031e 0xa4a0d6c06d0082 0x1c1f641d981d6 0xed2149c4b904ab) (w 0x1482150c3c9000e 0x132219cc499000e 0x3ac003825d0cbe 0xce40aa854d095e)) (q (w 0xd0c04482930542 0x7c03680410d0e 0x12ac306848682ab 0x7c03c806d000e) (w 0x18cc234429382aa 0x1a1c04e866b08e2 0x1b41da815500f2 0x7c044829307d2))) (q (q (w 0x70412f85c6803f 0x4406f825d00db 0x42c0aac013000a 0x121a149c01f0d0e) (w 0xe2426584c90d06 0x45c08c83e50022 0x5a40c08293021e 0x27c022816d01d6)) (q (w 0x26c343801f010e 0x63c1be409b8082 0x1754027429386f2 0x21c04f80450136) (w 0x4040d9409b803e 0x15a080c1810c16 0x19fc2b44057810e 0xce625580108543))))) (q (q (q (q (w 0x14602884870021 0x2b402880650939 0x1441c4801080a3 0x12e400840518672) (w 0xe4018804100a2 0x1a1c04d801f01d6 0x5fc04381010542 0x1a1c00f809b00ae)) (q (w 0x5540834041835a 0x14600f80410d0e 0x44337863d0999 0xa8402881a507ca) (w 0x5bc0bf80410256 0x21c343810100ae 0x7e0d6809b003e 0x83c30281e70485))) (q (q (w 0xc540eb82808083 0xaac15f40518626 0x1961b181a280af 0x10619b80410675) (w 0xaea04dc279058d 0xd6c277410186a6 0x1162095c559098a 0x1ca0aac58d0a52)) (q (w 0x193c21241ad804a 0x75e0c9839d0326 0x79e1cc8221077d 0x3400880c30ced) (w 0x158c107c007019a 0x8743374281829e 0x8841d542bb8972 0x87c2614339843a)))) (q (q (q (w 0xe9a19cc3390766 0xce425184970446 0x75e0eb82810673 0xe8422a821f08b1) (w 0x9a20ebc18d03ae 0x53c19c42698392 0x12f410f83b0872f 0x41e0158106873b)) (q (w 0x3341ed82bb0a2d 0x1740d681410086 0xdbc01280bb0436 0x75c0c9818d0d12) (w 0x41e083810a8087 0x74a0c9c3550cb5 0xc640f483130416 0x74e0308564835b))) (q (q (w 0x5aa0ebc0890c85 0x30a0f4c1af01fe 0x1b42e9420b819a 0x174a1d2c0df00db) (w 0x6a41d283a784ba 0x21c0e9809f03d2 0x1a120f4c20b0026 0x2240eb809f0352)) (q (w 0x37c12c806c83af 0x33409b851901d6 0x69c049816902d6 0x1b60eb81e90356) (w 0x6ec16e821308f5 0x32429083e30392 0x153404383690186 0x27c06a8137072e)))))) (q (q (q (q (q (w 0x7a4012806d003e 0x502036c34b03ae 0xe8c01280730bb6 0x11ec109821b043e) (w 0x7240dd81bf0b2a 0xfb4064852107c6 0x153404383690186 0x27c06a80830112)) (q (w 0x9aa06fc34b003e 0x74c02741a78392 0x6ae03680cd0186 0x49c26385c30cf9) (w 0x12ac24382bb01aa 0x5b428b83db009e 0x6ac007800b01d2 0x2e06f806d0126))) (q (q (w 0x11da06fc3470bcd 0x11ec10080df0212 0x6ec234841d0b2a 0x30c0648521031e) (w 0x2242a6808707be 0x8ac18841ab80f2 0x70413181c504be 0x1a6407f85d303af)) (q (w 0x2c012804f02ae 0xd3a005c06d0356 0xac41a7406d8a22 0x82e158851283d3) (w 0x5c4135c0ab0341 0x9660de82588577 0x3ca023c1bb008d 0xd4c2c140f386ae)))) (q (q (q (w 0xe8e0088516872f 0xffa1d2c3510c51 0xbf410943b18806 0xd9e1af83668427) (w 0x172a142c32b0509 0x1430843b38a96 0x1462b1805087bf 0x165a1ffc0ab0c8d)) (q (w 0xd7c2fd435186a2 0xcc61ab83308807 0x18821abc19101f1 0xbc0ef4417831a) (w 0xe8a0efc28d051e 0xac414243a3819a 0xd4618d8350850b 0x13fa20ec2af0b41))) (q (q (w 0xd8c20b44ff85f6 0x7b61b181ec882f 0x1a72289c2fd0bf9 0x73228bc1c903ea) (w 0x13de27b82530b6a 0xb2c12f85d307ad 0x124c0fa83948a53 0xdcc0fa83c08a93)) (q (w 0x15960c686888ab3 0x77a133c27504cd 0x159e12e81c304c2 0x15a612f8261058d) (w 0x2540a145758ba6 0x6542ba83d6812b 0x6d405b81888b07 0x5641718187029e))))) (q (q (q (q (w 0x116c2e941878bba 0x6260c68159045e 0x42a22dc0d500a1 0x6d41eb845b012a) (w 0x6540c38189029e 0x51204ac5dd0b06 0x1a220c3c0610252 0x6342ee80950b6e)) (q (w 0x5040088130812b 0x2542ee8159012e 0x53c0da83070cde 0xe3a04ac5650bba) (w 0x744141413185d6 0x160c1d381d184e2 0x1840624283812a 0x1141ba83a2874f))) (q (q (w 0x42c0a1813f0032 0x146c1b44019820e 0xd0c01e83bf07e2 0x2542c180430696) (w 0x42c00c8187028e 0x662ee8283020e 0x1161a583430a35 0x131c26783f90971)) (q (w 0x942e983ad0996 0xa0c04a8583028e 0x17740ac80190c76 0x41e1a582168033) (w 0x1212085c1b50311 0x13d425d849704d2 0x35426385d2842f 0x174a134c5dd0032)))) (q (q (q (w 0x10c1348045099e 0x1160858147012a 0x160c02284cb0ba5 0xe1c0fb8484808b) (w 0x1140c480bd0217 0x7cc0fc838083ef 0x1140c480bd03ee 0x7dc09884be83ef)) (q (w 0x1140c480bd0b06 0x160c12684be8263 0x11405083430086 0xd2c10b41898262) (w 0x10c1a1824d069a 0x6406a80cf012a 0x4c402280a10bba 0x6541eb40198312))) (q (q (w 0x3c200cc0190087 0xbe147828d005e 0xc4a022c0b70b5d 0x43c34f409584f2) (w 0x34c06140f18032 0x63422941318cee 0x62408b83808313 0x10c00c81f903e6)) (q (w 0x11620cac10b0313 0x640c68195022e 0x8ca0c4c1890086 0x79415141958402) (w 0x4433541e5851e 0x7de0668007001a 0xda2078c18901e1 0x131c003800d0022))))))) (q (q (q (q (q (q (w 0x3400883be842f 0x9a62678233800e 0x1a541394283829e 0x6341418688851b) (w 0x241df418d8bba 0xa0e26780110262 0x158c00880cd0261 0x10c0c685dd0506)) (q (w 0xa8e2b1800c8507 0xa8c14184cf0019 0xe8a0c6c18d0506 0x3540a2827104ba) (w 0x3c413a8277042e 0xa0e021818d0bba 0xafc13b84c703ed 0x624087834d0686))) (q (q (w 0x6406a8103031a 0x32081c5dd0086 0x1840318369098e 0x3c413b85dd0506) (w 0x3406440f1831a 0x40c07881d104ba 0xc1c141806100c6 0x3c62ee82b9031a)) (q (w 0x159408c84cb0019 0x40e07880190086 0x159408c84cb03ed 0x62607880190086) (w 0xf40c6c01107e1 0x46426581030312 0x3c400c80430aca 0x10e11183088033)))) (q (q (q (w 0x502078c12705e1 0x88408341038c3e 0x133417084d0820f 0xb8433e4189899e) (w 0x3400883bf0a5a 0x3220c4c189000e 0x974003800d0022 0x88e12882d28443)) (q (w 0x50213bc3430c4d 0xc6c16742838746 0x18403183988547 0xeb40068162857f) (w 0xfca0b1c3ad000e 0x1324008800d000e 0x4400380c4859f 0xe6611082f08613))) (q (q (w 0x44006800707c5 0xb0c18943f9890e 0xa1222dc1af066e 0x4fc1b744f584a2) (w 0x159613c80228a37 0x48c2b2862306d1 0x88428d813305fe 0x114419180cd0186)) (q (w 0x3142be82cf02ce 0x4400680070cfa 0xb8c11083a3019a 0x154c22d82df04c6) (w 0xc9c00c867488b7 0x19541eb41238246 0x15f416781230aa7 0x3140c083dd02de))))) (q (q (q (q (w 0x8841d185550cfa 0x4400680070186 0x116c06683070cde 0x4400380c30a36) (w 0xc1c337800d0746 0xb8c1894123819a 0x39c158828688b7 0x65c20c42878656)) (q (w 0xc9c2b7451b8032 0xf7414285288adf 0xb0416182950302 0xfbc13c836904a2) (w 0x15540068011000e 0xb3c11082610746 0xa141eb42c18532 0xb040b383dd0ba6))) (q (q (w 0xb0c13c836904a2 0xb3c06680c5052a 0x4400383ef0532 0x9841d18555001a) (w 0x30c2a942858442 0x3340068007018a 0x59a160c2610022 0x13d41ee82c38302)) (q (w 0xb0407b802306d2 0x15541f780c5050a 0xe8c0088007059e 0xa6411080cd001a) (w 0x48c0a78261052a 0xc0c06881348047 0xb0c1ee8135832e 0x3141b485550cfa)))) (q (q (q (w 0x53c1b78147018e 0xa1609180cd0442 0x4b42aa81350cf9 0xdbc0a381590583) (w 0xb0e0918221029e 0x110c27ac181066d 0x1c13184c70586 0xf72142c023050a)) (q (w 0x98c26384f50582 0x8c0a38285001a 0x48c110814f06de 0x97c0d282c6850b) (w 0x48c01182850022 0x1a6c09a84cc8583 0x131c27a83dd0582 0x51c142801104c6))) (q (q (w 0x48c0a7836f0046 0x8840a780f70aca 0x4642ba40238246 0x8c142c3d70247) (w 0xc9c19184468047 0xb0e18184d68583 0x956006801104a9 0x1c1da80a90029)) (q (w 0x52054c00d0022 0x12e412a4529801a 0x154e008867c84ab 0x5722bac0190b65) (w 0x164422c457d8032 0xb422c1c0bb0166 0xc1425042d18402 0x97c188458d85fe)))))) (q (q (q (q (q (w 0xac4245459184c6 0x6fc1d94597856e 0x7ba0dfc1bd0376 0x8c20f7c1c90566) (w 0x2c40794231865a 0x74606a81d081e7 0x2a02bc27500ad 0x641a743b3820a)) (q (w 0xb7410482028b3b 0xb7616a826e8407 0x7f430982e5038d 0x126c0fdc59f03f6) (w 0x11ac24c85110606 0x6427d42e58842 0xc9e193859c8b3f 0x12522b7c0190add))) (q (q (w 0xa1a2cec3c30c92 0x16341a7428783ba 0x7a600c81e88b57 0x4b22d7c2530cad) (w 0xa64164404d809a 0xbc4127841c825b 0xc430e41298252 0x57600c80fb02ba)) (q (w 0xb2a164c2f30941 0xc620fec27b03fa 0x9ee0a8827d044e 0xd5a13ec295050d) (w 0x6b416342878066 0x67e0a4819e835b 0xb2e18e831f095d 0x12421abc1490771)))) (q (q (q (w 0x16ce124821d0d1e 0x12ca2dac2a102aa 0xbf427545b78636 0x2842da45cb85ee) (w 0x15ee088857a8b6b 0xe122dac0b30b69 0xe4c10e80a107ee 0x14022dac5b5072a)) (q (w 0x3340088007001a 0x62c0b445018746 0x16d605c85b48ba3 0x15b2158c2b10a25) (w 0x144e22c85510a7e 0x174409383a50981 0x5e404982a10a26 0x116405080b3078e))) (q (q (w 0x144e2da84c50986 0x16d618282fd0861 0x13ca2dbc31f0b6d 0xe8c2e844f38392) (w 0x12322f3c5630bbb 0xad4155848903da 0x179c28941ed856e 0xe8a2fdc0930166)) (q (w 0x97c1d146058792 0x5e419882df0622 0x15b41e243118c0a 0x1bc2e88311063e) (w 0x144c05085fb028e 0x1be0c780930166 0xc461ea823d0789 0x2e420f868f06f1))))) (q (q (q (q (w 0x554050831100de 0xa84125406f8166 0x28403780b90a92 0x179a037c0b302aa) (w 0x12da198c1510126 0x1ba1eac4ed064a 0x1be28980b30662 0x554050869306f9)) (q (w 0x119c05983bd047a 0x1772037c06f0172 0x1bc25c80b30126 0x92410e839280df) (w 0x156428a43318b66 0x7cc1c7446787a6 0xf52175c2eb0702 0xacc263438f8b6e))) (q (q (w 0x97c23984870b8e 0x1ba1eac25d0382 0xc04215406f8176 0x165c1a74473860a) (w 0xe6a28ac3d70a27 0xc221d0c3a10322 0xe8a184c0cd001a 0x8842aa45498b22)) (q (w 0xc9419484de8ab3 0x5aa2c8c34f0adb 0xa6427045b38c8a 0x152c26645b789ce) (w 0xb601681668a97 0xa3a266c4cd0aa5 0xaf22eec2210612 0xa7430942bd8226)))) (q (q (q (w 0x9841d145e7837a 0x122c158848e8bf7 0x18162fb84e48563 0x182623185f708ad) (w 0xdba305c2210cad 0xf541d1460d860a 0x12bc19185a48c23 0xf5c15885910966)) (q (w 0x150c1d142b18b6a 0x57c110828e8c3b 0x182c30882b10c3a 0xf5418442b18bf6) (w 0xa1e088828687ab 0x123a308c483070a 0x17dc1c8461f8bee 0xf5c308861f050e))) (q (q (w 0x15642da83d50c12 0x1bc158816d01ca 0x91a143c0b90126 0xd8c34442478436) (w 0xa1e14382b184aa 0xcc6198823908cd 0x12d4211857b0709 0xf561eb83918662)) (q (w 0xaae15b82ab0919 0x115a1eac35d07a9 0xf561ae83d50662 0x116429f84f1070d) (w 0x28405980b907aa 0xa1e143835d07ae 0x1c00680c3027d 0x119e088867287ab))))))))) (q (q (q (q (q (q (q (q (w 0x150c278c3a302d1 0x182612185328a7f 0x1404308c1c3038a 0x1bc05980970c3f) (w 0xadc1fc406f850e 0xda427f83f2850f 0x64420544ff87de 0x170c207440b88b2)) (q (w 0x101620484050826 0x176a037c3fd00dd 0x2cc2ce44098422 0x284240838303ea) (w 0xd8c22a459d80de 0x1bc24b806f0b3a 0x11562bd84c280df 0x10fa037c0b900dd))) (q (q (w 0x113c18282b70b72 0x105a24bc4190876 0x124c24480b30622 0x28415b82b50556) (w 0x12dc19085a48623 0x10d220bc4fb0906 0x105c18283790326 0xadc2f141938622)) (q (w 0x131424284250642 0xf6c0aa84970326 0xeec324843e8327 0xdec0fa83118166) (w 0x105e05084410876 0x2cc08882bb0781 0xf1224bc2b70702 0x4441a7832d014e)))) (q (q (q (w 0x13ec1c240a7860a 0x29e1eb8305014e 0xde41dc81110575 0x125c1eb80b3014e) (w 0xf5c11783db082e 0x4442c140a780de 0xf5c20b80a7070e 0x72433840a780de)) (q (w 0x14742eb82750976 0x15bc26044178532 0x7c40f784bb0b5e 0x1f410584bd082e) (w 0xcc0888171094e 0x10941c384bf078e 0xd8c1b080b3090a 0x29c19f83410a4e))) (q (q (w 0xf6c11783d70326 0x8f40f640a780de 0x64e15b84930782 0x13ca0f6c1fd09ed) (w 0x2e405341f1849e 0xe4422a8386814f 0x108a105c0a10166 0x14f405983b90c06)) (q (w 0x8bc1eb820b084a 0x29c1ae806f07b6 0x167c22b40a78172 0x118a105c4370802) (w 0xb4616f82e305a2 0x91c2e4851708b9 0xef4295823905a2 0x118422981f50166))))) (q (q (q (q (w 0xd040aa835d06be 0x2841be820b067a 0x14dc22c83db07ae 0x1bc05384370836) (w 0x28418840a78172 0x1bc1bd843b03ea 0x5dc070814a8417 0x6840d180fb02ea)) (q (w 0x52e05c820a81c3 0xf020bac0b9092d 0x148c0b883730ce6 0x5c403e857c82ef) (w 0x5dc0888373070a 0x50c0a080cf0242 0x5d405080b3012e 0x8bc053814b02a2))) (q (q (w 0x3820b8c06f07ae 0x120c1c281110066 0x2cc1e284a907ce 0x2840338171065a) (w 0x52c0ba83070266 0x1bc1eb822f014e 0x33c233414b8172 0x50c1c382b702e3)) (q (w 0x52c04b80b9090a 0x1bc11783d702a2 0xc8425b414b814e 0x5de10e860282eb) (w 0x13ea105c465069d 0x180c241424785ee 0x124410e80b30782 0x2e4198843e85a3)))) (q (q (q (w 0xe1216fc0a10166 0x5de1c9837302ee 0x7d41fa82bb07a5 0xb7c16880b302ee) (w 0x1bc11783db0296 0xcc41c241778172 0x44405c80a10166 0x52c1ed83d702ee)) (q (w 0x129c15b84fa82ef 0x5dc1b68441090a 0x1bc11783d70296 0x50c0b883868297) (w 0x54404b80b9090a 0x52c1a0835d06c6 0x29c037822f07ae 0x115c0e5837c8297))) (q (q (w 0x2cc05c8453077a 0x5c60a584590142 0x7820bbc2990bb9 0xa64148812d0c0e) (w 0x72c073845e8397 0x3f407d80e5021e 0x50c1be80cf0066 0x118404b80b908a6)) (q (w 0x5541ae835f02a2 0x116421b81710682 0x8bc1eb80a70296 0xc14330403380de) (w 0xe8c184816680df 0x6f40db826e814f 0x89c27b82ee8173 0x3ee13c80950632)))))) (q (q (q (q (q (w 0xf040c981790925 0x12bc19184b281fb 0x8342ed414b8ada 0x1462038c07500e2) (w 0x14a20aac169010a 0x1c20b8c0070022 0x17c2ec8143002e 0x342b28368802f)) (q (w 0x17e00380110442 0x184c0e3827f0631 0x19a406d84fe80e3 0x3c00981b90cda) (w 0x6f400481bb036e 0x170409e80748027 0xba40e3827b03b6 0x158c3098319062a))) (q (q (w 0xe8c1ea40db82a2 0x5d6196817482f3 0x64e274860b09c9 0x6b60a882790359) (w 0xadc0dbc1910cc1 0x76e05585f08397 0x20c0428679013d 0x8360ed83c483c3)) (q (w 0x72c18e84af03c2 0x12dc018819106c6 0x9fe0e7862c844f 0x120c21f854f044d) (w 0xa4606882f8844f 0x6441b1854f069d 0xaee1eb8483056e 0x20c0f0801b02a9)))) (q (q (q (w 0xf12168c25308da 0x7bc25682d10be2 0x6441b180b103ea 0xdc0aa41ef896e) (w 0x556236808303c2 0x12bc0f78385041a 0x10fc25b838f063a 0xaec0c88363092a)) (q (w 0xcc1eb82270906 0x14440e5848283c3 0x8360c885e283df 0x21404f805b07c5) (w 0x3f2042c2290106 0x10ec04283c10156 0x3f60c882b70b2e 0xc407e819100dd))) (q (q (w 0x89e0ed83c280df 0x13c2037c06f07b5 0x76c1dc42bb8106 0x10d421483630576) (w 0x1062037c19100de 0x3f403783db0bc6 0xcc1eb819106c6 0xffc1e0406f8062)) (q (w 0x124c2488085043a 0x21615b85970902 0xc40428511036d 0xaee2d2843a83b7) (w 0xd8c037851103b6 0x1be01983d70322 0x14b202dc05b0a59 0x76e2688089000e))))) (q (q (q (q (w 0x5ac04f80ef00b5 0x138c11481db0452 0xc7c194844f00b7 0x784019803100de) (w 0x1be18f81b68063 0x89c077c0830b65 0x6441b1806f060a 0xa1c07c41db81fa)) (q (w 0x76c04e816b01ca 0xadc03740f98322 0x107c15b80ee83b7 0xee405580e081df) (w 0x6441b1806701de 0xadc1ec8427060e 0x2742d94067883e 0x19e07c806681c3))) (q (q (w 0x1be288808500dd 0x216129801b0b75 0x524042856b091d 0x107c2448491043a) (w 0xad42cb848108d2 0xd3c2888363056e 0x1bc04e816902d6 0xd8c18f80670a22)) (q (w 0x78401983d70322 0xca410640678062 0x124c02d82b706c6 0x64407084a5086a) (w 0xf5c0338493056e 0xc601881e10066 0x113c182831f0575 0x78401883db0832)))) (q (q (q (w 0xc61eb819106c6 0xcc11485fb040d 0x5a202dc69b05c6 0x1a6c02d809d0bf6) (w 0x19e2a1830880b7 0x22432f80070191 0x19c2a1816b0092 0xa6415e84488093)) (q (w 0x19e15b8363052a 0xd8c30585f70895 0x10fc20c83050322 0xadc105406f856e) (w 0x19c21d40858876 0x11140f881de80cf 0x19c19d81e30482 0x6441b18013056e))) (q (q (w 0x19e20c83050876 0x72c03383250895 0x19405583bb010a 0x10fc037844d0292) (w 0xf6c20c83050876 0x6441b180310a82 0x158c141403187ae 0x6da032c05d02a2)) (q (w 0xb2425140678b2e 0x974280406f8b96 0xd3a042c12705e2 0x3860c88363050e) (w 0x1bc02e8085071e 0x216032805d010a 0x150c077c05d0a01 0xc41ee83d7010a))))))) (q (q (q (q (q (q (w 0x21614d85cc8063 0x123425883050b45 0xd8c21784dd093e 0x159207cc1130322) (w 0xe0a0e5c1fb037a 0x786182858d05ca 0xde42da81cb08e5 0x15a403381e10842)) (q (w 0x3e6088810f01f2 0xb2c25b832909c5 0x10ba07cc0f90397 0x126a0f8c14b0b56) (w 0x12840ee85650aee 0x52c2894207892a 0xfe416782070b6a 0x9640a580e503e2))) (q (q (w 0xd8c07c805b0c32 0xf5c2cb81130322 0x11940f0834e80b7 0xd8c02d84190892) (w 0x444089810f0322 0x16e1eb85970062 0x19a07cc36300d9 0xb2033c1cb0a22)) (q (w 0x19c2a1802d8746 0x16c288820b07ae 0xf5c0c883630b2e 0x10bc2f1849e80b7) (w 0x44c0c883630556 0x5ac14585c680cf 0x27413c809b03fa 0x3f423483810912)))) (q (q (q (w 0x7b204ec2b7056a 0x16d4239837904f2 0x44408781b703c2 0x78433040fd80ce) (w 0x19c04e80fd0842 0x19e088810f0322 0x276274831f0961 0x19c04e8569014d)) (q (w 0xd3a033c113021e 0x6441b182ab013a 0x82204ec5110226 0xfea053c2530746) (w 0x123c33d82e10336 0x2140fe81c7014e 0xe042448237043a 0x120423484930922))) (q (q (w 0x4441b182b7056a 0x3f6087809d0ad2 0x3e2053c0a7038d 0x3e60c881ef01fa) (w 0x8741e280ab0b61 0x125425a838502aa 0x29a07ec363096e 0x29e042856903fa)) (q (w 0xb1c14580870405 0x48413a816702d2 0x29c26d82910616 0xe542778149043a) (w 0x3f418f84a5086a 0x27407c838f037e 0x43c1b180670a22 0xcc1eb80310222))))) (q (q (q (q (w 0xaac0db406780b6 0x16c0248066813b 0xa640ea80408093 0x76c2278509025a) (w 0x112421d843f03c2 0x12422184190872 0x444089810f00b6 0x1402020c3d70062)) (q (w 0x12602e81130996 0x6b40a1800701b9 0x3ba02dc56902a2 0x1ca033c10f0ad2) (w 0x184c03883150422 0x19c024407182a2 0xc602083d70062 0x3418482210cbd))) (q (q (w 0xc7c024c4ab0083 0xf12033c3e50596 0x19c07040a784d6 0xd5c1e9406787ae) (w 0x108c0a484b481c3 0xdbc0a4826881df 0x3f630683da81f3 0x11cc24d83030841)) (q (w 0x19e07e8066825b 0x29e0c88363014d 0x2ac1e885490ab1 0x6441b181930ca2) (w 0xf3a0a4c325065e 0x86c2f080ab048a 0x2741b183f90292 0x195c2f3833482ab)))) (q (q (q (w 0xf341e8814905c6 0xc940aa82350472 0x29c308809d0652 0x67204ec18302de) (w 0xd8c135836301c2 0x5bc04e80a78322 0x155427f409d8306 0x34003801104ca)) (q (w 0x17c02082210746 0x18440c8836300bf 0x5bc05340e18306 0xf5c04e80e10306) (w 0x15242ac8604813b 0xd8c12483630436 0x12c41e780ab0322 0x67c27340a78a0a))) (q (q (w 0xf3c05582ab014e 0x44c0c88363085e 0x15a40c8805e814f 0x3bc2b840e1821e) (w 0x5bc0c88363078a 0x441da40ef8306 0x15a40a4c00d000e 0x8741194155821e)) (q (w 0x55405582390492 0x43c2b4836301de 0x14e42b840ab8306 0x29c07080ab0786) (w 0x6441b18183013a 0xc41ee816f07ae 0x12aa033c0fd00ce 0x14041f282870b72)))))) (q (q (q (q (q (w 0xf5c0c8836300ba 0x17430f409d80ce 0x19c018809d0306 0xbf426b403187ba) (w 0x68204ec5610936 0x142c28040a78322 0xc4033805d00ca 0x19604085a88063)) (q (w 0x632033c1510505 0xb62055c00d000e 0x1192070c2d7009a 0xa1c0db832d0092) (w 0x126018815907ae 0x16d41bc801303f5 0x4e2b48305025a 0x15a4009805d00cd))) (q (q (w 0xc3c10282d680cf 0xb8c22d85450be6 0x139426a805d02a2 0xc1403380ef885e) (w 0xf4a033c2fd0602 0x8d411f823100fa 0x3f413e833481fb 0x3f624881dd05ce)) (q (w 0x13842db81e30afd 0x71c17384b501fa 0x139c1c981fd053e 0x142c287806f08fa) (w 0xbdc0ac819100ce 0x19e0888113021e 0x9e4316858f04dd 0x3f604e825907be)))) (q (q (q (w 0x50c06e800900b5 0x163c16e405b82a2 0x9e42f780950632 0x5440a080fd00b6) (w 0x6e4336405b80ba 0xe2a06ec1bd001e 0x1c414d80850136 0x4c02e805b01ba)) (q (w 0xfc2009c3010ad2 0x5442f985ef001a 0x132c21784e509aa 0xc0418281910026) (w 0x444089810f05fa 0x1240ac83db00ce 0xcc1b183d70062 0xdc09483be8027))) (q (q (w 0x8c403c809f0b52 0x124425a80e703ba 0x104270405b80ba 0x12d41c9823700b6) (w 0x144429a850b00de 0x44417b83450026 0xc402483db00ce 0x4e019836307ae)) (q (w 0x16e182842900bd 0x25410283e105ad 0x3f417185f30a8a 0x5442b1817702a2) (w 0x5640c8836300b6 0x77414480e080b7 0xb8c2d7842d01ce 0x4b42da8423083e))))) (q (q (q (q (w 0xc141a2834902b2 0x96402b826e80bf 0xa742b185dc80af 0x11ec0a8814301b6) (w 0x9ec0f981cd00ae 0xd8c04e848f07be 0xb5a02bc05d02b2 0x1514028820504da)) (q (w 0x15c17185f308b6 0x17c02e81510286 0xc04182805b01de 0x3ec07e405185fa) (w 0x5e202bc151013a 0x15c2f98563019a 0x57202bc15102b2 0x33c26d805b82e6))) (q (q (w 0x16e02d84ec80bf 0xc4c112826d08f1 0x18dc1f14067862a 0xa4204806507e2) (w 0x9d4186807500e6 0x17cc03382d504de 0x9ec2f781cd00b6 0x33c090805700be)) (q (w 0x1740a881430282 0xd241b180510c1a 0xa617e8301068a 0xa417b850b0465) (w 0xf5c01883db0026 0x4e12a80490066 0x9fa014c299005d 0xbf4111403184f2)))) (q (q (q (w 0x12617180e08067 0x1892009c0130d11 0xbdc2014051839e 0x16e05d81b080af) (w 0x17e17f82fb0855 0x17e02f82c30861 0xcac26f40658a2a 0x192033c2c10896)) (q (w 0xcf42d040718296 0x39c128848d00e7 0xd7c22484b106be 0x16e0c0805a80eb) (w 0x139426a84dd00ea 0x1d61af85970046 0x9441ad80730921 0x16c1ad8579096a))) (q (q (w 0x1d426c84e109d6 0xf5c2cb801306b6 0x16c220407380e2 0x9442d0848480b7) (w 0x12ec02d84a701ce 0xcf403984bd0982 0xf5c2cb801300e2 0x165c033834e80b7)) (q (w 0x4d4226407180be 0xd6c12a407389d6 0x1c421984d900e6 0x16c0a3815306fe) (w 0x185a02dc3d70026 0xc8c27140718c72 0x17d427640738636 0x1cc032407589be)))))))) (q (q (q (q (q (q (q (w 0xf5c2cb807500b6 0x1c2032c05b00be 0x1c6068825104ce 0x10d426d84ed09c6) (w 0x54c02f859706aa 0x1c425d40738256 0x1cc25e84250982 0x16c032812b02a6)) (q (w 0xf5c2cb801300be 0x17e033851480b7 0x17e02f85b507b5 0x17e02f837f0025) (w 0x10b427182ff0ab9 0x165c02f85fd0b2e 0xbfc210405f87ae 0x12ca02fc05f0b6a))) (q (q (w 0x17c218858d0b22 0x138202fc3d70b2e 0x19627184dd0046 0x19e022815304d1) (w 0xf3c28285cf0891 0x1f411c823080e3 0x1c4011844d07a6 0x4c1ad835f00ce)) (q (w 0x4ac2ab805080cf 0xd541af826508fe 0x1234011849080a3 0x4c028806703ba) (w 0x16c12c835b06be 0xd7c1ad835500ca 0x12c2032c01300be 0xd7c02884b50046)))) (q (q (q (w 0x16c02f806506b6 0x12fa032c01304b2 0x131409583530062 0x19603282548063) (w 0x19402f837f00a1 0x146009825900b6 0x144238837f0061 0x96402d805f00ca)) (q (w 0x4410140318026 0x88423c40518746 0x54c2a282e3044a 0xf5c2cb801300da) (w 0x9a202dc4650062 0x1241ac405f8046 0x16c1ad822100be 0x4c1bf80310026))) (q (q (w 0x14611080508093 0x82a02dc1530ac6 0x16c1eb85970a22 0xf9202fc0130062) (w 0x12402f806586aa 0xd7c1aa84e880bf 0x97c0ff85ea80cf 0x474038c1c10386)) (q (w 0xb60bf81b3005a 0xfe411e868f0029 0x2a40088007001a 0xf9430a811d0292) (w 0x4c01681530ac6 0xb61d18398802b 0x1c41d140738ad2 0x1cc08e822105e2))))) (q (q (q (q (w 0xf941aa801480e7 0x4c05d801300e6 0x5602f80490062 0x165c0e5805b00d9) (w 0xc41eb801300ce 0x5612a8049002a 0x39c0ad81210c55 0x5bc23282cf07ba)) (q (w 0xd3a018c14d0362 0x2ec018404980de 0xc6009801507ae 0x83a02dc0c100ed) (w 0x2ec2ff405f80e2 0x1c42804067829a 0x53402d805d06fe 0xc4009801500b7))) (q (q (w 0xe8c01a837480db 0x6c400b814102c2 0x16405d805d00ce 0x1b400bc14d017e) (w 0x5600980150062 0x7c018c51b07ad 0x83a02cc0bb006b 0x19e01280190886)) (q (w 0x164033801700b6 0xba009c013002a 0x56020822104c2 0x10200bc1750a49) (w 0x4e00980598ace 0x1a0202dc31f0955 0x132c05540678022 0x1be194866280db)))) (q (q (q (w 0x122033c4ab00cd 0x8c02080510ada 0x7cc11a806d0a66 0xf6c10f824d0492) (w 0x3dc009816300ce 0xdfc1ee404187f2 0xa1c02040498032 0xe240b840418092)) (q (w 0x19c12383dc8093 0xa1c0a7826907b6 0x1d6041853e80e7 0x522039c18500e6) (w 0x184403bc163014a 0x3dc009807300fb 0x184410740738082 0xf72022c073008a))) (q (q (w 0x6403e818500ea 0x3dc0098041008a 0x47403640418d12 0x1ce15083a4808b) (w 0x5fc022801500bd 0xae405b81b1036a 0x19c2d683e4808b 0xa0407b80130672)) (q (w 0x19e10f83ae80bf 0xfe4036850b0805 0x14ba022c045041e 0x5c022805f0142) (w 0x154a022c0f70502 0x165c0388351005a 0x47400a83e504d2 0x15c036407581ee)))))) (q (q (q (q (q (w 0x15e1ed83f904d2 0x5c05081b300ea 0x1f61a884cc80eb 0xf94134802d0b2e) (w 0x15c2b480f7002a 0xa040228075034a 0x1f200ac05f002e 0xfe413480f1056e)) (q (w 0xf2200bc3e50442 0xb603b8163014a 0xa0400b404582fe 0x77c0384015802a) (w 0xe8c11081c304c2 0x25c05e8141023e 0x14c200bc1b1035e 0x7141c4802b006e))) (q (q (w 0xe8c04f81c10386 0x17540b58139024a 0x33401680ad0106 0x11400b80a102c6) (w 0x3dc009805f07ba 0x10434480150032 0x5e33783a2802b 0x1272015c1850485)) (q (w 0x87c21e402d873a 0x8f41d24037873e 0x560cc80148083 0x1072022c05d057d) (w 0xcac33a40578652 0x1c619581e880bf 0x17a019c3230065 0x18c1d3405f8032)))) (q (q (q (w 0x130403984c480eb 0x30c14640738986 0x334003800d0022 0x4609280c6800f) (w 0x1de17082510545 0x59a03ec2af0911 0xe8c042c13f01fe 0x26e030861a812b)) (q (w 0x2a621b80af073d 0x5ac0b481250189 0x3ac092816c8157 0x21c04483be815b) (w 0x2ae32180aa817f 0x122a03ec07d09a5 0x1f603e82ad0566 0xf12060c3090219))) (q (q (w 0x12c2066c3a90146 0x9a2068c48303e6 0x1a3a06dc25506b6 0x3a406240dd8162) (w 0x39e19485e481c3 0x3be0ee823b0b9d 0x1a3a078c23b01cd 0x22432640fb846e)) (q (w 0x80410f821481fb 0x446100821881ff 0x50406981250185 0x35c00540c38286) (w 0x44e069800a81af 0x171a08fc2350459 0x2540d740b98172 0x4a606b810c812b))))) (q (q (q (q (w 0x32e0bd817d0195 0x156a096c03d0181 0x3a403a401b8036 0xfa407f83ec80eb) (w 0x49c02983ef05fa 0x3fe00e8045024a 0x3fa088c1c90221 0x64434440ff80c6)) (q (w 0xe842058641026b 0x3fe00680fe8293 0x71412f822b062d 0x4e407f81c104c6) (w 0x42c25f40ff80ba 0x39c1f9410b85d6 0x60430e40e78402 0x4ac00a825482a7))) (q (q (w 0xa9c2c4415582a6 0x1240e881f9098e 0x1b412e84cf0972 0x5541eb8095022e) (w 0x6bc08781530256 0x95400a83d6812b 0x4ac0d780950232 0x54039409582a6)) (q (w 0x54c095812700e7 0x48c1eb817f02de 0x131c03b82ce8247 0x5c0e881e505e6) (w 0xe8c1f284cd0442 0xf5a03bc1270242 0x5fc091807700e6 0x49c04a816f02be)))) (q (q (q (w 0xa3a039c1530256 0x256264807781d6 0x6240b182f30ae5 0x534266825504d2) (w 0x49c0958073028e 0x53c00b407382a6 0x5200bc073060e 0x1041e4407386b6)) (q (w 0x169c266816f02fe 0x98427a84d104ba 0x6ba020c4cf04c6 0x542068041010a) (w 0x83c26784b906b6 0x15a2020c281002e 0x10c27e40858232 0x147c26380850996))) (q (q (w 0x6241c783d705e6 0x13d41ad8015099a 0x133c25c83ad0b4e 0x974131825f04c2) (w 0x1040a681470502 0xc240d28166802b 0x1cc1eb40438ba6 0x10c039c25504d2)) (q (w 0x5c1408041002a 0xcdc02882da802b 0x69410740178a86 0x5c0c286110ba6) (w 0x1242838162802f 0x46408b814d00da 0x5c13085d3041e 0x15d41ee401784d2))))))) (q (q (q (q (q (q (w 0x85c17a82a707ca 0xa14110806d03a2 0xf5c00b826907ae 0xa0412a80f7002a) (w 0xca00ac28100e6 0xdc12440178402 0x23c06b8502806f 0x105431840418122)) (q (w 0x44c281404381fe 0x17e090805e8093 0xc22039c0ff0285 0x216093858b0a8e) (w 0x31406481bb0b29 0x1ce039813e811f 0xfe203ac0750b15 0x37c1fc40c5820e))) (q (q (w 0x2a6054844081af 0x95c16981210a75 0x15a06fc2cd049e 0xc141c140f781ca) (w 0x92410f838281ff 0x8f41aa80bb06e2 0x17a2083c0a1070e 0xd5400f80ff063a)) (q (w 0x541bc8387020e 0x3fc077837a81ff 0x3fe28c864a81df 0x41e12f83a30289) (w 0x1654101804b0109 0x1a3c1b9404b824e 0x18403183b48227 0x19e03384ba822f)))) (q (q (q (w 0x10c4091c42900a1 0x104a095c689031e 0x50e09a822f0096 0x35414683090035) (w 0x50c00dc51f04be 0x41a095c12b0442 0x9cc138828d0042 0x8042ef84108043)) (q (w 0x41e1db823b080e 0x3f41b580870ba1 0x36409b81070287 0x4ac00d822f0042) (w 0x861fc8135065e 0x3f2081c5f90205 0x103406c81030746 0x9cc2df828c8207))) (q (q (w 0x5340818106829b 0x6c11783f90042 0x502010c1350256 0x4dc0a141038c5e) (w 0x1994117813501b2 0x93c1a5831f0206 0x84203820104b2 0x4ac09a832f059a)) (q (w 0xe6c02180fc81b3 0x364029805d0bf2 0x96409a822f080e 0x10e09582cd0042) (w 0xc7c1ed820101bd 0x96407685ed0696 0x8402180d5059a 0x25c09440218256))))) (q (q (q (q (w 0xf6a021c0eb0132 0x10c21681dd0c6a 0x7c27c812f0476 0xc7c095802105da) (w 0x86344818f07f2 0x2d42a880fb0525 0xbb404cc01f0142 0x36601083f90686)) (q (w 0x31a07ec2590035 0x2b40768503007a 0x1d42c340ad8c96 0x157c04180ad01fa) (w 0xf407a407581aa 0x3dc2ad40ad8192 0x6c12780ad0076 0xfe422380fd030e))) (q (q (w 0x6a056c01901aa 0x17b406f40c784a6 0x31c225801b0402 0x1d41ed80ad01da) (w 0x6e1a5801901aa 0xd0c20581490b79 0x4d41cd8689015b 0x8418f801b0026)) (q (w 0x1d4220401b81b2 0x36400d82370816 0x4b200dc0190042 0x20403f845101a6) (w 0x302010c0190886 0x1d6221845101a6 0x2d422080fb06f5 0x1d4030809f0142)))) (q (q (q (w 0x8400c83f90686 0xd0c11b80dc80eb 0xe41bd844107f2 0x1a24286801900ea) (w 0x28405980368073 0x174054803680eb 0x110411b8075013e 0x143401080390076)) (q (w 0x8634483430032 0x5b4086813d0015 0xde074803b0006 0x8dc2e240398106) (w 0x18c022801d07da 0xfe203ac34300c2 0x75c0ab407f81ce 0xf409880250182))) (q (q (w 0x16002800901a6 0x186c040c3b302d9 0x8dc03f409f824a 0x27c29083ef07da) (w 0x21412b8109000a 0x6c344803900ea 0x26201cc0210106 0xe401083f90686)) (q (w 0xe607883f88043 0x1d60a280d30355 0xfcc1f782010071 0x17b400e81090096) (w 0x2aa01cc06300c2 0x18c00780890316 0x3c01c8116801f 0xfca007c021065e)))))) (q (q (q (q (w 0xda429083ef002e 0x174400bc121024a 0xe604282570212 0x161c084801700e9) (w 0xe404381ab0192 0x3c19780210036 0x22401b400f800a 0x48a007c00f002f)) (q (w 0x180201cc689031e 0x1a240c784310b36 0x42421683f903ba 0x63c00d803904ae) (w 0x3c097823b0d12 0x2c086401b8042 0x6c001803b01d2 0x3e007801f012e))) (q (q (w 0x3c00dc01907b9 0x3c11b840a801f 0x3c009839b015a 0xdda007c689026a) (w 0x2f42c082a10d1e 0xd0c01a80a1016e 0x3c00a83f9065e 0xd0c05285928027)) (q (w 0xd6021801e8043 0xe7c01280bb0a5d 0x3c19780190042 0x174a01cc08b046e) (w 0x1040b540438352 0x7c07585670086 0x4c00780150072 0x2ec01083ae8073)))) (q (q (w 0x6401c8445003e 0xf6c11b800f002a 0x2dc01a83ca8043 0x3c00d8015003e) (w 0x3fa010c0210026 0x42412b8091037a 0x159c0fb803b007a 0x84132801b003e)) (w 0x86009800f002a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14351864145614343323654),(2,7084373979252806180927),(3,15504015586),(5,56523739179593322934091839),(6,1867915),(7,105561505620031),(8,7158178974346951868550),(9,95665900970047),(10,1581239),(11,842273747377414207),(12,516155),(13,1523775),(14,100615448510550),(15,102816552321087),(16,1058414638419107903),(17,139104932995265),(18,12416393279),(20,9335137998015013798062),(21,9335047913376606331069),(22,128653061865561),(23,1062978719843827886),(24,102266796621887),(25,4243233078744013488178),(27,6899906538516784439359),(33,1026926830597562529),(34,100615448510488),(35,116009685147786),(36,71031291808897980530016319),(37,133605830910135),(38,116010960470195),(39,12886392895),(40,1990884),(43,481939042305957930),(44,235),(45,15368953979),(47,806203161198420015),(50,16912490593),(51,1035911484024758359),(53,26597548735744645909323783),(54,1966192),(55,481935743771074586),(56,576525630670594095),(57,1121499123901980838),(58,475425499119963077404219588671),(59,1062978719843836079),(62,15705358447),(64,463043378348817685419123589183),(66,133603213631642),(71,73449143448125039587704966),(74,8707894651362940936298),(77,102816619479187),(78,16242229367),(83,4722659249833994739744),(92,127558852821192),(95,1116995522328051832),(97,58639802162356030840946826),(98,4464575984432314523670),(101,117270416639030957860732957),(102,702645110793838625),(104,131947905630289),(107,481935193411149850),(109,2031745),(112,7158178969948368552070),(119,477888381105830866381948821520),(121,4612122903329330561041),(123,770174366729855055),(124,136351656190009),(128,4612194985665601798224),(132,1058470169796796554),(133,16107307089),(136,35667554893689309088047126),(137,386280818309348155035153072156),(143,995362593965752394),(152,7158165463547801387146),(154,12885418031),(164,864786796168028223),(165,16242262139),(177,1245208),(195,133602945056915),(202,4501523517975896342554),(211,292188609947429303471884066854),(233,102816686727315),(236,1058470170803527855),(239,129758144512204),(243,74959009283906837427200087),(245,3948067152569081397327),(251,15302254734),(265,517963990832963654),(267,1884262),(272,227),(298,96),(299,16242229475),(315,4169401060403976577041),(336,16912711773),(344,1572993),(403,576525631207882811),(434,477900472245689502478828929116),(435,508960090381475872),(436,1035908187906162790),(439,1490998),(447,16980123835),(459,563012083009585200),(465,1867955),(472,12483739711),(491,1425454),(493,86),(496,15705358563),(497,80273610948686),(498,2064508),(500,80273610948698),(505,1053922586415644778),(507,563003285842886688),(508,78),(510,12886327359),(514,8929260055253136105518),(572,134156727894228),(614,1982578),(632,125356943564954),(655,1044962122311065775),(656,80273610948694),(665,16980418780),(669,1040432131183337622),(673,16980418748),(675,16309330098),(677,15369650290),(678,102814740168794),(685,1040432130981970062),(689,16711983288),(691,1925349),(692,16175112368),(706,9298280542513307254996),(707,1094477526070509718),(714,1094498968359362743),(716,4612217503663067455550),(723,1099011914909311159),(732,4722929497701635285054),(745,15302262959),(758,124806851911818),(772,1139536614034866332),(775,1094477526137757862),(781,842273746773524627),(792,517963990832963606),(805,1058448728716075162),(809,3579078226248483471389),(812,1058449279075868826),(814,1085463728604979342),(819,873796744135131270),(823,15369437304),(836,1572928),(839,4722803382616336891921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2071452,get4 s2071452 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2071452 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x159c04880430cb1 0x5400f856703ee 0x3c00c80210882 0x541d840218026) (w 0x12f201cc00f006b 0xae40858021072e 0x5401c801f017a 0x43c1b38041801e)) (q (w 0xfe405b82a10142 0xcbc00a8039003e 0x9c034407f801e 0x234065800100aa) (w 0x8b4199803f00f6 0x11bc020811500de 0xe1c1e3842507d6 0xb40ee829706ce))) (q (q (w 0xfe41a1831f04b6 0x2ec05e80a10042 0xe400f80b70542 0x9e007832f002a) (w 0xae4085834d0201 0x5401c801f017a 0x9dc1c64069801e 0x1a4045c3cd097a)) (q (w 0xa8405e802100d3 0x5401c801f016e 0xd92048c00f065e 0x9c0168147052e) (w 0x841a1831f0122 0x7c05b82a10176 0x3c19780150072 0x92c1d5402780fe)))) (q (q (q (w 0xa8405d80a10686 0x2f415c810b016e 0xcbc00a8039003e 0x154035407f801e) (w 0x1ec04680cb0002 0x8b419980e3007e 0xfac237804100de 0xd9c1c383c7084a)) (q (w 0xd0c18f81dd052e 0xa8405e80a107f2 0x5401c801f016e 0x1fc013800f065e) (w 0xa84010808b04b6 0xe400f80bd016e 0x1a4007832f002a 0x2dc15080bd0042))) (q (q (w 0xcbc00a8039003e 0x3bc1c64001801e 0x7c05e802107f2 0x1a3c00780150072) (w 0xa8405083f90686 0x5401c801f016e 0xd0c089800f065e 0xa8405e80a107f2)) (q (w 0x5401c801f016e 0x174a010c00f065e 0x8425f84b90232 0x600780130002) (w 0x762001c0030009 0x952002c1bd0372 0x8c06d400f80ca 0x952007c2b1001e))))) (q (q (q (q (w 0x3e007806d06be 0x3c2dc4013869e 0x8e00783268043 0x672013c00f0345) (w 0x3c1264039801e 0x10609384cc807f 0x161202ac2cd04ad 0x16542664065859a)) (q (w 0x1ae2c384cc80d3 0x1332036c4790999 0x183c266406f8b4e 0x1c6007807080f7) (w 0x29a03fc2cd0809 0xb3404e400f801e 0x14602884cc8117 0x1332046c08f0999))) (q (q (w 0xb340a54085810a 0x2462a384cc811f 0x1332025c04b0999 0x63c3444097830e) (w 0x108c00084348133 0x27e0578162813b 0x2860e0825f0171 0x28204ec1970139)) (q (w 0x5942ad40a18442 0x88400340a58a76 0x7741f140078142 0x21c2a6819507e6) (w 0x1322050c08f00f2 0x97424381df03d6 0x29e25582610386 0x2a61f280010955)))) (q (q (q (w 0x774268811f0a65 0x132425580010402 0x110c037807707b6 0xd1c1fc804f07fa) (w 0x984131825d0032 0x132403b83d68003 0x98412e82ad056a 0x51c2b180f88033)) (q (w 0x16e02d83e4809f 0x46c1c480b1004d 0x12e40008689021e 0x1a24099804f0ad2) (w 0xbec00c8020804f 0x9c214851f042e 0xf94000825f04ba 0x401040198956))) (q (q (w 0x121a010c4ab07ca 0xfda013c3d7056e 0x1940a8821b013e 0xbcc21484cf0cde) (w 0x714013802105fe 0xf9425c868904be 0x97403680190956 0x152a00cc1c504c6)) (q (w 0xe22010c091009a 0x15a4087811b01e6 0x110c1f284b90d12 0x13e013804d8032) (w 0x133c17985990955 0x1961f284b90002 0x1942b181470071 0xf9434481730002)))))) (q (q (q (q (q (w 0x5cc02f80908003 0x132400083d70d12 0x9742b4810f005e 0xf9400c844304c2) (w 0xf5a000c04f009a 0x2bc007401980e2 0x133c3378151075a 0x6417f82f30852)) (q (w 0xa42648569021e 0x12e4344825d07ae 0x7fa007c1590002 0x3c16285690236) (w 0x98412f81c30382 0x3c0b78542801f 0x98c12e806d0002 0x60c304400f838a))) (q (q (w 0x70c00784430a86 0x29a000c001038a 0x1c10b848703e6 0x126400084cb0972) (w 0x10a418284988003 0x150c0158532801f 0x6600081c50386 0xa9404a402980b6)) (q (w 0x9e130825d004e 0x132c01380290025 0x6600c80a8804f 0x3e0008015001d) (w 0x660078019004d 0x8424382a90045 0x132c00780190886 0x7fa007c001002a)))) (q (q (q (w 0x7041628569023a 0x3c130825f0386 0x3600680018002 0x142007c0010745) (w 0x427840198002 0x600080428043 0x7c00080930041 0xf5a000c015006a)) (q (w 0xdfc00a8001013a 0x600a80010062 0xff200ac20101ad 0x804236401f8002) (w 0x48402083f30066 0x242358475000a 0x1c00b80c30282 0x1600d801f03a6))) (q (q (w 0xda41f981a700d1 0xd341a58047003a 0x33c03181d307f2 0x6c00f864b07c2) (w 0x340038005027a 0x80406b84768013 0x74098810900d2 0x2242a685ed008e)) (q (w 0x7c0e9800900f2 0x2600280630036 0x7402280c506d1 0x74c0038089017e) (w 0x1cc002806300a6 0x11b2006c0090036 0x199c00e81e70c62 0x174031805303a6))))) (q (q (q (q (w 0x6c03d8073000a 0x3401b8009027e 0x12a002c01f0036 0x18c2f6854d0222) (w 0x2241fc834b00a6 0x22405040098036 0x94016400d8036 0x1e400a8213000a)) (q (w 0x99402a81090392 0x561fc801b0112 0x941d4821f094d 0xfc2534021800a) (w 0x34432e83848047 0x8c25383f903ea 0x33401080d3007a 0x154084800d002a))) (q (q (w 0x22400280250d12 0x994000801b0106 0x340208074801b 0x7c00d80010012) (w 0x4d4003840e8013 0x12ea006c0090002 0x12b41e580a30ca6 0x18c01e80a5075e)) (q (w 0x20c00280250d12 0xda200ac0010036 0x6c0438089000e 0x5405280668043) (w 0x340108063007a 0x2400280250036 0xfe407b810c8013 0x1ac24e849b04a2)))) (q (q (q (w 0xf40698049014a 0x101c290801d092a 0x4d404480870012 0xa004c0010036) (w 0x186c29040038002 0x6c00b800b001b 0x409a84070006 0x4e4070816c8017)) (q (w 0x2400d800b00c2 0x4d4203800308d6 0x32005c001000a 0x2c01d801d0006) (w 0x400d8135080e 0x44004816c801b 0x6c235800b0076 0x409a84070006))) (q (q (w 0x44082800c8023 0x409a84070016 0xc04b808c8017 0xfa2006c01b01d2) (w 0xfcc1b4825100ae 0x1c04d80e507f2 0x6c07580e90006 0x1fc042400d801a)) (q (w 0x4d400580090036 0x400381490002 0x2e0068005004a 0x6c005800f02d9) (w 0xc040400b8012 0x14005813b026e 0xdbc00f80090036 0x1f400980010132))))))) (w 0x16404780070116 0x32 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h79 h84 h86 h90 h95 h109 h111 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u140 := (R Z3436 u212 212)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2071452 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2076,Z4019,(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z646 79),(R Z2696 u84 84),(R (R Z4103 u103 103) u107 107),(R u79 Z646 79)⟩,⟨Z1158,(R u63 Z3035 63),Z1158,Z1158⟩,⟨Z1530,(R Z3906 u103 103),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z129 65),Z2233,(R Z4039 u107 107),(R u65 Z129 65)⟩,⟨Z777,(R Z2804 u86 86),(R Z4121 u107 107),Z777⟩,⟨Z1235,(R u63 Z3128 63),Z1235,Z1235⟩,⟨(R Z1630 u160 160),Z3925,(R Z1630 u160 160),(R Z1630 u160 160)⟩⟩,⟨⟨(R u65 Z434 65),Z2375,(R Z4056 u112 112),(R u65 Z434 65)⟩,⟨Z820,Z2897,(R Z4138 u112 112),Z820⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3234 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1737 98),(R Z3949 u103 103),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u79 Z550 79),(R u98 (R u82 Z2586 82) 98),Z4075,(R u79 Z550 79)⟩,⟨(R u18 Z972 18),Z2966,Z4160,(R u18 Z972 18)⟩,⟨Z1479,(R u63 Z3273 63),Z1479,Z1479⟩,⟨(R u98 Z1932 98),Z3992,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z2151 98),(R Z4024 u109 109),(R u65 Z27 65)⟩,⟨(R u79 Z658 79),(R Z2726 u181 181),(R Z4108 u103 103),(R u79 Z658 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3094 u188 188),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1551 u86 86) u90 90),Z3911,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z2270 u107 107) u112 112),Z4043,(R (R Z190 u66 66) u84 84)⟩,⟨Z792,(R u63 Z2814 63),(R Z4125 u109 109),Z792⟩,⟨Z1277,(R u63 Z3138 63),Z1277,Z1277⟩,⟨Z1646,(R Z3930 u109 109),Z1646,Z1646⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2458 u47 47) u176 176),Z4061,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2909 u119 119) u128 128),Z4144,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1401,(R u63 Z3241 63),Z1401,Z1401⟩,⟨Z1763,Z3954,Z1763,Z1763⟩⟩,⟨⟨(R Z586 u140 140),(R Z2619 u179 179),(R Z4080 u103 103),(R Z586 u140 140)⟩,⟨Z1063,Z3003,Z4164,Z1063⟩,⟨(R (R Z1496 u95 95) u125 125),Z3488,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z1943 98),(R Z3998 u109 109),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z2163 98),Z4029,(R u65 Z31 65)⟩,⟨(R u79 Z752 79),(R (R Z2750 u119 119) u125 125),(R Z4112 u103 103),(R u79 Z752 79)⟩,⟨Z1190,(R (R Z3118 u123 123) u128 128),Z1190,Z1190⟩,⟨(R u63 Z1562 63),Z3915,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z300,(R (R Z2300 u47 47) u173 173),Z4047,Z300⟩,⟨Z797,(R u63 Z2821 63),(R Z4129 u109 109),Z797⟩,⟨(R Z1286 u90 90),(R Z3200 u190 190),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3935,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z2499,Z4066,(R (R Z510 u66 66) u90 90)⟩,⟨Z935,(R Z2935 u185 185),Z4152,Z935⟩,⟨Z1430,(R u63 Z3265 63),Z1430,Z1430⟩,⟨(R u98 Z1828 98),Z3958,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z612,(R (R Z2642 u119 119) u123 123),(R Z4086 u112 112),Z612⟩,⟨(R Z1070 u86 86),(R Z3017 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1503,Z3895,Z1503,Z1503⟩,⟨Z2011,Z4006,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2196 u47 47) u171 171),Z4034,(R u65 Z125 65)⟩,⟨(R u111 (R u79 Z759 79) 111),Z2781,(R Z4117 u107 107),(R u111 (R u79 Z759 79) 111)⟩,⟨Z1217,(R (R Z3122 u123 123) u128 128),Z1217,Z1217⟩,⟨Z1606,Z3921,Z1606,Z1606⟩⟩,⟨⟨(R u79 Z334 79),Z2333,Z4052,(R u79 Z334 79)⟩,⟨(R u79 Z808 79),Z2859,(R Z4134 u112 112),(R u79 Z808 79)⟩,⟨Z1370,(R (R Z3226 u125 125) u128 128),Z1370,Z1370⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3944,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z541,Z2539,(R Z4070 u112 112),Z541⟩,⟨Z963,(R (R Z2960 u123 123) u125 125),Z4156,Z963⟩,⟨Z1447,(R u63 Z3269 63),Z1447,Z1447⟩,⟨(R u98 Z1840 98),Z3983,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z618,Z2678,Z4096,Z618⟩,⟨(R Z1153 u151 151),(R u63 Z3025 63),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1516,Z3901,Z1516,Z1516⟩,⟨Z2031,Z4014,Z2031,Z2031⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2112 u107 107) u109 109),Z4021,(R u65 Z24 65)⟩,⟨(R u79 Z647 79),(R Z2699 u84 84),(R (R Z4104 u103 103) u109 109),(R u79 Z647 79)⟩,⟨Z1161,(R u63 Z3036 63),Z1161,Z1161⟩,⟨Z1536,(R Z3907 u107 107),Z1536,Z1536⟩⟩,⟨⟨(R u65 Z130 65),Z2242,(R Z4040 u109 109),(R u65 Z130 65)⟩,⟨Z789,(R Z2805 u86 86),(R Z4122 u107 107),Z789⟩,⟨Z1248,(R u63 Z3135 63),Z1248,Z1248⟩,⟨(R Z1631 u160 160),Z3927,(R Z1631 u160 160),(R Z1631 u160 160)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2377 u109 109) u112 112),Z4058,(R u65 Z440 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2898,(R Z4139 u112 112),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3236 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1740 98),(R Z3950 u107 107),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R u79 Z555 79),(R u98 (R u82 Z2587 82) 98),Z4076,(R u79 Z555 79)⟩,⟨(R u18 Z983 18),Z2992,Z4161,(R u18 Z983 18)⟩,⟨Z1481,(R u63 Z3274 63),Z1481,Z1481⟩,⟨(R u98 Z1936 98),(R Z3994 u103 103),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z2157 98),(R Z4025 u112 112),(R u65 Z28 65)⟩,⟨Z671,Z2733,(R Z4109 u103 103),Z671⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3096 u188 188),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1552 u86 86) u90 90),Z3912,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2271 u107 107) u112 112),Z4044,(R u65 Z232 65)⟩,⟨Z793,(R u63 Z2815 63),(R Z4126 u109 109),Z793⟩,⟨Z1280,(R u63 Z3139 63),Z1280,Z1280⟩,⟨Z1649,(R Z3931 u112 112),Z1649,Z1649⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2459 u47 47) u176 176),Z4062,(R u65 Z450 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2910 u119 119) u128 128),Z4146,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1418,(R u63 Z3243 63),Z1418,Z1418⟩,⟨(R (R Z1793 u103 103) u107 107),Z3955,(R (R Z1793 u103 103) u107 107),(R (R Z1793 u103 103) u107 107)⟩⟩,⟨⟨(R Z587 u140 140),(R Z2620 u179 179),(R Z4082 u107 107),(R Z587 u140 140)⟩,⟨Z1064,(R Z3013 u90 90),Z4165,Z1064⟩,⟨(R (R Z1497 u95 95) u125 125),Z3489,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z1979 u47 47) u167 167),(R Z3999 u112 112),(R (R Z1979 u47 47) u167 167),(R (R Z1979 u47 47) u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2191 u47 47) u171 171),Z4031,(R u65 Z32 65)⟩,⟨(R u111 (R u79 Z754 79) 111),(R (R Z2752 u119 119) u125 125),(R Z4113 u103 103),(R u111 (R u79 Z754 79) 111)⟩,⟨Z1191,(R (R Z3119 u123 123) u128 128),Z1191,Z1191⟩,⟨(R u63 Z1566 63),Z3916,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z310,(R (R Z2302 u47 47) u173 173),Z4048,Z310⟩,⟨(R u79 Z804 79),(R u63 Z2823 63),(R Z4130 u109 109),(R u79 Z804 79)⟩,⟨Z1341,(R Z3201 u190 190),Z1341,Z1341⟩,⟨(R (R Z1656 u95 95) u128 128),Z3938,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z512,Z2525,(R Z4067 u103 103),Z512⟩,⟨Z960,(R Z2938 u185 185),Z4153,Z960⟩,⟨Z1439,(R u63 Z3266 63),Z1439,Z1439⟩,⟨(R u98 Z1836 98),Z3959,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z614,(R (R Z2646 u119 119) u123 123),Z4090,Z614⟩,⟨(R Z1072 u86 86),(R u63 Z3019 63),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1504,Z3896,Z1504,Z1504⟩,⟨Z2019,Z4008,Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2223,Z4035,(R u65 Z126 65)⟩,⟨(R u111 (R u79 Z763 79) 111),Z2782,(R Z4118 u107 107),(R u111 (R u79 Z763 79) 111)⟩,⟨Z1218,(R u63 Z3125 63),Z1218,Z1218⟩,⟨Z1620,Z3922,Z1620,Z1620⟩⟩,⟨⟨(R u79 Z340 79),Z2339,(R Z4053 u103 103),(R u79 Z340 79)⟩,⟨(R u79 Z809 79),(R Z2880 u184 184),(R Z4135 u112 112),(R u79 Z809 79)⟩,⟨Z1375,(R (R Z3227 u125 125) u128 128),Z1375,Z1375⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3945,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u79 Z543 79),(R u34 (R u18 Z2557 18) 34),Z4072,(R u79 Z543 79)⟩,⟨(R Z964 u84 84),(R (R Z2961 u123 123) u125 125),Z4157,(R Z964 u84 84)⟩,⟨(R Z1469 u157 157),(R u63 Z3270 63),(R Z1469 u157 157),(R Z1469 u157 157)⟩,⟨(R u98 Z1841 98),Z3984,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨Z627,Z2679,Z4098,Z627⟩,⟨(R Z1154 u151 151),(R u63 Z3029 63),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1519,Z3902,Z1519,Z1519⟩,⟨Z2053,Z4016,Z2053,Z2053⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z2145 98),(R Z4022 u103 103),(R u65 Z25 65)⟩,⟨Z652,(R Z2722 u181 181),(R (R Z4105 u103 103) u112 112),Z652⟩,⟨Z1167,(R u63 Z3037 63),Z1167,Z1167⟩,⟨Z1542,(R Z3908 u109 109),Z1542,Z1542⟩⟩,⟨⟨Z139,Z2265,(R Z4041 u112 112),Z139⟩,⟨Z790,(R u63 Z2808 63),(R Z4123 u107 107),Z790⟩,⟨Z1273,(R u63 Z3136 63),Z1273,Z1273⟩,⟨Z1643,(R Z3928 u103 103),Z1643,Z1643⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2456 u47 47) u176 176),Z4059,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2906 u119 119) u128 128),(R Z4140 u112 112),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3237 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1742 98),(R Z3951 u109 109),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R Z562 u107 107),Z2594,Z4077,(R Z562 u107 107)⟩,⟨Z1023,Z2994,Z4162,Z1023⟩,⟨Z1490,Z3317,Z1490,Z1490⟩,⟨(R u98 Z1937 98),(R Z3996 u107 107),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z2158 98),Z4027,(R u65 Z29 65)⟩,⟨Z677,(R (R Z2747 u119 119) u125 125),(R Z4110 u103 103),Z677⟩,⟨(R (R Z1181 u95 95) u119 119),Z3111,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u63 Z1557 63),Z3913,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2297 u47 47) u173 173),Z4045,(R u65 Z237 65)⟩,⟨Z795,(R u63 Z2817 63),(R Z4127 u109 109),Z795⟩,⟨(R Z1282 u90 90),(R u63 Z3140 63),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z1653 u95 95),Z3933,(R Z1653 u95 95),(R Z1653 u95 95)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2460 u47 47) u176 176),Z4063,(R u65 Z452 65)⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z2912,Z4148,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨Z1426,(R u63 Z3245 63),Z1426,Z1426⟩,⟨(R (R Z1794 u103 103) u107 107),Z3956,(R (R Z1794 u103 103) u107 107),(R (R Z1794 u103 103) u107 107)⟩⟩,⟨⟨Z608,Z2624,(R Z4084 u109 109),Z608⟩,⟨Z1065,(R Z3015 u90 90),Z4166,Z1065⟩,⟨(R (R Z1499 u95 95) u125 125),Z3582,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z1982 u47 47) u167 167),(R Z4000 u112 112),(R (R Z1982 u47 47) u167 167),(R (R Z1982 u47 47) u167 167)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z2193 u47 47) u171 171),Z4032,(R (R u65 Z34 65) u66 66)⟩,⟨(R u79 Z755 79),Z2753,(R (R Z4114 u107 107) u109 109),(R u79 Z755 79)⟩,⟨Z1201,(R (R Z3120 u123 123) u128 128),Z1201,Z1201⟩,⟨(R u63 Z1568 63),Z3917,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 Z328 79),Z2329,Z4049,(R u79 Z328 79)⟩,⟨(R u79 Z805 79),(R u63 Z2824 63),(R Z4131 u109 109),(R u79 Z805 79)⟩,⟨(R Z1363 u155 155),(R (R Z3224 u125 125) u128 128),(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3942,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z520,Z2537,(R Z4068 u107 107),Z520⟩,⟨Z961,Z2947,Z4154,Z961⟩,⟨(R (R Z1444 u84 84) u90 90),(R u63 Z3267 63),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u98 Z1837 98),Z3960,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z616,Z2647,Z4092,Z616⟩,⟨(R Z1074 u86 86),(R u63 Z3023 63),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1512,Z3899,Z1512,Z1512⟩,⟨Z2020,Z4010,Z2020,Z2020⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2229,Z4037,(R u65 Z127 65)⟩,⟨(R u111 (R u79 Z765 79) 111),Z2787,(R Z4119 u107 107),(R u111 (R u79 Z765 79) 111)⟩,⟨Z1228,(R u63 Z3126 63),Z1228,Z1228⟩,⟨(R Z1628 u160 160),Z3923,(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩,⟨⟨(R u79 Z343 79),Z2345,(R Z4054 u107 107),(R u79 Z343 79)⟩,⟨(R u79 Z811 79),(R Z2883 u184 184),(R Z4136 u112 112),(R u79 Z811 79)⟩,⟨Z1381,(R u63 Z3232 63),Z1381,Z1381⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3946,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u79 Z544 79),(R u98 (R u82 Z2577 82) 98),Z4073,(R u79 Z544 79)⟩,⟨(R Z966 u84 84),(R (R Z2964 u123 123) u125 125),Z4158,(R Z966 u84 84)⟩,⟨(R Z1470 u157 157),(R u63 Z3271 63),(R Z1470 u157 157),(R Z1470 u157 157)⟩,⟨Z1866,Z3986,Z1866,Z1866⟩⟩,⟨⟨Z628,Z2681,Z4100,Z628⟩,⟨(R Z1155 u151 151),(R u63 Z3030 63),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1520,Z3903,Z1520,Z1520⟩,⟨Z2056,Z4017,Z2056,Z2056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z2148 98),(R Z4023 u107 107),(R u65 Z26 65)⟩,⟨(R u79 Z656 79),(R Z2724 u181 181),(R Z4107 u103 103),(R u79 Z656 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3071,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z3909 u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩⟩,⟨⟨Z146,Z2269,Z4042,Z146⟩,⟨Z791,(R u63 Z2811 63),(R (R Z4124 u109 109) u112 112),Z791⟩,⟨Z1274,(R u63 Z3137 63),Z1274,Z1274⟩,⟨Z1644,(R Z3929 u107 107),Z1644,Z1644⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2457 u47 47) u176 176),Z4060,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2907 u119 119) u128 128),Z4142,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1394,(R u63 Z3240 63),Z1394,Z1394⟩,⟨(R u98 (R Z1745 u66 66) 98),(R Z3952 u112 112),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z565,(R Z2616 u179 179),Z4078,Z565⟩,⟨Z1038,Z2997,Z4163,Z1038⟩,⟨(R (R Z1495 u95 95) u125 125),Z3318,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z1942 98),(R Z3997 u109 109),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z2160 98),Z4028,(R u65 Z30 65)⟩,⟨(R u79 Z751 79),(R (R Z2748 u119 119) u125 125),(R Z4111 u103 103),(R u79 Z751 79)⟩,⟨Z1182,Z3117,Z1182,Z1182⟩,⟨(R u63 Z1560 63),Z3914,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2299 u47 47) u173 173),Z4046,(R u65 Z239 65)⟩,⟨Z796,(R u63 Z2820 63),(R Z4128 u109 109),Z796⟩,⟨(R Z1285 u90 90),Z3177,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3934,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z486,Z2488,Z4064,Z486⟩,⟨Z917,(R Z2934 u185 185),Z4150,Z917⟩,⟨Z1427,(R (R u63 (R Z3247 u47 47) 63) u191 191),Z1427,Z1427⟩,⟨(R u98 Z1827 98),Z3957,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z610,(R (R Z2641 u119 119) u123 123),(R Z4085 u112 112),Z610⟩,⟨Z1069,(R Z3016 u90 90),Z4167,Z1069⟩,⟨Z1500,Z3868,Z1500,Z1500⟩,⟨(R (R Z1983 u47 47) u167 167),Z4004,(R (R Z1983 u47 47) u167 167),(R (R Z1983 u47 47) u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2195 u47 47) u171 171),Z4033,(R u65 Z117 65)⟩,⟨(R u111 (R u79 Z757 79) 111),Z2755,(R (R Z4115 u107 107) u112 112),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1216,(R Z3121 u123 123),Z1216,Z1216⟩,⟨(R u63 Z1571 63),Z3918,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u79 Z331 79),Z2332,Z4050,(R u79 Z331 79)⟩,⟨(R u79 Z806 79),(R u63 Z2826 63),(R Z4132 u109 109),(R u79 Z806 79)⟩,⟨Z1369,(R (R Z3225 u125 125) u128 128),Z1369,Z1369⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3943,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u79 Z539 79),Z2538,(R Z4069 u109 109),(R u79 Z539 79)⟩,⟨Z962,(R (R Z2959 u123 123) u125 125),Z4155,Z962⟩,⟨(R (R Z1446 u84 84) u90 90),(R u63 Z3268 63),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u98 Z1839 98),Z3982,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z617,Z2652,Z4094,Z617⟩,⟨Z1129,(R u63 Z3024 63),Z1129,Z1129⟩,⟨Z1514,Z3900,Z1514,Z1514⟩,⟨Z2021,Z4012,Z2021,Z2021⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2230,(R Z4038 u103 103),(R u65 Z128 65)⟩,⟨(R (R u79 Z771 79) u95 95),Z2793,(R Z4120 u107 107),(R (R u79 Z771 79) u95 95)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u63 Z3127 63),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z1629 u160 160),Z3924,(R Z1629 u160 160),(R Z1629 u160 160)⟩⟩,⟨⟨(R u1 Z424 1),Z2374,(R Z4055 u109 109),(R u1 Z424 1)⟩,⟨Z815,(R Z2884 u184 184),(R Z4137 u112 112),Z815⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3233 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1732 98),Z3948,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨Z546,(R u98 (R u82 Z2583 82) 98),Z4074,Z546⟩,⟨(R Z967 u84 84),Z2965,Z4159,(R Z967 u84 84)⟩,⟨Z1478,(R u63 Z3272 63),Z1478,Z1478⟩,⟨(R (R Z1900 u103 103) u109 109),Z3988,(R (R Z1900 u103 103) u109 109),(R (R Z1900 u103 103) u109 109)⟩⟩,⟨⟨(R u79 Z645 79),Z2690,Z4102,(R u79 Z645 79)⟩,⟨Z1156,(R u63 Z3031 63),Z1156,Z1156⟩,⟨Z1529,Z3905,Z1529,Z1529⟩,⟨(R (R Z2059 u103 103) u112 112),Z4018,(R (R Z2059 u103 103) u112 112),(R (R Z2059 u103 103) u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
