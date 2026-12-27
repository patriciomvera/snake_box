import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 548871) (lf 12416524455) (lf 114363102478478) (lf 974959)) (node (lf 113809185431691) (lf 132504104607917) (lf 5973286937) (lf 10201096216)) (node (lf 118208171532423) (lf 549471593488007194) (lf 127558852821158) (lf 133052584837166)) (node (lf 10671579287) (lf 1679561) (lf 134706483716307) (lf 10671579287))) (node (node (lf 13355835527) (lf 102816082649227) (lf 1080978823360118928) (lf 3195173)) (node (lf 97316511015053) (lf 133602810945683) (lf 14765605018) (lf 117658213859356)) (node (lf 119309428007061) (lf 35738221977629) (lf 1080992019110232232) (lf 117660227125306)) (node (lf 4362346525) (lf 963883583378350214) (lf 16980549813) (lf 4362346525))) (node (node (lf 2885902347) (lf 1433647) (lf 6241853525) (lf 3162467)) (node (lf 3422773267) (lf 16443220149) (lf 1135028616360984732) (lf 10604068894)) (node (lf 10537361555) (lf 139101174472861) (lf 131957301805228) (lf 15435874371)) (node (lf 319523) (lf 15638012041) (lf 134155989614776) (lf 319523))) (node (node (lf 112710479126669) (lf 62126769446959) (lf 4353854988144777674774) (lf 105562780467216)) (node (lf 954862087250813074) (lf 35737953558569) (lf 15436898466) (lf 1335402)) (node (lf 121508719730837) (lf 576496490458316832) (lf 4722875450107926020144) (lf 138552827412566)) (node (lf 1368103) (lf 14027432077) (lf 139104664527069) (lf 1368103)))) (node (node (node (lf 1335431) (lf 11879653513) (lf 7583965263) (lf 8658067569)) (node (lf 113810124972175) (lf 132503030800529) (lf 119311441666201) (lf 10201415704)) (node (lf 963857191877664902) (lf 103916399648923) (lf 1908841) (lf 548918)) (node (lf 1318945) (lf 1630279) (lf 134156727894226) (lf 1318945))) (node (node (lf 7305658333200028598407) (lf 1417261) (lf 12470512450370236071954) (lf 3162407)) (node (lf 97316510998665) (lf 1089970077883973778) (lf 8389369941) (lf 131951865233436)) (node (lf 7969822186296669536392) (lf 106115557187757) (lf 4501501009324950700106) (lf 133053390143546)) (node (lf 88521357631641) (lf 5436416071) (lf 7986896983) (lf 88521357631641))) (node (node (lf 10403045515) (lf 495422350444281870) (lf 14295916693) (lf 3342697)) (node (lf 14161191059) (lf 65424767508519) (lf 6376054863) (lf 11678277678)) (node (lf 10671579283) (lf 9298023808194401697964) (lf 7584211023) (lf 16912449603)) (node (lf 1368227) (lf 113813212455051) (lf 8389615723) (lf 1368227))) (node (node (lf 918828892453707914) (lf 35737416572945) (lf 119311441649815) (lf 126453501706256)) (node (lf 30238650343447) (lf 106115288703129) (lf 860261) (lf 16912449571)) (node (lf 8117414157133615939732) (lf 12953559217) (lf 132507057660081) (lf 16912449637)) (node (lf 88859811120682653817520134) (lf 8707854109071898132620) (lf 139104597410012) (lf 88859811120682653817520134)))) (node (node (node (lf 89070240874630) (lf 15637749897) (lf 132505178595533) (lf 8657969217)) (node (lf 113810124955783) (lf 8855234388183685070992) (lf 977398781112287384) (lf 86871887822876)) (node (lf 101715094462613) (lf 1548349) (lf 132506789404841) (lf 15435874358)) (node (lf 35736342749209) (lf 127007486189767) (lf 133605831098546) (lf 35736342749209))) (node (node (lf 110511187370119) (lf 15906218155) (lf 16309199059) (lf 3350935)) (node (lf 6493974569610265067656) (lf 12416622771) (lf 8389369885) (lf 95668115193886)) (node (lf 17044376608787) (lf 139100906021045) (lf 1941613) (lf 117660629778496)) (node (lf 88521223381137) (lf 14564270279) (lf 7986667575) (lf 88521223381137))) (node (node (lf 13624369291) (lf 97318524477583) (lf 16443482325) (lf 3219847)) (node (lf 12013756563) (lf 252231819058266134) (lf 423388948413939744) (lf 12885426211)) (node (lf 12550627467) (lf 1581215) (lf 7449960495) (lf 131955220676686)) (node (lf 10773348927599370633250) (lf 1679437) (lf 8255266875) (lf 10773348927599370633250))) (node (node (lf 43432789811215) (lf 97318524526737) (lf 118761685926038) (lf 138548129792016)) (node (lf 30238650327047) (lf 12953526441) (lf 61029808365607) (lf 105564793733166)) (node (lf 1302559) (lf 581699) (lf 132506990543024) (lf 138553901154406)) (node (lf 783718705347707014) (lf 4058707078566841499662) (lf 1139544861982818492) (lf 783718705347707014)))) (node (node (node (lf 10134560903) (lf 58827831894059) (lf 132505178595473) (lf 3293443)) (node (lf 7600842271574581174410) (lf 63225878470707) (lf 14161633435) (lf 102265050841116)) (node (lf 119307280507017) (lf 68723839311931) (lf 16175145161) (lf 16912449590)) (node (lf 4362346527) (lf 127008023109831) (lf 16443662517) (lf 4362346527))) (node (node (lf 900812294115631238) (lf 12684992653) (lf 133605092909203) (lf 3342661)) (node (lf 7674638256168252850312) (lf 12685090997) (lf 14832738461) (lf 10603749406)) (node (lf 87421711769747) (lf 106115557138589) (lf 139104396091597) (lf 133053792796736)) (node (lf 864779649745649816) (lf 15638077641) (lf 15638143161) (lf 864779649745649816))) (node (node (lf 95117487743115) (lf 1450033) (lf 1761367) (lf 10939924496)) (node (lf 86321931657363) (lf 531454995955236886) (lf 576511335744536608) (lf 14362632278)) (node (lf 121506572230805) (lf 105565599940766) (lf 1974385) (lf 126458199326806)) (node (lf 1417385) (lf 15906480331) (lf 4722929499901061333084) (lf 1417385))) (node (node (lf 43432789794823) (lf 106114751783057) (lf 5973401685) (lf 95667712540696)) (node (lf 87421443301511) (lf 1531963) (lf 4353927053985891008550) (lf 11677769774)) (node (lf 423355409148067854) (lf 598083) (lf 4501537042520553046098) (lf 133057014022256)) (node (lf 1384489) (lf 114912858267791) (lf 1056863) (lf 1384489))))) (node (node (node (node (lf 9518817198302440800262) (lf 11342766217) (lf 114363102445710) (lf 974943)) (node (lf 87420906365063) (lf 132503030833297) (lf 14564384981) (lf 113259898847256)) (node (lf 711652314142883974) (lf 12685107379) (lf 1044962122311188646) (lf 138550143057966)) (node (lf 10671579279) (lf 1745097) (lf 134706483716275) (lf 10671579279))) (node (node (lf 11208417415) (lf 837765199746654370) (lf 1080978823360086160) (lf 3227941)) (node (lf 114908697059469) (lf 133603213598867) (lf 120960373571738) (lf 10469810204)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 67627280851019) (lf 126456320278586)) (node (lf 2214797329) (lf 1035941177416278150) (lf 16443416757) (lf 2214797329))) (node (node (lf 9597722763) (lf 61026184060967) (lf 14564368595) (lf 3178857)) (node (lf 10134659219) (lf 16443154581) (lf 778327) (lf 131951999451166)) (node (lf 102814874558603) (lf 139100905971869) (lf 138554371571884) (lf 868419)) (node (lf 352291) (lf 8560262142083443769480) (lf 15571026104) (lf 352291))) (node (node (lf 112711552868493) (lf 62125695688721) (lf 4353854987594686316566) (lf 9664225296)) (node (lf 954862087519248530) (lf 35737953558553) (lf 133056343859362) (lf 16107462768)) (node (lf 121508719730829) (lf 576496490458251296) (lf 4722875450107657584688) (lf 15435874405)) (node (lf 30239724216359) (lf 15906611405) (lf 139104664527037) (lf 30239724216359)))) (node (node (node (lf 1204363) (lf 15637815465) (lf 5436465169) (lf 1056893)) (node (lf 113811198713999) (lf 132504104607889) (lf 14564384921) (lf 131951596797976)) (node (lf 963857191810515078) (lf 12550824107) (lf 13282128667113555558440) (lf 13825065014)) (node (lf 18144022470681) (lf 56630687948871) (lf 134156727894194) (lf 18144022470681))) (node (node (lf 84122371432583) (lf 3288703019) (lf 14430150867) (lf 3244331)) (node (lf 114910844559501) (lf 8929061900174174208146) (lf 6241820701) (lf 133051376877596)) (node (lf 7969822190145161576584) (lf 106115557187741) (lf 4501501009324950700074) (lf 138550948364346)) (node (lf 88521357631633) (lf 7047094345) (lf 7986896951) (lf 88521357631633))) (node (node (lf 11476787339) (lf 495422350444249102) (lf 14832836821) (lf 3342701)) (node (lf 10403111059) (lf 65424767508503) (lf 6376054815) (lf 442403)) (node (lf 10671579275) (lf 9298010295745849426076) (lf 7584210991) (lf 117661569302606)) (node (lf 1400995) (lf 13758980235) (lf 8389615675) (lf 1400995))) (node (node (lf 1171471) (lf 62126769446953) (lf 118211661586583) (lf 9664544784)) (node (lf 47830836387863) (lf 12953526453) (lf 893029) (lf 16912769148)) (node (lf 8117414157133615939724) (lf 12953526449) (lf 132506789224625) (lf 15435907174)) (node (lf 127005338443943) (lf 1695823) (lf 139104597409980) (lf 127005338443943)))) (node (node (node (lf 1105927) (lf 8560118009301034123400) (lf 114912858316945) (lf 1056833)) (node (lf 113811198697607) (lf 1466419) (lf 14832787659) (lf 10940022812)) (node (lf 119307280507029) (lf 35738222026805) (lf 15638257865) (lf 868406)) (node (lf 2214846489) (lf 113812943986823) (lf 2007157) (lf 2214846489))) (node (node (lf 92919001391241) (lf 12685025453) (lf 14295916691) (lf 3178821)) (node (lf 7674566190327676371080) (lf 12685058227) (lf 16980353237) (lf 10603642910)) (node (lf 32437673631771) (lf 103916399599773) (lf 68727060930667) (lf 126456722931776)) (node (lf 106113677893785) (lf 15638012103) (lf 16443580633) (lf 106113677893785))) (node (node (lf 13624500363) (lf 11879702671) (lf 14832803989) (lf 83572547584016)) (node (lf 14161240211) (lf 531455546046693414) (lf 576512435524665376) (lf 12886237248)) (node (lf 6862900449933387776138) (lf 1532079) (lf 7449927759) (lf 133054732320846)) (node (lf 1384611) (lf 6241755211) (lf 2072701) (lf 1384611))) (node (node (lf 43433863553039) (lf 132503030849709) (lf 118761685827734) (lf 85772107743256)) (node (lf 47832447049751) (lf 12953526425) (lf 61029808136231) (lf 11677491246)) (node (lf 423355959239458838) (lf 614467) (lf 132506722107568) (lf 16107044970)) (node (lf 1035923583082487970) (lf 4058707078566841466894) (lf 1056891) (lf 1035923583082487970)))) (node (node (node (lf 13355786375) (lf 58827831861259) (lf 132505178579089) (lf 3326211)) (node (lf 7600842271574581174406) (lf 92487031319405306755432466) (lf 14765670602) (lf 105563585773596)) (node (lf 119309428007063) (lf 68723570860085) (lf 16175145129) (lf 105565599039546)) (node (lf 35736342732825) (lf 118211393151111) (lf 139104664576213) (lf 35736342732825))) (node (node (lf 900812294652502150) (lf 15906349229) (lf 16309182611) (lf 3342663)) (node (lf 7674638256168252833928) (lf 12416622741) (lf 16980353181) (lf 113260301500446)) (node (lf 87421711769739) (lf 139101174472885) (lf 139104396091565) (lf 138551351017536)) (node (lf 864779649745649808) (lf 14027399305) (lf 16376463576) (lf 864779649745649808))) (node (node (lf 95118293049483) (lf 62125695688749) (lf 65426915254295) (lf 95667175669776)) (node (lf 117108257235091) (lf 1515577) (lf 1859683) (lf 15435874339)) (node (lf 103914386186381) (lf 1581121) (lf 62129856946225) (lf 14362165334)) (node (lf 1482921) (lf 13758980237) (lf 4722929499901061333052) (lf 1482921))) (node (node (lf 43433863667727) (lf 132504104607919) (lf 5973401673) (lf 10200989720)) (node (lf 118208171548823) (lf 549472143847866410) (lf 128108608643271) (lf 126455514972206)) (node (lf 10805829787) (lf 630851) (lf 4501537042520553046066) (lf 138554572243056)) (node (lf 7046766631) (lf 113813078204559) (lf 1007735) (lf 7046766631))))) (node (node (node (node (lf 1138823) (lf 15637749927) (lf 113813011087502) (lf 909407)) (node (lf 96216999387271) (lf 106114751733905) (lf 119311441764505) (lf 117657945423896)) (node (lf 963857191877664914) (lf 12685107371) (lf 127558852591782) (lf 12482723894)) (node (lf 10671546511) (lf 1745101) (lf 134706483585203) (lf 10671546511))) (node (node (lf 13355901063) (lf 783720904639398026) (lf 1080978823225868432) (lf 3309861)) (node (lf 97316511015049) (lf 837768498751226002) (lf 14094516378) (lf 126454307012636)) (node (lf 7969714099905612644488) (lf 35738221912093) (lf 67627280850987) (lf 12483117114)) (node (lf 4362346521) (lf 1035945575462789254) (lf 1135041812513849524) (lf 4362346521))) (node (node (lf 10403029131) (lf 61026049777679) (lf 14832804051) (lf 3211625)) (node (lf 10403094675) (lf 9002857885867424759956) (lf 778319) (lf 133051511095326)) (node (lf 10537361547) (lf 139100905906333) (lf 7584211051) (lf 16107044931)) (node (lf 417827) (lf 1663051) (lf 134155989614776) (lf 417827))) (node (node (lf 112711552966797) (lf 35737416605713) (lf 119311441748167) (lf 113259361976336)) (node (lf 1237015) (lf 31339772715033) (lf 16242204834) (lf 16241279011)) (node (lf 6936696433977169445004) (lf 576496490189815840) (lf 132507057856721) (lf 868453)) (node (lf 30239724199943) (lf 14832738445) (lf 139104664395965) (lf 30239724199943)))) (node (node (node (lf 1335435) (lf 12416524425) (lf 62127843434513) (lf 8658067521)) (node (lf 113810124955787) (lf 7084346957107568115856) (lf 14564368537) (lf 133051108442136)) (node (lf 1253401) (lf 12550824091) (lf 16175145191) (lf 14362001462)) (node (lf 35736342749213) (lf 98531217821732469624815622) (lf 134156727763122) (lf 35736342749213))) (node (node (lf 110510650499207) (lf 11879686315) (lf 133605092925651) (lf 3309875)) (node (lf 114910844559497) (lf 1089973376418857106) (lf 8389369933) (lf 138548935098396)) (node (lf 7969822190145161560200) (lf 139101174472891) (lf 4501501009324950503466) (lf 12885450816)) (node (lf 88521357598865) (lf 7047159881) (lf 7986798679) (lf 88521357598865))) (node (node (lf 13624270987) (lf 495421800352890894) (lf 16443449557) (lf 3252619)) (node (lf 12013723795) (lf 65424633258023) (lf 6375989279) (lf 1335350)) (node (lf 12550660251) (lf 1581243) (lf 7449960551) (lf 126457662455886)) (node (lf 1466531) (lf 13893197963) (lf 8255332459) (lf 1466531))) (node (node (lf 17043571204103) (lf 62126769446929) (lf 118761685926086) (lf 131951059927056)) (node (lf 47832447000599) (lf 12416622745) (lf 1892455) (lf 11677384750)) (node (lf 8117414155484147122316) (lf 12953460897) (lf 132506990739664) (lf 131956831289446)) (node (lf 127004935774343) (lf 61028331806735) (lf 139104597278908) (lf 127004935774343)))) (node (node (node (lf 4764852231) (lf 1400875) (lf 132505178595529) (lf 3162371)) (node (lf 113811198828687) (lf 32439284441139) (lf 14832787611) (lf 95667980976156)) (node (lf 101715631349911) (lf 35738222026797) (lf 15638257833) (lf 16107044918)) (node (lf 35736342749201) (lf 127008023060679) (lf 16980549875) (lf 35736342749201))) (node (node (lf 110511187435657) (lf 11879686285) (lf 16309215443) (lf 3195205)) (node (lf 7674638247921714299016) (lf 12148170901) (lf 14832803997) (lf 102265185058846)) (node (lf 32437673615379) (lf 139100906021037) (lf 62129722712141) (lf 12885770304)) (node (lf 106113677893777) (lf 13490512009) (lf 16443580601) (lf 106113677893777))) (node (node (lf 7453250302387237781643) (lf 11745419407) (lf 16443416725) (lf 85771570872336)) (node (lf 14161436819) (lf 531455546046693398) (lf 576512435524599840) (lf 13825761358)) (node (lf 86322065875085) (lf 1532063) (lf 7449927727) (lf 138552290541646)) (node (lf 1417379) (lf 14027432139) (lf 68727732019293) (lf 1417379))) (node (node (lf 25840603750411) (lf 97318524493969) (lf 118211594469526) (lf 86871619387416)) (node (lf 87421443301523) (lf 12416524441) (lf 4353927054535982596166) (lf 113261375242286)) (node (lf 423355959239458830) (lf 680003) (lf 1085497268139327664) (lf 16241279082)) (node (lf 1035920284480454790) (lf 4058707078016750108686) (lf 1056887) (lf 1035920284480454790)))) (node (node (node (lf 10134610055) (lf 90068884478223274941366282) (lf 132505178546321) (lf 3350935)) (node (lf 1187857) (lf 102816485367955) (lf 120960373571738) (lf 10469531676)) (node (lf 101715094446217) (lf 68723570860077) (lf 132506789159081) (lf 12482797626)) (node (lf 2214830105) (lf 127007486173319) (lf 139104664576181) (lf 2214830105))) (node (node (lf 1812062219) (lf 15906218125) (lf 1089988771796639890) (lf 3342675)) (node (lf 1204243) (lf 16443187381) (lf 139103053717661) (lf 117658348077086)) (node (lf 10671595675) (lf 106115557073053) (lf 132507057627309) (lf 13825065027)) (node (lf 864779649745617040) (lf 15638143177) (lf 16376463544) (lf 864779649745617040))) (node (node (lf 112710479093899) (lf 62125695688745) (lf 4353854988144777773126) (lf 9664118800)) (node (lf 99516339658901) (lf 35737953558581) (lf 63229100089443) (lf 15436374118)) (node (lf 103914654638221) (lf 35738222010417) (lf 4722875450107926216784) (lf 131955757547606)) (node (lf 1482925) (lf 14832771277) (lf 4722929499901061201980) (lf 1482925))) (node (node (lf 87420906365067) (lf 132503030849681) (lf 5973401625) (lf 102264782405656)) (node (lf 118207768879239) (lf 549472143847866394) (lf 128108608413863) (lf 11677810734)) (node (lf 10805829783) (lf 696387) (lf 4501537042520552914994) (lf 138554706460786)) (node (lf 3825606697) (lf 114363102478534) (lf 1007727) (lf 3825606697))))) (node (node (node (node (lf 1204359) (lf 12416589993) (lf 1712209) (lf 576527830432464990)) (node (lf 113809185431687) (lf 132504104607913) (lf 14564384969) (lf 126454038577176)) (node (lf 963853893275631750) (lf 12685107355) (lf 127008761233574) (lf 12885426230)) (node (lf 720663361889681550) (lf 14228750536) (lf 133605898215603) (lf 720663361889681550))) (node (node (lf 13356032135) (lf 837764100167843978) (lf 1728595) (lf 3326245)) (node (lf 114910844559503) (lf 1089973376486105250) (lf 1810525) (lf 10469851164)) (node (lf 7969822190145161576596) (lf 68723839311901) (lf 61030076801067) (lf 131953878499386)) (node (lf 4362346513) (lf 1646665) (lf 7986896999) (lf 4362346513))) (node (node (lf 13624254603) (lf 495422350444281894) (lf 16443416787) (lf 3309929)) (node (lf 12013707411) (lf 31339772698647) (lf 778271) (lf 138549069316126)) (node (lf 12550643867) (lf 7084401006900703232156) (lf 7584211047) (lf 16241279043)) (node (lf 811043) (lf 13893214411) (lf 8389615731) (lf 811043))) (node (node (lf 918828891648401546) (lf 62126769446957) (lf 119311441748119) (lf 117657408552976)) (node (lf 17044108140551) (lf 11511025036863824265240) (lf 827491) (lf 16241680498)) (node (lf 8117288054694580748428) (lf 12953559225) (lf 132507057856689) (lf 16241279077)) (node (lf 56628540203047) (lf 15906480269) (lf 139104127525053) (lf 56628540203047)))) (node (node (node (lf 1335443) (lf 15637881001) (lf 7583965201) (lf 1056881)) (node (lf 113811198697611) (lf 8855301943827497320616) (lf 14564270233) (lf 138548666662936)) (node (lf 84122774184073) (lf 846779546229620890) (lf 132506789404873) (lf 827446)) (node (lf 2214846493) (lf 118211393167559) (lf 1099011914909499570) (lf 2214846493))) (node (node (lf 92919001325703) (lf 12684992683) (lf 118211795902611) (lf 3211577)) (node (lf 114910844690577) (lf 3825639475) (lf 6241755165) (lf 10940039198)) (node (lf 1269787) (lf 103916399665309) (lf 4501501008774590709802) (lf 113262583201856)) (node (lf 106113677910161) (lf 14027399367) (lf 7986798647) (lf 106113677910161))) (node (node (lf 11476885643) (lf 11879702695) (lf 14564368533) (lf 3187075)) (node (lf 14161207443) (lf 65424633159703) (lf 576512435524665424) (lf 12483584058)) (node (lf 12550627475) (lf 1581231) (lf 7449960527) (lf 13825294414)) (node (lf 1859747) (lf 113263389532298) (lf 8255332411) (lf 1859747))) (node (node (lf 25840603766799) (lf 106114751783085) (lf 972895731106496662) (lf 133050571571216)) (node (lf 30238650327059) (lf 106115288604825) (lf 65427989127207) (lf 102266258800686)) (node (lf 8117414157133615890572) (lf 869298094524989600) (lf 132506990739632) (lf 133056342933606)) (node (lf 127005338427527) (lf 4058707078566841499718) (lf 139104060407996) (lf 127005338427527)))) (node (node (node (lf 9597689991) (lf 58827026571307) (lf 114912858284177) (lf 3187075)) (node (lf 6420178585566483398790) (lf 32439284424723) (lf 14832722075) (lf 10469425180)) (node (lf 101715094462601) (lf 35738222026781) (lf 128108608430249) (lf 16241279030)) (node (lf 2214846481) (lf 118210990497927) (lf 16443662549) (lf 2214846481))) (node (node (lf 110512261243017) (lf 15906250925) (lf 14430134419) (lf 3293509)) (node (lf 7674638256168252850316) (lf 16443154611) (lf 16980353229) (lf 105563719991326)) (node (lf 32437673615371) (lf 139100906021021) (lf 110016824881924623227781164) (lf 131954281152576)) (node (lf 106113677861009) (lf 14564335817) (lf 16443449529) (lf 106113677861009))) (node (node (lf 86321394720907) (lf 792729753094504590) (lf 9003002018649834406036) (lf 86871082516496)) (node (lf 7748434236364146507923) (lf 531455546046595094) (lf 576512435256164384) (lf 14362001443)) (node (lf 103914386186389) (lf 1433759) (lf 7449731119) (lf 14362124374)) (node (lf 1482915) (lf 14832738507) (lf 68727329366109) (lf 1482915))) (node (node (lf 25840603750407) (lf 132503030849705) (lf 1777753) (lf 10939990040)) (node (lf 118207768879251) (lf 864792845361676440) (lf 4353927054535982596134) (lf 117659421818926)) (node (lf 423355959239426062) (lf 811075) (lf 1990771) (lf 16912449642)) (node (lf 1035923583015338118) (lf 114912858300615) (lf 1056879) (lf 1035923583015338118)))) (node (node (node (lf 11208351879) (lf 102815948431499) (lf 941365585509941392) (lf 3178789)) (node (lf 79724190736521) (lf 133603213615283) (lf 14765670554) (lf 113260167282716)) (node (lf 119307280490633) (lf 68723570860061) (lf 15638012073) (lf 113262180548666)) (node (lf 2214830097) (lf 127008023044231) (lf 16980549845) (lf 2214830097))) (node (node (lf 2885804043) (lf 8707709976289488486540) (lf 5973385299) (lf 3318163)) (node (lf 3422740499) (lf 12685058197) (lf 139103053652125) (lf 126454441230366)) (node (lf 102814874558611) (lf 139101174472877) (lf 139104127393965) (lf 14362001475)) (node (lf 864779649611399312) (lf 14564270217) (lf 16376332472) (lf 864779649611399312))) (node (node (lf 95118293082253) (lf 35737416622097) (lf 4353854988144777773078) (lf 102264245534736)) (node (lf 117108525703317) (lf 31339772813337) (lf 106994141352965631956762658) (lf 868387)) (node (lf 103914386137229) (lf 576496490458316848) (lf 4722875450107926216752) (lf 133055269191766)) (node (lf 98967590600866) (lf 15906513101) (lf 4722929499900524331068) (lf 98967590600866))) (node (node (lf 96216999387275) (lf 106114751766673) (lf 5973385241) (lf 105563317338136)) (node (lf 118208171532435) (lf 549472143847800858) (lf 127558852821190) (lf 131953073193006)) (node (lf 10805829775) (lf 11953940565911115726914) (lf 4501537041969656250418) (lf 10805829775)) (node (lf 11879653543) (lf 936862535504150670) (lf 1007711) (lf 11879653543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc23bfc43508d9 0x19823c0c26304da 0x1e063c0865b04c2 0x10242a484c507dd) (w 0x151c2a4874c8f07 0x1e1e1db83868f0b 0x1e2620283af0801 0x1e2e3b6854b0df5)) (q (w 0x1e2c2a385550dfd 0x1e3603782488f17 0x13e23c7c25f06c9 0x104c20044f983ce) (w 0x12241c347918116 0x66426384d68f27 0x1e5e13685628f2b 0x1e1a3ccc01d0805))) (q (q (w 0x1e76201879b87aa 0xe6c1c383c90021 0x105c1c3479f871e 0xf241c347a18826) (w 0x1e961c4845c8f47 0x135a3d3c1e7048d 0x9841b247a9880e 0x103c0d184d68f57)) (q (w 0x1ebe07e84728f5b 0x1ec62a2854d0ed9 0x9223cec79d0809 0x1ac435a87b38432) (w 0x73415180108f6b 0x1ee618c835e8f6f 0x11ca3ddc261048d 0xe1a3dec3af076e)))) (q (q (q (w 0x1efe1d783a30822 0xa923e0c0e902ed 0x8c42f547c38562 0xc641b047c5845e) (w 0x5aa3e3c60b0332 0x110c3cd47c98682 0x1f3624585c28f97 0x16ea3e7c5950b19)) (q (w 0xd3c35847d18a32 0x1b6400847d386a2 0x1bb404a870a8fab 0x1adc1a086c68faf) (w 0x1f6e30986b68fb3 0x1a6a3eec6130cfd 0x51400847df8c26 0x184c38d47e18282))) (q (q (w 0x51c36787e08fc7 0x1f9e37580108fcb 0x423f4c6d30021 0xe641fe46cf8d9e) (w 0x1fb61e6872e8fd7 0x1fbe25b83c70941 0x423c9c4850f25 0x130c36c874b011a)) (q (w 0x130c39847f1898a 0x1d2c04a86f68fe7 0x130c37b47f58986 0x1adc26587308fef) (w 0x5240a580108ff3 0x1ff614982fc8ff7 0x1c1a3ffc0cb0215 0x1af2400c7310b62))))) (q (q (q (q (w 0x42401c6b30b62 0x16c438c46cd8d9a 0x201e25b8386900b 0x16fa404c2f30259) (w 0x1b640ef480b8916 0x18ce319837e8db3 0x189a375c6eb03bd 0x127a30ec1d10c3a)) (q (w 0x16542df4627819e 0x203e2358404901b 0x1fa2408c4c30e41 0x162a409c72f011a) (w 0xe3c20148158b2a 0x20662ca85ba902f 0x206e3ae850d0eb1 0x1bfa40ec5390ae1))) (q (q (w 0x4a240fc6fb0a1a 0x584071482181ee 0x25a411c2bf08a6 0x209620183fd009a) (w 0x1b02413c3cd0935 0x1aea414c6c30a8a 0x1b02415c6bf0aa6 0x1ab2416c6bb0a9e)) (q (w 0x1ca2417c319062e 0x1dda418c6ab062e 0x1cba419c6a7064e 0x1b2400848358aae) (w 0x114c0ac80e28d93 0x1b540084159818a 0x130c26386bc8dab 0x20e626386be906f)))) (q (q (q (w 0x20ee36284dd0d81 0xad4071483d898e 0x210626386ae907f 0x15b2421c4b902cd) (w 0x21161c387bf0a7a 0x211e242842f08e1 0x21260ff82050ae5 0x212e2a685470ee5)) (q (w 0x21361db83bd0ae5 0x213e3b985510dfd 0x213c2a585450df9 0x21461ce8402909f) (w 0xc7c429c21905fd 0x215e2fc878e90ab 0x14aa42cc29905f9 0x14c42b7485b8a66))) (q (q (w 0x217e215846e90bb 0x7ca430c2070519 0xe6c01441f38402 0x21960d3885690c7) (w 0x15ea433c79308dd 0x83c1e148698532 0x40407f801090d7 0x21be203840290db)) (q (w 0x932438c29905b1 0x193c30a48738432 0x21d60e880030c3e 0x92243bc3bf0071) (w 0xa43cc60504be 0xe9230ac6170c2a 0x14cc2ef4617875e 0x21f6012840290f7)))))) (q (q (q (q (q (w 0xbea43fc5930bb5 0xb8c16b48818532 0x101430b84009107 0x221612c83628c2f) (w 0x1d4a443c29305a9 0x13143854889898a 0x223626287549117 0xe1a447c14d093d)) (q (w 0x79c1264891882a 0x1fcc17186849127 0x138e0e784e2912b 0x158a44bc4c30e95) (w 0x17e4207889984c6 0x131c35d489b8c0a 0x164c2f4489d898a 0x228618b8360913f))) (q (q (w 0x1e4c09548a38bf2 0x229e14c82d2914b 0x1aca454c06b0491 0x14c42b048ab898e) (w 0x201a456c6050bf2 0x22be24d88078966 0x4244bc4c5112d 0x79c12548419082)) (q (w 0x22ce07482d49163 0x227a45ac29905a9 0x1ac245bc5790a62 0x53c24f48b9898e) (w 0x22f626386c09177 0x22fe2f782c10bd1 0x10f2460c4c50da9 0xa1405848c3888e)))) (q (q (q (w 0x231e20a8402918b 0x199a464c5690a81 0x103c26c48cb835a 0x233e1888362919b) (w 0x1f9a468c4c50e99 0x25436448d38292 0x97c33648d58122 0x90413088d78dfe)) (q (w 0x235e3c088d691b3 0x1284069814b0fd1 0x86412348db8936 0x14c42f7873a91bb) (w 0xbfc2968311063e 0x23861c8840291bf 0x1292471c38f08e5 0x14cc2b048e5886a))) (q (q (w 0x23a61cc840491cf 0xe1a475c0490801 0x131c35b48ed871e 0x23c618f869a91df) (w 0x23ce011802708e9 0x11c447ac44b070d 0x129247bc3dd0f7a 0x131c35b88f30ff6)) (q (w 0xff247cc7f30da6 0x24440948fb871e 0x9c20248138e5e 0x131421b88130e5e) (w 0x1fcc47c84c70d6e 0x10141ee88ec91fb 0x204c47e88db0802 0x1cbc35b84370856))))) (q (q (q (q (w 0x1fcc47c84c5098e 0x23b61ab88ee91b7 0x1fcc369839903ee 0x131439748f9804e) (w 0x11c247cc8f911fb 0x24061d188ff8762 0x10dc23a80ff11dd 0x1b4c00888f90fe6)) (q (w 0x1fb626287ec91df 0x11ca477c8db11de 0x1fcc47987cb8f96 0x23bc01188f911b6) (w 0x23bc00f88f90806 0x17fc46f48db91fa 0x14c429648df8c0a 0x23e6226838691df))) (q (q (w 0x240e3f98471071e 0xf1430285ff11dd 0x11d43f948ef8e6a 0x240c2f449058932) (w 0x1441e78499092e 0x240c1eb88de9207 0xf1439a88ef120a 0x237e34d871b025e)) (q (w 0x237c10c88ed0de1 0x1bc246fc71b0e6a 0x1cec18f88ed10a6 0x4bc2ff869b11be) (w 0x11d2429c71b0e6a 0x1f843fc88df8736 0x1f863698499027a 0x1f8435b84cd0e5d)))) (q (q (q (w 0x53435b47e1827a 0x1fa2476c72f099a 0x5340a787f911be 0x214c47680510932) (w 0xefc43147e18fc2 0x1e7c1c387e908e6 0xf34369842b086e 0x112c24f479f878e)) (q (w 0x11c41d887f9870e 0x1f8446d879f08ea 0x1e7e262872f078e 0x1fca3f0c3b1070d) (w 0x10dc409479f8f3e 0x11d4429c4c70d6e 0x1e7c1f583fb0fe6 0x218e1eb849e8f3f))) (q (q (w 0x10123cfc79f11f9 0x10dc39786b71026 0x1fcc23a84c5098e 0x11141c348138f3e) (w 0x170c15e85a491b7 0xacc1a348ed8b76 0x23f60bf840091df 0x23da481c0730491)) (q (w 0xe3c25083dd11b6 0x100442984a491b7 0x1adc1cd87fb11b6 0x1cbc3cf86d3098e) (w 0x1e7e3f98813098a 0x21b43f6808d101d 0x1cbc26386b70da6 0x52c252879f098a))))))) (q (q (q (q (q (q (w 0x131c35b886d0fda 0xffa369c79f0da6 0x22dc294479f878e 0x1fee15882f68fdb) (w 0x16ec2df820f0a41 0x204e12c8562901f 0x1fca429c4db0a51 0x14cc2ae46d38da6)) (q (w 0x19de33b80108fe7 0xa5614a829710e9 0xa5e02d833d02c9 0xe1a0e9c1d30021) (w 0x98c125486d8772 0x241622685e8916f 0xd92483c1e705b1 0x13143a749098bf2))) (q (q (w 0x243626286f49217 0x243e30586130e75 0x135a488c3b10741 0x10d42384913881e) (w 0x1ebe3c987ae922b 0x127c48bc4510b11 0x11f426949198862 0x16ea48dc5ff0be6)) (q (w 0x16fa48ec51f090e 0x11d248fc5bb041e 0x1bc32e48ff91fe 0x1292491c6ed1243) (w 0x3ac0b9486390c6 0xc6417e49258996 0x24a63058606924f 0x24ae1dc83af0a09)))) (q (q (q (w 0xf3a496c23b0bd1 0x24be24f849b00a2 0x15ba498c3e30a85 0x10241f84933850e) (w 0x14cc29449358a92 0xea49bc5c90a8a 0x83449cc01b076a 0x24f628685729277)) (q (w 0x24fe2fa845b09a5 0x15cc2b682371261 0x15bc29e83869263 0x1c40ba4941909a) (w 0x251609981729287 0x2ec05b80170075 0x25261cc8474928f 0x100a475c05111d5))) (q (q (w 0x10242ae494b8112 0x253e0768460929b 0x11824a8c07102ed 0x64c492495381e6) (w 0x255e079817292ab 0x134a4acc50909e9 0x63c34a495b894e 0x257e25884d292bb)) (q (w 0x181a31cc63906fd 0xac09149618b96 0x25960d2836092c7 0x13524b3c7d30de1) (w 0x15942dd4969880e 0x25b60cb84d692d7 0x11c24b7c5af0dd9 0x181a4b8c46d004a))))) (q (q (q (q (w 0xff24b9c6f70b5a 0x133a4bac4010042 0x742024977880e 0x15724bcc8df0736) (w 0xe8c236497b880e 0x164c2ec497d92e2 0x196c04486b092ff 0xff44ba83a49303)) (q (w 0x26162d786069307 0x126a4c3c4090ac1 0x1ac24c4c3e307b2 0x183c4a6498b8332) (w 0x196c0cb86b0929b 0x263e20484ce931b 0x145428082010b85 0x264e2d886ec9323))) (q (q (w 0x13fc28080270741 0x26561ce85068743 0x100a4cbc50d0b75 0x69426b4999803e) (w 0x26762ca85e89337 0x267e0cb81a712cd 0x196a4d0c0e902e5 0x201c4ce49a3933e)) (q (w 0x18de31b837e934b 0x259a4d3c19b06c1 0x134c4d4c193034a 0x26b624586791357) (w 0x69c4c049af88ee 0x11dc26949818332 0x1bc4145865a9363 0x16fa4d9c199032e)))) (q (q (q (w 0x267c26a49b5891a 0x26de20384190cb6 0x12924dcc0f305a9 0xe2c27a49bb82a2) (w 0x26fe033816c937b 0x100222bc0df08ad 0x63c0b949c19302 0x27161cc846c9387)) (q (w 0xd924e3c50d0ad9 0x31c41f49c985c6 0x13860e784e0907f 0x7c2155c1cd0555) (w 0x7240fb41f18392 0x13960e784e483ef 0x88a154c1cd0551 0x72c11342238396))) (q (q (w 0x8960e58224844f 0xab20fac1c903e9 0x73415342ad839a 0xa960e682a4854f) (w 0x235a3e1c1cd0f85 0x23446a48d786b6 0x7ce0e481f291ab 0x1e5210ec1c30439)) (q (w 0xdc41c647958c26 0x142e274850a871b 0x14da14dc1c50535 0xdd4214453789d6) (w 0x7060e081e88853 0x20da0f4c1c709bd 0x1fc441b44df8fea 0x1fd607b88468fe3)))))) (q (q (q (q (q (w 0x244a3d6c60f0f59 0x130c49f48478c1e 0x21562e588549227 0x134a49fc4c308c1) (w 0x172c49349cb8c26 0x273626284d6924f 0x5ca4a1c4cd1285 0x183c2ae4173898e)) (q (w 0x27462a3855c939f 0x253a4a9c5b112a5 0x16c4303494f88fa 0x233630788cc93a7) (w 0xa30cc6190005 0x187c0e840038c36 0x187e31081d08c37 0x742310c62303a1))) (q (q (w 0x18d41bf41d18c4a 0x188e327864086ff 0x187a312c64f0c51 0x19441bf461f8ca2) (w 0x1886326862086ff 0x18da30cc63f0c31 0x18c400146298c7e 0x7260e480108007)) (q (w 0x420ebc1d70021 0x72c00841cf839e 0x7360e680108397 0x420eac1d50021) (w 0x1b7400846318d5e 0x18de37380108c6b 0x4231fc6e30021 0x1b8400846418d26)))) (q (q (q (w 0x4632c80108c9b 0x77a004c00903bd 0x3c0ef400d801a 0x139c1bb81e8801f) (w 0x7a626284de83bf 0x1ee226fc3df1191 0x132c4ab464f8c1a 0x196626289348ca3)) (q (w 0x250a349c54b0f75 0x132c4a946af832e 0x1b862d8894e8dbb 0x732371c54d0c0d) (w 0x15c2373c00d0012 0xc641b147b987c6 0x18b630c862c8f77 0x117a464c3cb0941))) (q (q (w 0xf1c4c1493581da 0x245e22289169287 0x253e2c584470b21 0x181a4a9c84f0c0d) (w 0x5d435849578a9e 0x15cc11b854293ab 0x24dc37f49d78ada 0x8ec2a049d98dfa)) (q (w 0x136c49b49db8bda 0x277e2cb899693bb 0x1b224f0c42d1389 0x12c11249e3873a) (w 0x3c00486c893cb 0x143449849e7801a 0x1434442857293d3 0x27b619685ee93d7))))) (q (q (q (q (w 0x181a4f7c0f302ed 0x27ce37789f18ba2 0x10024fac5c90c0d 0x17244a949f7878e) (w 0x27ee26e857893f3 0x181a4fec5490c0d 0x279a4ffc6ed0b56 0x1572500c2eb05e2)) (q (w 0x111c2f64a038a62 0x281e0728472940b 0x722504ca030bd1 0x1343644a0b803e) (w 0x1176213845c941b 0x1b22507c4dd0a51 0x284623889710196 0x2842509c5cd0c0d))) (q (q (w 0x284624d849f00a2 0x1b2250ac2db06c9 0x285e24c88eb12ea 0x5a250cc5cf0c0d) (w 0x5243644a1b8682 0xae44f34a1d8296 0x28860758176943f 0x288e37b85a90c0d)) (q (w 0x181a50aca150b7d 0x289e37d8a258b4e 0x167c514c9db0bd1 0x28b62cf85e89457) (w 0x11c2517c12f0ca1 0x3140704a31884e 0x11d2519c16f02d6 0x6844e54a358042)))) (q (q (q (w 0x8cc4f3833b0de2 0x15b42b886950a22 0x17a42f583dd097e 0x541c64a378a72) (w 0xe3607d8470802b 0x12f625e84bf070d 0x1a5437883410bde 0x4aa51cc18f0332)) (q (w 0x18743254a3b8422 0x241622589048c97 0x13fa51ec1a50cf1 0x13fa51fc3950a1e) (w 0xee42b74a41872a 0x3ec2394a438ae2 0xfc400a83ee948b 0xfbe1458572802b))) (q (q (w 0x1622523c8850add 0x259a524c59b085a 0x127a4b3c18f0342 0x32525c6b1027a) (w 0xf6c0594a4d8672 0x284621a8a10949f 0x1922528c28b06dd 0x6641b046498c3a)) (q (w 0x29560ff81f094a7 0xa9252bc5cd0df9 0x20c0c34a59856e 0x196c52dc0f9027a) (w 0x6840d386790d2a 0x1bc435881891352 0xecc2804a5d8fa6 0xc1c2f74a5f8a0e)))))))) (q (q (q (q (q (q (q (w 0x298e20484d694c3 0x892532c2db06c1 0x1bf2533c23100a6 0x11ca534c7030b92) (w 0x4cc4e14a6b873e 0x1284069843c9387 0x29be1de89d694db 0x127c2c6812f0ff9)) (q (w 0xe0428789d68ffb 0x28c60728a3094e3 0x1282539c3c50941 0x2c0698a75879e) (w 0x38a53bc92f087a 0x29e6095812d0186 0x135253dc33513cd 0x12d41c34a7d8962))) (q (q (w 0x25a44f54a7f8972 0x1884315821c92d3 0x18860808a6a843b 0x15ba315c40909a9) (w 0x7fc42483d50a86 0x28740f884a103b2 0x143427f8501004e 0x2a062d586ec93d7)) (q (w 0x2a0e37e854f13fd 0xf142bc85d70a51 0x4f424f84a1084e 0x1c022ebc4b10d2a) (w 0x9c0f84a839506 0x2a1e29c85e8950b 0x128421383c50fd9 0x2a1427f47ed893e)))) (q (q (q (w 0x27a437f4a858a02 0x5d2544c4070812 0x111c4764a8b825e 0x2a12546c50d132e) (w 0x14641c34a8f9322 0x121c24183869523 0x2a5628984fe9527 0xe82520c5131481)) (q (w 0xe1a54bc4ff0762 0x23b254cc48f091a 0x14344cb8a9b88a2 0x112c1ee8786953b) (w 0xe0c28c88ec8f0f 0x29b6536849a953f 0x2a3a550c2f30b85 0x50424f4aa38a1a))) (q (q (w 0x273623b89cc954b 0x140c011820103e1 0x16cc5044aa788e6 0x2a9c2e14a098a12) (w 0xcc42f64aa7872a 0x295c5414aa98b42 0xee44764a578e02 0xb042d24a838706)) (q (w 0x2ab61a285ee9557 0x279a557c2070b85 0x28f43784ab18b42 0x154c2a4881e947b) (w 0x14840ed85a4903f 0xd0c1a289e69567 0x2ade29f85ee956b 0x1bea55cc9cb0de1))))) (q (q (q (q (w 0xecc236496f92de 0x2af621d85909577 0x2afe2048533139d 0x15d2560c1a51395) (w 0x25a2561c53d0506 0xedc5384ac58632 0x2b264c986f6958f 0x1bc2565c53d13cd)) (q (w 0x279c34a833f0342 0x17aa55ac2b9156a 0x14342704a039406 0x2afc2c486ff159b) (w 0x2b3e37e85090b66 0xac4068830d0549 0x279a568c5bd0b1a 0x15d432d82891586))) (q (q (w 0x133c569c4070816 0x263c37f8ad10b32 0x218c23b8601159e 0x295c21a8a931312) (w 0x2b3e25b899c931f 0x2a4c4c4898f0e06 0x273a4c7ca57086a 0x1bfc4ce84090a62)) (q (w 0x14241de850d100e 0x263e4c78ac8939f 0x11d456ac0e502e5 0x16cc2c484e109f6) (w 0x2b5e24586790326 0x1bfc568859915a5 0x64c56b89cd0812 0x19e4097813d0d62)))) (q (q (q (w 0x2a4c245849f1312 0x12c434a8ac9086a 0x263c2538a570e06 0x10d44c48a92939b) (w 0x1bfc2048a0895a3 0x2b445644a098a1a 0x263c25389cd133a 0x1fcc37f498f94ae)) (q (w 0xecc4be8a890a1a 0x1c0c37e83eb0a12 0x25fc2dd47f388da 0x1c0c2998a11094e) (w 0x27361ee838692ff 0x165c4b7839513d2 0x1fcc4bf86ff0b76 0x1804508843508da))) (q (q (w 0x295c56486fd0bf6 0x10d455d88068fe7 0x16ec564897f9422 0x295c4c787f30b2a) (w 0x1bf42e489568fe7 0x263e4fa86fc92af 0x27d62cc829f0b19 0x255e3f989570e05)) (q (w 0x2a265498ad1159d 0x14ec14482ed13cd 0x26a42b685730cf2 0x102420586ff0cb6) (w 0x16f426784d3080e 0x255c2ca8477139e 0x273e37e854f14ae 0x1bc417a89650cf1)))))) (q (q (q (q (q (w 0xb6c15c8a0113ce 0xc4411d8a090b7a 0x273c253899d0bda 0x255c37e854f0b2a) (w 0x11742c449cf94ae 0x273c37d84e10716 0x255c2ca8a890dee 0x11763f98a5708ee)) (q (w 0x279c50082ed1479 0xc4455a83608fe7 0xbcc3788a0305b6 0x1bdc267847d0cf2) (w 0x16fc48f840912fe 0x16542dd881f0a12 0x207e4ab8a5708ba 0x2ad44bfc53b0bd5))) (q (q (w 0xae453d49cf8fe6 0xe1c29c899c9407 0x28f621888071413 0x143428c84e10b12) (w 0x16542dd881f0dfe 0x207e52b845d12ae 0x26742f6823b143d 0x247c2df881f094e)) (q (w 0x295c22e89570b2a 0x207e002810288bb 0x171c4abc9af1445 0x1bea50fc7030e02) (w 0x1bf42a6884f0a1a 0x257625c895c9447 0x1c0c2e38a2312ad 0x257453649578e02)))) (q (q (q (w 0x1bc424687d3070e 0x134c4d489810cf2 0x1bd41fe84010762 0x13fa4aec47708ba) (w 0xf644ae4a578732 0x1bd452b856d13ae 0x153437d84e508ba 0x257650f884f0dfa)) (q (w 0x196c24681a30cf1 0x25742088419070e 0x213c37d8ac71362 0x255c37e8a1f0a9a) (w 0x260a4abc45d0dea 0x27524aec3fd0762 0x29b24c1c06b11aa 0x201c1c389b1878e))) (q (q (w 0x26aa4eac48f091a 0x26bc4ea867908ee 0x255e4ab845d0dea 0x1e661cd879908e5) (w 0x26be1c1859f101d 0x1b224eac447070d 0xe1a50fc0870102 0x11f44d54a7b8b3e)) (q (w 0x24d623e89349357 0x27fe37e85cd13fd 0x26c255dca2b070d 0x201c55d8acf870a) (w 0x139454785130a1a 0x27fc5118a8e95a3 0x255e4ab870109ca 0x27fe4038a2d070d))))) (q (q (q (q (w 0x288e37e85cd0dc5 0x1c0454089570df6 0x1e64506840292af 0x271421b83990fd6) (w 0x28b60978982941b 0x1002540ca7f0941 0x34c50b4ad38096 0x2b5e00f81f0942f)) (q (w 0x140f84ad98806 0x8141cc8ad895b7 0x2b761028ad695b3 0x126a56fc0db01ad) (w 0x1b8c37d4ae187ee 0xcfc19d89e695c7 0x99c135861c95cb 0x12ec1a085ec84cf))) (q (q (w 0x2b942f6426b8d2a 0x262e4c586f095cf 0x26a4506848b0cf1 0x1bb42d7895295d3) (w 0x117437a8ae90df6 0x254a575c6fd0b92 0x1bf42e486ed0b62 0x133c2038aeb0dee)) (q (w 0xe1a575c70309a6 0x104c20b848b13c2 0x26a4574865b0cf2 0x8f405949e1933e) (w 0xf0421c85eb143e 0x203c2c487f3156a 0x13842df85bb123e 0x19e4574865b0916)))) (q (q (q (w 0x6244d48407081e 0x117437a84d3099e 0x255c57585950dfe 0x2ad61ef8a168fe7) (w 0x262e1a683551315 0xd62574c3d711e9 0x9ae0b8818f04d6 0x1fbc1c888071575)) (q (w 0x29740448a1d0806 0x1bd44c5826b0d62 0x101c269859508ba 0x1bfc267840f0cb6) (w 0x124c4ed899c84d7 0xffa4edc595078e 0x35450f89db0f4a 0x16b42c4858b084e))) (q (q (w 0x196c13586fb09c2 0x1bdc2678407081e 0x1bd457585950fe6 0x9ae37f895708ba) (w 0x2a92267c9f90df9 0x1ac40c786950976 0x1fce50f80890876 0x27e62c680d1093d)) (q (w 0x283420389e109a9 0x1bd423b8ac913c3 0x2836534895308ba 0x263a50ec5970b11) (w 0x1c0c506878b12de 0x1bd24c7c26b12ae 0x9ac23b845d13c2 0x264c37b896f12ae))))))) (q (q (q (q (q (q (w 0x201c50185ec93c3 0x144c30385d10dde 0x11dc48f85bb0b7e 0x255c4c7859504d6) (w 0x27864f0884f0dfa 0xee42c489db07f9 0x278440784e10766 0x1bd44c785950b76)) (q (w 0x9ac23b895708ba 0x263e1ec856c84d7 0x276e208850d0fd6 0xe1432d841913ad) (w 0x278633c84910346 0x15b437883d91381 0x123420c83ef070e 0x134c4cf89e10cb6))) (q (q (w 0x26b422e86f5158e 0xe1a4e0c26b0a1a 0x123424784191286 0x26a44cf86790cb6) (w 0x26b422e86f509a6 0x22462088890935b 0x26b613589c11359 0x265c4e2858114ad)) (q (w 0x14644eb49c18a1a 0x25ba4f0c387082a 0x255c13589ad1382 0x23ea501c45d0dea) (w 0x172437148fb882a 0x1bec50186e38dfa 0x1bd413589571382 0x280e4d6870308ba)))) (q (q (q (w 0x275c2cc82071595 0x265c2e1856d0ae6 0x17245718a0d8a1a 0x1c0c37b89930dfa) (w 0x26b45018977158f 0x2b8a4d6c26b12ae 0x11dc37e85c91382 0x1bb42d7845d0dea)) (q (w 0x11dc4e086fb0e06 0x11dc563845d0dea 0x1bd44ab89ad136e 0x2ae24d6c26b08ba) (w 0x26a42b885eb06d2 0x2a4c33c84110a72 0x250a4dbc4770916 0x19e24e0c381146e))) (q (q (w 0x15ca4d5c48f1356 0x14342de8a03840e 0x14ec15984e113ce 0x24142f6858d0b12) (w 0x27041c3844b0886 0x25dc2ca89b708ee 0x11dc4db86f71356 0x25de22e86f50b2a)) (q (w 0xe1c4ce84e1122d 0x14644cb841112d6 0x134a4d5c5950b76 0x16542df891f139e) (w 0x8cc2f549b792ee 0x14e44f389c18ae2 0x29242c583870562 0x265c48f85bf09c2))))) (q (q (q (q (w 0x26ac2ca85bb0a32 0x279c29d89c0939f 0x1bdc23e867905da 0x247c4d589b7139e) (w 0x26b42ca89770b7e 0x117437a826b12ae 0x255e1e387ea84d7 0x275a4bbc2b30549)) (q (w 0xa842c6498f931e 0x7c4f386c90b3a 0x15b4282853b1092 0x10444f049ab8a1e) (w 0x254a4d6c9df141a 0x25ec56c49b78b52 0xe6452b85070a12 0x213c2e38a2492f7))) (q (q (w 0x28362868a56939f 0x275a51bc5a70df6 0xe241e384f50a12 0x1bea524c4030802) (w 0x213c4e7853312f6 0x117437a86fd09ca 0x25ee38186ff0e02 0x1bda4e7c39d0809)) (q (w 0x1c042e3897b136e 0x283457149b78e06 0x28dc37e87030b8e 0x283622e86f50dee) (w 0x19e454c848d1361 0x2a3c1c4893f01d6 0x1164272850d09fe 0x9ac25387010b52)))) (q (q (q (w 0x1394506845d0dea 0x171c5718701136e 0x139450685a90dfa 0x26c638089b70e06) (w 0x26c423b8aa315c5 0x1bf42728a0d0b52 0x1c0c38085c7136e 0x16a42e389529363)) (q (w 0x235420a8816936f 0x25ec2158437070e 0x4f425083c7093e 0x12c434a89b10d62) (w 0x1c0c22e86f5094e 0x13944f5481784d6 0x129c40b86f7136e 0x9ac38089b10d62))) (q (q (w 0x15342eb497b8e06 0x129c37e85c709ba 0x25ec37d45d784d6 0x205c37b85a90bae) (w 0x1c0c38089b10d62 0x1b2456a88de8baf 0x4bc09e81410d62 0x129c21a8827093e)) (q (w 0x117437a84b10d2a 0x205e13587030bae 0x10ec552497b9592 0x26de1ce85049363) (w 0x105428789990a09 0x10c43648387073a 0x128424f83cd078e 0x4bc4c184029333)))))) (q (q (q (q (q (w 0x26640a286c9073a 0x175c4d8897b099e 0x129c38184b10d2a 0x1ea422e86f504d6) (w 0x1bec2d686e2899f 0x1c0c40b86f7099e 0x26641e289d8899f 0x117437a87030942)) (q (w 0x172c4d6895292f7 0x77c4bd81470dde 0x1bd44d8857709da 0x1c0c258869508ba) (w 0x1c0a0efc26b094e 0x264c0ef86fb0dc6 0x11dc23d86330c46 0x175c40b86f7099e))) (q (q (w 0x1be438184a9095a 0x27120efc26b0de6 0x133e1cc8473019e 0x188e06980cb1291) (w 0x170a319c5930af9 0x1be628a86e385ea 0x101240bc8f303e1 0xe1c1e387ef145a)) (q (w 0xe6440b842b086e 0x141c56c82050772 0x77c1cc84e514ae 0x2a5240bc45d0dea) (w 0x21240f848f38722 0x13fc280839d07ee 0xf1c4798abb0a1a 0x129c27284270936)))) (q (q (q (w 0x117437a81df04d6 0x5d40a486b092a7 0x25ee035812f1306 0x13942838add09fd) (w 0x1e9422e86f50806 0x1c0440b86f70b52 0x2b423d2c7a912a6 0x77c40b87a508ee)) (q (w 0xe1a3d2c45d0dea 0x169c511481787be 0x1e9638087a50df6 0x9ac2538a891421) (w 0x26224a9c1df0f4a 0x8ec2a087ef156a 0x16544ce89838bda 0x260e4c185e89327))) (q (q (w 0xf1c3f78a170935 0x10ec4bd849e935b 0x100c423865b143e 0x129c4d683870722) (w 0x1bd43d281df04d6 0x260c2cd87a908ba 0x77c13584a70dfe 0x1ea622e86f50f4a)) (q (w 0x25ee18380d112ed 0x285a4c1c49f0b1a 0x10ec1c38999082a 0x17b429c89830862) (w 0x16044d549838bd2 0xff420184ff079a 0x26b41c383910a1e 0x260c2cd88910b36))))) (q (q (q (q (w 0x77c13584a70f52 0x1ea63d2845d0dea 0x11dc2ca89971325 0x129c22e86f50f52) (w 0x1ea63d281df04d6 0x1bf42c5830313e5 0x138413584a70bda 0x77c3d286fd0a9a)) (q (w 0x1bec4a986f70b5a 0x77c3d285950f52 0x1e961c9840283bf 0xc2437785d105f9) (w 0xa4c2a087ef025e 0x17b42c583110476 0x1bf422e86f50bd2 0x10cc55247a98b2a))) (q (q (w 0xf344f14953870e 0x1bda4c1c4010806 0xfdc36487af13a6 0xe1c218849b104e) (w 0x1bb44c18413082e 0x19e44cf865b143e 0x1a544d881df1352 0x213c53484a70962)) (q (w 0x117437a85d704d6 0x23544c649938e06 0x10644d1498d943e 0x26c44c689831326) (w 0x1c0c25886950bae 0x1bd40ef826b094e 0xe6c4b9499388ba 0x1bf41e685c90d92)))) (q (q (q (w 0x26c44c684010806 0x1c0c25886950bae 0x1bd40ef826b094e 0x264c3c586fb08ba) (w 0x16b43d786f692e7 0x209c1fb86c90c0e 0xe1c2e484310936 0x196c20984170dfa)) (q (w 0x26c40ef89a90cf2 0x1bd425886950bae 0x9ac253870308ba 0x267c37e854d12e6) (w 0x1bee4c986fb03be 0x2e421889b31495 0x1b241c9801b070e 0x100420183cd078e))) (q (q (w 0x196c0c486fb0832 0x175c4d8898d133e 0x1a5422e86f5094e 0x77c13587030962) (w 0x196e3c98a448baf 0x17a42f683450a81 0x104c20b83870b36 0xe444a989828df7)) (q (w 0x173451389538806 0x129c4d686fd109e 0x175c22e86f504d6 0x5bc11e854092e7) (w 0x6243e983411472 0x26a433c838701be 0x3d41e686c8931b 0x4f40c38a5d0942))))))))) (q (q (q (q (q (q (q (q (w 0x263437883590332 0x6244b98413082e 0x1bd44d486791316 0x9ac25385d708ba) (w 0x36450d497383be 0x260450f86f10282 0x9ac25389731303 0x26a433c85d70312)) (q (w 0x25ce22e86f503be 0x1bec4c184e10f51 0x25cc38089b10fe6 0x259c34a845d0dea) (w 0x9ac25381df0bae 0x1bf44a98ae28df7 0x26023d4c45d0dea 0x1a544d486790312))) (q (q (w 0x25bc3d447f392ce 0x1bf42e887f312a6 0x262c20c86ef135a 0x1a5422e86f50df6) (w 0x129c0ef85d712ce 0x77e0ef89a304d6 0x9ae1c7843908d9 0x2a7a22ec33902c9)) (q (w 0xe3c23645d78aee 0x129c2684695886a 0x1bbe2d085be89a3 0x1bee28d85b315cd) (w 0x279c57285a10bd9 0x15b42b9853b050e 0xf8c2f546fb8df6 0x146c2d9838715ca)))) (q (q (q (w 0x16f237ec44b077a 0x15b42f0853b1402 0x184c37886fb0dfa 0x182c381860f0dfe) (w 0x17b429c8a7a8df7 0x146428d8ae50bde 0x279c2d085c48dfb 0x15cc29d82871402)) (q (w 0xa0455847a98ada 0x1fce57285710bd6 0x178429d8a010b7d 0x1ea428d86fd0fe6) (w 0x1bfc30986f10df6 0x1bee30587030c1e 0x1ea62f7893315c9 0xe1c500844d0b79))) (q (q (w 0x1bf43d485390a76 0x184c37883b70f0e 0x182c381860f0dfe 0x11441c347a98df6) (w 0x1bf457283dd0bd6 0x1bf61dc85650a36 0x2b944f385a10bd5 0x1fce2b789330502)) (q (w 0x1fcc29d8a010b85 0x1bc437d87a90dfa 0x1c0c30786ff0c26 0x1e1c2dd46f18c16) (w 0x17a237ec5e90df7 0x17842dd46ff8b66 0x1ea628c856d0e07 0x15b20efc6f103bd))))) (q (q (q (q (w 0xb52378c38707c6 0x271c4ae47f381ca 0x15b24a9c3e31267 0x24ba37fc5390dfe) (w 0x25be1c389678886 0x16924b9c2f10b85 0xf6c0334981889a 0x8c06781c89307)) (q (w 0x256e4ad84a09317 0x2636389854f0e15 0x9224c9c1390d99 0x211c38a4999842a) (w 0x268e25889ca933f 0x10dc23a83fb0949 0x26ae24c84049353 0x1e724d6c8df0736))) (q (q (w 0xe6c23989b38886 0x151447349cb91be 0x264e09d899291cf 0x276623e84c309ad) (w 0x21ea4f1c26d06c5 0x9841b1487b8b92 0x4d409b800293d7 0x27ce20d881c8007)) (q (w 0x170a500c5a71431 0x24ee49c893b0422 0x2836007800d0d99 0x1412508c54f0e25) (w 0x1bb43888a17849e 0x1c4c42685510a9a 0x211a50cc3b1077a 0x22c359865d032e)))) (q (q (q (w 0x1bb438586050fae 0x1c5438584030a96 0xedc1d884771432 0x94452a47d79422) (w 0x110c4fc4251803e 0x141a4fcc44b089a 0x1544376840304aa 0x1534388854f0e16)) (q (w 0x15c2508c4e50e26 0xe1c1ec8a1984a6 0x24c3668a1113f2 0x1f5c1fe8403009a) (w 0x151438a85510dda 0x27e6389854f0e16 0x1c2a508c0091419 0x110c2c44a1b8aa6))) (q (q (w 0xd5c3594a1f889a 0x1c1c3ca86b29447 0x25b2513c34f06ae 0x101c30285f708ee) (w 0x151438a84190cba 0x1c4c2a7870b13f2 0x1c4c2a886ed1446 0x27e6047840492db)) (q (w 0x10042038477144d 0xacc2f64a27811e 0x289e1e68a26945b 0x289c37685510e25) (w 0x28de4af8718944f 0x28e627e856704ad 0x6ec01c82b90245 0x9dc13d827d141a)))))) (q (q (q (q (q (w 0x14ec1138a390ae6 0x19ec51b89050bda 0x1acc34b8955031e 0x4bc0a481410ffe) (w 0x18142fb8477093e 0x151438a85510dda 0xe7436683990e1a 0x289c389854d0e22)) (q (w 0x113c4b683f707f6 0xf1c1c38443089a 0xe1c22188bb0fae 0xe7436687d7078e) (w 0x25b4389854d0e22 0x34c24d4955944e 0x1b344aa8a0d8942 0x1c4c2a68711073a))) (q (q (w 0x27a24aaca2712da 0x1f5c4aa8787100e 0x153438885450e2a 0xd0c2f647d78e26) (w 0x25b60f5850092ab 0x100a3ebc7d71319 0x184c30349e9812a 0x2dc1048938944f)) (q (w 0xce45084a378166 0x3140b74a39867a 0xf044a340c582d6 0x17ba522c0bb0422) (w 0x7d2525c233046e 0x2043664a55840a 0x1edc55e4a5d810e 0x16642c54a698d9a)))) (q (q (q (w 0x8cc2b84a95853e 0x5a411c8066953f 0x23ac3664aa582ce 0xbbc5084ab18196) (w 0xe441c34ab585d2 0x2a4a55ec7ef1573 0x2b1e44e8837078e 0x1424208889b0d85)) (q (w 0x141432b88b9070e 0x21c049842b0f7a 0x21044bc801d003e 0x1fac1cc84050092) (w 0x131c44e88370c46 0x92c0f388aa8c47 0x22e420886c304c6 0x21c04983870cae))) (q (q (w 0x25d420287bd00d6 0x10ac31188390c0a 0x2274263839b11be 0x227c363489b906e) (w 0x180c2fc88e70af2 0x67c348489f8bfe 0x1e1c44d84a09157 0x20dc1cd847312ea)) (q (w 0x23dc570489b913a 0x21ec45e4ac988ea 0x21040a886b5063e 0x32c4b886c70d22) (w 0x129c225880714fe 0x1b0c2fc849b094a 0x22741c3842b1592 0x2b1c2364ac9906e))))) (q (q (q (q (w 0x227456483f71597 0x106441b83870856 0x2b2644e8413082e 0x1274568c0cb1081) (w 0x2b7610c852a95b3 0x5441f486b50a62 0x2b862ff8605092a 0x2b2444e80810801)) (q (w 0xe6c04383fe95c7 0x1a4442a88bc95cb 0x4bc0a781410d6a 0x22bc45c86c7094a) (w 0xff4200838f0116 0x20dc564889d086e 0x2b9c571884095cf 0x2b2444e883715ca))) (q (q (w 0xe6c043840295c7 0x32c563847095cb 0x2b245728841086e 0x227457183cd106e) (w 0x2bae403849e95cf 0x292630186051491 0xf1c1c38919107a 0x2bac1cc883909c2)) (q (w 0x10dc201838f15ce 0xf345648ae51082 0x2b9e41b889d15c6 0x32c53783c70ff1) (w 0xfec23a83c708da 0x2b94420843715ce 0x2b8c1e688371592 0x179c1874a6f913a)))) (q (q (q (w 0xa0c2b68359044a 0x127c42683bd0516 0x32c0668a6f15d6 0xfec045846d08ea) (w 0x2b94420843715ce 0x2b8c1e68ac9106e 0x2a4c2364a6f913a 0xf1c576c83715cf)) (q (w 0x22741c7889d15c6 0x18143f64aef906e 0xf0a3f6c5ff0c06 0x2102578c5091526) (w 0x2bbc21b8af395ca 0x22741e68ac9106e 0x2b2c41b4aef95c6 0x32c24184709597))) (q (q (w 0x127c565839b1082 0x2bbc1c388070856 0x2b8c1e683c7106e 0x2a4c2384aef913a) (w 0x2bde21b8af58196 0x2bdc48c883d126d 0x20e42708841070e 0x20dc1cc839b071e)) (q (w 0x22741e683c7078a 0x29bc3618aef0d8e 0x2b9a41ccae3117a 0x2b2441b8af3086e) (w 0x2b8c44e83cd078e 0x2a4c26748399072 0x20dc4bc8ad894df 0x12424e4979913a))))))) (q (q (q (q (q (q (w 0xf341fe84050f0e 0x2b243c389789593 0x11d457683c707fa 0x25e644e883708da) (w 0xc7c43d8a190d85 0x1b1c2fc814f0d6a 0x1a4447b84a7117a 0x22744bc838f14fe)) (q (w 0x25c1f184a5106e 0x23dc2258401070e 0xe3c41c84690936 0x20dc4bc839b1082) (w 0x32c2524a19913a 0xe6c4208a1908e2 0x286641b889d12f2 0x13d42848a9b0b75))) (q (q (w 0xe24301860508d2 0xe1c48b883d106e 0x129447583dd11ee 0x25e41c784ed09c2) (w 0x13d650c8837113a 0x209a26cc47709b1 0x13d644e8a1909ea 0x20f452484ed101d)) (q (w 0x1384225891708a2 0xe1c1fd83f709da 0x25e427a838f078e 0x127a1fdc89d106e) (w 0x21041e383fb15ea 0x25e41cd84f5079a 0x203a1fdc89d106e 0xff227ac8ed1566)))) (q (q (q (w 0x2564498480f882a 0xe1c1e488eb0942 0xe6c1c788410f7e 0x13b430186050712) (w 0x10d441e842b086e 0x256644e883707f6 0x22741fe83c713c1 0x10ac44e89591122)) (q (w 0x2a0a4acc83707f6 0x226a4bcc3871526 0x12c443d4a19803a 0x51435a8691063e) (w 0x119c44d884102a2 0xf1c1ee84a109ea 0x22742fc89790702 0x10d421584370d8e))) (q (q (w 0xff244dc6c3106e 0x27424bcc89d078e 0x20e432b840f0bf2 0xf3442049d18a66) (w 0x2744578801907fa 0x25e41c38a9308e6 0x10dc276889d1136 0x1b0c45e86c70856)) (q (w 0x226e1fd883712b2 0x226c1c7846509e9 0xfec21a842b12b2 0xfee276889d106e) (w 0x195c45c82631159 0xadc15444f59072 0x1bf42f2830f1137 0x1b0c13184f50f6a))))) (q (q (q (q (w 0x12841c384150772 0x23c02488b90fde 0x1ac50c88410096 0x18141fe8405080e) (w 0x22f441c8657113a 0x20dc21a842b086e 0x98c44f404b87f6 0x101c3df83df0d86)) (q (w 0x1284022842715c2 0x1b1445e88390cae 0x21042768435107a 0xfec40384370736) (w 0x2274025838f070e 0x95a27ac8370856 0xd1c0ec823303ea 0x17a42f7834f0b42))) (q (q (w 0x13d445c88eb07be 0x13c0248151028a 0x210440383870942 0x2274025839b071e) (w 0x10ac21b83fb09da 0x1fb445e404b906e 0xfec21a883d0d8a 0x20dc02584930932)) (q (w 0xe6c56884708097 0x126c24f8acb158e 0x13e44e8837104e 0x23fc201801d1049) (w 0x13a0fac38f082a 0x227441b81f5100e 0x90402583fb1072 0x2b2c1c78aba83eb)))) (q (q (q (w 0x227441b849b078e 0x136227ac04b07f6 0xe3c348846d033e 0x13d425388070976) (w 0x17e40fa86c3081e 0x20e432b889d106e 0x1b0a0fac04b07f6 0x1e7412988cd109a)) (q (w 0x12cc1c7846d08ee 0x13c0d384a7100e 0x7d445c834f0da6 0x227441b83fb0096) (w 0x1b0a025c8390cae 0x262c239404f916e 0x141c54981f588da 0x12c35f839909ca))) (q (q (w 0x22741e683c7106e 0xfec549877e87f7 0x12c35f8399078e 0x12721fdc837113a) (w 0x7c3c38841086e 0xe6420287eb03ea 0xfec311889d106e 0x141a26cc04b0d7e)) (q (w 0xe6426c84f589ca 0x1afc31188e5113a 0x136641b83fb0096 0xfec31188e509e9) (w 0x12c35f88370732 0x23ec02744f5913a 0x1fac25083dd070e 0x18141cc840500d6)))))) (q (q (q (q (q (w 0x22e431188390cae 0xfec20284d9011e 0x12c35f88370732 0x13e27a81e1113a) (w 0x13c2158ac91389 0x12c35f839909b2 0x14ba025c89d106e 0x131c025404f8432)) (q (w 0xfee1ea841e8097 0x13662fc82e306c1 0xb8c16a44f5862e 0x1ed606681cc8c47) (w 0x129425084451399 0x164452c85888fdb 0x1f2e3e58402906f 0x11d241cc8830da5))) (q (q (w 0x10d42c8483d9202 0x162415b85909083 0xa942c8489d886a 0x188a44fc435113a) (w 0x52446046238c06 0x1fe2456c04b0296 0x9b43dd47f990c6 0x22f61e7849c9173)) (q (w 0x7c2466c3570095 0x81627f8507040a 0x13d2480c3510095 0x180c16b419b8336) (w 0x25e61e2852e92b3 0xd8a4e6c09110a1 0x23fc3fc49d18bf2 0x292621b8a1988e2)))) (q (q (q (w 0x12a541c3950409 0xef428241838306 0x242e10c890a9537 0x20c332825f0492) (w 0x233437a806b0c0a 0xd5438f83510da6 0x21e2559c4c50096 0x1b5403e86651216)) (q (w 0x130c3a5806b086e 0xd4436988cd0dea 0x131402583550e3e 0x13143a58a191566) (w 0x12c0c281830986 0x1a1407f86768307 0x242e1cc850690f3 0x23446a88570021))) (q (q (w 0x215e02580910112 0xe246ac1850095 0x122c239812b071e 0x440d3885705b6) (w 0x2443f881d30112 0x1b4a3f8c04b011a 0x60c3f88ab386a2 0x23433b88d50096)) (q (w 0x1fc602581830122 0x97c30287b30eb5 0xf1c3f683fc958f 0x2b1c4084acb8702) (w 0x1b4c4d481e90cce 0x1fc40a4835106aa 0x60c044806b0986 0x21923f8c8d50096))))) (q (q (q (q (w 0x199c38686d3112a 0x5244d4835103d2 0x12c0c180890986 0x7a63f8810d11aa) (w 0x1b3436982e310ad 0x12c048808d06a2 0x1fc40f480110346 0x60c04680890122)) (q (w 0x10ac07141838096 0x19dc245838d024e 0x228a0f4c2db05c6 0x19040eb81e90342) (w 0x4aa0f4c6cd0d9e 0x1a0c24584730036 0x68445182db05c6 0x26b4445871f0d3e))) (q (q (w 0x4f41aa84c503d2 0xd4436981870296 0x16f20f4c04b0306 0x76c16184110a42) (w 0x123454c80e31286 0x6c1c9812b0246 0xb0c07147f1873a 0x2a6409385bf08aa)) (q (w 0x1fc4201840507aa 0x4f41a882db112a 0x61c0a587d5112e 0x228c02584c30e1a) (w 0x7a440886a10342 0xd441aa813d0da6 0x60c261804b030e 0xd5427a881083d3)))) (q (q (q (w 0x12c559819d0096 0x12c1a888948fe3 0x79c4ac48578986 0x219637b892b0eb2) (w 0x11240b4831109b1 0x219453f8387093e 0x100c56586d3034a 0x1fc4350813d06a2)) (q (w 0x8c012868510ae 0x3940c1804b01f2 0x1fc626188cd112e 0x101420083af0fd9) (w 0x21961e6814b10af 0x21943ea87f10e19 0x60c261804b112e 0xd4441c47f183d2))) (q (q (w 0x18d436681e70c06 0x21940e481cf0a0e 0x13d453f86409073 0x1b4c367849f034a) (w 0x11ac1a883550302 0x21e40728839071e 0x219436684c301f6 0x40443286c90202)) (q (w 0x79c28288d08d93 0xe1c1de895903c2 0x11b424f88630896 0x40445686f501ca) (w 0x1a0c1a886d305c6 0x1b2444580fb098a 0x12c3f888cd0306 0xe541c3483983d2)))))))) (q (q (q (q (q (q (q (w 0x20e4270845110cb 0x227c2c6849f10c6 0xa4c14c8889086a 0xd54369871f0c46) (w 0x22b4445868306a2 0x1fc407d81010d92 0x233402581e901ca 0x1d820f4c183098a)) (q (w 0x136435083190976 0x1a1424f81a509ea 0x33c36988110e1a 0xd441aa80ff01ea) (w 0x60c0f48149030e 0x8120c1c4c30096 0x6bc36941e98732 0x60c0bd804a835f))) (q (q (w 0x13d6131865e89b3 0x188e0c1817d0095 0x1012364c5090abd 0x27223f8c40111b6) (w 0x5f40c1483984c2 0x23a43e5894882fb 0x11943ce47cb8732 0x139c43a48a38886)) (q (w 0x137427b44e786ee 0x21d61cc850489ef 0x228c456c8e3070d 0x1fc246aca190856) (w 0x136431188d5078e 0x188e3de87ec89b3 0x15c402a822d0445 0x23341c383e307ca)))) (q (q (q (w 0x12c1aa818302f6 0xef41d984728fe3 0xe04549847291ab 0x1284252842b0fe2) (w 0x12c0c1817b0c46 0x242416d85c291b7 0x15cc12c88db0762 0x1b4c0c487f111aa)) (q (w 0x129421584a106a2 0x12c0c1817b0c46 0x1a0c12c89c88fe3 0xe5c46a87af0ae6) (w 0x9643dd48d58702 0xe1c44683e30ae2 0x1fc446088d5100e 0x17e4262871f0ea2))) (q (q (w 0x1b4c44583550312 0x129421584a106a2 0x12c0c1817b0c46 0xf2c36a462389b2) (w 0x141c51f839f070e 0x24340f081e711a2 0x122c34147f1919a 0xb4c16d82e30b7e)) (q (w 0x15f426d85930fe2 0x180e2ff86030afe 0xc5c34181a90d3d 0x1d4414c86028fe3) (w 0xd5431184c50e3e 0x109c1a886d31116 0x286421a88890856 0x1364025818302f6))))) (q (q (q (q (w 0x20e43f883628c07 0x131438f82610312 0x60c44583550bf2 0x12c1a886d30c06) (w 0x136646684d9121a 0x1364301c1491491 0x5f6025817d0096 0xbea26cc5e51555)) (q (w 0x8428346238432 0xe543fc47f1803e 0x5f23fcc47508e2 0x5f60c1804b02fe) (w 0x1fde0be88cd0fed 0x222609e84bb0941 0x26ec21e84450941 0x223649584249117))) (q (q (w 0x199a460c3550095 0x6be1318261035e 0x1b4c0c1818913a1 0x1a1441c870c919b) (w 0x233418b86a10352 0x230440889010da6 0x12c2fc84c3035e 0x1fdc0be81830312)) (q (w 0x2306222843c835f 0x6bc0be84c30eb9 0x14ec06489be835f 0x17b424f85ef1186) (w 0x1d8435081ab0976 0x22041888319062e 0x3844df48cd8ebe 0x26c4223859d0a76)))) (q (q (q (w 0x12ec2f6849f0bde 0xc5c35081a90356 0x232c44a48d18622 0x17e41b1836104be) (w 0x1b4c3fb81830312 0x5f4025870d06a2 0x22561c988c68bf3 0x17e418c88d10ec1)) (q (w 0xf343ad8219119a 0x17fc3868857078e 0x5fc44b81af0fee 0xd5440883510da6) (w 0x5f4025818302f6 0xe1c2188aea8097 0x12cc5028aea82f7 0x130c025417d8706))) (q (q (w 0x5fe28685008097 0x2a6a0c1c29305f5 0x97c1b141af8722 0x17fe1d983a48bf3) (w 0x15ea369c3b10749 0x14642b647f789ba 0x184420687969023 0x18244b047978a92)) (q (w 0x1cc03d8656912f 0x1aec0378664918f 0x1ec0bb48c7918e 0x23363078a629197) (w 0x1824468c32713d5 0x1adc0cb866091ab 0x238e2d8893491b7 0x1aa2480c5491299)))))) (q (q (q (q (q (w 0x242639386c30266 0x1572486c6110ef5 0x2431b455d8c12 0x243674935801a) (w 0x18c24a6c00f001a 0x25660078009001a 0x24006800f0fd1 0x26fe1ef8542935b)) (q (w 0x4924e8c56f0ae6 0x10e441e4a058062 0x129443183ce907b 0x298e2ca85ea9493) (w 0x2c405c83e100d1 0x2ace1f185409557 0x1b02563c4db0a55 0x2acc2f64acb8a66))) (q (q (w 0x25c40814ab38bd6 0x9cc4ac4ad188e2 0x5142504ad984ee 0x2b8e2a5856295c3) (w 0x108621083810845 0x15ba211c385083d 0x21c3184ae7840e 0xa244ac4aed8102)) (q (w 0xd40924aef8506 0x14ec0ff895895e3 0xd92579c56d0ae6 0x253c1c34af58c26) (w 0x2be640385ee95ef 0x2a7a57dc50d0add 0x1440a94a9f8a76 0x168419885ea95fb)))) (q (q (q (w 0x2c0651386b695ff 0x2aa42b98519100d 0x1bee2b286fa9607 0x1ada582c04b1581) (w 0xbac560c6751582 0x16ec2de84771532 0x159c25385a10096 0x2bfc1f186fb1606)) (q (w 0x2b9a37dc5a11552 0x146c48f85c30bc2 0xbc417a8ac095cf 0x2b0623b804b094e) (w 0x15b2581c61309ad 0x1e1c56085bd0bc2 0xd82560c51b15ce 0x184c4b24ae78c26))) (q (q (w 0xc4435b867512cb 0x17b416d82f105ea 0x1afa583c51b0b7a 0x118427981e10a02) (w 0xb8c076860705ae 0x2a642e686bd0cea 0x14e436084e51526 0x184c362804b08ee)) (q (w 0x68452344618d66 0x17bc18883370d22 0x15ea230c61308c2 0x146c23044f39076) (w 0x11865608b070b2a 0x1ada523c5ab0d65 0x1b145238461069a 0x11865608b070b2a))))) (q (q (q (q (w 0x1404448882b0c0d 0x16ac02586130ae6 0x139435b86b30b9a 0x80417882070d8a) (w 0x170c36085950b3e 0x256428d8461123e 0xa6427944618df6 0x80428086b30d7e)) (q (w 0x164c28d85c309ca 0x1ad42ca86c50b9e 0x16543628a4708c2 0x16842dd44f3923e) (w 0x12f445086908df7 0x19d430981a50bda 0xae417582ed0d6e 0x16fc28c85a105b6))) (q (q (w 0x13cc4ac85a10df6 0x2c02279c4610d6a 0x1af42d685ed0676 0x12c2f485391526) (w 0x16cc360854d0ba2 0x2564403850d0d7e 0x118435a851b0a32 0x11dc58246fb89e6)) (q (w 0x19d417586b7094e 0x20ae2d085bd05da 0x13cc4158ac112b1 0x259435b482b8df6) (w 0x19d42de82db05e2 0x17a418885391532 0x20ec56e49658bda 0x2b6435f86b10a9a)))) (q (q (q (w 0x15cc57985010a62 0x25942ca84e50ada 0x1ac635a86c10ba2 0x11dc02581a71605) (w 0xa1c32b86b7080e 0x266a41dc6b115de 0xbc42de49658c26 0x167c4b286b71337)) (q (w 0x2a641c386750096 0x11dc41d856f0a72 0x256435883b7080e 0x20ac37d84f308c2) (w 0x17b415c85bc88c3 0x1bec41584610b42 0x13ce0d2891a88c3 0x127a358c41d070d))) (q (q (w 0x145428046fb828e 0x20ee06a82a49057 0x259635a85cb0d8d 0xadc2c280d50555) (w 0x11b41d9897c8557 0x2b6623e86889583 0x2562577c47d0d19 0x19a579c33d0672)) (q (w 0x17bc0228b0187ce 0x2962581c16902de 0x10b42388589019a 0x256252cc94f143e) (w 0x2742582c2f105d6 0x62c4d04b078a36 0xdfc00081c09343 0x142c32186450c4a))))))) (q (q (q (q (q (w 0x195a000c4e903f6 0x4b20e0c199034e 0x18405486259532 0x640568ab08c87) (w 0x2a62056c127025a 0x5940b780ad0972 0x5ba056c36f0c86 0x18450880dd14fe)) (q (w 0xda41b6827f050a 0x134454581688c87 0xf9c49944d1832e 0x2ba44a9493387b6) (w 0x1c54385893302de 0x11dc268840f0816 0x12c54c848b091e 0xa1c1408a1089a3))) (q (q (w 0x134406e899f1267 0x190c491865d032e 0x1acc1b4834f06da 0x2a64247847706a2) (w 0xf6c20044d18096 0x1ec49180b30e16 0x5d24a9c6ed00d6 0x1c2a4cfc18f0266)) (q (w 0x267c035807b13ee 0x2a6402584d10d2e 0xd44359834f0dda 0x100a268c34d0e0a) (w 0x254c38582851272 0xdb4035807b1246 0xd44359834f0dda 0x4cc0c581749273)))) (q (q (q (w 0xd3438283510d66 0x254e26889390cf6 0x27de38a84090e15 0x4bc25083db02d5) (w 0x1a5c0c98a7f02ea 0xdb41c0893912a6 0x19ec1a886b306d2 0x2884386495389a2)) (q (w 0x19ec4a981931526 0x28861a886b309a2 0x148406888510399 0x113c2de8169058a) (w 0x28dc0238387089a 0x100c2008a110762 0x1c2c145827f050a 0x2884035807b1246))) (q (q (w 0x1bb41b4836b06da 0x13441a886b3069e 0x1e74385452192a6 0xd3c376806b00f6) (w 0xec40bb83510d66 0xd44359844b070e 0xd344a287049443 0x2a4c38680eb0326)) (q (w 0x148434b83510d66 0x1c3407581931442 0xd4435989531526 0x5d2268c4d10cf6) (w 0x190c097865d032e 0x12444cf869702d6 0xda41b6838507c2 0xd3438283510d66))))) (q (q (q (q (w 0x5da290c3b70f0e 0x2a6433d80eb0326 0x12c268870d0a42 0x1a5a290c3510d66) (w 0x64c0b781730266 0xe1c33d844f01d6 0x1c2c05584131532 0x1c34290807b1246)) (q (w 0xd3c376836906da 0xedc3c3834d0e0a 0xd44359804b09a2 0x248c209870a8a43) (w 0x135a321c6ed00f6 0x64c2f787190c16 0x122c549867b07be 0x134420387870a42))) (q (q (w 0x1acc1b484770096 0x183c57144d186a2 0x1c5437684070a43 0x14241a782590ad6) (w 0x254e1b584d10b86 0x267e32e840f15c5 0x9642d18a1104fe 0x267a510c60f0dda)) (q (w 0x1c5430786ed04b2 0x16645008716933f 0x152c1a687051422 0x1c54307834f0dda) (w 0x9fc4cf4a8b8e22 0xe1c2898a8b133f 0x16fc1a787151442 0xdac2e1820b0a12)))) (q (q (q (w 0xe1a510c4d10096 0x288449985190b46 0xdac26885c30b7e 0x182c2e58a249443) (w 0x1c4438c87170aaa 0x24cc28685a10b32 0x29fc0b449338dda 0x5d409781330d2e)) (q (w 0x3944a28696944b 0x24e43858127015a 0x1bb41b48a2500f6 0xa441618a210702) (w 0x12c499820b03ba 0x16fc2e1836d12a6 0xd34382836b09a2 0x24e61a783510d66))) (q (q (w 0x1c2c097807b02f1 0x49c056816501ca 0x64c34b867b00c2 0xb0c1488939031e) (w 0x82c510836903ba 0x170c1b6804b1266 0x1c141b584d10b7e 0x1bb41a886b3069a)) (w 0xad869e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,123615100291544634567647238),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,6612337908430164117279736798462024),(37,95),(39,36876296263881447094837295),(86,106115020234806),(98,8117414157133615882380),(172,121508115734677),(185,17594266632214),(189,1139544310079357082),(190,139102516641946),(191,132506655146150),(193,806211407535628330),(205,3505174140419878133785),(215,1040450824827379878),(224,86871082803233),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(239,11677712430),(244,8523413693780991524998),(248,95668787273862),(249,126456253759655),(250,972895730300936330),(251,126455515504774),(258,1040455772025503878),(270,2150183021712667094620374800023562),(273,102266259734699),(274,95669055742090),(275,102266125508746),(296,11879637135),(307,123616834470152191827386402),(309,8966090515553747280019),(330,16616688732438838669006218255830958086),(331,58337054090517623562469515),(333,11289920815357093109778),(338,102266662445202),(339,133053390684339),(340,133052988022930),(341,134704335896755),(342,133053390676114),(447,14499591248083033849922),(454,972895731106177177),(464,8560329705974331457736),(503,1085495067505336465),(509,941365585442832528),(528,131955422773392),(529,959381633421082768),(532,1522279351851835410),(555,73752592536779443454320793),(558,58337349238422802915295372),(560,1139543208419901470),(606,139103053611165),(615,1040450275608486035),(616,119309965074486),(620,1103514964445528253),(623,130306155094188),(624,1884387),(625,16242229475),(626,1982691),(627,245127845437653925773738852358),(633,553993337540452377),(634,6862837375892594237487),(635,35667554925223303713710118),(636,35667370426252419142180911),(645,1621353597059530792),(656,508963937866612783),(667,13429788193594314162220),(686,4612194985665668907088),(747,1135039611745673331),(764,4722659249833927507985),(767,1049465171377447046),(769,118208171524243),(778,14351864145614343323654),(779,8486466158039661658246),(780,14942159955973048975366),(781,14315123789751604543522),(782,15089887040847405711394),(783,14499591230488700059682),(784,1040450275608092807),(785,4501487472134567903279),(786,7527100332376132321416),(787,120956615057555),(788,14942313105852063088706),(789,4722875441310759247904),(790,11326598117525976858630),(792,711649014735487006),(793,9039454100151123722290),(794,1035908187906162790),(795,1089951383434608754),(796,15052993570294320398402),(799,1080944184179867760),(800,702641815480746012),(801,7711662356395339276303),(804,13318999609771288756258),(805,13466573562360965169186),(806,80273610948714),(807,562985691509096496),(808,391843406298734618),(812,62127709175822),(813,968386083359547545),(827,684627416971264024),(841,508942495175229478),(842,1094493471136932041),(855,43432789884945),(856,1085484072456257681),(868,8596759261230744305712),(870,80273610948662),(871,837749804301860922),(873,1035947225669755014),(874,927821796849270862),(876,963869287847886934),(878,396364600662482975),(880,423386198426705945),(881,127557845721241),(883,810746350761476242),(885,1135006073687965820),(887,139102717935797),(888,8892375600151817486536),(892,127008089907353),(893,120960373448861),(894,1139544861982916817),(895,9335137989768072790221),(897,1139541013423694040),(959,133605160050886),(960,864786795631353905),(961,62127709175878),(962,126457662546031),(963,14832836817),(964,113813011112078),(965,131956831797359),(966,4058499894839557218321),(967,4722659247634904252433),(968,932357836364963985),(969,119311441690777),(970,48383880863775),(971,508963937799643153),(972,972895730972352647),(973,119311240405195),(974,977397681265098894),(975,936862535705477262),(976,116562259992721),(977,954876934080757899),(978,936862535436583047),(979,4058747597217511890986),(980,9335137990317761495241),(981,4722875425365424463904),(982,508958440845156369),(983,968386083359498375),(984,131956831281259),(985,4058765613815044628494),(986,98416425255046),(987,1094477525801844870),(988,1085489020191482032),(989,4722929468561154244640),(990,118211527385238),(991,8892366588004559020166),(992,3468235601431167705102),(993,102266997989522),(994,139104596893867),(995,562985691509096479),(996,76472675527300427052957836),(997,1040449725315334286),(998,127557778735257),(999,139104530088114),(1000,134156593594569),(1001,12952387614),(1002,963850593868234838),(1003,14563532854),(1004,6973580914923319853086),(1005,105563720523806),(1006,105563317870616),(1007,105563586306076),(1008,119311240364231),(1009,105565599572026),(1010,86322065752122),(1011,1134987379708313724),(1012,864771402066083904),(1013,1040449725382910154),(1014,114912522731674),(1015,139102114128026),(1016,127008760782983),(1017,680108418677530674),(1018,118211795427475),(1019,36876591452328371157786674),(1020,1040449725516693654),(1021,864792845294567576),(1022,73753441105019577429360699),(1023,963857192078991494),(1024,117660630048832),(1025,117658348347422),(1026,138546787573847),(1027,16980353224),(1028,7969862722541807894664),(1029,134154848501913),(1030,139104530137272),(1031,1085481323207401670),(1032,132506990543049),(1033,6530723924975274491984),(1034,139104530219186),(1035,130306356682952),(1036,139104530268376),(1037,1049456368438526038),(1038,1139543210836205744),(1039,711652314142883979),(1040,65289927187888124550340744),(1041,121508719665298),(1042,62871780463815627174445190),(1043,120960373612683),(1044,131951999442974),(1045,127008760996006),(1046,113260301770782),(1047,1134992872366907451),(1048,8929061886975671803965),(1049,1134992875118403645),(1050,927847083804196911),(1051,1094498968359354514),(1052,38689795484593007452487705),(1053,116010960453811),(1054,73450730012249808406995078),(1055,116560246309013),(1056,133605831139506),(1057,7563885732483294199948),(1058,596757225119548087985425981574),(1059,508958440845213713),(1060,132505111175335),(1061,16107036775),(1062,132505715417264),(1063,16107552879),(1064,1040445877024571527),(1065,8375371309099063795786),(1066,4612167936026263920666),(1067,113813010727054),(1068,4501523500931586908186),(1069,37783433377478385054007338),(1070,132506721845357),(1071,972895731307823254),(1072,7084382987553988771984),(1073,14094540954),(1074,1040449725651321031),(1075,7933045819780329840790),(1076,36876591452328370553446455),(1077,65289669010057027776749704),(1078,128107333427404),(1079,113812742193233),(1080,4353949547791886106646),(1081,4058765613814977445902),(1082,1044962121573064870),(1083,977373487780929670),(1084,48060409819999336426815512),(1085,4722929494952654897212),(1086,936862532081139847),(1087,9039481125597648617532),(1088,4501523500931586908202),(1089,4353724365610353369110),(1090,797207507151323168),(1091,806209208243904534),(1092,139101778206877),(1093,73147908202978552159813771),(1094,8855477601807164031120),(1095,120960373448863),(1096,132505379938511),(1097,4058747597217444741134),(1098,1085481323139809415),(1099,4612217505313207337019),(1100,38689795687281930933755921),(1101,134706416214162),(1102,133605831139509),(1103,1094498968694898834),(1104,4722659249284775673885),(1105,977399330801049742),(1106,64987289904618694272794760),(1107,4353949547791953354790),(1108,644075223075119146),(1109,711654505246343185),(1110,7969961830324536705174),(1111,139102315430088),(1112,4058747597217511890958),(1113,4353683833214512390169),(1114,4353949547791953354774),(1115,4169459582458442948622),(1116,38690238422629056958955537),(1117,120960373448851),(1118,8117513261617339646090),(1119,139104060407989),(1120,1089992620221554834),(1121,1103514963975757970),(1122,58336906516558436010918024),(1123,927828394320977935),(1124,120960037634187),(1125,3468343696068628963350),(1126,508958440845598752),(1127,851250702679670816),(1128,38690238422629056153649181),(1129,9297875170711779197052),(1130,4612194960922563051549),(1131,1080959577744744497),(1132,1080943079768596527),(1133,864777999537930273),(1134,4058765613815044628518),(1135,968389382498336903),(1136,1040445877025054862),(1137,423386199232012313),(1138,133605092835482),(1139,4722929494952654798896),(1140,1040449725315760270),(1141,114363102093451),(1142,1135040162575352020),(1143,7084401006900636123292),(1144,7084252354570109820987),(1145,127008761307337),(1146,121510599164104),(1147,995413729243439254),(1148,134704738697416),(1149,1085485721589465289),(1150,936862535503847583),(1151,118211594494102),(1152,62129655578703),(1153,4058639506978097152017),(1154,139104060383445),(1155,4353895502396998934550),(1156,8855274911783164182555),(1157,1040455773166624934),(1158,1135039056150757441),(1159,16913006721),(1160,977398780709625990),(1161,535978939030700055),(1162,133605160050838),(1163,133605831188693),(1164,133605831123098),(1165,553993337540182041),(1166,134154848641193),(1167,16376332457),(1168,648548036309671951),(1169,783705503623798799),(1170,391830761847865369),(1171,562985691509047322),(1172,563017031550353502),(1173,127007620407462),(1174,1139544860908822701),(1175,120960373604556),(1176,1135039612819579088),(1177,4969787110420645040156977121419318),(1178,8929034874177625145458),(1179,563012083009732682),(1181,118760611709065),(1182,132506654998704),(1183,531473140380385302),(1184,8892375597952793968813),(1185,8486466158589753532616),(1186,3468253615829677219862),(1187,515043509127709532471063355532),(1188,1040449725517127830),(1189,936862535235395729),(1190,837768498281513018),(1191,133605831123122),(1192,3468343687822224572433),(1194,1139544860908757149),(1195,1040449725382910157),(1196,810742502202261534),(1197,7453178230496327041056),(1198,8486479672687237652682),(1199,4722929484506018873373),(1200,4722929497701635309627),(1201,55616491349509745386070151),(1202,1135009371282956318),(1203,990911229328998604),(1204,596756919124425909152732643360),(1205,1099010816136118481),(1206,1044962122311000233),(1207,990911228859220168),(1208,118761685926023),(1209,127557845917865),(1210,114363102478471),(1211,103916332540050),(1212,7489927593560938135594),(1213,12685041819),(1214,8486475169637500305608),(1215,1139544862318100653),(1216,1135041812513890484),(1217,914325292021031050),(1218,4722915982504236924983),(1219,4722875450107926011952),(1220,15906521293),(1221,116009685147786),(1222,13825335350),(1223,1135039612819472587),(1224,127008761381033),(1225,716158662817660982),(1226,1040455772629418119),(1227,134156593717464),(1228,770176012641493006),(1229,134155989426345),(1230,139104530301148),(1231,72542670417323005536174134),(1232,3468235600881277681689),(1233,4612109405175234691101),(1234,139104530301128),(1235,4722659249834531463193),(1236,7933032281490435760271),(1237,950373334117474446),(1238,864790096045736000),(1239,1139542662556877013),(1240,133605428011155),(1241,977397131509285006),(1242,134154714284185),(1243,1044962121035858055),(1244,4353823445353052389407),(1245,115462278439051),(1246,35667370430758769427931215),(1247,138554371612844),(1248,9335151512113102061741),(1249,423370802646458390),(1250,1040450275608510671),(1251,132506990731472),(1252,4722659247085215547417),(1253,968387729405624455),(1254,1040445877024710791),(1255,1040445326933213319),(1256,1135039612819210412),(1257,4722915982503632887863),(1258,134704336044232),(1259,1135039612819472588),(1260,576508586428203033),(1261,1085494518219399373),(1262,1022385842474016842),(1263,1094507216106094805),(1264,1135039611477287116),(1265,4722875425365692776465),(1266,95669055742095),(1267,810743601982406702),(1268,936862535235526815),(1269,4722875425365692899360),(1270,1139540462862344379),(1271,3468379729263694438414),(1272,4722897968105995878459),(1273,1139543210634641553),(1274,133604757168309),(1275,131955220422710),(1276,932356186829086859),(1277,36876591452328371157786706),(1278,4722915986902954524751),(1279,139104060276936),(1280,4722884457306845331515),(1281,1085495067505270953),(1282,65289410570967669760229511),(1283,118761685827607),(1284,9335147008512400982216),(1285,91819019985034),(1286,14765605011),(1287,36876480744838482845556810),(1288,98967590600758),(1289,4722897970854976381022),(1290,9002983955862879862816),(1291,1044962120431968431),(1292,118211594109078),(1293,113257147588662),(1294,133605831123154),(1295,133605831155925),(1297,11744493598),(1299,549504033107984449),(1300,1139544862251253964),(1301,1139542661885763788),(1302,1139544860908757171),(1303,698105774689484831),(1304,118761684885527),(1305,544757697290793403921059741836),(1306,968389378673074311),(1307,62871485144761566481203340),(1308,869298643206905910),(1309,70427898814747242860322966),(1310,1139544312562475208),(1311,1085494518957662409),(1312,127008761372873),(1313,132506990485680),(1314,70427603630808318149271692),(1315,86869405491230),(1316,115462546604170),(1317,139102986313901),(1318,7121294487350735511691),(1319,62871706699349633019265160),(1320,8892199941622528737425),(1321,576496490458316831),(1322,128108541042822),(1323,1044962122311327951),(1324,1094498968695120058),(1325,5903674262249740050567),(1326,932325396946477110),(1327,127008761258150),(1328,1139540462862295195),(1329,139104530301116),(1330,833236304170287136),(1331,130305752416427),(1332,8966135536152227135542),(1333,1040450275608019079),(1334,1089992070465749194),(1335,1040449725315776659),(1336,1135039612752363721),(1337,14765211723),(1338,990905181410640010),(1339,8929215041255417430220),(1340,534854176828936409132123234440),(1341,139104664256712),(1342,4722929484505482002461),(1343,14832697501),(1344,111064097464474),(1345,8523413693780588871814),(1346,1044962122310992040),(1347,1139544862318362829),(1348,139104530145495),(1350,9298249016766092738771),(1351,1044962122311336110),(1352,132506789249228),(1353,14564384972),(1354,133605830910133),(1355,8560329705974532849870),(1356,14564294809),(1357,1040450824424702118),(1358,9298249016766092779736),(1359,1139543210836074669),(1360,127557845917849),(1361,1085494518957670574),(1362,544755278406032920444406988938),(1363,70126220951342823417389230),(1364,139102986395829),(1365,435806883542358030672054009992),(1366,1139540462862180509),(1367,127557845786793),(1369,1139544862250991788),(1370,869296444452053046),(1371,1139531665762648237),(1372,1040448076048335047),(1373,1139542661885690056),(1374,9335092949373081411738),(1375,4612194985665601798223),(1376,8597218685024632193230),(1377,8892375593004521857169),(1378,4888632681468440754933798804086816),(1379,8375371309099063795754),(1380,977396581753471115),(1381,711637468185468958),(1382,16175145187),(1383,1089992070465708237),(1384,7969961829221736317074),(1385,936862535503929483),(1386,83015275634714),(1387,95668787273871),(1388,83569997979735),(1389,95668787273867),(1390,36876296268389996135145519),(1391,64383048328715367900954771),(1392,120959836332171),(1394,968388282986668167),(1395,35738154893344),(1396,121510599155912),(1397,139102315413658),(1398,7637663695530959691806),(1399,1089954680358510679),(1400,65289410570967669760229521),(1401,7121294485151041167390),(1402,35737886392352),(1403,1094498967956816050),(1404,139104060244156),(1405,132506990731440),(1406,7490215850328657715346),(1407,139104060137653),(1408,1067447679351627914),(1409,626464157735231702525732356240),(1410,869296444452093982),(1411,1135039609061081257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24cc056899f1421 0x170c284820b0096 0xd3c1b584d10b7e 0x1c4a056c34d0e0a) (w 0xa1450841798432 0x4cc17e436984fe 0xdb62e5831f06d7 0x1c2a268c0dd0259)) (q (w 0x12ec34b493380f6 0x254e2a886069273 0x1eca4cfc1970d65 0xf7c47c47b38aa2) (w 0xedc3c38af90bda 0xc5c0d0836291f3 0x2a6417684d09443 0xae40c08164944b))) (q (q (w 0x2a2e06e84d1024a 0x2ac607a80f90d99 0xf9c03083470bdd 0xe041c2849095c7) (w 0x137e11b84de9613 0x260a26cc45109b1 0x70446d4983808e 0x236e0448aec8383)) (q (w 0x2b0a3ddc60d0f75 0x18244734ac38836 0x1b9e00786e691cf 0x21ea576c4151021) (w 0x12c0ef487b8c12 0x132e26589ee9617 0x139a4f7c4c7144d 0x183c31541c7838e)))) (q (q (q (w 0x18ae2e88adc89cf 0x22e2370c4c30dc1 0x6844d148b98c22 0x2b760ec8b069347) (w 0x250a545c1a91515 0x183c4fe49438702 0x2c1e30685dc93fb 0x26a031c06315c5)) (q (w 0x42204cc099000a 0x238a04dc105000e 0x131427341058986 0x130e2a8862a8213) (w 0x2332273c54f157d 0x184441c462b898a 0x131626289fc9073 0x2582466c60b14f9))) (q (q (w 0x18443d548e38c1a 0x18e1f280628f57 0x25a24fec6131589 0x16a450949698c26) (w 0x29f611885409427 0x28d255fc18f0d59 0x1c0a94a35803a 0x13f452a4153800a)) (q (w 0xf142944027804e 0x89e1188226958b 0x1a6a571c0530c2d 0x201c4644b0d833a) (w 0x192428548c982f6 0x2c3e16085bc8c93 0xea588c0cb0205 0xf9c0344b138782))))) (q (q (q (q (w 0x2c563c3849e87cf 0x239a58bc49308d9 0x3c0e74b19881a 0x72258dc009001a) (w 0x111c2d24b1d801e 0x19bc2068752963f 0x273e04989ce881b 0x25c2590c4350b11)) (q (w 0x12c40844b23886a 0x2c9e0a384a0964b 0x23d2594c32710f5 0x2cae23884750762) (w 0x2cb62cf844b0b7d 0x2cbe1dc83b70b85 0x14542de89810b85 0xbac58d4b3185e2))) (q (q (w 0x21e24cdc5bd1336 0x17b243cc4590202 0x24326492d925a 0x72a599c00f001a) (w 0x1b520e5c00f0012 0x2cd6007800d0012 0x2cde3a681e70e15 0x2ce62de85e30add)) (q (w 0x2cee2e188f90ae5 0x2be259ec2870a36 0x2be62cf83870a72 0x17b429c8b2d070d) (w 0x2cec28c8af90bd6 0x17ac2b385bc95f3 0x15542a8876a965b 0x2cb65968af89677)))) (q (q (q (w 0x2a1259fc4dd0985 0x1fdc31a4b418a1a 0x2b42d582991682 0x1b3c14085cd1636) (w 0x2449a8b33069a 0x16542d0800f001a 0x2cf41a78b2d0b26 0x188a3fbcaf90502)) (q (w 0x279a57cc2990b9e 0x2ccc57c89e7869e 0x24d4196894d0622 0x3c58d86e7102a) (w 0x28443fb833b067e 0x2be63fb833b067e 0x14b2596c5950b79 0x14b62e882190aa2))) (q (q (w 0x2be4143851b1671 0x2be61b387f78fee 0x2be43fb85b50bd9 0x279a57cc519100e) (w 0x1fdc17882eb0a76 0x2cfc1a6894c9673 0x2ce41208a850c6a 0x2ccc40a863715f2)) (q (w 0x34373800f0012 0xbac298853b1636 0x229a57cc7f705e2 0x253459cc5af03ce) (w 0x18d440a8935069a 0x2c6c50882db039a 0x243fb82eb05e2 0x343fb82f105d6)))))) (q (q (q (q (q (w 0x3c3fb82eb05e2 0x2d043fb82f105d6 0xbac1788b1b0482 0xbc417589e70fee) (w 0x16d44bf49e78fee 0xcfc14087f70ade 0x1d4a3fbcaf913ce 0x173439249e780e6)) (q (w 0x16bc3b74af98b9e 0x3cc0748684967b 0xa642d582d49687 0x5e60bc8704968b) (w 0x2d1e0cf819d0ca5 0x5bc0b4804500cd 0x19e2d588a6808b 0x2d0c33d80eb0e19))) (q (q (w 0x3c004863481d7 0x3c49a48a7801a 0x2d0e0258606926b 0x28625a4c4190ae5) (w 0xef43bf4b4b886a 0xedc3bf43b38766 0xf345604b4d875e 0x163427d80cd039a)) (q (w 0x114448b8b230efe 0x23941d9838715d2 0x10d424f88631696 0xfd626683f4969f) (w 0x26825a8c0f305ad 0x6441b04b538266 0x7ec2854b5585c6 0x14544b941fb89de)))) (q (q (q (w 0x25ce2d0890e8a17 0x2d5e2ab807b0495 0xe1a5acc06f02ed 0x12ec2f64b5b91e6) (w 0x1d7a5aec7610d42 0x1cda5afc5ab0b62 0x1daa3c0c8d90f02 0x92c3d9871303ce)) (q (w 0x193c486835e91b3 0x155c2a8874e8c9f 0x2d86103828e921b 0x2d8e17682f51669) (w 0x2d961c5855307e5 0x2d9e3ad85450eb9 0x1bc35e4b698a76 0x2db6254862896d7))) (q (q (w 0x12a625684a90c71 0x26525b6c4ad16d9 0x15c0b2499583de 0x2dc616d87aa96df) (w 0x21425b9c43b1175 0x26c43504b75810e 0x225a5bbc4a70962 0x25d43ea4b798a8a)) (q (w 0x2df6284890096f7 0x10025bfc1ff1509 0x18525c0c081079a 0x9643dd4b83826e) (w 0x2e1e28685bc970b 0xd82415c1eb1055 0x1a125c4c3190c1a 0x216a5c5c70d16aa))))) (q (q (q (q (w 0x250c4f0485b8c02 0x12840a28b7a971b 0x1af25bdc4a716ee 0x2e3e306831914a6) (w 0x2d0a42ec50910b9 0x2e4e3068b918b96 0x1cc25cac2530801 0x9dc36c47c78f8e)) (q (w 0x2e5e4e385730a7a 0x16642cb89e11122 0x1f1c16d8b871036 0x153c3ae87590e96) (w 0x1f1e2e985450a9a 0x2e4a5ccc26d0ccd 0x1cc438687590b5e 0x275a5cdc6bd0f8e))) (q (q (w 0x174c5bd89c707b2 0x2dee25886a10a1a 0x2dea5cec5cb13dd 0x14345cb4b7b9122) (w 0x5cc09784a2972f 0x2a5c2c08b970f36 0x165c2cc8a9916f6 0x25a45c385c3094e)) (q (w 0xd8a5bdc1990a1a 0x1d2c3ce808b1732 0x142427d848d1202 0x6642c585bd0b7e) (w 0x2dec3ae853310fe 0x172c0258b9d0596 0x1a1416d83190c1a 0x1f1c5cd8b8f05c6)))) (q (q (q (w 0x1d6c35e87310e1a 0x1d642a68b928f8f 0x21fe3868b5f0e62 0x26040ee824f13a1) (w 0x206c5c385c30a02 0x1d740cc8b8905b6 0x139439885d30a8a 0x21fc5c9898189da)) (q (w 0x1c343ad87c716be 0xd5c35e87210e62 0x1d642d789608f8f 0x2e3e1b586a096f7) (w 0x2e5e2cc82eb0b7d 0x21fa3e3c34f0f8d 0xd8a43fc6bd1302 0xc6430682590332))) (q (q (w 0x260635e87210e62 0x174c2ac881b13a1 0x29c25ccc75b0a9a 0x153c3ad4a71882a) (w 0x7745cc4b9b8e96 0x26c45388a7e9733 0x15343ac8b99054a 0x2e663e385d30eb6)) (q (w 0x2d9a5cec5450eb5 0x640854b999732 0xad4158812709a2 0x2e645cd42b58542) (w 0xc642e58b8f1302 0x1f1c14986bd0e62 0x21fc3ad49818e42 0x5da43fc7211302))))))) (q (q (q (q (q (q (w 0x186c30a80f100da 0x294c134826505ba 0x4dc18c860d0f76 0x12c3338927026a) (w 0x1b5c3ab873f0362 0x1c843e382930e1a 0x85412b46158312 0xc643068b8a9303)) (q (w 0x294c30a8b8e94a7 0xc643e382930b96 0x185639086bd0e62 0xd825c2cb850e41) (w 0x277c1c34b998596 0x238c3984b9b9532 0x2a6415a4b9f898e 0x15cc5bb83df054a))) (q (q (w 0x1c8428689fd15f6 0x1c825bbc6bd098e 0xd453f4ba19172 0x31c4d881251747) (w 0xad615a82a5019a 0x5ac0b382bf0549 0x2a6453f80611362 0x2e8433382b5091e)) (q (w 0x4bc49342b58f8e 0x2e863e382930e42 0x2e8415a8b770eb9 0x1c345cf85af0eb2) (w 0x1c8430a8b850f8e 0x2e3c39886bd10fe 0xc643e382930b96 0x66439086bd0e62)))) (q (q (q (w 0x1c8452986bd0e62 0x2e4a15ac6bd0e62 0x1c3443f82b516be 0xd3c1ab87210e62) (w 0xd0c1a286d8856b 0x1f1e06c810a8c2b 0xc5c43fc61306c5 0x2dde521880694a7)) (q (w 0x20525c2c5950bd9 0xd8416d8b2d159a 0x66e0cd89a0959b 0x7ac3ac854d0eb5) (w 0xbfc035898083d7 0x181630285fd02ea 0x15342b9892b0eb1 0x14e41c3875b0a3a))) (q (q (w 0x260636c81eb16ce 0x2686398831115cd 0x2cb45c9c51509c1 0x18544d082db102a) (w 0x2e7e20b87a49343 0x17443ad4ba1870e 0x2e9e25d8b84974b 0x268615a87611342)) (q (w 0x1c843508a530e61 0x1cc43098acc94a7 0xf643c8874a959b 0x199c2848a991202) (w 0x1d741368b2d0b7e 0xd1c52982b9159a 0x2e142f485310476 0x1d843508731062e))))) (q (q (q (q (w 0x1d842ca8721056a 0x2882529c9a1056a 0x123c2df4a218c26 0x184c403836105b6) (w 0x294c2ca8731062e 0x268435082b50ec2 0x4cc0cd4a538e42 0x1cc435e86a10d0a)) (q (w 0x1c3439089a114a6 0x96443f87308337 0x14045ce881a9343 0x136c0f084f10eb2) (w 0xc0401f817489e3 0x3bc07881c7026e 0x2d7c2bd84f105b2 0x164c3af82990b9e))) (q (q (w 0x1c341b282e10bda 0xc5418882590ec2 0x1cc4309804b0626 0x1d7c2e78b5f13de) (w 0x181a01fc7310e1a 0x1d7c2e7813796be 0x268401f86bc838f 0x15fc293875a807f)) (q (w 0xbec097849f084e 0xa642e78b5f0c0a 0x17b430a81eb0ebe 0x109c24f41eb8e1a) (w 0x173c17e857d025e 0xad43b081eb0b26 0x1c343af829916be 0x167c4c041eb8e42)))) (q (q (q (w 0x17b42f78b690b42 0xad43b081eb0622 0x184c0e3870c862b 0x13c602587210e62) (w 0x14e428d8a990b85 0x184c0e3452785ea 0x1c84025803f062a 0x1af439882b50e1a)) (q (w 0x14ec36c403f8336 0x173c17e41c78a4e 0x173c1b586bc862b 0xc5c386875f0532) (w 0xc5c1b545278e62 0x1af4398803f0d42 0x66c3af82990b9e 0x1cc201fc7210e1a))) (q (q (w 0x2d9a1b5c5f7110a 0x26742f68343038e 0xad43b081eb0b2a 0x1c842fe836b171e) (w 0x71e01f82930d7a 0x3545968b930b11 0xd0c30a82a505ea 0x1d8427885950bda)) (q (w 0x71e15a803f038e 0x26742f6823b11dd 0x71c35085270b2a 0x1c8415a803f0ec2) (w 0x17c40d88b00838f 0x77415b816902da 0xa9c00580d1018e 0x8f458041eb855a)))))) (q (q (q (q (q (w 0x31c0b4816d0362 0xaac41b800b01a2 0x7ac2f685ef0b06 0x71c18883170d42) (w 0xad43b08721007e 0x66c3af403f8e62 0x1c3439082930532 0x2e2c2fa82d4818f)) (q (w 0x1c3435e80eb05c6 0x2d7c45a416d8d0a 0x2e143b0419b8ebe 0xfc398816d0622) (w 0xb8c0cd82b5018e 0x1c8401f868501d6 0xfe35e87310e1a 0x11dc0b6c04b09a5))) (q (q (w 0x129c2ca85bf0337 0x71c18a875e838f 0x4cc398836105b6 0x1cc425d86a10c26) (w 0x12ec35041c78d7a 0xfc39881c7062e 0xad43b08721018e 0xd5c39886bd0332)) (q (w 0x31e227816e807f 0x290a0e3c54d1401 0x7ae28c884d0e06 0x1b62156c5490ac1) (w 0xd3c01f42b5867e 0xc5613087ba807f 0x91c1b5c2cd05f5 0xc643068a6489e3)))) (q (q (q (w 0x170c22689408a4f 0x1d7440d8b8713a2 0x15443ad457b8eb2 0x2dea302c6f70aff) (w 0x238c3b046158c1a 0x238e2e584f0916b 0x2e6c17b48ef8632 0x15cc1ef81dd083a)) (q (w 0x199c57d8add13a2 0x97c2bd875d1036 0x864477825904c2 0x13b445a8b5f0eb6) (w 0x1c8402586050c2a 0x1d8401f86f70e1a 0x1424542457b8e62 0x21341f183868c2b))) (q (q (w 0xfc30248b58ae2 0x182c4b087208c0b 0xdac12649418ec2 0x2d221b5c7610b96) (w 0xbea4b0c75d1036 0x258412d825d052a 0x1b5c3ab873f04b2 0x199c471874b0b96)) (q (w 0x1d403b807b00de 0x1d8401f86f706d6 0x1c344a085af0e42 0xdae09a8b8284b7) (w 0xb340f1861b0602 0x1cfc12681e503c7 0x172c37b86d70eae 0x79618d831d0e1a))))) (q (q (q (q (w 0x974075829505a1 0xdbc4b082db05e6 0x1d5c39f824704b2 0x78a123c70d0dae) (w 0x172c36b87570e7e 0x199c0da824700ee 0x1dc03d806f0e96 0xc6c35081e500ea)) (q (w 0x96c188831f063a 0x1bdc38689410b5e 0x15ec3908761007e 0x78c10c875a83c7) (w 0x12c01f86f70e42 0x15ec1a886bd0c0a 0x15542d78a2683c7 0x1c34398804b174a))) (q (q (w 0x91e3098b4283cb 0xfc37b81e50e41 0x12c302860683cb 0x97629c838684b7) (w 0x265c57d884d0886 0x13c412c82610eba 0xa4c2c6875b0432 0x188c3ad42958b2a)) (q (w 0x1d643868607052a 0x78c02586130c0a 0xa56390803f0dee 0x1d6a166c59f1121) (w 0xa54168cb5f12a6 0x12c01f86f70e1a 0x1c840f28ba50c26 0x2e9c16841e58e62)))) (q (q (q (w 0x1a8418886130096 0x16543af4295862e 0xc5c14a85cf16ba 0x1c8439881e50622) (w 0x174c01f86f70e1a 0xcec15a41e583c6 0x152c4c2870c852b 0xad63fb875d0c1e)) (q (w 0xa54168c5151335 0x14c42614295867e 0xa5626d829514c6 0x1d6c2ca8759102a) (w 0xa562ca82948603 0x1c843ad82190305 0xad4180803f0dee 0x1bdc0f1804b03ca))) (q (q (w 0x1c3409b8721007e 0xfc37b854b0096 0x78c3fb875d0c1e 0x1d430c413783ca) (w 0x2e9409b407580ee 0x77441d41378e42 0x60e2a088150b12 0x1fdc3ae860f0c0d)) (q (w 0x16bc0f2804b03c6 0xfc37b870d0aaa 0xf8c14a8182856b 0x16545318b850eb6) (w 0xc4401f86f70e42 0x7940f187f7026e 0x96a01fc2b50eb2 0x78c3fb875d0c1e)))))))) (q (q (q (q (q (q (q (w 0xfc5af413783ca 0x1c845d2870d026e 0x4de07586bc807f 0x2a420c1c44b1169) (w 0x78e2b885730a7a 0x78c0f2c41b0d61 0xa2414186d884b7 0xaf415c85ea852b)) (q (w 0x2e141de84bc856b 0x14da180c80d165a 0x10742b9431b8c96 0x1684559431d8a1e) (w 0x9844b0866689e3 0x14f6562895c8a6f 0x1daa08cc1190165 0x1d4a2bdc7b11096))) (q (q (w 0xa6a302c7750a9e 0x14445a4429b8c5a 0x18b62a88a128c47 0xdd61b8837508c5) (w 0x3060e280c10535 0x7162e485c70ee9 0x2c1a14dc3270d3d 0x16c44dc464b8b26)) (q (w 0x8ec1198afa8d63 0x212e03d84ca8f63 0x1d4245ac06b0995 0x1c52471c54f0a8a) (w 0xe24a0c7110a1a 0x15543a6495d8782 0x172438c49818aae 0x16c42d68710930b)))) (q (q (q (w 0x112c1de84909337 0x15ca4d0c5bf0b7a 0x26e620c851b0512 0x1aca500c62b0e29) (w 0x3b433a49339266 0x1a22513c45901d6 0x72a529c6830a9e 0xbb42df41cb801a)) (q (w 0x19443834a918b42 0x22c62aa88b0958b 0x2b3614182890dcd 0x2c063a785cd0ea5) (w 0x240a4c3c261130d 0x152c3a8490384be 0x194438a4b078aae 0x2d9e203879496bb))) (q (q (w 0x1ce39780730cc1 0x12ae25784ab0c71 0x2992257c6130e61 0x4cc3284a658622) (w 0x2dee52183fa96d3 0x5aa5c1c50d0b85 0xcc0584b8b80be 0x2e6e5b380ba971f)) (q (w 0x2e2a11fc311047d 0x37c0b34b8b868a 0xd0c0b44b9d896a 0xb041a34ba781ba) (w 0xb245ab4ba98bd2 0x2d5e0f38b569757 0x188a5d6c5110ae5 0x15c05946238512))))) (q (q (q (q (w 0x2ec630889ea975f 0x1b125d9c0330245 0x69c32a4bb58b9a 0x17243b94bb78342) (w 0x114c0924bb98ef6 0x14cc3a84bbb8896 0x1e1c0b34bbd8e9e 0x2f0619786d8977f)) (q (w 0x1c32402c8050ec1 0x2f0e4cd87590b5e 0x34004800f0c81 0xbd428a85bc978b) (w 0x24007863e978f 0x68434f4bc9801a 0x2f3609d864c9797 0x2f3e2b7823b13a1))) (q (q (w 0x2f461a4823902cd 0x16f25e9c3fb138d 0x109c2514bd58b32 0x2f5e0c7869a8947) (w 0x271a273c50909cd 0x16ac31b4bd98a72 0x2844004800d001e 0x291e52386c497b7)) (q (w 0x2f762d585a70e21 0x2cf65ee8b3d0e2d 0x2cca5efc18f0d31 0x1dd25f0c94d0ba2) (w 0x2f8e57c87290ba2 0x2f963af85cd0eb5 0x1dda5f3c0f305b1 0x1fdc3b94be98b9a)))) (q (q (q (w 0x17443a74beb8eee 0xa0458d4bed8e3e 0x1b042e886b497df 0x63c0cb865497e3) (w 0x2fd62e5872497e7 0x2fde2e885c90e55 0x2fe6307860b0ef5 0x1c4a55fcabf0d8d)) (q (w 0x1dca5fdc7050ba2 0x1b1a5fec7270432 0x195a5ffc6c10b92 0x1c9a455cbf31156) (w 0x173c36244f589ea 0x173c2e5877c97e7 0x1cac2e387289803 0x64c33f4c019802))) (q (q (w 0x69433a4c038332 0x16bc3434c058332 0x63c3394c078cf6 0x6743484c098326) (w 0x1b02604cc090cea 0x68c32a4bb5976a 0x1d525a3cb470ce6 0x1d8234fc69f0962)) (q (w 0x2f22605c68f08fa 0x19d2606c27f0516 0x194a607c1970346 0x303e60786570326) (w 0x382608cbbd0ea9 0x304e0b2816b08a6 0x30560da827f06dd 0x2fd260bc3391269)))))) (q (q (q (q (q (w 0x1b9c40a4bf597ee 0x287c28f84909833 0x1c9a60dcb2d101a 0x5ca60ec7730ba2) (w 0x2fa43be4c1f825e 0x2fd43bb41c5838a 0xcf460a4be997ee 0x293619e8a4c97eb)) (q (w 0x30563a9840b0cdd 0x308639582190eed 0x1de2611c3d90941 0x6d41b74c258212) (w 0xe642394c278656 0x1c865d287209853 0x2c7600680091639 0x27425d2c3990f39))) (q (q (w 0x30ae0ec82870a22 0x30b60d98a4d06dd 0xdba617c8eb03a9 0x1aa2618c32b0366) (w 0x1d6a32ac655081e 0x52c5a54ad995b2 0x2dc1dd803a9867 0x279c3374c358162)) (q (w 0x2c4e1088b1293cf 0x1e021f3c23d07cd 0x3ec43c47818482 0x30361428c0c90f3) (w 0x270a264c4c916c9 0x16c45a844c7898e 0x2cc60ed8b309387 0x254a274c4e90c91)))) (q (q (q (w 0x180447746498ba2 0x254e2ab898691df 0x17e24c3c5571205 0x6545ac45f9832a) (w 0xc6e275831a832b 0x232a5a8c5570491 0x154443944cd899a 0x232e308895290e7)) (q (w 0x96a46ccb3b11b1 0xe0c211425b8506 0x11141c28a748847 0x8924a9ca49087a) (w 0x98c58c4a75845a 0x1a242e8867c9633 0x2ff4131866a96b3 0x62c3544b658432))) (q (q (w 0xce41b74c378d86 0x1db42a987509873 0x15343b747858f0a 0x15343b84c3b8eea) (w 0x15343914c3d8eee 0xe245034c3f8e4a 0x310621a849a940f 0x1eca3c6c2630f19)) (q (w 0x153c3a64c4380f6 0x2fce5f986b4988b 0xdba623c5cf0e4d 0x10242644c49850a) (w 0x300c60286b69897 0x31360d186609807 0x57605c815d0169 0x313e38d81a50cf9))))) (q (q (q (q (w 0x2dba628c1451501 0x313433f4b6f8362 0x3640d88122989b 0x2f5e5eb86b698a7) (w 0x163262ac0330019 0x6c40b24c57885a 0x1cd42e6873898b3 0x6840cc869098b7)) (q (w 0x66435d4bd797ae 0x12ec24f4c5d8e5e 0x1ccc0cc86be98bf 0x49c43b812298c3) (w 0x1fa40cc863090ef 0x319601a80b298c7 0x319e399854d0e69 0x1932569c05315a5))) (q (q (w 0x2dda634c6350a9a 0xadc5164b778bce 0x28b6622876a856f 0x311634485cd0d19) (w 0x31ae3b785cd0ed5 0x1a6a636c89107f9 0x1d3a637c73b0962 0x28b6516854d0aa6)) (q (w 0x31c635f854d0d81 0x185a639c1bd0089 0xd1a63ac0510092 0x34c2c84c778572) (w 0x6943294c7981a2 0x6843204c7b834e 0x31fe221838698fb 0x2edc34d819f0cc1)))) (q (q (q (w 0x2e0620c8b80833f 0x2aea5dbc3c507e9 0x166c62b4c818fde 0x320e026840298af) (w 0x222a642c8c31451 0x126a445c00b02a2 0x11240924c878796 0xf2c0a884a09913)) (q (w 0x7d40e7890a9917 0x22ea267c399099e 0x321c4974c8d886e 0x2c06588bc990f) (w 0x298653084a0917b 0x222a647c0e91689 0x289c09b4c91879a 0x289e1e289dc826f))) (q (q (w 0x1c6432e88b90e09 0xe14218892e9173 0x32561aa803e9927 0x273627089cd039d) (w 0x162a432c8650efd 0x325e2df891f0ff6 0x2b7264cc50d152d 0x2d04286850103fe)) (q (w 0x168c17b85c29937 0x168e4cb89910a1a 0x38a64ec0ed1689 0x327e092812b0576) (w 0x1c6438988550d2d 0x238c2a4877290ab 0x328e10c8b509943 0x329638288b10e45))))))) (q (q (q (q (q (q (w 0x86010801d08e5 0x329e38385af0e65 0x1992654c1990e69 0x19aa655c72f034e) (w 0x32a43604cad834e 0x225e0258896995f 0x32c639a81a50d11 0x1cd2659c599132d)) (q (w 0x1ee265ac72f0a9e 0xd3c0ef47b987ba 0x24a20efc04b121a 0x32843a749298096) (w 0x98c45848e391c6 0x32de03e864c9943 0x1d363a685af0e15 0x32e63b585af0e25))) (q (q (w 0x162265dc0cd0f85 0x1b0a65ec5bb09f6 0x16bc38a4acb9596 0x1d34303476d8eda) (w 0x1ebe1cb87ae8c0f 0x11c441b80cd0b21 0x330613e831c997f 0x330e06c80f70249)) (q (w 0x1b0a541ca83070d 0x318a662c6bb0812 0x184c39b4cc780fe 0x31ec6264cc98c1e) (w 0x332e0748172989b 0x1aa25e5cbcb0e5d 0x2f2c26287370342 0x1382269c04b09a6)))) (q (q (q (w 0xa6c3aa4bcb85a2 0x62e0c58cca8537 0x25320bac04b02e9 0x1d52666c2830512) (w 0x7bc2834ccf8c16 0x8042824cd1873e 0xe7c0f6850499a7 0x135602584d483db)) (q (w 0x30c266ac12f02e9 0x12c3034c3185de 0x335e08881648c0f 0x254266cc07b02e9) (w 0x12c3e049518096 0x336e07484cc8f83 0x1a2266ec1990d65 0x306266fc6c119b6))) (q (q (w 0x50c0b24c199636 0x1d542a7877699c3 0x5de025817699c7 0x1eb226bc04b09ad) (w 0x12c23147ad8096 0x117e025845e88c7 0xfca1f8c04b07e1 0x12c42343f38096)) (q (w 0x25160258944908f 0x524e9c04b13a5 0x12c4fe40158096 0x233602588cc93fb) (w 0x268a4b4c04b12d1 0x12c50949a38096 0x27c602589f09427 0x2de25a9c04b16a5))))) (q (q (q (q (w 0x12c3244b798096 0x71e02581c68c93 0xdd2316c04b0c59 0x12c0ca43758096) (w 0x257e025895e832b 0x1df2025c04b12b5 0x183c30587790fee 0x33961a886c492b7)) (q (w 0x1aca673c13302e9 0x117c075c0eb026e 0x33a6075893e826f 0x78a675c0eb02ed) (w 0x1f4450441e38502 0x3940bb47d18b2a 0x1afc358871099db 0x1ee41c34cef8eb2))) (q (q (w 0x33c61e283f08f73 0x1c44391829919dd 0x33ce1a78b0a99df 0x199a67ac06f02ed) (w 0x7d44854b6b96d6 0xe641e38a9309ca 0x2cf45af800519ef 0x27a43e08a4699f3)) (q (w 0x1ac0d284e5040a 0x122c5d2879b0d1a 0x2cf45af83990906 0xd5c3624cfb99f2) (w 0x33ec1e684ce99fb 0x33ee67c8b5f167a 0x81267bc3cd19ed 0x1ce41cc84e5069e)))) (q (q (q (w 0x2cf45af8cf919f6 0x133e01084ce99f3 0x104c3bc87ad0cdd 0x122c5498c6d0d1a) (w 0x1fac1cc84770906 0x1eb65af8b3d19f2 0x133c4fc84e503d1 0x33e447487ad0042)) (q (w 0x133e59e8b5f0732 0x1eaa3d6c38907e5 0x226267cc2611756 0x18042fa866f081a) (w 0x17d42b1440d899e 0x2c943be48998c02 0x2f6c5fa833f0d56 0x226412c836f0582))) (q (q (w 0x1d4c20681b70812 0x14242df850b099e 0xbcc5c187791542 0x103659e8b5f0916) (w 0x204e30085f51025 0x2f6c5fa818f0d55 0x16fc409836f0582 0x6242048aa10a12)) (q (w 0x142c1a88a47081a 0x2cf41798b830ef2 0x2d7c26787530916 0x204c0cb866e9027) (w 0x33cc1a88a47081a 0x1e5e3cb866e881b 0x1aac4188b991289 0x1e5a409c7290bea)))))) (q (q (q (q (q (w 0xd4c52388130362 0x170c3bc850906ae 0x133c3a98b3d1706 0x103439c8b5f0916) (w 0x1eb423947978312 0x122c26787530c02 0xd4c39447ad96be 0x1d4c03887ac9063)) (q (w 0x19bc60a8a47099e 0x6a626781b10352 0x1ce43d6c3531025 0x6a467e8899881a) (w 0x6a60c48797022a 0x279c1c4840b07e5 0x3ec0d684730cde 0x122c26787530c02))) (q (q (w 0x13945a0479796be 0x291c67c8779128b 0x1be40d487010f2e 0x122c2678753167a) (w 0x624206873916be 0x1e5e50383f28353 0x1ce43dd83550e51 0xd5c58549e7881a)) (q (w 0x1ce44f38261140f 0x2a343bc49e7881a 0x122c59e838d13ce 0x95a4f3c5d316be) (w 0x34c11786370092 0x2c260ac16702de 0x32408e863700fe 0x33f625384d499f7)))) (q (q (q (w 0x19bc02f8cfb182a 0x9c1b2825904da 0x122c2fa88990b76 0x2c2c20481a916be) (w 0x1d4c206873919f2 0xbd45ed82db099e 0x2d7c2458a8d0ef2 0x2c7c4f38a47167a)) (q (w 0x29ac58f85bf0ba6 0x122c2e9847108e6 0x16fa44ccb3d16be 0x226417681270586) (w 0x22660d48b5f0916 0x338260ac5f506c1 0xc64355872900b6 0x2f6c60a8311064e))) (q (q (w 0xb6c17682f50222 0x18dc0d4840d0e72 0x2d7c44c80fd01ee 0x338618c8830982b) (w 0x15c67dc9510cdd 0x291c07281a902ca 0x18dc267875313ce 0x2d7c44c80fd01ee)) (q (w 0x340602b816699ff 0x1704289803914fe 0x3dc31b8cff0582 0x76c59e889901fa) (w 0x30540d484d101ba 0x291c60f8b5f0916 0x33fe44c80e513ce 0x2c962678b250ea5))))) (q (q (q (q (w 0x1d4c59e8b831849 0x2d7c2458c15099e 0x9c413a8bda984b 0x1fc0b3810f0162) (w 0x278c3374d0380ae 0x309425381451a06 0x338459286ab19fe 0x2e0c3bc8cf91616)) (q (w 0x3dc07e8637182a 0x1d4c59e85f51132 0x1ce45af848b099e 0x279c52381a9081a) (w 0x278e1a98b0a9133 0x1ebc25d87ad03e1 0x1df437c840d0e72 0x144c282848b1132))) (q (q (w 0x2cf41ca865b148e 0x1df4403838116be 0x1ec42f7465b9132 0x167c5ed83870a7e) (w 0x1eb659e89970b42 0x2f6c1a283351025 0x1ce42f785e90582 0x2cf437c865b081a)) (q (w 0x2d7c24588990efa 0x279e29f8aba9027 0x2f6c32d87ad1026 0x22643be86f91522) (w 0x204e5af848b167a 0x2cf440984e51481 0xc444f5481396be 0xd5c2f78701164b)))) (q (q (q (w 0xe543d6877913ce 0x204c36280fb08e6 0x1be432d8a9117b6 0x2cf42fa88990efa) (w 0x103439c8b5f0916 0xd1455b8aba8cb7 0x2a4425e8bdb0f5a 0x1aac37c8473072a)) (q (w 0x2cf424580fb0342 0x103439c865b16be 0x16fc16d864e8f5b 0xb0c093464f84c2) (w 0x1de43278b1f05da 0x1eb43be8a8d0632 0xd5c1aa87010e52 0x122c59e80fb071a))) (q (q (w 0x6a4206873916be 0x6a40cc8a468353 0x6a620687390cb6 0x3a426784cd0ea5) (w 0x10360d4868d0322 0x2a4c1c384e50b45 0x9f457d857307be 0xd6c5af850d1982)) (q (w 0x291c2068b0b0352 0x120431c45a3967a 0xc4c418447f88fe 0xd92327c2670627) (w 0x1eb60c8865b8bea 0x1b9423f864f16a9 0x1eb42068b0b0bea 0x1d1c0d4868d05c6))))))))) (q (q (q (q (q (q (q (q (w 0xf4c00a447f8ece 0x1024300863b0212 0x17d41898b54802b 0x54133840d1616) (w 0x1eb437285b10322 0x6a434682e30ef2 0x1d9c2d784cf0ea6 0x6a4346848108fe)) (q (w 0x1de420484d70ef2 0x133c3a985f50b46 0x291c0d4868d0322 0xc4e15e82f6802b) (w 0x1d4c0c8801519f5 0x1a3452380e9099e 0x1ec67940158352 0x64c0bb43d38e72))) (q (q (w 0x3a4267875307a6 0x5452381a90d1a 0x1ce441c8700802b 0x6a4346835106ae) (w 0xd4439c43d3802a 0x1a341e981a5081b 0x263a1e9c0150352 0x1284546842b0f36)) (q (w 0x12c4355813d093e 0x14343be89fd094e 0x2a4c29c8afa88ff 0x1394280899103fe) (w 0x1a340d2847f0a1a 0x1ce41aa87290352 0x541e9877906a2 0xd5c4a28b5f167a)))) (q (q (q (w 0x2cf41e98779002a 0xf4e03581768353 0x2c223fc0810805 0x14644ea44818372) (w 0xfca267c5c30b7e 0x101c26a45a380f6 0x193e21b89488c77 0x15ca3d6c53b1269)) (q (w 0x167c4cb48138a32 0x271c11b893c9063 0x226623b84d6846f 0x2d0a0d4c1a90e2d) (w 0xd540d4894597c6 0x1c0404487530aae 0x184c09c818706ae 0x68435581a70cde))) (q (q (w 0x27560cc86c50312 0x279e041807d0c6d 0x2d0a523c1e50165 0x2cf63bc8ab78a96) (w 0x279c60ac13d030d 0x1aac0d3866f13aa 0x6240cc86c50342 0x30960d48b4293ab)) (q (w 0x1c043bc854b0c26 0x43c06f8a4699c3 0x33ee2ab8b42948f 0xf5c2008cff8ea6) (w 0x7940598035070e 0x16fa681c6130352 0x33fa682c0b3022e 0x340c2258d050832))))) (q (q (q (q (w 0x291c0b3816509b2 0xd5c3808be319c2 0x18dc02b813b06aa 0x275407a80f913ce) (w 0x1b1434686ab0cde 0x6640d281a1034e 0x27560c481a90c26 0xce40ad88c51269)) (q (w 0x275420648c5867a 0x2fd41428934881b 0x43c08880dd0162 0x3386174893493cf) (w 0x1e1c13f8285025a 0x279c05980b102de 0x340e262875299ff 0xa14682ca251269))) (q (q (w 0x341e355806100be 0xdbc670c2ef19c1 0x231467f805f1a0e 0x51431b801d0032) (w 0x19bc34687390196 0x110c24f48c58d56 0x341e00c862499ff 0x341c684c6270c6d)) (q (w 0x15c1b7815f02c6 0x341e02f8ce100c2 0x341c14280a91a09 0x3416355805f00c2) (w 0xce449a8285171d 0x34144f38165067a 0x1e1c09649e78d56 0x2c1c44b4b8f82ce)))) (q (q (q (w 0x1fc04087790e02 0x30c06f863703ca 0x740d480bb171e 0x58c68440c38efa) (w 0x24d401980c30086 0xdbc39483390682 0x30e670801d184e 0xa1449a80dd08b9)) (q (w 0x2fd2061c0c30142 0x30c02f833d19ae 0x19bc35588c513ce 0x64c0cb818f0d1a) (w 0x1ce40c4840d0d8a 0xbcc5fa40c393aa 0x1de42098d02881b 0xedc0f28c01070e))) (q (q (w 0xdbc09580bb0682 0x24d41428c310066 0x33840d480df01ba 0xcc60b445d881a) (w 0x338422e812302ca 0x312449a445d881a 0x1df667080dd02be 0xcc0548c391269)) (q (w 0x338422e877d0246 0x63c33786ab081a 0x6241a886c5032e 0x117606189d50e72) (w 0x5541b780a90245 0x1e1c05d477d82b6 0x2ecc49a48c5824a 0x279e670833902ae)))))) (q (q (q (q (q (w 0x3740918ba302dd 0x279c1b78285126a 0x1aac2068ce10efa 0x6240cb818f0cde) (w 0x117406189d50e72 0x30e4ea873919ca 0x30c346819319c9 0x5ba061c9d50e72)) (q (w 0x15145a1440d8156 0x2045d7445d8eea 0x59c08f80ba8efb 0x2ada4eac061023f) (w 0x4ec0b349e78c22 0xd543624ba380ae 0x305e1a687389767 0x126a613c3bf0075))) (q (q (w 0x1ec1fa4bb7976e 0x2d0c291877487eb 0x15241f885610352 0x102430884d687e3) (w 0x2f8c1838aea8a47 0x112c2f684430706 0x15440d48b43089a 0x2d0a308c6130eea)) (q (w 0x152c3c64c319876 0x30e60a684a08f1b 0x31260a780cf1491 0x335e08080ff0fd1) (w 0xb7e16f82e50635 0xb9620e841b13fd 0x16fc18dc2b90bd9 0x8e405d4ce18b42)))) (q (q (q (w 0x17cc2bc4ce58466 0x23f40dd4d038bea 0x23f648784bf07ae 0x3ec09480c901c5) (w 0x22220dfc1bf071a 0x6fe48781bf078e 0x20824d6c6131359 0xfa41e481d501b2)) (q (w 0x6fc0dd81bd00ca 0x25cc4d6879911fa 0x5ac0628c2e837f 0x23ac3f740c5897e) (w 0xfa63cc890f03aa 0x25c20083d71495 0x9cc3cc83e90016 0xb7c59f43e9921e))) (q (q (w 0xd5438387e31672 0x1ccc39a87390cfe 0xf442ac85d30da2 0xfa4309890f0452) (w 0x2a7c11a80c514f2 0x26b41398b0b037e 0x25cc3cc83870072 0x224428c851b0ace)) (q (w 0x20342e18b830b7e 0x25cc4d64039921e 0x2bb428c853b0b76 0xad44d640c5921e) (w 0x81c06283870a72 0x16d44e08039121e 0x3141c385390ada 0xe4448890f040e))))) (q (q (q (q (w 0x15c428c825c8073 0x243c44880390ae6 0xe341ac40399992 0xfe401382f704ae) (w 0x2a7c2dd844508da 0x26b41178233066a 0x167c48f85bf0572 0x1c1a0dfc90f1992)) (q (w 0x8d639987391672 0x26b429d81bf0bd1 0x167c2df891f0572 0x6fe48780391992) (w 0x17b211ac6130469 0xf4648782df900e 0xf421f4c4c70d35 0xe41c1859f037e))) (q (q (w 0xf5c5ca4039921e 0x33244878a8706b2 0x15c42b685b305f2 0x33242418a931122) (w 0x1ac46c41bf8072 0x2a7c2f883d70802 0x146c1ab8b0b051a 0x15b40df82590b66)) (q (w 0x224429c89db0ae2 0x3324241890f1526 0xcd44d641bf8072 0xf464878aff0bd6) (w 0x146c1e881bf0fc5 0x224429c856d0b66 0x243c2418cc91526 0x167c2dd40398072)))) (q (q (q (w 0x247c11781ca837f 0xf4225fc5bf0572 0x1457143d18a36 0x1cca2dac22513ca) (w 0xbb40e545f18c26 0x184c39a46d185ea 0x23f63098ac49043 0x26b24e0c51b1405)) (q (w 0x243c54f8a038572 0x2bb428c8702958b 0x2ce6309870695c7 0x17bc45f8a9f1359) (w 0x24b45014b95921e 0x280e2f6891f0b7e 0x30be487859f0966 0x170a571cae3100d))) (q (q (w 0x14640628d059382 0x1f4453683c7070e 0x30bc487889115c6 0x184c39c40c59992) (w 0x31601c80c4985f 0x30bc4798a0f0be1 0x17cc5c28a0f89ca 0xef42b685310bee)) (q (w 0x20841e28cc9121e 0x283a683c0c5076e 0xf1429885f70be6 0x33241db856d1042) (w 0x1fea507c0c5077a 0x283c596858d1382 0x15b468384930bc2 0x243c66483b7077a))))))) (q (q (q (q (q (q (w 0x2b123fdc0c5091e 0x178c2de8a0f9382 0x33241de856d0ff6 0x31b406283b7121e) (w 0x3141c183b11992 0x1f8c2968a068ff7 0x1f72296c821111e 0x14b40e087db124a)) (q (w 0x2bac0978a99095e 0xe1c48284430a62 0x1fec0628039100e 0x14b61e383c5121e) (w 0x28342218a3d0879 0x31401c8807115e 0x3324296890f0ff6 0x31626e8d028073))) (q (q (w 0x17dc2f98a930a79 0x30bc26e85390a62 0x208415b84e1102a 0x17b45078b870be2) (w 0x2e5429d89ad12e6 0xe466489b9121e 0x25cc2f68a0f0b7e 0x26e45ca853b135a)) (q (w 0x14b648780391992 0x14f601c84191991 0x14b46648ae3121d 0xa7418747dd8a7a) (w 0x27940eb87b30fc6 0x11fc24b806b010e 0x20841d88c6d0f3a 0x243c29c85e7070e)))) (q (q (q (w 0x112c12d89ad04b2 0x60c13e8b0b1372 0xe429e852d0fba 0x2241ac47fb9992) (w 0x2bb457f8ae90802 0x96c13e89ad0ff6 0x26e43ee844b0306 0x14b401c890f1992)) (q (w 0x184c39740398a7a 0xef42de452d8072 0x162451e80d50f86 0x1f7a29ec595102a) (w 0x7043ed88fd0266 0x12ec585827d06ae 0x2b1425785ed046a 0x14e416d82071526))) (q (q (w 0x14f42b685730b7a 0x243c66482f909c2 0x201c37f896e846b 0x29dc2f082348dff) (w 0xe0c1de8811090e 0x138429e86ff0702 0xbe46648039121e 0x15b42d983d0846b)) (q (w 0xd5467443d19992 0x222a29ec4af0bea 0x29da37fc22500a6 0x14f23eec5950bc2) (w 0x2a6454984af0716 0x8d43f183d10a72 0x332423b890f0be2 0x23743f142358a5a))))) (q (q (q (q (w 0x141128495061e 0x7841278b0b03e2 0x16341c383b10a0a 0x26b42f682b10896) (w 0x16545968207158a 0x20845498a9709ca 0x271c11b82590a72 0x17dc11a850d127a)) (q (w 0x8d66648039121e 0xe2e2fa85f310d1 0x1ce01c861300e5 0x243c3c3856914c1) (w 0x8d41db83fb1992 0x328c41043d18072 0x96429683d10fc6 0xa2414189ac87a3))) (q (q (w 0x243c2b488bf07a2 0xf4611a87871992 0x14f60f2841b12cd 0x8d43c38cc90072) (w 0x109c2c989fa8fbf 0x17cc24d85e91042 0x107c1ef83fb0bea 0xe42118a09185e)) (q (w 0x17c41fdc90f1992 0x1f7c20f83df15f6 0x1e1c664803907a2 0x1ca1e8c235076e) (w 0x332401c83d10a7a 0x26b21e8c2350f0e 0x243c1398277117e 0x16cc543453d9992)))) (q (q (q (w 0x107c1ef853d0ade 0xedc1e88b0b0fbe 0x243c66482350f0e 0x2b042dd42358072) (w 0x2dea20fc99707a3 0xd1c54f823304b6 0x17a445f85ef0b3e 0x24ba29ec039121e)) (q (w 0x4f429e87df8a72 0xe424d849f111e 0xad42e2453d921e 0x1fee11a890f12e6) (w 0x332428c8235155d 0x17c426e838a90d3 0x8d427288211546 0x17ac2c9838b985e))) (q (q (w 0x21a44d682730466 0x20643f18a431672 0x201c28c87fb046a 0x3324213890f0a7a) (w 0x201c28c870306aa 0x8d448784270a7a 0x1cc5a848699992 0x2044521841d04b2)) (q (w 0x14f440387e30432 0x281c410890f1992 0x201c28c870306aa 0x332411a890f0a7a) (w 0x17c42c980c480e7 0xe0c21e8a3f0b76 0x20642728c2f1042 0x14e41e7800b046a)))))) (q (q (q (q (q (w 0xe1a062c039121e 0x8d429c80c5037e 0x31dc2e240c5921e 0x201c2cf8c390bda) (w 0x243c4448235070e 0x107611a85ba837f 0xd5c2f88b3f1615 0x1f7461c8a3f0fc6)) (q (w 0x6fc1c1841d0bc2 0x206461784e5018a 0x14ec29882350072 0x31648788210a72) (w 0x30bc26e89bd095d 0xe1c51e85f10856 0x31428485190a1a 0x17dc2fa85391042))) (q (q (w 0x1cc48788691992 0x6fe4fd8820818b 0x17c45438c2f0b26 0x14344ff8807147a) (w 0x243c2fa85f30a32 0x17c41fd8574883b 0x2b0c2f787b10466 0xfee4878381096e)) (q (w 0x243c2f782330add 0x17962f285ba8a7b 0x290c59c82730715 0x14f42f285eb0b26) (w 0x8d440c83fb13fe 0x290a1c5c7e3121e 0xe2c4d68807155e 0xe2e48787fb046a)))) (q (q (q (w 0xa641c586330bd1 0x17d42f987e31672 0x31420e8819185e 0x8d4664886900e6) (w 0xe82039c355121e 0x184c33040c58a1a 0xfee2cf896a8717 0x26b4223831b099d)) (q (w 0x146c29d87df070e 0xe42b985710a32 0x1c41c5827d13e6 0x8d43ed807b1616) (w 0xc6e4878cc900e6 0xc6c17283fb03c9 0x1cc3ed80710716 0xb9648782351992))) (q (q (w 0x12cc40381e51025 0x2c2c1c5827d05ca 0x243c3ed807b00e2 0x88a172c0731992) (w 0x1ea41c3431b8dfe 0x8d466484b70966 0x1fec4d6438b921e 0x33242b4827704e6)) (q (w 0x3cc3de84ae87f7 0x1cc3ed84cd01ca 0x14f65218cc8883b 0xfec585841d1671) (w 0xe2c2dd85e10a7a 0x12cc5eb83870a32 0x332411a84b70976 0x2ce21c5c90f00e6))))) (q (q (q (q (w 0x1cc3ed82e50996 0x17c426e882085cb 0x1f8c1fdc3531546 0x15e42be84db0532) (w 0x332411a85f50be6 0x8d4501890e883b 0x332411a83fa8a7b 0x28c42be43fb89b6)) (q (w 0x22ec56842d585aa 0x26b42bc82f5084e 0xa643f1833507f6 0x17d42f982db05aa) (w 0x164c11a80731672 0x14f42ca8c2f0b42 0x243c1c582e5095e 0x17c421381be85ab))) (q (q (w 0x17cc2e18b831582 0x8d466480390bea 0x14f42ca8c2f0b26 0x243c1c582e5095e) (w 0x1f7c213841c837f 0x30bc0df82d50bde 0x2ce429e85930b2a 0x243c1c58cc90072)) (q (w 0x6fe29d8aac8073 0x4b409580230f8d 0xbd401987cd0426 0x255216ac51b0512) (w 0x300c16a89ad12e6 0x6240e08bd7037e 0x1cc66482350072 0x264201cc38b121e)))) (q (q (q (w 0x1ce28d881909ca 0x1bd201cc0390a59 0x199465582730f1e 0x2cd429d825b15f6) (w 0x1cc41880390e5e 0x2e0c16d89970b42 0x2c6c29c8b5a837f 0x6fc4488237138e)) (q (w 0x265c41880730b42 0x8d601c8b42837f 0x31a416ac5cd0b4e 0x245998935114e) (w 0x27042d0800f001a 0x15b42e185bb0a76 0x169c5a142e59032 0x31a440a89350b9a))) (q (q (w 0x243738b33114e 0x14ec58d800f001a 0xe2e172851b0072 0x1b9c40a82d51269) (w 0x229c634864d1636 0x146c007800d0012 0x1bc0ba42d585ca 0x107646c8ca487f7)) (q (w 0xb542b88ae31495 0xae416f42d58716 0x146416a85a10b7e 0x2bb44ff42d585ca) (w 0xb560df82d485cb 0xe2e40c856514c5 0xb34208896b05c9 0x173c5a142d585aa)))))))) (q (q (q (q (q (q (q (w 0x12be5168b4285cb 0x3544bf83350549 0x16242c58a9116c6 0xb544068595192e) (w 0x6fc16a86068a5b 0x6fc16a8a2d0072 0x13842968b008a7b 0x6fe0df82d50a7a)) (q (w 0x13fa296c1911391 0x2d0a1d0c3a1075e 0x10642b8453d8c12 0x1af45b581748acb) (w 0x21401580b88ad3 0xfc1aa86bc8af3 0xd3401f457d8332 0x15f62be87310b4f))) (q (q (w 0x2ea2f0c147007d 0x2f022f2c75d052a 0x28c5df45f18666 0x15f467681248c0f) (w 0x4aa304c06b0d7a 0x364085863385ea 0x18260d880330c12 0x6c4304801d0c65)) (q (w 0x275454c46098066 0x1024253875d052a 0x15f426b816d080e 0xd3401c81db0362) (w 0x18ce23b85e1007e 0x2ea37ac0870e96 0x2a6237fc0610836 0x2e6c304870380c2)))) (q (q (q (w 0xd3439880330362 0x1af43048477007e 0x1ef606c81668f53 0x5b43be84a703a6) (w 0x28405386330e96 0x182423b86f50f52 0xe401981b10afa 0x18262f0803f069a)) (q (w 0x135c20387030165 0xe401981b10afa 0x170c304803f069a 0x2e2319c2070416) (w 0xcc0d8863316ce 0x1af401f834d0e62 0x33f40b446338c12 0x2e420383610622))) (q (q (w 0x15f409682db040e 0x1cc401c80330362 0x18242f0803f069a 0xa237ac63308ee) (w 0x1840e98387075e 0x81c10080b100ae 0x37c01981b10222 0x184436477d81b2)) (q (w 0x170a3d4c0b10426 0x8c3d487c78416 0x6c43be812b0216 0x18cc23b86090066) (w 0x1df637a80d901be 0x74c1c380250785 0x82c02b80610256 0x1df405c80b3040e))))) (q (q (q (q (w 0x11dc37a80df01b2 0xcc0d886090c66 0xd4c01f4609992a 0x1d74084874a8c67) (w 0x1df60f286f58f42 0xf5c1c380350166 0x129c3ea821f00aa 0x5940b580df01b2)) (q (w 0x18242f8857d00be 0x1ea60d885e1007e 0x5940b483e51449 0x6c42f086d901ba) (w 0x1ea401f86090be2 0xb1408b80d68fb7 0xd41c38451088a 0x15c3ea829d0fb6))) (q (q (w 0x3740b4816507ca 0x18242f887a90db2 0x1ea60d885e1007e 0xac02f8a250db1) (w 0x5940b483e50f52 0x18242f881b10bc2 0x129c37a47db807e 0x17c0b580b3148e)) (q (w 0x1f6c06f80dd0db2 0xfc30485f10afa 0x1ea401581b10bc2 0x2cc253877c8deb) (w 0x37436c805f02d6 0x1df60d8857d01be 0x59409283e51531 0xac37a877d02d2)))) (q (q (q (w 0xfc30485f10f52 0x33b237ac1b10bc2 0x1ac64a86bd0afa 0xe40b6477d8dea) (w 0x49409182e908ee 0x129c02f809f0db2 0x6c42be816902ca 0x1bd401f86090be2)) (q (w 0x10242f2477d8efa 0x1d2c26a85e5880e 0x1ea62be802b010e 0x1ee23edc57d09a9) (w 0x17943ae80a5006a 0x2043a587db0812 0xd3401c87a90faa 0x1b6402f816b094e))) (q (q (w 0x1df406f80d901ba 0x18242f886f50bc2 0x1c4a2f0c03f0362 0x14022f2c75b0b62) (w 0x81c0ff85bd0b06 0x274447c838a8be3 0xe2e36c85f1175a 0x160c24682f70b79)) (q (w 0x76411b8b411122 0x2f0c187829f0716 0x1c342d7881b0eba 0xe2e01f8353069a) (w 0x199a2f8c2b9161d 0x17c436c86230bf2 0x1d742fa83110f62 0x17c635e85af1036)))))) (q (q (q (q (q (w 0x75a2b4c57d0ad1 0xa54304c9f501a6 0x258420c88eb16ea 0x1d742d7812f0ad2) (w 0xa561a98b0b06aa 0x8944f2805310ad 0x1632311c35303ba 0x14542cb85bb0886)) (q (w 0x87c56981cb0f42 0x136c30a41cb8616 0x984185c52b0abe 0x2bec402875d0a66) (w 0x764116823114c6 0x2f0c2fd86010bea 0xd34398870d16be 0xc1410a83531616))) (q (q (w 0xb2c32d4305807e 0x72c333825f19ea 0x15f43118305044a 0x1af43868b5f1786) (w 0x2c2c1a6873106aa 0x72e2f2803f06a6 0x14541938b2d0ec1 0xa7c2f086d90d42)) (q (w 0x1a1467a830f0cce 0xb6c17182cb0622 0x17d42be836506c6 0x1af43868b5f1786) (w 0x2c2c1a6873106aa 0xb2e0e5803f06a6 0x14cc3b0833514c5 0x18042fa830b0a62)))) (q (q (q (w 0xd4c5af8bc30bf6 0xc160ec870d007e 0xe2c11b89df1121 0xb2c182875d0be2) (w 0xd543868b5f1786 0xd4c585834d0e62 0xb2e0e585e5007e 0xc1612c825f0a6d)) (q (w 0xc3c4cb85831545 0x2f0c3ae85f10716 0x1cc41aa870d16be 0xfc1a98b0b069a) (w 0x15f450a430b8396 0x2a3c29986c88717 0xe2c2ca8583100a 0x1cc45e186010bea))) (q (q (w 0x2d7c01f8353069a 0xc8c274438b8e1a 0x157c47385db0756 0x2a1440281f90a66) (w 0x1b5c2c985b30b2a 0x2f0c2fd86010bea 0xd4c38685af16be 0x7e601f834d0e62)) (q (w 0x128435084a71651 0xb7c1e388051502 0x287c479838703f2 0xe2c16582171786) (w 0xc2c0e58b5f061e 0xd4c58583050bca 0x16bc01f834d0e62 0x2dc42de41f98e1a))))) (q (q (q (q (w 0x15f4299855f0a12 0x2c2c18286010bea 0xfc1a6873106a6 0x268210bc70d0b5e) (w 0x14fc0ec8a9905ee 0x1d845318b851566 0xe2c0fc8583042e 0xc145af830f053e)) (q (w 0xd3439883531616 0x179438685af007e 0x2c9418585590396 0x2c2c2fa857d0616) (w 0xfc1a6873106a6 0x2dd40a787d48397 0xc14473840711d6 0x4bc2b485e50b5e))) (q (q (w 0xd3439883531616 0x2f0c0e5829506aa 0x7e601f870d16be 0x2e142ca84950b19) (w 0xc1c18681f90ec2 0xfc3868b5f0396 0x79444c89de8397 0x97c49e8667080e)) (q (w 0x196a0fcc57d04b2 0x1d740fc82179756 0x2c2c0e5874b19f2 0xd341a986bd0e62) (w 0x17d42be803f06aa 0x72e3868b5f1786 0x7e60ed81dd051d 0x268a14ac8390d09)))) (q (q (q (w 0x103c26a42cb88ee 0xbae1758bd4860b 0xc2e2dd83130b85 0xcd43b085c91685) (w 0xc4e3ad85450db2 0x2d0a191c5c90a79 0x984296438b8396 0xa562be82948757)) (q (w 0x1eaa274ca991019 0x2f945a145378afa 0x74419289ea8a7b 0x5ca2b4c60f00ea) (w 0xb742b4813101de 0x1784350853705c2 0x1d5c39883ab0d0a 0x1c342be873f0dae))) (q (q (w 0x325435e8b6b0c1e 0x3be01f834d0dee 0x1c3439882611161 0x3bc01f834d0dee) (w 0x4c62a588b681df 0x169c39882950e19 0x234435042958dee 0xe42be82950bc2)) (q (w 0xa5637b85a70e62 0x1c3417184e90d09 0x15f439887ab0e62 0xc4a2b4c5a70dee) (w 0x2cb45c28aa90a2a 0x1d6401f8569096e 0x72c2d3803901de 0x2ae2077c2950ec2))))))) (q (q (q (q (w 0x1e842008403078e 0x12cc1c28a2a852b 0x1af42be8cea8627 0x72c077853c8ad3) (w 0x1bdc2d380390a96 0x199c253830481df 0x169c01c857d01de 0x17bc18885f88a7b)) (q (w 0x158429885d50ec2 0x2d0c29e840f060a 0x1cc413080ef0cce 0x325435e85a70072) (w 0x1bdc2a581cb0afa 0xb6c29b86f681df 0xd3439840ef81de 0xfc1a9803f01de))) (q (q (w 0xc8e2a2832281df 0x250a278c1dd09e1 0x14de2f48a2907be 0x267451483091845) (w 0x1712184c595170a 0x112c248453d9532 0x17b453285be8b8b 0x15fc1c545d58b3e)) (q (w 0xe2e5f286330dee 0x2bfc1f185670a79 0x2d0a29ecaa90b42 0xd3401c45678aa2) (w 0xe2e01f838b0aff 0x1d7416d851b1659 0x298a2f0c38b01de 0x3bc3ae83350a76)))) (q (q (q (w 0x127a2f8c03f0716 0xe2a30ac585061a 0x1b442b446238b2a 0xfc1aa838b165a) (w 0x215c3a5807b0be2 0xc3c4f2822500a6 0x11141c3850f092a 0x1af42c5858d09c2)) (q (w 0x17c41a986f706aa 0x17ac1c585ed07c6 0x3bc3ae803f0c46 0x81c47c81828a1f) (w 0x1b6428d8b2d1032 0x188c2f6850f053e 0xfc1c580ef0eba 0x213412e40ef8be2))) (q (q (w 0x163410384430ade 0x165428d8b2d1032 0x1b642f083608717 0x17c407783110662) (w 0x15f42d380390e62 0x17242b340ef807e 0x2d0a2b4c75b0a1f 0x72c2b445a78aaa)) (w 0xfc07787610afe 0x77c03f13c6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,123615100291544634567647238),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1089957979229143095),(16,118761685377159),(19,15637995687),(28,1572993),(31,14362820694),(34,544755279439118145865691332752),(37,909811795714834464),(39,36876296263881447094837295),(49,76472122120488911333630093),(51,517946396499173414),(57,1139543212379799721),(58,122406174417886809864421391),(76,927837191354318991),(77,117658348617879),(86,12953460790),(96,282270278373146871828672757766),(97,16241279009),(98,8892371099301103386824),(99,66498926925102680015872140),(117,117658348617751),(119,1753174),(130,47834259185689),(132,62128581632032),(140,537328847096122237376208683148),(143,36558171682005433899783182154179158156),(152,508932598966394894),(155,64683361205121973517738066),(169,837756402579759239),(172,121508115734677),(174,62871116281940435107168392),(182,70374918914080),(185,17594266632214),(186,17594266632206),(187,17594266599438),(188,102258205646891),(189,1139544310079357082),(190,139102516641946),(191,132506655146150),(193,1085489020795486384),(197,247715023881977881),(202,292759816382890001),(205,119305602301984),(207,105563586428961),(212,16241320050),(215,1040450824827379878),(223,1139543211372970062),(224,105563720646689),(226,16913416315),(227,576523981403512891),(228,91819019944070),(230,98416089710726),(231,124804368777350),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(239,13826007151),(241,1085484072389058733),(242,132505379938449),(244,8523413693780991524998),(245,1139543211708588208),(246,1044962121572753543),(248,95668787273862),(249,126456253759655),(250,972895730300936330),(251,126455515504774),(252,1080969475833340078),(253,1621361293842251815),(258,1040455772025503878),(267,294653608033182348305372545055),(270,2150183021712667094620374800023562),(273,102266259734699),(274,95669055742090),(275,130304611541130),(282,105561304514670),(283,132506654998701),(287,8707655931444491026493),(291,67078129041473),(296,11879637135),(301,132505379643537),(302,1139543212782420168),(307,123616834470152191827386402),(309,8966090515553747280019),(330,1040448076047851662),(331,58337054090517623562469515),(333,9298086840439994327101),(338,102266662445202),(339,133053390684339),(340,133052988022930),(341,134704335896755),(342,4722875449006535335984),(346,139104060121269),(347,139102986346675),(357,119305400754205),(358,1139545412074086607),(360,9003051564291706945705),(362,9335137987568378314830),(367,139104597115068),(370,576525631207882811),(373,133606233612469),(384,1139544309005484189),(386,576522880884670481),(388,9335147007962644963507),(389,1044953873692033176),(393,16980508885),(394,4612194960923368480800),(397,1089988769246183595),(398,1085494517279621265),(401,68727396507755),(436,869293696008462390),(437,117570471193471488694116358),(438,562982392370028573),(442,64877025058838),(447,14499591248083033849922),(453,1139544312562204841),(454,972895731106177177),(464,8560329705974331482318),(469,38689795484593007452479513),(473,133606300901577),(488,9003047054646242328782),(489,78617229123606),(499,130302598029450),(500,7084252321034669383702),(503,1085495067505336465),(504,599201668846718320734204461070),(505,495439944778039310),(506,4058639521273291857951),(509,211686776753045521),(518,544756790596415182150296567953),(526,1035930172098207758),(527,9003096594242143404238),(528,131955422773392),(529,117112015798416),(532,1522279351851835410),(555,73752592536779443454320793),(558,8928800659505855479921),(559,531473140380483606),(560,1139543208419901470),(561,531472590289027094),(575,936862535235281035),(576,3894658446553275118810354003574920),(593,120959836307539),(596,15053106169082238533698),(597,15052993575241854238749),(599,1035941172583809142),(606,139103053611165),(607,134154915651755),(609,486447590205251631),(610,67078129066063),(611,32437673631766),(612,463918595744325646),(613,391843406298734606),(614,355810211233259542),(615,1085486271613731000),(616,65288783476248604570755208),(617,4868288394206781780601626946142296),(618,70374918848544),(619,70374650413088),(620,134706416558269),(623,15906513073),(624,1884387),(625,16242229475),(626,1982691),(627,1049407440238239823),(628,1139544310079226009),(632,139104328581301),(633,553993337540452377),(634,8855274904080005603375),(635,35667554925223303713710118),(636,35667370426252419142180911),(645,127008090103977),(647,576529479699882031),(656,508963937866612783),(657,508955141706620960),(659,833234654902837280),(662,4722659247085215539225),(667,76473561182723634733170895),(670,76473450263543120840237209),(686,4612194985665668907088),(690,1085497266461343889),(691,576527830432440367),(700,62870636662092568835793031),(701,16108011631),(702,14362001441),(703,1532033),(721,4058644027621698297887),(723,576527830432407599),(730,8486466158037782855851),(738,995414829023428760),(746,76472675630912353593729056),(747,1135039611745673331),(754,14362271850),(764,4722659249833927499793),(767,1049465171377447046),(769,118208171524243),(770,133054732320879),(771,537329149327595157081480634511),(772,8965959892469365686406),(776,76473487292155195501846575),(778,1103515514134028467),(779,8486466158039661658246),(780,14942159955973048975366),(781,14315123789751604543522),(782,15089887040847405711394),(783,14499591230488700059682),(784,1040450275608092807),(786,7527100332376132321416),(787,120956615057555),(788,14942313105852063088706),(789,62128313196576),(790,576523981403381807),(792,711649014735487006),(794,1035908187906162790),(795,1089951383434608754),(796,15052993570294320398402),(797,114907555790880),(799,1080944184179867760),(800,702641815480746012),(801,7711662356395339276303),(804,576525630670594095),(805,9039467613147485446204),(806,80273610948714),(807,1040449725315334291),(808,391843406298734618),(810,1080949682140225564),(812,62127709175822),(813,535964093543481376),(827,684627416971264024),(841,508942495175229478),(842,1094493471136932041),(847,1135020366264770638),(855,43432789884945),(856,391843957598208031),(870,80273610948662),(871,837749804301860922),(873,1035947225669755014),(874,927821796849270862),(878,396364600662482975),(880,47833453879321),(881,127557845721241),(883,98968060395688),(885,1135006073687965820),(887,139102717935797),(888,8892375600151817486536),(892,127008089907353),(893,120960373448861),(894,1139544861982916817),(895,72845344589573134576918664),(897,977367441071022221),(912,117660227428438),(934,126457662595150),(950,131956831346800),(959,133605160050886),(960,1080969473349263407),(961,62127709175878),(962,131956832059503),(963,14832836817),(964,113813011112078),(965,131956831797359),(966,508932599234945041),(967,4722659247634904252433),(968,932357836364963985),(969,119311441690777),(970,48383880863775),(971,65289926854581615318982670),(972,972895730972352647),(973,119311240405195),(974,977397681265098894),(975,936862535705477262),(976,116562259992721),(977,954876934080757899),(978,936862535436583047),(979,4058747597217511890986),(981,508942495779250208),(982,76473487400254785128300658),(983,968386083560824967),(984,132506654843053),(985,481917598943272974),(986,98416425255046),(987,1094477525801844870),(989,562985691509030944),(990,66496823744058005826723980),(991,8892366588004559020166),(992,247715573772001294),(993,102266997989522),(994,139104596893867),(995,118759605280937),(996,76472675527300427052957836),(997,1040449725315334286),(998,127557778735257),(999,139104530088114),(1000,9335147008512401014996),(1001,12952387614),(1003,14563532854),(1004,6973580914923319853086),(1007,9335137999114122969294),(1008,119311240364231),(1010,86322065752122),(1011,1134987379708313724),(1012,864771402066083904),(1013,1040449725382910154),(1014,114912522731674),(1015,139102114128026),(1016,127008760782983),(1017,680108418677530674),(1018,118211795427475),(1019,16980517057),(1020,1040449725516693654),(1022,73753441105019577429360699),(1023,963857192078991494),(1024,117660630048832),(1025,117658348347422),(1026,138552827412599),(1027,16980353224),(1028,7969862722541807894664),(1029,134154848501913),(1030,139104530137272),(1031,1085481323207401670),(1033,132505111437488),(1034,139104530219186),(1035,130306356682952),(1036,139104530268376),(1038,1139543210836205744),(1039,711652314142883979),(1041,121508719665298),(1042,62871780463815627174445190),(1043,120960373612683),(1044,131951999442974),(1045,127008761045161),(1046,113260301770782),(1047,1134992872366907451),(1049,1134992875118403645),(1050,927847083804196911),(1051,1094498968359354514),(1052,4169256924873861890073),(1053,116010960453811),(1054,73450730012249808406995078),(1055,116560246309013),(1056,133605831139506),(1057,7563885732483294199948),(1058,596757225119548087985425981574),(1059,62128312811537),(1060,132505111175335),(1061,3210089283435748392991),(1062,132505715417264),(1063,16107552879),(1064,1040445877024571527),(1065,8375371309099063795786),(1066,9297861607130701094938),(1067,113813010727054),(1068,4501523500931586908186),(1069,37783433404501632085671978),(1070,132502963200105),(1071,972895731307823254),(1072,7084382987553988771984),(1073,14094540954),(1074,8966158070098450612428),(1075,7933045819780329840790),(1077,65289669010057027776749704),(1079,113812742193233),(1080,4353949547791886106646),(1081,481917598876090382),(1082,1044962121573064870),(1083,455612715245090992391564951686),(1084,968361341193633816),(1085,563012083009683516),(1086,936862532081139847),(1087,35738154827808),(1088,4501523500931586908202),(1089,4353724365610353369110),(1090,797207507151323168),(1091,806209208243904534),(1092,139101778206877),(1094,8855477601807164031120),(1095,120960373448863),(1096,132505379938511),(1097,4058747597217444741134),(1098,1085481323139809415),(1099,563014832191553595),(1101,134706416214162),(1102,133605831139509),(1103,1094498968694898834),(1104,4722659249284775673885),(1105,977399330801049742),(1106,64987289904618694272794760),(1107,1035926881885814886),(1108,644075223075119146),(1109,86871888756769),(1110,7969961830324536705174),(1111,139102315430088),(1112,463901001410535438),(1113,4353683833214512390169),(1114,644062579161038879),(1116,76169189473097531070529568),(1118,8117513261617339621523),(1119,139104060407989),(1120,1089992620221554834),(1121,1103514963975757970),(1122,4482848325663525781442146834940040),(1123,927828394320977935),(1124,1139544309810544779),(1125,508966136822898735),(1126,68724845707293),(1127,851250702679670816),(1129,9297875170711779197052),(1130,4612194960922563051549),(1131,1080959577744744497),(1133,932325396946477086),(1135,968389382498336903),(1136,1040445877025054862),(1137,16107815023),(1138,133605092835482),(1139,563012083009585200),(1140,1040449725315760270),(1142,1135040162575352020),(1143,309520977762821076142776508458),(1144,7084252354570109820987),(1145,127008761307337),(1146,121510599164104),(1147,995413729243439254),(1148,139102785249468),(1149,1085485721589465289),(1151,118211594494102),(1152,62129655578703),(1153,4058639516323945988113),(1155,4353895502396998934550),(1156,8855274911783164182555),(1157,1040455773166624934),(1158,13825335343),(1160,977398780709625990),(1161,535978939030700055),(1162,133605160050838),(1163,133605831188693),(1164,133605831123098),(1165,553993337540182041),(1166,134154848641193),(1167,16376332457),(1168,648548036309671951),(1169,783705503623798799),(1171,562985691509047322),(1172,68727664984174),(1173,127007620407462),(1174,139104597278893),(1175,120960373604556),(1176,1135039612819579088),(1177,927828388281180175),(1178,1089970077414260850),(1179,563012083009732682),(1180,139103052415004),(1181,118760611709065),(1182,132506654998704),(1183,531473140380385302),(1184,128100621664310),(1185,1035945575999725773),(1186,1089973372995944558),(1187,515043509127709532471063355532),(1188,1040449725517127830),(1189,936862535235395729),(1190,837768498281513018),(1191,133605831123122),(1192,355801964828868625),(1193,8929188015255713890442),(1195,1040449725382910157),(1196,810742502202261534),(1197,133053860028530),(1198,1049431081818857606),(1199,576529477686001693),(1201,55616491349509745386070151),(1202,1135009371282956318),(1204,8892371025623823908896),(1206,1044962122311000233),(1208,118761685926023),(1210,114363102478471),(1211,103916332540050),(1212,7489927593560938135594),(1213,12685041819),(1214,8486475169637500305608),(1216,126457662529583),(1217,111611974123661),(1218,138546720366646),(1219,355820107844632593),(1220,15906521293),(1221,116009685147786),(1222,13825335350),(1223,1135039612819472587),(1225,716158662817660982),(1226,1040455772629491847),(1227,134156593717464),(1228,770176012641493006),(1229,15436013655),(1230,139104530301148),(1231,86865042743313),(1232,1098999819476074648),(1233,68725382848541),(1234,139104530301128),(1235,4722659249834531463193),(1236,7933032281490435760271),(1237,950373334117474446),(1239,1139542662556877013),(1240,133605428011155),(1241,977397131509285006),(1242,134154714284185),(1243,1044962121035858055),(1244,132505044066449),(1245,115462278439051),(1247,138554371612844),(1248,132505111306409),(1249,391843957598109727),(1250,1040450275608510671),(1251,132506990731472),(1252,4722659247085215547417),(1253,968387729405624455),(1254,8375758671996754477194),(1255,1040445326933483655),(1256,1135039612819210412),(1257,576527829895405623),(1259,1135039612819472588),(1260,576508586428203033),(1261,1085494518219399373),(1262,1022385842474016842),(1263,1094507216106094805),(1264,1135039611477287116),(1265,1531950),(1267,549504033309073455),(1268,936862535235526815),(1269,4722875425365692899360),(1270,1139540462862344379),(1271,549504033107746847),(1272,576525630872313915),(1273,1139543210634641553),(1274,133604757168309),(1275,131955220422710),(1276,932356186829086859),(1278,72846303590543996907642912),(1280,1080912294382583840),(1282,65289410570967669760229511),(1283,1302574),(1284,9335147008512400982216),(1285,91819019985034),(1286,14765605011),(1288,98967590600758),(1289,576523981604872279),(1291,1044962120431968431),(1292,118211594109078),(1293,113257147588662),(1294,133605831123154),(1295,133605831155925),(1296,35738087718941),(1297,11744493598),(1299,1022428724232855659),(1300,1139544862251253964),(1302,15436726383),(1303,698105774689484831),(1305,544757697290793403921059741836),(1306,118211594018951),(1307,62871485144761566481203340),(1308,869298643206905910),(1309,70427898814747242860322966),(1310,1139544312562475208),(1311,1085494518957662409),(1312,127008761372873),(1313,132506990485680),(1314,70427603630808318149271692),(1316,115462546604170),(1317,139102986313901),(1318,869298643206905995),(1319,62871706699349633019265160),(1320,8892199941622528737425),(1321,113259899117592),(1322,128108541042822),(1323,1044962122311327951),(1324,1094498968695120058),(1325,5903674262249740050567),(1326,932325396946477110),(1327,127008761258150),(1329,139104530301116),(1331,130305752416427),(1332,8966135536152227135542),(1333,1040450275608019079),(1334,1089992070465749194),(1335,1040449725315776659),(1336,1135039612752355529),(1337,14765211723),(1338,97318457401482),(1339,8929215041255417430220),(1340,534854176828936409132123234440),(1341,139104664256712),(1342,131957301805227),(1343,14832697501),(1344,111064097464474),(1345,69823804979456633365446790),(1347,1139544862318362829),(1348,139104530145495),(1349,65288672696703320975310984),(1350,9298249016766092738771),(1351,1044962122311336110),(1352,139102717911193),(1353,14564384972),(1354,133605830910133),(1355,8560329705974532849870),(1356,14564294809),(1357,1040450824424702118),(1358,9298249016766092779736),(1360,127557845917849),(1361,1085494518957670574),(1362,544755278406032920444406988938),(1363,70126220951342823417389230),(1364,139102986395829),(1365,435806883542358030672054009992),(1368,716156463526002742),(1369,1139544862250991788),(1370,869296444452053046),(1371,576527830432489519),(1373,1139542661885690056),(1374,9335092949373081411738),(1375,1134993977985957921),(1379,8375371309099063795754),(1380,977396581753471115),(1381,1080950780377014302),(1382,1085466478256726161),(1383,1089992070465708237),(1384,7969961829221736317074),(1385,114363102224523),(1386,83015275634714),(1387,95668787273871),(1388,117657945587801),(1389,95668787273867),(1390,138554639777961),(1391,64383048328715367900954771),(1392,120959836332171),(1394,968388282986668167),(1395,35738154893344),(1396,121510599155912),(1397,139102315413658),(1399,1089954680358510679),(1400,65289410570967669760229521),(1401,7121294485151041167390),(1402,35737886392352),(1403,1094498967956816050),(1404,12483256435),(1405,132506990731440),(1406,7490215850328657715346),(1407,139104060137653),(1408,133054732394574),(1409,626464157735231702525732356240),(1410,869296444452093982),(1411,131955220668463),(1412,119311374590104),(1413,1425454),(1414,864776894657339417),(1416,711653963477475462),(1417,128103306305670),(1418,119311106187418),(1419,995414279334748358),(1420,4612194984014454841361),(1421,124806650757288),(1422,98967590600871),(1423,1135041812513841332),(1424,134156727894231),(1425,133605160050823),(1427,120959836577949),(1428,4612194984015327404061),(1429,995413729243398294),(1430,139104530268344),(1431,14027399352),(1432,1135040162508054697),(1433,98967590600810),(1435,1035941169227751463),(1437,15435948079),(1438,73148867100368276086997039),(1440,1085494518957326504),(1441,70376932425838),(1442,517946396499173398),(1443,85772108693537),(1444,1085495067438088337),(1445,133605092442262),(1446,133605092892873),(1447,133606300901530),(1448,355810761995796494),(1449,265742616665235481),(1450,4722659249834464370713),(1451,3800385093794521276447),(1452,102264782938136),(1454,8854941606369753817114),(1456,8855301948225745174700),(1458,72542412014223955658661931),(1460,3209999211442194341917),(1462,14942425704639981224002),(1463,56825306493165181198278795),(1464,833228057832972320),(1465,133605428256915),(1466,1040445877024596103),(1467,1139543211708489904),(1468,563014832191529019),(1470,128100688822351),(1471,8560329705971848167591),(1472,132505043869835),(1473,132506655064248),(1474,139104530170044),(1475,134156593717432),(1476,562985691509096480),(1477,76472675437228434505547921),(1478,76171219002310742278537423),(1479,4239479217460481894408915371786376),(1480,576529479699906619),(1481,15638225065),(1483,133605159870645),(1484,38690016845524641283047447),(1486,7859033637662647066764),(1487,932355633516232839),(1488,7822351844535633559687),(1489,66496823753066854013345931),(1490,8523373161384681005198),(1491,76472675473257231524511897),(1492,626468994619191869697254850716),(1495,62870046285209169762017416),(1496,508942496047685664),(1497,133053457252382),(1498,133051511169054),(1499,66498668206754957038444558),(1500,138554572234864),(1501,8154420235271450837128),(1502,1080977168656080974),(1505,15436791927),(1506,810742502202245148),(1507,134155922120857),(1508,1080962878159519856),(1509,1099003116601573545),(1510,5866771765803084726378),(1511,1135039612819316912),(1512,41875144472763757057525538908229812372),(1513,72846488535428975929393296),(1515,105563720744993),(1516,1139543212379734221),(1517,1089970077414260855),(1518,15436013683),(1519,837755296490463263),(1520,837768498281513083),(1521,16241868923),(1522,133055269265494),(1523,4353823444802960932895),(1524,16912957563),(1525,106111194497130),(1526,113262180917326),(1527,8892353066758370107560),(1528,102265185591326),(1529,1089973375009251358),(1530,869295894763380881),(1531,138550948356203),(1532,16913399937),(1533,12483256374),(1534,1080966172666880043),(1535,138549069307934),(1536,138554706968699),(1537,105563720712225),(1538,86871619674145),(1539,126454038716440),(1540,86871888822305),(1541,1135024764043100249),(1542,869293696008462448),(1543,86871620321313),(1544,1135039061318017102),(1545,465519862336850895076083253388),(1546,720663362091008142),(1547,133053457252416),(1548,1139544308468514984),(1549,76473524226176294021570712),(1550,131953878589552),(1551,85214298890262),(1552,1135009369000632363),(1554,1089941486756053102),(1555,977373488317800582),(1556,1040450275608486038),(1557,1135039612752240809),(1558,58337459990950886725853323),(1560,8929260029966650622066),(1561,1094492917622554763),(1562,435805674616520401644369838214),(1563,8855148809891132743705),(1565,133056342933615),(1566,138553901154415),(1567,126456320352314),(1568,133605428486346),(1569,3947959048583220944927),(1570,133051108515864),(1571,1080966173405634672),(1572,927844337710162058),(1573,508963388580814862),(1574,105563317993505),(1575,864793393237540897),(1576,111064097464459),(1577,55616380669045303061651592),(1578,6641602569793717756041),(1579,1139544310817661106),(1580,56825306493165181198278796),(1581,133053792870464),(1582,927847086958428193),(1583,139102315061402),(1584,1035933478015516705),(1585,7084261373319203307553),(1586,62871558931738411075223692),(1587,126456723005504),(1588,1035908187906162799),(1589,133056343007334),(1590,1085484072322023622),(1591,1135012669683376192),(1592,126454441304094),(1593,36557907971070132391120708948521549968),(1594,8486466158036507517062),(1595,7084401006901038776476),(1596,133605830647955),(1597,83572547919905),(1598,5756041752418271633441),(1599,119311173255368),(1600,9335133486167774265498),(1601,936862535571259531),(1602,626470808745917169124538679442),(1603,120960373604491),(1604,65289853522512868277403784),(1605,120960037904523),(1606,120960708993171),(1607,4243016880121228550169),(1608,1089988771460898955),(1609,133605428469966),(1612,8892371099301304778958),(1613,1135039612752511150),(1614,4243142982560129671193),(1615,534854175943384603354314457224),(1616,4169428061659701846030),(1619,126456723071040),(1620,105560230076447),(1621,927847086018904097),(1622,79171951271969),(1623,105563720335393),(1624,105563317682209),(1625,1094507216106094773),(1626,113262583472192),(1627,5866722220709424185450),(1628,15436013674),(1629,102266997989527),(1630,9003105609687802462407),(1631,8966135552100313743546),(1632,1085494517279613073),(1633,65289927079803932852248712),(1634,1080977170870444062),(1635,475421871420022898149662179361),(1637,247715573772009497),(1638,8892168412026620747834),(1639,138552290582606),(1640,1040455773166362759),(1641,1044962120432033961),(1642,85214298890254),(1643,7932964730244871307328),(1644,355810211233259546),(1645,2914833287466285522969),(1646,86865781112865),(1647,47758178162401255006527520),(1648,139102986633397),(1649,138552290541679),(1650,7674696810111240904840),(1651,265729972281516046),(1654,83015275634702),(1655,69521130672061125061558328),(1656,914291202865094670),(1657,1581102),(1658,211686776753012753),(1659,1089998117846769867),(1660,294663884419202946561789394975),(1661,576527830432210991),(1663,120960843423898),(1664,66496823744058005491163275),(1666,1085495068042330281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282a0e5c5550f4d 0x1fb4252892b0876 0x163422887a08ad3 0x73c0a480d1012e) (w 0x10142b48495040a 0xc342c6409787fa 0x29fc1c3815308a2 0x25c048801f1256)) (q (w 0xf742028569092a 0x1e04125409787fa 0x2d9427a4153869a 0x7840a9824b049a) (w 0x2c2c20a892b109e 0x25c04080490fda 0x25e202806b07fa 0x54e23c847b0c71))) (q (q (w 0x81621b84350551 0x1c64126c60b12bd 0x13d647d8a8088f3 0xe22b4c5531685) (w 0x2bf424f45e186a2 0x63445045eb8936 0xe44148b428be3 0x7540e9828e8c47)) (q (w 0x18e62d58b428c67 0x1d0a333c5fb10b5 0x14a61b983770a52 0x23a2350c3cd10ad) (w 0x251235ec08b19ee 0x6a435e876f0a8e 0x1af61a9834f0072 0x89e12b8ad3044d)))) (q (q (q (w 0x15cc2b8839914aa 0x106413e8ae50806 0x22c1a986bd0ef2 0x6b40db83588d7b) (w 0x2d2405a80b71626 0x1b2414582348d93 0x2c2c2aa8be30352 0x1af41cd8401008e)) (q (w 0x1b4620183990ede 0x2e236bc1a90469 0xe1c0da87f51626 0x1b241ec823d00d2) (w 0x1b5c14585730aca 0xe3c1cd84010c6e 0x1af4585855517c6 0x1b4420183990ede))) (q (q (w 0x2f8c2aa8c248d93 0xe643b786bd1616 0x1b243bc860f0806 0x1b260378ca08d7b) (w 0x24fc231843f0851 0x2e0c2d3876e8853 0x300457781a905e6 0x2c2c23b82f90fee)) (q (w 0x33ea21fc95b069e 0x2f8c2b344638352 0x2c2c1aa81a90eea 0x169e1a8803906ae) (w 0x1172368c7cb0ebd 0x11761ad80390352 0x15942018027044d 0x106413e808b1692))))) (q (q (q (q (w 0xd6c01c8566804f 0x9c5858775044f 0x1b5e22e87790352 0x2e0a113c2271615) (w 0xb8c34686d99532 0x3cc36846f585b6 0x30ec0bb86d181ca 0x1b1406181a9048e)) (q (w 0x10a43af46f78b4e 0x784283890b0712 0x18f41e386f505ae 0x4bc09a800310ae) (w 0x6a4372874702e6 0x169c36286d10186 0x1bdc03682471876 0x1de42d386c50352))) (q (q (w 0x5fc618413589ca 0xd6c01c84e50352 0x89c38b813504aa 0x1de439481a90eea) (w 0x4d636b866f08ba 0xe409a86051685 0x118a09ac1a906b6 0x89e1a78b0b12b6)) (q (w 0xd3c58581a91679 0x10a609a873912b6 0x1d7c1c4843f0db9 0x19bc20c86bd0806) (w 0x169c362806b00de 0x1d4c1a78b0b0e2e 0x4d439c8729044e 0x1e6431b443f8852)))) (q (q (q (w 0x13d41e383cd0f26 0x286421584371122 0x3a4079868d0ebe 0x4cc355817701ca) (w 0x169c36280c3025e 0x1d4c214843f02ea 0x4d439c8717044e 0x1ca42d386c50186)) (q (w 0x89e0218068826b 0x4d2214c0c319b1 0xd40dc413597c6 0x201c03480b7016a) (w 0xf54527443f8976 0x118e1a6813488bb 0x2bc227ac0310251 0x32409445a78362))) (q (q (w 0xbd43e6843d019e 0xe0c1c080371532 0xe043d740c98a3e 0x14b629687168253) (w 0xfc62f9807b07e1 0x1002302c4cd1615 0x17cc467463d9152 0x145e28b83c28d57)) (q (w 0x23d235ec2e31165 0x1b160918127077e 0x1032368c13f02c9 0x1f842e140af815e) (w 0x2382206c5bd0b3e 0x17cc3c746d78f42 0x1bde2f983648deb 0x2ea386c4770c55)))))) (q (q (q (q (q (w 0x1e1c0c14729836e 0x1cc630786c28307 0x1a1a39cc78b1685 0x194a3a5c6bf0326) (w 0x984473465388fa 0x2d0c2d481a88ea7 0x1576662855c8eaf 0x30d23acc1771769)) (q (w 0x12ba02cc00500b2 0x182c36344af97d2 0x2e1c24682f68ebf 0x77412d859713be) (w 0x2134248476183b2 0x12465c38b83089a 0x100a3b7c00518e9 0x2b3a3bec40507aa))) (q (q (w 0x62c62247a7896e 0x1ee61a98be28f53 0x18ea3eac2b70551 0x14642b980c30be6) (w 0x31123edc4a7100e 0x24bc46380c90f82 0x146c2b982cd03ca 0x167c1c380c30e2e)) (q (w 0x1f6c2f785390bda 0x1ee45858355176a 0x17bc3d681c517c6 0x2f8c0e287db1552) (w 0x105448e8a768193 0x18442ea42cd8706 0xf7c2f182cd070e 0x24d428d85730ade)))) (q (q (q (w 0x1f6c55480c9066a 0x17cc06187f718b6 0x1ee458581c517c6 0x30c3e087168193) (w 0xa2c2968c5a859b 0x17cc166806f0cde 0x1ee406482591616 0x2a6424587a6859b)) (q (w 0x7143fb8b01037e 0x12dc46785ee882b 0x96406185f30a72 0x7143fb8c5b0192) (w 0x2a8c5ab8c6a8a5b 0x139420a852d1532 0x1ee406482591616 0x2ecc38b82cd0d1a))) (q (q (w 0x54431b40c997c6 0x1a343d780ee859b 0x10561c080e901e6 0x105620a80c302ed) (w 0x19bc1c987a10805 0x1ac03d806f1602 0x2f8c4f18383082a 0x10565f18bb30e2e)) (q (w 0x223c09784291769 0x2b3c21e8b0112a6 0x1c0028be3070a 0x10a60e28415100e) (w 0x201c0038c8515d5 0x10a41aa8bb5145e 0x2f8c5f287b91616 0x71420a80c30192))))) (q (q (q (q (w 0xe6c3cf44298e2e 0x1bc580866f0f42 0x5d41c2806b00f6 0xd545da84290186) (w 0x14b65858be3025e 0xe1c215844d12e1 0x2f8c18385ed0a5a 0x10a40e28415100e)) (q (w 0x98420483f0860f 0xf6458089ed18b6 0x128421583870fde 0xd545da830715d6) (w 0x3243bc8be31616 0x10a40e28415100e 0x24c1cd877c860f 0x2f8c1a9830687e3))) (q (q (w 0xb360a782cc860f 0x2f9463580f3120d 0x2bac5248a1911e6 0x17ec14980d50f6a) (w 0x18dc0e282cd09ca 0x2f8c1aa8bb5060e 0xc3c03a8998882b 0x17f4114833503a2)) (q (w 0xc3a214c2dd05c2 0x71421482250d56 0x30c3b387470dca 0x9841208be3059a) (w 0x2f438b80c90ef2 0x30c3d583070c6e 0x2ed420a80c90ef2 0x30e5f1871706aa)))) (q (q (q (w 0x10564038c8b1575 0x10a619a821f061d 0x2a44006851f0dc5 0x2ed41d5868d091e) (w 0x10543bc85f306aa 0x7145f180c90186 0xaa421440c98e2e 0x30c00580c903ba)) (q (w 0x2f8c18382cd038a 0x2f8c4f18be3182e 0xe0c2158aea8187 0x17cc17189a68193) (w 0x1a9c1968c5b0622 0x1c4c0e28be3066e 0x15d2166c0c30b9a 0x178c53683d5110a))) (q (q (w 0x16f454c848d09b2 0x316c18885f30b86 0xbd428d87cd065a 0x71419883351666) (w 0x1734166868917c6 0xcdc35381a10186 0x2f8c0e2832d18b6 0x1dca166c0c30b9a)) (q (w 0x1ee458582cd13d6 0x316c18885f30342 0x2f8c19b86a7065a 0xb3606185cd038a) (w 0x2f92183c51b0ae5 0x63409787130ca2 0x5345da81470d4e 0xeae06185cd17c6))))))) (q (q (q (q (q (q (w 0x39403589ab08dd 0x634097817302ea 0x5345da81470d4e 0x53c0a8864d0736) (w 0x30c2e683ab17c6 0x5d43c987a882eb 0x51c353812f0e26 0x5345da80c30b9a)) (q (w 0x2c2a0bac3ab17c6 0x1ebc20ac35319be 0x10ac1c3871317c6 0x2c043ef80c30b9a) (w 0x53c0a8864d02ea 0x5345da86a7031a 0x51c0e282cd0bde 0xeac06185cd17c6))) (q (q (w 0x1ebc016848082eb 0x844b8842b070e 0x2c2c1fd866b1526 0x5d42a083531496) (w 0x53c326812f06b6 0x5345da86a7031a 0x71416685ef07ce 0x17345f1814702a2)) (q (w 0x2c02016c3ab0186 0xd4c4ba8b0b1196 0x14c40a781510c9a 0x14e43b983d907be) (w 0xb345f185ef005a 0xb606185cd038a 0x2dc05a802b0371 0xeae043889482eb)))) (q (q (q (w 0x1a24077839710cd 0x1c4c07280e901e6 0x12dc403849502e6 0x1a9c326818d005a) (w 0x5340a38151176a 0x2f8c0e2812f029e 0x254a016c0c30b9a 0x1c00283970726)) (q (w 0xf9e4038473031b 0xd4c585835519bd 0x1c4c5f183e70f26 0x12ec35381a1096e) (w 0x2c0406185cd038a 0x14016800712a6 0x1c4c20a8be287cf 0xf9c07e80c30b9a))) (q (q (w 0x2f8c580895306aa 0x12ec35381a1005a 0x1406185cd038a 0x124c4b843e7800e) (w 0x6340be87890f3a 0x2294344418d900e 0x6ec37a87c105b6 0x740438b0b0cd6)) (q (w 0x63403580170126 0x1c4c5f18355176a 0x12dc166802d06b6 0x71425d86a70342) (w 0x5e1f380c30b9a 0x2440c6c4cb1769 0x12ec35381a100d6 0xfee06185cd038a))))) (q (q (q (q (w 0x2f941fd863b0f49 0x1c4c2f983e7002e 0x1a9c0d08807094e 0x30c2e681c50976) (w 0x147c20683c2802f 0xd43d082291666 0x1bc03a866b03a2 0x31ac13081e70496)) (q (w 0x23cc5da877309e2 0x1a241aa8a9905aa 0xb6c17182e105ba 0x1b7c3b284e50bfa) (w 0x5f41ad87130e86 0x201c25b82cd005a 0x193405e83eb038a 0x173400b8be31922))) (q (q (w 0x1bda03acb0b0186 0x71425d86a70342 0x159205ec0c30b9a 0x98421f87730a76) (w 0x19ac3d080bd04b2 0x1c4c5da80f3032a 0xb34016817d06b6 0x32445f281c5096e)) (q (w 0x2c2c06185cd17c6 0x2f8c1aa835300ea 0x1e243ce8b1680eb 0xb40be8075071e) (w 0x1d60e28807059a 0x2f607280ff0eb1 0x20463688d70495 0x79c05e864d079a)))) (q (q (q (w 0xd4c58581e918d6 0x1c4c5f184e50bfa 0x684166802d02fa 0x1ac00b84bb0d4e) (w 0x714403838f00ea 0x1dca05ec0c30b9a 0x204636866b0262 0xb34016817d079a)) (q (w 0x79c03a806b038a 0x8a606185cd0e26 0x31ac11489a90c99 0xb42728b0b03d2) (w 0x201c1c78075002e 0x2f406185cd038a 0x63205ecbe306a6 0x1ac05e8be506aa))) (q (q (w 0x6843898be300ea 0x17340e284bb0d4e 0x8c452140758186 0xc3c3b98a75044a) (w 0x2c52480d50212 0x1a9c0d08807094e 0xd4c58081c50976 0x1734166802d00ea)) (q (w 0x31aa05ecbe30186 0x1ec3b98a3f1126 0x85418d8bb50212 0x17f4187842906aa) (w 0x201c253871309ca 0x71425d86a70342 0x1d41a98b0b1602 0x19345f182cd005a)))))) (q (q (q (q (q (w 0x30c2e68017017a 0x2acc158853c802f 0xaa40e281dd1136 0x1c4c35e8689017a) (w 0x2ed400b82930bf6 0x17345f182cd06aa 0x2acc40381eb0186 0xaa40ee81c51136)) (q (w 0x5e16680bd002e 0x1d6187835314cd 0x128403a80d50fa9 0xb400b85ef093e) (w 0x5e1668be3038a 0x173400b834d0e69 0x1cd200bcbe30186 0x117a016c71b0ba2))) (q (q (w 0x144c40340bd8bf6 0x16320c6c92d0187 0x20920e2c59b0862 0x317c5eb41eb88fe) (w 0x8a60cc802c842b 0x8c632f85d10cd5 0x15041c3884d0fa1 0x71449683df09be)) (q (w 0x2fa400b8595133a 0xc6e1a88bf0859b 0x69c0cb83e7805a 0x174435342318462) (w 0x63c18d43fb8d32 0xb3218dc1a1005a 0x2fa418d83fb0976 0xa14177836e881b)))) (q (q (q (w 0x1ca408e816e882b 0x2f8413f823d17ea 0x17bc2f6859d082a 0x2fa425d80170682) (w 0x74c04487a4847b 0x18402b8387079e 0x20c03e86328853 0x2ec05982750512)) (q (w 0x2e9c5f080330852 0x222424f8b8b0862 0x8f41148bf1027a 0x12ec00b89b10312) (w 0x8c45f4831b07f6 0x6940c983e68453 0x8a6206822916b2 0x12ec2f780750941))) (q (q (w 0x2f5a118c337028e 0x8a41188355069a 0x8f61a682288463 0xf9e32685c90fcd) (w 0x1724206c1990e75 0x16ac00a44299952 0x10fe2ca8588802b 0x10520dfc7f7037d)) (q (w 0x155c2d14415836e 0x11fe0d58ba288df 0xfd2182c60f0609 0x209c64343f58aae) (w 0x1366413892e8903 0x1f0226fc00b1891 0x76402c452d8322 0x14f606788bc80b3))))) (q (q (q (q (w 0x11c20e1c1c30439 0x16bc483421d81aa 0x15a62d685688a83 0x7aa2bac3830dad) (w 0xe426941eb800a 0x876066821c89a7 0x8a41aa842917fd 0x1382114c231047a)) (q (w 0x2104118c475073e 0x5cc07780e5086a 0x8f611480170ca2 0x1c4a2cfc48b1645) (w 0x53c1f3812f047a 0x1c622d1cbe902a2 0x4bc2d185c9047a 0x2fa40a8814f07ce))) (q (q (w 0xbbc1748008847b 0x16b64c287128b47 0x7c400f85750ce1 0x7641c8850519ea) (w 0x8a402982251492 0x2fa41a98b0b01e6 0x218c1c38513094a 0x16342cb85ad047a)) (q (w 0x7e00b859109c2 0x1ac03d85750ea9 0xc442fc867102ee 0x165c1c3801f061e) (w 0x16442c6886309c2 0x3cc11e82290be6 0xd4c58580170b5a 0x7e5f4834d0e76)))) (q (q (q (w 0xf9a029c84b0ea9 0x1e8414a8b750102 0x27845d88bb883e3 0x14c3d081f11286) (w 0x11642f985f90ce2 0xd3439d83531616 0xf1c5d0405397d2 0x1ac03788570ce2)) (q (w 0x16d410f81d502ee 0x1ec3aa81f106a6 0xc3c67a867102ee 0x10ec21880530622) (w 0x5c1a98b0b003e 0x8f422c8be90452 0xe1a00fc5ad01e6 0x100c4a183e70726))) (q (q (w 0x1d3c3d081f115a6 0x10ec0bb806b00f6 0xc3a029c0170862 0x8a42f98053119e) (w 0x3cc11e845917d2 0x14e00f85c90b5a 0x1ac03d82950e9d 0x164424f845109c2)) (q (w 0x5dc00b80530b1a 0x8a42d6823d01e6 0x26fa029c01f0b92 0x7c657d893d0ec2) (w 0x16b4079822902ed 0x1d411d85428b6b 0x10642b28401078e 0x16d4035807b0e9e)))))))) (q (q (q (q (q (q (q (w 0x14c12c82611772 0x172411e8be90e6a 0x14e5f4834d003e 0x17240298cf50cd5) (w 0x8a42d680f3003e 0x219200fcbe913c6 0x127c22880539526 0x2104270823d10c6)) (q (w 0x7c07784350b1a 0xd545ff401f802e 0x265a00fcbe9003e 0x1d62ca8a3d091e) (w 0x148c16689cd17d9 0x1eac16d84e9096e 0x2c2c00380050452 0x138403a8c1d06ae))) (q (q (w 0x7c2ca858d102a 0x63458d4229802e 0x11dc54888190df2 0x20542ca84e10452) (w 0x6361aa801f002e 0x2fec114c10516b1 0x5c2ca858d084e 0x6361aa818d003e)) (q (w 0x8f63a185d10e39 0x144c40c8a990451 0x73c0a588c90702 0x163427084270876) (w 0x5c0c688150b2a 0x6361aa8bfb003e 0xd540c683510059 0x2f607980bc831b)))) (q (q (q (w 0x269415c823b17c1 0x206448f851305be 0x109c05e8477101a 0x20542ca858d09c2) (w 0x7c00b8bfb17e2 0xcc458d40bd831a 0x29f41874229866a 0x17b4531849507c6)) (q (w 0x247c270850d0452 0x5c40a85951032 0x11dc166c0bd003e 0x17b41f18a628a87) (w 0x144c11483870b6b 0x14122e6c5950a2a 0xec4112838b15b6 0xe1c1a987c514fa))) (q (q (w 0x298c24a83e3061e 0x110c2e685950bda 0x2f440a84e1059a 0x4da2eac017003e) (w 0x2cb42ea822905ea 0xb3427084430b9a 0x17ec2138543102a 0x63422c801f002e)) (q (w 0x5c00f87cf017a 0x4de1a98604817b 0x73a0c6c2290bd9 0x2d2c23a8149073e) (w 0x1f3a166c4351866 0x2f4077801f086a 0x2e940fa401f802e 0x242c3f88399000a))))) (q (q (q (q (w 0x205c20041f583d2 0x160423644598f12 0x173642485048a87 0x175626b89291815) (w 0x32f22f1ccbb0b19 0x2f440b445f98b2e 0x10e410e85908bfb 0x267411d86e6843b)) (q (w 0x2f5a302c815170a 0x1c8a308c18902d6 0x2672319c7050b5e 0x314a31bcb850476) (w 0x1e4c661463b81ee 0xfce20483f28cdf 0x1a36361807b0ea1 0x1caa06bc0f701ad))) (q (q (w 0x1aae4178699064e 0x304236bc5311195 0x157e2b1855f0812 0x1b8e25088c10949) (w 0x135a372c3cd18a1 0x173c38b41a38346 0x1ac3e046f58e0a 0x2d6427987208def)) (q (w 0x20642478487005a 0x146425380170fee 0x1c5e54c8aa089e7 0x1bc2279c4f317d1) (w 0x2fa2378c44b0f0e 0x2caa279c4f3100e 0x32ec48d803f086a 0x201c1c0801f094e)))) (q (q (q (w 0xc6e00b83fb0636 0x165459683b31341 0x5c4038b590636 0x10ec270843e8637) (w 0x123c40c82a50a26 0x13cc00f84f10636 0xc6e25d8017100e 0x306417884bb068d)) (q (w 0xece2f382b5002e 0xfee243891b007d 0x13ce0c48ce5168d 0x13cc1fd83610cfd) (w 0xefc1d98345067e 0x129c2f9848f076e 0xc6c16d8311100e 0x17cc1b0802c8767))) (q (q (w 0x624672819e805b 0xee416d8311005a 0xcfc1a288190782 0x16541d9891f1832) (w 0x5c40385e7056a 0xef4406402d8636 0x5c403802d165a 0x1cdc204872e805b)) (q (w 0xb60168be8856b 0x19c2183c277060d 0x1ab218dc65f0b96 0x4921d9c6990b96) (w 0x2fb21dec02b035a 0x142428a89010a6e 0xbd45048b2d183a 0x2674298848f091a)))))) (q (q (q (q (q (w 0xadc373891f1512 0x16540168637003e 0x306a1e0c01717d2 0x2a24596851509c2) (w 0x7c15b86e7123e 0x2fa42ca802d0c6e 0xd1a1e0c3c1002e 0xf0417887c31362)) (q (w 0x18dc00f82b70dce 0x2fa40168017170a 0x34c06887ce805b 0xadc63f858c868f) (w 0x2c6c57b43c18b3a 0x70a1e0c3c10dce 0xbf417d80410456 0x224464188fa8083))) (q (q (w 0x14e42f741c3871e 0x300a115c4bd070e 0x36436842fb869e 0x14343788a9c85fb) (w 0x1c9c2a2872487f7 0x4ac15d812489e7 0x89e11380b88a6f 0x30642cec595123d)) (q (w 0x1e5423d84aa8da3 0x1c41e447b89aa 0x218c549841e8957 0x5c14f801e8e43) (w 0x2bec1ef893c8e47 0xe1c44888128e8f 0x1d860378ce68eb3 0x1d9e3b088470d85)))) (q (q (q (w 0x22ac3b388470d51 0x225c3564767813a 0x259449447798d52 0xbe43bc87610d8e) (w 0x1b023bcc09d1156 0x1b0c18f84b110f6 0x4c23b0c7610d8e 0xeb45b6864703f6)) (q (w 0x98c03783050ac6 0x1a44356869d0d46 0x1d9c3b086a90caa 0x2fe404e88ab0ef2) (w 0x4c61d68562813b 0x20342ce82b91831 0x30ac5f74563970a 0x8644778b428cab))) (q (q (w 0x176630585d88d47 0x1d8633981a10cfd 0x158a3b3c4351469 0x7fc5a045638c6e) (w 0x26820ffc17f15f6 0x25723bcc59509d2 0x3e40c3479f8422 0xafc0b547a58106)) (q (w 0x386005805701c2 0x4920d1c40b0345 0x1bc36142bf8886 0x66436147a98cda) (w 0x16d62ca85b48f5b 0xe1a3d7cce50691 0x1ee659785bf08aa 0x8fa3e2c01d10f9))))) (q (q (q (q (w 0x8fe1b2836104b2 0x193215fc449057d 0x2faa1b2c6cf0ba2 0x31b23e8c0390c16) (w 0x11b426784470792 0x1f6e2a286a68fab 0x156e305855b0bbd 0x186431780e705cd)) (q (w 0x2fc15781d10c3e 0x1b2c387821b124e 0xbfc13282690e12 0xc641b183190ba2) (w 0x5cc306831906c2 0x2fc5cc8172817f 0x2fe18c860d13e2 0xb340a4814d113d))) (q (q (w 0x1f40c340e79696 0x9b439a414d8276 0x165c43241d18cd6 0x60443187211526) (w 0x2a4a10dc43501ce 0x16c4077821b13b6 0x28fa134c5ab0352 0x275c1c383af0a86)) (q (w 0x16041c6830a859b 0x206465989970caa 0xb9e5c182070a1a 0x140464d82731639) (w 0x32cc5c1820705ce 0x86a173c50d1032 0x277c173893d1122 0x6a42d880ef04d2)))) (q (q (q (w 0x2064166421b8b56 0x1d1c54989df132e 0x2c6c0bf42698a1a 0xa041ac42cd963a) (w 0x32cc10382cd04e6 0xbe41ac42e79706 0xbfc175865485ff 0x120c28686f11412)) (q (w 0x86c13482e7090e 0x3bc2d581a905f2 0x2dfc28042ff8b62 0x9a428682ff06c3) (w 0x16c407785ab0352 0x16342328a1685ff 0xb342cc8b870562 0xb9c17f827704e6))) (q (q (w 0x16c4077850d04d2 0x86c17c85ab0352 0xb9e3be83868437 0x1afc603848b0719) (w 0x3bc2d7818f033a 0x138465f42ff8b62 0x10d453f848706c7 0xd8e21a83628a87)) (q (w 0x150c35282ff0336 0x86c2d782f90bea 0x16c40778435094e 0x16fa0cdc5ab0352) (w 0x1a8c39945438bc6 0x16fc65d858e8bbf 0x3bc1e48c408b1f 0x66c2d581a90b62))))))) (q (q (q (q (q (q (w 0x165c2a184708c1b 0x163c2384543885a 0x13844f0842d0b2e 0x3bc3068a93037e) (w 0xbe42d581a90b62 0x18d22c7c3eb0436 0x22441c3879904d6 0x177a306ca930a86)) (q (w 0x94c0078b0b050e 0x16cc2b9884504b2 0x8742c885890542 0x25d420086350872) (w 0x17ec30085f507fa 0xe1450487710822 0x138465c83810336 0xbe42c785af0c1a))) (q (q (w 0x16ac0d485b101de 0x16bc30683c70436 0x16c407782f90b1e 0x66e10d85ab0352) (w 0x12aa10ec51b1a09 0x138441b8591019a 0x6a42d880ef086a 0x86c129c2f90b56)) (q (w 0xbfc126419b8336 0x1dc46208a7f0d4a 0x121c5498a89078e 0xbe4129836308ee) (w 0x6a42d880ef086a 0x252210dc5af0b56 0x2340e7843901fe 0x73a126cba50122)))) (q (q (q (w 0x218c08080ff0296 0x532129c43501ce 0x94c549414d8356 0x3bc2d581a90436) (w 0x3fc3fc42ff8b62 0x86c21a889f0292 0x16ac0d482f905fe 0xb9a17fc5b101de)) (q (w 0x178c2e042e78732 0xce419e800e86c7 0xe1c2fc846c8957 0x1b41b5451b9526) (w 0x4d2036c17702e6 0x159c3ba413586a6 0x60a0d4c1a9002e 0x12ec593458f84b2))) (q (q (w 0xcd429d85ee8bbf 0xe40d487008bc7 0x29fc0b341a988c6 0x47e0d8811e88c7) (w 0x183666a8cf10949 0xb1209ac1350351 0x14341d041a985da 0xe4440742c5846e)) (q (w 0xd6c01c8b548c33 0x18be3d883488c3f 0x310a352cb591685 0xe0c0e1470184c2) (w 0x1c43cb89508387 0x1dd613e8b488e43 0xd5c33c85510d11 0x1e665e18b428f2f))))) (q (q (q (q (w 0x3823eec0e108fd 0x38609d847f089e 0x28da2dac5b50269 0x1f7e209877d00c2) (w 0x1e5c30983550d49 0x301433d86850b62 0x10dc04186768d0b 0x1a9643c8a19030e)) (q (w 0x2c43458b1313a1 0x1a8c12c826100b2 0x16634480050d1e 0x16425d80c90fb9) (w 0x1a9403e805716b2 0x19e43428355189e 0x1e5c33d813d06ae 0x31ec3098c050ec2))) (q (q (w 0x1f2202cc18906b6 0x15445c846138976 0x1a3c30586890d0b 0x2d2c00a86130d4b) (w 0x2c02b81450206 0xd3c33c867b000a 0x1d861a8834d0cfa 0x14e25c84b500a5)) (q (w 0x2a4c23a801908b9 0x19dc5688767073e 0x10d4029849b1362 0x56603867b002a) (w 0x19f41a786a50cf1 0xd443b08015069a 0x1a9642081348033 0x1e5e30787f70d15)))) (q (q (q (w 0x643cb86490d11 0x30246078761002a 0xd341a886790cfa 0x62402c867f069e) (w 0x182c3cb868e802b 0x1974038870a8033 0x19e6307871480e3 0x2ff23b0c2db0d61)) (q (w 0x1e5e58587f70c1e 0x30823e4c60f0fa1 0x90401c87970c16 0x1baa3cbc039069a) (w 0x182c3b847d18c16 0x1f8e30586708fc3 0x1c6200cc0190071 0x1fdc01c47f58c16))) (q (q (w 0x14c456385888ff3 0xa942ca8a6301aa 0x17dc2f984f1054e 0x16263e48039069a) (w 0x3ba3fdc531158d 0x1fdc2c4480f97ce 0x22ca2c4c7970072 0xbcc00c87f50bea)) (q (w 0xd443af829305b6 0x1392408c5890072 0x204e64d8b870b06 0x122c40582ab08e1) (w 0x3a4079801901de 0x204c3f0854101ca 0xd3414982411022 0x16243af87f517f2)))))) (q (q (q (q (q (w 0x1f42155c03906a2 0xa2c4dc85650476 0x1ec0378ccf0fc6 0xe43fb80390ebe) (w 0x1f822a0c2ab0566 0x21cc1a581e70f62 0x1caa2c4c7f505f2 0x30ac3e8460b8c16)) (q (w 0x16240f3833d0fc2 0x1fd42bf860b10e6 0xacc01c85410ff2 0x2c6a2a0c7c90556) (w 0x165421f84e105a2 0xcfc4bb82a701aa 0xacc01c8bf9065a 0xb441a8854085a3))) (q (q (w 0x4d2155c0390556 0xbac27242d19102 0x14aa2a0c50d1936 0x4d426e84f710ba) (w 0x1e5c2fb85f50be6 0x13763fa81e70f92 0x333c264884101dd 0x1f8c203889100de)) (q (w 0x16643e8825b03c6 0xe42c5894f15ba 0x13842f0875f0556 0x72a0f1c4dd09da) (w 0x1fd43cb81e304b2 0x19543fd856e8397 0x17cc2868c9b0a82 0x1f820f1c0390bee)))) (q (q (q (w 0x9043e481e30396 0x164409a41cb8f2e 0xe43fb81ca83c7 0x137630787268397) (w 0x2f2227bc60f0d51 0xcec278452b8c1e 0x162630787a88aff 0xe413f82850a55)) (q (w 0x6d42c481768a57 0x72c01c83510e62 0x2d4c27b41b58312 0xd4439880e9036a) (w 0x72c01c834d09ba 0x13dc2c48ce6836b 0x6d400c81b3036e 0x13741a887310312))) (q (q (w 0x6d60e58039069a 0x96429585890491 0xd442bf87970bee 0x620dbc1cb0072) (w 0xdbc16d82f3191e 0x137409a81b5036e 0xe41a88731069a 0x1fec53140198396)) (q (w 0x17dc2f98019102a 0x663e482ab0f2e 0x640dac1cb0cf1 0x6de1a886b28033) (w 0x20542ca8bcb1831 0x1e5c2f984dd05a2 0xcfc18881cb0556 0xe400c832d0676))))) (q (q (q (q (w 0x660e58bf9036a 0x303a0dac7cf0269 0x1bba0e5c18914a2 0x194407742499526) (w 0xe400c8cf28557 0x5a01ccb430033 0x2c003801f0f6e 0x8dc65982cc85a3)) (q (w 0x137600c8cfa865b 0x13de34485c90d1d 0x14ae3aa85c90e9d 0x17243b5457f899a) (w 0x162e1838b0a8b13 0x1e6202cc0590cfd 0x644e945918032 0x5bc1f080448bc3))) (q (q (w 0x102022c2bb0572 0x1060fe829905ba 0x18e20fec18f1199 0x6417242bb8032) (w 0x17ce473867085cb 0x4d221ac4350269 0xa8409a429f853e 0x16662cc81348543)) (q (w 0x16922c6c58d0269 0x1edc09a45a58aee 0x13962bb84e48beb 0x4d22c1c5830269) (w 0x160409a45878b0e 0xd7e00c835e8b03 0x135a154c5770551 0x640b644d78032)))) (q (q (q (w 0x16562ca813482db 0x4d22cdc59b0269 0x10c409a442d885a 0x10f62bb843c8863) (w 0x4d221dc43b0269 0x161409a44398872 0x158600c85608b0b 0x13522edc0190bb5)) (q (w 0x642ee44d58032 0xa9e2bb82a68bbb 0x4d22cbc5970269 0x239409a42a38546) (w 0x182e2bb88c28bef 0x23b2271c57709c5 0x246409a460f8aee 0x19e64ce81348c73))) (q (q (w 0x4d2377c9df0269 0x1dfc09a4731922e 0x1dfe54481348ebf 0x29b23cbc7fd0269) (w 0x28f409a47998aee 0x1f2650f81348f6f 0x4d2135c26b0269 0x26c409a46958d2a)) (q (w 0x1f4644f81348f9f 0x27223f0c89d0269 0x2a5409a47e38032 0x5ee0bd81348feb) (w 0x4d23fcca690269 0x6450947fb902a 0x204659181348ffb 0x4d2409cb210269))))))))) (q (q (q (q (q (q (q (q (w 0x296409a481594c6 0x206e2bb8b30902f 0x4d2410cb2d0269 0x20dc09a482593ea) (w 0x20be4d28134904f 0x4d2418cb4f0269 0x2d2c09a4837969a 0x192600c8648907b)) (q (w 0x4d20e3c019038d 0x203409a4841970a 0xc061808134901b 0x18b2422cb730269) (w 0x643c7462d8032 0x212e2bb8bda8f1f 0x4d2426cc1b0269 0x315c09a485b9866))) (q (q (w 0x12e00c804a90bb 0x4d2433c57717e5 0x324c09a486998f2 0x21ce620813490db) (w 0x4d243eccb30269 0x15dc546486590ca 0x10fe21f81349103 0x4d240cc8190269)) (q (w 0x2e5c09a48859412 0x223e2bb8b1e9117 0x17c2304c6090269 0xc2409a45f18032) (w 0x13a627481348613 0x27621c5c38b0269 0x642b448938032 0xab600c82ac8ad3)))) (q (q (q (w 0x4d2175c2eb0269 0x185409a4097812e 0x143e00c850e8c2b 0x1d5e2bb80190ead) (w 0x17520f8c1f10269 0x15dc3d345d58032 0x5e2bb80168f4f 0x4d203ac0750269)) (q (w 0x64257459f8b3e 0x7160e28134895f 0x4d22fcc5f90269 0x15dc3714895943a) (w 0x18de31b81348dc7 0x4d21a3c3470269 0x1b4409a48979832 0x181630281348da3))) (q (q (w 0x159a37ac5770de9 0x167409a45678032 0x11ee00c847a8b3b 0x157a1e0c3c10269) (w 0x64098455f8032 0x1de63bc81348263 0x4d21fdc57707f5 0x93409a40e781ce)) (q (w 0x15de00c8ab6849b 0x4d239cc0190e71 0xd8c09a451b8a36 0x158e2b1813486c7) (w 0x4d22a1c5430269 0x6411f4899922a 0x9a61348134847f 0x68a351c0190d45))))) (q (q (q (q (w 0x94c09a41a38032 0x1d9e3b3813484a7 0x4d200cc0190d09 0xcb409a405380a6) (w 0xcb65168038826b 0xe2342c0170071 0x2f7401c489b8a9e 0x227e2d78038913b)) (q (w 0x32450c4351491 0x1c92452c27504e2 0xe2454c71f0a9e 0x154458548b3921a) (w 0x22ee0cd8038916f 0x22f638985450e29 0xe2437c06b10dd 0x129c0b648c18af6))) (q (q (w 0x2326315870a9187 0x233e353818f0d81 0xe2468c7d70071 0x11dc0b648d7909e) (w 0x237623b88c291b3 0x23740c783550d65 0xff446448e18d2e 0xf644c4871508ca)) (q (w 0x11dc2f7853907be 0x1fac5ee48e59526 0x1c5429189e70e16 0x148e29c83df07b2) (w 0x17a42d981ed1139 0x239419a8a110a46 0x322c366834d0e0e 0x2c2c3eb8477191a)))) (q (q (q (w 0x238454980171552 0x122c33d819d06a6 0x19ec0ce84790d2e 0x7b634b84770916) (w 0x227223cc7d70d09 0x139437a853903fe 0x2ec438a45238e32 0xc5c3eb81a10a46)) (q (w 0x2c2c0f687050d2e 0x17bc3d88ba88a47 0x1abc32e48e18a72 0x295c12a870b0162) (w 0x8cc11c85b30a02 0x22fc2f785e91422 0x8e61ab86b31056 0x11943858b7d09fd))) (q (q (w 0xf7c1ec89890fd6 0x238438a82390a62 0x1acc0dc803b0266 0x2f741ab8cd11056) (w 0x1bd438284a711a2 0x1a5c272838106b6 0x6840b681ed0916 0x1c64291869708ee)) (q (w 0x6e416586968373 0x1f5c17241b99526 0x23220f6c1ed0e0a 0x2f7423b834f03ea) (w 0x6740dc870709ca 0x6760f684830d2e 0x1fdc3a3827b1935 0x8e40ce87148473)))))) (q (q (q (q (q (w 0x6e43838a9309ca 0x19ea0cec1ed17ba 0x11e20cec19d0916 0x6740dcc0ef0b52) (w 0x7b62648710833b 0x8e635983510e0d 0x95624d84430f31 0xdba13dc1730d65)) (q (w 0x1c1c17982cb815a 0x13260c981990cf6 0x28e41b480330e51 0x1c1c32e81630672) (w 0x6640cb84c90cf6 0x1acc0ce88dd0326 0x206c0f645238f0e 0x160424d41ed81de))) (q (q (w 0x266c28a85bd152e 0x190c38581ed0072 0x101c3c387a107aa 0x123403080ef0e52) (w 0xd3c3eb8a990916 0xd3401683510d66 0xdbc51c80330682 0xf5454041ed85e6)) (q (w 0x57c06f8729070e 0x170c096851f02ae 0x1a5c51c803303da 0xdbc1a886b3031e) (w 0x1a5a0f6c18905e6 0xf5449746439442 0x8e23ccc873086a 0x206e33d8193034a)))) (q (q (q (w 0x684383818f036d 0x65c0d3823891bb 0x2cc02b8ab08473 0x237449c48e1830e) (w 0x1c1c1a084c891cb 0x13260c486b319ba 0x20c4c987bd0d99 0x1f1a051c0a300fa)) (q (w 0x61c1478b610226 0x28c1a883571716 0x4aa147c0df03ca 0xd5c47c8a4b16c2) (w 0xa3c09d81571562 0xa3e1a880df03ca 0x2ac450882070245 0x5bc23f8343068a))) (q (q (w 0xa3e05180b1051e 0x5540ad88f90779 0x15c55881871326 0x17b2051c0a3051e) (w 0x2ac41de81230b6e 0x15c4c9815502b6 0xa3e05180b311c2 0x141438a8c4b0e21)) (q (w 0x1e4c488857301de 0x81c100820f00c2 0x314c5088167024a 0x1b345c58ba701b2) (w 0x20c3858ab11326 0xa3c035808900fa 0x2e9c50840a38146 0xac01989931716))))) (q (q (q (q (w 0x23940c484c90146 0x83e46e86968147 0x69438340a38146 0xa3e051867b06a2) (w 0x19ec14781930d65 0x267c32e40a38146 0x1c1a147c3510146 0x28c32e828f034e)) (q (w 0xe1422986c48147 0x33740568706851f 0x13260c481231562 0x2384282ccdd0e0d) (w 0x132406e815506d2 0x62405980b900ae 0x1e9466e44c9841e 0x3641b786cd0e0e))) (q (q (w 0x15c0c4815f02aa 0x56c58a4573841e 0x3374221870706de 0x48c1db8ab1070e) (w 0xf840c48573025a 0x2ae055820f00ae 0x2ac22dbc33906d1 0x16dc3838cdd08fe)) (q (w 0x4b40918787015e 0xd22362c20f0312 0x1ee23dec23306aa 0x6240b5878707ba) (w 0x33743de813d041e 0x1b1406e83690e0e 0x62426480ab0162 0x1b32264c20f0146)))) (q (q (q (w 0x1282362c07d0106 0x7b438347b9809a 0x29c06c86c519ba 0x1b32053c20f0992) (w 0x1ef602480cb003a 0x2ac0538b8f0246 0x29e264820f0312 0x62405d85b718b1)) (q (w 0x58c24f40ab841e 0x1c1c05580a106de 0x1b3406780cb19ba 0x74053820f1562) (w 0x28626481890246 0x42c0b385230bed 0x1f402b804d0092 0x48c00e80a10016))) (q (q (w 0x13241078189025a 0x2ae1b485048143 0x29c0c485730175 0x37405540a78142) (w 0x36436280a7041e 0x28610784c90142 0xda451c88c502dd 0x83c0c482e905de)) (q (w 0x2d82053c1210236 0x2ae05880b303ca 0x316430382b90f5d 0x46c1aa8139030e) (w 0x28c0c48cdd0242 0x46e38380a1041e 0x2ac3c38233015d 0xd5c36280b10166))))))) (q (q (q (q (q (q (w 0x6241c2811b19ba 0x1c1c0508121041e 0x2be10787031532 0x2bc55a805f014d) (w 0x1b32053c0a1041e 0x49406c81550f4a 0x15c05381891562 0x2ad43838cdd041e)) (q (w 0x2be050820f00be 0x316408dc2330691 0x4ec05883551516 0xd6c66e8ab100fa) (w 0x29c10780a30312 0x4860508111015e 0x28e405887bd02c9 0x62417482ef06d2))) (q (q (w 0x1c1a15cc111041e 0x2bc05082b90242 0x2bc60a8cdc815f 0x3372090c20f0312) (w 0x49406c81210d8a 0x83c0538189015e 0x29c1798706814f 0x36423140a18142)) (q (w 0x1c1c66e86c51326 0xd4107818903da 0x28404f80a50056 0x2ac453f847e813f) (w 0x33744c98187021e 0x83c0c48a390e0e 0x284019802b006a 0x2dbc55840a7813e)))) (q (q (q (w 0x6244c98187021e 0x27c050802b041e 0x29fc107409f814e 0xdba057c0a1006a) (w 0x62406e811d06d2 0x2ad41b7411d841e 0x2bc0b7805f0152 0x27c66e8707023a)) (q (w 0x83c0c480a1014e 0x28629982ac813f 0x206c04f82390cb9 0x29e51186ec813f) (w 0xadc2f683030549 0x20541198b768153 0x16ac057c53b0c6e 0x2bc00b8039023b))) (q (q (w 0x7b601680388243 0x1e1c5858557037d 0x484521856d04e6 0x48629d88070a32) (w 0x15bc1f585b3037d 0x4bc251420f945a 0xb410780388473 0x178c49687b10466)) (q (w 0x47429d81210bde 0x48659d8038823b 0x1a62107c5550071 0x135a156c71b0342) (w 0x22dc01c42b988ee 0xda61ab88b68693 0x3182231c25915e9 0x224440e44a386ae))))) (q (q (q (q (w 0x1a1c0df848d1532 0xd6c25144c985c6 0x14e420885708947 0x148e20388928a0b) (w 0x33ba264c4c90e21 0xc1c4538aa906ae 0x1c4408e84d7080e 0x1d6422184c9087e)) (q (w 0x138428281831526 0x11dc51688b70946 0xc1e3b5854f037e 0x1fdc39982e30e21) (w 0x9642518af50af6 0x15ec3fb8733060e 0x250a183c76b116e 0x123454c848b1122))) (q (q (w 0x28b40df83070d0e 0xc1e3b5854f0af6 0x7941c380350e51 0x1a425984a38516) (w 0xa2c4f944b38016 0x13242598c088993 0x2f5c051811d1156 0xac09644b38976)) (q (w 0xbbc00645058b46 0xcec62a455585d2 0x18c42aa836f025a 0x114e22584530a0a) (w 0xe1c2518035044d 0x12cc604845303ca 0x62445584c90516 0x89e5eb80a3023a)))) (q (q (q (w 0x15bc00682110259 0x179c411833b0306 0x19020c1c55506de 0x74555433b831e) (w 0xcec01584a31776 0x89c604818300d2 0xa2c26480a3023a 0x12cc0c48bd71156)) (q (w 0x28e0cb801080d3 0x1afa034c4bb00d1 0x60e0f081e714be 0x2a6a113c0051505) (w 0x152c15d433b8762 0x128e2bb868a88a7 0x2cc51b83bf08d9 0x1640d28b0c8967))) (q (q (w 0x15ce00b82ba8993 0x230a229c5cf08a5 0x33441e45b3813e 0x1f442dbc6a510d2) (w 0x10d44318a928bc7 0x197456680b48bcf 0x1354204840b0e2a 0x1c2c0268047013e)) (q (w 0x1d7c34a86cd076a 0x129c41b85e71022 0x127c2fb8863070e 0xa8c3f084350c72) (w 0x2d627085e30d4a 0x178c35286151025 0x1fe446c88108bcf 0x129c2f1809f02a2)))))) (q (q (q (q (q (w 0x16ce23b85b28c0f 0x89c05a46159022 0x218c30a86cd06a6 0x178c35282a3086a) (w 0x2d62f386070e62 0x8c605a84350461 0x8c4072810104f5 0x10d424f812f013e)) (q (w 0x13ec2b68a008463 0x26241e3870b0746 0x11dc226879b070e 0x11d444c858d0762) (w 0x8c436680cb01a2 0x27c439849f00a2 0x16cc118c0b5086a 0x10d44e284e084f7))) (q (q (w 0x17721d1c27b016a 0x1a5c18f85ad094e 0xe54403871914fe 0x9ec3af80b509c2) (w 0x164c1b142318462 0x226421a87050462 0x1d7c05a84e109f6 0xd4c37640b584f6)) (q (w 0x2d41aa86b3099a 0x9ec44c80e5013e 0x1b3205ac3a30e16 0xe044ba86e5141a) (w 0x6761e3819d0972 0x326a118c7d71139 0x9ee27287150ba6 0x3ba18fc40709ad)))) (q (q (q (w 0x1f5c01c85a91526 0x271c11843a3802e 0x5c20487150a72 0x2f72118c4070746) (w 0x1394468844d83ea 0x1c2c00b83a3070a 0x135c38c81b90462 0x2322118c09f08ee)) (q (w 0x135c20383a3033a 0x2f7413d8230833b 0x27c23b819d08f2 0x8c613e8746833b) (w 0x102420587150cba 0x514366427b8e16 0x255c13d44798282 0x6740dc84d7080e))) (q (q (w 0x2f7423b809f0746 0x67600b87d70072 0x1c520dcc5490e4d 0x31f43f4427b8a92) (w 0xbe01781228747 0x2e0c4cb82bd0599 0xe2139c27704e6 0x151434442778a8a)) (q (w 0x156c3bb42bd8d16 0x32642eb455b8a8a 0x23c439d40c5818a 0x153401c456d8d56) (w 0x175e2e480388b67 0x17760e0808118c5 0xe22f3cc710071 0x1e8c63646079052))))) (q (q (q (q (w 0x1e841ff41c38386 0x10c41c346158102 0x1f143be84e51256 0x59a283c01d0a0e) (w 0x340231bc04700a2 0x22dc32646418362 0x1a5600b85908d0f 0x2d142fe85f10d2d)) (q (w 0x30fc0d482db022a 0x12fc2df8c670f86 0x15ac12b834f06a6 0x31c459d8b0b0b76) (w 0xfac21281bf0d2a 0x12643e2802301ca 0x26c54c84050926 0x42c012801d0efa))) (q (q (w 0x10f422483830c16 0x10644604115819e 0x2f0c3e28017022a 0xe208ac0cf0216) (w 0x17cc3d441a997d2 0xe2212c17700de 0x1b243b9449997fe 0x1094389866b0ed6)) (q (w 0x15ec58587810932 0xd4c5f444258382 0x15ec38b84250072 0xe1c3d088910772) (w 0x2a6408a84310ac6 0x101c3be809b01ca 0x9420284930f8a 0x2f0c067810b003a)))) (q (q (q (w 0x15b4355871a8137 0x8c283809a822b 0x26e067810b004a 0x18c2212c1b302cd) (w 0x64c33e44bf8146 0x2f74460456d8d6a 0x16ee00b898b1216 0x10ac636843509ca)) (q (w 0xe22f8c09b08d6 0x17c44fc884f089a 0x5c215846b18da 0x113604d843509ca) (w 0x139422683cd0b75 0xf4a2ddc09b086a 0x22443e284030146 0x11ac06780e50b76))) (q (q (w 0x26c22683cd0856 0xeac63480388147 0x28c4608bdd002e 0xf1c1c38017019e) (w 0x262c4858bdd0856 0x10d4272844d079a 0x242c5ee85e70136 0x139422683cd1316)) (q (w 0x26e04d8435002e 0x28e0c4863717ad 0xf240238c65070d 0x11e3d080810c2a) (w 0x1f121d5c21b0c65 0x233439d43c99122 0x194c26b43d38d36 0x11362038419189a)))))))) (q (q (q (q (q (q (w 0x2c2c026878f0021 0x16ee4f484031296 0x16ac1ab81211615 0x2244223842d132e) (w 0x404233846b0b76 0x281a223c09b019e 0x1f1422685bb8f1e 0x33c22380ef020e)) (q (w 0x221c00f44478136 0x111e07284470bf6 0x100c20c85bb0cb9 0x40423586cd011a) (w 0x1f12226c09b019e 0x3bc083847d063e 0x33c223867b089a 0x1df422184ce863f))) (q (q (w 0x41c04880250792 0x19da1e4c09b019e 0x16fc3ea86cd05c6 0xf24080846708d6) (w 0x26c067831f05b6 0x26c1e68cd6863f 0x41407743c9863e 0xc7c33f87070792)) (q (w 0x20e45854105884e 0x335c43c83570d9a 0x26c08080cf0c7e 0x2f0a18fc105079a) (w 0xf2601280230a0e 0x41c01280230a0d 0x1a3a011c31f019e 0x109e38c873b0fc6)))) (q (q (q (w 0x1c4c34487e30e69 0x175c3b9444791ce 0x1e843c08427088e 0x101c2bd84310ac6) (w 0x10f44d785d4884f 0x101c2bd8427002e 0x124c20189b3140e 0xf24012809b0122)) (q (w 0x41401180cf020e 0x8e04d8351063e 0x19342d8801f0691 0xf341ab86cd0f6a) (w 0x8c07d80f901de 0x215a011c09b019e 0x3e604d8181030a 0xadc15240238046))) (q (q (w 0xe4082c01f17d2 0x6061078634820f 0xd541b286870071 0x616067809b06ae) (w 0x15f431a842d03e9 0x6142d585b10b5e 0x26c0678357039e 0x141a0c2c023013e)) (q (w 0xc7e0c280251316 0x2c2c1aa8b3b020d 0x124c2d8831f06ae 0x94080840501de) (w 0x26c06781850122 0x3e2011c023013e 0x1e72011c023079a 0x1292012c469090a))))) (q (q (q (q (w 0x11b204dc3cd028a 0x8c04d40cf8046 0x1740d988428137 0x44c0a2879301f3) (w 0x41e00281030216 0xe1c2158a7f09b1 0x40c08580f9006e 0xd3c14840f9800a)) (q (w 0x29340b2805b00ae 0x6cc08b80f9185a 0x155207cc0050206 0x6cc07c812d052e) (w 0x3e608380050206 0x2c2c27282270839 0x1f4443284e08227 0x1541eb834d0226))) (q (q (w 0x2c2c04c816b118e 0x9bc02d822d17ea 0x44e0d9836f04b2 0x374006820b1541) (w 0x44c0d9811106de 0x444083809b0216 0x1408180f901be 0xf0c235849e8227)) (q (w 0x147c10941178416 0x293400281f7022e 0xe5428b41178842 0x45e2108a4d022e) (w 0x1561e5822300a9 0xe1a0c2c3ab0071 0xcf404c811700aa 0x37c0af834f0656)))) (q (q (q (w 0x42c04d8107021e 0x58400281030222 0x2c2083c11301f2 0x57c08382850f72) (w 0x43c0898a4d02c2 0x1408181b301f2 0xd045e740f9828a 0x6cc177828706de)) (q (w 0x25f4224812c820f 0x152087c793070e 0x17437f8099028a 0x144428e8211021e) (w 0xbbc143834d020e 0x1561a781b303b2 0x17404cc14502c9 0x143cf84d10f26))) (q (q (w 0xa0400687cd01ba 0x29340d98c2d0516 0x155402d809880bb 0x154526805d0222) (w 0x40c0d9809b01f2 0x75202ac0050216 0xf74498405b81fa 0x26e45b86c080bb)) (q (w 0x1e340fd85250071 0x14d41bf86450496 0x11042b0852109d6 0x211c26a82630262) (w 0x1eac164800081f3 0xd3401c872d09de 0x22dc2b085210a4a 0xdf41bc837b0482)))))) (q (q (q (q (q (w 0x1ecc125878d0e3a 0x98c12088b701f2 0xb3c01c400180d6 0x219207cc1770e12) (w 0x81406488630f26 0x14b439f87410d02 0x1c8c38484cb03ce 0x3e4396801f002e)) (q (w 0x1c741258cd5069a 0x32612088b70f66 0x32407cc9370e91 0x1cb2064c37706e6) (w 0x3260648261069a 0x198c2b283f50e79 0xdcc1b8825904be 0xb32083c7450a62))) (q (q (w 0x1a042458aff00e6 0x41c458852d0e82 0x1d2408e834d0e5a 0x1d1429884cb0e7e) (w 0xe2083c5290192 0x122c5c182db0cb6 0x132c39f852d0d02 0x1952087c8b10e82)) (q (w 0x44664d8afb0a82 0x22c43a0810f0e5a 0x3243a285310482 0x32608385d30a52) (w 0xdcc58588b7009d 0x13e38e823d06ee 0x41e35c80f306e9 0x43e4e280231851)))) (q (q (q (w 0x44e1a6834f009d 0xd4c38e823d1175 0x66406441178a9e 0x9a435c825900f6) (w 0x16c438e873f06aa 0x1cb444d819b0b56 0x1cf408b8b0b0a9e 0xfd435c40c98226)) (q (w 0x8f41aa837306e2 0x1cf408b8b0b0192 0x224455e85cc8193 0xc34181851102fa) (w 0x1c8c3a4811d0dce 0x32411e85c9003e 0x4c6549810e822f 0x16c439f816193b6))) (q (q (w 0x44c064823502fb 0x45e1a988b7022e 0x41c08b8357009d 0x1e4a083c0c902fa) (w 0x14b20bec10f13b6 0x5f434081d580d6 0x1cb406481070e7e 0x2a9434e41f78226)) (q (w 0x5cc0de812f0266 0x2b24225844f0832 0x228c3ce877d0806 0x5c4087839903ee) (w 0x5f4340819101d2 0x45c38e81070e7e 0x326089872d0192 0x13c06483570d71))))) (q (q (q (q (w 0x5040b440c9822e 0x3243a1410794fe 0x44e56a88f68193 0x8f208bc4f90de5) (w 0x16bc2d9817d86a6 0x45c3a180c90e82 0x1d042d787430a9a 0x3261bb83710192)) (q (w 0x208440c8a9905ed 0xb7c25b81d90a26 0x1c8c2ca83091566 0x32400f80170606) (w 0x45c27c8740822f 0x1d142a5837706e2 0x17243a485fb0192 0x1d142a58039022f))) (q (q (w 0x66435c41918192 0x24da0fbc3550e5a 0x3243a2837706e6 0x33e4087873c840b) (w 0xd542da86b91526 0x1d140fb82050e92 0x16bc3a0872d0192 0x7de0c885b10e7e)) (q (w 0x14542328cd31041 0xc0c44b86d1036a 0x3e4102c3350662 0x16c43a0873f03ee) (w 0xddc1b981910b5e 0x45c15d80c90e8a 0x1d0c06487450a96 0x7b207cc34d0de6)))) (q (q (w 0x13c3a141178a96 0x3e60be804f81f2 0x3e401c85450e85 0x218a07cc0c90e8a) (w 0x122c1f8817d9622 0x64608789491526 0xd5c0c887830e79 0x3243a2837306e2)) (w 0x10d42d78741009e 0x3e42d585b10e7e 0x43c3c387ea809f 0x193)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,354085007337986417480039653393),(1,123615100291544634567647238),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,118207700803608),(11,1007731),(12,563014831788482607),(15,1458299),(16,118761685377159),(17,14161666199),(18,8006855315719552426126),(19,1085481322133446801),(22,1523835),(23,55616823422429918951276679),(28,8188248174),(31,14362820694),(32,166076904860040403977992385416869901115438),(34,544756790485752738703819907216),(35,64080706283422559432220811),(37,111061009891360),(39,548919),(41,1040453024387145842),(42,7121154867514808877195),(44,105563317084184),(45,7932879158553416450186),(46,1135039612819579085),(49,76472122120488911333630093),(51,517946396499173414),(52,1139543211708235809),(54,963137300016918435932225585169),(56,927820691699654671),(57,1139543212379799721),(58,9335137995814983639154),(75,69823620475981601290174578),(76,6936696433976766726283),(77,95668115726366),(78,623994321178882285610828423185),(79,442401),(80,4612194984014522212400),(81,66498410321676530493775905),(83,3624255518),(84,1139544860908740754),(85,35228436569034580907816840072040382600),(86,12953460790),(87,139104395567218),(90,14429339702),(94,11946385495),(95,2535573579606265603804769164673041),(96,282270278373146871828672757766),(97,139103859171549),(98,76171219006820939109875827),(99,66498926925102680015872140),(100,1040453024387555530),(103,972895730905170071),(107,64987511238522682488291475),(112,544759207414955676838015410315),(115,1040449722094108786),(117,117658348617751),(119,1753174),(130,120958762500219),(131,7379544394185233825939),(132,62128581632032),(135,127008090284239),(136,9298244510417686110382),(137,66801084579530779870355482),(138,1135012671697158205),(139,102262501154863),(140,537328847096122237376208683148),(141,9298023808194401697969),(142,139104395567159),(143,4462667441651053929332178511077516),(144,126452025442351),(148,118210990121095),(152,127008023109836),(154,8892371093803142283378),(155,842216563175317526),(166,716158662482206859),(169,15052993573043837698114),(172,121508115734677),(174,62871116281940435107168392),(176,132506655056079),(182,6174736416),(185,17594266632214),(186,4219216619733198971018831429992583),(187,17594266599438),(188,102258205646891),(189,1139522869333803122),(190,7748555835753243009158),(191,132506655146150),(192,69518621698681124779114543),(193,68311725110943160459386910),(194,1035930177064779831),(197,247715023881977881),(198,9335151504415446753448),(202,292759816382890001),(205,132499137585207),(206,14563565622),(207,105563586428961),(209,48383813427217),(212,138550948315246),(215,1040450824827379878),(218,139102315233394),(219,12952453150),(220,1080966172600033338),(223,139104395919438),(224,105563720646689),(225,8892299034010014236811),(226,139102516559986),(227,63229100089403),(228,91819019944070),(229,72844901921771755282825249),(230,98416089710726),(231,124804368777350),(232,864770300876505137),(233,92918531571846),(234,644050484533125145),(235,99515601338502),(239,13826007151),(241,124258908258418),(242,132505379938449),(244,8523413693780991524998),(245,7674777888649368551563),(246,12483215470),(248,76171219006802244861567090),(249,126456253759655),(250,8523413693781327339694),(252,1080969475833340078),(253,1621361293842251815),(254,68724845699101),(255,1085497268072366254),(258,9335092951021140795506),(263,67078128984111),(266,9334998362782501650465),(267,294653608033182348305372545055),(269,126451823632439),(270,132505648365737),(274,95669055742090),(276,1139535512979595432),(277,9335137985368885264541),(280,1085494517548048529),(282,105561304514670),(283,132506654998701),(284,120959835725851),(287,71333006696401531641987104),(291,67078129041473),(292,1139528916916437173),(294,571996912696964135681015406706),(296,11879637135),(297,8523418197380484554866),(298,990911229396074611),(301,132505379643537),(302,1139543212782420168),(307,123616834470152191827386402),(308,1085494518219145330),(309,7969961827575354515570),(313,1085494518286262447),(315,67078129066091),(317,131948845064246),(327,8154420248466060157078),(330,1040448076047851662),(333,9298086840439994327101),(335,102816485367922),(336,99517816004722),(337,102816350888050),(338,102266662445202),(339,102266662445171),(340,98968060182643),(341,963800558974787610),(342,864793393505976353),(346,1080977173152145472),(347,139102986346675),(348,14563278880),(349,67077927714871),(350,131951596789784),(351,7859263322892843270280),(354,8892371099301103386797),(357,869298094524858422),(358,1085494515870302376),(360,12550561915),(362,9335137987568378314830),(370,64878904459323),(371,8523364152535823220878),(373,127556302315634),(381,96217871876129),(382,56826413324833400894414988),(383,977368538300244023),(384,1139514072167063666),(386,62128581246993),(387,139103656861798),(389,1044953873692033176),(393,16980508885),(394,4612194960923368480800),(397,1135009370343432208),(398,1085494517279621265),(401,68727396507755),(406,126457662619766),(413,127008157278374),(419,139098623991922),(420,95665699864683),(431,35738154893360),(432,1044962122311016622),(433,73753035258635561605455986),(436,10671218795),(437,117570471193471488694116358),(438,562982392370028573),(453,1139543208822644850),(454,972895731106177177),(464,8560329705974331482318),(465,7084252366119948566561),(469,126456320417847),(473,1135009371148738588),(478,65287861012938631364616327),(480,626464158805286995980201558130),(488,9003047054646242328782),(489,9298023790045345349664),(499,1134987379708313723),(500,7084252321034669383702),(503,1085495067505336465),(505,508967236334567438),(506,355825057190502431),(509,9298244507668236009587),(518,1135012667535400991),(522,869298093518168209),(527,9003096594242143404238),(529,117112015798416),(530,66498041229166870657138828),(532,1135012667468292127),(534,118211795902578),(536,14295916658),(538,14430134386),(540,118211661160562),(541,14161174642),(542,963886882650996851),(543,139103389237362),(553,517976083514449967),(555,73752592536779443454320793),(556,1067469673812541582),(558,7564079388915934544008),(559,531473140380483606),(560,1139543208419901470),(561,97311141593120),(567,360331405596942367),(572,86322065752118),(573,8275470732594826961968748109750301),(575,8117283551094550700171),(576,14765670539),(584,8892371092702020108440),(588,1134993975435706398),(593,8855121769602073616408),(596,15053106169082238533698),(597,869298643206906003),(599,1135033563760509046),(601,4361238062473167932601977978077324),(606,139103053611165),(607,5829828732011913723937),(609,486447590205251631),(610,67078129066063),(611,32437673631766),(612,105563586494497),(613,391843406298734606),(614,355810211233259542),(617,594273485620945038278543507544),(618,6174670880),(619,5906235424),(622,67078128787503),(623,113262248255635),(624,1884387),(625,15436898419),(626,1859699),(627,1049407440238239823),(628,1139522868260053106),(632,139104328581301),(633,131953878491194),(634,65289410679054060817121415),(635,138548666654744),(642,534848433988481306033139097735),(645,127008090103977),(647,68727396458543),(653,8523364151436110266482),(656,508963937866612783),(657,114904803835929),(659,833234654902837280),(661,138552290533454),(667,7969808679346279465096),(670,990905181410615443),(672,9298244507666356805806),(673,972895731307724914),(685,76166828150243410099798065),(686,4868288383929768548184116817625118),(687,76171182000680671619383344),(689,139102986633330),(690,1085497266461343889),(691,67078129016879),(692,67077122220111),(694,837756402310529057),(697,7718420535),(698,1040445326866129038),(699,67078129066031),(700,62870636662092568835793031),(701,16108011631),(702,14362001441),(703,76169927248248601179316246),(704,134705409843314),(705,134705409581170),(706,134704335839346),(707,124808731189362),(708,126452226809958),(709,132505111175214),(710,134154512908402),(711,132505983983665),(712,126458199490670),(714,16980549746),(715,16443416690),(716,16443154546),(717,139104664330354),(718,139102717812850),(719,118207768748146),(721,869296444452053127),(722,1135041810500321395),(723,65289410557456870878118033),(726,16912441398),(730,139101979770994),(731,124259243548786),(738,995414829023428760),(747,68727396483179),(748,563017031416119388),(749,563017031416119356),(750,62568995426430379329896481),(751,139101778436253),(752,67077591982135),(753,124259243868274),(754,14362271850),(757,8117513250619136376978),(762,842271545871089778),(763,118211057238130),(764,8523368656685407723634),(766,5111711971772808855189187672096916),(767,1049465171377447046),(769,118208171524243),(770,9335070435771178877042),(771,1080950780175761438),(772,6899897520321339637874),(774,63472664173795650820104206),(775,1135034663943438451),(776,66498004475292510776819745),(777,9334921783996583198860),(779,8486466158039661658246),(780,1085494517682487497),(781,14315123789751604543522),(782,15089887040847405711394),(783,292766964819157017),(784,1040450275608092807),(785,8855301933378646753310),(786,7527100332376132321416),(787,120956615057555),(788,14942313105852063088706),(789,62128313196576),(790,63229099958319),(791,76171219006802245734318260),(792,711649014735487006),(793,126456320417850),(796,124259109388402),(797,64986551913254707258335368),(798,62871780481794833929068586),(799,1080944184179867760),(800,66496713050082214595928203),(801,702597279957565488),(804,64878367170607),(805,9039467613147485446204),(806,80273610948714),(807,1040449725315334291),(808,391843406298734618),(810,76171219006821487456190641),(812,62127709175822),(819,4612222008912633413674),(823,64987289796530653948436616),(828,139104060407922),(834,7919788142),(838,8855364983772758269967),(841,508942495175229478),(847,1135020366264770638),(848,113809789403275),(849,2535603291075452371180973009010735),(850,124259243802738),(855,43432789884945),(856,391843957598208031),(862,4353724365611158724633),(870,80273610948662),(871,837749804301860922),(872,1139529465061539954),(873,1035947225669755014),(874,927821796849270862),(875,1067415239395909679),(876,1085494517481013401),(878,396364600662482975),(880,47833453879321),(881,963881381267652723),(882,113812876533899),(883,98968060395688),(885,1135006073687965820),(887,1085494518286557298),(888,1085495068377948360),(890,102262836715574),(891,644044985431482393),(892,127008089907353),(893,120960373448861),(894,1139544861982916817),(896,34156102363165156679475231),(902,119304595562528),(907,127557040611481),(912,534855080792732592693710151697),(913,12550840443),(924,1080990366084055158),(931,132506654974128),(933,1035914785915191329),(934,126457662595150),(937,4612194984014522097711),(939,67077927714903),(943,118761685827698),(944,833213763510747167),(947,118207097659506),(950,131956831346800),(951,1035945575932190859),(954,1085495067438080145),(956,9335047914476117885042),(958,113813212414094),(959,139102785298546),(962,131956832059503),(963,14832836817),(964,113813011112078),(965,131956831797359),(968,932357836364963985),(969,119311441690777),(970,48383880863775),(971,73752592509707811467788347),(972,990910129548935282),(973,119311240405195),(974,977397681265098894),(975,128102769434758),(976,116562259992721),(979,1139528367362121843),(981,508942495779250208),(982,1080950779504238625),(984,132506654843053),(986,98416425255046),(987,1139543211037491314),(989,562985691509030944),(991,8892366588004559020166),(992,247715573772001294),(993,102266997989522),(995,118759605280937),(996,124259378307186),(997,1040449725315334286),(999,120956816351346),(1001,12952387614),(1003,14563532854),(1004,6973580914923319853086),(1005,85769491177500),(1006,4462655047742924050855373231497355),(1007,62569475050789542951002254),(1008,124259243827314),(1010,86322065752122),(1011,1134987379708313724),(1012,864771402066083904),(1014,114912522731674),(1015,139102114128026),(1016,127008760782983),(1017,680108418677530674),(1018,124257364779122),(1019,16980517057),(1020,8338770570322331451446),(1021,139103388975218),(1022,63229301448791),(1023,963857192078991494),(1024,117660630048832),(1025,117658348347422),(1026,138552827412599),(1027,16980353224),(1028,7969862722541807894664),(1029,134154848501913),(1030,139102717935730),(1031,7895737918543643328543),(1032,118761685311602),(1033,134155586953330),(1034,139104060145778),(1035,1017931727581429874),(1036,139103791939698),(1039,711652314142883979),(1040,139103791677554),(1041,121508719665298),(1042,115461271756914),(1043,1017928976990093426),(1044,131951999442974),(1045,127008761045161),(1046,113260301770782),(1047,139104060244082),(1048,128107534303346),(1049,1134992875118403645),(1050,927847083804196911),(1051,118211527385202),(1052,4169256924873861890073),(1053,116010960453811),(1054,118207835979890),(1055,116560246309013),(1056,139102986403954),(1058,120958829617266),(1059,62128312811537),(1060,132505111175335),(1061,810742502201942131),(1062,76472896982818098687180914),(1063,16107552879),(1064,1040445877024571527),(1065,8375371309099063795786),(1066,9297861607130701094938),(1067,113813010727054),(1068,4501523500931586908186),(1069,968361341126533234),(1070,1139528917520367730),(1071,972895731307823254),(1072,7084382987553988771984),(1073,14094540954),(1074,8523368657785053610098),(1075,837756400364838942),(1077,65289669010057027776749704),(1078,120960574931058),(1079,113812741693455),(1080,4353949547791886106646),(1081,120960709116018),(1082,1044962121573064870),(1083,455612715245090992391564951686),(1084,968361341193633816),(1085,563012083009683516),(1086,1085494518286295154),(1087,35738154827808),(1088,9298244507667900555379),(1089,4353724365610353369110),(1090,9335137989767737180274),(1092,139101778206877),(1093,118760209293426),(1094,8855477601807164031120),(1095,1135041810433212531),(1096,132505379938511),(1097,47834124779545),(1098,124259109847154),(1099,1139509673315336306),(1100,118761685434482),(1102,126452025417838),(1103,67077592113207),(1104,968387179918213234),(1106,810745251450986635),(1108,113262180819002),(1109,86871888756769),(1110,7969961830324536705174),(1111,139102315430088),(1113,113257885909039),(1114,644062579161038879),(1115,11677851755),(1116,76169189473097531070529568),(1117,1085434587788042295),(1118,16107036726),(1119,139104060407989),(1120,131956831371382),(1121,14831779872),(1122,4482848325663525781442146834940040),(1125,508966136822898735),(1127,86871888445473),(1129,9297875170711779197052),(1130,4612194960922563051549),(1131,131953073274998),(1133,932325396946477086),(1135,968389382498336903),(1137,16107815023),(1139,563012083009585200),(1140,1040449725315760270),(1145,127008761307337),(1148,139102785249468),(1151,118211594494102),(1153,4058639516323945988113),(1156,8855274911783164182555),(1158,13825335343),(1161,535978939030700055),(1167,16376332457),(1168,648548036309671951),(1169,783705503623798799),(1171,562985691509047322),(1173,127007620407462),(1175,120960373604556),(1177,927828388281180175),(1181,118760611709065),(1182,132506654998704),(1183,531473140380385302),(1184,128100621664310),(1187,515043509127709532471063355532),(1188,1040449725517127830),(1190,837768498281513018),(1195,1040449725382910157),(1196,810742502202261534),(1201,55616491349509745386070151),(1202,1135009371282956318),(1204,8892371025623823908896),(1206,1044962122311000233),(1211,103916332540050),(1212,7489927593560938135594),(1213,12685041819),(1214,8486475169637500305608),(1216,126457662529583),(1217,111611974123661),(1219,355820107844632593),(1220,15906521293),(1222,13825335350),(1223,1135039612819472587),(1226,1040455772629491847),(1227,134156593717464),(1232,1098999819476074648),(1233,68725382848541),(1242,134154714284185),(1243,1044962121035858055),(1244,132505044066449),(1245,115462278439051),(1248,132505111306409),(1249,391843957598109727),(1251,132506990731472),(1253,968387729405624455),(1254,8375758671996754477194),(1255,1040445326933483655),(1259,1135039612819472588),(1262,1022385842474016842),(1264,1135039611477287116),(1265,1531950),(1271,549504033107746847),(1273,1139543210634641553),(1275,131955220422710),(1276,932356186829086859),(1278,72846303590543996907642912),(1282,65289410570967669760229511),(1283,1302574),(1288,98967590600758),(1293,113257147588662),(1299,1022428724232855659),(1300,1139544862251253964),(1302,15436726383),(1305,544757697290793403921059741836),(1306,118211594018951),(1308,869298643206905910),(1309,70427898814747242860322966),(1312,127008761372873),(1313,132506990485680),(1314,70427603630808318149271692),(1317,139102986313901),(1318,869298643206905995),(1321,113259899117592),(1325,5903674262249740050567),(1326,932325396946477110),(1333,1040450275608019079),(1335,1040449725315776659),(1336,1135039612752355529),(1337,14765211723),(1340,534854176828936409132123234440),(1341,139104664256712),(1343,14832697501),(1344,111064097464474),(1347,1139544862318362829),(1351,1044962122311336110),(1353,14564384972),(1356,14564294809),(1360,127557845917849),(1363,70126220951342823417389230),(1373,1139542661885690056),(1374,9335092949373081411738),(1375,1134993977985957921),(1380,977396581753471115),(1381,1080950780377014302),(1382,1085466478256726161),(1384,7969961829221736317074),(1387,95668787273871),(1388,117657945587801),(1391,64383048328715367900954771),(1392,120959836332171),(1394,968388282986668167),(1395,35738154893344),(1396,121510599155912),(1401,7121294485151041167390),(1402,35737886392352),(1404,12483256435),(1405,132506990731440),(1409,626464157735231702525732356240),(1410,869296444452093982),(1411,131955220668463),(1412,119311374590104),(1413,1425454),(1417,128103306305670),(1419,995414279334748358),(1420,4612194984014454841361),(1421,124806650757288),(1427,120959836577949),(1428,4612194984015327404061),(1429,995413729243398294),(1433,98967590600810),(1435,1035941169227751463),(1437,15435948079),(1440,1085494518957326504),(1442,517946396499173398),(1448,355810761995796494),(1454,8854941606369753817114),(1456,8855301948225745174700),(1460,3209999211442194341917),(1464,833228057832972320),(1466,1040445877024596103),(1468,563014832191529019),(1472,132505043869835),(1473,132506655064248),(1475,134156593717432),(1476,562985691509096480),(1477,76472675437228434505547921),(1478,76171219002310742278537423),(1479,4239479217460481894408915371786376),(1481,15638225065),(1486,7859033637662647066764),(1487,932355633516232839),(1491,76472675473257231524511897),(1495,62870046285209169762017416),(1496,508942496047685664),(1499,66498668206754957038444558),(1500,138554572234864),(1502,1080977168656080974),(1505,15436791927),(1506,810742502202245148),(1507,134155922120857),(1508,1080962878159519856),(1510,5866771765803084726378),(1513,72846488535428975929393296),(1515,105563720744993),(1516,1139543212379734221),(1518,15436013683),(1519,837755296490463263),(1524,16912957563),(1528,102265185591326),(1530,869295894763380881),(1531,138550948356203),(1533,12483256374),(1534,1080966172666880043),(1535,138549069307934),(1537,105563720712225),(1539,126454038716440),(1540,86871888822305),(1542,869293696008462448),(1543,86871620321313),(1544,1135039061318017102),(1545,465519862336850895076083253388),(1546,720663362091008142),(1551,85214298890262),(1552,1135009369000632363),(1555,977373488317800582),(1563,8855148809891132743705),(1566,138553901154415),(1567,126456320352314),(1571,1080966173405634672),(1574,105563317993505),(1575,864793393237540897),(1577,55616380669045303061651592),(1580,56825306493165181198278796),(1582,927847086958428193),(1583,139102315061402),(1584,1035933478015516705),(1585,7084261373319203307553),(1587,126456723005504),(1590,1085484072322023622),(1591,1135012669683376192),(1592,126454441304094),(1593,36557907971070132391120708948521549968),(1595,7084401006901038776476),(1600,9335133486167774265498),(1604,65289853522512868277403784),(1605,120960037904523),(1607,4243016880121228550169),(1612,8892371099301304778958),(1613,1135039612752511150),(1614,4243142982560129671193),(1615,534854175943384603354314457224),(1619,126456723071040),(1621,927847086018904097),(1622,79171951271969),(1623,105563720335393),(1624,105563317682209),(1626,113262583472192),(1627,5866722220709424185450),(1628,15436013674),(1632,1085494517279613073),(1634,1080977170870444062),(1635,475421871420022898149662179361),(1637,247715573772009497),(1638,8892168412026620747834),(1640,1040455773166362759),(1642,85214298890254),(1645,2914833287466285522969),(1648,139102986633397),(1649,138552290541679),(1651,265729972281516046),(1654,83015275634702),(1657,1581102),(1658,211686776753012753),(1660,294663884419202946561789394975),(1663,120960843423898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b7a027c04f0e11 0x2e4c41040f9885e 0x1b740774191909a 0x1b1a0fbc3890732) (w 0x1cec1a8820b8326 0x22dc3bb4211834a 0x22bc5f442138482 0xe7c0e6815100a2)) (q (w 0x20f447f847501a2 0x1ce2028c01f086a 0x90446b42238482 0x8b61aa86c2844f) (w 0x183a11ec48b0d15 0x43a12fc93d0846 0x54431f42638916 0x193c2bd426f829e))) (q (q (w 0x62c38a428191c6 0x4bc0a486c30d52 0x30dc66542878282 0x19443ae42978d86) (w 0xb3e62380388593 0xb7e354818f0d85 0x4bc1408b5d0eb9 0xa060a486c30196)) (q (w 0xe2184c5ab059d 0x5240a082df0502 0x2262068c0d1003e 0x16c43ae8287047a) (w 0xc2438a80cb01a2 0xb7c140814f0e2a 0x2262068c1490282 0x29bc1e741498916)))) (q (q (q (w 0x1c520a7c5f710c6 0x53c3ae423d8b56 0x8f421d87150b62 0x53e3b680d10016) (w 0x7b211ec1930d85 0x121c13588650f0a 0x3342c68451070e 0x127c431814f107a)) (q (w 0x213a066c43b01a2 0xb40a7803906ae 0xb40a780388503 0x100c1c8857a850f) (w 0x1ac1f68a7f0ea2 0x1b0c32884cb1212 0xa1c25384d5080e 0x10ec068849f0502))) (q (q (w 0x33638a80cd0eba 0x19b439b80351011 0x2a6406c81970332 0xb7c11e8a7f0d16) (w 0x3340c482810d86 0x10ec068849f10c6 0x8f63d68736819b 0xb440a7822713c5)) (q (w 0x278a066c0cd0503 0x65c26542878aae 0xd5c36184370eba 0xa542bd43098cda) (w 0xc2621983090116 0x140a18fc49310ad 0x100c16c83b903c2 0x12841e383870722))))) (q (q (q (q (w 0x1ac272857b063e 0x10cc066814f0612 0x3441ab86c301e6 0x53c01c84370eba) (w 0xc2638a80d5003e 0x1c5414c83530e4d 0x235a184c0cd0612 0xc240a780d5003e)) (q (w 0x5c0a788d681ab 0x127a184c357019a 0xe42bd88f314fe 0x3340a784e5002e) (w 0x323a068c0d101aa 0x242414b40d585c6 0x230413182c8852f 0x242414b868b002e))) (q (q (w 0xc2436180d105be 0x34638a80cd029e 0x34214bc0f71655 0x33400b88d706a6) (w 0x53c16740d1829e 0x238a066c0cd0502 0x61a066c0cd01a2 0x187a044c1ad0112)) (q (w 0xc6430f40d18622 0x3dc238414f8e4e 0xa060278628835b 0x12a2001c04f0005) (w 0x13c1b542c9809e 0x30602780c0859f 0x11ea0a9c04f02a5 0x13c0364309809e)))) (q (q (q (w 0x1b6137883c809f 0x11dc21a88c3093d 0x2f2218fc1991022 0x2c2c13882750fc2) (w 0xf6c346817509c2 0x1e64457866d176e 0x1dec3578785096e 0x268c3a88389073e)) (q (w 0x3f43c988df08ea 0x1aa40c5868b0252 0x5c418f812f028e 0x11dc3b3834d0e6e) (w 0x8b421a87151022 0x1b0c3d6813682eb 0x3941e6875106aa 0x9bc036863f094a))) (q (q (w 0x10d41a6873702ea 0x23c31f406d819a 0x9e1a9802682eb 0xb6202ac00b00a9) (w 0x1954270418b8b62 0x1160ee8044845b 0x159a137c7f70a81 0x110c56442758b56)) (q (w 0x70e1cc810f0386 0x120218fc757007d 0x31c4448842b0226 0x2f7457c80390af6) (w 0x2f5c1a9812f0802 0x23c1e688e9069e 0x178a089c1450296 0x23a41a9811309c2)))))) (q (q (q (q (q (w 0xf3442b808f079a 0x216445e4113811e 0xb4097803909e6 0xcd60a88145022a) (w 0x10c424087870bf1 0xd4c2d4833486a7 0x200c311433581de 0x1c5445c870686cb)) (q (w 0x1e841b2865106d7 0x3bc20089f9066a 0x1404781130c2e 0x52c5eb812f079a) (w 0xd3c0a88145005a 0x126c12a8880866b 0xcd4448835307f6 0x185c200878913f2))) (q (q (w 0xf34002808f0226 0x1edc12a82d4866b 0x1e9c417425587d6 0x201c12a8abb07be) (w 0x10043c48335115e 0xd3c08983cd011e 0x1a5c0fe87188227 0x956079887083fb)) (q (w 0xcd641480f31179 0xf34047811310ad 0x1b4c3c383fe811f 0xd4e15d809e8227) (w 0x177460782f30255 0xed4369810b0312 0x23400283a50016 0x25921b2c6a10102)))) (q (q (q (w 0x1ce418dc31b032e 0x27c07785b1069a 0x2c00285dd0c26 0x303c4558b9d18da) (w 0x1a84021808d0102 0x23c1b283cd0312 0x7ae1dd81ea8087 0x4ac1778ad71255)) (q (w 0xe441fe81eb076e 0x177460788ab0dca 0x2c002810b0086 0x234040808f079a) (w 0x7a2021c1890d42 0x484047800509ca 0x16ac0478b0b002e 0x27c1e680430bee))) (q (q (w 0x2f7459d86848087 0xf342fb84a10192 0x2064c08f1616 0x1c543898001881e) (w 0x27438241eb8cba 0x1b4c40c409d8cba 0x1b8c0028abd0bfe 0x129422280c90016)) (q (w 0x195a1b2c3cd0942 0x7aa182c6c3060a 0x31b418281eb916a 0x2040478b0b06ca) (w 0x3bc02186a1011a 0x128422284a70192 0x2e32182c3cd094a 0x2040f583659122))))) (q (q (q (q (w 0x32407780430d42 0x129418284a1088a 0x7ae0478b0b079a 0xf8c4e380010e29) (w 0x132c1c3865d0e26 0x7ac04b83f90722 0x204035808f1616 0x1b8c07780430d42)) (q (w 0x128422280c90016 0x1b02000c3cd094a 0x1b1c40180438a1e 0x2c2c18280010103) (w 0x324350808d011e 0x23657c80388003 0x54404685e30edd 0x2c2c59d84e10002))) (q (q (w 0x178c5e1408d811e 0x1384046809797ba 0xe2046c00102a2 0x2e0445540c997e2) (w 0x7ae000814b028a 0x54415d85cf17bd 0x52c0f582df0a96 0x27c0478b0b028a)) (q (w 0x1f0c2c643058002 0x10c42408451051e 0x2c4558c09052a 0x23a43ff8151028a) (w 0x624002814b0092 0xa3e0468001079a 0xa3c18288670071 0x16c40f582df0a96)))) (q (q (q (w 0x5140478b0b013e 0x23a4077814b02a2 0x402483cd011a 0x200c04d80c883d7) (w 0x23a40a58151011e 0xf340008049011a 0x23c44888d68193 0x402483cd0802)) (q (w 0x16343e185c0851f 0x120427d878708a2 0x2c1478431104e 0x124200840502a2) (w 0xa3e0468001079a 0xc1621888af10a9 0x1164448882f0139 0x16c43828305052a))) (q (q (w 0x4bc0478b0b0c02 0x1e240a58151028a 0x12447480ef0802 0x2760468001079a) (w 0x274147865117f5 0x23a40778151025e 0x402483cd011a 0x1c4a04ec0c903d6)) (q (w 0x4bc04786510692 0x3bc2d480c903d6 0x1241e6808d11d2 0x40a8809d15f2) (w 0x23621a849e8003 0x28d43f38141157d 0x20f402488d30092 0x1172024c767086a))))))) (q (q (q (q (q (q (w 0x19c443987e70056 0x2afc0cb8a7f0282 0x20f444c88ff0f26 0x1b1c0c484350092) (w 0x223a024c20b0d1e 0x11c42df81270586 0x1cec347848b05e6 0x1b1c0c481990326)) (q (w 0xa0432340498092 0x1434139825e811f 0x3263808b0a813b 0x7ae086835705f5) (w 0x7ac105c3510135 0x22dc0868cb10326 0xd3c105410d83d6 0x7ac0cb866a83d7))) (q (q (w 0x7020f5c34f116e 0x22dc335420b86ae 0x1cd2105c1eb0416 0x70410581a706d2) (w 0x155c503420b83d6 0x331a140c6d504bf 0x66435a4085810a 0x103436341998e36)) (q (w 0xb0e17a8624851f 0x2dc2bc805718c5 0x2145eb8c030312 0x2160e081e50382) (w 0x183217ac4dd0da9 0x14da17dc07b0812 0x212182c0fd0056 0x2f7c35a408584fa)))) (q (q (q (w 0xda608680388693 0x251c613826b11b5 0x9ae57280bb016e 0x1e841b8c4830a85) (w 0x16e443a426b84d6 0x7840f3874b021e 0x9fc3e9826b00ce 0xb6c1788b0500be)) (q (w 0x624607834d013e 0xbc610d803884d7 0x25642cb851f070d 0x2a4c44585bf0b86) (w 0xa842cc858c86e7 0x80c43a82f08543 0x256414280bb148a 0x1f7c46d84390542))) (q (q (w 0xaec1b9841300c2 0xb42b6826b17ea 0x6246078c09069a 0xd440c9810d013e) (w 0xbac28485208407 0xaec361825912b2 0x2bcc1b781cb198a 0xb4101810d013e)) (q (w 0x62460487d3069a 0x72e1a88193160a 0x16f4101c5930bb5 0xeac0cd8acb0a2a) (w 0xdbc18887d90072 0xd6c58281cb050a 0x15b4016810d013e 0xd446078c09069a))))) (q (q (q (q (w 0x13820c9c1930312 0xdc451985e300a6 0x72c2d582e48397 0x64c0ee833d00be) (w 0x303c604834d0ada 0x27c0c4810d06a2 0x72e229809e8327 0x74a00ac1930029)) (q (w 0x1fb20c9c0fd00aa 0x47c244879307aa 0x55c095882302be 0xbbc31d81930246) (w 0x5414284150066 0xcf4375411f8312 0x6432641578672 0x16ac004834f1616))) (q (q (w 0x55c58d894d0bc6 0xce419e8a4d0956 0x6608f809f0682 0x640abc2f306dd) (w 0x661a680150312 0x41a0e9c0fd12c5 0x41e06e863b006a 0x41c0eb80570131)) (q (w 0x26617480dd03a6 0x253404f84530bc5 0x264083cc0d1636 0x47c0c48015069a) (w 0x6413c8b0b04fe 0xcac19c81068133 0x9e413f8b0b0132 0x256200cc11f0032)))) (q (q (q (w 0x11c204ccbc5031e 0x26a083cc9f1912 0x201c2f5411f869e 0x1d7c44c839501ee) (w 0x9fc0ab41d3886a 0x540c484150132 0x192436041578032 0x43c284855c83af)) (q (w 0x122c55086c31596 0x47c01c83ab0336 0xca455f89650692 0x55c00a809f067e) (w 0x122c2ce411f8032 0x217406d897684d7 0xd2a06dca79025a 0x25641a6826b84d6))) (q (q (w 0x5408f81570032 0x47c2d581d6823f 0x27c1a683490fa6 0x9d4467411f8032) (w 0xd3458582a7003e 0x75e00c809f069e 0x14cc17982031015 0xcfc55f83b3119e)) (q (w 0x63c3548311002a 0x63c1358098831f 0x47c0ab8019002a 0x25f208fc34d03ae) (w 0x10b440b846d09f6 0x290c2b881e5090a 0x55c11d85650ade 0x47c1a6828b03ae)))))) (q (q (q (q (q (w 0x1e4c06d418f802a 0xd2c01982ef13e6 0xa2c1a6818f0132 0x6240ab81d7023e) (w 0x202a04cc019002a 0xa2c06dc36f0582 0x5404c82e90312 0xba40c480da823f)) (q (w 0x202a06dc0150132 0x55e00a809905d2 0xb7c0ab81cb0b31 0x36c13c8b0b023e) (w 0xd3404c80190692 0x65c45d865e8033 0x26445d86b48133 0x940874099813e))) (q (q (w 0x1a458140258f96 0xd340f580990636 0x3740ee81db0522 0x64455833906de) (w 0xd3c0c4801505d2 0x168c017800880d3 0x15425f402f81fa 0x64455801501ee)) (q (w 0x5140a084be8133 0x260c54040db9156 0x48c01b80db084a 0xbc04c836710ee) (w 0x22ac00a8189067a 0xe1a01bc0690032 0x494018801b10be 0x3f401780650f26)))) (q (q (q (w 0xdc0b4816f01b6 0x6445580150312 0x3f4502402f80d2 0xed423940378912) (w 0x122401b8099024a 0x22ac00a818914fe 0x12fa017c02f0032 0x28ea01bc009001a)) (q (w 0x122c55082f30326 0x11cc00d879e80cb 0x15402d401b8256 0x2a8403280370036) (w 0x1a40c4848b05e6 0x22ac00a802f01b2 0x19c200ac3510032 0x8200cc73b034e))) (q (q (w 0x4f40cf401b8916 0x40400d8187002a 0x292c257402f8312 0x5640aa80ab0162) (w 0xef40958107057e 0x1c00a838d060a 0xd5c017802b030e 0x27c1aa83ab1396)) (q (w 0xde0c481010036 0x2c2c4c08185013d 0x2e41f080b080b7 0x1c1ee810480cb) (w 0x2cc1f28872800f 0x117402d8017000e 0xd541ab80370f26 0x6c4e5802f0056))))) (q (q (q (q (w 0x1882003c1890202 0x1322003c0070916 0x540c48187027a 0x6c0418c4c8037) (w 0x1e0808007002a 0x6e00a848b1805 0xe5c435402f800e 0x18402f83870012)) (q (w 0xdc01080b2806f 0xc14092812b01be 0x70407e802b005e 0x540c48c0317ae) (w 0x54601402f800e 0x1c00a81c0806f 0x16c0158c0280b7 0x32ba02dc007002a))) (q (q (w 0x142f7804911ce 0x8cc12c83df080e 0xc1409582070012 0x84094838700ca) (w 0x49406f81e5047a 0x2f5c601805b01fa 0x62400a81c1005e 0x4a41c384b9000e)) (q (w 0x62407e812501be 0x1c5eb8c0300b6 0x54601848b002a 0x50424e4007800e) (w 0x2b846314009886e 0x545eb80070012 0x8f40428b0a8013 0x66417285490aae)))) (q (q (q (w 0x12d400a8c5d0382 0x51400480010bee 0x545eb800718c6 0x842d5809e8043) (w 0x1c63181450bee 0x169a010c01517ae 0x3dc06c8a7f0f26 0x300c00484b90042)) (q (w 0x2600a81c117ae 0x10dc0a082150091 0x2f5c601800b01ee 0x60c16c4021802a) (w 0x27c03d85ab0532 0x4ac10c80e516a2 0x96445282071616 0xe1c00680350162))) (q (q (w 0x2e2c65784e50f26 0x23406e80df18ba 0x40a2804d0796 0x318c25d80570146) (w 0x1c0c48021051e 0x6640e08bd71806 0x46a010c009002a 0x15c320816b01ba)) (q (w 0x2cc05883af162e 0x2e743c98387006a 0x62402b804d0796 0x540e08bd71806) (w 0xd4337402f8ba6 0x17f2024c4b914fe 0x35c02481690566 0xbc63180d9086e)))))))) (q (q (q (q (q (q (q (w 0x2f5c60180070312 0xbe2e980150382 0xbc0a2814118c5 0x545eb80090042) (w 0x3fc3014009800e 0x22417a8b0a8043 0x16443c85ab06ae 0x6942f1809f0022)) (q (w 0x543f481cf034e 0x460048021000e 0x27c65585ab09b9 0x5407d883d029a) (w 0xbe1ab8b0b0002 0x12602c810d0ae5 0x20dc43283bf0165 0x12d425c8a7f09c2))) (q (q (w 0x27c024808d0bc6 0xbc626807d00ae 0x240c480150022 0x61c03e83a28023) (w 0x44264819f01f6 0x6240108007002a 0x4f41d140118012 0x84008814b005f)) (q (w 0x2600380150012 0x2cc05b82090075 0xee09d87dc8023 0x1261a283430019) (w 0x2c2a02dc0df0c81 0x9c58540658116 0x23425d8210804f 0x313c09e80170b96)))) (q (q (q (w 0x5401b80590992 0x216c01740378012 0x1c00a8021107a 0x2400b803701f6) (w 0x6642e88cae805f 0x2600a8009005e 0xd441b804d175d 0x218c14b8a7f18c6)) (q (w 0x51c21a808d0bee 0x2f5c60180070312 0xbe00480150382 0xd606e832f02c9) (w 0x87c01bc2a9061d 0xccc17e8c630286 0x1c0c481dd00be 0x7045eb8c030012))) (q (q (w 0xda026c02f002a 0xde0c48009006a 0x1694026891f0019 0xb0a034c02f070a) (w 0x70460180330312 0x11e1c78046810b 0x11c62e82870071 0x1a404280df070e)) (q (w 0x5c00d809f0b56 0xbc0e08037066e 0x50c01a800d0016 0x2400a8c0317ae) (w 0xba006c04d0312 0x32bc00b855106a6 0x2400682211616 0x2312006c02f002a))))) (q (q (q (q (w 0x3c019863b040e 0x3dc06c803502ce 0x6240068c63027e 0x2f5c6018009000e) (w 0x3602680150382 0xe1c007829d01f1 0x3dc06c85a70066 0x318c3c9866f027e)) (q (w 0x134006805700c2 0x6246018bd70382 0xd540048007002a 0x86c0c040078012) (w 0x73c00b85e28013 0x1b342d585e2801b 0x341408039039e 0x3c0f48008801f))) (q (q (w 0x1b3436781cf001a 0x261ab8b0b06aa 0x2404181011829 0x42004c0210356) (w 0x24ec236400d8966 0xa242b5830a801f 0x3400780b10023 0x1f402b814d01f6)) (q (w 0x382007c1ab000a 0x1f1a00ac1ab0f0e 0x46c119804916c2 0x2c0d581f91826) (w 0x53407d80570276 0x2c49d80b08017 0x3400a846d001e 0xd5c1a883550356)))) (q (q (q (w 0x3ec02b807d000a 0xc2a006c009029a 0x3e58985c3041a 0x6ac007800b0161) (w 0x141ab835106aa 0x119c07d805700fa 0x2e004814d001a 0x3c05880110165)) (q (w 0x6ac00684670016 0x15c03e800506a2 0x16004814d01f6 0x6ac23f84490075) (w 0x12ec3e781048013 0xd34467800b97d2 0x2a006c01706a2 0x684353801706aa))) (q (q (w 0x2e0068735195e 0x32b40d08a5b0d4d 0x32bc0c48cb10e6a 0x193400088b2801b) (w 0x17941ab8b0b001a 0x360038caf0016 0x3d409c80891165 0xd5c2f28b0b001a)) (q (w 0x32c465681a10d4e 0x2c0038735195e 0x314c0658b8e801b 0x32dc085400f81b2) (w 0x13143b94011803a 0x37c3d081e50e9e 0x2ec00780110246 0x1c2f2800b0162)))))) (q (q (q (q (q (w 0x2ccc17782850066 0x624006833d0672 0xedc67f8386801f 0xa14003801102ba) (w 0x3419e83391666 0x18409681230c4e 0x3c0b1815f02b6 0xcf459982ef0066)) (q (w 0x3e00681890672 0xdbc13c828b11ad 0x62402f8b3305d2 0x105400385e50016) (w 0x46200ac00d001e 0x7dc20140118022 0xac05286c10226 0x1c4c008812306a2))) (q (q (w 0x2f340854011892e 0x6e5fa8505024e 0x1e1c00884c50e9d 0x31640b7801b08ee) (w 0x2ccc14580dd0ee6 0x2c0c48bf506de 0x3c20a80070bca 0x341798015001a)) (q (w 0x3640a08c588023 0x3e00780150022 0x2c00783690d11 0xe2007c0070bca) (w 0x1794005800f0416 0xd44006400b800e 0x2e0a005c00b119e 0x3623b8b3b05e6)))) (q (q (q (w 0x2c2c03d84350c19 0x1dcc204800b069e 0xbcc0878b830e9e 0x16ac65c85e50916) (w 0xd4436087130c02 0x4659d8cf2801f 0x5c00ac00f0071 0x77a008c0110037)) (q (w 0x6e00d8011021e 0x2c2c0fa84dd0e9d 0x139400b800f069e 0x46008801b090a) (w 0x1384008834d0bc5 0x7603d860c8037 0x70c3b380f7039d 0x2c2c48680251292))) (q (q (w 0x213a010c435069e 0x542f18021069e 0x74a00ac01b0022 0x41402a88070912) (w 0x2fa407e80f70f6a 0xd4400a801f00a2 0x461a6801b0022 0x33ca00ac4c70d4d)) (q (w 0x3c01c82d9048a 0x5c008875b01e6 0x1c9414c83510d82 0xea426b401b8e26) (w 0x12b41648153127e 0x2c00d84ca8043 0x1b0438980110eb6 0x2c0b6401b86a2))))) (q (q (q (q (w 0x6e1a6801a804b 0xe9c16480030ca1 0xf1c32683870026 0x12843a78431079a) (w 0x2c2c26687cf093e 0x3cc00587650dbe 0x12c435384a70eb6 0xd443608713069e)) (q (w 0x6c1a687250022 0x1d6c079800b183e 0xd4436087130022 0x6c1a088408027) (w 0x5425380130eee 0x1d6c079834d0e4a 0xd4436087130022 0x2c2c006884e8023))) (q (q (w 0x3e00781a8801b 0x3a008c0110049 0xbcc406800d069a 0xd3c00884770036) (w 0x9343e086c0801b 0x1df40fa806b09ca 0x43c1cc81310906 0x3434487130016)) (q (w 0xd34016400f869e 0x32e459d80390023 0x3e1a78b0b001e 0x4e00785e50071) (w 0x9bc11685231279 0x213c59d87f71936 0x2c2c00580110026 0x1a24007875b069e)))) (q (q (q (w 0x303449e400f801a 0x19ac3b9840704de 0x68c31584d70ed6 0x2c3ad8ad90ad2) (w 0x3c3a7800d0d12 0x3c459400d869e 0x4e008834f1616 0x16ac17f825310c9)) (q (w 0x5400e86c0802b 0x10d43b983710812 0x16ac65c819b0bc6 0x341a687250026) (w 0x1d3c389800b0022 0xd3c585800f121a 0x3e2938b82801b 0x462b180c31031))) (q (q (w 0x2252009c8030071 0xb8c5c4401b8862 0x1bbc22580c6803b 0x9602f825b0f62) (w 0x117a017c35d0081 0x1eea019c1730472 0x14343ba403584ce 0xee50d8710806f)) (q (w 0x1c42020c54d0e25 0xe2023c7150a8e 0x1f6c354404989e6 0x1dec2a28776809b) (w 0x1a62f0803e80ab 0x5da03ec2db047d 0x116c26b407180e2 0x197420589ef0107))))))) (q (q (q (q (q (q (w 0x17842be408581e6 0x26608a8ae68113 0xfa051c17118b9 0x24c0ba40a5821e) (w 0x2ae13b87348127 0xff2058c27b0e15 0xafa059c391082e 0x22d4200402b8056)) (q (w 0x186205bc3c70822 0x3cc26340b992f2 0x30e403892e8177 0x17b434b859b0455) (w 0x30a063c311062e 0xd6413e8cc113e6 0x224403588508187 0x10ec21881770fd2))) (q (q (w 0x22f43fe40cb8002 0x22c14a40d78e26 0x1cec5bc87368117 0x1c4206dc71b0e6a) (w 0x12040e640418082 0x1e4c45640dd83c6 0xae0158c6281bf 0x24f45c1827310c1)) (q (w 0x14341d082c51932 0x2124127828c81c3 0xf0207ac237127a 0x3d4103833b0de2) (w 0x206411b893d17b2 0x97207ac50d1042 0x3d421186fd076e 0x3de28685951032)))) (q (q (q (w 0x16f207cc21d0269 0x9a207dc59905da 0xaec38240fd88c6 0x187c34140ff805a) (w 0x416016889c8203 0x2a9a083c70d0021 0x1dfc008410b890e 0xe0c2438864821b)) (q (w 0x20c0bb41138702 0xc0a984d68107 0x1dfc20f400380f2 0xf4203cc4350b2a) (w 0x46621a85950efe 0xbb457d853b1421 0x1cc5c182730616 0xd6415d850d033a))) (q (q (w 0x3c38c411b805a 0xb415d800f833a 0x46e07f81710236 0x138c08fc0970071) (w 0x46e016811b0247 0x95c27e807d0b85 0x11cc21b86cd00fe 0x1a5c26380e508e2)) (q (w 0x14fc2f78345045e 0x3384425806304e2 0x334452088071576 0x1394390865d1056) (w 0x1c4c06485ab033a 0x16ac385871513ee 0x46c01680ff0072 0xb4091802d063e))))) (q (q (q (q (w 0x40c02d83ce80c7 0x10ac238849d0a7a 0x183a02dca7f070e 0x11e402d838509ce) (w 0x2904668871303fa 0x197418a8b0b09ca 0x1c6438a89f70e42 0x46c3858705033a)) (q (w 0x1ba202dc17100c6 0x16a031c6df16f2 0xb418f802d0576 0x2f4a02dc02d0246) (w 0xd644c488730462 0x10d4286851b00ba 0x218a02ec113021a 0x165c432807d983e))) (q (q (w 0x1d7c07284fb06c6 0x178c03fc4351132 0x218c0748c1e8193 0x3242458a930cfa) (w 0x192a064c0b5086a 0x13ec2408363094e 0x2264408875f039e 0xc640668435005a)) (q (w 0x1a2a07fc10d0ef6 0xc6407f848b0c3e 0x1fa07fc10d0ef6 0xd8a07fc0ff0e1a) (w 0x22643af84fb0406 0x40e18c8435005a 0x2ef4081848b0201 0x32407f87550632)))) (q (q (q (w 0x2d42f1810d00ba 0x1eda064c05b02e2 0xd6407b80c31982 0x3fe13e81f08187) (w 0x1784385808500e1 0x5c41ac80c301fe 0x32401f805b005a 0x5cc22d862a80e3)) (q (w 0x1c3c08484ad0006 0x1c5408387190d96 0x27dc01f80830e0a 0x178401680390e16) (w 0xb4064803f00e2 0x2d42c8400380b6 0x13346794071805a 0x14341f7865c810b))) (q (q (w 0x1c2c20389f70816 0xfd44038a728187 0x1a2a064c389072a 0x122c1c4811107e6) (w 0x146c44c84751312 0xfc21a810d0226 0x1ec07280f301d2 0x5dc2b9834f1616)) (q (w 0x1ee1a78b0b00f6 0x3a401f81490d05 0x146a080c0e501e6 0x1a421a811300fa) (w 0xb42b9807b0202 0xd3c2378b0a80d3 0x30c38584730712 0x67437a80e5063e)))))) (q (q (q (q (q (w 0x214385407b80d2 0xe203dc07b00d2 0xd3c58589330106 0x2d401f802d0186) (w 0x1a60b8806900f6 0x1ee0bb886f09ad 0x1f6087848305cd 0xbcc51c81b30595)) (q (w 0x674087831e8107 0x21603485730dea 0x248a061c5971369 0x2a02080c06b052a) (w 0x1c5c24783c719aa 0x40404185150a16 0x21417980c3069e 0x339c34b408380d2))) (q (q (w 0x1a41a781010106 0x3ac17980c30e0a 0x21405a808502e2 0x40e26386968203) (w 0x20e38281010106 0x1b342078b750cb9 0x129c49e87cf0e2a 0x4449816d080e)) (q (w 0x20c33d810308fa 0x2b401f81010e0a 0x21405a8069010a 0x5f2041c02d0bc2) (w 0x122c03e8949146a 0x43c0898131086a 0x1a40b88083007e 0xd3c45b4069810a)))) (q (q (q (w 0x2160f082548107 0x1a4041c0830019 0x2b60dc871e80d3 0x27c044c0070111) (w 0x22dc005410180d2 0x40c01681008207 0x47a034c34f00d2 0x1384006834f116e)) (q (w 0xabc060406980d2 0x79c03b82d905ae 0x33c06f403d807a 0x1de1c3838f0f26) (w 0x612034c02d00d1 0x1a45f840c18af6 0xf7443940cf86a2 0x37e0988957078e))) (q (q (w 0xeac2d885ab007e 0x40404180388203 0x138404b4083819e 0x6742d480a4812f) (w 0x1a404181b6814b 0x33e21b81ac8107 0x20c35d84dd0fa5 0x1a41a888670b56)) (q (w 0x41e08688028203 0x1a45f880390756 0x178c26d86668223 0x44436380391006) (w 0x1b0c35a821917e2 0x1a4006882d00d2 0x20b435a8bf11176 0x1a408083510fa6))))) (q (q (q (q (w 0x3603481b70106 0x10fa034c9950c7d 0x612041c7fb1076 0x2fa40c24101805a) (w 0x46e0f78b0a8223 0xd6208fc2410449 0x9043c541238482 0x25604a8b0a824f)) (q (w 0x7ca094c241109d 0x1e44585412b8482 0x4d61208a8e825b 0x2d0209cc24103d1) (w 0x90464d413b8482 0x50e4158b0a827f 0x7d20a2c96d1615 0x9040ff41498482))) (q (q (w 0x53612083608297 0x26a0a9c2731615 0x274585409b8482 0xde01b8b0a813b) (w 0x40a085c2410215 0x24c58541038482 0x1a60348b0a8127 0x2c2a0aac9cf1615)) (q (w 0x22c58540ff81fe 0x55e003857c8117 0x5662898a7b0b7d 0x11dc23e810f01dd) (w 0x5760f0818a82b7 0x7020afc2e31939 0x5960138163940e 0x1982017c02f0f75)))) (q (q (q (w 0x281c35a4167800a 0x2a640ac85c282d7 0x1be417682cc82b3 0x183a0b6ca991706) (w 0x14340b6848b070a 0x1c6c056800282eb 0x122c06740ad801a 0x5f657c82ba819f)) (q (w 0x60657c85ab1181 0x34055c0ab0e6d 0x2aea0c1caf90b56 0x1af415e41858f4e) (w 0x98c03e80951052 0x139447188f30b56 0x13425e818480fb 0x23cc4148335098e))) (q (q (w 0x1f407784e511c6 0x60c0be84f30532 0x1cd20c1ca070302 0x156a0c2c7370a8a) (w 0x1d9401a887f0042 0xb742d580630a8a 0x1a2010c31915ce 0xcd40108001019a)) (q (w 0x139457c807d01de 0x60c02a88e30302 0x5f40c284f30532 0x8f2010ca07001a) (w 0xd60058545140e 0x86010817d001a 0x10f2031c8071901 0x317c0b4844901b2))))))))) (q (q (q (q (q (q (q (q (w 0x89c01040698976 0x13c2010c5ab15f2 0x843fd80830566 0x366016804880fb) (w 0x122c2da80d10cf9 0x1ad4056810f0262 0x16c431980ef140e 0x3438d802101b2)) (q (w 0x3445f4804881a3 0x1e740ea867c8093 0x43c1cc848b0906 0x3bc006871b015a) (w 0x36602486330b62 0x5a61cc877d0261 0x4f40464095812a 0x42425384b10d32))) (q (q (w 0x36435a80950e3e 0x1c9c068872b0042 0x12431985b101de 0x25600681228093) (w 0x2052068c24d021d 0x3665d883110dae 0xdc404a80d10e3e 0x138408b85b101de)) (q (w 0x3438d802100fa 0x15da068c0490e4e 0x37c07741178756 0x45c05685770b62) (w 0x1240688be90042 0x9340a440ad8e4e 0x45e098810f070a 0x3bc08b88cb0e3d)))) (q (q (q (w 0x1ad42bb85b10c66 0x2fa43958533015a 0x1c6c392802101a2 0x1260248727001a) (w 0x4f43e78ba70549 0x62400f8bf70976 0x66462782ad0072 0x16c439284f30042)) (q (w 0x126006804902ae 0x4b2056ca070d85 0x12f451485e907b2 0x1162068c0650aea) (w 0x332c33f412d87b2 0x2ac08688008293 0x1384010802d001a 0xd0c59940ab80fa))) (q (q (w 0x20841808515068a 0x15140e88af505b6 0x165400680d103da 0x346010807d09c2) (w 0x60600688e30005 0x187c34482630555 0x15140268133062e 0x1240c080d103da)) (q (w 0x2ae055807d09c2 0x2ac2d8810d01dd 0x2ae03e84e10042 0x2ac0838a070c0d) (w 0x1f42708a07005a 0x71409640ab8042 0x2a404986791452 0x3462ca80cd0976))))) (q (q (q (q (w 0x12406880bb0d51 0x1cdc0c0810d01de 0x2ac50386c3001a 0x2ae010807d09c2) (w 0x2ac01ac0350111 0x48a055c02d001a 0x346055800d02e2 0x45c07785b10469)) (q (w 0x84016800d0246 0x2ac094807d09c2 0x1b0c06c86ba820f 0xbfc008410d8d6e) (w 0x129c23b84d2825b 0xf1433c80111112 0x2ff4261852f0a62 0x43409685770ee6))) (q (q (w 0x12400680d1020e 0x138426d8021005a 0x224055812900fa 0x1f601680ab0252) (w 0x3403e81850221 0x3403e80da8157 0x122c097814881a3 0x178c029807f011a)) (q (w 0x37c15a83d3001a 0x281c40086b700ff 0x1f401080ab01a2 0x10c422b40d1801a) (w 0x36e2cb84b5091a 0x200401c41078116 0x344099c007025b 0x3403e818517d2)))) (q (q (q (w 0xe403f880081a3 0x1f45f481850156 0xf4a03fc00d0042 0x1cbc15a8b1902ce) (w 0x200403f86b7022e 0x2fa401080ab0072 0x1cec0c287350e6e 0x4cc068800d00fa)) (q (w 0x1f45f4800d030a 0x1f45f480c080ff 0x2fa402a80388157 0x1f40d4405580fa) (w 0x7600e86888183 0x12403f8b8900a9 0x194061829481a3 0x30c0e887ba8187))) (q (q (w 0x238c00680d105b6 0x2ac02a80c10a8a 0x74010804900fe 0x1fc02a80c10a8a) (w 0xf1c446401d8092 0x55408d8851020e 0x2ec049863f009a 0x98c07780cd0002)) (q (w 0x124055802111c6 0x1a2a026c01d0182 0x1fc0268093829e 0x74056801d00aa) (w 0x1a3c37b877c803b 0xc13181310732 0xa026c00d0d8e 0x1fc010800d01be)))))) (q (q (q (q (q (w 0x16c407786010156 0x8406f4055803a 0x742d880ef0156 0x178c5138872815b) (w 0x2b435d8109094e 0x8402680550d82 0x1804055807f00fa 0x742d880ef140e)) (q (w 0xc1318092809b 0x3bc026877b0d86 0x743008a070b62 0x1fc03e800d0156) (w 0x4a403e8110803b 0x4a4060404d803a 0x7543be4055803a 0x4c41cc868f0d8e))) (q (q (w 0x7ea049c263022e 0xeb42208693011e 0x232c31581090a6a 0x308404987550abe) (w 0x1f401087770ed2 0x1fc130804d0252 0x1542d880ef003a 0x1fc02482610f76)) (q (w 0x53c3614055803a 0x8413181170d16 0x23e03e877b00fe 0x5427d859706c5) (w 0x178c21a80e70ebe 0x23c0c086c305fe 0x15411a85b101de 0x124010800d009a)))) (q (q (q (w 0x4a403f807d17d2 0x36c14a4015803a 0x341138034803b 0x55c2d8807d17d2) (w 0x3cc03d4015802a 0x58423b80ef03ee 0x1ad400183eb05aa 0x281c006871b002a)) (q (w 0x9243bc40218202 0xac415982b70b6a 0x124201ac7fb0106 0x1cc10081591526) (w 0x52c09d814d0a72 0x1e2024c50d0a02 0x16c4077804d82c2 0x40402484e50072))) (q (q (w 0x8601680150042 0x168403382db170d 0x50c28082cd03c2 0x156286811d09ca) (w 0xb400a88bb0041 0x3bc24586888043 0xa645a286b101d2 0xd42a981bf187e)) (q (w 0x5427083070a9a 0x19c503846080cf 0x19e00a8b3b023a 0x1a2424587a71531) (w 0x6fc01a806705c6 0xc1c51685530a9a 0x5400684e118ce 0x1b8433e40678042))))) (q (q (q (q (w 0x14e454980ef00aa 0xec417686f1117e 0xb342d08997170e 0x12427f81450712) (w 0x54286811d09ca 0x110c378888480ab 0xa4c0f081b50676 0xb6c40c86b11386)) (q (w 0x134077850d1042 0x474503846100e7 0x1ee00a806700aa 0x208416d824315e9) (w 0xbb444b407d8a1a 0x3b414986890716 0xb6c08e82d705a6 0x1ec2a8873500fa))) (q (q (w 0x154410804d01de 0x8430080670a1a 0x7b2010c015001a 0x13601081570b62) (w 0x2c026854d060d 0x15602a804d8042 0x19e1c086f1150d 0x2240818a071805)) (q (w 0x165440c806702da 0x84026850d00aa 0x54006811d005a 0x30f2026c1a90043) (w 0x3463380211712 0x1d940174055987e 0x13c30d402f9676 0x1ee13287ba809f)))) (q (q (q (w 0x249a027c2c7009d 0x13c16c80f1059e 0x1d8c334807b0c36 0xa64017854d0db6) (w 0x31c2017c2e105ba 0x9c02a802f140e 0x346338c3f002a 0x845f483ab187a)) (q (w 0xbe0808a2d1676 0x40c2a68a0718c1 0x34017800b0202 0x178c00d8364805f) (w 0xbc2708021002a 0x1c6a017c101145a 0x2fa400a800d1176 0xc0b5404f8042))) (q (q (w 0x16c40cd80ef02c2 0x54017800d009a 0x3fc0b14055809e 0x84006817d00aa) (w 0xbda02ac015005e 0x21f41038581071a 0x1ee1348b83132e 0x1ad403d82531525)) (q (w 0x66c07781610006 0x13c006804d0b62 0x5402a813f09ca 0x7c2026c02f0042) (w 0x69c07d865f199a 0x13c286800d189e 0x5402a813f09ca 0x1ee026802f0042))))))) (q (q (q (q (q (q (w 0xa0c20d816d00b1 0x9643518019034a 0x130c29889c715f6 0x136c026800b00f6) (w 0x540068055027e 0x13c017802117d2 0x1361fb849c8033 0x139414c815d02fd)) (q (w 0x58407786b701e6 0x15608d89b6809f 0x1fa45388a7f0f9d 0x3cc02783e90002) (w 0x84006871b0d6e 0x143402a816101de 0x132027c02f002a 0x27844eb804d8866))) (q (q (w 0x43f286cf016e 0x143427f816101de 0x8427288f307f6 0x16635a802f002a) (w 0x1ee272808502fd 0x1002026c04d1121 0x143449e898f04a2 0x18c40a0804c80fb)) (q (w 0x180402c807b0002 0x1540b080ef0032 0x23cc1fd850d09fe 0xbc272817f00fa) (w 0x25a2026c0150042 0x1cac34c80598962 0x8408a802f002a 0x2ec356407b801a)))) (q (q (q (w 0xb6c36c407f8d8e 0x20e5b48ae70ce6 0x1a44042c4b113f9 0x1ec03f815f0106) (w 0x1f4208804d022a 0x8400684e502fe 0xbc00a816101de 0x7240bf404d809e)) (q (w 0x29fc3e7807b839e 0x143402a800114e2 0xb3407d8b0880ab 0x8dc07c858b13ae) (w 0x764639407d8a1a 0x54022862f05ee 0x340de802f0042 0x113c5c382db0132))) (q (q (w 0x1bbc2cb844b091a 0x13403e84111122 0x340b08027009e 0x11601780150042) (w 0x17c22a81b102dd 0x265c04e860f0f62 0x136286848b02ea 0x33c02688810bd5)) (q (w 0x3540628a530916 0x8400a802f09ca 0x22a40068cb5105a 0x1d1c497404d8032) (w 0x13e4cb81530b02 0x13c23b879b0065 0x3fc03e80f301c2 0x13402e886d01de))))) (q (q (q (q (w 0x32d445489fd094e 0x340228ce3105a 0x18040178021002a 0x592019ca070032) (w 0x1160198015001a 0x153c0228a0718b9 0x6400680330016 0xce218849e8017)) (q (w 0x48c4e6813d1122 0x12c400086a70f9e 0x1ddc4fe84e5094e 0x40c09f87350e4a) (w 0x340058551121a 0xbc00a80190042 0x27ba00ac6b30017 0x1c1c359804717ba))) (q (q (w 0x281c016800b001a 0x2c02381ec8033 0x8405a8bc28043 0x203200cc00b0032) (w 0x103c57a82db0572 0x86032865d04da 0x67408780d701dd 0x1b32017c0190016)) (q (w 0x1e741ce8abd068e 0x11600880010626 0x3438380210016 0x2c00c802f0e2a) (w 0x1a5c53f87968043 0x10c42c6829306da 0xdaa023c3830b2e 0x22a026c00b001a)))) (q (q (q (w 0x1c6418c804d008e 0x34383802d0042 0x2c00c802f0e0a 0x2c04f800b014e) (w 0x1c4c0e387048033 0xd92010c00b0e22 0x2fc0978639016a 0x197401080350e32)) (q (w 0x343838019004e 0x10427087130e0a 0x9e00580a70016 0xfac0ce81bf001d) (w 0x1c1400687070032 0x19ea007c0270016 0x19c54c84071126 0xfac16a859501ea))) (q (q (w 0x13b42ac8941001e 0x2c0b0803f006e 0xbe0138019001a 0x27f425880550d2d) (w 0x1c1c00c802f0e32 0x2c00780270e0a 0x3e005809f001a 0x41200cc50f0e75)) (q (w 0x3c00587150a96 0x13940df813e804f 0x254007402f833a 0x3c09381ec806f) (w 0x1062a5831e807f 0x18f2023c98f0801 0x1d1c2088259131e 0x34383404d8a1a)))))) (q (q (q (q (q (w 0x2c05a404f8016 0x9e013803f1786 0x402280910d99 0x190a01fc00b006e) (w 0xfc1a3843b18be 0xc5401c8719014a 0x1c1c382871504c2 0x9c016800b001a)) (q (w 0x83a013c00f0252 0x2b9a01fc7111786 0x2e1c37882db018e 0x136c27080b90a1a) (w 0x6fc0ce8595006a 0x34383802d07d6 0x1c4c2a881790e0a 0x2d201ac00f0016))) (q (q (w 0x1c4c2a88161113a 0x1a5c09e8032808b 0x13425384b113c2 0x11401f802f13fa) (w 0x1c4c2a880350e32 0x34383870502f2 0xb400783eb0016 0x2c04f8027006e)) (q (w 0x1acc058805a801f 0x3c005800d0e0e 0x2c40018070804f 0x2c00687070d66) (w 0x42a013c027001e 0x281c013402f8a26 0x197400286428067 0x1c1458381791206)))) (q (q (q (w 0xcc130870b004e 0x1c540068707001e 0x16a42bb40058016 0x1bd40028040804f) (w 0x16019800b0e2a 0x1c2c3dd80d90e31 0x14007800b0e0a 0x1c54019804f04c2)) (q (w 0x16005809f0016 0x2c006805b00e1 0x2c01d4033801e 0x540278033001e) (w 0x3c0068002802b 0x3c005804f131a 0x1ec447c4003802a 0x14342308819046e))) (q (q (w 0x2c00186b2802b 0x281c001c00b013e 0x143427281348067 0x84002800b033a) (w 0x97c00140218066 0xce005800f0e16 0x2a1c1e780750011 0x222425d8c5f01ee)) (q (w 0x14007800d0b2a 0x26001813d0042 0x128432e81e5131d 0x27f4253898710da) (w 0x2f0c28680090e32 0x4f450381790072 0x140168003016a 0x1c1400687070042))))) (q (q (q (q (w 0xcc007870b013e 0x163c1af40038016 0x208463b82db1082 0x1a5c18b80af0022) (w 0x2c382800d0e0e 0x26002850d0042 0x25c00480850e31 0x1c1c002802d0072)) (q (w 0xcc04f8705001a 0xe00580030d2e 0xd34001400585f2 0x2e14f80028013) (w 0xa006c3310005 0x544001400f8bea 0xb60a380028043 0xa019c30f0005))) (q (q (w 0x278c0014035866e 0xee1aa8002806f 0xa01fc30d0005 0xa8c00140418606) (w 0x13600287e4808b 0xa027c9bb0005 0x1fe400140558fea 0x17637d800280b7)) (q (w 0xa02fc8250005 0x322c0014065908a 0x1d6593800280e3 0xa03ec4df0005) (w 0x8a4001407f8c12 0x21639180028107 0xa044c18d0005 0x814001408b85a2)))) (q (q (q (w 0x2462ef8002811f 0xa036c06d0005 0x1401e4003826e 0x25ec24a8840800b) (w 0x24e2e4873a807b 0xf63fd803d087d 0x2f5c601803500d1 0xda003c0070312)) (q (w 0x1a600b8bdd0242 0x25601c85c7051d 0xdc2b980490251 0x4e204bc4e500d2) (w 0x26601b81690fe2 0x27601b80c908e5 0xdc272804900d1 0x29e2b38036814b))) (q (q (w 0x125436680711575 0x29ac238809d01a6 0x1394017870b033a 0x16a40778ced006e) (w 0xbe00b8713014e 0xbc04c802701dd 0x1a401b80a50e2a 0x25c359801709ca)) (q (w 0x43c3fe80ee804f 0x1c4c2a880271266 0x1a401b8097033a 0x16ac1138036804f) (w 0x139409f4017802e 0x1a40138017006e 0xbe02186c6802f 0xf1425380750d2d)))))))) (q (q (q (q (q (q (w 0x1c6432c81090962 0x139409f870b0e2a 0x5c03480371266 0x18b43894027804e) (w 0x674013810f01de 0x5e01b8069002e 0x2f5a006c00d09e1 0x1e00b8007005a)) (q (w 0xdc41a8027812a 0x2400b81570b52 0x55c2d480268087 0x10c1ad80a30aae) (w 0x2a02013c037002e 0xaa021c02d0166 0xe1c02e84330046 0x704000818914fe))) (q (q (w 0x13944798c0317ae 0x7040138043078e 0x24034801717ae 0x171c00386c6804f) (w 0x40c1a94007804e 0x2400b8037000e 0x5e2588b28800f 0x9e01b8049027d)) (q (w 0xae59b88830d05 0x1cba003c03b000d 0x19fc35b870719b6 0x1a0c171870a80bb) (w 0x17602e803680d3 0x172038c7ab00d9 0x364036405d9806 0x25601b800700f2)))) (q (q (q (w 0x14414987f30169 0x1e43a84051803e 0x254341870b1072 0x181204bc037000e) (w 0x6444d080898112 0xfc0bd40998b2a 0x1d4456689f3063a 0x20e405e80850cca)) (q (w 0x1a0c3858247032a 0x25c07780eb0006 0x300c01b890d000e 0x24cc0bb409d80ba) (w 0x3bc07580a38b62 0x300c01b809d012e 0xb8c028409780ba 0x1c01c85ad09ee))) (q (q (w 0xe2028c037121a 0x27dc050409d8a56 0x98467c87130e32 0x28601b800700da) (w 0x9a412c82170169 0x1440508037000e 0x228403e881e80a3 0x20e4036407d907a)) (q (w 0x1746018007006e 0x1a407e870b0d06 0x1c02e8c0300a2 0x14ac1234051812e) (w 0x28c01b890d099a 0x25c02880ef01d6 0x14602e8c03006e 0x1a6601809500b9))))) (q (q (q (q (w 0x3a40b9812f00f9 0x1c03486830e16 0x13dc01c40699806 0xdc26680e900fb) (w 0x2542d68038812b 0x301c66d80b4812b 0x2560038037012a 0x1a404a874d0139)) (q (w 0x1446018037121a 0x256075800280d3 0x2f0c04a802b0e15 0xdc028806901d6) (w 0x52015c05d1806 0x1c01b8071000e 0x17435982e31806 0x462028c02b0cea))) (q (q (w 0xdc0178051000e 0x1e408640518056 0x1b2034c007006e 0x1c01b8acb1196) (w 0x1afc03486c701fa 0x300c00380510b5e 0x17435982e30d76 0x1182028c02b0cea)) (q (w 0xbc3618069823a 0x1acc02888031072 0x300c02e802b0cea 0x175c39d402b806e) (w 0xaa028c735005f 0x224c33f402b8076 0x4c404785b480bb 0x1cca038c02b000e)))) (q (q (q (w 0x16d203cc707113e 0x165440940418082 0x1c6003807109c2 0x6bc58485c51575) (w 0x26417b82010b3a 0x1c4003800d0056 0x167423b804a811f 0x28a43bc849305ee)) (q (w 0x165421f803d0fde 0xac04784e1001a 0x2702047c071000e 0x17c02e86e7080e) (w 0x2e1c07780cb036a 0x1c01580af0b2a 0x26e404282f680bb 0x1cc32e87d70072))) (q (q (w 0xca02fc595170e 0x20c5ba800b00fe 0x19744dc841905ee 0x1740ca805f0b62) (w 0x3bc00080af023e 0x2e1c01580370092 0xb5400a80070b2a 0x1c1f5807101d6)) (q (w 0x2702005c02b011e 0x1f2404c82f71122 0xac1f582d500aa 0x13840478071000e) (w 0x37a005cc030016 0x142019c02b000e 0x2ee412340499002 0x16c401b81291072)))))) (q (q (q (w 0x3bc2d8807d00a3 0x16a02ec0370252 0x1d4c2038b7513ba 0x1a5c32e8043078a) (w 0x1c640ad89a3108e 0x17433d87150e26 0x12401b80070002 0xac00581290066)) (q (w 0x13dc2514033806e 0x14601b85b100a2 0x122023c06b008d 0x2c01b87350aa2) (w 0x127c57489968093 0x160c2c3815b0096 0x9c12380bd007e 0x1c538816101de))) (q (q (w 0x12c27b82468097 0x10644c780428097 0x6544d1865d0d2e 0x16c4402867b02b6) (w 0x1064023405d81de 0x12c2a8866b02ee 0x14340b0819500ba 0x3ac0248081006e)) (q (w 0xdc019800b02c2 0x1e1c43940338056 0xe6c3b383c707fe 0x1a94568800f1526) (w 0x400384350b6e 0x8f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695883),(1,43432857034774),(2,2393606614691723385339488680198159),(3,115),(4,193),(5,139101107110040),(6,16980508853),(7,98415552807026),(8,139103724830834),(9,963857189864063006),(10,9335137995811426549790),(11,563012083009462301),(12,9298023769156436361263),(13,15168348274),(14,69823103741940614462292082),(15,1458299),(16,1269899),(17,14161666199),(18,72846303806754168591491186),(19,16175128802),(21,13825999000),(22,1286299),(23,9298023769156638040128),(25,1040437077643296800),(26,16980091037),(27,46),(28,8188248174),(29,159),(30,139103388786802),(31,1466523),(32,139101979697266),(33,1040445326933336209),(34,12013690994),(35,1017931727178547352),(38,10537361542),(39,14094516363),(40,76171181757471995069915168),(41,1040453024387145842),(42,15168086130),(44,72846303590529153164902429),(45,1017889391081570358),(49,1139542661013242010),(50,14765154418),(51,9335151512112833700045),(52,1139543207479533598),(54,131955824672880),(58,14765605021),(59,968390482010407065),(60,1035933475599663168),(61,1085494513588322438),(68,9335151500564471545970),(69,1204347),(70,120960708722802),(72,16980197533),(73,1135012667468898368),(77,86868868063262),(79,442401),(84,1139544860908740754),(90,14429339702),(91,72845418507113679588425759),(103,14429659283),(108,76468764457224294042558496),(110,8338919228693258748018),(119,1753174),(125,127555496779890),(129,7449468961),(132,62128581632032),(134,5132043903209493571299729561878558),(137,127008023060594),(142,139104395567159),(147,131956831281199),(148,16107036719),(149,126456253702191),(150,963875881561735232),(171,704545),(187,17594266599438),(189,1139522869333803122),(197,391843407506751510),(224,105563720646689),(248,76171219006802244861567090),(265,138546787508271),(266,9334998362782501650465),(273,1080990362594361391),(291,67078129041473),(305,127008023109785),(333,9298086840439994327101),(381,63472774989368082905169951),(388,1010189298412454462578980282397),(393,16980508885),(401,68727396507755),(406,126457662619766),(434,9298244507118010532047),(499,1134987379708313723),(532,1135012667468292127),(538,14430134386),(543,139103389237362),(588,1134993975435706398),(613,391843406298734606),(614,355810211233259542),(622,67078128787503),(624,1884387),(628,1139522868260053106),(634,65289410679054060817121415),(647,68727396458543),(653,8523364151436110266482),(661,138552290533454),(699,67078129066031),(703,76169927248248601179316246),(705,134705409581170),(706,134704335839346),(707,124808731189362),(708,126452226809958),(712,126458199490670),(714,16980549746),(719,118207768748146),(726,16912441398),(748,563017031416119388),(776,66498004475292510776819745),(782,15089887040847405711394),(792,711649014735487006),(808,391843406298734618),(847,1135020366264770638),(850,124259243802738),(872,1139529465061539954),(887,1085494518286557298),(937,4612194984014522097711),(943,118761685827698),(944,833213763510747167),(970,48383880863775),(987,1139543211037491314),(991,8892366588004559020166),(1021,139103388975218),(1024,117660630048832),(1025,117658348347422),(1031,7895737918543643328543),(1033,134155586953330),(1036,139103791939698),(1048,128107534303346),(1049,1134992875118403645),(1054,118207835979890),(1055,116560246309013),(1056,139102986403954),(1059,62128312811537),(1064,1040445877024571527),(1065,8375371309099063795786),(1073,14094540954),(1085,563012083009683516),(1087,35738154827808),(1125,508966136822898735),(1130,4612194960922563051549),(1158,13825335343),(1161,535978939030700055),(1168,648548036309671951),(1204,8892371025623823908896),(1223,1135039612819472587),(1227,134156593717464),(1259,1135039612819472588),(1264,1135039611477287116),(1275,131955220422710),(1326,932325396946477110),(1356,14564294809),(1381,1080950780377014302),(1402,35737886392352),(1421,124806650757288),(1437,15435948079),(1464,833228057832972320),(1466,1040445877024596103),(1487,932355633516232839),(1500,138554572234864),(1505,15436791927),(1507,134155922120857),(1515,105563720744993),(1535,138549069307934),(1537,105563720712225),(1544,1135039061318017102),(1585,7084261373319203307553),(1591,1135012669683376192),(1619,126456723071040),(1658,211686776753012753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2c39a809300f1 0x1c4c28787188093 0x3bc5e1804900a2 0xdc09384e1008e) (w 0x126019800b0056 0x138400d804706c9 0x2c01580070092 0x2401d8c030066)) (q (w 0xae2c487708017 0x44c21a88630a35 0x31bc0844033800e 0x3cc00140478e5e) (w 0xdc00286508007 0x98412580f3000e 0x2f1c25b8088800b 0x3400885951532))) (q (q (w 0x1cda006c00b000e 0x98c0964047808e 0x3439d85c9008e 0xdc39a85510016) (w 0x16540338a98808f 0x143400580070022 0xcc010807a8023 0x1c005859f019e)) (q (w 0x1cec2e4812d0043 0x1cd42a880470022 0x14c0464033806e 0x62023c02d000e) (w 0x6601b8735001a 0x200400c8011005d 0x1cd42a88033008e 0x3cc0c54019806e)))) (q (q (q (w 0x1fec409829301de 0x79c27080070b2a 0x154401780370e66 0xbe65380370e6a) (w 0x10fc368848f0f6d 0x1c02a800b023a 0x3cc41e80ee8067 0x64017404981ca)) (q (w 0xbe17d80368033 0xa6c34f887b0ea9 0x10d4036802f0e9e 0x4a4005800704c6) (w 0x15fa017c00d006e 0x2354353404b81e6 0x187418440518eee 0xc841928af505c2))) (q (q (w 0x1ac428840710fe 0x1da437486ad0996 0x400780510b92 0x7c5dc82610096) (w 0xe40068037000e 0x4a401780ef0b62 0x218c54c402f806e 0x160c2c3803f132e)) (q (w 0x91a01fc0070016 0x20cc02c404b8b62 0x12c2a882130d4e 0x840778011006e) (w 0xbc013803f003e 0x1bc00e86708043 0x2c00384cb00d6 0x19aa017c00d006e))))) (q (q (q (q (w 0x5dc035806f003a 0x1334295802f0b92 0x3401b800b000e 0xdc09485b10072) (w 0x3bc003802d0092 0x2782017c021008e 0x1c05b8a990dde 0x12a028c0110016)) (q (w 0xfc00f8051121a 0x11c077802f004e 0x13a2010c0370042 0xa4c00580410ec2) (w 0x3bc27080070ff6 0x138400385951026 0x13c1eb84c0805f 0x10d41f3804181ba))) (q (q (w 0x1c00d800b0b3e 0xa4c0f3880f0116 0x13842fd801f0056 0x12e010802f006e) (w 0x33c3528041001d 0x6c005859f086a 0x12c2c8800f800e 0xbc01b8b3b09c2)) (q (w 0x17643aa40418042 0x1dc2668c110a56 0x2344318593094e 0xdc00584351026) (w 0x12e00384e10036 0xac5dc81e70009 0x2f0c11180371676 0xb4024804b01de)))) (q (q (q (w 0x1c01b802f0082 0x20c44eb40058042 0x3c02688630f7e 0x167c24584350ebe) (w 0x1c270801b0016 0xcb4001852a801f 0x3c0778bc306ca 0x138400d80050066)) (q (w 0xe00380190042 0xdc035801d1241 0x1c2c0bb800b000e 0xdc00b8697099a) (w 0xf14429805a800b 0x1974000804316ea 0x1d4c423840713ee 0x5c34b800508b6))) (q (q (w 0x1c642d685330072 0x1c4c2a88715001a 0x1c05a80ef006e 0x12c41938968800b) (w 0x941448b1a801f 0x3ec01381f10362 0x6600580070a1a 0x1d200eccf5006d)) (q (w 0x1e542538407131e 0xe400e845b1226 0x3c34b80190cba 0xfc008801f0e32) (w 0x1c1c00280270a1a 0x3bc01b87130aa2 0x6ea002c007016a 0x4ac092802914ba)))))) (q (q (q (q (w 0x123c27a83930062 0x4031802300b6 0x364022883f0e16 0x1c643fd843f007a) (w 0x2c01b8697002e 0x138400d87130e0e 0x2102008c715000e 0x1c6200bc0350976)) (q (w 0x1c5400880170646 0x1c05a8bc30e26 0x123c28c88188023 0x2c003843f0f6e) (w 0xd9426e870a8033 0x6c00880190b5a 0x2d400284e11786 0xe00380370006))) (q (q (w 0x200c13188cb0d75 0x2ffc36385771596 0xdc00586c3001a 0x4a002c0030d6e) (w 0x2ffc01b809b008e 0x3c3488007002a 0x1c00280150d8e 0x13d2002c0030d6e)) (q (w 0x38c031848f16e2 0xf402280230c62 0x10fc0008313002e 0x1adc005810d0ff6) (w 0xdc00384e100aa 0x2ffc2bb40018d86 0x16bc01b86c30002 0x1a424c40018d7e)))) (q (q (q (w 0x1435f85af0002 0xdc001809b0d66 0x8542c280a88003 0x7c045802d0976) (w 0x40038bd70852 0xf3c0438b9e8007 0x15c0308c6302f6 0x12ec04880650c22)) (q (w 0x2f5c01681c1006a 0xe2002c0070002 0x16c401b81030006 0xe0008157013e) (w 0x16c400180050931 0x40818157013e 0x4803b006e 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h48 h91 h95 h97 h109 h112 h114 h117 h124 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z998 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3241 63)⟩,⟨Z330,Z1223,(R u48 Z2241 48),Z3926⟩,⟨Z556,(R (R Z1473 u31 31) u157 157),(R (R Z2642 u119 119) u123 123),Z4031⟩,⟨(R u95 Z762 95),(R u98 Z1735 98),Z2946,(R u95 Z762 95)⟩⟩,⟨⟨(R u65 Z127 65),Z1063,(R Z2061 u112 112),Z3489⟩,⟨Z382,Z1271,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3950⟩,⟨Z607,Z1512,(R Z2696 u114 114),Z4054⟩,⟨(R u48 Z793 48),(R Z1794 u97 97),(R u124 Z3004 124),(R u48 Z793 48)⟩⟩,⟨⟨(R u1 Z211 1),Z1129,(R u34 Z2128 34),Z3765⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),(R Z2381 u112 112),(R Z3976 u117 117)⟩,⟨(R u109 Z651 109),Z1542,(R (R Z2802 u114 114) u117 117),Z4091⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R u124 (R Z3121 u123 123) 124),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z288,Z1191,(R Z2195 u171 171),Z3903⟩,⟨(R Z509 u66 66),Z1399,(R (R (R Z2537 u97 97) u114 114) u117 117),(R Z4008 u117 117)⟩,⟨Z716,(R (R Z1629 u31 31) u160 160),(R Z2883 u184 184),Z4123⟩,⟨Z917,(R u98 Z1944 98),Z3220,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1008 82),(R u48 Z2019 48),(R u63 Z3266 63)⟩,⟨Z335,Z1227,Z2258,(R Z3935 u117 117)⟩,⟨(R Z563 u91 91),Z1479,Z2647,(R Z4036 u91 91)⟩,⟨Z777,Z1746,(R (R Z2959 u123 123) u125 125),Z777⟩⟩,⟨⟨Z139,Z1076,(R Z2089 u45 45),Z3498⟩,⟨Z391,(R Z1285 u91 91),(R u48 Z2341 48),Z3957⟩,⟨Z615,Z1528,(R Z2721 u181 181),Z4062⟩,⟨Z804,(R u34 Z1800 34),(R u63 Z3030 63),Z804⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1153 u31 31) u151 151),(R u98 Z2152 98),Z3800⟩,⟨(R u65 Z441 65),Z1350,(R u63 Z2399 63),Z3982⟩,⟨(R u109 Z657 109),Z1548,(R u63 Z2814 63),Z4101⟩,⟨(R u82 (R u65 Z859 65) 82),Z1882,(R u63 Z3126 63),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1199,Z2205,Z3912⟩,⟨Z518,Z1432,(R u34 (R u18 Z2557 18) 34),Z4015⟩,⟨Z720,(R u95 Z1634 95),Z2901,Z4151⟩,⟨Z941,Z1955,(R (R Z3224 u125 125) u128 128),Z941⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1012 82),Z2040,(R u63 Z3273 63)⟩,⟨Z344,Z1231,(R Z2271 u112 112),Z3940⟩,⟨Z594,Z1500,Z2680,(R Z4044 u91 91)⟩,⟨Z783,Z1778,(R (R Z2964 u123 123) u125 125),Z783⟩⟩,⟨⟨Z176,(R u82 Z1109 82),(R u109 Z2096 109),Z3613⟩,⟨Z400,(R u82 Z1316 82),(R u48 Z2345 48),Z3963⟩,⟨Z619,Z1533,Z2753,Z4068⟩,⟨Z814,(R u98 Z1827 98),(R u63 Z3037 63),Z814⟩⟩,⟨⟨(R u65 Z238 65),Z1161,(R u98 Z2160 98),Z3868⟩,⟨(R u65 Z449 65),(R (R Z1362 u31 31) u155 155),(R (R u48 Z2457 48) u176 176),Z3987⟩,⟨(R u109 Z664 109),(R u127 (R u95 Z1589 95) 127),(R u63 Z2821 63),Z4110⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,(R u63 Z3139 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z309,Z1211,(R (R Z2219 u111 111) u123 123),Z3917⟩,⟨Z529,(R u124 Z1438 124),Z2607,Z4019⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R (R Z2909 u119 119) u128 128),Z4157⟩,⟨(R Z964 u91 91),(R Z1982 u167 167),(R Z3229 u128 128),(R Z964 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1038,Z2047,Z3325⟩,⟨Z350,Z1248,(R u109 Z2320 109),Z3945⟩,⟨Z600,Z1504,(R u124 Z2690 124),(R Z4049 u91 91)⟩,⟨(R u48 Z787 48),Z1789,(R u124 Z2995 124),(R u48 Z787 48)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1119 82),Z2106,Z3641⟩,⟨Z404,(R u82 Z1325 82),(R u109 Z2364 109),Z3967⟩,⟨Z645,Z1538,Z2793,Z4076⟩,⟨(R Z826 u112 112),(R u98 Z1837 98),(R u124 Z3117 124),(R Z826 u112 112)⟩⟩,⟨⟨Z276,Z1182,Z2170,Z3899⟩,⟨Z486,(R (R Z1367 u31 31) u155 155),(R (R u48 Z2461 48) u176 176),Z3996⟩,⟨Z704,(R u95 (R Z1600 u91 91) 95),Z2859,Z4118⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R Z3198 u190 190),(R u82 Z906 82)⟩⟩,⟨⟨Z318,Z1216,(R u48 Z2224 48),Z3922⟩,⟨Z543,Z1447,(R Z2620 u179 179),Z4026⟩,⟨(R (R Z750 u31 31) u143 143),(R u34 Z1714 34),(R Z2933 u185 185),Z4162⟩,⟨Z970,Z1991,(R u63 Z3235 63),Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z999 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3242 63)⟩,⟨Z331,Z1224,(R u124 Z2252 124),Z3928⟩,⟨(R Z559 u91 91),(R u95 Z1474 95),(R Z2644 u123 123),Z4033⟩,⟨(R u95 Z764 95),(R u98 Z1736 98),Z2947,(R u95 Z764 95)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1071 u117 117),(R Z2062 u112 112),Z3491⟩,⟨Z383,Z1280,(R (R u109 Z2327 109) u125 125),Z3953⟩,⟨Z612,Z1513,Z2708,Z4059⟩,⟨(R u48 Z795 48),(R Z1795 u97 97),(R u124 Z3007 124),(R u48 Z795 48)⟩⟩,⟨⟨(R u65 Z221 65),Z1136,(R u98 Z2145 98),Z3793⟩,⟨(R u65 Z434 65),(R u82 Z1334 82),(R u63 (R u48 Z2388 48) 63),Z3977⟩,⟨Z652,Z1545,(R (R Z2804 u114 114) u117 117),(R Z4093 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,(R (R u124 (R Z3122 u123 123) 124) u128 128),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z289,Z1192,(R Z2196 u171 171),Z3904⟩,⟨(R Z510 u66 66),Z1400,(R (R Z2538 u97 97) u114 114),Z4010⟩,⟨Z717,(R (R Z1630 u31 31) u160 160),(R Z2884 u184 184),Z4141⟩,⟨Z922,(R u98 Z1948 98),Z3221,Z922⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1009 82),(R u48 Z2020 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z336,Z1228,(R u124 Z2259 124),Z3936⟩,⟨(R Z564 u91 91),(R u95 Z1484 95),(R Z2671 u60 60),(R Z4038 u91 91)⟩,⟨Z778,Z1763,(R (R Z2960 u123 123) u125 125),Z778⟩⟩,⟨⟨Z172,(R u18 Z1077 18),(R u109 Z2091 109),Z3521⟩,⟨Z395,Z1286,(R u48 Z2342 48),Z3958⟩,⟨Z616,Z1529,(R Z2722 u181 181),Z4064⟩,⟨Z805,(R u34 Z1811 34),(R u63 Z3031 63),Z805⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1154 u31 31) u151 151),(R u98 Z2154 98),Z3817⟩,⟨(R u65 Z443 65),Z1351,(R u63 Z2401 63),(R Z3983 u91 91)⟩,⟨(R u109 Z659 109),Z1551,(R u63 Z2815 63),Z4103⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1887 109),(R u63 Z3128 63),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z300,Z1200,Z2211,(R Z3913 u117 117)⟩,⟨Z519,(R u124 Z1433 124),(R u34 (R u18 Z2560 18) 34),Z4016⟩,⟨Z721,(R u95 Z1637 95),Z2904,(R Z4153 u117 117)⟩,⟨Z950,Z1958,(R (R Z3225 u125 125) u128 128),Z950⟩⟩⟩,⟨⟨⟨Z88,Z1021,Z2041,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z345,Z1235,(R u109 Z2307 109),Z3942⟩,⟨Z595,Z1501,(R u124 Z2681 124),(R (R Z4045 u91 91) u117 117)⟩,⟨(R u48 Z784 48),Z1779,Z2965,(R u48 Z784 48)⟩⟩,⟨⟨Z184,(R u82 Z1113 82),(R u109 Z2097 109),Z3632⟩,⟨Z401,(R u82 Z1319 82),(R u109 Z2361 109),(R Z3964 u91 91)⟩,⟨Z621,Z1534,Z2755,Z4073⟩,⟨Z815,(R u98 Z1828 98),(R u124 Z3111 124),Z815⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1163 95),(R u98 Z2161 98),Z3895⟩,⟨(R u65 Z450 65),(R (R Z1363 u31 31) u155 155),(R (R u48 Z2458 48) u176 176),Z3988⟩,⟨Z665,(R u127 (R u95 Z1594 95) 127),(R u63 Z2823 63),Z4111⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),Z3177,(R u82 Z901 82)⟩⟩,⟨⟨Z310,Z1212,(R (R Z2221 u111 111) u123 123),Z3918⟩,⟨Z531,(R u124 Z1439 124),Z2613,Z4020⟩,⟨(R (R Z747 u31 31) u143 143),(R u34 (R u1 Z1666 1) 34),(R (R Z2910 u119 119) u128 128),(R Z4158 u117 117)⟩,⟨(R Z965 u91 91),(R Z1983 u167 167),(R u63 Z3232 63),(R Z965 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1043,Z2053,Z3327⟩,⟨Z351,Z1260,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3946⟩,⟨Z601,Z1507,(R u124 Z2691 124),Z4050⟩,⟨Z789,Z1790,Z2997,Z789⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1120 82),(R u109 Z2109 109),Z3651⟩,⟨Z405,(R u82 Z1328 82),(R u109 Z2365 109),Z3969⟩,⟨Z646,Z1539,Z2794,Z4078⟩,⟨(R Z827 u112 112),(R u98 Z1838 98),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R Z827 u112 112)⟩⟩,⟨⟨Z281,Z1186,Z2180,Z3900⟩,⟨Z489,Z1394,Z2488,Z4005⟩,⟨Z705,Z1606,Z2863,(R Z4119 u117 117)⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),(R Z3199 u190 190),(R u82 Z907 82)⟩⟩,⟨⟨Z320,Z1217,(R u48 Z2228 48),(R Z3923 u91 91)⟩,⟨Z545,(R (R Z1469 u31 31) u157 157),Z2623,Z4028⟩,⟨(R u95 Z753 95),(R u34 Z1715 34),(R Z2934 u185 185),Z4164⟩,⟨(R u18 Z974 18),Z1997,(R u63 Z3237 63),(R u18 Z974 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3244 63)⟩,⟨Z332,Z1225,Z2253,Z3929⟩,⟨(R Z561 u91 91),(R u95 Z1475 95),(R (R Z2645 u119 119) u123 123),(R Z4034 u91 91)⟩,⟨(R u95 Z767 95),(R u98 Z1739 98),Z2948,(R u95 Z767 95)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1072 u117 117),(R Z2063 u112 112),Z3495⟩,⟨Z385,(R Z1282 u91 91),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3955⟩,⟨Z613,Z1514,Z2709,(R Z4060 u117 117)⟩,⟨(R u48 Z796 48),(R Z1796 u97 97),(R Z3016 u114 114),(R u48 Z796 48)⟩⟩,⟨⟨(R u65 Z225 65),Z1148,(R u98 Z2148 98),Z3794⟩,⟨(R u65 Z437 65),Z1337,(R u63 (R u48 Z2390 48) 63),Z3978⟩,⟨(R u109 Z653 109),Z1546,(R u63 Z2808 63),Z4095⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R (R u124 Z3123 124) u128 128),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z293,Z1196,Z2198,Z3906⟩,⟨Z512,Z1402,(R (R (R Z2539 u97 97) u114 114) u117 117),Z4011⟩,⟨Z718,(R (R Z1631 u31 31) u160 160),Z2897,(R Z4143 u117 117)⟩,⟨Z934,(R u98 Z1949 98),Z3222,Z934⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1010 82),Z2021,(R u63 Z3268 63)⟩,⟨Z341,Z1229,(R u124 Z2265 124),Z3937⟩,⟨Z565,(R u95 Z1485 95),(R u124 Z2678 124),(R Z4039 u91 91)⟩,⟨Z780,Z1770,(R (R Z2961 u123 123) u125 125),Z780⟩⟩,⟨⟨Z174,(R u82 Z1103 82),Z2093,Z3560⟩,⟨Z398,(R Z1287 u91 91),(R u48 Z2343 48),Z3960⟩,⟨Z617,Z1530,(R Z2724 u181 181),Z4065⟩,⟨Z808,(R u34 Z1813 34),(R u63 Z3035 63),Z808⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1155 u31 31) u151 151),(R u98 Z2157 98),Z3854⟩,⟨(R u65 Z446 65),Z1356,(R u63 Z2402 63),(R Z3984 u91 91)⟩,⟨(R u109 Z660 109),(R u127 (R u95 Z1583 95) 127),(R u63 Z2817 63),Z4108⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z1893 109),(R u63 Z3135 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z305,Z1202,(R (R Z2217 u111 111) u123 123),Z3914⟩,⟨Z522,(R u124 Z1436 124),Z2594,(R Z4017 u91 91)⟩,⟨Z722,(R u95 Z1640 95),(R (R Z2906 u119 119) u128 128),Z4154⟩,⟨Z953,Z1968,(R (R Z3226 u125 125) u128 128),Z953⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1023,Z2043,Z3317⟩,⟨Z346,Z1236,(R u109 Z2309 109),Z3943⟩,⟨Z597,Z1502,(R u124 Z2682 124),(R Z4046 u91 91)⟩,⟨Z785,Z1780,(R u124 Z2992 124),Z785⟩⟩,⟨⟨Z185,(R u82 Z1114 82),(R u109 Z2102 109),Z3633⟩,⟨Z402,(R u82 Z1322 82),(R u109 Z2362 109),Z3965⟩,⟨Z630,Z1535,Z2756,(R Z4074 u117 117)⟩,⟨Z817,(R u98 Z1829 98),(R u124 Z3112 124),Z817⟩⟩,⟨⟨Z244,(R u95 Z1172 95),(R u98 Z2163 98),Z3896⟩,⟨(R u65 Z452 65),(R (R Z1364 u31 31) u155 155),(R (R u48 Z2459 48) u176 176),Z3994⟩,⟨Z702,(R u127 (R u95 Z1595 95) 127),(R u63 Z2824 63),Z4113⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),Z3185,(R u82 Z902 82)⟩⟩,⟨⟨Z314,Z1214,(R (R Z2222 u111 111) u123 123),Z3919⟩,⟨Z539,(R u124 Z1440 124),(R Z2615 u179 179),Z4022⟩,⟨(R (R Z748 u31 31) u143 143),(R u34 (R u1 Z1668 1) 34),(R Z2911 u128 128),(R Z4159 u117 117)⟩,⟨(R Z967 u91 91),(R Z1984 u167 167),(R u63 Z3233 63),(R Z967 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1046,Z2056,Z3328⟩,⟨Z353,Z1267,(R (R u109 Z2324 109) u111 111),Z3947⟩,⟨Z605,Z1509,Z2692,Z4051⟩,⟨(R u48 Z790 48),Z1791,Z2998,(R u48 Z790 48)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1121 82),(R Z2114 u97 97),Z3706⟩,⟨Z406,(R u82 Z1329 82),Z2374,Z3970⟩,⟨(R u109 Z648 109),Z1540,Z2795,Z4079⟩,⟨(R Z828 u112 112),(R u98 Z1839 98),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R Z828 u112 112)⟩⟩,⟨⟨Z282,Z1189,(R Z2191 u171 171),(R Z3901 u91 91)⟩,⟨Z497,Z1395,Z2499,Z4006⟩,⟨Z711,Z1617,(R Z2880 u184 184),Z4120⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),(R Z3200 u190 190),(R u82 Z910 82)⟩⟩,⟨⟨Z328,Z1218,(R u48 Z2230 48),Z3924⟩,⟨Z547,(R (R Z1470 u31 31) u157 157),Z2630,(R Z4029 u117 117)⟩,⟨(R u95 Z756 95),(R u34 Z1716 34),(R Z2935 u185 185),Z4166⟩,⟨(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),(R u63 Z3238 63),(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1007 82),Z2011,(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨Z333,Z1226,(R u124 Z2257 124),Z3934⟩,⟨(R Z562 u91 91),(R u95 Z1476 95),(R (R Z2646 u119 119) u123 123),(R Z4035 u91 91)⟩,⟨(R Z772 u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2958,(R Z772 u111 111)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1074 u117 117),Z2064,Z3496⟩,⟨Z389,(R Z1283 u91 91),Z2329,(R Z3956 u117 117)⟩,⟨Z614,Z1516,Z2713,Z4061⟩,⟨(R u48 Z797 48),Z1799,(R u63 Z3029 63),(R u48 Z797 48)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1151 u31 31) u151 151),(R u98 Z2151 98),Z3799⟩,⟨(R u65 Z440 65),Z1349,(R u63 (R u48 Z2392 48) 63),Z3980⟩,⟨(R u109 Z654 109),Z1547,(R u63 Z2811 63),Z4097⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1880 109),(R u63 Z3125 63),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1197,Z2200,Z3907⟩,⟨Z517,(R Z1418 u60 60),(R u34 (R u18 Z2551 18) 34),Z4012⟩,⟨Z719,(R u95 Z1633 95),Z2898,Z4147⟩,⟨Z935,(R u98 Z1950 98),Z3223,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1011 82),(R u48 Z2031 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z342,Z1230,(R u124 Z2269 124),Z3939⟩,⟨Z593,(R Z1498 u125 125),Z2679,(R Z4042 u91 91)⟩,⟨(R u48 Z781 48),Z1777,(R Z2962 u123 123),(R u48 Z781 48)⟩⟩,⟨⟨Z175,(R u82 Z1107 82),Z2094,Z3582⟩,⟨Z399,(R u18 Z1290 18),(R u48 Z2344 48),Z3962⟩,⟨Z618,Z1532,(R Z2726 u181 181),Z4067⟩,⟨Z811,(R u98 Z1826 98),(R u63 Z3036 63),Z811⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1160 95),(R u98 Z2158 98),Z3866⟩,⟨(R u65 Z447 65),Z1361,(R (R u48 Z2456 48) u176 176),Z3986⟩,⟨(R u109 Z663 109),(R u127 (R u95 Z1588 95) 127),(R u63 Z2820 63),(R Z4109 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1901 u97 97) u117 117),(R u63 Z3137 63),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z308,Z1210,(R Z2218 u111 111),Z3915⟩,⟨Z524,Z1437,Z2603,Z4018⟩,⟨Z723,(R Z1658 u128 128),(R (R Z2907 u119 119) u128 128),Z4155⟩,⟨Z962,(R Z1979 u167 167),(R (R Z3227 u125 125) u128 128),Z962⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1027,Z2044,Z3318⟩,⟨Z347,Z1247,(R u109 Z2311 109),(R Z3944 u91 91)⟩,⟨Z599,Z1503,Z2683,(R Z4047 u91 91)⟩,⟨(R u48 Z786 48),Z1781,(R u124 Z2994 124),(R u48 Z786 48)⟩⟩,⟨⟨Z187,(R u82 Z1115 82),(R u109 Z2103 109),Z3639⟩,⟨Z403,(R u82 Z1323 82),(R u109 Z2363 109),Z3966⟩,⟨Z632,Z1536,Z2779,Z4075⟩,⟨Z820,(R u98 Z1836 98),(R u124 Z3113 124),Z820⟩⟩,⟨⟨Z275,(R Z1178 u119 119),Z2166,Z3897⟩,⟨Z455,(R (R Z1366 u31 31) u155 155),(R (R u48 Z2460 48) u176 176),Z3995⟩,⟨Z703,(R u127 (R u95 Z1599 95) 127),(R u63 Z2826 63),Z4116⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),Z3194,(R u82 Z903 82)⟩⟩,⟨⟨Z317,Z1215,Z2223,Z3921⟩,⟨Z542,(R Z1441 u91 91),(R Z2616 u179 179),Z4023⟩,⟨(R (R Z749 u31 31) u143 143),(R u34 (R u1 Z1669 1) 34),Z2912,(R Z4161 u117 117)⟩,⟨(R Z969 u91 91),Z1985,(R u63 Z3234 63),(R Z969 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1057,(R Z2059 u112 112),Z3488⟩,⟨Z380,Z1268,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3949⟩,⟨Z606,Z1510,(R u124 Z2693 124),Z4053⟩,⟨(R u48 Z792 48),Z1792,(R u124 Z3003 124),(R u48 Z792 48)⟩⟩,⟨⟨(R u1 Z206 1),Z1126,(R u34 Z2119 34),Z3756⟩,⟨(R u1 Z420 1),(R u82 Z1331 82),Z2375,Z3975⟩,⟨Z650,Z1541,Z2799,Z4081⟩,⟨(R Z829 u112 112),(R u98 Z1840 98),(R (R u124 (R Z3120 u123 123) 124) u128 128),(R Z829 u112 112)⟩⟩,⟨⟨Z287,Z1190,(R Z2193 u171 171),Z3902⟩,⟨Z498,Z1397,Z2512,(R Z4007 u117 117)⟩,⟨Z714,(R (R Z1628 u31 31) u160 160),(R Z2881 u184 184),Z4121⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1943 98),(R Z3201 u190 190),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨Z329,Z1222,(R u48 Z2236 48),Z3925⟩,⟨Z551,(R (R Z1471 u31 31) u157 157),(R (R Z2641 u119 119) u123 123),Z4030⟩,⟨(R u95 Z758 95),(R u34 (R Z1729 u2 2) 34),(R Z2938 u185 185),(R u95 Z758 95)⟩,⟨(R u82 Z997 82),(R Z2006 u111 111),(R u63 Z3239 63),(R u82 Z997 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
