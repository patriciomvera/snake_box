import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4094009387) (lf 121510733439131) (lf 123158187999296)) (node (lf 79724190736521) (lf 16443187381) (lf 62129454243881) (lf 79724190736521)) (node (lf 87421711769747) (lf 292766964886405152) (lf 66528306159669) (lf 87421711769747)) (node (lf 53328528744465) (lf 7584096337) (lf 3342691) (lf 53328528744465))) (node (node (lf 84122371432583) (lf 97318524510375) (lf 123709890863261) (lf 136354072559706)) (node (lf 10403111059) (lf 66524816023577) (lf 130307900334251) (lf 10403111059)) (node (lf 8043618172539877081226) (lf 1630279) (lf 974951) (lf 8043618172539877081226)) (node (lf 123705863905425) (lf 63228026216531) (lf 85772107743256) (lf 123705863905425))) (node (node (lf 13624254603) (lf 97318524493969) (lf 4722803383716721393744) (lf 1966192)) (node (lf 2080563219) (lf 67623924883483) (lf 925807) (lf 2080563219)) (node (lf 8117414157133615890572) (lf 1663051) (lf 8255135803) (lf 8117414157133615890572)) (node (lf 127005338427527) (lf 16443416787) (lf 126454307012636) (lf 127005338427527))) (node (node (lf 25840603766799) (lf 133603213615283) (lf 15705358563) (lf 25840603766799)) (node (lf 101715094462601) (lf 103916399665309) (lf 132506722107568) (lf 101715094462601)) (node (lf 18144022470673) (lf 15906513101) (lf 3187075) (lf 18144022470673)) (node (lf 8560118009301034123400) (lf 14430027926) (lf 119858445107246) (lf 8560118009301034123400)))) (node (node (node (lf 9799024774) (lf 12685025453) (lf 120960977617050) (lf 136352327729216)) (node (lf 7674638247921714299016) (lf 9002857885867424759956) (lf 136904835915977) (lf 7674638247921714299016)) (node (lf 120407060603027) (lf 576496490189815840) (lf 136905641074869) (lf 120407060603027)) (node (lf 123705863954589) (lf 123709085556881) (lf 85771570872336) (lf 123705863954589))) (node (node (lf 110511187435657) (lf 792729753094504590) (lf 995415378645057692) (lf 131956428636256)) (node (lf 14161240211) (lf 106115288604825) (lf 129758144315562) (lf 14161240211)) (node (lf 103914386186389) (lf 127007083520135) (lf 4722911483302723125304) (lf 103914386186389)) (node (lf 160532187676712) (lf 133605092925651) (lf 117657945423896) (lf 160532187676712))) (node (node (lf 11476885643) (lf 132504104607917) (lf 123709890896033) (lf 11476885643)) (node (lf 87421443301511) (lf 549471593488007194) (lf 7449960495) (lf 87421443301511)) (node (lf 423355959239458838) (lf 120410282221707) (lf 1056863) (lf 423355959239458838)) (node (lf 3288670247) (lf 16443416725) (lf 1277980) (lf 3288670247))) (node (node (lf 25840603750407) (lf 133053390684339) (lf 4353927054535982596166) (lf 25840603750407)) (node (lf 720660063086346376) (lf 864795044787683500) (lf 64329148424243) (lf 720660063086346376)) (node (lf 35736342749209) (lf 15906480269) (lf 3195173) (lf 35736342749209)) (node (lf 58827831894059) (lf 66526963769431) (lf 131953073193006) (lf 58827831894059)))) (node (node (node (lf 11208302727) (lf 15906349229) (lf 53332555817045) (lf 131955757547606)) (node (lf 1204243) (lf 64874944544790) (lf 136905372803241) (lf 1204243)) (node (lf 120407194820755) (lf 12953526433) (lf 8121147507) (lf 120407194820755)) (node (lf 123708011454623) (lf 132505178546321) (lf 105562780467216) (lf 123708011454623))) (node (node (lf 900812294652502150) (lf 62125695688721) (lf 6510338079) (lf 131956831289446)) (node (lf 99516339658901) (lf 864792845361676440) (lf 132507057873101) (lf 99516339658901)) (node (lf 121506572181645) (lf 126457260597382) (lf 136905574121656) (lf 121506572181645)) (node (lf 12081004712) (lf 133605361377491) (lf 131951596797976) (lf 12081004712))) (node (node (lf 86321394720907) (lf 132503030800529) (lf 123709823778976) (lf 86321394720907)) (node (lf 118208171532423) (lf 12550758555) (lf 1974385) (lf 118208171532423)) (node (lf 88521357615255) (lf 119860459298954) (lf 576527830432464990) (lf 88521357615255)) (node (lf 11342766217) (lf 4353854988144777773078) (lf 119857371365406) (lf 11342766217))) (node (node (lf 87420906365063) (lf 3825639475) (lf 128108608643271) (lf 87420906365063)) (node (lf 828750302635262088) (lf 1581215) (lf 134706483716275) (lf 828750302635262088)) (node (lf 53330676293663) (lf 5436399631) (lf 3309875) (lf 53330676293663)) (node (lf 129205167038635) (lf 66526963769369) (lf 123157785346106) (lf 129205167038635)))) (node (node (node (lf 11208417415) (lf 495422350444281894) (lf 123709890977949) (lf 123159932829786)) (node (lf 10134659219) (lf 4362543157) (lf 1117024664621220008) (lf 10134659219)) (node (lf 120409073868939) (lf 1679561) (lf 7986896999) (lf 120409073868939)) (node (lf 106113677893777) (lf 1080978823225868432) (lf 128652524994576) (lf 106113677893777))) (node (node (lf 5033287691) (lf 91882494582086001678942224) (lf 778327) (lf 131957099724906)) (node (lf 1237015) (lf 67624059232283) (lf 130307833036972) (lf 1237015)) (node (lf 8117288054694580748428) (lf 15638077641) (lf 8255332443) (lf 8117288054694580748428)) (node (lf 6912598055) (lf 981902380739747986) (lf 102265050841116) (lf 6912598055))) (node (node (lf 112710479126669) (lf 8855234388183685070992) (lf 63229100089443) (lf 112710479126669)) (node (lf 31338296188951) (lf 35738222026797) (lf 132506990739664) (lf 31338296188951)) (node (lf 10671579279) (lf 14832738507) (lf 8657969249) (lf 10671579279)) (node (lf 15637815465) (lf 14430126278) (lf 131951999451166) (lf 15637815465))) (node (node (lf 783705509597364358) (lf 12685058227) (lf 127558852591782) (lf 783705509597364358)) (node (lf 50031738724379) (lf 105565599940766) (lf 134156727894194) (lf 50031738724379)) (node (lf 35736342732817) (lf 495447641426542606) (lf 3293523) (lf 35736342732817)) (node (lf 837765199746654346) (lf 4501428942933745877018) (lf 136351925076026) (lf 837765199746654346))))) (node (node (node (node (lf 1138823) (lf 11879686315) (lf 120410684874907) (lf 126456722931776)) (node (lf 97316510998665) (lf 12685058197) (lf 136905372803303) (lf 97316510998665)) (node (lf 87421711769739) (lf 576496490458316848) (lf 136905641320661) (lf 87421711769739)) (node (lf 53330676293657) (lf 6510223377) (lf 3187075) (lf 53330676293657))) (node (node (lf 92919001325703) (lf 11879702699) (lf 1008927827197329612) (lf 1785946)) (node (lf 12013723795) (lf 106115288703129) (lf 130307900137643) (lf 12013723795)) (node (lf 88521223397525) (lf 6912925767) (lf 974935) (lf 88521223397525)) (node (lf 123708011454617) (lf 12470512451469814947858) (lf 86871619387416) (lf 123708011454617))) (node (node (lf 10403045515) (lf 132503030849705) (lf 4722803383716721393696) (lf 136355683172466)) (node (lf 2080563207) (lf 549472143847866410) (lf 7584210991) (lf 2080563207)) (node (lf 1302559) (lf 7181393995) (lf 1056891) (lf 1302559)) (node (lf 95668787273862) (lf 14295916693) (lf 128653330300956) (lf 95668787273862))) (node (node (lf 2080514063) (lf 133602810945683) (lf 16242229475) (lf 2080514063)) (node (lf 101715631349909) (lf 103916399599773) (lf 1085497268139327664) (lf 101715631349909)) (node (lf 35736342749213) (lf 14027432077) (lf 3293443) (lf 35736342749213)) (node (lf 1400875) (lf 118211594469526) (lf 123156980039726) (lf 1400875)))) (node (node (node (lf 1105927) (lf 11879686285) (lf 120960977551514) (lf 1572928)) (node (lf 7674638256168252850316) (lf 7986421799) (lf 136904835915945) (lf 7674638256168252850316)) (node (lf 102814874558603) (lf 12953559225) (lf 136355885498580) (lf 102814874558603)) (node (lf 88521357598865) (lf 132505178579089) (lf 86871082516496) (lf 88521357598865))) (node (node (lf 110512261177481) (lf 1450033) (lf 1008927826794610844) (lf 136354475212896)) (node (lf 14161436819) (lf 136902151184553) (lf 1062978719843958954) (lf 14161436819)) (node (lf 121506572230805) (lf 127008023044231) (lf 16712106216) (lf 121506572230805)) (node (lf 1417385) (lf 118211795902611) (lf 119856968712216) (lf 1417385))) (node (node (lf 13624369291) (lf 132503030833297) (lf 15101296848) (lf 13624369291)) (node (lf 118208171548823) (lf 12685107371) (lf 909415) (lf 118208171548823)) (node (lf 423355959239458830) (lf 129206375243915) (lf 1007735) (lf 423355959239458830)) (node (lf 3825541159) (lf 1098999269653364884) (lf 102265185058846) (lf 3825541159))) (node (node (lf 3154370575) (lf 133052988022930) (lf 4353927054535982596134) (lf 3154370575)) (node (lf 828750302635278484) (lf 851282596235411612) (lf 4501537042520553046066) (lf 828750302635278484)) (node (lf 53328528793625) (lf 8707854109071898132620) (lf 3309861) (lf 53328528793625)) (node (lf 10994736881380184383498) (lf 53332287348761) (lf 1425454) (lf 10994736881380184383498)))) (node (node (node (lf 13355786375) (lf 15906218125) (lf 53332555817037) (lf 133055269191766)) (node (lf 1812127763) (lf 64874944446486) (lf 132506789159081) (lf 1812127763)) (node (lf 120407194820747) (lf 12953460897) (lf 8121147495) (lf 120407194820747)) (node (lf 88521223381137) (lf 132506252353681) (lf 119856431841296) (lf 88521223381137))) (node (node (lf 1138699) (lf 35737416605713) (lf 6376087639) (lf 133056342933606)) (node (lf 117108525703317) (lf 1116998273120764072) (lf 132507057873069) (lf 117108525703317)) (node (lf 121508719730837) (lf 14027399367) (lf 16712007864) (lf 121508719730837)) (node (lf 1368103) (lf 120410953375891) (lf 136349643374616) (lf 1368103))) (node (node (lf 95118293049483) (lf 132504104607889) (lf 15101198496) (lf 95118293049483)) (node (lf 711652314142883974) (lf 846779546229620890) (lf 132507057856721) (lf 711652314142883974)) (node (lf 10805829787) (lf 128656552321162) (lf 8658034801) (lf 10805829787)) (node (lf 15637749927) (lf 4353854988144777674774) (lf 123155906297886) (lf 15637749927))) (node (node (lf 96216999387271) (lf 4094074931) (lf 127558852821190) (lf 96216999387271)) (node (lf 1269787) (lf 1532079) (lf 134706483585203) (lf 1269787)) (node (lf 18143888220177) (lf 7449698319) (lf 3350935) (lf 18143888220177)) (node (lf 129205167055019) (lf 1794139) (lf 126456320278586) (lf 129205167055019)))) (node (node (node (lf 13355901063) (lf 495422350444281870) (lf 121510733455517) (lf 126458467762266)) (node (lf 10403094675) (lf 4362543129) (lf 1925227) (lf 10403094675)) (node (lf 6862900449933387776138) (lf 1745097) (lf 7986896983) (lf 6862900449933387776138)) (node (lf 123705863938193) (lf 1080987069898653840) (lf 131951059927056) (lf 123705863938193))) (node (node (lf 2885902347) (lf 106114751783085) (lf 6376054815) (lf 136355146301546)) (node (lf 2080579607) (lf 32439015923739) (lf 131957301805228) (lf 2080579607)) (node (lf 8117414157133615939732) (lf 14027399305) (lf 8255332411) (lf 8117414157133615939732)) (node (lf 96218610196615) (lf 1089990970819895442) (lf 105563585773596) (lf 96218610196615))) (node (node (lf 918828891648401546) (lf 1466419) (lf 194620672491619) (lf 918828891648401546)) (node (lf 84122774184073) (lf 35738222026781) (lf 132506990739632) (lf 84122774184073)) (node (lf 720663361889681550) (lf 15906480331) (lf 8657969217) (lf 720663361889681550)) (node (lf 12416524425) (lf 118211594469526) (lf 136350046027806) (lf 12416524425))) (node (node (lf 783713206245908618) (lf 12148170901) (lf 127008761233574) (lf 783713206245908618)) (node (lf 32437673615371) (lf 1581121) (lf 134156727763122) (lf 32437673615371)) (node (lf 53328528777233) (lf 495447641023889422) (lf 3342675) (lf 53328528777233)) (node (lf 1053944579064430763) (lf 4501428942933745811482) (lf 1523770) (lf 1053944579064430763))))) (node (node (node (node (lf 1204359) (lf 12684992683) (lf 120960977617098) (lf 128655746220096)) (node (lf 6493974569610265067656) (lf 16443220149) (lf 132506789404873) (lf 6493974569610265067656)) (node (lf 120407194837147) (lf 576496490458316832) (lf 136905641320629) (lf 120407194837147)) (node (lf 53330676293649) (lf 7583965201) (lf 3219847) (lf 53330676293649))) (node (node (lf 110511187370119) (lf 11879702695) (lf 1008927827197329564) (lf 126458870415456)) (node (lf 14161207443) (lf 136902151184565) (lf 129758144512202) (lf 14161207443)) (node (lf 121506840682651) (lf 127008023060679) (lf 4722911483303528562744) (lf 121506840682651)) (node (lf 123708011454609) (lf 12470512453668838203410) (lf 102264782405656) (lf 123708011454609))) (node (node (lf 11476787339) (lf 132503030849681) (lf 4722803383716721328160) (lf 1982578)) (node (lf 5838725143) (lf 549472143847866394) (lf 7449960551) (lf 5838725143)) (node (lf 18144022454287) (lf 12175328519691929477130) (lf 1056887) (lf 18144022454287)) (node (lf 126455112851590) (lf 16443482325) (lf 131951865233436) (lf 126455112851590))) (node (node (lf 3154255887) (lf 133603213598867) (lf 16242262243) (lf 3154255887)) (node (lf 101715094446217) (lf 106115557138589) (lf 1990771) (lf 101715094446217)) (node (lf 53328528793629) (lf 15906611405) (lf 3326211) (lf 53328528793629)) (node (lf 32438747504683) (lf 53332287348821) (lf 126455514972206) (lf 32438747504683)))) (node (node (node (lf 2617434119) (lf 15906250925) (lf 120410617757850) (lf 126458199326806)) (node (lf 7674638256168252850312) (lf 7986421783) (lf 128108608430249) (lf 7674638256168252850312)) (node (lf 120407060603019) (lf 12953559201) (lf 134706416484532) (lf 120407060603019)) (node (lf 123705863954585) (lf 132506252353737) (lf 95667175669776) (lf 123705863954585))) (node (node (lf 110512261243017) (lf 35737416622097) (lf 6510338135) (lf 1835104)) (node (lf 7748434236364146507923) (lf 136902151184537) (lf 129207784521898) (lf 7748434236364146507923)) (node (lf 121508719763613) (lf 126458200129735) (lf 136905574121656) (lf 121508719763613)) (node (lf 1482921) (lf 133605361361107) (lf 123155503644696) (lf 1482921))) (node (node (lf 13624500363) (lf 106114751733905) (lf 123709823778976) (lf 13624500363)) (node (lf 118207768879239) (lf 12550824107) (lf 7449927727) (lf 118207768879239)) (node (lf 423355959239426062) (lf 129207314768011) (lf 1007727) (lf 423355959239426062)) (node (lf 11879653543) (lf 1761367) (lf 105563719991326) (lf 11879653543))) (node (node (lf 87420906365067) (lf 1089973376486105234) (lf 4353927054535982366758) (lf 87420906365067)) (node (lf 828746454143238280) (lf 1581243) (lf 4501537041969656250418) (lf 828746454143238280)) (node (lf 35736342749201) (lf 7449747531) (lf 3309867) (lf 35736342749201)) (node (lf 129204361732267) (lf 66526426882073) (lf 105565599039546) (lf 129204361732267)))) (node (node (node (lf 10134610055) (lf 1433647) (lf 123709890978005) (lf 136353804124246)) (node (lf 3422740499) (lf 64874541793302) (lf 1080992019110232232) (lf 3422740499)) (node (lf 120409073901723) (lf 869298094524989600) (lf 8121147479) (lf 120409073901723)) (node (lf 106113677893785) (lf 1080987069898653896) (lf 123154966773776) (lf 106113677893785))) (node (node (lf 1812062219) (lf 35737416572945) (lf 778331) (lf 136354877866086)) (node (lf 954862087250813074) (lf 1531963) (lf 130307900154029) (lf 954862087250813074)) (node (lf 121508719730829) (lf 15638012103) (lf 136905574121656) (lf 121508719730829)) (node (lf 3154452519) (lf 133605092909203) (lf 1245208) (lf 3154452519))) (node (node (lf 112710479093899) (lf 7084346957107568115856) (lf 123709823778976) (lf 112710479093899)) (node (lf 963857191810515078) (lf 1548349) (lf 132507057660081) (lf 963857191810515078)) (node (lf 10805829783) (lf 6241755211) (lf 8658034785) (lf 10805829783)) (node (lf 12416589993) (lf 4353854987594686316566) (lf 126454441230366) (lf 12416589993))) (node (node (lf 96217938911367) (lf 4094107701) (lf 127558852821158) (lf 96217938911367)) (node (lf 32437673631771) (lf 1532063) (lf 133605898215603) (lf 32437673631771)) (node (lf 35736342732825) (lf 495447641426575430) (lf 3178821) (lf 35736342732825)) (node (lf 129204361715851) (lf 50033349713947) (lf 128655343566906) (lf 129204361715851)))) (node (node (node (lf 13356032135) (lf 495422350444249102) (lf 121510733389981) (lf 128657491050586)) (node (lf 12013707411) (lf 8120705081) (lf 4501501009324950700074) (lf 12013707411)) (node (lf 8043618172539944263826) (lf 1745101) (lf 974963) (lf 8043618172539944263826)) (node (lf 123708011454621) (lf 1080987069898621072) (lf 136349106503696) (lf 123708011454621))) (node (node (lf 9597722763) (lf 132503030849709) (lf 778271) (lf 1917034)) (node (lf 47830836387863) (lf 67623924949035) (lf 7584211051) (lf 47830836387863)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 8255266907) (lf 8117414157133615939724)) (node (lf 127005338443943) (lf 5973385299) (lf 119857237147676) (lf 127005338443943))) (node (node (lf 918828892453732493) (lf 7718002739) (lf 194621209395299) (lf 918828892453732493)) (node (lf 101715094462613) (lf 106115557187757) (lf 1085497268139327664) (lf 101715094462613)) (node (lf 1318945) (lf 13758980237) (lf 8657838145) (lf 1318945)) (node (lf 15637881001) (lf 14430126230) (lf 1294366) (lf 15637881001))) (node (node (lf 783713206245908614) (lf 16443154611) (lf 1908841) (lf 783713206245908614)) (node (lf 50029859659787) (lf 35738221944865) (lf 133605831098546) (lf 50029859659787)) (node (lf 53330676293661) (lf 1712209) (lf 3318163) (lf 53330676293661)) (node (lf 1053937981860438154) (lf 4501428942383386017818) (lf 117660629778496) (lf 1053937981860438154))))) (node (node (node (node (lf 1204363) (lf 15906218155) (lf 990912328639266970) (lf 131954281152576)) (node (lf 7674566190327676371080) (lf 16443154581) (lf 132506789404841) (lf 7674566190327676371080)) (node (lf 102814874558611) (lf 576496490458251296) (lf 134706483601589) (lf 102814874558611)) (node (lf 88521357631633) (lf 132506252353741) (lf 83572547584016) (lf 88521357631633))) (node (node (lf 92919001391241) (lf 11745452199) (lf 1008927827197264028) (lf 128657893703776)) (node (lf 12013756563) (lf 136901614280857) (lf 129758144512170) (lf 12013756563)) (node (lf 86322065875085) (lf 118210990497927) (lf 4722911483303528431672) (lf 86322065875085)) (node (lf 7084274890716363292816) (lf 120410953392339) (lf 105563317338136) (lf 7084274890716363292816))) (node (node (lf 13624270987) (lf 106114751766673) (lf 4722803383716452892704) (lf 2031736)) (node (lf 118207768879251) (lf 549472143847800858) (lf 909419) (lf 118207768879251)) (node (lf 17044242358287) (lf 129207314784459) (lf 1056879) (lf 17044242358287)) (node (lf 126455515504774) (lf 14832803989) (lf 136349911810076) (lf 126455515504774))) (node (node (lf 2080497675) (lf 102266662445202) (lf 1892455) (lf 2080497675)) (node (lf 6789122479188201341064) (lf 106115557073053) (lf 67627817787443) (lf 6789122479188201341064)) (node (lf 18144022437905) (lf 14832738445) (lf 3178789) (lf 18144022437905)) (node (lf 32438747488267) (lf 53332287348809) (lf 128654538260526) (lf 32438747488267)))) (node (node (node (lf 10134560903) (lf 12684992653) (lf 1810525) (lf 128657222615126)) (node (lf 7674638256168252833928) (lf 64874944544806) (lf 136905372803273) (lf 7674638256168252833928)) (node (lf 120409073885339) (lf 12953526449) (lf 136355885252788) (lf 120409073885339)) (node (lf 123705863954577) (lf 123709085524113) (lf 102264245534736) (lf 123705863954577))) (node (node (lf 900812294115631238) (lf 62126769446959) (lf 794719) (lf 128658296356966)) (node (lf 86321931657363) (lf 136901614182553) (lf 1941613) (lf 86321931657363)) (node (lf 103914386137229) (lf 117661167575174) (lf 16712106168) (lf 103914386137229)) (node (lf 1482925) (lf 133604958691475) (lf 128653061865496) (lf 1482925))) (node (node (lf 7453250302387237781643) (lf 132504104607913) (lf 15101296800) (lf 7453250302387237781643)) (node (lf 118208171532435) (lf 12550824091) (lf 909359) (lf 118208171532435)) (node (lf 423355409148067854) (lf 128657491853515) (lf 974959) (lf 423355409148067854)) (node (lf 12416524455) (lf 4353854988144777773126) (lf 117658348077086) (lf 12416524455))) (node (node (lf 96216999387275) (lf 133053390676114) (lf 4353927053985891008550) (lf 96216999387275)) (node (lf 828750302635278472) (lf 1581231) (lf 134706483716307) (lf 828750302635278472)) (node (lf 53328528793617) (lf 5436432399) (lf 3211569) (lf 53328528793617)) (node (lf 102815948431499) (lf 66526963769417) (lf 119859250413626) (lf 102815948431499)))) (node (node (node (lf 13355835527) (lf 26941189349415) (lf 123709890977997) (lf 1753174)) (node (lf 3422773267) (lf 1515577) (lf 1117020816129196200) (lf 3422773267)) (node (lf 120409073868947) (lf 178126521466952) (lf 991351) (lf 120409073868947)) (node (lf 123705863938201) (lf 1008921229187940496) (lf 126453501706256) (lf 123705863938201))) (node (node (lf 2885804043) (lf 62126769446929) (lf 6376087583) (lf 1884262)) (node (lf 954862087519248530) (lf 67624059232307) (lf 132507057627309) (lf 954862087519248530)) (node (lf 6936696433977169445004) (lf 13490512009) (lf 8255332459) (lf 6936696433977169445004)) (node (lf 3154436103) (lf 133605361344659) (lf 86871887822876) (lf 3154436103))) (node (node (lf 95118293082253) (lf 8855301943827497320616) (lf 1859683) (lf 95118293082253)) (node (lf 1253401) (lf 35738222026805) (lf 132506789224625) (lf 1253401)) (node (lf 10671579287) (lf 14027432139) (lf 8658034753) (lf 10671579287)) (node (lf 11879653513) (lf 118211661586583) (lf 128653464518686) (lf 11879653513))) (node (node (lf 711647915559436422) (lf 12416622771) (lf 1044962122311188646) (lf 711647915559436422)) (node (lf 50029859676187) (lf 1433759) (lf 134156727894226) (lf 50029859676187)) (node (lf 53328528777241) (lf 495447641426575374) (lf 3162443) (lf 53328528777241)) (node (lf 129205167022219) (lf 4501428942933745877066) (lf 131953878499386) (lf 129205167022219)))) (node (node (node (lf 7305658333200028598407) (lf 495421800352890894) (lf 123709890928797) (lf 131956025983066)) (node (lf 14161191059) (lf 8120639513) (lf 130307900334283) (lf 14161191059)) (node (lf 8043618172539944263818) (lf 14228750536) (lf 7986798679) (lf 8043618172539944263818)) (node (lf 106113677861009) (lf 1728595) (lf 1179664) (lf 106113677861009))) (node (node (lf 10403029131) (lf 106114751783081) (lf 1843297) (lf 136355548954736)) (node (lf 5838675991) (lf 67623924949019) (lf 7584211047) (lf 5838675991)) (node (lf 8117414155484147122316) (lf 1044949476249747592) (lf 8255266875) (lf 8117414155484147122316)) (node (lf 127004935774343) (lf 14832804051) (lf 123155772080156) (lf 127004935774343))) (node (node (lf 1171471) (lf 11289920815357093109778) (lf 133606435250403) (lf 1171471)) (node (lf 101715631349911) (lf 106115557187741) (lf 132506990543024) (lf 101715631349911)) (node (lf 18144022470681) (lf 14832771277) (lf 3162371) (lf 18144022470681)) (node (lf 15637749897) (lf 118211594469526) (lf 105564793733166) (lf 15637749897))) (node (node (lf 1187857) (lf 12416622741) (lf 66528037642343) (lf 1187857)) (node (lf 50031738740763) (lf 35737953509409) (lf 2007157) (lf 50031738740763)) (node (lf 35736342700049) (lf 6510223433) (lf 3309923) (lf 35736342700049)) (node (lf 3288703019) (lf 121510733439179) (lf 119859653066816) (lf 3288703019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x177a324c3b107b1 0x16422efc231046e 0x16362ef858d045e 0xe04260842f06e9) (w 0x18c426185e48bbf 0x12fc26685e88bcb 0x18410d45e58bca 0x193611683088c97)) (q (w 0x522327c1b908dd 0x8dc184465181fe 0x195622f84728ca7 0x17ca150c2a10611) (w 0xa3a32bc61b01fe 0x74c24c4659853a 0x19760dc82188cb7 0xc2232fc4ef0949))) (q (q (w 0x3341f04661845e 0x14f429f85ee8cc7 0x199e07f814a8ccb 0x19a629185170c29) (w 0x19ae28b85210c69 0x1652336c1e90435 0x22337c17102da 0xa04287467184ca)) (q (w 0x19d619983e08ce7 0x19de0b580bb0299 0x114a33cc27704cd 0x434004467b871a) (w 0x42c004467d8212 0x472340c1070cff 0x2208ec11f000e 0xc5a088c1110226)))) (q (q (q (w 0x145c2ed411f8aea 0x15d60528408862f 0x12a2341c3b307b9 0x145c304468583e6) (w 0x1a2628b862a8d0f 0xfe2345c45f094d 0x150430e468d8742 0x1722332c6650bea)) (q (w 0x9ec05b468f85b6 0x1a4e20e81388d23 0x13821d5c3ab07b9 0x125a34ac1cd03a6) (w 0x1a5e26f84db0672 0x17cc2ea80f50b81 0x18e426485e88d33 0x130c25e85e68d37))) (q (q (w 0x132431345e78d36 0x84425445e38bc6 0x974162469b840a 0x1a761b084b8858b) (w 0x77434fc4e109b6 0x6ac0d782b28d43 0x1a8e0ea82548567 0xcfa352c1b90c35)) (q (w 0x97414a46a783ba 0x78c10f46a98372 0x159c2c1855e8d57 0x8722b3c1a90002) (w 0x157c00046ad8456 0xa742d9455f8ac2 0x10bc31645618536 0x1ac60dc821e8d5f))))) (q (q (q (q (w 0x1ace024804b0959 0x11602280470959 0xc2235ac1b90439 0xb6c18246b7853a) (w 0x97414746b98a92 0x1af614e85cc8d77 0x1afe08b83b30819 0x1022360c0bb0521)) (q (w 0x90404446c3822e 0x9062c185768113 0x7822bbc5490ca5 0x166a2c1c337066a) (w 0x85411785e9045a 0x194e14f86088bd3 0x102a362c3b10819 0x105c18f46c7882e))) (q (q (w 0x137c0ec84968d93 0x62422846cb89b2 0x1b3e1ac84088d9b 0x19d4368c3bf063d) (w 0x14cc140850c8da7 0x2a41ee46d58a56 0x1b2620a86c88daf 0x11aa36cc0650435)) (q (w 0x77424a46db8372 0x4da36ec52b0a5e 0x113a36fc05305ce 0xc7a370c3dd077e) (w 0xce418f46e3871a 0x1b9e22b84f88dcb 0x1ba6229835f089d 0xa52375c2310439)))) (q (q (q (w 0xac18f46ed8372 0x1bbe2ae860a8057 0x1096212831d084d 0x13da213c3b107b9) (w 0xeb420486f1878a 0x1bd620c84088de7 0x77629581dd0a5d 0x522367c6cf0819)) (q (w 0x1a3237bc43b017a 0xccc23c468d8a82 0x117c27b46f98672 0x1bde07a86f68df7) (w 0x1024202804b06a5 0x1bf62ab830486a7 0x112c227819b0731 0x12e237fc31d0636))) (q (q (w 0x93c26d470186ca 0x13041c083768e07 0x4c19b80308e0b 0x1c2624184e08e0f) (w 0x1b8a385c0ff07f5 0x3dc1fd46e3870e 0x1c02386c53d0686 0x1c0627084d9041a)) (q (w 0x522387c0630295 0xe9c1a8471181ea 0x5842d04713863e 0x76c01747158b0e) (w 0x1c6628985508e2f 0x1c6e031838306ed 0x6c238ec0630299 0x3140a4471f8966)))))) (q (q (q (q (q (w 0x1c8e24384748e43 0x39a1bfc37f088d 0x6fc39147258042 0x14aa391c1b10976) (w 0x115c234472789a6 0x99c00381f88e53 0x1cb619883d88e57 0x1cbe1ec801b07b9)) (q (w 0x14842a8472d8e5a 0xd841b2844a8e63 0xfe239ac31f0e67 0x73c299473781fe) (w 0xcba39cc48b08ea 0x11cc39dc475003a 0x11cc32d847a8e7b 0x1cfe241852a8cb7))) (q (q (w 0xfe23a0c3c10a55 0x2ec0a4474381e6 0x1d1e01080868e8b 0x13dc27e827d0a1d) (w 0x1d2e03183768e93 0xa423a6c5030db9 0x464206474f818a 0x14bc188844e8ea3)) (q (w 0x1d5619185de8ea7 0x11a2385c5410e15 0x1341a847578646 0x112a3acc4a7094a) (w 0xc7c3adc35906ae 0x1d7e24184d88ebb 0x1a423b0c29b0611 0x10c433b4691813a)))) (q (q (q (w 0x1d8e06383aa8cef 0x1bfa3b2c4370ca1 0x10b41e946ff883e 0x1c3e21e870e885b) (w 0x15423b3c4310291 0x158c00047698a46 0x62b280008ac7 0x6a22b2c5690351)) (q (w 0x16142b241a98ad6 0x15a62be85788acb 0x22b1c57d0ac5 0x145c32c40018ae6) (w 0x15ce21d87208ad7 0x1c2a2bcc42f0e09 0x5bc387457d886e 0x10ce219868c8b0b))) (q (q (w 0xfda32cc53d0aa1 0x2ac27c468d8686 0xd9426f47058772 0x10d429086588e17) (w 0xd0c1fe44c5898a 0x15c62b185708e43 0x13f2378c3bf0de1 0x19623b5c4f90782)) (q (w 0x83425c4659898e 0x99a3b6c4d909c2 0x140c39f476f84f2 0x1d2e1c2874a8ee3) (w 0x1542228c19b08a1 0x96c37347738a2e 0x1c0624187008dcf 0x10123bac0c50299))))) (q (q (q (q (w 0x112c1d8877786ae 0x13042a84779882e 0x1d5e22c87568ef7 0x12ea3bec0f907f1) (w 0x1e06256877f840e 0xc223c1c0b907c1 0x284004478582fe 0xdd23c3c3dd0e5e)) (q (w 0xf723c4c4c70686 0xe7c1fb478b8196 0x1e3e12581b08f1b 0xfdc190839f07b1) (w 0x2941dd45df8bbe 0xc943c8c3e107b2 0xc9424284728f27 0x1e5e19284728f2b))) (q (q (w 0x136a3ccc32507c1 0xf823cdc4df0672 0xea41ee479d8196 0x1e8622f87488f3f) (w 0x1e1a3d1c45f0949 0x12923c3c409069a 0x6c23d2c4b1068e 0xe41a247a785ca)) (q (w 0x21a01cc37906ea 0x640e1434586ba 0x1ea619283d886bb 0x7e23d5c1cd0385) (w 0x43436247ad840a 0x1ec61a6840a8f5f 0x9f413347b38232 0x11ec19a84748f6b)))) (q (q (q (w 0x1ee61c084468f6f 0x117c3d183590eb1 0x1ef619583e08f77 0xa423dfc327063d) (w 0x2bc05644e789ce 0x1f0e371844a8f83 0x12ea3e2c3410f19 0x1f1e25684a503e2)) (q (w 0x1f2618d83330f21 0x1db23c9c31b0f25 0xdda3e5c319090a 0x123c36a47cd8686) (w 0x106c18f47cf8636 0xd943bf47d1883a 0x1ef23bfc4a5095a 0x3441f047d381a2))) (q (q (w 0x1f5e1c084448fab 0xe601c8241023d 0x11d4239801d0385 0x1cfc1e086d4803b) (w 0x1ce400e42418906 0x1f6e1a3831e8fb3 0x7e23eec48f063d 0x129425684b50092)) (q (w 0x1e5e24487968fbf 0x1cfc3f0c3c50da9 0x1b4439647e38906 0x1f9e25884d88fcb) (w 0x10223f4c2ad0a65 0x73c0e147eb8212 0x11de1f084770032 0x1fb618d83390da9))))))) (q (q (q (q (q (q (w 0x1b523f7c1cf0561 0xa1428647f18906 0x9561018254850b 0x1c3a3a1c40f0e85) (w 0x6b428647f381fe 0x1f9a3fac6dd092a 0x117c3ec47e78dc6 0x1fe605c87668fef)) (q (w 0x13ea3fdc35f063d 0x2123fec50504c2 0x1c1427b47ff80ae 0x1e5e22f87968e0b) (w 0x112a400c15d0611 0x81c0fc48038672 0x201e284852e900b 0x8e611c85650add))) (q (q (w 0x102a2b2c3c1063d 0x140c27b456f8fa2 0x1db2405c3a91013 0xed41ee480d891e) (w 0x204624187f6901f 0x1382409c0a30cf1 0x121c381481583aa 0x20661ac86d0902f)) (q (w 0xd723f5c3b70fd5 0xd7623983e103a6 0x206e24582af0a65 0x14ca40ec10102b5) (w 0x2e4148481f8622 0x208e15585329043 0x22412c45f0cb5 0x86a413c019014a)))) (q (q (q (w 0x117c256482983c6 0x20b6035821a9057 0x20be210841f063d 0x2a420248318896) (w 0x6f423a48338816 0x20de25884de906b 0x21c04581d70e0d 0x4f404d81408e0f)) (q (w 0x1e8c22f87808137 0x98428284f88f03 0x4ec107805a84c3 0xd0c1fd48398272) (w 0x3dc21b814a9077 0x20fe0f4849c907b 0x14aa420c1b308f5 0x1fd436a47e18fc2))) (q (q (w 0xf6441383e08feb 0x211605180089087 0x103420583bf0ff5 0x13f43da84f68ff7) (w 0x21261d884fc908f 0xec427b827d09f9 0x80610085669097 0xec4425826709f9)) (q (w 0x15242b083048acf 0x213e0d98294909b 0x214606880cf0011 0x11cc23d81d30385) (w 0xb1c0f4862690a7 0x215619c8532858f 0x214a42bc6830011 0x20142524859864a))))) (q (q (q (q (w 0x1e6418f4805895a 0x2176178860a90b7 0xc7a3fdc3330ff5 0x8c42c7485f864a) (w 0x218e0dc846c90c3 0xb0a432c33507c1 0xd94255486783d2 0x1aba255c3470816)) (q (w 0x123c26c4869889e 0x129c1ad84ac90d7 0x194035858a90db 0x1ee62ac87b890df) (w 0x1642438c06b0299 0x21ce30085cd02de 0x129a363c3470d8d 0xcbc42948758966))) (q (q (w 0xeb417983510006 0x21d436e831f1016 0x19e40f884ad10da 0x77429782770362) (w 0x21de27c84f70156 0x17642ea87550ba5 0x19bc43948798b9e 0x1d3a43dc15d011e)) (q (w 0x8bc30886310a3e 0xa5c31686ef0612 0x1802308c87b0bd6 0x181c30185fd0eaa) (w 0xbb422588790c22 0x1c141ff82f505e6 0x13dc055867904b6 0x19022fec34109f2)))) (q (q (q (w 0x21ec0a646118ab6 0x17ac43785dd0d5e 0x2e406f8453011e 0xbcc17688650562) (w 0x17f419c833d05ea 0xc6c244833d0672 0x129c109820d10ee 0x19e40f88875095a)) (q (w 0x77429782770362 0x13e427b80ab0a56 0x1c1603585cc8bfb 0x19ce27c876b0ce5) (w 0x11ea43bc3830889 0x117c23a487988be 0x21f61df83b890f7 0x125a012c02501d1))) (q (q (w 0x1b8c270487f90ca 0x220e190837a9103 0x221622786e90851 0x221e18c831b0851) (w 0x115c24e4889889e 0xf7439780d2893b 0xe241c7831e9117 0x22360f688748713)) (q (w 0xd34447c10d0815 0xe6c18c839c9123 0xe7618e83968737 0x1a52449c6f10895) (w 0x124c23a84730666 0x225e01480e8912b 0x1b8c3e54899833e 0x1dac18f47cb8636)))))) (q (q (q (q (q (w 0x227624184da9137 0x1df23e6c4350f99 0xe84276477d8a82 0x22861c8831e913f) (w 0xcc2451c10f0811 0x22961dd8791000a 0x11d2453c45f0bf9 0xed400448a98916)) (q (w 0x22b61a680089157 0x1f62457c2f30039 0x112c35747d985e6 0x12c4242831e9163) (w 0x22d60e080089167 0x191a45bc489063d 0x18b245cc62d0aaa 0xfb42d246ef8dde))) (q (q (w 0xce424c43ed8bf2 0x13cc055826c9177 0xd0c31e426d84fa 0xf6419a872c917b) (w 0x230619d802e917f 0x6c23d3c2e70f4d 0xe4c43748c38492 0x13dc05187b4918b)) (q (w 0x1ed63b583a907ba 0x1d12463c4910d3d 0xcd4299474582be 0x6142e948c987b2) (w 0x113a337c66f0b16 0xd8425448cb8832 0x233e05880f0919b 0x113a336c4c90cd9)))) (q (q (q (w 0xc1a468c52f078a 0x21ca469c2db02fa 0x10d4386466f8cde 0x10de21b86668e1b) (w 0x1ee221dc43b0ee9 0x15643eb4667885e 0x1ee629f883e8eeb 0x1dea3ebc1ab118d)) (q (w 0x10f43a5477b8ab2 0x1f3626387cc8e97 0x1ee03d800300f9 0x1ee203ec42f0ee9) (w 0x10bc3bd47758992 0x196621a86588ef7 0x19823a5c4c10e95 0x5942e447b98ab6))) (q (q (w 0x143c27c483f8c5a 0xe2422648738ed6 0x195422f873a918f 0x235618c84b88e77) (w 0x18da46bc35706a1 0x235424b48d98646 0x23560bb85ba892f 0x236e23a87b70931)) (q (w 0x237631b847f0c8d 0x129c252804d03f1 0x23861c2859491bf 0xf62471c0a101a5) (w 0xf0428648e587fe 0x239e1e287f48a1b 0x1cba474c3b109ed 0x43c20548eb8762))))) (q (q (q (q (w 0x1d461a6875091db 0x162a477c0430011 0x125c34f48f18462 0xaac2458532892f) (w 0x12402686c48557 0x23d6248853291e7 0x132422c85210db5 0x1334264862e88b3)) (q (w 0x23de07a85bc8db7 0x7247cc14b086e 0x18410e48fb8906 0xb1629d82c491fb) (w 0x1cba47bc0ff11ed 0x2ec2d446d18da2 0x148423645a9818a 0x147414848ff8372))) (q (q (w 0xfc02d490184ba 0x1aea02dc1410276 0x3fc2db46bb8a3a 0x3dc2dc490381f2) (w 0x59c0b58594920b 0x242619a8648920f 0xdea485c3330c91 0x314149490d887a)) (q (w 0x86401b8200921f 0x3d43a24037843a 0x244642283dc8e8b 0x15ac23584ff0dcd) (w 0x5a4182446b8a4a 0x33400446e78536 0x34a48ac0c71227 0x245e0038003054e)))) (q (q (q (w 0x2466267806b0439 0x4ec09b80590845 0x2476030814c9237 0x181a48fc4830a65) (w 0x18ba2c6c5e90b1a 0x17a610e866d0372 0x95a336c1d504ad 0x95e045808703ae)) (q (w 0xde2490c0a307b9 0xfea491c3230996 0x83404549258a82 0xfbc1bf49278426) (w 0xfbe028813686ff 0x14b2494c2d50605 0x6f4454492b8906 0x24b61c984de9153))) (q (q (w 0x24be25883470951 0x114c227841f0711 0x24ce0ae84529263 0x24d627e876b0771) (w 0x106449bc19d089d 0x1414152852e9273 0x24f61c484529277 0x19422afc0c30abd)) (q (w 0x155c35b44318862 0x52415f85508d6f 0x234e2ae88d2927f 0x11524a0c2af11e9) (w 0x123c44044558726 0x25161c984529287 0xa524a3c365063d 0xb124a4c21f028e)))))))) (q (q (q (q (q (q (q (w 0x3042af494b81ea 0x116c28084ea8abf 0x114222dc57f0352 0x16a42e744eb8726) (w 0x173e156852e8a03 0x113a15bc2b70ad5 0x644227494d8346 0x24961a18924929f)) (q (w 0x2546101820d0951 0x137c27084b70fb9 0x1f761c588a0896f 0x9443c748a1896e) (w 0x184e28886128f1f 0x254e242839109c1 0x11424aac1a108a5 0x68422744518832))) (q (q (w 0x256614e830492af 0x256e28a851b0c85 0x25e04b857104bd 0x193a12fc4b50951) (w 0x13d42fe44b58646 0x148c3a744f389e6 0x844104889c8ae3 0x1d3e035843a8c9f)) (q (w 0x53212fc1f104bd 0x25762e685eb0e0a 0x166a4afc33d005d 0x19124b0c3830702) (w 0x11e24b1c6230a72 0x94427049658916 0x158432985a692cf 0x16a405f85a28ca7)))) (q (q (q (w 0x7c443a43cd879a 0x16a626686b483e3 0x1b6235ac29d0cc1 0xa742ce46d9845a) (w 0x25ae32c85d692d3 0x1a424b6c06b1079 0xcc41ef46918792 0x25be437843a87bf)) (q (w 0x15ca4b8c32310c5 0x145c2e3497381ea 0x25de02b813c92eb 0x6c2330c6610c81) (w 0x2cc09c497984fa 0x2c4073497b8836 0x25fe2a0862292fb 0x24624c0c28b1231))) (q (q (w 0xb6c2c449198372 0x1ad62ab86b49307 0x26160be81850b11 0x184e4ad86130c29) (w 0x185615385050a5d 0x256e311853d0c79 0x157414e83e90a51 0x261e1e380e88abb)) (q (w 0x171a25ac5230969 0x148c30b4989853a 0x148c290860c9317 0xa9c15781b08c1b) (w 0x227e12e889e931b 0x1a7a4c7c1030011 0x4e24c8c4db0422 0x1542107c2e9041e))))) (q (q (q (q (w 0x141429649938d0e 0x26560b285ba8a5b 0x7644cbc2030361 0x266e0b285b89333) (w 0x154229bc5370c79 0xfa4216499d8cd6 0xaa40d8442d8646 0x145c310499f8546)) (q (w 0x17e429f863a9343 0x175c29f85ca9347 0x236e0e188da934b 0x163a478c8f10bb1) (w 0x14fc2fd49a782de 0x15662ac86409353 0x18e241fc83f0bb9 0x17724d5c5f703d2))) (q (q (w 0x15424d6c5fb086e 0x145c32349af92b6 0x26ce03585ca9363 0x17ea430c8610bed) (w 0x20f42f7497f92fe 0x15042e8483d8b72 0x14ec32249b58b96 0x145c2fc49b78bf6)) (q (w 0x26ee0b784309373 0x26f60b8816b0b4d 0x26fe0b881830b45 0x27062d585410b49) (w 0x16824e1c5170c7d 0x16da4e2c16b02ca 0x27164e285a302ee 0x17e229ec53d1075)))) (q (q (q (w 0x1e8a41dc62101fe 0x191a4e3c82b040e 0x17221f8c5b507e2 0x6042d1496d92da) (w 0x5ac2c349c982de 0x164a4e4c9c90b16 0x187c2c986eb00ca 0x91c18a46eb899e)) (q (w 0x3cc3b349cb8332 0x273e29b8644939b 0x13a4e8c9a90c79 0x26b431149d386b2) (w 0x272e17389ca935b 0x27562fd80ff0c45 0x17e24ebc35f0845 0x163a4ecc5f30a26))) (q (q (w 0x524030859301fe 0x144c31949db829a 0x146432146338a22 0x17ec0f4863c8a33) (w 0x18cc28c863493bb 0x18ce0fb84ac8a33 0x93c31ac4870d3d 0x1e9c18a469f8356)) (q (w 0xbac18a49df832a 0x1c443b285bc93c3 0xb7c0ca831493c7 0x1df61cf877c93cb) (w 0x248a2c6c2150b19 0x10d43c449238872 0x243e291890e8f13 0x15721bfc42f06fd)))))) (q (q (q (q (q (w 0x132c25a442f8a2e 0x157629f8866896b 0x24c2433c31b1285 0x133c36c49438326) (w 0x24760b6891c8db3 0x227a4b8c4cb12e1 0x133c10d45398a72 0x279e21e8870913f)) (q (w 0xdfa22dc51108b5 0x10d429e437f8aaa 0x155628f89708a7b 0x17a229cc5230a71) (w 0x92c45045e98db6 0xe7618d839c9143 0x164a4b8c2070361 0x16624f4c58f0a82))) (q (q (w 0x7a60f489ab0462 0x16aa07cc0f90b91 0x27ae2e8859302ce 0x168a4f6c1670b11) (w 0x57c2e447158e2a 0x57c2e249ef8bba 0x57c4f649f18bb2 0xe1449149ed8e2a)) (q (w 0x163c2f9806513e7 0x1304265863093eb 0x125e24b869693ef 0x3c234bc4cb0c49) (w 0x1662460c4531182 0x27c42d849f980c2 0x27ee0af85be93e3 0x114a4fec3210f05)))) (q (q (q (w 0x1012444c8891216 0x8c432549ff8762 0x1b8637083888463 0x279a3d4c7a9063d) (w 0xe7c3964a018172 0x281626586369407 0x1c542db81730b15 0x19444f471593da)) (q (w 0x26f44df85cc913f 0x6060c08590937f 0x27b62f681830b49 0x169a503c3c509f5) (w 0x64c07341818302 0x26542e64a09815e 0x282e0c98136932b 0x28362f685410bfd))) (q (q (w 0x26540be81710b6d 0x181439085fe932b 0x283e0b88a0c8e43 0x28462fb85410c3d) (w 0x17ca509c27b027d 0x131c3174a158996 0x124c015833e942f 0x285e2658a168057)) (q (w 0x286605380a909f9 0x161a50dc06b0bb9 0x26d250ec1850306 0x1bc421149b5941e) (w 0x16ec0bd8590941f 0x1f0c3fa417b930a 0xe9c3df47f58d5e 0x138a3dfc72f07c2))))) (q (q (q (q (w 0x1ae42e444e38d5a 0x10f42ee46ad8bf6 0x15dc4c1858e887b 0xf5c20646b9860a) (w 0x26161a484049307 0x1ae250fc3c301d1 0x10d431146b98a92 0x1b0e1d986c2886b)) (q (w 0x10124c2c98506a5 0xd4a510c353069a 0x6423d47778eee 0x2402511c7bd0656) (w 0x1ddc4584a258176 0xf3428047778762 0x89400881c2879b 0x138423c833f0d2a))) (q (q (w 0x20643bf4011890a 0x1b72280c6f10e92 0x204c27d469591ce 0x239e1ee852f1163) (w 0x10f2513c197110d 0x28a6205815382a6 0x1a3c515c2f50bf5 0x5e42c34a2d887a)) (q (w 0xf740a88408945f 0xeb41a94a31887a 0x5fc2c44a33863a 0x15dc2cf4a3582ea) (w 0x1abc21e815d031e 0xbdc21e4577853a 0x28e6067880e946f 0xf82517ca2f0b41)))) (q (q (q (w 0x28ee21e832502aa 0x1ec251ec32707b5 0x10e430b47b18226 0x28fe2b083088873) (w 0x17aa520c85f0c91 0x5742a4859f0c9a 0x10f40c8860b031e 0x182c51b829b0d5e)) (q (w 0x10f40c681910b6a 0x7343eb45498d5e 0x11d647d848308ea 0x1526357854908a5) (w 0x1abc47dc18d089d 0xea43964a37887a 0x14ca522c7711487 0x1ce424185090562))) (q (q (w 0x253c3574a478e7e 0x20bc227494f887a 0x292e364844e9493 0x29362a486af071a) (w 0x293436483a71461 0x1abc320838d0dc6 0xf62526c4350a92 0x1e744264a4f8666)) (q (w 0xccc2cf8179145a 0x106436483890b92 0x152421e86af082a 0x191c2bb8869086a) (w 0x15de21e885d149a 0x1524364890b0fd9 0x291c18f484d8d5e 0x544203875b0732))))))) (q (q (q (q (q (q (w 0x28dc2a4872d07ba 0x2134227818f129e 0x113a3adc6af087a 0xe9c18f83571452) (w 0x11942a487ed0eb6 0x15dc21a884d0eee 0x28ca2bbc4390d5e 0x1b8c320475b8d92)) (q (w 0x1dde2a486af082a 0xe243bb8a350d71 0x10642b085b50a92 0x217421a86af082a) (w 0x213421c46b9887a 0x211a35cc6b9086a 0xc7a3bbc72d08be 0x1abc51d81530d8e))) (q (q (w 0x1ab20a9c3a70aee 0x10f4357815d0312 0x1ae4357844f0ac2 0x113a2bbc43d10ba) (w 0x10e435783b11462 0x1fd2356c4350d72 0x1fb45188153074e 0x10e43578549089e)) (q (w 0x1ae421a85770d5a 0x1e2a0a9c43d05ea 0x54a2bbc44f077e 0x19d436446ad946e) (w 0x10f435780cb0d5a 0x10d421c81530a92 0x3bc13f80b682a7 0x28d4517443581d2)))) (q (q (q (w 0x10f60a985508873 0x15262cf89dd113d 0x188a356c5530c81 0x188a29ec63d0a7a) (w 0xd641a740f981f2 0x131c2608638869f 0xc0634783008d5f 0xc0618086b70bf1)) (q (w 0xc0451a81790b41 0x17ca180c561045a 0x541f045618b52 0x3e429e46b9802e) (w 0x1fd60a989e28fdb 0x17bc2fa870d0b71 0x58c2c4484d8b96 0x18c2c9458982da))) (q (q (w 0x164e0a98651029a 0x1cda328c96b0ba1 0x145c32c485d82a6 0x227e290860290d3) (w 0xcc24a7c1530d19 0x1dcc315496b8d72 0x16b448385d28ee7 0x246431749c99392)) (q (w 0x5c430249e38bae 0x5c42ff4a298c4e 0x28a42eb4a2d8ba2 0x28be35b86469453) (w 0x16ec2d3815f0b99 0x16860b485a09463 0x110a4bac9750aa1 0x145c31d444382a6))))) (q (q (q (q (w 0x28de0b8807c946b 0x19ea3bec77d0e59 0x10a251dc82f0312 0x1eec22f83650de2) (w 0x188c07c8924948f 0x24960a9840f0c7a 0x124412a4a4d9476 0x1f9c36584a909be)) (q (w 0x11240c7873306b2 0x1cb41df88850852 0xbc417b8887148e 0x28ee5268a3b0fcf) (w 0x137c189822305f1 0x112439983590952 0x1cb41df88850852 0xad44438925148e))) (q (q (w 0x2ec3b244499476 0x29363f9859e924b 0x66c0ae86230bba 0x112451d882f0cf6) (w 0x28ee03680088893 0xd9425c86d1124e 0xc6c21144b989be 0x9e41f74a518632)) (q (w 0x13ec004815704ce 0xefc1e383c507ba 0x12e41af84230da2 0x55e51c8a51084a) (w 0x1cfa1f7c15310ed 0x5fc2ca44b98a0a 0x196243bca1d0b5a 0x28e43bb4a1d8d0e)))) (q (q (q (w 0x78c115865c8eef 0x167c116854894a7 0x131431b4549856a 0x12e44d88658898b) (w 0x55c128824b0362 0x18f42a48187098a 0x11243778623084a 0xad417b85eb0c16)) (q (w 0x137c529863682af 0xd7c1b287bb0952 0x1ddc1df88190846 0xbdc2f584cf02ae) (w 0xbc42248a51056a 0x1316263860482af 0x1eec22f8365141d 0x1dde29086248a93))) (q (q (w 0x1c2a1b7c36f0af9 0x1e341ee470b86be 0x194618b8650941f 0x275e380877113ad) (w 0x1b2a529c2ef0bd5 0x1cb2365c35f06ca 0x1b2c2118a55877e 0x29662a48a5114af)) (q (w 0x296e1ac89510e15 0xf7a52ec4cf14a5 0x1c2a1efc0050146 0xdbc4d64a5f84a6) (w 0x177431182b5088a 0x1bbc305817102a6 0x1774224862d081e 0x103c29e436f82ae)))))) (q (q (q (q (q (w 0xf7e1ef8678935b 0x29444d6854914ad 0x188c0ab85dd01fe 0xf7c2974a578892) (w 0xf7e1df83c509f6 0x297c2cf816f1499 0x26b42a483df0846 0x177407f836f14ae)) (q (w 0x29440ab862d0c46 0x217a0abc2b50892 0xdbe1ec841f0842 0x1e021efc77b0c71) (w 0x11260a987a10f8a 0x32c1f0896b02b5 0x108445b852a8f8b 0x13bc239485f883e))) (q (q (w 0x1ea445bc489064a 0x107c210885f105e 0x26b6290862e92d7 0xf74464881309f9) (w 0x2154277847694af 0x1ea42298489064a 0x10840ce882f10be 0x11c427b4477883e)) (q (w 0x5ac03e4a5f8a56 0x11de177847694c3 0xf14531ca5f07b1 0x1ae43a34a65877e) (w 0x103c52387ec8e8f 0x1964224863c8fdb 0x22dc42f44499362 0x108441787a90892)))) (q (q (q (w 0x25fc20787ed083e 0x19042ad8623056a 0x54c2ef47a982ae 0x152431e85df8686) (w 0x103c3d4885f8c5a 0x182c31182b512fe 0x17223d4c1570c82 0x188c20788870efa)) (q (w 0x22de0a987a90efb 0xad44bf87190c8d 0x18dc320855b0982 0x1e142da471982a6) (w 0x167c3ce8297046e 0x114c1c4833310aa 0x107c320855b0312 0x1ea445b882f0e32))) (q (q (w 0x293238cc1570c16 0x1fca3c2c15d0336 0x114c1c4859f02da 0x107c38c85dd0f0a) (w 0x1c663058623116e 0xfe42da80f30f89 0x103c222815d0306 0x1cdc2ee43f982a6)) (q (w 0x1cb41c0839f07f2 0x103c38c8a510c5a 0x156c31182b512fe 0x1ea40ab86410c16) (w 0x154c22443f982a6 0x107c21084770c8e 0xad44bf840f0fda 0xfe40ab86410c46))))) (q (q (q (q (w 0xad44bf840f10be 0x55e0ab86410c46 0x191a224c1530ef9 0x21742ee44778d5a) (w 0xf642a9c39f05e2 0x67441784530666 0xad44bf840f0892 0x11260ab83f90c46)) (q (w 0x112452885530e59 0xad44bf840f02ae 0x11120abc3f90c46 0x58c2d043f982a6) (w 0x154e290861a8893 0x114a2d0c3250021 0xe3c4aa46ad871e 0x198e19386628e33))) (q (q (w 0x1cde4e1807d0d11 0x174a3bec35f09b1 0x265430085bf02c6 0x211c05184fc8f0b) (w 0x54c0a447a987ba 0x1f1612289528293 0x1fb605780c701d1 0x223f9c859063d)) (q (w 0x604300485980de 0xd743db418190ee 0x1ab21aec45f064a 0x19e446746ad834a) (w 0x2ec0a4485d84ce 0x173405d895c90bf 0x155c305487782a6 0x21dc2d348b78c8e)))) (q (q (q (w 0x1c2c179822b147e 0x22dc0ab85fb05ea 0x1094442815d0852 0x16ec38685cc90ef) (w 0x1c2c1158a2f0c0a 0x57443b818d081e 0x21de2128429110a 0x17ac2f683010b1d)) (q (w 0xc0606982f705ea 0x174109820b09b5 0xb3c166807b009e 0xc043c5884d05e6) (w 0x28c238876d0726 0xf741ec872d108a 0xf1437886d109f6 0x103c43b831d077e))) (q (q (w 0x10941a7888702ae 0x190435a864680bb 0x84e4b685dc8417 0xb3e0a988b71325) (w 0x11242d181750b6d 0x1c342ee43019462 0xbd44ba84498c7a 0x54c357895b116e)) (q (w 0x55c207805d0bf6 0x1ad636587e480bb 0x55c4ec897f0879 0x291c35a89f7116e) (w 0x16d2386c88700ba 0x84c0ae818d0542 0x1904323860b045e 0x17ac35a88b702ba))))))))) (q (q (q (q (q (q (q (q (w 0xd941ac870d0d0a 0x1745238a550852 0x29544428887084a 0x1744438425148e) (w 0x17240b1860a80bb 0x17602e862282c7 0x1722150c1570bf5 0xbb415044498892)) (q (w 0x217a02ec05d0d6b 0x1a342fa470d82be 0x1a360a9895b0bde 0x188c0ae82f50425) (w 0x103c34682f30bd6 0x1cb41cf888502ae 0x221c52286e30e02 0x17ea346c05d084a))) (q (q (w 0x28ac10947e585e6 0x5740ab87e50bd6 0x29943a642138c46 0x21141098884908b) (w 0x109402e88870d1a 0x133c41685dc8427 0x8ac346c2230bd6 0x1f9c254870b03c6)) (q (w 0x10a41b2872d1032 0x221c1098a4714aa 0x6e42cb4425884a 0x1c1435886028fcf) (w 0x109432f86dc8e0b 0x295440c842906ca 0x1741098a470e5a 0x1f2c18f405d910e)))) (q (q (q (w 0x222a109c41f0842 0x6ac31a44259242 0x197e17985ee8c6b 0x1c6a40cc3bf140d) (w 0x275c2fc471b82a6 0x17d410986ef10d2 0x1962416c15700ba 0x162a422c6270d12)) (q (w 0xbcc416484d87de 0x52a42fc1570cbe 0xfbc2cf414b82a6 0x17e443485f487df) (w 0x2e40a98a0e90d3 0x10f451a834310e2 0xbd42f584cf0ca2 0x217c41682130dde))) (q (q (w 0x54c207895b00ba 0x188c02e821313ae 0x20b637788688ca3 0x133c10986ef0ee5) (w 0x15423b9c1530bd6 0x21c60a98171062e 0x133c3b982f51326 0x256c41686ef0bd6)) (q (w 0x217c32881570426 0x28b23b9c15300ba 0x1dcc2f7861905ea 0x55c328821313ae) (w 0x22dc2a8421380ba 0x285c4ad866b02a6 0x1b8c40646518426 0x26ba3b9c421105e))))) (q (q (q (q (w 0xfda406c153142e 0xd0c50183f782a6 0x256c40689ad105b 0x1dcc528840f0dde) (w 0x1184378805d0ca2 0x84e35a86230426 0x1542328c2ed0bdd 0x1abc207894f146a)) (q (w 0xdbc0a9839f116e 0x1634437882886df 0x22dc50e86048ee7 0x21c439b8550901b) (w 0x103c17a8845101a 0x17ec1b788b70d5e 0x55c02e895b0426 0xe0431c436f82a6))) (q (q (w 0x6f60de89648aa3 0x1cde27e872f0ce1 0xb4a3f2c1570fc9 0x222c003810703fa) (w 0x4da406c1b11036 0x37c06e80c70cfe 0xd9c40681ab0562 0x14cc1e284f10846)) (q (w 0xf6423882f514c6 0x17ec3fe83dd0e5e 0x55c02e896b0fca 0xd0c2a8467f86de) (w 0x15460a9837b06f2 0x11c40d8891707c1 0x7bc29581dd0a5e 0x1a0400482d305ea)))) (q (q (q (w 0x1d0e0a987428ffb 0x77429781af0561 0x3343a182d303fa 0x13bc3fe80030f7a) (w 0x19fc1cf83b509ea 0xdbc3f285fb12b6 0x21320fec15700ba 0x2e4047886f029a)) (q (w 0x76c21183dd06be 0x14cc1e284ef0cda 0x18b437789bf03ba 0x206c0a985eb081e) (w 0x55c2fd848b05ea 0xb840d8812d026a 0x25ac2fd81fd05c6 0xdbc0ab821300ba))) (q (q (w 0x177c2f841358fca 0x214a0edc5f50bee 0x174c1a1806b1106 0x54c2f586af0c4e) (w 0xb86455873683fb 0x7bc027805f0aa1 0xc8434082e10362 0xbd40fe88530e72)) (q (w 0x76c13083670d5e 0x108c511840f12d6 0x25ac3f281350de2 0x256c02e815706de) (w 0x4d63118213069e 0x84c176847710d1 0x7be311813502ae 0x17ac17889b30af1)))))) (q (q (q (q (q (w 0x17dc2f8834305de 0x19444b582ed0bea 0x1740ab813503de 0x8bc31c41358426) (w 0x1abc4ce41ef93c6 0x256c109813508ee 0x1e3452b41fd82a6 0xb860a9840f105e)) (q (w 0xd0c170840f03b5 0x18120edc4610bea 0xccc22941ef83de 0x10941ec819705c3) (w 0xd0c1fb839f09fa 0xbcc2f582f503de 0x55c0ed882f08c2 0x256c109813503fa))) (q (q (w 0x182a1a7c40f00ba 0xbb41a743678c22 0x1744ad821303b6 0xd3e09a81fd02ae) (w 0x7f40ab82f303b5 0x1744ad8213026a 0xbd441681ee86df 0x103c1b785eb12b6)) (q (w 0x1744ad81fd03b6 0x4d41a78a5102ae 0x55c0ed82ed0426 0x4d4109895b00ba) (w 0x55c32f81db83fa 0x16a403585d083df 0x17bc2ff822f05ea 0x1784176861b02ae)))) (q (q (q (w 0x76c2f7861f03de 0x4d60ab8213026a 0x1a120edc4571009 0x17720f7c36506b2) (w 0x7f6305862d146e 0x18dc2ee822d1231 0x17ac0cd859f0c16 0xbb417a835d0cf6)) (q (w 0x1f941508135105e 0xd74280421380ba 0xa74235434f88be 0x191c46e81b906bb) (w 0x17ac320860b0c6e 0xd3c33589f708ee 0xbb409a87e50426 0x4d452c82138542))) (q (q (w 0xbd40fe8640869f 0x84c1a782a1081e 0x1a8a0fec2a105da 0x219c299819b0966) (w 0x1b8c247867b10d6 0x66c3b982d28427 0x496267812d024a 0x81c08582e305a5)) (q (w 0x1dfc3ac83510976 0xccc29583d909de 0x108409284530672 0x20bc10982f50bd6) (w 0x4d415082f3083e 0x289c170412580ba 0x494279842507b2 0x7f4150882f05ea))))) (q (q (q (q (w 0xa84176805d026a 0x285439885f2824b 0x4d42a4815712fe 0x4b60a981250dde) (w 0xa5c13f88011235 0x14bc37784cf0e0a 0xb4412a81b10a0a 0xbd424881e30596)) (q (w 0x136412f84a90456 0xd641b2835f0e16 0x55e21181ef0bd6 0x1b720f7c1b90c61) (w 0x55c252872d09de 0xd641b281fd00ba 0x152452a8423025a 0x17609a812514a2))) (q (q (w 0x172092c5590c59 0x18c2c7405d8d6a 0x4d6035814a825b 0x55e1c7818f08a5) (w 0x279a0fec1530e39 0x5e42c542138176 0x229212ac5890b6e 0x97e02e872d14aa)) (q (w 0xa8628b851d0c85 0x18f2165c4c70c75 0xdb422242e1898e 0xce60a983fb02a6) (w 0xf3a0a6c1530299 0x54c223434f82a6 0x53e0a9814e86db 0x11021b7c15307f5)))) (q (q (q (w 0x54c1e9438f82a6 0xf4e0a983d4879f 0xff21e8c15307a1 0x54c1bb43d582a6) (w 0xde60a9837886ef 0xdea1bac15306e9 0x54c388437b82a6 0xfee0a9876887ef)) (q (w 0x23e201cc1530071 0x54c3a243fd82a6 0x11060a9893e8843 0x2472222c15312b9) (w 0x54c4ed444782a6 0x54e0a9872088d7 0x97a245c1d50361 0x14063f184f58d92))) (q (q (w 0x201a2a4c4911045 0x3d40a54551854a 0xd3a2dbc1610ab3 0x1942cf45d1873e) (w 0x12de12484b68bbf 0x14ac29985050915 0x219c435848f041a 0x1786191837a8917)) (q (w 0x1d4a2ffc39f07a5 0xf2a308c7c30a06 0x69c07185ff8bfe 0x9fc2ff40e38a8a) (w 0x38c0cb82b10bff 0x177406283230a8a 0x113c281852f03ba 0xac405f85fe81c7))))))) (q (q (q (q (q (q (w 0x1514071818d0b6a 0xc8c1c9852f03ba 0x184430b87710c6e 0xc6c52285030896) (w 0x38e32287c3089e 0x251a224c4490c45 0x17fe29584d90a06 0x151c2a287290de1)) (q (w 0x12a40f1868c8c23 0xd64385822b0892 0xc8c308831f0e66 0x38c4178617081e) (w 0x120c23e86370c8a 0x112632280e30bfe 0x112417b85550bd5 0x17fc23e84830c6e))) (q (q (w 0x122c30b80e30c8a 0x38c322805d0c8a 0x11f430886368893 0x18dc19185030a56) (w 0x1b8c52287710c2e 0x38c3228449071a 0x75410681b08893 0x122e1c6886710d6)) (q (w 0x122a2aac0b90299 0x123c29585330a0a 0x38c32284490d92 0xff61fe883c81c7) (w 0xc3446882850a5d 0xc4c26b8452850b 0x53449185d48893 0xdf43968617079a)))) (q (q (q (w 0x1f0c22583c110de 0x5740d181a50d92 0x14bc2998449062a 0xbbc2f582850f9e) (w 0xa1607184e505e2 0xc4418788671495 0xf3448f8284879b 0xe1c2698758850b)) (q (w 0x16f437b85aa879b 0x6440ce81a30bba 0x2412224c28502ba 0x1774245c1490eca) (w 0x134e0ae8191033a 0x112614284490bdd 0x112426980bd0b69 0x2f60d181910bba))) (q (q (w 0x97c3e144498c2e 0x14cc29784830782 0x11241ee83110f9e 0x97e07184e5050a) (w 0xeec1e083110a5d 0x38c2728285014a 0x120c40f425f84be 0x1cbc1ec87cf0662)) (q (w 0x2f430b80e309ca 0x1840a640bd84be 0x2f617680bc84bf 0xde2142c2290bd5) (w 0x26043dc44498642 0x27f41bc44d3845e 0x17fe17b85ea89af 0x17aa308c0510271))))) (q (q (q (q (w 0xc843c4463985e6 0x19462a283088c87 0x294a32fc2810561 0x5bc0a6467f80d6) (w 0x123c2b2468180c2 0xde22b2c5330a5e 0x72c100468580d6 0x86c049803b001a)) (q (w 0x9d40a6814b043a 0x1c22006c309060e 0x2272049c75f041a 0xb5c18141cb8966) (w 0x79c2b181a90532 0x86c0da81b703ca 0x130c21e41a9843a 0x6de267843c836b))) (q (q (w 0x53a0f2c99f0629 0x1ac0a741e781fe 0x9d6260843c8403 0x4e214cc0c5029d) (w 0x1262346c0510206 0x130c11846b5835a 0x1b7602f837a8463 0x102a37bc37d06e9)) (q (w 0x59c2d34705822a 0x1c761c283788e23 0xd42390c34307a9 0x6342ee473186b2) (w 0x1bbc05f80c50b6a 0xc8c229854507a6 0x112c27287e30c6e 0x38c30b86230742)))) (q (q (q (w 0x2fe37788b706ce 0x112c05f87cf0d91 0xd9c37780e309ca 0x1c9c3ac40bf916e) (w 0x1f8c36483c508c6 0xe1c45b80e309ca 0xd9c05f86e3071a 0x151c1bc47338dde)) (q (w 0x7f239bc0bf06fa 0x113c0ae8617018a 0x2fc1c9859f0e66 0x1fba3a1c6ef06ce) (w 0x1cfc48f84790a12 0xc8419186370906 0x2fc3718617116e 0x17aa3a2c6ef06ce))) (q (q (w 0x1cdc2efc2f70bbe 0x1d0c2ee818d0e8a 0x113c1b380bf0726 0x188a399c6ef0e66) (w 0x1d5c31b47378f12 0x151c2a2847d0906 0xd9c30b88b701c6 0x1d0e399863d0dde)) (q (w 0x22dc364874106a5 0x2fc371838d070e 0x1d0c39986ef06ce 0x18f405f837d0e6e) (w 0x1cf431b43538e66 0x11943a183530646 0x139405f838d0e66 0x1bbc45b836701c6)))))) (q (q (q (q (q (w 0xe4c2ef40bf8c2e 0x18c2ee83670dde 0xdf42a3834306ee 0xe9c31183930b3e) (w 0x38c27287cf0e5a 0x2fc37783670dc6 0x1d6431e4353916e 0xe9c1e0872706a6)) (q (w 0x13943e784630e5a 0xe1c45b80bf01c6 0xd4e37783670dc6 0x2e40fe81550bb9) (w 0x5741a9824107ba 0x22dc05f80e309ca 0x1bbc1b383930b3e 0x113c3f18a5482ab))) (q (q (w 0x2fc3e786e302aa 0x22dc37780e309ca 0x1404225415586ce 0x139405f87cf02aa) (w 0x1bbc1b388b701c6 0x55615381b0817f 0x15c21a9c4911029 0xd4c299436784ba)) (q (w 0x1406153853486a7 0xdda29ac19b089d 0xbdc03c45df80c6 0x1c1a8407982b6) (w 0x1c9e05f843c8ddf 0x1582399c0610295 0x122c2f745618bd2 0xd5c3ac448b8fea)))) (q (q (q (w 0x14ec21e45e9894a 0x1d060b487608e6f 0x11ce39e833308e5 0x1cf6357845f13ed) (w 0x1d0e03980210119 0x3a23a2c67b1491 0x23c0468127002a 0x131c38d47538042)) (q (w 0xe2c047471b8686 0x2bc09c475780b2 0x183e291860e8ebf 0x1514184828b0431) (w 0xa34328428b8a9e 0x19464c08650851b 0x14ca152c2a50a59 0x1d0232fc52b0cbe))) (q (q (w 0x2ac1354741845e 0x1d160cb874484d7 0x10f237ec29d0df9 0xbb405f47618992) (w 0x100405483b88ed3 0x133432e40a9877e 0x117c199889a8cbb 0x7a443047738caa)) (q (w 0x1c9a0f4c21d043e 0xd8c09c421d85f6 0x1c9e1c686c886c7 0x114a3c6c2f1017d) (w 0x27f41bd47b986fa 0x1fbe0b4814c8fcb 0x1fd62fc829d0bd9 0x10f23fec9bd0c01))))) (q (q (q (q (w 0xef41d248018a3a 0xd121d2c3cf07a6 0x2842ba434586ae 0x15d62078a60877b) (w 0x225a403c3e90ccd 0x1bfc1ca480d8326 0x10be23e842e872b 0x17aa37fc0610019)) (q (w 0x123419f481593ce 0x207e14d86c0891b 0x23fa083c107026d 0x150c326447f88fe) (w 0x15e62bc862c8c9b 0x16b42e981690ff9 0x20bc29a47fd937e 0x208e1ab88cc8a6b))) (q (q (w 0x182a1e0c3c10775 0x14ba414c641045e 0x238431443c18782 0x15642ee482d92c2) (w 0x186241ec5fb0b92 0x66c49e48458a82 0x66c18d85348337 0x14d63b888a08337)) (q (w 0x1cba426c0b907ed 0x256242fc31f074e 0x14fc30248698a86 0xaa418a48718bda) (w 0x5842c84877849a 0x95612a85bb0b9a 0x18b2441c2ed13a1 0x225e305888782e2)))) (q (q (q (w 0x21da05ec0bd017d 0x133c3424877833e 0x1a360c3868c8d0b 0x193238ec4c10e39) (w 0xc6c3a6464d82da 0x226e26686b08e9b 0x1d4a365c3190d95 0x148437647538326)) (q (w 0x156e2ad8740914b 0xe52015c31b0055 0x151c19c43958636 0xd762ab835c8673) (w 0xc1e17d80bf060d 0xe52015c3910055 0x14841ae4395863a 0x1c642c4860a86bb))) (q (q (w 0x113c46586c90602 0xbd42ee889702ba 0x155e4ad888313a2 0x21241f1832b08c1) (w 0x52430b80b90762 0x3cc2ab89cf0ae6 0x274408c81170012 0x68449e474192b6)) (q (w 0x3142ab89e69157 0x155e4e882f30bd6 0x227438485350d39 0x10241e28a408a6b) (w 0x212423087410d9e 0x185c4ad83b109f6 0x17722abc9cf0aae 0x27442ab869d85ea)))))))) (q (q (q (q (q (q (q (w 0x1d0617988148aaf 0x22091c12301d9 0x13bc1ec48158d72 0x233605c814e916f) (w 0x147e28f88d908d1 0x297a46ec9ed0be1 0x27ec2d648e18a06 0x12ec3ac45ad938a)) (q (w 0x137c4cc84d88eb3 0x23e643684b10bd2 0x14f22d5c0bb0b55 0x50229ec5dd13aa) (w 0x476090811d007e 0xba107c20f0275 0x23fe07680eb033e 0x18d60e181cd0c69))) (q (q (w 0x165a390c0ff0e41 0x99427e49058a42 0x10c0904265876a 0x1400380768243) (w 0x22f645e862280ef 0x25a2bcc6410af2 0x148431b409784e2 0x245e048884684e3)) (q (w 0x17ca35ec6bd0bb5 0x64c4bb49198a42 0x16a42ea491b81e6 0x24860638a08923b) (w 0x176249fc06b0ba5 0x31c056494780d6 0x1a3e34785fa815b 0x4fa4a7c1b90c6d)))) (q (q (q (w 0x4ea09fc03d0242 0x25c4256411d823a 0x1eb42544955894a 0x21ac0ea871e8f5b) (w 0x123c39388670a66 0xdd2433c9d112fe 0xdf4485861711b2 0x254434584d90682)) (q (w 0x7540d88997041a 0x25fc24789b70a9a 0xbdc2ee44d993a2 0x19603280630bd6) (w 0x6c21f7c54307dd 0xc6c450839112ce 0x1c7c3cd4391891e 0x60429984d9055e))) (q (q (w 0x18b44e8848f07de 0x27241f744d98722 0xe4426c82f10fd2 0x123c20788670c5a) (w 0x1366282852a87df 0xfbe4db848f07de 0x140c21583650ef9 0x26dc29586c90fa2)) (q (w 0x296c0d8471f92fe 0x26dc2818505063e 0x1df638f849113a2 0x23cc28fc51f0c2d) (w 0x24bc22b822303f2 0x15343858a5b0f4a 0x1c7c241863708fa 0xfbc4bf89b713a2))))) (q (q (q (q (w 0x204c1ee851e83f3 0xeb440484fb08ae 0x153429781f9063e 0x1c7c241863708fa) (w 0xfbc4db877d12fe 0x88e213861683f3 0x16fc30081790b29 0xe7c48b417982f6)) (q (w 0x13942a583d3074a 0x15342b48729136e 0x1174234417b8a96 0x13942a6817b0afe) (w 0x25fc1f989a9136e 0xbdc43185ea82f7 0x18da1d2c54b0a9a 0x152c06288d902f6))) (q (q (w 0x23641d285dd0c2e 0x122448486370c2e 0x5ee4bf89b708fa 0x115c22f84690c6d) (w 0xe964e8854b0a9a 0xfbe2da81830c15 0x11a646c86490c2d 0x25fc4db83210caa)) (q (w 0xd343d7451f93a2 0x5ee0bd85328ad3 0x15fe305882911a5 0xbc450d883f1079) (w 0x15fe2e4862d0afe 0x1d9c05c80c50445 0xbbc2ee878501ea 0x26dc2bf85eb05ee)))) (q (q (q (w 0x1f442e4862d12fe 0x88e0fc817b12fe 0x15fe316807d0c81 0x17b42cac2f10bb9) (w 0x16e42bf817d02ca 0x103c31682230fa2 0x88e0bd897f03f2 0x5dc30582ad0b69)) (q (w 0x18b4111807d02fa 0x103c3e886c90b92 0x5de0fc864112fe 0x88e2da816b0b29) (w 0x1c451d457f855a 0x41406e80af02b6 0x1c7c49481368e3f 0x15c17b85eb045e))) (q (q (w 0x17742cf81b1020a 0x5c40c282af054e 0x5742bf860b07de 0xa5c320897f0a86) (w 0x18b4320807d0c5a 0xc640fc840f0856 0x1f60bb817b0636 0xbdc0ae89730bb9)) (q (w 0x11cc3fb861708a6 0x26dc520848908be 0x5dc18d831913a2 0x25fc03e84190b92) (w 0x167c03289f2855f 0x24f42cf43ef82ae 0x25cc215c15d02c2 0xf7430b83ef0bba)))))) (q (q (q (q (q (w 0x5dc18d81f90c82 0x18dc03e84190b92 0x20844bf83ff055e 0x5dc0bd82970a96) (w 0x15342a1844082f7 0x1c642da43ef8a96 0x1d2c1f7859f0176 0x182a1f7c31b0856)) (q (w 0xbc42cf85eb0db2 0xfbc2ee815705ee 0x19041a0817b057a 0x10642e4817703f2) (w 0x1b120bdc97f00fa 0xec41ee888902a2 0x1941c289230c2e 0x19044db81570b3e))) (q (q (w 0x1f44bf841903f2 0x5ec157863702ee 0x25fc190846882a3 0x16d434786e682af) (w 0x167c35687190c16 0x177407a842b0e1e 0x172418d854302a2 0x5dc03e897f0832)) (q (w 0x13641c8407d8bf6 0x255207ac9b7091e 0xe920a8c45f0e72 0x14142fe417788fa) (w 0x7e61c0864082f7 0xabe4ff83b10f0d 0x185c22587550c59 0x18dc03e8341055e)))) (q (q (q (w 0x1bdc4db897f13a2 0x26dc0ab83410a9a 0xaf64e889b708be 0xaf432086f710d5) (w 0x153427d8503063e 0x55c24f83470682 0x26dc4bf89d108be 0x13c40bb852a857b)) (q (w 0x26dc22f8157057a 0x3d40fc42bd93a2 0x194225859f0c5a 0x15341ba837b06fa) (w 0x147a07ac34100fa 0xabc30b88d90912 0x26dc03e897f13a2 0x202407ac31f01ea))) (q (q (w 0x27441a389b7057a 0xeb407a42bd92fe 0x27441a389b7057a 0x174420240f592fe) (w 0x18b41f580f50a96 0x25fc4e882af0c2e 0xaf62da89b700fa 0x1c721bdc503063d)) (q (w 0xe24320859f00ca 0x112c20283ad0f86 0x26dc03e897f057a 0x5ec0a8406581ea) (w 0xabc30b88d908be 0x26dc03e897f13a2 0x22d423d42bd81ea 0x120c3c086b30fbe))))) (q (q (q (q (w 0x55c1c2c45f0caa 0xc8407a840b1066 0x1f44bf89d100ca 0x9ec27c4065936e) (w 0x6c07681b10a0a 0x244c688a90026 0x271c1c286b3100a 0x1944e889b708be)) (q (w 0x3d44bf88330816 0x159425d40ed80fa 0x12940abc207131a 0x2744157832d0632) (w 0x1f407a840500ca 0x9ee076897f136e 0xa662ee8a1b0531 0x26dc0d884950a59))) (q (q (w 0x32403a801e865b 0x18c044859e803f 0x48c077407580be 0x46c03a814f0172) (w 0x6ec011801f0bba 0xd843d28369065a 0x81c0ab898d0632 0x274413d84a5100a)) (q (w 0x102c079883300ca 0x25fc03e80f5080a 0x5dc298401f81da 0x3d420284ef057a) (w 0x8e4db897f00fa 0x26340f684b50bd5 0x185c00f84570046 0x1944db89d1055e)))) (q (q (q (w 0x3b431b897f00fa 0x840c580e8803f 0xdd41aa803880eb 0xf9c1f2838307f2) (w 0x167c47d862d02f2 0x177408280b700ea 0xd3c1e980b9018a 0x26a42a5854d0a86)) (q (w 0x2744157861707e6 0xe7c419840b057a 0x1f407a8405075a 0xab4153897f136e) (w 0x7c256802300ca 0x20cc00480f513a2 0x7e03e80f512fe 0x8e0328615136d))) (q (q (w 0xa642f589510451 0x185c01181b1038a 0x3cc4db89d1055e 0x124089800301da) (w 0x1f4205801f0086 0x772011c0f512fe 0x12401184ad09de 0x27442058405003e)) (q (w 0x3d44db807d12fe 0x8e0bd8954803f 0x27040c1884511b9 0xbbc3fe4039941a) (w 0x19605781068087 0x1f6077827f01d1 0x17bc07b89030b71 0x1b1402e408991ee))))))) (q (q (q (q (q (q (w 0x22741b0870881db 0x41e030855881eb 0x1cca091c45f1431 0x210c3db415782da) (w 0x1daa0bbc45f064a 0x23e20c5c3a91222 0x1a7c46141bb8f4a 0x7b60ba85be838b)) (q (w 0x7aa103c82f0d99 0x1c6436441eb8ada 0x1ff449883008453 0x77c4af427b82ba) (w 0x166c0b685d884ff 0x5b42cf42998c0e 0x16443a28710854f 0x5b43a28586857b))) (q (q (w 0x182a15ec2bd02d2 0x3240ad42a7854e 0xa0c09e432d80e2 0x2d60038051016a) (w 0x17c21a7c22d0dfd 0x1b842294355908a 0xdd638c8a4a86d3 0xcf619e81df0931)) (q (w 0x56a1c2c5410b79 0x211a1c8c10300da 0x1be21d2c85307ae 0xc7c3e988110c6a) (w 0x1eaa1f2c39d06c2 0x195443d82f70656 0x1f7417b83e487cf 0x1e521f2c89d0e12)))) (q (q (q (w 0x1db418f8333116e 0x13bc3c5865e87d7 0xf9c25c873f038a 0xfbe48f81d50906) (w 0xfbc23a823d0361 0x12e448f83e703aa 0x22041f243e78906 0x26c4241877107ce)) (q (w 0x147432285230c2e 0xc7c3cb83ea87cb 0x120c07a87710e7e 0x8f412482f881eb) (w 0x247c25c81d50362 0x1914291861701ea 0x26c41f282b50a3a 0xea428188e687cb))) (q (q (w 0xd4a1f5c31f07cf 0xf9413843538922 0xfbe18d8a4287cb 0x284a1f9ca4f0e59) (w 0xe421fcc2670ede 0x8dc2cf4391830e 0x8de2a283090c82 0xf62215c8b10a61)) (q (w 0x1ea2220c31f11c2 0x992234c3d908e2 0x11a61ec846908e2 0x11ce227872708a5) (w 0x1cca23dc0bb04bd 0x68c229449182c2 0x13660b3825e896b 0xfca28fc64f05d1))))) (q (q (q (q (w 0x14ae22587c30752 0x14b602e890b0d91 0x7f603184d703f9 0x47a26bc8790c89) (w 0x1a3208fc4110826 0x16438340b5816a 0x1aec10b82c28827 0x76c276453184ba)) (q (w 0x13b6424864483b7 0x18aa031c0630b39 0x15662ed859d02de 0x159605f82ed13b9) (w 0x97c2b6c0bb0b69 0x22e40d185b484bf 0x11ec2cf457f817e 0x2f42bf847b8bba))) (q (q (w 0x2f605f815d0322 0x17742bfc64b0b3d 0x94c17885650a8e 0x15fa2dec22b017e) (w 0xbc42ee822b0a8e 0xc3c468893d017e 0x11dc09280bf0626 0x1272187c5bd0aca)) (q (w 0x15143604313895e 0x96c14b82ad0b6a 0x2fc17885dd1172 0x24ac2788464893b) (w 0x9b41ee44f188ea 0x2e406286170a5e 0x12742788637114a 0x494176825b042a)))) (q (q (q (w 0x9b617885dd1172 0x24dc05f449d817e 0x68c2b6814c89e3 0x15fe2ee80bf02ba) (w 0x2ac1ee85710c2d 0xc5414b86791026 0x127450d85dd0afe 0x2fc18782ed05e2)) (q (w 0xd8c18f430f84b6 0xd8e2298855105e 0x1842cf81610299 0xd8c2e4893d0b3e) (w 0x23441ee8617018a 0xc3417884770bba 0x2ac04e80bf0616 0xbb43b780a3014e))) (q (q (w 0x9a2185c30f017e 0x2fc07184e505da 0x38e185830f04f2 0x6c416e82c30bf5) (w 0x96c2b280bf0a86 0xb0e187827905aa 0x1bc418e84551071 0x2ac04e819d0e92)) (q (w 0x1dbc1758007014e 0x1a7c23081ab04f2 0xb0c18782ed017e 0x276071830b017e) (w 0x9e404e876904d1 0x27605f826d061e 0x120c23a82a508c9 0x150c4a482c88157)))))) (q (q (q (q (q (w 0x17ec12e85470a8a 0x159405f864505da 0x38e0dc878d0bba 0xddc30b88491179) (w 0x167c1be80611246 0x14140d888a1096e 0x151c27c876b0fae 0x177445c809d017e)) (q (w 0x38c23384610f1a 0x274115865c813b 0xc4c26d409d8aca 0x120c23a80ab038a) (w 0x2ae05f85470a86 0x22e4055809d0c6d 0x2762b282150c7a 0x2f2055c5470d61))) (q (q (w 0x2f605f809d034a 0x17ec50d85b70b91 0x2fc17885dd05da 0x20bc27840e38b3e) (w 0x27431b87cb01c6 0x27405e84530726 0xbc450d85650156 0x248c30b409d817e)) (q (w 0x2f627e86448157 0x38e05f82531259 0x19120e2c1670425 0x97c2ee42698eb6) (w 0x68c0d281910b3e 0x27409280bf02ba 0x16d421085fa84bf 0x2fc17885dd05da)))) (q (q (q (w 0x97c498826d8b92 0x24f2161c09d024a 0x2fc16182ad11a2 0x97c04e812508ee) (w 0x114c46886e48587 0x2fc15687e90dd2 0xb240e285b48593 0xbc42ee82c30b3e)) (q (w 0x27423b812504be 0x21bc0a6409d817e 0x17742cf81670176 0x17220e2c0bf05e2) (w 0x17ec0e289310842 0x2fc17885dd05da 0x151437641c58b6a 0x6940ae847a84bf))) (q (q (w 0x16d40e280bf0322 0x7163dd86448323 0xb0e176845f11bd 0x2fa16ec2ed11bd) (w 0x2302175c191129a 0x1ba444286d1078e 0x115c32285390c2e 0xb7433d87450586)) (q (w 0x38c10a81b10546 0x188c40b87690bf6 0x64405f81a308e6 0x38e175809d08ee) (w 0x11c429c83d90c2d 0x19141a084a508ae 0x1eec1df80f906de 0x136c3cd86e3105e))))) (q (q (q (q (w 0x103c071824909be 0x150c239862305d6 0x1da42fd809d0346 0x38e0c88477017e) (w 0x3ac078800f1181 0x2fc0d181b10546 0x6b415489e0801f 0xe4c26a83c7001e)) (q (w 0x1d1422784b5063e 0x12cc25882ed0cf6 0x2fc0c881a301c6 0x2aa007c477013a) (w 0x18dc27a837d118a 0xbc433d894d096a 0x11dc05f81910346 0x6440d182c9001e))) (q (q (w 0x118c16e400f817e 0x118a055c1af1276 0x1a6c43a835706f6 0x92426f8315040a) (w 0x27429780ab0362 0x247c05f8549042a 0x6c42a8831e81c7 0x123c07184b30962)) (q (w 0x49404e80bf0a92 0x2fc156800f0fd2 0x167c08385c881c7 0x67c0ca85dd0bf6) (w 0xbb417880e302ba 0x3e613680e3817e 0x24ec2a887cf063d 0xeb4188811c820f)))) (q (q (q (w 0x13ec29783af0786 0x97432288190a06 0xc7c31b825f04b6 0x3e43cd889d05ce) (w 0x41c0d882490966 0xbb42fd8549013a 0x2fc17885dd0176 0x53207cc0e30b6a)) (q (w 0x6c4450806b120e 0x152410a84670156 0x2fc17885dd0176 0xc7400780e30b6a) (w 0x2ae04e80f90962 0x2ac31b88110fe1 0x27410a80f9063a 0x3c45c800f024a))) (q (q (w 0x10f4007c0bf14a6 0x155c33889ce813b 0x1962055c007000a 0x203c32240bf801e) (w 0xdd402e895681c7 0x24c25c81b081f3 0x4960b185dc820f 0x161a0c8c00f04e9)) (q (w 0x168a0cfc58b02d2 0x5fe0cf817f02da 0x67e22f83cd0e75 0x8163d085070df5) (w 0x191212fc00f1001 0x3c39b426d8d16 0xb0e22f817a84eb 0xb2600784cf0e6d)))))))))) (q (q (q (q (q (w 0x19120dbc00f036d 0x98c32242dd8762 0xbae282864484c7 0x1912185c4f90c89) (w 0x13ec322430d89ee 0xc4622f8644861f 0x1192189c4e50a15 0x13bc322436389ca)) (q (w 0xc26007830886df 0xeea181c00f0605 0x3c1b6437589ca 0xdee007844286db) (w 0x14a21d7c00f0a4d 0x3c29243b1801e 0xea61d486448777 0x19121d6c3ad0c89))) (q (q (w 0xed432243b7876e 0xe3e007838e876b 0x1912137c4e504dd 0x3c18244218a06) (w 0x10f63628644860b 0x1b52221c4e508c5 0x1bcc322445f89ca 0xfee00783fa88c7)) (q (w 0x1912232c7790c89 0x13943c844778f42 0x123e3b8864488f7 0x191224ec6550c89) (w 0x1dac32244a58de2 0x12de40586448967 0x191226ac4e50fc5 0x1e8c32244db9022)))) (q (q (q (w 0x13c6272879289df 0x191227bc6490c89 0x13943e444f98fee 0x13f6412864489f7) (w 0x1912281c7eb0c89 0x212c32245058ace 0x142e2fe86448a0f 0x1912292c7810c89)) (q (w 0x13943f0426184c2 0x14a645386448a4f 0x191229cc8930c89 0x21cc32245438ce6) (w 0x151e39d86448a8b 0x19122a4c8eb0c89 0x1ed4322455191d2 0x159e42386448acb))) (q (q (w 0x1912213c4270c89 0x20ac3224571926a 0x161e27286128aff 0x26da28cc4e50a31) (w 0x1d34322458b89ca 0xa8627282a08b47 0x191202ec05d0c89 0x28cc32245b78f52)) (q (w 0x12e625c86448b7b 0x19122e8ca410c89 0x28e4322435d86ba 0x17f627286948bb7) (w 0x902279c4f30c89 0x3c006424189ca 0x6a600781a8801b 0x1432309c93b0c89))))) (q (q (q (q (w 0x1dcc322450d89ca 0x18d643d86448c57 0x1912152c2a50c89 0x13941e045358a6a) (w 0x192627289628783 0x1912325c00f0cc1 0xabc322464f9012 0x3b60768644855f)) (q (w 0x19120a8c1510c89 0x3c3b0417b82f6 0x15a62b486448cab 0x1912132c2650c89) (w 0x3c1a740238046 0x5de0bb8644869f 0x6d2091c1230c89 0x1104322400f801e))) (q (q (w 0xe961d28644836b 0x1912215c42b0c89 0x62c32243e787ce 0x11063cf86448317) (w 0x1912135c4e504d5 0xfbc32240f581ea 0x11a6234864487df 0x1912272c52b0c89)) (q (w 0xfac322452b8a5a 0x3e607c864487d7 0x1912083c1070c89 0x1cf4322452d8c2a) (w 0x67e0cf86448c2b 0x1912102c2050c89 0x25a42c842c38586 0x8a611489568c8b)))) (q (q (w 0x1a820f4c86f03d1 0xfc431646598356 0x197e4fb809c87e3 0x272330c5370139) (w 0x192404e46718542 0x132626485ea8ce7 0x16d233cc1a30ad9 0x5942eb468b8306)) (w 0x179c04e45c38b86 0x1a560c488ca8baf 0x350c8cb0c91 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(6,33247858332330507330904078),(7,67078129066031),(8,1085494517749588166),(14,1044962122310992040),(15,16711630971),(17,9187537018878160076914),(18,7416311777694326096007),(21,8892249488366194991249),(27,2231216100804283317140165992005638),(28,67707889543628764386123809),(33,1008902534402867233),(34,129207784038539),(45,544755279439118145865691332752),(46,121510666362994),(49,1116971880478400527),(50,56826413324833400894414988),(58,5866753748655930482823),(59,86871284777103),(60,48362899542837422277607558),(61,95668115996815),(62,815239503753166984),(68,8043618172539943247899),(73,1121528813870252205),(75,34456525938062699905761286),(77,8117414157133615882380),(78,8188248174),(84,121510397894811),(85,128655411011707),(86,64987511238522682488291475),(90,4462655047742924050855373231497355),(94,124258908258418),(95,7919722587),(113,118207567519858),(118,995413728706117746),(122,9187564043225575850098),(124,8302003195060381950066),(131,9187564043225106022514),(136,120407194820742),(142,4462669911486872350414054800654482),(143,1747449987975569480),(144,8043618172539877081231),(145,1058472916428152946),(146,105563720744993),(150,837748699420680207),(154,25840670990362),(159,36558191914900458220800452084559372427),(164,17594266632214),(165,17594266632206),(166,17594266599438),(167,17044175241230),(168,9187537021626939244658),(169,70730204092630148252696602),(170,1121498023584923801),(171,292759816382922769),(177,105563585519647),(187,8671010164368401842290),(188,1008911880117420065),(189,1121525514999603314),(191,711652313672458273),(192,1008911879848984609),(197,8338896712343852466290),(200,8188248177),(205,15100780689),(207,4888642616122284800380874824155250),(212,33247858381870653994319886),(218,75264155635162102235725938),(219,8188248111),(221,1085496717980836020),(222,1121523314097250473),(226,8707921675711766282354),(229,9187564045425672847533),(237,39050169883488129383140536749348503602),(238,16712106153),(242,7121289985950399856793),(243,409860003764289550),(244,594281947880330431091597238310),(245,14905446625006609326090),(246,8264843959344669401113),(247,1080990361922691111),(248,1085496717980688557),(252,16106922065),(254,7932595391636730798097),(256,25840603840534),(258,9150643533480057020530),(259,1013424278790725789),(261,1117024653345677344),(263,544751652587908354480348020884),(265,25840670990361),(270,67078129041473),(273,106113073422369),(276,123709756219537),(280,508932599234945041),(283,8855085739152230514720),(284,33851841631294956146851856),(288,1121528813870276723),(298,864778000343892001),(299,4868293345967603203088656224075916),(303,8188223598),(304,1121520564580032626),(305,99517816004722),(306,1017931725836279922),(308,8634089656823047585906),(309,116010557792371),(310,1062978720179241074),(311,102266595065971),(312,1884279),(314,64878904459323),(317,864778000075464737),(319,128102769434758),(322,792727004046802990),(325,4390617849910085894176),(326,535964093006479383),(332,8855301933380123099169),(336,16643973235),(338,1121523863517569138),(339,105562780213279),(341,136904701386921),(343,1058466873409724530),(345,136352328261805),(347,4538444013425683554342),(350,72846082531392026856136735),(353,1121525515335147634),(354,63225945612314),(355,579423642732894320425240485914),(356,64878904041519),(357,136355146301551),(359,1116998268892332096),(366,120410953375858),(368,1917039),(373,136905640812658),(384,864778000343957537),(385,35738154893360),(386,35738154893344),(387,35738154827808),(388,35737886392352),(389,134155586650226),(390,134155586912370),(391,134154512908402),(392,129208120270962),(393,136355885252723),(395,136350046019614),(406,5903674260600472608903),(412,36876333112330300845981722),(414,136355549880457),(418,7564079388915934544008),(423,4058576456032551428113),(425,136905372598441),(426,1008926175781675104),(430,36574212396444478840774694),(433,15705333875),(435,517961789863297055),(436,1013428124396994705),(438,53332220182560),(439,134705409843314),(442,981901281160478835),(443,60478508843022),(444,60478508810254),(445,53332488683552),(447,66526963638304),(450,981870488928608284),(452,123709286916241),(455,53332488683600),(456,716158662482206859),(458,131955691233437),(461,131956429430928),(462,123159598211216),(466,4685796232327918636607165634232434),(468,118211795902578),(469,118211795402899),(470,120410819158130),(471,545000433883217976),(472,545000433077911608),(474,118211661160562),(475,120410684416114),(477,545000433883349048),(478,120960977133715),(480,9187460449436949430387),(486,72846451650959024357851345),(487,531473140380385302),(488,531473140380483606),(489,531472590289027094),(490,549489187821797402),(495,8855491064771518480481),(498,16174211131),(499,1121514519010951282),(501,9187446934790850691186),(502,9150422813659485626426),(503,126458267345010),(504,136354475475033),(505,126458267320529),(507,265729972281516054),(508,66497783073830679860101260),(509,8188182615),(510,8043618171432110120974),(521,515045021133498247701884706958),(528,136905641074802),(530,968389380619354264),(531,120410952876146),(533,75264635327069211141005426),(534,4464643547225100312598),(535,1049405240141078593),(536,3579078210303484485654),(537,4243165518152532975642),(538,64078972100324597892792456),(539,409860003831472142),(540,702645114417717281),(541,47830903545870),(542,986406529451376754),(544,118211795402866),(545,15436898419),(546,7084333437505344110614),(547,292759816382890001),(548,109408789594126),(552,1013430326641533073),(554,1085491220019675281),(556,517972787999858735),(557,8194395573819109755978889587687464),(559,136904768651379),(561,1017933926604423282),(562,1013430327111688306),(564,8597223188074167689330),(565,65893320006336896987029526),(569,132506252435616),(570,9187564044875917443246),(571,9150643533480191475826),(573,981902930495455347),(575,4464621033075656671279),(581,8043618171432110120982),(582,8523332621290513440904),(583,1121528813870293106),(584,211686226863013905),(587,74962293200719305290121384),(590,1058473471284658290),(594,124259646742642),(597,8670987648569556943002),(601,124259109585010),(602,123709018349721),(603,1121520566459342962),(604,1121528813870030962),(610,128655746261056),(612,11677851755),(617,4390834032038048432159),(618,1121528813870358643),(619,1058472919313989746),(620,211686226594545681),(621,9187564045425672831090),(625,596758434119136615022704508942),(626,8892366595152122929266),(627,4538430531217727619094),(629,1085491220019650705),(630,1017933926738837618),(631,1062978720179503218),(632,1040451375120064627),(633,1121525513992953970),(634,1035951624186159304),(635,120410953269362),(636,9187537022178641166450),(637,981902930294153331),(638,74962256311735308865028210),(640,1121530463204581529),(641,990912325082046578),(642,8338914727845094899826),(643,1017933926738862194),(645,1121530463406276722),(646,134704335847539),(652,136354877857907),(655,75264524642091273853288628),(658,8855495628300301713522),(659,136904768725107),(660,1121530463406317682),(661,1013431426623348850),(662,136901345615986),(664,36876480519631560019157039),(666,75264524655623512339390578),(667,15704481907),(668,1017937225139748978),(670,1053962172055666780),(673,1117016964818419826),(674,1117016964482875506),(675,8671014676764995158130),(676,120410952753266),(680,1099002568590942322),(681,126458467901530),(682,83015275634702),(683,15704932475),(684,9150593953747551846433),(685,508942495175139353),(686,481918149437308975),(687,213857092165642),(688,8634112156668168364046),(689,222652312666118),(690,1017931727581429874),(691,1017928976990093426),(692,8670956121169920614514),(693,66524815966246),(694,10200801303),(695,986399382491603098),(696,8338910223695174844530),(697,47830903545882),(698,995357646565662745),(699,8302003224197909962905),(700,1080992568463540238),(702,414381198463688735),(703,1058472919582457970),(705,7416487435123968778406),(706,53328394534929),(707,136353804116083),(708,702640711069343775),(709,12483256435),(710,1080969473349263407),(713,8043428966921446613014),(714,1581086),(720,1085494518219407561),(721,1121528264047370354),(724,56628070440974),(725,981868287690530839),(726,8264852999535111446559),(731,1017931727380103282),(734,1053963273782337650),(737,8633787881006215995425),(743,136905573802137),(744,8523382168583935721586),(747,1080992565107310710),(749,118208171499634),(751,495439944442175505),(752,495452589698662414),(753,1053965469784858720),(754,131956831797359),(755,131957100232815),(756,1062978719844090065),(766,9187559539076595515507),(767,1302574),(774,15436791927),(775,128657222721642),(776,66496823744058005491163275),(777,136902151151730),(778,131956629979247),(789,71032952232056091825291378),(793,1058470170803527819),(794,1058473471284396146),(796,1531950),(801,109408588357712),(802,1116998270368292880),(804,14630740083),(805,1080899648455303200),(806,4538191806897808728081),(807,1121520566325100658),(808,4390617849910085812255),(809,136352327991353),(810,67078129016879),(811,8486484160886587252763),(812,1085496165473321129),(813,9150666051479267770566),(814,56628070441002),(815,131956831371382),(816,128650780237934),(817,118210990121095),(818,128657491705979),(819,62128917250080),(820,16644751479),(821,16644882551),(822,8855301948225745174700),(823,1008911880251637793),(824,136347630067822),(825,119854687215726),(826,118211527385238),(827,53328394526734),(828,1013416029835223063),(829,132506252288160),(830,120407060603014),(831,12952264719),(832,436875004458745873),(833,120410952876179),(834,43985163116575),(835,136352327721024),(836,136354475204704),(837,83569393803297),(838,8117283551094550700171),(839,102265050898493),(840,134702188167317),(841,66196252509633430609363084),(842,123709756268701),(843,126458870489184),(844,8486340030308973068315),(845,129206173802669),(846,1531934),(847,1085496168560468137),(848,1013397887625683059),(849,7084382987553988771984),(850,1035947767102824487),(851,7674750867052342616200),(852,4353949571981410426902),(853,770176012574310414),(854,123708548587665),(855,16108044399),(857,129207784136843),(858,1117024664621220021),(859,66524815949856),(860,14429577351),(861,63225878478886),(862,1116998271307816990),(863,986406529451647123),(865,990912328974688403),(867,1058469622188712090),(868,123709890977992),(869,1117025214175879373),(871,120410617782426),(873,8154429270512010625174),(875,118207903088787),(877,128658296397871),(878,78622463967302),(879,58337054090517623562469515),(880,8302003221998886633617),(881,132506252378321),(884,15101173920),(885,8855419019270228926502),(887,119860459298963),(890,1013430326775750810),(894,66524816048160),(896,9187564044875917402320),(897,1085497268139204777),(898,990912328102273183),(899,62871485144761566481203340),(901,132505983885488),(902,17044376600601),(905,7933050323380293140618),(906,711654513233231905),(907,900821639964467334),(909,481938492549750801),(912,4501487489178541711391),(913,71637378225854510466957447),(914,55616491349509745386070151),(915,1085491220087267537),(917,6862999541770848927915),(918,126458267320520),(919,14430126215),(920,121510666264714),(922,130307229122760),(924,136904701657257),(927,136905574195431),(928,102806484934678),(929,62870636662092568835793031),(930,132506251927705),(931,64987437370481044064665735),(935,47831910187039),(936,1058466323049701515),(937,62870636581025026764054663),(939,72845344589573134576918664),(940,8855495625552462184620),(942,123709286867144),(943,66496823744058005826723980),(945,118211795427475),(946,409860003831472150),(951,103916332540050),(954,486447590205251631),(955,126458870554720),(957,67078129066081),(959,1080993118353596618),(961,14430027799),(962,1008911880251736097),(964,58829979648070),(965,118211594150041),(967,132503232192657),(972,127008023060630),(974,118210788843673),(978,1085496717980950733),(979,106115557032093),(982,71335294236808805858263178),(984,1058466873409265803),(985,1058466873409495179),(987,127008761258150),(988,15100805201),(990,127008022642823),(991,986406529585561735),(992,63475173277808086433841299),(993,132506252443860),(994,1085494517279613073),(995,8855495625551522644155),(997,1085496168560730313),(998,58829979648014),(1000,121510733349021),(1001,127008022716551),(1002,118210788843655),(1004,1121523866068074683),(1005,1058466323184050376),(1006,132505379938449),(1010,968334397990428686),(1011,1035907082286850064),(1012,136904768495769),(1014,7932820613957418115208),(1015,292751019887214606),(1017,69823804979456633365446790),(1018,1116998273186873401),(1020,680096872194629658),(1021,986403230916862106),(1022,1008911880251703329),(1023,53199119357155448965939336),(1025,128108205932745),(1026,8670987639222433071242),(1027,544997683829071904),(1030,7416298266895443984529),(1034,118207299051658),(1037,136904701190297),(1038,5903674262249538740366),(1039,531460493513318425),(1041,129206643695786),(1043,116009685147786),(1046,131956428898385),(1047,123709890822301),(1048,123709018407069),(1050,1044962122311000233),(1051,1085496716772876464),(1053,9150566947541339070491),(1055,123155906789409),(1056,127008761233447),(1062,680075981473701917),(1063,91817140174870),(1064,118208171532426),(1065,1040455772025503878),(1066,136903225057464),(1067,986406525961584774),(1068,788210208870621318),(1069,1040449725651320982),(1070,56221655267120906954227848),(1071,986406529585971335),(1072,8855274904080005603375),(1074,128107534688406),(1076,554009278982619168),(1078,129207784546474),(1079,86871082655759),(1080,1053947878404218944),(1082,1085496717980573866),(1083,869298093518168209),(1086,995415378779332754),(1087,9150634525731381903510),(1088,1085495068646342832),(1089,15705055355),(1090,1013429777154179228),(1091,123149664657439),(1093,968389379210018962),(1094,1085496717980590253),(1095,990912328102027403),(1096,1058466873409249419),(1098,1085494518957547689),(1099,123158187483167),(1100,7416460396482029322385),(1101,56628003291150),(1102,1121528814205984944),(1103,126456723071040),(1104,1121528812594897041),(1105,990912328639144093),(1106,56628204658710),(1108,1121523315976298665),(1109,123709286457489),(1110,1058466322579603590),(1111,1044962122311098536),(1113,8892398125847945208020),(1117,1117024664621293736),(1118,15705260107),(1119,128108541436114),(1122,8892344068353730928655),(1123,1013430876665806993),(1124,1121514518809747640),(1125,123709756276893),(1126,83015208484878),(1127,6789217058629136621704),(1130,7084252339176946802713),(1131,119860794843274),(1132,15435751495),(1133,74962256293718159831400582),(1134,8265006138415116664865),(1135,8707921672960638042284),(1137,711653963477475462),(1138,995415928602190022),(1142,990912328102273181),(1143,85221950218374),(1144,8855148803289835233310),(1146,136905372401833),(1149,123709823377561),(1150,4058499894839288782865),(1151,495234353174107023802549567622),(1152,63225878478870),(1154,126453501845520),(1158,495436645638856718),(1159,47832514215967),(1161,968358042658816138),(1162,118207768879242),(1164,126456320417850),(1165,66497856833785376866967579),(1166,8486213869038951710734),(1167,136905372786872),(1168,64986551913254707258335368),(1170,409860003831472153),(1171,8744693534779314937998),(1175,1085496717511073962),(1176,123705796829329),(1177,15101198369),(1179,123709823656093),(1180,123709756547229),(1182,123709286514833),(1183,1008893184392421391),(1184,136905372278937),(1185,123705595469969),(1186,132506251952273),(1187,1080950779504091151),(1189,517946946456117277),(1190,123709823656089),(1191,15435423783),(1192,129206173704365),(1193,1085494517279621265),(1194,1058470170803470504),(1195,123709823328401),(1197,15705260155),(1207,5829819693470469849119),(1211,66497856833787026402918545),(1212,134702188298408),(1213,66196547657538609962229900),(1214,55617266144289887205113992),(1215,14631256187),(1217,8080642289268698595479),(1218,1053963273782313099),(1219,8154420235271450837128),(1220,1116978473857392668),(1221,1753207),(1223,716158662817759366),(1224,1085496168627544240),(1226,864778000343506977),(1229,6862891410292029530143),(1231,106115288629401),(1232,136354072551514),(1233,1117021362931589240),(1234,1053944577990287390),(1235,6862837367096501084191),(1237,8855491099955487432747),(1238,128658296463466),(1240,2031735),(1241,837756396002205711),(1242,65893541556477994853998625),(1244,136351925067834),(1245,3579078210303417303057),(1247,864778000075071521),(1249,136355548946544),(1250,711654513232846881),(1252,1008893188151312417),(1253,869295894763380881),(1254,698111270704111638),(1256,15704998011),(1257,66800715464475091397607563),(1258,119859249930267),(1262,128655343083563),(1263,7121271971551621914777),(1266,7121285486749087408281),(1267,25840670990358),(1268,981886983012835344),(1269,8043492068451037167649),(1271,86871887847449),(1272,8855148809893817745441),(1274,69520097465217072086073391),(1275,16108011631),(1276,8633724803119682150415),(1278,14428987415),(1280,83016282275871),(1282,1884271),(1285,56825306493165181198278796),(1286,981890284366291008),(1288,1080983769819603056),(1291,15705358447),(1295,7859263322892843270280),(1296,990912328639283339),(1298,517946396498976793),(1300,8634085138376321482785),(1303,136343804313632),(1306,136355146293354),(1309,716152614832693382),(1310,968389382095683719),(1316,123708481208477),(1320,123160135155913),(1321,1581102),(1326,1581167),(1328,508960090381082649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21404387dd0cd9 0x1ac60ae89308cdb 0x172104c20905d1 0x172360c6690542) (w 0xd1c47646c58832 0x1b461f289b88d9b 0xeea36ac01f0139 0x10ec30b44ff89fe)) (q (w 0xd540c289e88db3 0x5f42f846e5941a 0x2402373c5ed0b72 0x11f41d846ed853a) (w 0x1bc6324825e8763 0x261a184c22b0611 0x1bce1e380eb0e2e 0x1bde4cf802101e1))) (q (q (w 0x1fca37cc00f0bb1 0x130c12f46fb8006 0xbf617e85308dff 0x18020f6c18303d9) (w 0x7b62da81ed11aa 0x2f2298c9c50ba5 0xa1c34880b7013e 0x28c21340b78792)) (q (w 0x174e28280a389da 0x6c2348c4c10bed 0x8f448f873f0502 0x1a3c305423d8486) (w 0x1a3e20c88a28487 0x27e2384c4c104e9 0x1842387c5eb0992 0x5c430341938326)))) (q (q (q (w 0x165c22c85988c23 0x16664e8809c88b3 0x1c4647881e710c1 0x167a38bc97f0139) (w 0x52226cc5b509b2 0x65409c471993aa 0x172c0b585a48e3b 0x165c34086248e3f)) (q (w 0xffe1ff887c8d03 0x186c2f989bb0b2d 0x17c2394c5d50c4a 0x6e414a825d134e) (w 0x11ae28e868108d6 0x11ac2ea86a90b95 0x1bfc318446b8a3a 0x217418745d58c92))) (q (q (w 0xf1c06d80b10a1e 0xde21e3c13d026e 0x294c318c4cf10de 0x20b4340c3d90642) (w 0x6c41ba80f1004e 0xb9c02e882f133e 0x1a4c09b871d05ca 0x65418c831d00aa)) (q (w 0x11342358a528d27 0x2e41eb83bf08f2 0x10c2340c681032a 0x26e434489a10ab2) (w 0x185438b83170a2e 0x1741d485b7089a 0xe6418f81950d02 0x1fa405c80d50d26))))) (q (q (q (q (w 0x2882218c00301a6 0x20b421883a70fa2 0xc7c1cc89e51062 0x9c0ef81d103ae) (w 0x38406a8693005a 0xa22218c00301a6 0x9be27b826f0626 0x962144c37500b9)) (q (w 0x4dc029805105de 0x38421889df0f4e 0x38600180d3032a 0x38407886df133d) (w 0x38600180d3032a 0x96627885a90ba9 0x1582189c86f00ba 0x10c62f583630df6))) (q (q (w 0x14142acc5d108c1 0xc4c1a682ed0862 0x21bc0278359063e 0x272c2f5807b027a) (w 0x8ac11d80530406 0xf1a101c195062a 0x10f417680410fd2 0x10c2020c19505ba)) (q (w 0x8ee0018349115a 0xcfa189c1310815 0x10643e8839b1306 0xbb411d8313027a) (w 0x8ac05980db0082 0x6c411f81d910ee 0x65406e83150162 0x1544e9813c8083)))) (q (q (q (w 0x8ec12c831e8477 0x86e0ca821b03c6 0xc7c11dc449067d 0x113c02a839b105a) (w 0x10410d805d027a 0x17ac03d84cf10de 0x6c443b81d9047e 0x35418a822b0406)) (q (w 0x2c406d80dd032a 0xc06980e10166 0x80e0ec823a8083 0x86e2ab889112fd) (w 0x11640f782170461 0x13dc0f485610bba 0x7a6267886f1122 0x16a40dc87110dd5))) (q (q (w 0x11f40f481ef8e52 0x71c101858303c2 0x133c3d380030172 0xe6c16f85eb10de) (w 0x7a60ca844f105a 0x1e9c0f483250919 0x7a60ca844f0736 0x22441a481fb009d)) (q (w 0x268438d859c83f7 0xc5c28b8a350d12 0x17ac43785788407 0x196c1908630842f) (w 0xd2c027836b0942 0x1ec2f582ab042e 0x7ec0f7882d0736 0x21bc22781e9063e)))))) (q (q (q (q (q (w 0x65405c85eb00f6 0xbbc16f87a705ce 0x2cc06d80dd01aa 0x4bc099800301a6) (w 0x6da027c0e10082 0x9c404e41e99362 0x133c0f4881b03df 0x21410d806f0bd6)) (q (w 0x4cc097804f049a 0x10416f876f0f4e 0x34c0ca80e101b6 0x53c2ee40418006) (w 0x9c17785eb10de 0x1e9c094899f01e2 0x13e079819505ce 0x11e2037c14f1239))) (q (q (w 0x21bc416806f0892 0xc5411585eb099e 0x3c4095844f00df 0x75c0ec823f039a) (w 0x6541548877062a 0x19cc02e40db81e6 0x294a070c0dd023a 0x434085897f036e)) (q (w 0x12241f541298082 0xe6c037820306d6 0x2c40d8820d1396 0x15fc0e1811d089e) (w 0x147413882ef00ba 0x1be0ca8003062a 0x37415686c10239 0x13c085810d032a)))) (q (q (q (w 0x2e400180d30082 0x36c094806f0252 0x42c024803f009e 0x104079804b021a) (w 0xc06980d50172 0x6c424182a48083 0x92428e82710da2 0x1e9c0ca831505da)) (q (w 0xab417686d0809f 0xc4434f404f809e 0x6b433582a10a8a 0xaa4176826711ea) (w 0xc7a027c04f035a 0xfcc0f083a9005a 0xe5a037c62b038e 0x13c2016c02d004e))) (q (q (w 0x4cc0e3831f1122 0xb407881e10166 0x264427084b100de 0xbbc3a280030e06) (w 0x654154824f062a 0x1cb41e180f0805b 0x226c394406f863e 0xd2c44884a903c6)) (q (w 0x7ea06dc6cb0962 0x11842a2846b021a 0x1ec43780db0e16 0x77c03780550eae) (w 0x23d401684870926 0xaa412782ed04ce 0x17ac0ca81ad0356 0x233a016c2ef0e8a))))) (q (q (q (q (w 0x233a02ac00304fe 0xa22017c003005e 0x3c419b83d904de 0xbc18c831b00b6) (w 0x6c405880550a66 0x277c17682530492 0x382017c7a7032a 0x14c09b810d099e)) (q (w 0xbc06e899f05da 0x17ac027802d0f4e 0x34c0ca804105de 0xb605c800301aa) (w 0x244a017c58b0139 0x94c3ab4041805a 0x9dc2a1404f8332 0x1561f2809c80a7))) (q (q (w 0x185a02dc659092d 0x42409d406f87f6 0x1fe41ee407b8fa2 0x36e23e84fe81a7) (w 0x174a070c5410139 0xc02085c31105e6 0x192435085890452 0x4a60ae814305f6)) (q (w 0xb344aa886d06a1 0xc3405e856704fa 0x14001849d03a6 0x13f2095c4d70622) (w 0x12cc29c84f3079a 0x4ce24e83110636 0x78c11584cf0431 0x21b41c388b309be)))) (q (q (q (w 0xee40bb831f09fa 0x12740d9812b0266 0x17ac00180050622 0x1d72095c4d70382) (w 0x142c24480230842 0x12740e983110256 0x174401412b89ae 0x89c2b2886d063e)) (q (w 0x214c24e84d705e6 0xee20bbc12b0622 0xd4400385670266 0xbcc113857f10da) (w 0x4ac188885309ae 0x1f6423b412b82ee 0xd4400383b90ace 0x15fc18f8335064a))) (q (q (w 0x4ce095831110da 0x5de09984210a51 0xea41a88003065d 0xc6c095886d0afe) (w 0x5320cac3110266 0x2e40ae85dd118a 0xf7422782f50896 0x20d419785670bd6)) (q (w 0x21d44bc8723090e 0xc6c095886d04da 0xc3409984b3094a 0x5dc0ca82050622) (w 0x126445785668333 0x9b40cc84bb0356 0xc44099831b10da 0x15fc377819502ee))))))) (q (q (q (q (q (q (w 0x112a099c31110da 0x5de18885e9038a 0x15920cac3110a71 0x14940ca819f059a) (w 0xc4418d831d0966 0x65609981770946 0x99c18881ad0039 0x65439a81768333)) (q (w 0x734110801c833f 0x1edc19a85251102 0x128c09583110632 0x67c0ca813302ee) (w 0x19c07e814a8257 0x22fc1b781dc81fb 0x11ea099c4950886 0xd1c099831108e2))) (q (q (w 0xc6416884a70952 0x121423c4133863a 0xcac3de88270e26 0x1b241f841778e5e) (w 0xf741ec80c7064a 0x52a0cac6c30766 0x1b1c36680f313de 0x14dc32483f1082e)) (q (w 0x67e2da85dd0b16 0x112c36383610265 0x19dc3164133882e 0x19240cf82410266) (w 0x16d42ee85370b16 0x152c27383ba8267 0xc7c2448647053e 0x16d423e806b0266)))) (q (q (q (w 0xbcc06684790bd6 0xe9c41385dd0172 0x1cbc19587d30f7a 0x4ce2c586490012) (w 0x6bc34d826b05a5 0x12a41b2858b0976 0x19bc4f3419f8a6e 0x4401585dd071a)) (q (w 0xbcc2f581c305ea 0x121423c858b0006 0x2e40cf82ed0023 0xd9418f832507c2) (w 0x1d443d984a9074e 0x4cc0fb8119069a 0xae29b858b0c92 0x17743648a610c59))) (q (q (w 0x33c19286410b6a 0x103c1ec84d5018e 0x1b0c1d9819507ba 0xae2c586490056) (w 0x16d200dc01b0661 0x102c31685dd0aea 0xd1c36380d1019a 0xe9c1d9831f0012)) (q (w 0xf64099c5370c92 0x6e01586410036 0x534356816b0c59 0x1ac2ad860b09b2) (w 0x34406685dd0b6a 0x65605c86410012 0x18b44f3868f13dd 0x103c2da85dd14c2))))) (q (q (q (q (w 0x1b0c1d980c7019e 0x192405c801b032a 0x162c17985eb0c82 0x65617a858a8037) (w 0xc9c18f86ab0955 0x6542ee806b07c2 0x6e41ee83a70a9a 0x14dc22182f30bd6)) (q (w 0x192401586370b16 0x6c1ee83b30012 0x8421a401b8c92 0x12442da815d0b3e) (w 0x7062e4870d0296 0x17ac03587c7063a 0x14dc015844305e6 0xc8448641c58b16))) (q (q (w 0x7141a0840307b6 0x45c08780f30a9a 0x177417985eb00d6 0x2334324858b022a) (w 0x45400485dd00d6 0x17ac00d80f3022e 0x6e2c5864905e6 0x1efa08bc9ef13cd)) (q (w 0x14dc01584430f4a 0x5a44f341c58c92 0x736176860a838f 0x71e2da85dd038e) (w 0x71405c80cd01a2 0x162c00482f30bd6 0x33c0e3401b8036 0xf742c580b9018e)))) (q (q (q (w 0x6c31c86490766 0xd34319401b8b16 0x162c29b86490036 0x162a00dc02b0886) (w 0x1f944f3402b85e6 0x232c31641c580d6 0x5c4094862c838f 0x15340e2858b039a)) (q (w 0x1a7401585eb0682 0x1e0c008402b8b16 0x12b40cf8443064a 0x1ecc17683a7063e) (w 0xac29b81190ea2 0x182a008c6490b16 0x16d42c582ed0fde 0x3442f585dd00d6))) (q (q (w 0x198c1f080b905e6 0x1cbc1d3831f064e 0xac35f80110012 0x1772008c6490b16) (w 0x43c08a85c90e1a 0x4562c5864901e6 0x112c316883f0ccd 0xd9432086cd0e0a)) (q (w 0x12a400d892f1046 0x19242c5802b0a6e 0x5ac1bd40118022 0x10644f782128057) (w 0x17ac00d802b0c5a 0x16d4205840f03e6 0x10341d3831f0cc6 0x7dc32486bf0012)))))) (q (q (q (q (q (w 0x177400885370b16 0x198c42f402b832a 0x2401581150b6a 0x162c0fb86490d7e) (w 0x16d2015c0110a6e 0x17ac05c80cd022e 0x192435f800903e6 0x4429b858b03ee)) (q (w 0x17ac03581c10bba 0x192435f800903e6 0x4429b858b03ee 0x43c2ee802b063a) (w 0x1c142c5864901e6 0x43e2c586490816 0x190409987bd0bf9 0x2439784010632))) (q (q (w 0x162c0fb86490d7e 0xac08780110a6e 0x1e941208442821f 0x1afc004872f021e) (w 0x14dc2c581f70c92 0x162a015c02b0022 0x153410f410f85da 0x454035869c822b)) (q (w 0x440f985eb03c6 0x11e208ac5370b16 0x6e431b832b0762 0x6c2a581150366) (w 0x1afc00481f30bd6 0x14dc2c581f70c92 0x43c305829d0022 0xd3a015c02b0c8e)))) (q (q (q (w 0x17ac2a6860b02da 0x14dc2c5801103e6 0x43e2c582ed0b3e 0x87c0dc81770c6d) (w 0x1534333864100d6 0xd1c0fb81e30036 0x162c00881f30bd6 0x6e29b86490056)) (q (w 0x162c00d81710399 0x27bc49c860a8037 0x534015c14302d2 0x18b411485b50ada) (w 0x17ac035810f0036 0x19242c5801103e6 0xac316401b8a6e 0xae05d89e702d6))) (q (q (w 0xac2da891507b9 0x7dc00d80090766 0x442c581f30bd6 0x162c34e85370c92) (w 0x243c01a80968023 0x6e2b9843b052a 0x169c2c881670b99 0x27dc36a402b82fe)) (q (w 0x4561888544821f 0x172208bc2f512fd 0x5740ba8183038e 0x17740b581c68253) (w 0x4a4305815d05e2 0x4cc17889ee8267 0x167a094c1290c16 0x5ac0b3862d0336))))) (q (q (q (q (w 0x45a099c5dd13de 0x5a40e641178252 0x4a44bf81170bba 0x4a6095895a822f) (w 0xc4431a80db0615 0xa4c12d81b30aae 0x11da06dc5170522 0xc4400383b50316)) (q (w 0x99c35a819882ef 0x15140d688da82ff 0xc6443681f502fe 0xc442b383a910b6) (w 0x5fe3de81770012 0x5fa0c5c44110b5 0x12c4004835b0c66 0x1ef40bb818b0622))) (q (q (w 0x5dc004804d09de 0xc440c5886d0f7a 0xd2c0bd8150809b 0x13602683110316) (w 0x89c0e181ab0e55 0x11a405e863504c6 0x13400483b504ca 0xc440c5886d0f7a)) (q (w 0x5460c3881c809b 0x2720bbc3410db9 0xe7422f417b898a 0x6419584d682ff) (w 0xdf41c740198f7a 0x18a4114859a830f 0x17644f8816502c2 0xa6c51241658b8a)))) (q (q (q (w 0x6a417f82fc8317 0x56c17b805f0bd6 0x4ac2f2419582ba 0x33c02641998bce) (w 0x6a6295844e833f 0x1aba0e0c0c701c5 0x53a0e1c9f70256 0xe620e2c5d9128e)) (q (w 0x1ba442a84210712 0x68c15685cf08a6 0xc3c1e2850e838f 0x74e0a185ac839b) (w 0xb2044c1430111 0x74c298402d800e 0x766144887c83a7 0x10b20eec5230529))) (q (q (w 0x12fc23f41df8a26 0x4fe003813e83c3 0x78e33782bd04a9 0x232a0f9c5190139) (w 0x174c30641f582ba 0x162c12f41f78a3a 0x5341b883ce83f7 0x83616e84088407)) (q (w 0x91c0d8899f12f9 0x8402c8085049a 0x5bc0b8859f0c16 0x17740ae862d107e) (w 0x24331831f0dd2 0x4cc2da844102ba 0x38c40a421381c6 0x94c41b40e38426)))))))) (q (q (q (q (q (q (q (w 0x57437442138716 0x84c0c88640842f 0x5bc2cf81710c16 0x4410b85dd0c5a) (w 0x84e07186470a22 0x4410982e10139 0x84e07186470a22 0x14bc07582870a19)) (q (w 0x16d410982ad07ba 0x18b40b8816b0c16 0x38c2ee815d042e 0xc7c193800882d7) (w 0x22109c0b3013e 0x3a418f80130ec6 0xf841ee8213101a 0x5ae0b5815d107e))) (q (q (w 0x5740b586e10969 0x5c40cd862c82d7 0x17740b5860b02c6 0xf6a0b1c1330b6a) (w 0xcec19987ed06ea 0x12d420c882f083e 0x1724305862d126e 0x167c0b0816d02de)) (q (w 0x38c09985b502c6 0xa42071c5dd02ba 0x4ce14e83af09d2 0x11ca0b1ca050139) (w 0xbdc021416b831a 0x17aa021c0d7087e 0x10e021818d899e 0x29740c682f70cdd)))) (q (q (q (w 0xc442b34213887e 0x86e30885d88433 0x182a039c07310b1 0x172a110c5dd02e2) (w 0x22113c5ed02e2 0x574045874300a2 0x19bc0398995137e 0x14240d84073887e)) (q (w 0x1ca118c73f1282 0x1ce21f866f0fba 0x187a11dc4cb0bc1 0x1304320423f8982) (w 0xdfc2af811e8493 0x8bc00640fd81fa 0x334010807c801b 0x1ce1228072823f))) (q (q (w 0xa52127c99b0b95 0x97428e86bb01b2 0x96615a81fa81b3 0x272131c25f00b9) (w 0x5cc2e442659362 0x88c316426b8b3e 0xc4400e42238336 0x9be4ad809c84db)) (q (w 0x1ac0a782ed0111 0x17ac356844f0d92 0x5742ee80bb05de 0xbc42da822303a6) (w 0x106427d84528177 0x5740e9c6c5105e 0xbc405d89c90e2a 0xbc405d89c9089e))))) (q (q (q (q (w 0x13ec36240bb82ba 0x74c2274223905e 0x17740b0859e83a7 0x5860ae81d30b92) (w 0x17ac04486ff0389 0x1b8405c82ef05da 0x4422983930bba 0x2ec0b0822901f2)) (q (w 0x2ec0b0894302ba 0x248402080ee82c3 0x57405d80270552 0x16433a831e838b) (w 0x39406e8085011a 0x23618a811d0166 0x1e9a06ec0c701c5 0x5740f281d3838a))) (q (q (w 0x20543ff41e58176 0x23a13bc0090042 0x4dc3e880e50cea 0x9dc016810d027a) (w 0xc5405d81e500ae 0x1ea09bc15d03a6 0x4dc06380af1132 0x1ee0ae80bb03a6)) (q (w 0x6c402b86d71415 0x76209bc0c7015e 0x47608e83dd077e 0x23409089770361) (w 0x47405983dd03b2 0x10418a82a3026e 0x2ec18a82a3026e 0x1e9c03d81c502ba)))) (q (q (q (w 0x1c92020c2ed038a 0x31c075407b819a 0xb4075408d8162 0x2c403d808d0012) (w 0x57405d81b10546 0xb60208247038a 0x10621a8a1f07b9 0xb60b0802d107d)) (q (w 0x1772012c0cd0049 0x1ee316859f02de 0x1ea046c3490add 0xb61788161005a) (w 0x182c2cf81850c59 0x2ee13881b680f7 0x47601686e50656 0x180c2cb81850c49))) (q (q (w 0x41408e83e08243 0xbdc2f5802d02f2 0x34435c815b05ea 0x1f4c27a411d82ba) (w 0xda09bc66311f6 0x26ac2408273012a 0x1974236828f0526 0x1e2431740378372)) (q (w 0x54c18180370c36 0xdf41158951003e 0x2141a282b31142 0x41418f866d010e) (w 0x287c1908127052e 0x1d40778041073e 0x14016878b07c2 0x198c0ad80f30016)))))) (q (q (q (q (q (w 0x133c09b811d0042 0xbd413882f70bd6 0x1f4c0ae80d10d72 0xde00b87d48017) (w 0x17ac267851d0cc1 0xc9c103407585ee 0xc08283e111ae 0x5cc2dd409581a2)) (q (w 0x25408ec4390b22 0x2c01681810b6a 0xc03a880502b6 0xbd417b87d30886) (w 0x2560ae80d1006e 0xf8446b841306a1 0x2541b481ed020a 0xbdc17a8075100a))) (q (q (w 0x574221803702b6 0x2c0688003005a 0xe40f740378fa6 0xda426781ed020a) (w 0xbdc17a815b0bd6 0x344016815d00e2 0x6a201cc7d30016 0xb40058181006e)) (q (w 0x60201bc03902ba 0xb4005803908a6 0x1a9a005c15d006e 0x15c18f81b1064e) (w 0x5743a3403780b2 0xe4229866e8073 0xe6005802d02ba 0xe4038c4530ff9)))) (q (q (q (w 0xe6005802d02ba 0x2c016815d00e1 0x20bc098802480e3 0x2cc01b4025889a) (w 0x8408f80ef01d2 0x1c406680250cde 0x2c016815d0072 0x942298784804b)) (q (w 0x96005802d02ba 0xaa01bc2270be1 0x952015c3010336 0xb40ae866f1492) (w 0x96012833b0016 0xb4012802104f5 0xb401540258016 0x76451e40398016))) (q (q (w 0x2cc2278419105e 0xe406680e9000a 0x334020802502ba 0x94002815d0072) (w 0x33400180e2804b 0x2c012802d0ffa 0x2e4da83548007 0x961d98109080d)) (q (w 0xc012888f0011 0xcfa012c02d0f0a 0x18a424283250fba 0xdc13a84c10d2e) (w 0xb433787fd0052 0x86c03985ea8073 0xe413a84c1099e 0x106c016866f006e))))) (q (q (q (q (w 0x43401280ed0fa2 0xb43c280030012 0x2408680ed0a3a 0x9401687850006) (w 0x2bc40687d08073 0x1ff40128039018e 0x96016866f0f0a 0xb43fe800701b9)) (q (w 0x106110862c8073 0x64c09e80b10411 0x21419988e500a2 0x25ec18f8029010e) (w 0x57402880470692 0xb433787850ffa 0x1f4401487ec80e3 0x4ec13c820e80e7))) (q (q (w 0x2bc1d980ad00e6 0xc0ae80710012 0xb433787850ffa 0xb43c280250cfa) (w 0x1c60fa80258006 0x1ce180822904a9 0x960128071005a 0x9aa038c0cf0d05)) (q (w 0x113c22984150712 0x32c37a85b502ba 0x1d6001811107ba 0x2204ac0030221) (w 0x31e03880ad8006 0x11c1f087fb08a5 0x10e2066c0cb02b6 0x57406380cd127a)))) (q (q (q (w 0x5cc49e8590819f 0x16ec00480cd0b6a 0x1c4001802d019e 0xe9c04a88cb02ba) (w 0x9203ac15d00ea 0x1a8c02d4095818e 0x3bc41680450566 0xc9419b83790886)) (q (w 0x21943ce845f0642 0x11c1d3856f099e 0x56c1ee839100be 0x17ac01680cb084e) (w 0x962022c15d05ee 0x16e17b85eb099e 0x15a420d841d0ab1 0x237402d820d0ba6))) (q (q (w 0x1d40168095008a 0x28ec0ad4045804a 0x1140f681790196 0x5740388003005a) (w 0x94088802500ea 0x97c2ed40258006 0x17ac00184cf0012 0x15412b404585ee)) (q (w 0xa418f836b124e 0x5f42e4405b810e 0xb1a038c02d0c16 0x19d418f83610952) (w 0x133c162805d00b6 0x3cc17b85eb004a 0x56c024803f0096 0x32c0bc804500da))))))) (q (q (q (q (q (q (w 0x16fc16d815d03da 0xb437380710c02 0xfc1628440807f 0x1c430085bf05b6) (w 0x114036815b01e6 0x7b437381790196 0x1cb201fc02d02ba 0x9642b283a90622)) (q (w 0x17ac26785f10636 0xf9c132404585ee 0x1142f185f104b2 0x14740db404585ee) (w 0x22025c5eb0093 0x16e00188510756 0xf041ec83950e0d 0xb3c14b8603123e))) (q (q (w 0x57406c89010372 0xf241874071805a 0x1741d4868d07f2 0x2374345804300e2) (w 0x17ac05c80cb0b6a 0x40c1c8806d00a2 0xb402d800705ee 0x116022803f004a)) (q (w 0x21c04581d70061 0x16e08180b48063 0x108c528835f0061 0x2144036805100b6) (w 0x146001815d0196 0x1b62da804304c5 0xdac038c21105d1 0x27c1f1832102ee)))) (q (q (q (w 0x1b409e81390506 0xc4021800902b2 0xc016815d0b6a 0x9402280510722) (w 0xc601f80590632 0x2b4036c1010ebd 0x21e1c8815d00b2 0x157426781950c09)) (q (w 0x2fc2fa409584ba 0xb543d680950bde 0x24408080af1416 0x1741b2851d0012) (w 0xbdc2f580870e62 0xe44001802d0062 0x164012804500a2 0x1b446e4031807e))) (q (q (w 0x17aa036c15d0012 0xbdc16a87ad012a 0x57404881010136 0xe440018009005a) (w 0x176c1c880ac810f 0xd5c1b0806d010e 0xb402c803106be 0x11402883910006)) (q (w 0x252018c03f004a 0x97409d82d503b6 0xe7c1da809f0a3a 0x40417b83dd0bd6) (w 0xd44016815d0122 0xc0048391004a 0x2043f640598722 0x2446e806d02a2))))) (q (q (q (q (w 0xc016815d00b2 0x9402280510722 0xc42118031007e 0x176a018c045004a) (w 0x24408084cf032a 0x17c400183910012 0xbdc2f5802d0c02 0x172028c03f0062)) (q (w 0x214402d84cf04b2 0xbdc2f580510196 0x57402280310be2 0x1e2018c03f004a) (w 0x24001815d0202 0xb40c080cb0006 0x17417b804a808b 0x4f414180708097))) (q (q (w 0x32c0ad803d0272 0x94025802d0302 0x57401880450206 0x22741384051807e) (w 0x17ac10481b71362 0x4e409e828305ee 0x11c028836b0736 0x574081815b007a)) (q (w 0x11401681810196 0xc4012803f0096 0x8ac270858c808f 0x219419281210b52) (w 0x11c18f879d0cea 0x17c01e81390166 0xbdc08185eb02b6 0x604065815d008a)))) (q (q (q (w 0xfc018804b005a 0xf610b8031804a 0x1e2a01fc223089d 0x16d2022c0cb0da6) (w 0xb401f8045023a 0xf4229815d089e 0xf6018802502ba 0x182c022c1750b91)) (q (w 0xb40ae89310b6a 0xe242bb8031007a 0x24cc01e803102ba 0xb409240318062) (w 0x11e3588031007b 0x954012815d007d 0x960168031008e 0x9401680310081))) (q (q (w 0xb401880411266 0xc603a897e804b 0x94023c1170b69 0xe441c286e68097) (w 0x5f437281c10012 0xb42138a0d06aa 0x12c06580250006 0x9401880250b16)) (q (w 0x274420c82ae8063 0x94016812512fe 0x15a4004404b8062 0x2c29f80391452) (w 0x162c092804b006e 0xc01680250062 0x9601680408007 0x114c01e88cb007d)))))) (q (q (q (q (q (w 0x1af2012c02502ba 0x114a016c64502da 0xbd40124031807e 0x130c00640038006) (w 0x28a417a89d0801b 0xfea012c43f1106 0xbdc2f58039899e 0x10fc5148617004a)) (q (w 0x2bc078403d8006 0x5451d80d4807f 0x12e3ee83de802b 0xfc00a80e70166) (w 0x183c0128085011e 0xaa412680270006 0xf417382e50362 0x4bc078401582ba))) (q (q (w 0x6c41548027002a 0xf40ae82e505ce 0xc5404188ce802b 0x57402b81b10546) (w 0x9e01e801510ee 0x1bdc075898f01a9 0x6c40588a0b1396 0x21dc001815d1396)) (q (w 0xfe013803d002a 0x61c045875311dd 0x5745058141081e 0xab431d83e9004e) (w 0x6c412380030c2e 0x5443b803f0546 0x12c0474051807a 0x91c02880b301ca)))) (q (q (q (w 0x57401f82a30362 0x21dc001860f004a 0xfe013803d002a 0xab415184330399) (w 0x282c07980a9081e 0x29c050861d01d6 0x26c50585f50212 0x9c01f80af00ca)) (q (w 0xc30b815d002a 0x183c04e4015807a 0x16bc00180250086 0x84c04e4015802a) (w 0xc3078025002a 0x170c178803c802b 0xc6c2e84015802a 0x6f42f54025836a))) (q (q (w 0xf6332809c804f 0xf4201fc20306d9 0xeb432740438266 0x10e06280428097) (w 0x197a028c319065d 0x42c040578c1a 0x4a404e405988ba 0x17e121830480b7)) (q (w 0x15b2032c6d10e2d 0x25140f1406d8e8a 0x3f4148407182ba 0x153419c825d053a) (w 0x182c31680ff0a9e 0x1d603285fb0c8e 0x3141ea8373029d 0x185c01b83a101fe))))) (q (q (q (q (w 0x15340a180750006 0x1b4148403780ca 0x153c14e805f04ba 0x1942fd860b0c8e) (w 0x50c01b8071006e 0x3140268616806f 0x3fc0a4806d8172 0xdc2fd82e100e3)) (q (w 0x29403e407580ca 0x11dc1dc88350362 0x223418d84850052 0x29406a40798622) (w 0x14c07880eb0042 0x121c0d882050162 0xc4444680790a8e 0xc0ae87fd1452))) (q (q (w 0x5740f18945024a 0x131c0a1803700ea 0x188c03284cf0bd6 0x14e260821c806f) (w 0x1902031c063086d 0x19241508191006e 0x1d601b89c280cb 0x1d404e80710d5d)) (q (w 0xdc30f8a110bee 0x1d944dc407180ca 0x15ec1d1872080eb 0xddc20880670002) (w 0x30431d83430afa 0x153c03a806d0186 0x1a241c085230a96 0x64d085171372)))) (q (q (q (w 0x19e332806d01b5 0x1942fc87f50322 0x1c400084c101c2 0x19c10e407580ca) (w 0x1d411f8621053a 0x1c403280370002 0x68422088c68003 0x24943b285b30172)) (q (w 0x26e428b866900c6 0x199404e89a10d82 0x19400081c30256 0x13041674001806e) (w 0xdc0008607141a 0x2c0c886288003 0x19401b81430256 0x2e00080030cd2))) (q (q (w 0x1abc00186690079 0x40b8800b006e 0x185c28a81908017 0xdc3038a0d0006) (w 0x6000800b0c12 0x116c2b180fb0b09 0x8d414880c10186 0x167c12e829d0466)) (q (w 0x191c150853b08ce 0x18b424d85fb145e 0xde2c586708017 0xb5c11c81c90d75) (w 0xa7403f84d105b2 0xa8416486b70dfa 0x2e00585fb0c8e 0x162c2fc85110321))))))))) (q (q (q (q (q (q (q (q (w 0x19600580638bee 0xa8429d80530c7d 0xa84384864080cf 0xfa005c0650016) (w 0x314334864707d2 0xc4400085d30c2e 0x32005c62d0016 0x2c305403f80d6)) (q (w 0x172442683e08017 0x43648419064a 0x1c9c2d086c880cb 0x238c3a2811a80e3) (w 0x1cbc1ee8a21077a 0x1f0c18e83a70812 0x1d142e3407180e2 0x3140c583f70b66))) (q (q (w 0x1bf203ac6170bf2 0xfb402140798486 0x185c15080790e8a 0x2c0a1807100ea) (w 0x26241b340438002 0xd9a03ac2431296 0x10c03a87450ca6 0x400580710c2e)) (q (w 0x19c2fc40438286 0x1c6021806280cf 0x1d62e482431295 0x2e41f0832b10ad) (w 0x1d4448829d1202 0x2c03880650002 0xba032c04300ce 0x314376402f8982)))) (q (q (q (w 0x19c032861700c6 0xffc23b40438086 0x18e18884150efe 0x12143db82251101) (w 0x862032c6c9082a 0xc4423183ad0246 0x1f0c03282f880cf 0x872032c0670622)) (q (w 0x191c124829d01b6 0x19a430b80c500ca 0x402183110ba6 0x2e305800b0286) (w 0x11540f14043912e 0xa62032c15d0286 0x1c60018587005e 0x255a017c02f0b61))) (q (q (w 0x5a4038802f0832 0x50c039841900ca 0x400580030b0e 0x2104487402f8086) (w 0xc4401683d30642 0xc30b80c50cd2 0x10642818219073e 0x50c005804300e6)) (q (w 0x19c463802f0002 0x10c039841902ba 0xbc00081430016 0xe0c0fe40018c16) (w 0x3649f800c8017 0xb2c4d186d10439 0x1cbc004402d8002 0x18fc4d88052805f))))) (q (q (q (q (w 0xb600089a3005a 0x872006c1430019 0x44e882e10a2e 0x109c30b402d805a) (w 0x196438817a8087 0x192038c2bb0529 0xb601680010d0e 0x19620a84170ba1)) (q (w 0x7ca039c6af0b31 0xb4502858b005a 0x274289863680eb 0x1fe01680798c8e) (w 0x10e05c80c50085 0x17ec15c88690c8d 0x25fc03f408180fe 0x1fc021814880ff))) (q (q (w 0xb450280750102 0x31430b402d8c16 0x8ec1fa83d280eb 0x221c016407f8646) (w 0x167c4a185b48103 0x5a40a18081024a 0xb6305802d02da 0x206016851d0da9)) (q (w 0x1402041c353020d 0xc2407a408585d6 0x1c62043c91f052e 0x2040438617018a) (w 0x147410e4087805a 0xf82045c02d003e 0x2e4036863d0c86 0x262c029408f8eca)))) (q (q (q (w 0x17ec320801f011e 0x21c045862303f2 0x272029c62d005a 0x7c0f740879232) (w 0x102a045c02d00a6 0x434046408f8efe 0x17444e686ce811b 0x2e4238842b0842)) (q (w 0x174c16e842709ee 0x20601680810116 0x9143e285470a69 0x204037408b8906) (w 0x122a040c02d003e 0x24622789370cf2 0x1ba401883bf0851 0x2e433c83dd089e))) (q (q (w 0x122c0ce8030812b 0x279c5294031812a 0x27e30b80c50137 0xf8422783250d91) (w 0x28604d80b90cf2 0x69422786ad0d91 0x29e3a78616814b 0x92018c031013d)) (q (w 0xc2012c2dd08ca 0x2da018c09f0142 0x23fc29789cb08e2 0x2c2cf82ad0fd2) (w 0x1c8430c85ab0362 0xf743de83e1073e 0x1e6400f86130556 0x26c036863d0172)))))) (q (q (q (q (q (w 0x7c03780310bf6 0xd0c33f83768017 0xe040a4806d0c76 0x145c4d089c31076) (w 0x2c01886890da2 0x10a005c6f10e2e 0x2e04d800b03f6 0xc6156891f038d)) (q (w 0x9b2050c1a308e5 0xc7c054c485112a 0x2b618880670f4a 0x1ba005ca5d0015) (w 0x2c600580af8006 0x2c2059c5230ef5 0x2d6529858b099e 0x2de26480150bc5))) (q (q (w 0x163c2dc839308a1 0x2842d2816702be 0x5600a8626817f 0x1952063c53f0c79) (w 0x25fc05840cb8a46 0x185c06580148163 0x2c06385eb0006 0xa5415d821e818f)) (q (w 0xd1c18f87b70366 0x3140798145011e 0x32e00186170a46 0xa5c05e882701dd) (w 0x6cc14a829304b6 0xd1c18f87b70052 0x802014c311069a 0xc442f580c50196)))) (q (q (q (w 0x2c03380030c2e 0xbbc05880b5018e 0xc4405440cb94ba 0x19c3d2831e8153) (w 0x2a438b80cd8622 0x148c06380cb016a 0xbbc00580030c2e 0x185a054c2ef031a)) (q (w 0x2a42f880030166 0x2a42fb89d10016 0x13c01080088167 0x16f4281831f011a) (w 0xf412989530fa2 0x185c29180b70166 0x1c7c12780b50006 0x17c40b7858f0286))) (q (q (w 0x23a010c0a90016 0xc4406285230052 0x201420182188053 0x19c01486b30246) (w 0x163c001861702ba 0x50c2f8871f02de 0x2d401083110016 0x130c05840298152)) (q (w 0x2a401485eb0bee 0x3344bf80388053 0x84014825312a6 0x2d400186170bd6) (w 0x2c2f8816f0b1e 0x175a010c2ef0152 0xc30b852313a2 0x22410040298016))))) (q (q (q (q (w 0xa617780288073 0x11dc1db8063089d 0x4ac0338031007b 0x13e465812a8063) (w 0xc402780a50e29 0x5740a180290256 0x8405a800b0006 0x1ba4134831e8053)) (q (w 0x103c29e40318f96 0xa40188143129a 0x2c0ae80b50042 0x23140f389ea809f) (w 0x50c417845309d6 0x5740018617018a 0xc402780390f96 0x185c062815d0bd6))) (q (q (w 0xa405a800b0006 0x4aa018c2ef0042 0xa401882ef015a 0x1f32018c021016a) (w 0x17bc0a189b30f72 0x2fc0958a530bea 0x2d401080310052 0x7ba005c00b02ba)) (q (w 0x8600582ef0bca 0x51c02186a5043d 0x14ec2a082c113ce 0x17ac2f28021026a) (w 0x226a010c00b05de 0x3140a281b900e2 0x802014c0030c2e 0xc60018617018a)))) (q (q (q (w 0x17ac267800b03dd 0xb74069403985de 0x1d4213897e809f 0x229431b40718172) (w 0x1c42f5808d8016 0x25fa038c53b057e 0x52429d8075009e 0x13e01c82ef00e2)) (q (w 0x31401c82bf0119 0x18b402780030c2e 0x13a01cc2ef0bd6 0xbbc2f5862d0062) (w 0x25c14940318072 0xd40dc8069052a 0x7fc2b181ea806b 0x51c44d85a90076))) (q (q (w 0x21a01cc0c10186 0x4d201dc0310016 0x294a01cc5eb0072 0x2c2f9803b099a) (w 0x10c2c5803b8062 0x532027c03b12fe 0x279a01ac149006a 0x13e17785eb009e)) (q (w 0x17e400581df0be5 0xc30b80c5003e 0xec01885f1009e 0x126c17780388063) (w 0xe604d800b0be6 0x5242c9819b0111 0x8601080388077 0x15b2027c9390061))))))) (q (q (q (q (q (q (w 0xc4010809b0142 0xc404a803a8043 0x8604f80390042 0x84005800300ad) (w 0x251449c87148073 0xc40a180390142 0x17ba01dc02102ba 0x53c32b807f0052)) (q (w 0x251417785eb10de 0xc40a1803b0072 0x314005860d02ba 0xa601080030c2e) (w 0x13c2e4815f0b69 0x229434c40398042 0x5944fa814f057e 0xe4114886f009e))) (q (q (w 0xc40a182ef0bd6 0xc30b80c50016 0xa44bf80290042 0xc405080468073) (w 0x25fc01c80290042 0x7dc2cc40218052 0x2c0108a1708c2 0x2744138865e8053)) (q (w 0x522010c0210016 0x251201cc0310cf2 0x164c096403b833a 0x1fc32b4047829a) (w 0x13e0018617028a 0x53c02bc86f14a5 0xec02389eb009e 0x50c3a282710ada)))) (q (q (q (w 0x8401480310016 0x844a280308017 0x1bcc00983da8077 0x19ec44283bf130e) (w 0x2e42b686170122 0x2c04481490ae6 0xec01880290042 0x53c4a280568027)) (q (w 0x4c0018617018a 0x22401080310286 0xe2009c0290016 0x574014800b0112) (w 0x7ba005c5950026 0x85417c4013899a 0xa610a85e68043 0x13e2018c21509b5))) (q (q (w 0x85400e4039842a 0xee10a8804803b 0x237a023c21510a5 0x854222404f842a) (w 0x1c610a847480af 0xe9203ac8a90bd5 0x8f42f5407f842a 0x22610a870e810f)) (q (w 0x662046c10b0bd5 0x8541364091842a 0x22e04585ea812b 0xd4204bc0030c2d) (w 0x14601d804700a2 0x177204dc9d104c9 0x17fc04fc00b005a 0x2a6005860a8143))))) (q (q (q (q (w 0x1bf2056c27102c5 0x17ec2ff81b9056e 0x2a404f80ad0c6e 0x27c05d85fe8163) (w 0x241db87c08167 0xa4c12d80b90722 0xcb4082829d0ad6 0x17242cf81b9020a)) (q (w 0x2cc2c5863712fe 0x6140c185b50bfe 0x27c13880a902fa 0x191c31680b102ba) (w 0x190446c81e0816b 0x28405880970c6e 0x4e00986028143 0x5ac34a80450b69))) (q (q (w 0x284059897f0152 0x191c05a809f0162 0x114138810e808b 0x2862ff866e813f) (w 0x116022801f0159 0x181a056c5ff0b95 0x2c63048601100e 0x2c02280010bb9)) (q (w 0x133c01b40b38bfe 0x67c03f40378166 0x1fe1888019009a 0x3241e78321008d) (w 0x2c05840b38172 0x2c414e864a8163 0x17742ff807f0c2e 0x2c0228001006e)))) (q (q (q (w 0x99c08a40b18c8e 0x12141db801d035a 0xc4403380cd08ee 0x2c00085dd0bfe) (w 0x2d44bf81b6816b 0x17742ff89b10162 0x11401b800b0002 0x127445d844a8163)) (q (w 0xc7c3db8329037e 0x1ec401d8009068e 0x2d423b83b700c6 0x1fc058812b00ce) (w 0x2c00085dd0bfe 0x18e01b80450622 0xcf431a81d10039 0x73c0d8401d8622))) (q (q (w 0x2cc077807d0566 0x1f4217863480fb 0xc440c183e90b6a 0x18b400e809702ba) (w 0x17fc05480631362 0xdc00580010bba 0x17fa00ec647008a 0x2c00085dd03d2)) (q (w 0xdc00e80b512fe 0x2d401e4001808a 0xc000812b00ce 0x11401b806302ba) (w 0x7628e86d50003 0x133c00e40378492 0x120c118845e803b 0x14742ee881f0b6a)))))) (q (q (q (q (q (w 0x17ec12e8045006e 0xf62ff80010152 0x18e48f881b02a9 0x5fa00ec01d0079) (w 0x120c04981cb0496 0x740228001006e 0x4fc03b8008803b 0x127c2028285002e)) (q (w 0x73c01381a70942 0x22740d8806300ea 0x247c00580870396 0x2c28f801f036e) (w 0x117c1e4844b0726 0x113c39f891f0502 0x120c00e85270482 0x114000851d006e))) (q (q (w 0x5c0c4805e802f 0x247c22782970152 0x2c01b84830a4e 0x5e000801d008a) (w 0xdc2418527089d 0x400e801702ba 0x1a440404017808a 0x7600585ed0be2)) (q (w 0x9e000801f0439 0x23430b85230492 0x2c02280170c16 0x14c3b2823e806f) (w 0x1b4005860b006e 0x11400b85dd003a 0xde0058056803b 0x20401384d30c51)))) (q (q (q (w 0x1b400e84cf006e 0x11400b800b0bba 0x1ba013c5ff003b 0x74013807f099e) (w 0x1140008017003e 0xa5c48785dc803b 0xe429981b30bfe 0xd1c18f84890f6e)) (q (w 0x9430b87390046 0xc4400e812b00ce 0x7600b80450002 0x10200fc4bb009d) (w 0x9e2ff801d0016 0x4ac2ff88cb0249 0x740ae800b004e 0x23a013c045002e))) (q (q (w 0x7a01bc34d0226 0xc7c24480950356 0x19c01b803b068e 0x6bc3ac401f8622) (w 0x15c41dc8267063a 0x14201bc3110432 0xc4401b8005000e 0x1400f8020800b)) (q (w 0x2c00e8003004e 0x1600b80450002 0x108418f83330105 0xb0c285849d0376) (w 0x5c18880050906 0x7ea000c0450002 0x86a002c0010d5e 0x5425e86290bfe))))) (q (q (q (q (w 0x5e014809c800f 0x1662003c007015d 0x4039401d8002 0x2c04085dc803f) (w 0x17fc2a7809f0152 0x1662010c62d003e 0x8400080278052 0x44ee828a806f)) (q (w 0xdc01080a9045e 0x5c00340218c82 0x148c00089d10016 0x26a003c021012e) (w 0x435780178002 0x167c45e85de8043 0x153c00089570bba 0x174225837d0bfe))) (q (q (w 0x148c30b8271004a 0x840028007003e 0x16d414d8236806f 0xe6054801f006e) (w 0xf2c1ee80991115 0xe41c484210752 0x9402e844b006e 0x17fc29182710c2e)) (q (w 0x1c0028021003e 0x26c44d286f8803f 0x7c000800b005a 0x7c01486d48043) (w 0x1772016c0210002 0x255c0cb886f07fa 0x9402e844f003e 0x1c010800504e2)))) (q (q (q (w 0x8601685230c2e 0x7c016c56d13cd 0x7a010c5dd0042 0x182a013c001004e) (w 0x6242c68243060e 0x9402e844f031e 0x148c13889b10c2e 0x2c00f8021004e)) (q (w 0x27440578007000a 0x1600086af0002 0x1400580550bd9 0x2b2003c00113a2) (w 0x741f285f10102 0x1c00280450016 0xc04580a0803f 0x11400581fb003e))) (q (q (w 0xac2001c017000a 0x12e40ea836f0f16 0x172c07a891f0e7e 0xf9430b85f10102) (w 0x1c005801d0a46 0x14001807106c6 0x760008017008a 0x163c00fc78f0a69)) (q (w 0x17c446e8185010a 0xd8c00384830016 0x114002800300e2 0x8600e8001002e) (w 0x60c12580630b69 0x12bc44e862d00f6 0x7400a80210eea 0x2c001807108ae)))))))) (q (q (q (q (q (q (w 0x5c0228001000a 0x1c042254003800e 0x40fd848f0dc6 0xc0028045002e) (w 0xc00082e08007 0xb741f9844a8003 0x1602e84e48007 0x2003c2b50001)) (q (w 0x464000400b85da 0x5e31c8000802b 0x200ec2f50001 0x984000402185c6) (w 0x9e3a88000804b 0x201bc1f10001 0x1c00d40398156 0x63a080008037))) (q (q (w 0x182a003c0070069 0x28c0174035853a 0x12944c2402f85ba 0x154416e802f0a1e) (w 0x66c153402f8a0e 0x2324396403b824a 0x37c212403d85ba 0x13b401e852b08a6)) (q (w 0xe00182dd084e 0x49405281c70e29 0x5a01ec15d1196 0x4436c40458092) (w 0x1142ee801700d6 0x116005860a8023 0x1802024c1b7002d 0x27f4342400d801a)))) (q (q (q (w 0x167a027c38113ce 0x104028c5b50452 0x5a40b682fb0022 0x146c3398011008a) (w 0x5c2678011012e 0x1c400b40118bba 0x4600e80108083 0x25401184890fb5)) (q (w 0xc4400b804b0e72 0x5a011c0110256 0x1ff4016c5dd005a 0x114015802c808b) (w 0x194106402b803a 0x44002402d8022 0x11606d8646800b 0x5a015c00b0055))) (q (q (w 0x16a025c011000e 0x9c48a403d807a 0x4401582dd084e 0x185c0628000804f) (w 0x1904027801680a7 0x177400b8641001a 0x12a006c5dd00a6 0x13e301804b818a)) (q (w 0x1a02aca010099 0x185a02bc617018a 0xc400b404b8096 0xd3c2cf40318022) (w 0x133c00b81b11142 0xc41f78941002e 0x182c008802b0a5a 0x2412018c053001a))))) (q (q (q (q (w 0xc42ee405b9142 0x121c42786348063 0x81405e81b104b6 0x6405c804707ae) (w 0xc4401b8017009a 0x3400b80a70022 0x15433440198062 0x4401880170032)) (q (w 0xcc02c846e8033 0xf8433183210012 0x1104019c49b063e 0xd7201bc0110056) (w 0xdc25884dd08fa 0x19ac01940378022 0xce008802b0882 0x30431b8251006d))) (q (q (w 0x2e422087dd0186 0x167c008866b13ce 0x5c4a7829d0c9a 0x5c25884e2806f) (w 0x1f7401b887f0066 0x2e406080c30882 0x193403589e70b3e 0x440e0894f0c6e)) (q (w 0x133c323829d0056 0x5c33581b7002e 0x64006860b00a6 0x5a006c5dd0062) (w 0x34015822912de 0x167a00cc0270c2e 0x190411788fd1156 0x253c2a680110b46)))) (q (q (q (w 0x9e01180170056 0x9c02580230009 0x182c01186370a96 0x8c0098016804f) (w 0x4e0068019004e 0x8bc04886510139 0x1400b80110c82 0x9c0298023000b)) (q (w 0x4e009800d0032 0x5c02e84e50415 0x6409580530022 0x182c009800d0022) (w 0x177444b800d8bba 0x362ee800d0076 0x3a004c0150011 0x10c000400f89a6))) (q (q (w 0x1c31b40018022 0x7a003c0170022 0xac0088483010a 0x5c01f86408027) (w 0x664c5821c802b 0x155200ac0150c15 0xdbc3ee83dd10de 0x5c247873f0106)) (q (w 0x2240a6401f8022 0x262c062801304de 0x54020801f0c2e 0x4e000800d002e) (w 0x256c00b800f0c81 0x3e00680010c16 0x9ba00ac89f0139 0x4c00680170db6)))))) (q (q (q (w 0x55c02d401f8002 0x8e00b85c101ee 0x1c6c0a5891b1209 0x4400b805d00d6) (w 0x8601085530056 0x8a013c28d0299 0x154c29081b10042 0x182c00f89ad0eee)) (q (w 0x940158941096e 0x4c230800f0022 0x13a007c001001a 0x3c30b898b043a) (w 0x5c00986db12b6 0x3e2ee8001001a 0x12200fc0350c8d 0x26c4006800112b6))) (q (q (w 0x177444b85dd001e 0xb42a480088003 0x264ad80390022 0x185c062844700a1) (w 0xac06b80170012 0x34305895b0002 0x1184001895a8013 0x400880570022)) (q (w 0x3400486370a96 0xbc053400f802e 0x256c0048461001e 0x17740068011002e) (w 0x13 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033958558),(1,616563661137688969721138102386),(2,569520428192377006476495159327),(3,1035892787628990486),(4,105563720474656),(5,193),(6,15772156062),(8,115),(9,9187518985784999018527),(10,1035933475599663168),(11,46),(12,117655932354625),(13,292188306867113385013241102342),(14,159),(15,16644571193),(19,4390617849909079171086),(20,131957099716655),(21,152),(30,5050914272351890747306441249243169),(34,9150625459701476163606),(60,136354877882478),(75,704545),(78,8188248174),(124,8302003195060381950066),(146,105563720744993),(219,8188248111),(238,47832111562774),(683,15704932475),(774,15436791927),(876,117649891909646),(877,128658296397871),(930,132506251927705),(1011,1035907082286850064),(1154,126453501845520),(1240,2031735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x3e00b86db00f1 0x68407c84cf0031 0xac0048011002e 0x240db40198002) (w 0x4e00989b1002e 0x5200cc0190c15 0x5c00986db0012 0x440014015801a)) (q (w 0x183406280068007 0x118400080030c2e 0x2001c00d0026 0xc00a8009000a) (w 0x8b401340038026 0x6a002c90500c2 0x18403487e7018a 0x1400186170db2))) (q (q (w 0x4c0088019002a 0x340074003802e 0x177400480130006 0xa4291803c8007) (w 0x401581250e8a 0xc04b800d002e 0x7c02240058022 0x25c291809d0022)) (q (w 0xc09287450052 0x3400b80010056 0xc04b80c5000a 0x96c0dc81dc800b) (w 0x3400b85570c6e 0x140018097018a 0x1d140148523013a 0x34000802b024a)))) (q (w 0x177400b8003012e 0xb003a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h62 h91 h95 h97 h103 h108 h114 h126 h184
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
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
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u27 := (R (R (R Z4049 u62 62) u91 91) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u39 := (R (R (R Z4113 u62 62) u103 103) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1081 18),Z2309,Z4070⟩,⟨Z380,(R u82 Z1329 82),Z2654,Z380⟩,⟨Z645,(R (R Z1627 u31 31) u160 160),Z2969,Z645⟩,⟨Z795,(R u39 Z2019 39),Z3774,Z795⟩⟩,⟨⟨Z172,Z1156,Z2370,Z4131⟩,⟨(R u65 Z443 65),Z1413,Z2733,(R u65 Z443 65)⟩,⟨Z670,Z1746,(R u63 (R u27 Z3036 27) 63),Z670⟩,⟨Z821,Z2076,Z3918,Z821⟩⟩,⟨⟨(R u65 Z227 65),Z1214,(R Z2456 u176 176),(R (R Z4164 u62 62) u126 126)⟩,⟨(R u27 Z524 27),Z1467,(R u63 (R u39 Z2814 39) 63),(R u27 Z524 27)⟩,⟨Z723,Z1852,(R u63 Z3140 63),Z723⟩,⟨Z962,(R u98 Z2151 98),Z3955,Z962⟩⟩,⟨⟨Z308,Z1268,(R (R (R Z2537 u81 81) u97 97) u114 114),Z308⟩,⟨Z599,Z1532,(R (R Z2910 u119 119) u128 128),Z599⟩,⟨Z779,(R u98 Z1943 98),Z3318,Z779⟩,⟨Z1021,(R (R (R Z2221 u108 108) u111 111) u123 123),Z4024,Z1021⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1113 82),(R (R Z2325 u111 111) u125 125),Z4077⟩,⟨Z402,Z1337,Z2681,Z402⟩,⟨Z651,(R (R Z1631 u31 31) u160 160),Z3007,Z651⟩,⟨Z807,Z2052,Z3896,Z807⟩⟩,⟨⟨Z185,(R Z1178 u119 119),(R Z2380 u126 126),Z4137⟩,⟨(R u65 Z450 65),Z1437,(R (R Z2750 u119 119) u125 125),(R u65 Z450 65)⟩,⟨Z703,Z1782,(R Z3096 u188 188),Z703⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2093,Z3929,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z237 65),Z1223,Z2476,(R u65 Z237 65)⟩,⟨Z543,(R (R Z1473 u31 31) u157 157),(R u63 Z2821 63),Z543⟩,⟨(R (R Z747 u31 31) u143 143),Z1887,(R u63 Z3235 63),(R (R Z747 u31 31) u143 143)⟩,⟨(R u18 Z971 18),(R u98 Z2163 98),(R (R Z3960 u62 62) u126 126),(R u18 Z971 18)⟩⟩,⟨⟨Z317,(R (R Z1283 u81 81) u91 91),(R Z2615 u179 179),Z317⟩,⟨(R Z613 u108 108),(R Z1548 u126 126),Z2922,(R Z613 u108 108)⟩,⟨Z783,(R u98 Z1950 98),Z3489,Z783⟩,⟨Z1038,Z2229,Z4030,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1120 82),Z2330,Z4120⟩,⟨Z406,(R (R (R u27 Z1364 27) u31 31) u155 155),Z2691,Z406⟩,⟨Z657,(R u95 Z1638 95),(R u63 Z3019 63),Z657⟩,⟨Z813,Z2056,Z3903,Z813⟩⟩,⟨⟨(R Z191 u66 66),Z1192,(R u63 Z2392 63),Z4154⟩,⟨Z497,(R Z1441 u91 91),Z2782,Z497⟩,⟨Z715,(R (R Z1795 u97 97) u103 103),(R (R Z3121 u108 108) u123 123),Z715⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2102,Z3936,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z275,Z1227,(R (R Z2485 u111 111) u128 128),Z275⟩,⟨Z556,(R u95 Z1487 95),Z2859,Z556⟩,⟨Z751,(R (R Z1900 u97 97) u103 103),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z751⟩,⟨(R u82 Z999 82),(R Z2193 u171 171),Z3971,(R u82 Z999 82)⟩⟩,⟨⟨Z331,(R u18 Z1290 18),Z2623,Z331⟩,⟨(R Z617 u108 108),(R u127 (R u95 Z1589 95) 127),Z2947,(R Z617 u108 108)⟩,⟨Z787,(R u39 Z1965 39),Z3560,Z787⟩,⟨Z1058,Z2242,Z4056,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1151 u31 31) u151 151),Z2359,Z4124⟩,⟨(R u65 Z434 65),(R u27 Z1395 27),(R Z2699 u114 114),(R u65 Z434 65)⟩,⟨Z664,(R u98 Z1735 98),(R u63 Z3029 63),Z664⟩,⟨Z817,(R Z2060 u103 103),Z3913,Z817⟩⟩,⟨⟨(R u1 Z207 1),Z1205,(R u63 (R u39 Z2399 39) 63),Z4158⟩,⟨Z512,Z1457,(R (R Z2804 u114 114) u126 126),Z512⟩,⟨Z719,(R u98 Z1837 98),(R u63 Z3136 63),Z719⟩,⟨(R u27 Z935 27),(R Z2112 u97 97),Z3945,(R u27 Z935 27)⟩⟩,⟨⟨Z288,Z1231,Z2499,Z288⟩,⟨Z571,Z1502,(R (R Z2906 u119 119) u128 128),Z571⟩,⟨(R u95 Z764 95),(R u98 Z1936 98),(R u63 Z3272 63),(R u95 Z764 95)⟩,⟨(R u82 Z1009 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3977,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z349 u103 103),(R u82 Z1319 82),(R (R Z2645 u119 119) u123 123),(R Z349 u103 103)⟩,⟨Z628,(R u95 (R Z1600 u91 91) 95),(R (R Z2960 u123 123) u125 125),Z628⟩,⟨Z791,(R (R u39 Z1983 39) u167 167),Z3704,Z791⟩,⟨(R Z1070 u81 81),(R Z2299 u173 173),Z4063,(R Z1070 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1103 82),Z2320,Z4073⟩,⟨Z391,(R u82 Z1331 82),Z2678,Z391⟩,⟨Z646,(R (R Z1628 u31 31) u160 160),Z2994,Z646⟩,⟨Z796,(R u39 Z2020 39),Z3866,Z796⟩⟩,⟨⟨Z175,(R u95 Z1157 95),(R Z2376 u126 126),(R (R Z4132 u62 62) u126 126)⟩,⟨(R u65 Z446 65),Z1432,Z2736,(R u65 Z446 65)⟩,⟨Z698,(R u39 Z1763 39),(R u63 (R u27 Z3037 27) 63),Z698⟩,⟨Z822,(R Z2088 u33 33),Z3919,Z822⟩⟩,⟨⟨(R u65 Z231 65),Z1215,(R Z2458 u176 176),Z4165⟩,⟨(R u27 Z529 27),(R (R Z1469 u31 31) u157 157),(R u63 Z2815 63),(R u27 Z529 27)⟩,⟨Z724,(R u39 Z1866 39),(R u63 Z3232 63),Z724⟩,⟨(R (R Z964 u81 81) u91 91),(R u98 Z2152 98),Z3956,(R (R Z964 u81 81) u91 91)⟩⟩,⟨⟨(R u39 Z309 39),Z1271,(R (R (R Z2538 u81 81) u97 97) u114 114),(R u39 Z309 39)⟩,⟨Z603,Z1534,(R Z2911 u128 128),Z603⟩,⟨Z780,(R u98 Z1944 98),Z3325,Z780⟩,⟨Z1023,(R (R Z2222 u111 111) u123 123),Z4025,Z1023⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1114 82),(R (R Z2326 u111 111) u125 125),(R (R Z4078 u62 62) u126 126)⟩,⟨Z403,(R u27 Z1350 27),Z2682,Z403⟩,⟨Z652,(R u95 Z1633 95),(R (R Z3012 u114 114) u126 126),Z652⟩,⟨Z808,Z2053,Z3897,Z808⟩⟩,⟨⟨Z186,Z1182,(R Z2381 u126 126),Z4139⟩,⟨(R u65 Z452 65),Z1438,(R Z2751 u125 125),(R u65 Z452 65)⟩,⟨Z704,Z1792,(R (R (R Z3118 u108 108) u123 123) u128 128),Z704⟩,⟨(R u82 Z906 82),Z2094,Z3930,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1224,(R (R (R Z2482 u108 108) u111 111) u128 128),(R u65 Z238 65)⟩,⟨Z545,(R u95 Z1475 95),(R u63 (R u39 Z2823 39) 63),Z545⟩,⟨(R (R Z748 u31 31) u143 143),Z1888,(R u63 Z3237 63),(R (R Z748 u31 31) u143 143)⟩,⟨(R u18 Z972 18),(R Z2166 u108 108),Z3965,(R u18 Z972 18)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z1285 u81 81) u91 91),(R Z2616 u179 179),(R u39 Z320 39)⟩,⟨(R Z614 u108 108),(R Z1551 u126 126),(R Z2934 u185 185),(R Z614 u108 108)⟩,⟨Z784,Z1955,Z3495,Z784⟩,⟨(R Z1048 u17 17),Z2230,(R (R Z4033 u62 62) u126 126),(R Z1048 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1121 82),Z2331,Z4121⟩,⟨(R u1 Z417 1),(R (R (R u27 Z1366 27) u31 31) u155 155),Z2692,(R u1 Z417 1)⟩,⟨Z659,(R u95 Z1640 95),(R u63 Z3023 63),Z659⟩,⟨Z814,Z2057,Z3908,Z814⟩⟩,⟨⟨Z194,Z1196,(R u63 Z2394 63),Z4155⟩,⟨Z498,(R Z1442 u91 91),Z2783,Z498⟩,⟨Z716,(R u98 Z1826 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z716⟩,⟨Z917,Z2103,Z3938,Z917⟩⟩,⟨⟨Z281,Z1228,(R (R (R Z2486 u108 108) u111 111) u128 128),Z281⟩,⟨(R Z559 u91 91),(R Z1498 u125 125),Z2897,(R Z559 u91 91)⟩,⟨(R u95 Z753 95),(R (R Z1901 u97 97) u103 103),(R u63 Z3269 63),(R u95 Z753 95)⟩,⟨(R u82 Z1000 82),(R Z2195 u171 171),Z3972,(R u82 Z1000 82)⟩⟩,⟨⟨Z332,(R u18 Z1293 18),(R (R Z2641 u119 119) u123 123),Z332⟩,⟨Z618,(R u127 (R u95 Z1594 95) 127),Z2948,Z618⟩,⟨Z788,(R u39 Z1974 39),Z3613,Z788⟩,⟨Z1064,Z2276,Z4059,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1153 u31 31) u151 151),Z2362,Z4127⟩,⟨(R u65 Z437 65),(R u27 Z1400 27),Z2700,(R u65 Z437 65)⟩,⟨Z665,(R u98 Z1736 98),(R u63 Z3030 63),Z665⟩,⟨Z818,(R Z2061 u103 103),Z3914,Z818⟩⟩,⟨⟨(R u1 Z211 1),Z1210,(R u63 Z2401 63),Z4160⟩,⟨(R u27 Z518 27),Z1464,(R (R Z2805 u114 114) u126 126),(R u27 Z518 27)⟩,⟨Z720,(R u98 Z1838 98),(R u63 Z3137 63),Z720⟩,⟨Z949,(R Z2115 u97 97),Z3946,Z949⟩⟩,⟨⟨(R Z296 u66 66),Z1235,(R (R (R Z2511 u17 17) u33 33) u50 50),(R Z296 u66 66)⟩,⟨Z593,Z1503,(R (R Z2907 u119 119) u128 128),Z593⟩,⟨(R Z772 u111 111),(R u98 Z1937 98),(R u63 Z3273 63),(R Z772 u111 111)⟩,⟨(R u82 Z1010 82),(R (R Z2218 u108 108) u111 111),Z3979,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z350 u103 103),(R u82 Z1322 82),(R (R Z2646 u119 119) u123 123),(R Z350 u103 103)⟩,⟨Z632,Z1606,(R (R Z2961 u123 123) u125 125),Z632⟩,⟨Z792,(R (R u39 Z1984 39) u167 167),Z3706,Z792⟩,⟨(R Z1071 u81 81),(R Z2300 u173 173),(R (R Z4064 u62 62) u126 126),(R Z1071 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1107 82),(R (R Z2323 u111 111) u125 125),Z4074⟩,⟨Z400,(R u82 Z1332 82),Z2679,Z400⟩,⟨Z648,(R (R Z1629 u31 31) u160 160),Z2995,Z648⟩,⟨Z797,(R u39 Z2021 39),Z3868,Z797⟩⟩,⟨⟨Z176,(R u95 Z1160 95),(R Z2378 u126 126),Z4135⟩,⟨(R u65 Z447 65),Z1433,(R (R Z2747 u119 119) u125 125),(R u65 Z447 65)⟩,⟨Z701,Z1780,(R Z3093 u188 188),Z701⟩,⟨Z823,(R Z2089 u33 33),Z3924,Z823⟩⟩,⟨⟨(R u65 Z232 65),Z1218,(R Z2459 u176 176),(R (R Z4166 u62 62) u126 126)⟩,⟨(R u27 Z531 27),(R (R Z1470 u31 31) u157 157),(R u63 Z2817 63),(R u27 Z531 27)⟩,⟨Z726,(R Z1877 u33 33),(R u63 Z3233 63),Z726⟩,⟨(R (R Z967 u81 81) u91 91),(R u98 Z2160 98),Z3957,(R (R Z967 u81 81) u91 91)⟩⟩,⟨⟨(R u39 Z310 39),Z1280,(R (R (R Z2539 u81 81) u97 97) u114 114),(R u39 Z310 39)⟩,⟨Z605,Z1538,Z2912,Z605⟩,⟨Z781,(R u98 Z1948 98),Z3327,Z781⟩,⟨Z1025,Z2224,Z4028,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1115 82),(R (R Z2328 u111 111) u125 125),Z4118⟩,⟨Z404,(R u27 Z1351 27),Z2683,Z404⟩,⟨Z653,(R u95 Z1635 95),(R (R Z3016 u114 114) u126 126),Z653⟩,⟨Z810,Z2054,Z3900,Z810⟩⟩,⟨⟨Z187,Z1190,(R u63 Z2388 63),(R (R Z4140 u62 62) u126 126)⟩,⟨Z455,Z1439,(R (R Z2752 u119 119) u125 125),Z455⟩,⟨Z713,(R (R Z1793 u97 97) u103 103),(R (R Z3119 u123 123) u128 128),Z713⟩,⟨(R u82 Z907 82),Z2096,Z3931,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1225,(R (R Z2483 u108 108) u111 111),(R u65 Z239 65)⟩,⟨Z547,(R u95 Z1484 95),(R u63 Z2824 63),Z547⟩,⟨(R (R Z749 u31 31) u143 143),Z1898,(R u63 Z3238 63),(R (R Z749 u31 31) u143 143)⟩,⟨(R u82 Z997 82),Z2170,Z3966,(R u82 Z997 82)⟩⟩,⟨⟨Z328,(R Z1286 u81 81),(R Z2619 u179 179),Z328⟩,⟨(R Z615 u108 108),(R u127 (R u95 Z1583 95) 127),(R Z2938 u185 185),(R Z615 u108 108)⟩,⟨Z785,(R u39 Z1961 39),Z3524,Z785⟩,⟨Z1053,Z2233,Z4050,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1129,Z2356,Z4122⟩,⟨(R u1 Z420 1),(R (R (R u27 Z1367 27) u31 31) u155 155),(R Z2696 u114 114),(R u1 Z420 1)⟩,⟨Z660,(R Z1658 u128 128),(R u63 Z3024 63),Z660⟩,⟨Z815,(R Z2058 u103 103),Z3909,Z815⟩⟩,⟨⟨(R u1 Z205 1),Z1199,(R u63 (R u39 Z2396 39) 63),Z4156⟩,⟨(R Z509 u66 66),Z1447,Z2789,(R Z509 u66 66)⟩,⟨Z717,(R u98 Z1828 98),(R (R Z3123 u108 108) u128 128),Z717⟩,⟨(R u27 Z922 27),Z2106,(R (R Z3939 u62 62) u126 126),(R u27 Z922 27)⟩⟩,⟨⟨Z282,Z1229,(R (R Z2487 u108 108) u128 128),Z282⟩,⟨(R Z564 u91 91),Z1500,Z2901,(R Z564 u91 91)⟩,⟨(R u95 Z756 95),(R u34 Z1910 34),(R u63 Z3270 63),(R u95 Z756 95)⟩,⟨(R u82 Z1007 82),(R Z2196 u171 171),Z3975,(R u82 Z1007 82)⟩⟩,⟨⟨Z343,(R u18 Z1299 18),(R (R Z2642 u119 119) u123 123),Z343⟩,⟨Z621,(R u127 (R u95 Z1595 95) 127),Z2958,Z621⟩,⟨Z789,(R (R u39 Z1979 39) u167 167),Z3632,Z789⟩,⟨Z1065,Z2294,Z4060,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1154 u31 31) u151 151),Z2364,Z4128⟩,⟨(R u65 Z440 65),(R u27 Z1401 27),(R Z2722 u181 181),(R u65 Z440 65)⟩,⟨Z667,(R u98 Z1739 98),(R u63 (R u27 Z3031 27) 63),Z667⟩,⟨Z819,(R Z2062 u103 103),Z3916,Z819⟩⟩,⟨⟨(R u65 Z221 65),Z1212,(R u63 (R u39 Z2402 39) 63),(R (R Z4161 u62 62) u126 126)⟩,⟨Z519,Z1465,(R u63 Z2808 63),Z519⟩,⟨Z721,(R u98 Z1841 98),(R u63 Z3138 63),Z721⟩,⟨Z950,(R u34 Z2119 34),Z3951,Z950⟩⟩,⟨⟨(R Z299 u66 66),(R u27 Z1248 27),(R (R (R Z2513 u17 17) u33 33) u50 50),(R Z299 u66 66)⟩,⟨Z594,Z1528,(R Z2908 u119 119),Z594⟩,⟨Z777,(R u98 Z1938 98),(R u63 Z3274 63),Z777⟩,⟨(R u82 Z1011 82),(R (R (R Z2219 u108 108) u111 111) u123 123),(R (R Z3980 u62 62) u126 126),(R u82 Z1011 82)⟩⟩,⟨⟨(R Z351 u103 103),(R u82 Z1323 82),Z2647,(R Z351 u103 103)⟩,⟨Z633,Z1620,(R (R Z2964 u123 123) u125 125),Z633⟩,⟨Z793,Z2011,Z3756,Z793⟩,⟨(R Z1072 u81 81),(R Z2302 u173 173),Z4068,(R Z1072 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1109 82),(R Z2324 u111 111),Z4075⟩,⟨Z401,(R u82 Z1334 82),Z2680,Z401⟩,⟨Z650,(R (R Z1630 u31 31) u160 160),Z3001,Z650⟩,⟨Z805,Z2051,Z3895,Z805⟩⟩,⟨⟨Z184,(R u95 Z1166 95),(R Z2379 u126 126),Z4136⟩,⟨(R u65 Z449 65),Z1436,(R (R Z2748 u119 119) u125 125),(R u65 Z449 65)⟩,⟨Z702,Z1781,(R Z3094 u188 188),Z702⟩,⟨Z824,Z2091,Z3925,Z824⟩⟩,⟨⟨(R u65 Z233 65),Z1222,(R Z2460 u176 176),(R (R Z4167 u62 62) u126 126)⟩,⟨Z542,(R (R Z1471 u31 31) u157 157),(R u63 (R u39 Z2820 39) 63),Z542⟩,⟨Z735,Z1886,(R u63 Z3234 63),Z735⟩,⟨(R (R Z969 u81 81) u91 91),(R u98 Z2161 98),Z3959,(R (R Z969 u81 81) u91 91)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z1282 u81 81) u91 91),Z2594,(R u39 Z315 39)⟩,⟨Z612,Z1540,Z2919,Z612⟩,⟨Z782,(R u98 Z1949 98),Z3488,Z782⟩,⟨Z1037,Z2228,Z4029,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1119 82),Z2329,Z4119⟩,⟨Z405,(R (R (R u27 Z1363 27) u31 31) u155 155),Z2690,Z405⟩,⟨Z654,(R u95 Z1637 95),(R (R Z3017 u114 114) u126 126),Z654⟩,⟨Z812,Z2055,Z3902,Z812⟩⟩,⟨⟨(R Z190 u66 66),Z1191,(R u63 (R u39 Z2390 39) 63),Z4153⟩,⟨Z486,Z1440,Z2753,Z486⟩,⟨Z714,(R (R Z1794 u97 97) u103 103),(R (R (R Z3120 u108 108) u123 123) u128 128),Z714⟩,⟨(R u82 Z910 82),Z2100,Z3935,(R u82 Z910 82)⟩⟩,⟨⟨Z244,Z1226,(R (R (R Z2484 u108 108) u111 111) u128 128),Z244⟩,⟨Z551,(R u95 Z1485 95),(R u63 (R u39 Z2826 39) 63),Z551⟩,⟨(R (R Z750 u31 31) u143 143),(R (R Z1899 u97 97) u103 103),(R u63 Z3241 63),(R (R Z750 u31 31) u143 143)⟩,⟨(R u82 Z998 82),(R Z2191 u171 171),Z3970,(R u82 Z998 82)⟩⟩,⟨⟨Z329,(R (R Z1287 u81 81) u91 91),(R Z2620 u179 179),Z329⟩,⟨(R Z616 u108 108),(R u127 (R u95 Z1588 95) 127),Z2946,(R Z616 u108 108)⟩,⟨Z786,(R u39 Z1962 39),Z3546,Z786⟩,⟨Z1057,Z2240,Z4055,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1130,Z2357,(R (R Z4123 u62 62) u126 126)⟩,⟨(R u1 Z423 1),Z1394,(R Z2697 u114 114),(R u1 Z423 1)⟩,⟨Z663,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R u27 Z3025 27) 63),Z663⟩,⟨Z816,(R Z2059 u103 103),Z3912,Z816⟩⟩,⟨⟨(R u1 Z206 1),Z1202,(R u63 Z2398 63),(R (R Z4157 u62 62) u126 126)⟩,⟨(R Z510 u66 66),Z1454,Z2795,(R Z510 u66 66)⟩,⟨Z718,(R u98 Z1829 98),(R u63 Z3135 63),Z718⟩,⟨(R u27 Z934 27),Z2109,Z3940,(R u27 Z934 27)⟩⟩,⟨⟨Z287,Z1230,Z2488,Z287⟩,⟨Z565,Z1501,Z2904,Z565⟩,⟨(R u95 Z762 95),(R u98 Z1932 98),(R u63 Z3271 63),(R u95 Z762 95)⟩,⟨(R u82 Z1008 82),Z2211,Z3976,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z348 u103 103),(R u82 Z1316 82),(R Z2644 u123 123),(R Z348 u103 103)⟩,⟨Z622,(R u127 (R u95 Z1599 95) 127),(R (R Z2959 u123 123) u125 125),Z622⟩,⟨Z790,(R (R u39 Z1982 39) u167 167),Z3661,Z790⟩,⟨Z1069,(R Z2297 u173 173),Z4061,Z1069⟩⟩⟩,⟨⟨⟨Z139,(R (R Z1155 u31 31) u151 151),Z2368,Z4129⟩,⟨(R u65 Z441 65),(R u27 Z1404 27),Z2732,(R u65 Z441 65)⟩,⟨Z668,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3035 63),Z668⟩,⟨Z820,Z2064,(R (R Z3917 u62 62) u126 126),Z820⟩⟩,⟨⟨(R u65 Z225 65),Z1213,Z2435,Z4163⟩,⟨(R u27 Z522 27),Z1466,(R u63 Z2811 63),(R u27 Z522 27)⟩,⟨Z722,(R Z1850 u108 108),(R u63 Z3139 63),Z722⟩,⟨Z953,(R u98 Z2148 98),Z3952,Z953⟩⟩,⟨⟨Z300,(R Z1260 u17 17),Z2525,Z300⟩,⟨Z597,Z1529,(R (R Z2909 u119 119) u128 128),Z597⟩,⟨Z778,(R u98 Z1942 98),Z3317,Z778⟩,⟨(R u82 Z1012 82),(R (R Z2220 u108 108) u123 123),Z4019,(R u82 Z1012 82)⟩⟩,⟨⟨Z353,(R u82 Z1328 82),Z2652,Z353⟩,⟨Z634,Z1623,Z2965,Z634⟩,⟨Z794,(R u39 Z2016 39),Z3773,Z794⟩,⟨(R u18 Z1077 18),Z2307,Z4069,(R u18 Z1077 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
