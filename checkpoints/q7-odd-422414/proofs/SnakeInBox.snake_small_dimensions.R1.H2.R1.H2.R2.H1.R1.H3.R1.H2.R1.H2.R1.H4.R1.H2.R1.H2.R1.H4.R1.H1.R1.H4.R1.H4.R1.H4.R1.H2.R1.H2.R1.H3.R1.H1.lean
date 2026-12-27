import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2576238 : Store4 := (node (node (node (node (node (lf 155659) (lf 12685025453) (lf 139103322218653) (lf 15369224222)) (node (lf 26939175854093) (lf 3691405351) (lf 9298226494919463764140) (lf 15033983072)) (node (lf 50029859659795) (lf 106115557171377) (lf 3326211) (lf 50029859659795)) (node (lf 123708011454621) (lf 7584096329) (lf 3457387) (lf 123708011454621))) (node (node (lf 13355835527) (lf 35737416622125) (lf 1053967672365564066) (lf 16107044899)) (node (lf 10134659219) (lf 136902151184537) (lf 134156727763122) (lf 138552290541646)) (node (lf 121506840682651) (lf 1876181) (lf 3195173) (lf 121506840682651)) (node (lf 1384611) (lf 7852466261) (lf 3506557) (lf 1384611))) (node (node (lf 11476885643) (lf 106114751766673) (lf 108807751456828358694338600) (lf 827446)) (node (lf 47830836387863) (lf 68723570860085) (lf 991335) (lf 1876070)) (node (lf 1288047087694561294) (lf 58829979607051) (lf 3506491) (lf 1288047087694561294)) (node (lf 7046766631) (lf 53332287234073) (lf 136349106503696) (lf 7046766631))) (node (node (lf 25840603750411) (lf 133603213598867) (lf 129758144512202) (lf 131953878499386)) (node (lf 48932092846103) (lf 7084401006900703232156) (lf 16712106168) (lf 48932092846103)) (node (lf 35736342732817) (lf 630797) (lf 3162451) (lf 35736342732817)) (node (lf 90068884478223274941366282) (lf 68725718605853) (lf 105563585773596) (lf 90068884478223274941366282)))) (node (node (node (lf 1335431) (lf 8707709976289488486540) (lf 8265136760400524181660) (lf 136350046027806)) (node (lf 6493974569610265067656) (lf 1515577) (lf 132507057856689) (lf 15704342595)) (node (lf 87421711769739) (lf 680003) (lf 3547567) (lf 87421711769739)) (node (lf 123708011454609) (lf 1728595) (lf 3457393) (lf 123708011454609))) (node (node (lf 84122371432583) (lf 35737416622097) (lf 1876195) (lf 11677384750)) (node (lf 14161207443) (lf 1531963) (lf 112434528969722038816768052) (lf 123159932829786)) (node (lf 121508719763613) (lf 113812943986823) (lf 3244331) (lf 121508719763613)) (node (lf 1876137) (lf 16443482325) (lf 85771570872336) (lf 1876137))) (node (node (lf 86321394720907) (lf 132504104607913) (lf 1080992018976014504) (lf 16107044918)) (node (lf 84023517546404981246148614) (lf 68723839311901) (lf 942167) (lf 16644874360)) (node (lf 720663361889681550) (lf 113813212455051) (lf 3408193) (lf 720663361889681550)) (node (lf 12416589993) (lf 1558296054712647754) (lf 10200989720) (lf 12416589993))) (node (node (lf 87420906365067) (lf 7852171315) (lf 1941613) (lf 113262583201856)) (node (lf 101715094462601) (lf 1532079) (lf 1711436585662906428) (lf 101715094462601)) (node (lf 88521357631641) (lf 1695823) (lf 3473755) (lf 88521357631641)) (node (lf 129205167022219) (lf 123709890978005) (lf 10469818396) (lf 129205167022219)))) (node (node (node (lf 1335443) (lf 1360113478899384334) (lf 9298167940976408625308) (lf 12483584058)) (node (lf 792721505079378056) (lf 35737953443865) (lf 16175136944) (lf 119860592590926)) (node (lf 120407194820747) (lf 1859779) (lf 3490077) (lf 120407194820747)) (node (lf 417827) (lf 133604958691475) (lf 3309941) (lf 417827))) (node (node (lf 1138699) (lf 62126769446957) (lf 7047274595) (lf 12482723894)) (node (lf 86321931657363) (lf 1414162721943142426) (lf 139104664576213) (lf 136354072559706)) (node (lf 8117288054694580748428) (lf 963880284776317062) (lf 3457327) (lf 8117288054694580748428)) (node (lf 1026919682631073954) (lf 5839151127) (lf 102264245534736) (lf 1026919682631073954))) (node (node (lf 112710479126669) (lf 8855301943827497320616) (lf 59930564976683) (lf 105565599039546)) (node (lf 118208171548823) (lf 139100906021021) (lf 712759) (lf 16241279078)) (node (lf 35736342749213) (lf 129206509461643) (lf 3547567) (lf 35736342749213)) (node (lf 15637881001) (lf 121510733439179) (lf 119856968712216) (lf 15637881001))) (node (node (lf 96217938927759) (lf 12685058227) (lf 132507057873101) (lf 12885737536)) (node (lf 828750302635278484) (lf 1581121) (lf 139104597410012) (lf 828750302635278484)) (node (lf 123705863954585) (lf 13893157006) (lf 3375457) (lf 123705863954585)) (node (lf 3288703019) (lf 139103053766869) (lf 10603642910) (lf 3288703019)))) (node (node (node (lf 2617434119) (lf 11879702671) (lf 15101296800) (lf 13825761358)) (node (lf 1812127763) (lf 136902151184565) (lf 134706483585203) (lf 13825261646)) (node (lf 8043492070650799079562) (lf 1745097) (lf 3473695) (lf 8043492070650799079562)) (node (lf 1859747) (lf 133605361344659) (lf 3219847) (lf 1859747))) (node (node (lf 13624254603) (lf 132503030849709) (lf 13208337187768711561254) (lf 13825065014)) (node (lf 1237015) (lf 1548349) (lf 136905641074869) (lf 128657893703776)) (node (lf 1302559) (lf 13490512009) (lf 3359031) (lf 1302559)) (node (lf 56628003266567) (lf 118211594469526) (lf 123154966773776) (lf 56628003266567))) (node (node (lf 17043571204103) (lf 92487031301390908245950482) (lf 1630361895557480490) (lf 123157785346106)) (node (lf 711652314142883974) (lf 139101174472877) (lf 8120901689) (lf 138555109113976)) (node (lf 35736342749201) (lf 8634058123378647646346) (lf 3342661) (lf 35736342749201)) (node (lf 58827831877675) (lf 120410617757850) (lf 138548666662936) (lf 58827831877675))) (node (node (lf 113811198697611) (lf 16443187381) (lf 139104396091597) (lf 138551351017536)) (node (lf 32437673631771) (lf 1441187618644951072) (lf 3187075) (lf 32437673631771)) (node (lf 106113677893785) (lf 6510206993) (lf 3539303) (lf 106113677893785)) (node (lf 7315365933) (lf 139103322218709) (lf 113260301500446) (lf 7315365933))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906250925) (lf 139103053717661) (lf 10604036126)) (node (lf 79724190736521) (lf 3691405335) (lf 9298240007367613317292) (lf 1876163)) (node (lf 50029859659787) (lf 106115557171361) (lf 3350935) (lf 50029859659787)) (node (lf 106113677861009) (lf 6510157841) (lf 3309933) (lf 106113677861009))) (node (node (lf 13355901063) (lf 26941189365777) (lf 860261) (lf 16107462768)) (node (lf 10403094675) (lf 136901614182553) (lf 1099011914909499570) (lf 14362132566)) (node (lf 86322065875085) (lf 1026937276964864194) (lf 3227941) (lf 86322065875085)) (node (lf 1417379) (lf 7852433429) (lf 3539325) (lf 1417379))) (node (node (lf 13624369291) (lf 132504104607917) (lf 136905372803273) (lf 1876022)) (node (lf 47832447000599) (lf 68723570860061) (lf 991319) (lf 16107044965)) (node (lf 1288046537603203086) (lf 99739700883462732043010058) (lf 3522875) (lf 1288046537603203086)) (node (lf 3825606697) (lf 66526963769369) (lf 138548129792016) (lf 3825606697))) (node (node (lf 25840603750407) (lf 837768498751226002) (lf 129758144512170) (lf 136351925076026)) (node (lf 84122774184073) (lf 1581243) (lf 16712007864) (lf 84122774184073)) (node (lf 53330676293661) (lf 14832738507) (lf 3211609) (lf 53330676293661)) (node (lf 90068884532266470469812234) (lf 68725987057749) (lf 113260167282716) (lf 90068884532266470469812234)))) (node (node (node (lf 1597575) (lf 1433647) (lf 9298167940976811344028) (lf 138549069316126)) (node (lf 720655664502898824) (lf 35737953558553) (lf 16175169768) (lf 16107724912)) (node (lf 102814874558603) (lf 1630403) (lf 3383707) (lf 102814874558603)) (node (lf 7084274890716363292816) (lf 102158438002440724053245970) (lf 3482023) (lf 7084274890716363292816))) (node (node (lf 92919001391241) (lf 62126769446959) (lf 1908965) (lf 105564793733166)) (node (lf 14161240211) (lf 1414163272303001642) (lf 139104933028083) (lf 14630568026)) (node (lf 103914386137229) (lf 118210990497927) (lf 3309867) (lf 103914386137229)) (node (lf 1482925) (lf 1761367) (lf 86871082516496) (lf 1482925))) (node (node (lf 112709673787531) (lf 132503030800529) (lf 1117020815994978472) (lf 16241279030)) (node (lf 87421443301523) (lf 139100906021045) (lf 942135) (lf 16913309820)) (node (lf 1318945) (lf 120410282221707) (lf 3473729) (lf 1318945)) (node (lf 11879653513) (lf 1558296054712647706) (lf 105563317338136) (lf 11879653513))) (node (node (lf 113809185431691) (lf 4094107701) (lf 68727060930667) (lf 119859653066816)) (node (lf 101715094446217) (lf 1532063) (lf 1711436585126035516) (lf 101715094446217)) (node (lf 88521357631633) (lf 1504245711217672206) (lf 3490139) (lf 88521357631633)) (node (lf 6862972516324592599178) (lf 123709890977997) (lf 128653330300956) (lf 6862972516324592599178)))) (node (node (node (lf 1597587) (lf 1360112928808026126) (lf 1843297) (lf 12885426211)) (node (lf 792721505079361672) (lf 66524816023577) (lf 132506990739632) (lf 123159127523406)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 3522845) (lf 120409073868947)) (node (lf 1368227) (lf 133605361377491) (lf 3342709) (lf 1368227))) (node (node (lf 1006739467) (lf 35737416572945) (lf 7047274535) (lf 12885426230)) (node (lf 99516339658901) (lf 12685107371) (lf 139104664576181) (lf 138553095848026)) (node (lf 8117414157133615939732) (lf 729161) (lf 3522863) (lf 8117414157133615939732)) (node (lf 56628003282983) (lf 118211661586583) (lf 105562780467216) (lf 56628003282983))) (node (node (lf 112711552966797) (lf 1466419) (lf 1630362445917470794) (lf 13087752250)) (node (lf 118207768879239) (lf 106115557138589) (lf 2039929) (lf 16643981414)) (node (lf 53328528793629) (lf 129207314768011) (lf 3178821) (lf 53328528793629)) (node (lf 15637749897) (lf 121510733373595) (lf 123155503644696) (lf 15637749897))) (node (node (lf 113810124972175) (lf 16443154611) (lf 132507057873069) (lf 128655746220096)) (node (lf 828750302635278472) (lf 1441187618913452080) (lf 139104597409980) (lf 828750302635278472)) (node (lf 123705863954577) (lf 6510207053) (lf 3490145) (lf 123705863954577)) (node (lf 4094009387) (lf 121510733455517) (lf 102265185058846) (lf 4094009387)))) (node (node (node (lf 9597689991) (lf 11745452175) (lf 15101296800) (lf 15033720928)) (node (lf 3422740499) (lf 136901614280857) (lf 133605898215603) (lf 128656685744206)) (node (lf 85835946946058649289785356) (lf 1876169) (lf 3490079) (lf 85835946946058649289785356)) (node (lf 434217) (lf 8043744303020015894674) (lf 3375485) (lf 434217))) (node (node (lf 10403045515) (lf 132503030849705) (lf 1908841) (lf 14362001462)) (node (lf 17044108140563) (lf 35738222026805) (lf 9298262528114529304756) (lf 131956428636256)) (node (lf 17044242358287) (lf 15638012041) (lf 3211577) (lf 17044242358287)) (node (lf 95668787273890) (lf 14430027926) (lf 9664512016) (lf 95668787273890))) (node (node (lf 25840603766799) (lf 92487031319405306755432466) (lf 130307900334283) (lf 15369453626)) (node (lf 963853893275631750) (lf 139101174472861) (lf 136905641238713) (lf 963853893275631750)) (node (lf 53328528793617) (lf 1679437) (lf 3162443) (lf 53328528793617)) (node (lf 58827831894059) (lf 1810525) (lf 86871887822876) (lf 58827831894059))) (node (node (lf 113810124955783) (lf 3825655859) (lf 139104396091565) (lf 13825065027)) (node (lf 50029859676187) (lf 12953526449) (lf 3195139) (lf 50029859676187)) (node (lf 123705863938201) (lf 7583948817) (lf 3309929) (lf 123705863938201)) (node (lf 11879686315) (lf 123709890928797) (lf 117658348077086) (lf 11879686315))))) (node (node (node (node (lf 1138823) (lf 15906349229) (lf 139103053652125) (lf 128653464518686)) (node (lf 97316511015049) (lf 3691307031) (lf 1974385) (lf 835651)) (node (lf 50031738740763) (lf 106115288670369) (lf 3482023) (lf 50031738740763)) (node (lf 123705863905425) (lf 7584096273) (lf 3375473) (lf 123705863905425))) (node (node (lf 13356032135) (lf 35737416622121) (lf 893029) (lf 16241680498)) (node (lf 10403111059) (lf 864792845361676440) (lf 133605831098546) (lf 131955757547606)) (node (lf 121506572230805) (lf 1630279) (lf 3309861) (lf 121506572230805)) (node (lf 1482915) (lf 14832804051) (lf 3383707) (lf 1482915))) (node (node (lf 13624500363) (lf 132503030833297) (lf 136905372803241) (lf 835638)) (node (lf 47830836371475) (lf 68723839311925) (lf 991287) (lf 16108003440)) (node (lf 10805829783) (lf 120410416455883) (lf 3350935) (lf 10805829783)) (node (lf 12416524455) (lf 103972048106303450790821912) (lf 85772107743256) (lf 12416524455))) (node (node (lf 43433863667727) (lf 1482805) (lf 129758144315562) (lf 138550948364346)) (node (lf 101715094462613) (lf 1581231) (lf 1711436585663037532) (lf 101715094462613)) (node (lf 53330676293657) (lf 15906480331) (lf 3359067) (lf 53330676293657)) (node (lf 129205167038635) (lf 68725987057741) (lf 119857237147676) (lf 129205167038635)))) (node (node (node (lf 1335435) (lf 1360113478899417126) (lf 9298167940976811278492) (lf 442403)) (node (lf 792713258540826760) (lf 66524816023607) (lf 132506990739632) (lf 16241942642)) (node (lf 120407060603019) (lf 1663171) (lf 3244303) (lf 120407060603019)) (node (lf 319523) (lf 133605092925651) (lf 3506545) (lf 319523))) (node (node (lf 110511187435657) (lf 62125695688721) (lf 1941733) (lf 11677777966)) (node (lf 14161436819) (lf 1414163272303001626) (lf 136905641320661) (lf 128657491050586)) (node (lf 121506572181645) (lf 118211393151111) (lf 3359023) (lf 121506572181645)) (node (lf 1876141) (lf 5973401683) (lf 95667175669776) (lf 1876141))) (node (node (lf 112710479093899) (lf 132504104607889) (lf 1925227) (lf 16643981366)) (node (lf 118207768879251) (lf 103916399599773) (lf 843863) (lf 15704342630)) (node (lf 18144022470681) (lf 129207314800843) (lf 3506497) (lf 18144022470681)) (node (lf 15637815465) (lf 1558296054712582170) (lf 113259898847256) (lf 15637815465))) (node (node (lf 87420906365063) (lf 7852236853) (lf 110016382146554406048989228) (lf 123158187999296)) (node (lf 6789122479188201341064) (lf 1433759) (lf 139104664527037) (lf 6789122479188201341064)) (node (lf 123705863954589) (lf 13893189830) (lf 3539291) (lf 123705863954589)) (node (lf 8633913990596238000266) (lf 139103322218715) (lf 138548935098396) (lf 8633913990596238000266)))) (node (node (node (lf 873787397950750854) (lf 11879702699) (lf 1585320401323098144) (lf 12886237248)) (node (lf 1204243) (lf 94300641405253634983526424) (lf 1990771) (lf 13825253454)) (node (lf 120409073868939) (lf 1679555) (lf 3359007) (lf 120409073868939)) (node (lf 1400995) (lf 120410953375891) (lf 3252619) (lf 1400995))) (node (node (lf 1812062219) (lf 62126769446953) (lf 6913024039) (lf 548918)) (node (lf 117108525703317) (lf 12550758555) (lf 139104933028053) (lf 15369764960)) (node (lf 8117414157133615939724) (lf 860233) (lf 3162419) (lf 8117414157133615939724)) (node (lf 30239724199943) (lf 14430126278) (lf 113259361976336) (lf 30239724199943))) (node (node (lf 1171471) (lf 32439284441139) (lf 1630362445917470762) (lf 113262180548666)) (node (lf 118208171532435) (lf 139101174472885) (lf 8121131097) (lf 16912449638)) (node (lf 35736342749209) (lf 8043708269824413548682) (lf 3195205) (lf 35736342749209)) (node (lf 1400875) (lf 120960977617098) (lf 10201382936) (lf 1400875))) (node (node (lf 113811198713999) (lf 12685090997) (lf 139104127639725) (lf 131954281152576)) (node (lf 828750302635262088) (lf 1441187618913452064) (lf 139104597278908) (lf 828750302635262088)) (node (lf 123708011454623) (lf 6510207049) (lf 3514795) (lf 123708011454623)) (node (lf 7315234859) (lf 139103053766861) (lf 105563719991326) (lf 7315234859)))) (node (node (node (lf 13355786375) (lf 792729753094504590) (lf 1843360) (lf 835619)) (node (lf 5570224147) (lf 106115288604825) (lf 134156727894226) (lf 131955220676686)) (node (lf 85837127663781805736280084) (lf 1745101) (lf 3522847) (lf 85837127663781805736280084)) (node (lf 434221) (lf 1744981) (lf 3391869) (lf 434221))) (node (node (lf 11476787339) (lf 132504104607919) (lf 62129454243913) (lf 14630469686)) (node (lf 17044108140551) (lf 35738222026781) (lf 9298276040562678857908) (lf 136354475212896)) (node (lf 1288047087694594070) (lf 1663051) (lf 3359035) (lf 1288047087694594070)) (node (lf 92370185240710) (lf 118211594469526) (lf 128652524994576) (lf 92370185240710))) (node (node (lf 43432789811215) (lf 133603213615283) (lf 130307900334251) (lf 12483084346)) (node (lf 963857191810515078) (lf 139100905971869) (lf 16712106216) (lf 963857191810515078)) (node (lf 53330676293663) (lf 630859) (lf 3457359) (lf 53330676293663)) (node (lf 58827026554891) (lf 68725987057755) (lf 10469425180) (lf 58827026554891))) (node (node (lf 6420178585566483398790) (lf 3825655847) (lf 132507057627309) (lf 13826023502)) (node (lf 50029725442067) (lf 12953526433) (lf 3227907) (lf 50029725442067)) (node (lf 106113677893777) (lf 7584096333) (lf 3359083) (lf 106113677893777)) (node (lf 12684992683) (lf 139103322218701) (lf 119857371365406) (lf 12684992683))))) (node (node (node (node (lf 1204359) (lf 15906218125) (lf 9298167940976811344076) (lf 131951999451166)) (node (lf 97317584773263) (lf 11437233557518980268054) (lf 1657386792527921200) (lf 1597542)) (node (lf 87421711769747) (lf 869298094524989600) (lf 3514795) (lf 87421711769747)) (node (lf 123708011454617) (lf 12396644405983100600336) (lf 3408241) (lf 123708011454617))) (node (node (lf 7305658333200028598407) (lf 26941189333009) (lf 958565) (lf 16644333688)) (node (lf 12013723795) (lf 1116998273120764072) (lf 2007157) (lf 136353804124246)) (node (lf 121506572230797) (lf 118211393167559) (lf 3326245) (lf 121506572230797)) (node (lf 1417385) (lf 16443416787) (lf 83572547584016) (lf 1417385))) (node (node (lf 7453250302387237781643) (lf 106114751733905) (lf 136904835670185) (lf 15704342582)) (node (lf 47832447049751) (lf 68723839311917) (lf 942183) (lf 16242221170)) (node (lf 10671546511) (lf 129206509478091) (lf 3375425) (lf 10671546511)) (node (lf 15637749927) (lf 51133398212635) (lf 86871619387416) (lf 15637749927))) (node (node (lf 81605370723237347941498886) (lf 3825639475) (lf 129207784521898) (lf 13087801408)) (node (lf 101715631349911) (lf 1581215) (lf 1711436585663037500) (lf 101715631349911)) (node (lf 53330676293649) (lf 15906611405) (lf 3391835) (lf 53330676293649)) (node (lf 129205167055019) (lf 68725987057693) (lf 123155772080156) (lf 129205167055019)))) (node (node (node (lf 1597579) (lf 1360113478899417102) (lf 9298154428528259072156) (lf 1335350)) (node (lf 792721505079378060) (lf 35737953542169) (lf 16175169712) (lf 16644595832)) (node (lf 120409073885339) (lf 1728707) (lf 3211543) (lf 120409073885339)) (node (lf 352291) (lf 133605361361107) (lf 3539313) (lf 352291))) (node (node (lf 900812294652502150) (lf 35737416605713) (lf 2007269) (lf 131953073193006)) (node (lf 15944596496403) (lf 1414163272302936090) (lf 136905641320629) (lf 131956025983066)) (node (lf 6936696433977169445004) (lf 927851487757353094) (lf 3408175) (lf 6936696433977169445004)) (node (lf 1876149) (lf 5973401623) (lf 9664118800) (lf 1876149))) (node (node (lf 95118293082253) (lf 7084346957107568115856) (lf 59930565173323) (lf 16912449590)) (node (lf 87421443301511) (lf 139100906021037) (lf 843831) (lf 16107044966)) (node (lf 18144022470673) (lf 120410416439435) (lf 3522881) (lf 18144022470673)) (node (lf 12416524425) (lf 1558295504352788506) (lf 117657945423896) (lf 12416524425))) (node (node (lf 113809185431687) (lf 12416622771) (lf 139104396091627) (lf 15369502784)) (node (lf 720660063086346376) (lf 105565599940766) (lf 139104127525053) (lf 720660063086346376)) (node (lf 88521357598865) (lf 13893189774) (lf 3318163) (lf 88521357598865)) (node (lf 1417261) (lf 123709890977949) (lf 10940039198) (lf 1417261)))) (node (node (node (lf 1543626759) (lf 97318524510351) (lf 1843420) (lf 1597603)) (node (lf 1543675923) (lf 106115288703129) (lf 134706483716307) (lf 15369617486)) (node (lf 6862900449933387776138) (lf 1679561) (lf 3408159) (lf 6862900449933387776138)) (node (lf 1466531) (lf 133605092909203) (lf 3187075) (lf 1466531))) (node (node (lf 2885902347) (lf 62126769446929) (lf 6912794663) (lf 1597494)) (node (lf 954862087250813074) (lf 846779546229620890) (lf 139104933028021) (lf 15033221216)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 3309875) (lf 8117414157133615890572)) (node (lf 56628540203047) (lf 14430126230) (lf 119856431841296) (lf 56628540203047))) (node (node (lf 17043571204107) (lf 32439284424723) (lf 1630362445917274154) (lf 119859250413626)) (node (lf 118208171532423) (lf 106115557073053) (lf 8121131065) (lf 138554169589866)) (node (lf 53328528793625) (lf 8634004080183119200394) (lf 3293509) (lf 53328528793625)) (node (lf 58827026571307) (lf 120960977617050) (lf 136349643374616) (lf 58827026571307))) (node (node (lf 113810124955787) (lf 12416622741) (lf 130307900154029) (lf 136352327729216)) (node (lf 1269787) (lf 1441187618913386528) (lf 3162371) (lf 1269787)) (node (lf 88521223381137) (lf 7584096335) (lf 3539297) (lf 88521223381137)) (node (lf 4094042157) (lf 121510733389981) (lf 13087522846) (lf 4094042157)))) (node (node (node (lf 10134610055) (lf 1450033) (lf 1859683) (lf 1335398)) (node (lf 5570453523) (lf 136902151184553) (lf 134156727894194) (lf 136353267253326)) (node (lf 85837127663781805736280076) (lf 1876173) (lf 3178789) (lf 85837127663781805736280076)) (node (lf 10773348927599370633250) (lf 5973385299) (lf 3416479) (lf 10773348927599370633250))) (node (node (lf 13624270987) (lf 132503030849681) (lf 62129454243881) (lf 15033172022)) (node (lf 30238650343447) (lf 68723839311931) (lf 991347) (lf 835685)) (node (lf 1288047087694594062) (lf 58829979639883) (lf 3391803) (lf 1288047087694594062)) (node (lf 3825541159) (lf 53332287332377) (lf 131951059927056) (lf 3825541159))) (node (node (lf 43433863553039) (lf 133602810945683) (lf 130307900137643) (lf 128655343566906)) (node (lf 1253401) (lf 139100905906333) (lf 136905574121656) (lf 1253401)) (node (lf 35736342732825) (lf 893005) (lf 3342673) (lf 35736342732825)) (node (lf 58827831861259) (lf 53332555816989) (lf 102265050841116) (lf 58827831861259))) (node (node (lf 7600842271574581174410) (lf 3825655831) (lf 8855504637150434525356) (lf 14362894422)) (node (lf 50031738724379) (lf 12953460897) (lf 3293443) (lf 50031738724379)) (node (lf 123705863938193) (lf 6510190609) (lf 3391851) (lf 123705863938193)) (node (lf 15906218155) (lf 123709890863261) (lf 123155906297886) (lf 15906218155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18aa36dc3930769 0x16ca116c22d046e 0x8b611685ad0456 0x151c28ac5a50a29) (w 0xdba315c13d0b5b 0x16942a346dd807a 0x1b86082813c8dbf 0xdba371c03d00f9)) (q (w 0x14242a746e580ea 0xbe4283854c8a9f 0x7c1b846e78a36 0x1bae2d2852c8dd3) (w 0x14f2376c5150ae1 0xe142dd453d8b4a 0x1b7c29646ef8d9e 0x1bce2d285848de3))) (q (q (w 0xc8a37ac03f06e1 0xec1b746f78692 0x1bee1a3836e8df3 0xdc228ec5090a39) (w 0x125c23046fd80de 0x1c0611582f88dff 0x1c0e298858b0a31 0x4fa069c0d30775)) (q (w 0x1c1e0ae8705820a 0x130e26184d10c99 0x130c35384c50c75 0x130426286448987) (w 0x193426786d28983 0x76c10744c18982 0x5740ac85b88d4f 0x65c13080148da7)))) (q (q (q (w 0x14d62cb85348e13 0x1c2e0cf82590a3e 0x4fa386c2bf05e5 0x9bc131470f8e06) (w 0x1c4e29e85468e23 0x128238ac46f0915 0x16b40a047178956 0x15d42b9471985ee)) (q (w 0x157238dc54d0ae7 0x167c2a4455d8b16 0x16942b2471d8b3a 0x1502390c5710e3f) (w 0x167c29f47238a0e 0x15aa393c5170e4b 0x1c7c2cd47238e46 0x199c30a80148e53))) (q (q (w 0x186c34080148c2b 0x194c30880148c37 0xff41fc83228c23 0xff6282853087f3) (w 0x842298c54b0422 0xf52296c50b0a5a 0x14e2329c30d061e 0x94c15645398b4a)) (q (w 0x10b421784f08ccf 0x1a7c26286388d03 0x18dc30780148e57 0x14ce28485328c1f) (w 0x16721fac3f50645 0x141c28d459d8b3e 0x19b414686bc8a0f 0x10bc279451b8c7e))))) (q (q (q (q (w 0x1314304472d885a 0x140c29346098be2 0x12ac2704503833e 0x1cbe17586308a4f) (w 0xef2398c71b05ed 0x1192399c30b061e 0x131433b41e783ce 0x131435e46778c66)) (q (w 0x12ac24f46bd8c7e 0x1cde29882f68e6b 0xdc239cc59f0acd 0x12ac26e473b864e) (w 0x1cfe2ae85188e7b 0x1f23a0c479091d 0x1d0e1b8836d007e 0xf523a2c34906dd))) (q (q (w 0xaf42f64747869e 0x1b9c0a04749857e 0x19f430c80148e97 0x10a4217849c8c33) (w 0x84438181408e9b 0x180c07c85e88e9f 0x10bc26f47518cba 0x14142c447538856)) (q (w 0x7f410284648a0b 0x16262d2857c83fb 0x169616181db055d 0x15f23aac53105f1) (w 0x15f622a84870de6 0xdc2379c469091d 0x7241274757865a 0x6ee0e281ba8eb3)))) (q (q (q (w 0x716185830d06d9 0x166a3adc71d05e9 0x10b4240475d8b12 0x1d8601183708ebf) (w 0x1d8e17a87130559 0x147c3b2c59709ed 0x7743b3c19f0006 0x87c247476983ae)) (q (w 0x1db60ed82128ed7 0x1dbe10786f105ed 0x13de27c84f70005 0x161a27cc34f06dd) (w 0x167c29747718b3a 0x175a29fc53f0ee7 0xaba2ebc28b051a 0x14242a147138e26))) (q (q (w 0x150e29e859a8a13 0x1a723bac34d06dd 0xfc41fa4777870a 0xfd6193836c87e3) (w 0x15fa3bcc1db08ad 0x1dcc2bf477b8b3e 0xc3418783d88aff 0x154c2cb85608ee7)) (q (w 0x154c2cb855a8ac3 0xf621a1c3130686 0x8a42df455b869a 0x82c11585978c5e) (w 0x165e11685968c5f 0x13aa3bec46b09d5 0xc9c1dd475d8eba 0xc8c1d284168eff)))))) (q (q (q (q (q (w 0xf623c0c77f076e 0xfac19147838726 0x123c0e6844a8f0b 0x11a43b5444b8916) (w 0x1e1e1b183d68ed7 0x12ea3c4c3a50645 0x12ee26e84e304f2 0xa921f4c3e90f09)) (q (w 0x744224478584de 0xdc23c5c4dd09c2 0x166c275478d80ee 0x1d942a9450b8a16) (w 0x1d9a2a9c3130006 0x5212ac25504ae 0x10a421041a18342 0x1086398841484af))) (q (q (w 0x102e205831d0819 0x1272206c393076d 0xe3c1eb87318752 0x1e3e1a6836c8ecb) (w 0x1382223c44709b9 0x16ba3c8c4dd03a2 0x1e56314879380b6 0xf623cbc6ed0829)) (q (w 0x167c28b47878f0e 0xab4393813e8b3f 0xaba3ccc2bf02b2 0x10c1ab479b8e4e) (w 0xbd21abc3d707aa 0xd9c240479d8592 0xf2428585648903 0x1e7e23584528a17)))) (q (q (q (w 0x1b842b3c59f0acd 0xf322cfc105079a 0x12023d0c33f01f6 0x1206248848b0406) (w 0x16062c0858b0ad1 0xba2c5c0f90279 0x6e049808f0036 0x1be23d1c3dd0799)) (q (w 0x1c8420a46f98086 0x12404547218796 0x156418947a580d2 0x18b426786288ab3) (w 0x1e9e0c2841c8c5b 0xeda376c6ed0279 0xdb2011c3b50046 0xab23d4c36f0042))) (q (q (w 0xcbc1da47ab8586 0x1ea419847ad8046 0xd9c20b433186da 0x13c625584f08f5f) (w 0xac23d8c6dd08c9 0x129c27447b3820a 0x1ede08283cc8f6b 0x12f22abc5570625)) (q (w 0x12f624e84a504e6 0x123a3dcc1750839 0x158418947bb83f6 0x15ae2ba856a8ac3) (w 0x11923dec11507b1 0x1b7c2b247bb8f76 0x1b7e1a887b08acb 0xbe23d8c05d027d))))) (q (q (q (q (w 0x66412b47bf8516 0xe6e187839a84af 0x7b20f5c19503d5 0xc341aa41ed832a) (w 0x6f60c981bc86ab 0x98a197c30b065d 0xc341ac4263832e 0xd66216847e861b)) (q (w 0x120a224c42b0891 0x65c388447f885a 0x165e17885968907 0x7820c9c1930375) (w 0x63c0f141bb831e 0x78e211844083c3 0x96a220c4270951 0x64412c425b8322))) (q (q (w 0x11b6212846c84b3 0x1c2a1c5c3090715 0x63c3b444a98322 0x1c4639987808e17) (w 0xa27fc4ff0005 0x13ec00145018a02 0xe27e800289f7 0x67a27ec51f033d)) (q (w 0x148c0cf451f8a42 0x67e292819e8a43 0x1442189c5550625 0x154428945118aea) (w 0x13ee2cc84fa8a27 0xc4a28fc5990a3d 0x165400143138b32 0x14862ca85208007)))) (q (q (q (w 0x155a27fc56f09fd 0x151428045238ade 0x6960d280148a03 0x520ccc1990029) (w 0x65c00a4195832a 0x68e0d18014832f 0x52292c5ef0029 0x189400a45458c3e)) (q (w 0x155631180148aa3 0x6c200ac6270029 0x340d840098012 0x4600881b0801b) (w 0x95a0d8c6170361 0xc440cc42578622 0x6c634181b08333 0x1512292c5f70a49))) (q (q (w 0x1a342a845458d0e 0x155634585548aa3 0x1eaa00ac68f0029 0x240cb455781fe) (w 0x2b424f456f801a 0xd9c24745758736 0x166623c844a8b2b 0xab22f7c567027d)) (q (w 0xd1419845f7857e 0x185e1d28730868b 0x187e24f83a70949 0xdc41b6803f0619) (w 0x1244101875e861b 0xb1c28146238916 0x189e19e836e8c4b 0x3fc27587290799))))))) (q (q (q (q (q (q (w 0x1e82341c2c307c2 0x107c252468b87c2 0x1a363b884e6883f 0x94c347c3890941) (w 0x94c1c4841e8e63 0xfae1f58416883f 0xbd2399c59d09d1 0x1ca41e547698a9e)) (q (w 0x11ac19f850a8ee3 0x1e062b283ca8a17 0x13aa3d5c5670795 0x1f0610f86f38de6) (w 0x3fc3b8c77109d1 0x1f162ae836a8f87 0x11fa3e3c5ad05e9 0x118423387c983fe))) (q (q (w 0x1f3605c83ba8f97 0x11b623685230b05 0x167427341f983f2 0x1f2e1a687ca8b07) (w 0xf2a3e7c389076d 0x2da3e8c0fb07c2 0x28e09b81350146 0xe2a05bc0210779)) (q (w 0x3441db438b8ac2 0x100c2028322877b 0x1f4e0b282f48ac3 0xeea3eac3370915) (w 0xe3424e47d781a2 0x1c6c20a47d98962 0x4343c1471b85ea 0x11bc3ea83b4821b)))) (q (q (q (w 0x1eae3d5813c8fab 0xfce1fb83f30645 0x118423383670f91 0x148429481ba87ef) (w 0x1486238848a8377 0x12ea294c4430645 0x138a25dc3190886 0xafc17a47c98542)) (q (w 0x1f7615f82f68fb7 0x138a3efc1c90921 0x1f86222848d0392 0x10823f1c1fb049d) (w 0x1d6c2744421857e 0x1f961cc84a48eb7 0x12823f3c0bf0279 0x10223f4c4af04ba))) (q (q (w 0x12ac27884f305a2 0x15d62ba849c8fd7 0xeea3f6c3470645 0x1e2a374c32d0dd2) (w 0xc8a3f7c319096a 0x11d427943a7874e 0x1fce18c84088fe3 0x12a23fac0c70281)) (q (w 0x164422047f784ce 0x9b41d085238a46 0x164619b836c84db 0x12723fcc35106dd) (w 0x1ff61c687fb895a 0x9b6275826d09c9 0x44e1cc811307b1 0x188a1ccc3650915))))) (q (q (q (q (w 0x200619187ff8886 0x98a401c397076d 0xe64311480584e2 0x8bc11984a88733) (w 0x20261b18788900f 0x1282405c253093d 0xca41b8480d8cce 0x203e0bf841c8653)) (q (w 0x204619383970769 0x204e19386e90e85 0xed2391c723055d 0x205e1c98815864e) (w 0xf2a17ec2fd09c5 0xe142d7481981fe 0x10861ee84209037 0x183a40ec3770c71))) (q (q (w 0xdec2d74107820e 0xddc31f481f8c72 0xde42d748218c92 0x1936149864c9047) (w 0x13aa412c37b0c71 0x207432448278586 0x41e0848106903b 0x18fc414c81b0c91)) (q (w 0xf0c149871a9057 0xafc38987dc8527 0x40408184fe8e27 0xffc1fd8322905b) (w 0xbd2417c41707f7 0x1b9215dc2bb051e 0x3430746e5868e 0x206a418c6430022)))) (q (q (q (w 0x20c240dc62900ea 0x106c31f48318012 0x20d617685f09067 0x1dae275876b05ed) (w 0x183a418c6431061 0xb4c41848378df2 0xcec00d483985ae 0x6f241dc09303a6)) (q (w 0x1ac30741c7838e 0x1c243f2406f80de 0x127a3f2c6370c1e 0x169241ec25d095e) (w 0x29441b483f81fe 0xa5c14e8830906f 0x210e07d813e9083 0xb0c2d285430ef9))) (q (q (w 0x1bf619686fc908b 0x65a423c239091d 0x9cc1314849814e 0x2136252849d1097) (w 0x12922dcc37b0b71 0x9cc252484f8726 0x1d9a139c393093a 0x98c25241f383e6)) (q (w 0xbda428c39304e6 0xaaa429c2bd02c2 0x15fc22b453f8a7e 0x6e40d987668aff) (w 0x13cc1b384088367 0x1a3424341b989ea 0x138c270843b094e 0x1a363a986c88813)))))) (q (q (q (q (q (w 0x8323b3c22b0f7d 0xcdc1dd46f18de2 0x9d418182a48f7f 0x1f72181c4e10f22) (w 0x2bc08e48558452 0x110c24540af81fa 0x11d416784f281fb 0x120c137842b0ade)) (q (w 0x2b4270879109ba 0x12ac24f849d061e 0x118c1b2846690af 0x216e1bb866890b3) (w 0x1942d5485d8cda 0x16c2da485f80be 0x16d242fc85f0bf2 0x19d2430c38506ee))) (q (q (w 0x56c2d9485d90ba 0x17fa431c66d0bea 0x219e2fc886586ee 0x118a434c0bf0e95) (w 0x7943c5886b88e6 0x1384137856f0906 0x2b426e842b0f22 0x21b624f849d061e)) (q (w 0x218a433c8670c0d 0x1b4e0a580930da6 0x165c01380b90e95 0x9e144885f00fe) (w 0x121c32487f50d49 0x151c2a585150a0a 0x1334367407f85f2 0x15403f822b0d4a)))) (q (q (q (w 0x18b41448027011a 0x219c42e86d30326 0xba41718417032e 0x1f2c1e8835305d6) (w 0x2b4241830f0aea 0x9e234849f093a 0x1fe33a88610cd9 0x1b4c03f85970e95)) (q (w 0x17c4267860280ff 0x18b442f807f0327 0x39c20e80931026 0xb8c3df82a50172) (w 0xcec14482eb05d2 0xc6419b833b004e 0x118c103820310da 0x10ec42b885908ce))) (q (q (w 0x15bc24181e510d6 0x10ac3c884e104de 0x127418780ad09ba 0x242a84027893e) (w 0x181a03fc6c7001a 0xde42d843d190ca 0x14922bac6550aa3 0x443008009001a)) (q (w 0xdec2d545258c02 0x34008861486f7 0xe6a2cbc66f0012 0xde43bb4615874a) (w 0x1a441bb86ae8cdf 0x1ac41e185d08d4b 0x1b4e42d86748d63 0x15a22dfc3770b7d))))) (q (q (q (q (w 0x1dde1e483250f8a 0x16f23e2c4db0925 0xde42db47cb86f2 0x204e24886488feb) (w 0x13ca42dc3790d21 0xd9c1ac48618956 0x1a3e253868e86b3 0x16e634985b90d75)) (q (w 0x16e433785bf0b69 0xc5c18c840e8b73 0x13cc1ac84f48b7f 0xedc01180d886b3) (w 0x1aee0a5841c8cdf 0x127a431c1c90919 0x3ba432c27904de 0x62420e486b805a))) (q (q (w 0x21be22287de90db 0x138a438c23b0921 0xcfc1e647df8fbe 0x83c01a82ae90e7) (w 0xd60ed86eb0a7a 0x107243ac5330ad9 0xe242524877830e 0xed419b87ac90f3)) (q (w 0x21f61bb860690f7 0x149243fc3790bf1 0x212a440c2490486 0xe341db849d014e) (w 0xa64292484b8c3e 0x11142484883853e 0x1f9e0a687e6910b 0x221e1da833709c5)))) (q (q (q (w 0x20c2409c3771025 0x1912444c2490486 0x131c32544cd899a 0x191441884af1117) (w 0x22341208828911b 0xbec27181cd09c2 0x20a617f841d0c7e 0x222422184b90645)) (q (w 0x138432186371052 0x191225cc2fb09c6 0x20a644484af1116 0x73425c83170891) (w 0xbec27084e31052 0x9041238830839b 0x7360e684c085f7 0x18e225cc8450c91))) (q (q (w 0x33c307482980ca 0x5cc20d48898196 0x202618788088837 0x12ea2b7c0110add) (w 0x194c1ab44bb8636 0x12f63a684bc86af 0x1fba184c3090715 0x109c291438b8642)) (q (w 0xd1618b83448a47 0x15ba0d9c18d0365 0x594149456f8362 0xc28680668527) (w 0x19e00f80b68007 0x71a05bc2c90eb5 0x15cc20a4025804a 0x1a841bc85c2838f)))))))) (q (q (q (q (q (q (q (w 0x194e19f86828a1b 0x1d36215842d0919 0x11fa3f7c3770d6d 0x52231c46310b2) (w 0x1b24004800d0022 0x11fe1a687a8802b 0x13a2364c47b091d 0x222e3e888598e52)) (q (w 0x17fa017c33b005d 0x6622d5c5ab10fe 0x10a4004800d0022 0x16462c8844890ff) (w 0x127210bc21706dd 0xe4c011488d8726 0x224605e8500911f 0x1382449c3530f79))) (q (q (w 0x12d427047b58f6a 0xf2c34784e8912b 0x1e3c18583308d1f 0x1143c14331869a) (w 0xa9427040418082 0x225e0b6841c8f1f 0x226600880090329 0x4400680090c31)) (q (w 0x92444246198d2e 0x227636481b09137 0x12d444e87410645 0x133c30744b5896e) (w 0x3c00987418a8a 0x2254191800f8016 0x110c25a84f308f2 0x226c269868d0922)))) (q (q (q (w 0x13cc24484de896b 0x225607c85e48913 0x1a9a44ec13f0e0a 0x12d22bfc1db0afe) (w 0x132c0e644898912 0x12ac25b801100fe 0x90c44d8489085e 0x132c03f4489896a)) (q (w 0x4443f856f0e6a 0xb64269868d096b 0xb64418848905aa 0x122a346c48905aa) (w 0x17aa44dc42b085a 0xaac15681db01f2 0x227e44e85170e4a 0x111426f84ed0925))) (q (q (w 0x122634682490912 0x2252249c4ab09bd 0xcfc2cf44df820a 0x12d625a883089db) (w 0xa64346c42d08f6 0x151244ac489053e 0xa6414f8831099e 0x133c41848a18912)) (q (w 0x1b042448299053e 0xa7c14c88a10012 0x133c36048a18912 0x20c4450800d1147) (w 0x22862448299053e 0x4421583010919 0xa6414f88951142 0x4421784f30912))))) (q (q (q (q (w 0xa7c14c88951142 0x1e2401143018912 0x133c368448d8016 0x31c05f85ce8da3) (w 0x12243e284f2818f 0x225418082d90486 0x18c40ed86468603 0x44004861a8913)) (q (w 0x4142ed44f3801a 0x3ec2ef45cf81fe 0x1724060863a8c37 0x1c0c38240c1818e) (w 0x1ad427940c7841e 0x44004854489e7 0x1fa35ac6c1001a 0x16c063407f8022))) (q (q (w 0x1f160ed815b0f13 0x21ea44ac3370db5 0x12840538197069e 0x225419183a9111e) (w 0x1e1c3b9840d0f06 0xbda3b9c39307ae 0x55417a48a18456 0x7040f148a58516)) (q (w 0x1943a741c18866 0x22a62b387d0914f 0x4cc0978051080d 0x8a402d874a9157) (w 0x22be0b8841c915b 0x10be217842b09b9 0x8b6317822d0ce9 0x1a9c32381b70d99)))) (q (q (q (w 0x724128462f8422 0x22c0e582508d4f 0xf8444541cb811e 0x29c1db42518592) (w 0x1c8e39183cc9117 0x22c61038203011d 0x22ce082805b027d 0x18923c4c1db0f11)) (q (w 0xf8c2ac4625858a 0x129c40548b587ca 0x14fe29f820c9017 0xf941f183770685) (w 0x16743be838107ba 0x4ba1a1c2f70a92 0x133c35143e58092 0x160e2c185488d47))) (q (q (w 0x1d6c2d084d9038d 0x135438d41c789d2 0x18ea0e3c1c709ae 0xd1c23244d58d46) (w 0x11cc42344d788e2 0x16860a5875a89b3 0xe6e252861f0735 0x187e27584510799)) (q (w 0x18ee1c484a70ee1 0x1a3e2ce87390d1d 0x1a8e15787270285 0x1c6e257829909c1) (w 0x154a3b8c21f05ed 0xe8c04b80170666 0x105427483610066 0x47c08e813f027a)))))) (q (q (q (q (q (w 0x144428385730b36 0xf9c15685410a7a 0x1242019c2c301f2 0x12ac27a411d8886) (w 0xd8613d82ac823f 0xa0415543a385ea 0xa06375853d041a 0x1c3413d827d0a7d)) (q (w 0x9ee15f82810a8e 0x13fa140c3f109e9 0x17ea030c06300c2 0x1c0c10743f18182) (w 0xf74082868e89eb 0x1eda29fc1050cce 0x158c1e24553867e 0x80c23243138626))) (q (q (w 0xd0c22b43c583f6 0x16240ed846b006a 0xafc11582f70a8e 0x124423e8528806b) (w 0x76c1554343891e 0x674134846d0557 0x13a41af83a10a46 0xccc29e859d09d6)) (q (w 0xbdc21085470a92 0x1bca0cec3dd057e 0x23a134c5490b3a 0x12dc1ac4421809e) (w 0x14a6032870488db 0x1de22b1c3e10d1d 0x13c09b45fb867e 0xf743cb88b2826f)))) (q (q (q (w 0x1c0e34785168de7 0x1c3641884450c91 0x1c8420a83b10dd9 0xeb41d787aa8763) (w 0xf7427443af8762 0x1bb602d87188763 0x138223bc47708c9 0xb242f14721892e)) (q (w 0x1e5e12588848ef3 0x126624c849b004d 0x1bb223bc1e508ed 0x18c416449b8452) (w 0x133626884cc8ddb 0x134620a83dd10b5 0x17223d5c8290be1 0x171a2ebc5d70c9a))) (q (q (w 0x30e1d580c10186 0x2262326c0650281 0x13820d8c1b1001a 0x13ca3dbc4b70536) (w 0x15ba279c2cf0596 0x1fa414c2450496 0x17c3b7407f8d8e 0xa342d7405f8452)) (q (w 0xf742db46c78b82 0xcbc1dc476f8b86 0x211e28e88428773 0x178a1d7c105075d) (w 0x7e242dc69101fe 0x7e627284e906be 0x22a210c2450841 0x13c09a489980a2))))) (q (q (q (q (w 0x140038118916f 0x22e608286308233 0x4ca45dc2df116d 0x229a099c0b305ba) (w 0x14b245ec27d04fe 0xe8a296c547050a 0x145c28a87250a8e 0x11d416f88608747)) (q (w 0x22fe05980f085bf 0x13821bac3751169 0x230614d88b5895e 0x1a7634d846b0d39) (w 0x230e31c828d0d3d 0x56418828d0029 0x1552146c4cd09a9 0x2600680090022))) (q (q (w 0x120a006c2010d91 0x80624e849f015a 0x17822aac2cf0add 0x76c3d946c982a6) (w 0x1e861ef87a08f67 0x6c2394c72909c9 0x131c32248c583f6 0x1b4432548c78996)) (q (w 0x211c2b6464b918e 0x1e863d081530da3 0x197c30288b30b79 0x6ac16a8358908f) (w 0xe6e2b7839a85ab 0x198a345c6d10d15 0x1ab2331c631098a 0x56c37946d1908e)))) (q (q (q (w 0x5740ab85ca8de7 0x5740b285c68b97 0x172426785d4908f 0x4443f839a9193) (w 0x2636280088737 0x1a7e2e683c30d3d 0xde42e083c30b4d 0x1b622d3c4150d3e)) (q (w 0x14321e1c5d90786 0xf0a286c41507ba 0xf0e28685a707ba 0x2600483770c31) (w 0x1436350869d09d5 0x17060be8241060d 0x13422ecc56f0e69 0xf0c3b786b30d62))) (q (q (w 0xd8c02343c38b4e 0xb5e16b85c089a3 0x1b5a2d3c20b0e85 0x1fc22e0c66503b6) (w 0xddc34c42d985b2 0x162c37085e48c33 0x906120808e8d3f 0xba358c70f041d)) (q (w 0x82c116402f83a6 0x10ae2158772845b 0x107218ac3150689 0x56424d434582ee) (w 0x1b160ac88ac8937 0x952019c1530065 0x6b41a141918322 0x6c212ac245035b))))))) (q (q (q (q (q (q (w 0xc3c24e434383fe 0x1c3e0ed86b08db3 0x210a3a1c0ff0bd9 0x17b402d876f829e) (w 0x1dce30585c30d66 0x1fc62f480ff0d55 0x10723e6c3250f99 0x1c7c3e848ad8302)) (q (w 0x23361c983d69197 0x206210bc21708c9 0x14f438f82ad0e62 0x233e1c983d48e63) (w 0x210a468c3890f59 0x195c2ef85b100b6 0x180c2c585e88b63 0x16c62d885f29087))) (q (q (w 0x17d20cac19508c5 0x1fe2231c5cb108e 0x5dc1f2484780d6 0x1bc637882f687cb) (w 0x234e058817701d9 0x4ba364c6c90be9 0x5742ed48d582ee 0x180a364c6c902c6)) (q (w 0x167a46bc67102ba 0x5dc04748d98c4e 0x11602286dc91b7 0x71a2ccc5990645) (w 0x112a0e3c3dd057e 0xdb418b831f06ca 0xbb4316430d861a 0x237605c864c8dbb)))) (q (q (q (w 0xdb243cc25310f1 0x1e2a37ac3270dea 0xd2c1ea48df895a 0xc3c18583b48697) (w 0xf5638e87dc8617 0x14c2470c337065d 0x1fe2298c7010456 0xd2c1ab47f980ee)) (q (w 0xd5e11584868697 0xfe2061c0c307e1 0x149c2df43f1864e 0x1922471c17b01ce) (w 0x354401481f903e 0x6640d181949007 0xa24253875a832b 0x127a472c4e309ba))) (q (q (w 0x239e27087910f0a 0x6bc0d482a50ea5 0x6be0db86f08353 0x1eb2378c89b1001) (w 0x4c4264753871a 0x1772009c311061e 0x12e632786470972 0xeea3a1c7430d65)) (q (w 0x1a6a010c021003e 0x76c28a86ad0a52 0x23a617b87130a8e 0x19e4329c46b0ca5) (w 0x178433586730cd2 0x21cc2f546758cea 0xabc16185e30bca 0x1a7c28b87250e72))))) (q (q (q (q (w 0x194c30348eb89be 0x17f42fc86050bb6 0x16743a4876a8ca7 0x1dae28a85470a2e) (w 0xf2a1bdc37b0c0d 0x1b842b388ed820a 0x1204221866291df 0x1af2331c65b07f6)) (q (w 0x1f742a685730786 0xbd410f82688787 0x19dc15f85d70786 0x18cc267867084d3) (w 0x15b42a787dd0787 0x1ae235ec33f0792 0x76c13d47cb8f96 0x1a6c334863911e3))) (q (q (w 0x18f426786aa91e7 0x1a443e285b491eb 0x1f1634985f90d36 0x1b3632384cf0d99) (w 0x1a4c33481670b69 0x16dc0b3866a91ef 0x23ee0b385bc91f3 0x16ca47ec4cf0cb9)) (q (w 0x20fc3d8862d047e 0x87c3ee85e10bea 0x8fc2db483f8b9e 0x1dac47487b10c5a) (w 0x1acc33584df057e 0x15fa474c21f0bfa 0x173c391457f8456 0xb0c39148ff867e)))) (q (q (q (w 0x240e19f890181fe 0xf0a482c4cf0c65 0x181a483c8c902ca 0x19622a9c6af0aa6) (w 0x133c40346af86ee 0x214c15d80af0aae 0x15b42a785130a12 0x17342da83891032)) (q (w 0x5c40b987ad0d32 0x16fc2f1841d0296 0x1a4434a849507b6 0x1a62057c6a1057e) (w 0x19a2289c639099e 0x2be44b87b9015e 0x76c480805f0b51 0x21522d4c2bf067e))) (q (q (w 0x17ac2de88190aca 0x76c48145658b52 0x15962b286730bc2 0x16dc0ed82bf00bd) (w 0xe242b286ad0cd6 0x10740a581730f5a 0xbb431680af07b6 0x1d2439145658b7e)) (q (w 0x19e43a185c1067e 0xf6c2b286d70d66 0xaa4176862d015e 0x1f8a057c7b9112e) (w 0x112c232848f088a 0xc7c3d783630a42 0xe9420e840f02e6 0xb9c17685bf0f5a)))))) (q (q (q (q (q (w 0x2be05788970acb 0x1d6c2a384a70e61 0x9422d4c2c30fb6 0x230c27084a711a2) (w 0x16a60a885a90512 0xedc05c86bb11d5 0x15042b588190712 0xb9431685a503b6)) (q (w 0x216c34d85a90cd2 0x1a8434885f90bc6 0x16a60ed88fe8ad7 0x227c29482530e05) (w 0x18142f5806502a2 0x170615f85cf0b52 0x64c35e87b10b79 0x123c1c4821f047e))) (q (q (w 0x52c3d787ad0ed6 0x18b43a9841d081e 0xf6c2df856b0b82 0x123a2e0c0af0b9e) (w 0x103c0a587af107e 0x14742848753083a 0x19cc439856d0a9e 0x16fc2b585cf0b82)) (q (w 0x22722e0c3db015e 0x137c03285a50e4e 0x23a43d7848e8bc3 0x17940a88753081e) (w 0x15ac2e085fd0cd6 0x17061ed80af0b7e 0x1b4429485a50bb5 0xf2c2b6851d0a12)))) (q (q (q (w 0x52c0c487ad0712 0x15ac15485cf083a 0xb9431683db0b7e 0x17822d2c0af0b82) (w 0x17f435685e50d76 0x1704172862d0b4a 0xf6c05785bf0ad6 0x1204012821c8b4b)) (q (w 0x2e42e183bb047e 0x1ec40ea862d00aa 0x23fc2d4870509da 0x182c365874902a2) (w 0x21cc2b6851d0bda 0x1dca2d4c3db0dae 0x19e4172862d10da 0x21cc2b6851d0b52))) (q (q (w 0x169436b86b30e86 0x16fc05783db0ad6 0xbfc10a82ee8ad7 0x1ebc1b18465091e) (w 0x1eb41d2841d081e 0x2bc15485bf0ad6 0x229405f862a85ff 0x8ec25782a48ad7)) (q (w 0x110c08e84dd09c6 0x5ec44d83fb0982 0x199c347423b883a 0xaa411d82ee8b4b) (w 0x10740c082ff015e 0x8a40ce40af85fe 0x5ac2e685b50526 0xafc33d869502d2))))) (q (q (q (q (w 0x22c403481a28477 0x123c1b3875f091a 0x87c11485b50347 0x1a5c401863904f6) (w 0x18b411d869b03b6 0x102c349869105da 0xf6c24a8485015e 0x71e0e3819c8477)) (q (w 0xa4e18b8319080d 0x23ca11dc0af0476 0x18b434b81a3043e 0x52c47b880305da) (w 0x19a405782930476 0x13a410f83d48477 0x239c1b384a7091e 0xedc1d28257080e))) (q (q (w 0xafc1ed814504d2 0x9a6205816b02d2 0x1ab42db81db00bd 0x9a6057826885ff) (w 0x76c02f827b0b5d 0x17ea02fc2bf0f96 0x123c2de84690eba 0xafc02f821f0452)) (q (w 0x17e15f83db05fe 0xaac22c841f0791 0x1c7c29e833f03b6 0x1a240e342ff8b12) (w 0x13a421382ff0d72 0x1f742a385490b3a 0x68a1eac2bf092a 0x68e40182930e9a)))) (q (q (q (w 0xf5435688f10c79 0xf6c02f81a3043e 0x18b411d80af090a 0x146a02fc26905da) (w 0x129c27086c702ce 0x166c17984e90512 0x23ec35c42698a8e 0x166c3e0826887ab)) (q (w 0xafc1ed83d505fe 0x5406888be84d3 0xa2425384e10bae 0x151c2cd82f309d2) (w 0x5417f86cc802b 0x68c10f824b048a 0x2bc20583db04d2 0xafc176862d0476))) (q (q (w 0x9ea00ac05f0296 0x18f40d18269843e 0x1aa435688f903b6 0x2bc02f814b002a) (w 0x219200ac2ed0c5a 0x165c25784e104ae 0x5ac0d1824b048a 0xde42d986770816)) (q (w 0x8ec05780150cda 0x18f40e3863e802b 0x87c13486350c82 0xd8c232848f03aa) (w 0x1eb41d2840706ce 0x121424a82ed0c5a 0x17e00a80af0526 0x1c3431f829b120d))))))))) (q (q (q (q (q (q (q (q (w 0x7541e2826909c2 0x123c245844b092e 0xd9c1b1846108ca 0x1eb41d28407063e) (w 0xa4c24282ed0c5a 0xf0c02f8015015e 0x133c36a401585ce 0x5600a805f8c9e)) (q (w 0x64a0d1c56710e5 0x142440641c7802a 0x101c2d183a50752 0xf6c234836709d6) (w 0x152429e85a48477 0x87c3ee824b8a8e 0x16ac082823b091e 0x1492134c2bf07b6))) (q (q (w 0x1244247844508e6 0x151c28a852884f7 0x87c11f87dd0c5a 0xbfe395848f05e7) (w 0x1a4c34a867b0339 0x87c11f82f30c5a 0xbfc269848f090a 0x9a40c981050476)) (q (w 0xafc0578015092a 0x1adc267863e833b 0x6740e3815d0477 0x1ce4476419d815e) (w 0x14a43d685170712 0x6741e141c78c5a 0x9a614487b4833b 0x101c179c3a50f59)))) (q (q (q (w 0x6760ce88f485ff 0x90c44088831169 0x185c203859507ab 0x54057860904ae) (w 0xb94316441f833a 0x11661b3844a884f 0x15b428e8529084d 0xf6c34986b910e6)) (q (w 0x1f14316448d820a 0x165410f824d047a 0x18b4032870e892b 0x87c126823d0b7a) (w 0x123424a83790b2a 0x133c0e6423d820a 0x101c2ca824d0b76 0x12360ad82570c2e))) (q (q (w 0x8ea24ac4cf0d69 0x185c203823d091a 0x54057841f04ae 0x116417f423d833a) (w 0x5430080af0526 0x138414c827a85ff 0xf542ca84070752 0x8f40ce801505fe)) (q (w 0x2bc11d4015815e 0xf6c17281c684f7 0x13841b386fe838f 0xe9440482a1080e) (w 0x71c0ab87ad1192 0x1304217827b0a26 0x8f40ce8293002a 0x22d443f4015815e))))) (q (q (q (q (w 0x11841248243060a 0xee2057c3670b2a 0x1652003c007014e 0x5447a419d849a) (w 0x1c241401580be 0xe941d484a109c2 0x19a415f850c800f 0xab440584e8838f)) (q (w 0x9261cb8262847b 0x138414486bb0fb5 0x207c145875a84f7 0x5c40b984a71192) (w 0x19d420e878b0296 0x225c21783db0b7e 0xfda0b8c4c1002a 0x1eb43c58809092e))) (q (q (w 0x130421780150b7e 0xf0a0b8c89702e2 0x5c60b882ff857e 0xe24253885911d9) (w 0x16fc32987ad0f16 0x23b2182c42f07b6 0x142438f82ad10f2 0x17e42d1859b020a)) (q (w 0x166c11e41c7838e 0x8f62b6871f0a12 0xee63038553020a 0x12941eac0a70905) (w 0xee220fc3b7110e 0x8f447643b98a16 0xe241dc8605020a 0xc141fd81c7083e)))) (q (q (q (w 0x5415483db04ae 0x71e0b884c1085e 0xedc05c86bb0dc1 0x147438f88ed0712) (w 0x129c27485a30b36 0x414125827b047b 0x13041ed86690bf2 0x18ec3c5430582e2)) (q (w 0xf6c2df85cf0f5a 0x5fc1bd43b9885e 0x9ec125841d020a 0xa242d0841c8497) (w 0xcf41fb427b910e 0x9ec1c484970792 0x129c274859b0e3e 0x10bc1fd83db0496))) (q (q (w 0x10740a588ee8497 0x1efc43d80b90712 0x9ec11e84dc84f7 0xee41fd824b0bea) (w 0x541ed81c7060a 0x5c60b884c1085e 0x71e235872910e5 0x1b320b8c2ff02e1)) (q (w 0x1c7c1e4833f07ee 0x129c24b84e90b36 0x543c5838907b6 0x101c1b1831f0982) (w 0xa4c28987ad074a 0x1e2a0b8c2ff02e2 0xb9c0b8423d885e 0x9ee392853e8497)))))) (q (q (q (q (q (w 0xa6412442ff8a2e 0x926270849d093e 0x23bc2e280bf0bb9 0x52c0c383890bb6) (w 0xee420e87ad0586 0x5c412583db0b7e 0x5c445680150982 0x1a7439488ec82e3)) (q (w 0x133c32443058bf2 0x1b340e3837b8d9e 0x118418283d1020a 0x129c3d68389092e) (w 0x133c2d741c7847a 0xd9c1b181c6860b 0x5c414980070646 0x5415483db0496))) (q (q (w 0x17c47a84c1085e 0x560f58464800f 0x17e20b8c37706f5 0x34a0e3c69111de) (w 0xaf4391424b8656 0x5442ff43b981fe 0x546364866d0bce 0xedc42680a70949)) (q (w 0x2c406680ee87a3 0x123618b87f288b3 0x95c20e88e311cd 0x137421783f90f7e) (w 0xe5c241450b8956 0xaa412b887b093e 0x130425584dd0a4e 0xaf43b4450d800e)))) (q (q (q (w 0xf2c2ed85f50ada 0x162a28dc5cf11de 0x17942fe82bd0f8e 0x52c0a2851b0cd6) (w 0xfe43df841d0172 0x12ac26e842f07b6 0xb8228dc5270512 0x6e4404827503fa)) (q (w 0x12ac154851b091a 0xe941c48527085e 0x4bc02485b885c3 0x66416e82770212) (w 0x35c0a28857054a 0x17fa16ec3970fae 0x71a28dc6a911de 0x1a9405c88ef10fa))) (q (q (w 0x21fa0e3c0b90a36 0x118c14d885705be 0x1efc16e81c70476 0x10042b08443066e) (w 0x143443d838905c2 0x1e44217852707b6 0x1c26084ab09ba 0xb6616c8256838f)) (q (w 0x1e44124829910fe 0x71c26084ab0a4e 0xaa400980070552 0x71e3bc86a0800f) (w 0x129c27082890f39 0x1c7c2a7859b09d2 0xcfc16483c90ada 0x197c33285df0ca2))))) (q (q (q (q (w 0xdaa124c6570caa 0x14742ae864d0f9a 0xcfc1e4856d0ad2 0x64c28986cd00ca) (w 0xe2420e814b05d6 0x23d4174862d0f5a 0x52c3d683890492 0x13041ed8007083a)) (q (w 0x16c2124c5bf0816 0x19942ef85f31152 0x62431682e30cae 0xe2412482e50f72) (w 0x1c20e814b0f5a 0x15aa124c40b0b7e 0x17e431c81c701f6 0x71e33485e30b9a))) (q (q (w 0x6ba16ec71d1141 0x17d430185f10592 0x19407d86b0835f 0x17a20d7c1af05c3) (w 0x71c0d785dd099e 0x17b4170860a835f 0x1cda0d7c1af0d42 0x18f41648065036e)) (q (w 0x179433586ab0bfa 0x6140d786910d66 0xf1410a824f0c5a 0x165422281d5043e) (w 0x159429080af08ca 0xd9c21787ad1012 0xbcc20e814b081e 0x102c26085bf0492)))) (q (q (q (w 0x2bc37f823c815f 0xbcc404840f06ce 0x130421782490f5a 0x222c33740af8b7e) (w 0x68e0d1813e835f 0xedc1dd83890eed 0x165411f8550836f 0x195433184070cb2)) (q (w 0x95c30b80af000e 0x23f431841c785d2 0xfea124c007042b 0x93e1ff842f0ffe) (w 0x2372170c2eb0491 0x1942b681b70a3a 0xcfc46881930792 0xf6c31685130d9a))) (q (q (w 0x2bc260824f0526 0x24120e3c1c705c2 0x8ec46b819302ba 0x130412781c7078b) (w 0x71e47a82e1015e 0x1964203819d0ae9 0x95c30b82e3115a 0x6760e380af000e)) (q (w 0x71e32a86af0cc1 0x1932127c2dd0ef9 0x120c27042dd817e 0x166c27284a7093e) (w 0xe241cb83c90e3e 0x71c1ed83fb083e 0x1994330833f08d6 0x95c32d86550cbe))))))) (q (q (q (q (q (q (w 0x2e435d864c838f 0x1942b681b70a3a 0x1072170c1930792 0x12940d7840b82f6) (w 0x1b3419f82e10712 0x95c174862d05d6 0x130400381c70a26 0x1e1ed80af033a)) (q (w 0x1c28981710475 0x79a003c8f5033a 0x101a0cec36706c6 0x1d620e3c31f0642) (w 0x474271817f08e6 0x79e221841d01fa 0xbe41448721110d 0xd5437583f70a8e))) (q (q (w 0x7540f483c3041e 0x5fc15b822d10be 0xffc0a581290242 0x79c44b862d083a) (w 0x924174842f07f6 0x1072094c0af000e 0x12641db81af11c6 0x10bc1fd88970252)) (q (w 0x22b405780070982 0x1940c94129815e 0xbe42a386eb041e 0x9dc28988ab0296) (w 0x12bc27083c30512 0xacc15a87e30362 0x87c175844503aa 0x1654245847708ca)))) (q (q (q (w 0x18b41b18367038e 0x8f20bfc407033a 0x5fc23087ad092e 0xd8c1b384c1015e) (w 0xa4c17984070492 0x922003c0070252 0x1e3a003c00705c6 0xe941d487e90f22)) (q (w 0x18fc0ae85f0815f 0x111443184928253 0x57612b87350ade 0x13ca0bfc4ab0f21) (w 0x5fc16782cb0012 0x13bc16582cf02ba 0x9240d480af0372 0x1c260850b0956))) (q (q (w 0x1cd42aa81b88013 0x12ac124825705e6 0x2be24680070982 0x2ba0aec87f0bb1) (w 0x10bc29387910536 0x1304255850b0012 0x46415b4009800e 0x51443080d908ba)) (q (w 0x126420e88e30606 0x137443d87bf072e 0x10a4255824907f2 0x1c260800910ae) (w 0xb3c3c8887e815f 0x123417981b90596 0x215c2558249015e 0xb8c00384c10012))))) (q (q (q (q (w 0x42c09740098492 0x92c07280e7032e 0x1cd447382610f7e 0x149c1ac8257040e) (w 0x12ac16884dd0886 0x49c41d85b8815f 0xa6c35382b70242 0x117443f82e904ba)) (q (w 0x111c057885708ea 0x137422184010a4e 0xb4439685610956 0x100c20087eb05c6) (w 0x9242608009080a 0x1b62003c30b000e 0x11e419180098622 0x2be34084f10956))) (q (q (w 0x30606080c30be1 0x1eea061c2430359 0x1e14250410b88e6 0x46625683a509c2) (w 0x10bc26e844307f1 0x1972004c4ab0012 0x186a090c5e90586 0x103a093c13d0dc2)) (q (w 0x5020a2c4170b2a 0x14b43a5419d80b6 0x8ac45e822b0e02 0x9fc3b141a980ca) (w 0x14b417c41b18506 0x15620f3c74b038f 0xa920f4c3bf0782 0x16b409f420784f2)))) (q (q (q (w 0xe7c1d68308845b 0x138422183a68493 0x1efc224424b89c6 0xace07c813e84bb) (w 0x7ca15ac4f50281 0x26401b8019037e 0x50409f8211041e 0x6fe135851d0a66)) (q (w 0x26400c80370a01 0x193409f8211041e 0x6603285150dd6 0x153c17c81bf05ed) (w 0x84c0da8190806f 0x89c39283fd0f66 0x1e2428b85190446 0x2660ed805b1166))) (q (q (w 0xd520c8c33d079d 0xba431641b586c6 0x7ce185867e837f 0x105a15bc87b09b9) (w 0x131c35a42d1800e 0x11ec43784b700fe 0x1cf424584e309ba 0x1fc222868c80ff)) (q (w 0x111444d84b485c3 0x218432542f380fe 0xb84179800d0607 0xb863178214801b) (w 0x4642b083f90371 0x9d4140864b023e 0x3425b87b709c2 0x226c03f8443088a)))))) (q (q (q (q (q (w 0x49c32b400d838a 0x34289407f8d3e 0x49e1ee84148233 0x79a0dcc27f038d) (w 0x81c27141c7917a 0x6ac23641e789ba 0xa062e5866c840f 0x832179c3930c95)) (q (w 0x117c0f6420d8456 0x9410e804503fe 0x1244247836f06e2 0xbda012c23f00ea) (w 0x5dc43541ed845a 0x8b6145886883ff 0x672184c06506d5 0x60c049419d82b2))) (q (q (w 0x1adc0ab85d48307 0x55414043118c06 0xa0623185d30bfe 0xc7e17b871d0761) (w 0xc22046c8290119 0x19f2184c64d0e7e 0xf741d741c5838a 0xd66347854886ab)) (q (w 0xd0a1b5c44510e1 0x1aec0a84343885a 0xe96255849c82a3 0xd2a08cc3010231) (w 0x554116434b8e8e 0xe9e44d8480845b 0x1eb21d4c89b0895 0xc2c43d43ad8616)))) (q (q (q (w 0xebe18c88de8617 0xeda0ddc18f0375 0xc3c12540ad815a 0xc8619083ae8497) (w 0x7b2056c0a70159 0x21fa0f6c05b0452 0x1282165c2cf0596 0x17bc1e542cf87aa)) (q (w 0xd661ac82f6875f 0xbfe15f82ff0e0d 0xfde2e880bf0c79 0x1292182c3050b75) (w 0x1292056c397015a 0x20c21fcc39704c2 0xde418243ff892a 0x47c10284f08807))) (q (q (w 0x3dc0bb88b6880b 0x103e13f87da880f 0x1f4220fc17708b1 0xfc41da44298712) (w 0x119a0f9c3ab03e6 0x18b21a1c4610686 0x572176c2ed0456 0xc6e18d87b70546)) (q (w 0xc6a086c3530219 0xb7e246852705be 0x9a18dc4710fc1 0x66425243ab895e) (w 0xedc1eb8849014a 0x233c1c9802306a6 0xa40b780ee8047 0xeae1d5834282df))))) (q (q (q (q (w 0x95a1bac3750829 0x94c42783f18046 0x1a1c1eb80f7055a 0x223c0cb442d8726) (w 0x1e0c2068353014e 0x95c12982ad01ee 0x13a4253849d0942 0x1a1c1c9842d07b6)) (q (w 0x2392216c59d0e4a 0x40dd4447857e 0x150c15740018952 0x86431641bb89d6) (w 0x3cc13b80ee8433 0x460e4801081e7 0x195c07d85cf0bbd 0x5642d7427789be))) (q (q (w 0x22e431e41598c66 0x11660bf815c8897 0xdbc1c583270fd9 0xdc61b4811906e2) (w 0xd761ae835f08a5 0x57208ec11d0645 0x149c0bf842f04ea 0xe341db415d823e)) (q (w 0x80610084e086bf 0x1ad20aec40502b9 0x188c239838b8392 0x138c18b80fd0922) (w 0x12ec22184dd095e 0x5660ac85f0885f 0x114e03680cf0291 0x1176114805b006d)))) (q (q (q (w 0x117e36a82c90bd1 0x1b82230c01f0ec1 0x4d2231c7db0b5a 0x14e029820906ce) (w 0x82605480a50ab5 0xd240258045008d 0xa52023c06b0df2 0x13fc29d84bf017a)) (q (w 0x99c0cf851f0952 0x1334064404b8136 0x13ec27e850f0576 0x18d4306864109ee) (w 0x1302035c22f0466 0x13543ab81bd110a 0x18e42a3806b018a 0x17402c853d043a))) (q (q (w 0x12c3cc82ad00aa 0x7b431681d503be 0x18d43068641057e 0x6f61178233043e) (w 0x18fc47a84a70761 0x1304205885109c2 0x46c2ee82570c96 0x2ec04b84d50b92)) (q (w 0x2040358095018a 0x166c09f805700b2 0x14f428885070a8e 0xaa40de82af0a82) (w 0x15e14482bf089a 0x143c12c84c90191 0x13fc27d82910a6e 0x16404d82670096)))))))) (q (q (q (q (q (q (q (w 0x145429e813f055a 0x1c4c2a381df03b2 0x190415f805705ee 0xdba025c6350c1a) (w 0x213c1c488f50322 0x135412b864b094a 0x18e402a8253099a 0x1c7c3d8813f055a)) (q (w 0x11342a385150a7a 0x12c3244057857e 0x15c3ee82f5046e 0x1144273404b857e) (w 0x23d424f83cf094e 0x192c12b828d10a2 0x96404a809f089a 0x8cc27e8535118e))) (q (q (w 0xbd40ec825304ce 0x151c15782ad0fba 0x145439287390b3a 0x1834025813d0a2e) (w 0x12e15f82a90c82 0x12c1d181b10279 0x1a40a4404b857e 0xafc1d140578212)) (q (w 0x1514101801080b3 0x95c08680fd0922 0x137413c888f07a2 0x1b041f98443110e) (w 0x10ba008c3930d0e 0x1a1c36083e907da 0xc643ea841080d7 0xec08b4081862e)))) (q (q (q (w 0x1dd42ad8209028e 0x95c0358081075a 0x441c9840d07a2 0xa3426084cf0552) (w 0xb3c27040118c96 0x135c18d88c480d7 0x12b425783230b2a 0x23c4338408180d6)) (q (w 0x133c11c82430c5a 0xf542514097843e 0x25c2ca40c589c2 0x12b425783230d6a) (w 0x95c1d38445018a 0xc9c36a80810d9a 0xda41da83b70232 0x1b043438011000e))) (q (q (w 0x192c15484c1099e 0x21d41704081851a 0x1e4301862d11da 0xdbc10f805500ee) (w 0xc8c26b88090b2a 0x1ba42a286f5008a 0x2041c48397071a 0xf6c00888f5000e)) (q (w 0x1b04154864b051a 0x262008c4cf0d0e 0x1b34301862d02b6 0x135c47a807700f2) (w 0x233c1b783050d6e 0xd240238417008a 0x1afc342864b051a 0x1160188011099e))))) (q (q (q (q (w 0xe34256806b076d 0xfd4040c32300f3 0x3141db409986a2 0x95c400838d095a) (w 0xa3402281190132 0x1a1c36082a90c96 0x1161b484c1099e 0xc8c37488110a89)) (q (w 0x26634386c100f2 0x42c247821703d5 0x31626b834708e2 0x95c3d480ad0a89) (w 0x1142678099018a 0x1304325828d0552 0x1ad42578200815b 0xd94222848f012e))) (q (q (w 0x2bc36a80ad0732 0x1b340088317063a 0x133c04c80c504ae 0xa3415484c1008a) (w 0x12bc1c540458c96 0xc2c15b84e30922 0x11143ef40978d0e 0xefc1e085228133)) (q (w 0x1d6c2a68573082a 0x232448387d306b6 0xa2414d82bf0646 0x137427086710886) (w 0x1ad413284af0e36 0xe3447a83dd0132 0x1b0426280970726 0x1adc02286870d0a)))) (q (q (q (w 0x57436a828d082e 0x130400884cb0c96 0xb9c4834097899e 0x15c0108544815b) (w 0x58c2dd85e90842 0x344173867102ce 0xa342678803015a 0x16ea057c14b0c96)) (q (w 0x56c15085e905ae 0x180c18888d702a6 0x4420b86b7015e 0x2be04b84cf0982) (w 0x1f24185838d0185 0x130426786870c96 0xa0c42140c3851a 0x17a43a8803300b2))) (q (q (w 0x187435f86850552 0x236a019c4cf0c06 0x16ec02a8245009e 0x1a6402c87b1027e) (w 0x30c33880330c06 0x101436a80af008a 0x105c35b864b012e 0xce26784c10022)) (q (w 0x3dc08288cd11e9 0xa3426786030066 0x2382019c0110c96 0x5a422381490042) (w 0x3441dd80f70fe2 0x14241b087da8193 0x3241e5856d0a9e 0x10341c488f507ba)))))) (q (q (q (q (q (w 0xafc01980d1077a 0x1adc02280c30ce2 0x101436a828d082e 0x192c2608011012e) (w 0x1382019c0af099e 0xa2c152875b094e 0x69c0d582f1057e 0x4404b84050daa)) (q (w 0x2bc267864b0982 0x19c2061c0331192 0x1adc1ee80c305ce 0x25c20286d5082e) (w 0x133c32584c10022 0xe4c1f883d08187 0x1a1c154864b051a 0x23d2064c011099e))) (q (q (w 0x42a061c0c90186 0x13b42cf86cd067a 0xf740618603017e 0xcc46480c911ea) (w 0x25c20286d5015e 0x130432584170d6e 0x133c02286990022 0xc641c683ac8023)) (q (w 0x4430c837a8067 0x1512022c4cf0d6e 0x95c2ad82090df2 0xe4c206888f07a2) (w 0x192c14682a9008a 0x5d44214045899e 0x2dc21686710a2e 0xfbc0a585e90242)))) (q (q (q (w 0x8c20e828907b6 0x12ac12b88870daa 0xf4419180b9094e 0xfac19083b700d6) (w 0x192c1468393008a 0x1b0426080110552 0x1f0a011c4cf0d0e 0xaa42f4812107c2)) (q (w 0xa3401182d0808b 0x441bd87ef0c96 0x2012035c4cf0d32 0x12ac1d2849f072e) (w 0x23bc0a38602812f 0x2be05c83710712 0xcdc3df8257076a 0x1cf411e820107b6))) (q (q (w 0x44154828d02ba 0x23d426786870d82 0x192c255806b0046 0x51c18840b78982) (w 0x1efc12b837105be 0x57439e823d0402 0xaa41468413016e 0x133c34386c10022)) (q (w 0x192c255806b0046 0x2bc12b40b78982 0x52c3bf83db03e6 0x10743c5815d0402) (w 0xa3425580b70d6e 0x130400882a90c96 0x23d426786870d82 0x1b82057c06b0046))))) (q (q (q (q (w 0x9ec02c8549081e 0x192c30188d7020a 0x19c415f802311ea 0x2de26780af0daa) (w 0x164437483510329 0x1e4426e881104ae 0x192c146823d0402 0x1a1c26080110552)) (q (w 0x30e057806b099e 0x180a064c0bf0dc1 0x180a084c0c905ce 0x17a43f888c90fce) (w 0x19c40c082a102ea 0x168c2a7851d0fb6 0xf6c0a5828909ca 0x8c20b841d09c6))) (q (q (w 0x129c26780af0daa 0x232208bc4c10186 0x1f6c33882a10212 0x1b5401188f50982) (w 0x42614484cf015e 0x1142dd80570a89 0xeec1c48167065a 0xa8406883bd0ce2)) (q (w 0x192c1468803015a 0x1ac01188f50982 0x129c26780af0daa 0xc42022c14b0186) (w 0x42402280b70542 0x14742a784c109c6 0x1adc1ee84e50b46 0x129c01188f5022e)))) (q (q (q (w 0x133c05786d50186 0xbf445586e2808b 0x484338882f05ca 0x75435182b9057e) (w 0x4141b7846500aa 0x2e405280a1068e 0x200c1db83230c06 0x1ba42a283971022)) (q (w 0x11a423586cd0dbe 0xdec154828d008a 0x23d434386c10022 0x2bc36a806b0046) (w 0x130406184ad099e 0x69c00a40458c96 0x20441918449068e 0x1b7c17286e90a8a))) (q (q (w 0xa34234846b0d9a 0x1b04008837b0552 0x2bc36a806b0d0e 0x11432584ad099e) (w 0x1bea00ac0c30982 0x95c191814300aa 0xedc1e888870172 0x147438f88ed0712)) (q (w 0x5427285a30b36 0xa3430180b7020a 0x1ac34386c10552 0x136c32584ad094e) (w 0xf7406184c1008a 0x2bc36a802311ea 0x2b617380a1899e 0x13041bd82ed0811))))))) (q (q (q (q (q (q (w 0x1fe43748544816f 0xafc05b846b0d9a 0x28440180ad0ce2 0x441bd864b051a) (w 0x133c05786d500d6 0x30c260804509b6 0x1fc411b8358808b 0x98c33883050242)) (q (w 0x200c0ba817302da 0x23d4008837b0552 0x12bc05786d50046 0x10740a5841707b6) (w 0x130426780450d6e 0x46325828d0186 0x1643ad827f0dc1 0x133c05786d5057e))) (q (q (w 0x23d408280c3094e 0x147406440598046 0x61c27288c90b46 0x180c02c8671002a) (w 0x10741ed814b0022 0x23d402286b7082e 0x133c05786d50046 0x15a008c0c3094e)) (q (w 0x25c08f401582d6 0x11609680f48047 0x15b4247854f0ee1 0x1a0c07f83cd08d2) (w 0x1f6a02cc2bf07c2 0x802035c2bf04d2 0x1c6c255845905b2 0x286003864a812f)))) (q (q (q (w 0x192a056c8570c95 0x17431c40af909e 0x2fc464405d8b5e 0x53c3cd82b2816f) (w 0x192a061c05b01f2 0xb9c2f840c9894a 0x45e25982d48213 0x1e003889507d1)) (q (w 0x18b208dc7170c95 0x4142fb411f86d6 0x4b612f864a8243 0x192a0a1c4af0c95) (w 0x12843254147893a 0x5b6384864a82d3 0x192a0b9c4ab0c95 0xe3432541918962))) (q (q (w 0x6c61c7864a834f 0x192a0dec3910c95 0x12b432541d9872e 0x7ce130864a83d7) (w 0x192a100c7830c95 0x12f432542038eca 0x8763ec864a8413 0x192a117c7fd0c95)) (q (w 0x44c32542338db6 0x8de408864a8227 0x192a11cc8170c95 0x9cc325424390a2) (w 0x9e013864a848b 0x192a12cc83d0c95 0x1cd4325425f8fca 0x996447864a84c3))))) (q (q (q (q (w 0x192a134c88d0c95 0x10432542739096 0x9e6215864a8083 0x192a13dc40d0c95) (w 0x233c32542838a4e 0x4e009864a852b 0x192a152c8030c95 0xe9432542ad8736)) (q (w 0xaee39e864a8567 0x192a004c0090c95 0x1fec32542cf8ac6 0xb5622c864a85a3) (w 0x192a0bfc17f0c95 0xfe4325410d821a 0xb6617f864a85af 0x192a16fc3ab0c95))) (q (q (w 0x57432540238046 0x1e603c864a82bb 0x192a170c35f0c95 0x25c32540338066) (w 0x206040864a812f 0x192a08bc1170c95 0x23043254007800e 0xbc62c0845685db)) (q (w 0x21020c3c187016d 0x18ca09bc2db026e 0x18ca17ec5f105ce 0x54c08442ff839a) (w 0xc6e3d385ae8623 0xc1a18ec2c30e5d 0x4ac0c14321839a 0x177441c802b01ea)))) (q (q (q (w 0xc1c17385f102a6 0xbf219bc14b0542 0xbf21a4c15702ca 0x10042ee815f029a) (w 0x5362e483490c7e 0x5840afc31b0c7d 0x53c0af416182c6 0x584319810902a6)) (q (w 0xbf20a9c14d029f 0x100431f815b02ce 0x183a0afc1530bba 0x15e02b81ff0162) (w 0xb402b87a51111 0x15e31b86430ac2 0x114c067812503fd 0x190c31b856100ae))) (q (q (w 0x22c024888880af 0x13c0c140cf8292 0xa5c42082fb024b 0x4a431982db0642) (w 0x57c2d7802d00ae 0x54c2ee85610802 0x52c31b8643029a 0xbec075812480af)) (q (w 0xc8414b81371082 0x52c094863305b6 0x5ba092c7a700ae 0x12408381231112) (w 0x204a09bc08b019e 0x234c41881c903a2 0x41c30788bb0266 0x1a403686391112)))))) (q (q (q (q (q (w 0x1e9c31f813700e6 0x22ec0998830826f 0x4dc014802b020e 0x49602b814b024a) (w 0x496092814f0bb9 0x18cc0b2841b0c7d 0x4942e4805705ce 0x17c40ab88328267)) (q (w 0x52c09285c90266 0x56c419412580ae 0x16bc02b814b0be2 0x20ca099c2e7024a) (w 0x52c099863302ce 0x15e09285af00ae 0x10742ee83110c7d 0xbec04941258296))) (q (q (w 0x58c35d863e8267 0x4962ee81250c66 0xbfa022c0450831 0x52c07688890252) (w 0x33c094863281db 0x3b4059812305f6 0x22c0488049008a 0x4a2048c1250296)) (q (w 0xc1c307863308a6 0x52c09581230162 0x183a067c1250092 0x183a076c06900da) (w 0x7e01d80a5003e 0x4a207ac14b01e9 0xbec319812b868a 0x1140674137824a)))) (q (q (q (w 0x3d4092814b0126 0x4940598136808b 0x3d405880ed008a 0x183a022c1250122) (w 0x3bc058812308a6 0x494024814b1112 0x13c42086330256 0x4ba048c045024a)) (q (w 0xbec41c8089003e 0x4940a58297053a 0x1074094401f81ca 0x18cc0a588890113) (w 0x24e0228091003e 0x52c04980690111 0x114048801f0c66 0x7e048814b0116))) (q (q (w 0x1160a580910115 0x2c402280ed0111 0x4940a5801f01de 0x1140998632808b) (w 0x52c048801f01e6 0x183c01e8052803f 0x4bc05a80b10646 0x4940a586370c86)) (q (w 0x32c05880f0807b 0x18cc153812901da 0x52c0d5803d1072 0x32c078403d824a) (w 0xb4c319812901da 0x20c405988d504ea 0xf6092814b007a 0x29405583b70985))))) (q (q (w 0xb401e803b0c1e 0x20c042802b0052 0xcfc2bf403d803e 0x123c323864908d6) (w 0x3c2022c20503fa 0x18f402288310536 0x235409883f3036a 0x2c4314872f0c72)) (q (w 0x1a403981070196 0x18cc09480ed00e2 0x190c31f803d066e 0x15c327814b0c6e) (w 0xac014802d024a 0x7c041808500aa 0x16c125068a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,1582191371073917348503010435743750),(3,70428341721281187605496002),(4,1139547611097473245),(6,1139547611097325760),(7,195),(8,483383),(9,1597626),(10,716158662482206859),(12,8377647825138995449960361045000223),(13,60452784991338113027678348),(15,689130466707947553),(16,14429577351),(17,9335174021863828021434),(18,1085481322133446801),(19,136905574146274),(22,689130467177709601),(23,128103306305670),(25,14430150862),(26,20771479611373918284407259527203119136),(27,71946493676246668789299004826024402958),(32,120410953048203),(35,113813211979915),(37,309517350985362219609727647761),(44,596724881225056973188738842653),(46,927820691699654671),(47,2064508),(48,122406174417886809864421391),(51,118211594018951),(53,940931153109499728499986358304),(55,932325396946477110),(60,136903627808954),(63,86446239720617418101612566),(64,75264044954694361175048378),(70,596756014348905416957197648008),(75,1139547610224795834),(76,16712081577),(80,121510666363086),(81,544757697290793403921059741836),(86,139104932946146),(87,124259512541362),(91,83566574952471),(96,117658348617751),(97,18136064221712409658892305),(98,8892389103253648261258),(99,225322920576877649162462814222),(100,15168323762),(105,118210788794503),(126,136905372827849),(131,716158662817660982),(132,12952453150),(133,132506923385005),(134,1058466323385000075),(137,120410080764051),(139,1139542662825124021),(140,139104932995150),(141,139104932741298),(142,75264524628591471094153392),(143,136905372278830),(144,94905288935630121780789279),(146,10469425185),(147,12987070831177367224352),(148,1008893182312103969),(150,12148170899),(161,16712114357),(162,76171218979794943164678300),(163,16376414418),(168,105563720744993),(172,864777999537848353),(174,16980582620),(180,16376283314),(182,873801144060690566),(184,16106922063),(185,16980582645),(191,16980582569),(195,8301904116411758010391),(200,16980549845),(201,1294366),(202,76171182131329593450250374),(203,873796743799586950),(204,124804368777350),(206,10551830369978246414353),(207,14905419600110310195234),(208,873791246241448070),(209,264946977058585738679398121486),(210,873797843311214726),(211,14430150867),(212,34155069282441135797829663),(214,9187564032778806100141),(215,968389380619354264),(216,14698586323),(217,2089335797133173826439968242941962),(219,64985297241889629805297678),(220,19647073926784454924361742),(221,37782916774041237999403034),(222,14295916691),(223,1531950),(224,1621361843598065703),(226,1597518),(227,195614173281016867888986054670),(229,594269253716565678909459382412),(230,12953460790),(236,14430134419),(240,10994736881380184383498),(241,13282196222757367775272),(243,1121523863450353816),(244,123314123386405014953541657),(245,16712114389),(246,19647258389713345988214801),(249,12550824083),(252,63140865388219903370051416335550316610),(256,120410953302170),(257,124259512524954),(259,9335174029561348718773),(260,1135043460707549394),(262,11142342363015744405542),(266,1523770),(267,8707921662516351344815),(268,11879440430),(270,139103389278421),(278,2398324453952106733582),(279,136904366022869),(281,14698602694),(283,118211393167507),(284,120410953343177),(285,1835104),(286,136905574187208),(288,7121222423158084190348),(289,1017933926738903186),(290,124259512541365),(292,34458075608697675058839570),(293,9187564041576040202424),(295,309519165923766780676683456544),(296,37783211917454912755327005),(298,9187564032778806075537),(299,1917155),(300,136904365793461),(301,11289920815357093109778),(302,1080992018103337110),(303,8338914712448710787126),(304,139104932872370),(305,102266662445202),(306,14698602631),(308,134155586986199),(310,517249969341432039186687935647780430217282),(313,124259244089530),(315,8043618172539943247899),(316,128107803238554),(317,14698602646),(320,1008911880251703329),(321,16980582584),(326,214),(329,1135030266232520905),(330,120960977658058),(338,14429708435),(341,11585037196439035723823),(342,8412697199990147481768),(345,139104932872402),(346,14508844018487257410486286),(347,9187577545228029640898),(349,16980582632),(357,1139535512979595432),(359,126037084298715317290639386),(360,136904366006482),(362,1139547610224689324),(363,124259243876499),(364,37782510941170765540876302),(366,86441110935733452277014553),(367,1121525514999775400),(368,14430150806),(374,16711590041),(376,1562808451506716714),(377,14698602707),(381,869293696008462390),(384,139104932995265),(385,139104932954300),(386,1179664),(388,23879015370789649801011222),(389,128107534762190),(390,9150670556727625769158),(393,2434136767347830231678982132613144),(394,120410886234317),(398,716141064322727965),(399,309520072249192106574746091552),(400,869298094524858422),(404,113812943519879),(407,113263121064070),(408,1058466323318300872),(417,1058470170803470504),(418,123705595469969),(420,53329938096153),(421,1053963273782313099),(426,37782510941182860168790047),(427,13577312604388730609711),(430,199018786078797),(440,626472924181670083335005159566),(442,8276094665860160089353458796740640),(445,1966192),(468,136355617013960),(470,118211594535112),(471,27808651527870649867649038),(476,27808651491859996669722653),(481,1572928),(482,123158188507169),(498,56825306493165181198278795),(501,15101288653),(507,981868287690530839),(509,8412728729037172129949),(510,3481903),(511,12081004712),(513,9664471119),(515,66497856833785376866967579),(517,15100780697),(527,7932807100959110078600),(531,1581102),(532,12766097227253968789533),(544,13724918087124272185396),(548,131957033337000),(549,981886976972283931),(558,8782530966338704681682979587874833),(559,1134992874849968189),(560,13892771975),(561,309512515282083774287235506198),(571,1058458625931436205),(575,129207314800775),(580,1053944571010342955),(589,2398346971400487747601),(604,5111761502066994175337067939487770),(608,248),(609,2031830),(614,87),(616,66800715464475091397607563),(618,1753174),(619,1085496716705767594),(620,132506923163821),(636,120410415939723),(641,15089887040847405711394),(642,3481969),(644,3547451),(649,1687630),(650,3383583),(664,34154552733070276633559054),(665,3547439),(668,3383607),(670,3383611),(674,80273610948710),(679,3547457),(683,11585118278274758623261),(684,15052993570294320398402),(685,1058466323049865370),(697,3514721),(702,34156139382775536758947882),(705,1445724207648178236),(708,3383659),(709,10551803340134145040406),(716,76473708761178723988340930),(718,3416445),(723,7637843846113057095727),(726,2629919),(735,1135028616763613340),(747,136349642924089),(775,80273610948662),(776,837749804301860922),(778,995415378779332754),(783,7708172341677700124820318760296474),(786,123617277192009961460531234),(787,13892698187),(790,1425454),(806,10551893420373096783894),(823,968389379210018962),(833,4612172457219889520669),(837,309517351944682983435171766286),(856,14508844018487257410519054),(858,98967590600806),(861,1843233),(866,2398328957001978265617),(870,1917034),(873,1080977173152276544),(878,1302574),(879,129758144356491),(880,10551947470165694996502),(882,1058459725644292241),(883,1292568830941724704),(884,14430101639),(885,3383599),(886,1002758937318736161087940681743),(887,131951059845217),(888,76171514199766512648683714),(889,309514329630174494103362068497),(890,118211393167499),(891,68916594069877852527411339),(893,129206509478030),(894,118211392708743),(896,11806425149669892284448),(898,10551947470165694996494),(901,2170465435547780508135207559380998),(904,8412728725739107090582),(906,139104396075240),(908,19647258394216945615552526),(911,3383643),(914,3416379),(921,1878069771875614780),(924,3416411),(925,118211393167502),(928,9799024774),(930,113813211955339),(933,19647110820264355939139598),(935,14508844000472858901004302),(938,19647110820272602746191886),(939,118211392684167),(941,37783211921949166198521888),(947,96718234826095207838384153),(950,11142315338119445266446),(951,10551947454772330766350),(954,129207314800782),(957,3416427),(958,14020088508102268911676),(959,118211393167510),(960,1445706064028385306),(963,120410617782426),(964,264946673646399610962649014289),(966,113812742332555),(969,648548036309671951),(970,783705503623798799),(971,136905372278929),(973,1292566082363932698),(974,11806479192865420607517),(975,13356005721448725102666),(976,32342344752912628957028366),(977,12765709902292852490266),(979,15100747921),(980,13893189767),(981,927828388281180175),(983,15906644173),(990,986403780672577675),(991,128107534688406),(999,14429634643),(1002,9335137998014275797193),(1005,11806479192865622130720),(1006,11806479192865622065184),(1018,981863890114265167),(1019,282280554205729115229634494482),(1020,129206509101195),(1031,15100780689),(1034,118211594543305),(1037,7637596123391385321518),(1038,131955220553782),(1040,131956428365878),(1041,79171347406902),(1042,113257281404945),(1043,14020088505352482938909),(1045,131956428898358),(1046,122407096840658888262115334),(1047,1026944423521960093),(1048,98967590600758),(1050,11744493598),(1051,932330345151381558),(1052,869298643206905910),(1056,869296444452053046),(1058,309519165923766777377276010522),(1059,129206508986507),(1060,873796744135131270),(1070,1080987069697228864),(1075,1080987069696950302),(1083,15101075609),(1087,124806650757288),(1091,1121514518809747640),(1092,716156463526002742),(1096,1012654900665982928595003260938),(1097,1058466323049701515),(1099,15100797085),(1100,7563885732482690171016),(1104,11806425149670160719904),(1105,1876023),(1106,11806208974138932191257),(1107,23878056036510077672480790),(1110,15101075613),(1111,15100797081),(1118,23878388113937700028153887),(1123,115),(1124,1245208),(1125,15237573604870793191453),(1132,512550096525354522710328467478),(1142,12765561280206010277919),(1143,27808651527885493341773846),(1146,1785946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576238,get4 s2576238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa3201ec3450249 0x41c0a4804581a2 0x52c41c86330252 0x7c0158029024a) (w 0x2222015c03d005a 0x41c0a480e307ca 0x7c01481250296 0xc82029c02b005a)) (q (w 0x14c094863301d2 0x7c015814b007a 0x3c4120884080af 0x14c0948633005a) (w 0xb60a58057007a 0xb4027884101e1 0x4a431981250296 0xb602b803d00a6))) (q (q (w 0x2cc07582fb060d 0x18cc01681250296 0xf401580530252 0x22bc31f401f803e) (w 0x16bc319815902ce 0x56c084402b803e 0x7c2d788770c7e 0xd2431f401f8056)) (q (w 0x7e00f85c90d76 0x160a015c8350c51 0x193c23587dd057e 0xb600f84a702e6) (w 0x20bc04c844303cd 0x18dc32184c10816 0xca201ec41d0302 0x1dfc11b80d90042)))) (q (q (q (w 0x190c20b83fb051a 0x10740bd88970c6e 0x16bc01e8649104a 0x29c13d4021901e) (w 0x16ba01ec243015e 0xddc1bc8649011a 0x1d6c31940538c86 0x39c3378175063a)) (q (w 0x824271841d0512 0x841f685dd0c9e 0xfc01c80530c7e 0x8e430783390c72) (w 0xc8c1ed82650466 0x80c1eb82010f0e 0xbcc31b801f04f2 0x7cc13484a7048a))) (q (q (w 0x190c12b803d015e 0x9ec132860f1126 0xf405781f305e6 0x454132825e8073) (w 0x9ea01cc039007a 0x10c132860f014a 0xfe179829507ae 0xbcc12b88370ab5)) (q (w 0x10e13d82650072 0x193c1f687151041 0x11a428b859d104e 0x17c42ee84650b16) (w 0x44408680410c62 0xf4c052860f1126 0x99401f83db003e 0xc2c31c827b0172))))) (q (q (q (q (w 0x1922020c2f30086 0x18e41bb84c101fa 0x116c0218233065e 0x99402082010072) (w 0xb0c399851680a7 0x18a417486310b16 0xfb42ee864f0612 0x129c029863f0042)) (q (w 0x212406a81690be2 0x80419e83530332 0xbcc31b801f0082 0x99401f83db0072) (w 0x9ec05c8233064a 0xe201fc0430c72 0x1aa01cc03f04ae 0x1062a7803f8b36))) (q (q (w 0x190a021c1f503c1 0x1bdc1b640539146 0x37202bc0530dea 0x15a035c0a908c2) (w 0xc3c03583b3034e 0x1ae0b9823c80af 0x1d02038c0110429 0x15c039c0a908c2)) (q (w 0x2a423080da80af 0x2161c283048107 0x15c1d9878d00e5 0x11602b80450106) (w 0xdea02bc2f30519 0x2052039c23b010a 0x1141da4083808a 0x1342688134810b)))) (q (q (q (w 0x22622284e2809b 0x1c42046c0530645 0x14c2cc409180a6 0x29602982ac8127) (w 0xb52054c0530495 0x14c08e40ab80a6 0x2ce02983708163 0x1a04bc053012d)) (q (w 0x14c040400780a6 0x20631282f480a7 0x1a1205ac1eb0119 0x28420b40cb899e) (w 0x32e0658634819f 0x35606580bb1121 0x4fa06cc0a102b9 0x16b445240db8dce))) (q (q (w 0x1d5a06ec15505ba 0x1e6c09e407b80f6 0x504376813c81c7 0x3341db40e58196) (w 0x3340ec83b681d3 0x3ae065870a819b 0x9b2076c0cb0ab1 0x32c41640ef8196)) (q (w 0x3ce06581b281e3 0x18201ac0cb0069 0x32c0fc40618196 0xde065803681eb) (w 0x6207ec0cb03d1 0x32c18940198196 0xe0658002820f 0x1172086c0cb06e9)))))) (q (q (q (q (q (w 0xba401240cb8196 0x44609c8276804b 0x13e208ac3010019 0x15c1ec403b8076) (w 0xa3201dc03b069e 0x1b7c062403d807a 0x7c43fb40c588e2 0x3f4093411d8386)) (q (w 0xaec0bf825c8247 0x4a643f8342824b 0x232095c4d90c59 0x50c0b4412f88e2) (w 0xa7c183412d825a 0xb8c0384131848e 0x1c400f4133803e 0x52c20e8280826b))) (q (q (w 0x50e0f58168826f 0x20c3bf4149834e 0x1d603a862c8107 0x3b2012c0250c59) (w 0x4cc1e2414b8a06 0x4ce09a82eb0d76 0xbac30780110c21 0xcac44c8052829b)) (q (w 0x35c00583bb003a 0xbac260806d02d6 0x79a005c2a5029a 0x22c01784e3039e) (w 0x14173816b0982 0x54068804900d2 0x6c416840058016 0x561a380b48017)))) (q (q (q (w 0x760c7818d0425 0x140c017c0fd0219 0x2ba024c373051e 0x1882034c1970332) (w 0xee2036c18d041a 0xd1c04840b587be 0xccc07a409186de 0x8431f40d1882a)) (q (w 0x3d639d808c81af 0x24a07ec7d50751 0x95c10e830d064e 0x6441948092821b) (w 0x3f623780fc8127 0x3240a38093032d 0x3241a581968127 0x8c411a80008193))) (q (q (w 0x4843ee88a104ce 0x145c28a87250a8e 0xafc23186e101c6 0x26c08e4001820a) (w 0x48415787db0fba 0x145c28a87250a8e 0xf2a04dc105057e 0xf7428b87390f9e)) (q (w 0x4763bf808c81c7 0xf7446c414785c2 0x14cc00e8036829b 0x11c42218052829f) (w 0x87c0a9c48f0922 0x8fc0a941558fba 0x17c02e82d882af 0x3640ab87f50022))))) (q (q (q (q (w 0x854289828d0026 0x46260813905de 0x4600881710a25 0x1e8c2b6871f0081) (w 0x144c02f833f07ba 0x8c10a81050d9a 0x23d414682570142 0x4611d84c10022)) (q (w 0xada011c79b027d 0x1372020c2f302e6 0x17617981730616 0xc82082c0390519) (w 0x55e150883902f2 0x17720acc1eb09c1 0x95c01e40d781ae 0x28c149801a82b7))) (q (q (w 0xbec418804f04e6 0x4c419081570532 0x16bc15c84c102fa 0x135425c83850376) (w 0x193c1aa83dd08d6 0x18b436681db04ae 0x56c225863d0c7e 0x764131401b8c92)) (q (w 0x13e14682b304c2 0x95c00d81170982 0x49a00dc13300e2 0xdf42ce857101de) (w 0x4f428b85150702 0x6e172801a8147 0x112a08bc6fb01e9 0x49402f4131820a)))) (q (q (q (w 0x45a071c4c101c6 0x2074071813f00aa 0x2e431b84c100f2 0x18fc09881050c7a) (w 0x4fe14680710036 0x23bc124809500dd 0x49c1be83811056 0x190432783dd029a)) (q (w 0x1be31e86490c7e 0x20ac42386fd032d 0x114037811b014e 0x15c431e881d01c6) (w 0x130414685150072 0x231c098813f027a 0x6c03886370c7e 0xf4225401b8266))) (q (q (w 0x52a037c07104ae 0xe7c160837f0706 0xebc0118223044e 0x16bc3ca87890de6) (w 0x1834320862d03b6 0xbc43d1409587ba 0x123c1b78469067a 0x3ca053c0550f56)) (q (w 0x1e8c3b6809f0682 0x1c9439c83fd0562 0x145c28c81f70582 0x1c1406383af0046) (w 0xf7404a824d014e 0xf4180863d0c9e 0x1914320806f0982 0xb9431681db00e2))))))) (q (q (q (q (q (q (w 0x6c09c82570d9a 0x13040e681528047 0x6c038863700df 0x6e11d828d0046) (w 0x12442478443025d 0x854099801a8047 0xc9c042811c8037 0x61c20e4085811a)) (q (w 0x1c408240958036 0x1ce4214805e814f 0x130428b8097076e 0x30404880550e0a) (w 0x8431e85dd10ee 0x6c09c80b9012a 0x13a204ac0a7042a 0x17c25382c307c2))) (q (q (w 0x16740418097047a 0x1fc28b84c1051a 0x1c4010863d0bba 0x85400d80a7012a) (w 0x256067828c80ff 0x6c03f80c7814e 0x2e40a380c080ff 0x714038806e81c7)) (q (w 0x1be146807f06d2 0x1bc05380950035 0x22b400d406f8266 0xf84422842680ff) (w 0x23d404b85dd00be 0x1c41bd82150d9a 0x1fc088806f0982 0x107400d4097814e)))) (q (q (q (w 0xc04161805e8223 0x16bc24484c10186 0x18b403886310bba 0x1fc04b806f05ca) (w 0x6e00d81110312 0x6e00d80710211 0x842037c39501d1 0x82c03e407f8866)) (q (w 0x25e10582ee80fb 0x18b2061c21b0c59 0x82c0e540e98dca 0x44610b862c8213) (w 0x54208ec4430119 0x174050412f8816 0x6c04b405d82ba 0x4c03c8084812f))) (q (q (w 0x1e619680d28027 0x11c41a38111091d 0x14f42a3803e81a7 0x86418c80b0807f) (w 0x2c606287750662 0x4460ac811d09c5 0x444151812b0149 0x1540a640a585da)) (q (w 0x5416f411185b2 0x1d43134015804e 0x13c1388206804f 0x9bc141407584c2) (w 0x362027c261009e 0xc5437840418082 0x4960228124823b 0x13c12b80b30519))))) (q (q (q (q (w 0x206c26080710c6e 0x2ce038863f0c92 0x2e441580e9028d 0xa3401c863d0222) (w 0x193c2f8863f0c6e 0x6c31986310166 0x27c47640e980e2 0x142438f80030242)) (q (w 0x168c2cd81df002e 0x26c3be81bb0e0a 0x112c0a683dd0096 0x191c01e846b0c7a) (w 0x231c1b480e904ae 0x18fc32486410c1a 0x2cc32782bf0be2 0x1c400d86330c62))) (q (q (w 0x1c4324863f1036 0xe038801f0dba 0x1ac05c80010c9d 0xe404180910c7a) (w 0x63248641089a 0xd1c3d780c308c9 0xa3404180530002 0x6c31984c1098e)) (q (w 0xc32286370c62 0x7c038802b00e2 0x9c2d7400180e2 0x12c0ad88f50d06) (w 0x3e4027864f08d6 0x842ee82570982 0x18cc31886490c8e 0x1c400180010036)))) (q (q (q (w 0x609a80710056 0x18f405280c10221 0x18cc31f80130162 0x34c08c864f0c62) (w 0x6c2f884c106d2 0xe03886370002 0x62c176812b1061 0xc010811f083a)) (q (w 0x400d84c1004a 0x472001c6dd00e2 0x3dc22582030072 0x16bc027864f0096) (w 0x18cc00084c1004a 0x191c31b86310036 0xac001807104ae 0xcf402c400180e2))) (q (q (w 0xe010836f0bba 0x200bc1bd0285 0x25c000c071003e 0x10cc21a857c804b) (w 0x1052013c22b041a 0x15cc2ce802b81de 0x16342c3838106fa 0x2741e5403d890e)) (q (w 0x18428a871f01ca 0xaa025c06301e2 0xae2b8859b06fa 0x18ca027c61502b9) (w 0x4b2029c0710036 0xa943a0405983b2 0x94146807b0ff2 0xd403a864e80c3)))))) (q (q (q (q (q (w 0x190431f86490c8e 0x1c400d86330c62 0x18412b84c10002 0x18e08a84c0806b) (w 0x130414680c50025 0x5243a286f08027 0xf7401f82ab04a6 0x18dc03b803b0c7a)) (q (w 0x1ae32782bf0c8e 0x1ec03582a50c1d 0x18fc0098063051a 0x1c400d86330c62) (w 0x130401a80250002 0xa34041823c8027 0x1924323822b005a 0x1c400d86330c62))) (q (q (w 0x603084c10002 0x183c32780770005 0x1ec15281190c7a 0x18cc318828d0072) (w 0x13041b480710036 0x7c0008013004a 0x1c440e400180e2 0x31c038863f0002)) (q (w 0x41400840038002 0x14c00080710036 0x4400080c68023 0xba008c0710be2) (w 0x7c008401386e6 0x14411401180e2 0x18fc00086390022 0x552002c28d00e2)))) (q (q (q (w 0x155c12982cf0a92 0xa34020864f007e 0xaf426080030002 0xf7c00f801b0c66) (w 0x29c31e80ff0c7e 0x1c400285dd0c62 0x2d424486dc8007 0x18f40018647067e)) (q (w 0x18fc00285dd014e 0x18c400d86330022 0xe03880010c72 0x29c00180010129) (w 0xe02782b28003 0x603886370001 0xb8c00040058552 0x6e0f280008023))) (q (q (w 0x200fc16d0001 0x140f04025821e 0xbe002825a805b 0x201ac1bf0001) (w 0x7cc000403f85d6 0x14e1668000809f 0x2030c1130001 0x96400040638f7a)) (q (w 0x1c6449800080d7 0x203ac4770001 0xb5c00040778596 0x1600280428003) (w 0x177432782c905ed 0xeb2021c6330042 0x30203dc2f3110e 0x1122041c0b904f6))))) (q (q (q (q (w 0x39c0d7409183a6 0x9ec057807b083a 0x7ac11e409585e6 0x2261518088812f) (w 0x1b60c7806d0c25 0x88411280490101 0x151c2b880498026 0x19419f81b68103)) (q (w 0x10941ab86c28137 0xb24127409d8846 0x174146409f87ce 0xa2c31c405d8982) (w 0x193428940a58b9a 0x29e38085470a2a 0x232400cc0190025 0x8ac289805f0476))) (q (q (w 0x1c042a685730a8e 0x1414036809d10ce 0x1c042a3854b0dd6 0xa0401a805d0786) (w 0x207411d406d86f6 0xd41bd822b117a 0xa2c2f8409d814a 0x217404e80b18b8e)) (q (w 0x193a036c28100da 0x190431f85c90092 0x232435f80808093 0x124267805f0476) (w 0xff42a38571003a 0x1d2c32685190a2a 0x87c011401d80ca 0x151c2bb80188047)))) (q (q (q (w 0x190401182f9029e 0x232401980bf0c1a 0x74260805f0476 0x64c289803500ca) (w 0x38431287188033 0xf742bb84150026 0xe401188f5029e 0xa2c148860d0c82)) (q (w 0x19402f823b1192 0xcc05885d7006a 0xa040368019014a 0x4e146805d0786) (w 0x193c010879d0bb9 0x105c00384908033 0x29c3a5837b043e 0x232c2a34007806a))) (q (q (w 0x6447a83890bba 0x2dc04183b70042 0x17c14680070172 0x174289803500ca) (w 0x1e0c980130786 0xc2c2ee838904a1 0x138c47a8021094e 0x232403d828b09c2)) (q (w 0xa2402e805f051a 0x4c1e180070bae 0x4cc1e180070162 0x4e03281c6800f) (w 0x72020c0410981 0x229a00ec28b017e 0xc2428a84370102 0x2e404d40498c9a)))))))) (q (q (q (q (q (q (q (w 0x23d41ee833f0092 0x183432080390c8a 0x17c11d88c9003a 0x10428980350d9a) (w 0xa341e18281000e 0x203c22f401d8326 0x133c06e86c5060a 0x12601a80b70516)) (q (w 0x8431e868b0bb9 0x124323864f0072 0xf0c289803500ca 0x7400388c90082) (w 0xfc0c98133051a 0x26004815c800f 0x130409281af0235 0xe6146801d800e))) (q (q (w 0x1c5407e80450f7d 0xa3408a846f0752 0x7a020c0070072 0xbcc057809300ce) (w 0x4006810d0076 0x104003801d04ae 0x1c0068038803b 0x65200ec01d0986)) (q (w 0xec1a6806108fe 0x19ba01cc007003a 0xa34020c2f30002 0x4a201cc03904ae) (w 0x18423f81a50342 0xee01d834d0216 0x95c00580410239 0x7400380390076)))) (q (q (q (w 0x69c0d781488073 0x15437d80f50077 0x116464822d0083 0x48a024c0410e95) (w 0xdc312857706fa 0x35a02ec22b0e32 0x10438c805d0592 0x183432080490522)) (q (w 0x17c46488f5008a 0x83a030c0350456 0x1bac1ab852b000a 0x151c219810301e2) (w 0x8ac17c853101b6 0x11c0ec819480cf 0x38c1db86e90316 0x49c31f8021083a))) (q (q (w 0x15dc2c7806701c2 0x19043228041006e 0x232405e80bf0c1a 0x18405c83f700be) (w 0x1c2268039003a 0xd41e1837b0456 0x66c01740378326 0xcd40e081e3050e)) (q (w 0xd5c08085370af6 0x14e4282813d01ca 0x18742a3854b0a2a 0x2fc267828b0ece) (w 0xbe2358035118e 0x1e7c16283c7049d 0x75c218843f033e 0x4f4072802706ae))))) (q (q (q (q (w 0x145437585890a0a 0x11e23585470a96 0xf4025843d0055 0x18fc0cf83dd00ba) (w 0x10c148828f058e 0x231c02382f905ee 0x183423580350456 0xf8c30f40478c82)) (q (w 0x16c09d82c5070e 0x1d54075855f01da 0x10cc21f80d506ba 0xd5c0ee843d0862) (w 0x16242ce8505004e 0x15242a586eb0e3e 0x11ac11582f90a8e 0xd5a02ec0bb017a))) (q (q (w 0x1dec2c284550862 0x3ac013852f0dd6 0x2ec02e8291051e 0x19043228047017a) (w 0x23d4235802f0c1a 0xda4366805f1192 0xdc0c98035000e 0x741e1828d06f6)) (q (w 0x1ad2013c03909a6 0x954418402f84aa 0x21fa01bc06b045e 0x402c8017035a) (w 0x1142a2801f043e 0x1e5c37e84cf108e 0x2fc14586c5060a 0xba000c0351192)))) (q (q (q (w 0x412b806b045e 0xa2c36283050f2e 0x232401a84cf017e 0xf7422080d08003) (w 0x189431f839d0b26 0x641128023058a 0x134c01a804905ea 0x231c320860d090a)) (q (w 0x151c28b859d089a 0x1040a085150ae2 0x2a411b866e802f 0xa240ea84d7011a) (w 0x10401a8017056a 0x13aa00bc03b0046 0x1401683dd058e 0x1bac010820f0c7e))) (q (q (w 0x3c42a385dd0a56 0x36c17c810301f6 0x19040a785a30c1a 0x62c0438144800b) (w 0x49c31f8021083a 0x5c05e800501c2 0x45c011814f0aee 0xec01a844d0082)) (q (w 0x190447a88c900be 0xf0c00e80390002 0xda002c007004e 0x48c31f40178f2e) (w 0x18942a380430033 0x1b1424d85150522 0x8a4320860d033a 0x177401080188047)))))) (q (q (q (q (q (w 0x183408180fb01aa 0xa4407540198c82 0x7b406d86b104d6 0x8c05e80bb0032) (w 0x1e4c06582290aee 0x1bc41ad8017060a 0x190400282570c8e 0x232447a80010c1a)) (q (w 0xe400e803500be 0x1c01d83c3004e 0x4dc260828d0326 0xf740514001807e) (w 0x60088000800b 0x2ac03b84750605 0x1e00082ed02fe 0x24200cc319012d))) (q (q (w 0x1c4034401d8676 0x413282f300de 0x95404c88308047 0x8e011828c804f) (w 0x144a003c0070159 0xdec01a86d30352 0xb6433823b103a 0x1ea436f841f0e81)) (q (w 0xc7c377846908be 0x1afc1ee822b007a 0x17c26788f50ce2 0xd1c1bd803509a6) (w 0xbe00088c7010a 0x16bc2ee841f0c1d 0x11a416487a90dbe 0x8ac01e831f070a)))) (q (q (q (w 0x23d4320863307ba 0x8c11d802f00be 0xdec003803509a6 0x10ec18b823d094e) (w 0x4a415184e3003a 0x2141a382ed00ea 0x401688c70032 0x9f43a5401d851a)) (q (w 0x74260402d8e9e 0x1ad412a8304803b 0xd400984cf0452 0xbe00082ed0112) (w 0xbb401780270805 0xa3411d85130066 0x9e00e80010786 0x2141a8801f0291))) (q (q (w 0x11cc26b846500f2 0xffc00dc0010036 0x9c146808905da 0x13040c9801d0002) (w 0x61436f807c803b 0x107408b86e906ce 0x640678417010a 0x21fa00cc001006a)) (q (w 0x33c2df80150036 0x6420584170112 0xa34000800705da 0x1e260801d0046) (w 0x1a00ac0cd0001 0x9ec14640078266 0x15c15940198172 0xd8c208401b84ae))))) (q (q (q (q (w 0x2bc00f80c900c6 0x413282f300de 0x6c12b828d0016 0x21418485128037) (w 0x8043c38325067a 0x2c01a82f30466 0x9400c828d04ae 0x36200cc0070036)) (q (w 0xacc0278003024a 0x1343a0401b84c2 0x23c04581fb0052 0x1402a80f70212) (w 0xdec1158015005a 0x40bb8035118e 0x4ec3c0400580a2 0xedc3aa87010712))) (q (q (w 0x1405c828504fe 0x17a412780850572 0x27c1ee85130d7e 0x17c00984cf08d6) (w 0x1b3411d88f500e6 0xd41bd822f0456 0x134c12b801b0786 0x160038019051a)) (q (w 0xde40d184070609 0xd4050851300ca 0x14c47a83dd0002 0x760dc802c8027) (w 0x95410f830500b6 0xf0c26786b5035a 0xd40008089045e 0x1c12b800500d6)))) (q (q (q (w 0x12c03f4005851a 0x10fc015819f0dd6 0xf416282c7087a 0x193c1ee846b049e) (w 0x231c324801b0456 0x18f4320860d09a6 0x36200fc645006a 0x9840278003001a)) (q (w 0x4c3d085dc8007 0x18f401a87ab0c72 0x3cc21c400d851a 0xf241628101089e) (w 0xe841cf84e90796 0x10ec093810701de 0x15dc2bc85a30706 0x122c01883250ada))) (q (q (w 0x11f430785a70196 0x21437485af06b6 0x20c40f7800d002e 0x133400a8089045e) (w 0xc32783dd051a 0x95c322806b003e 0x18cc31f86470c7a 0x64002860d0c82)) (q (w 0x1c00080df006a 0x13040c988c709a6 0xfb400d40038266 0x95c260800902ba) (w 0x2002c003000e 0x252004c0030f4e 0xa3400583eb010a 0x1e00382570006))))))) (q (q (w 0x17742a385150edd 0x8a400e80210086 0x1c18288f500b6 0x1400180090786) (w 0x160c984c1006a 0x14000812f0005 0x78011007e 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h59 h91 h95 h108 h115
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576238 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1113 82),Z2371,Z3974⟩,⟨Z356,(R u59 Z1356 59),Z2804,Z4086⟩,⟨Z631,Z1643,Z3327,Z631⟩,⟨Z819,(R u40 Z2028 40),Z3806,Z819⟩⟩,⟨⟨(R u65 Z127 65),Z1184,(R Z2537 u115 115),Z4009⟩,⟨(R u65 Z434 65),Z1439,(R (R Z2961 u123 123) u125 125),Z4113⟩,⟨Z701,(R u98 Z1742 98),Z3489,Z701⟩,⟨(R u82 Z901 82),(R u34 Z2131 34),Z3878,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1222,Z2671,(R Z4042 u91 91)⟩,⟨Z519,Z1507,(R u63 (R u59 Z3023 59) 63),(R Z4142 u115 115)⟩,⟨(R (R Z749 u31 31) u47 47),Z1872,Z3595,(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z974 18),Z2241,Z3916,(R u18 Z974 18)⟩⟩,⟨⟨Z314,Z1280,(R (R Z2747 u119 119) u125 125),Z4061⟩,⟨Z575,Z1547,(R (R (R Z3120 u108 108) u123 123) u128 128),Z575⟩,⟨Z791,(R u40 (R u34 Z1918 34) 40),Z3697,Z791⟩,⟨Z1046,Z2339,Z3946,Z1046⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1126,Z2377,Z3979⟩,⟨Z400,Z1394,Z2898,Z4093⟩,⟨Z646,(R u34 (R u1 Z1668 1) 34),Z3339,Z646⟩,⟨Z823,Z2064,Z3829,Z823⟩⟩,⟨⟨Z172,Z1190,(R u98 (R u82 Z2577 82) 98),(R Z4017 u91 91)⟩,⟨(R u65 Z447 65),Z1447,Z2989,Z4124⟩,⟨Z713,Z1779,Z3521,Z713⟩,⟨(R u82 Z909 82),(R u98 Z2160 98),Z3896,(R u82 Z909 82)⟩⟩,⟨⟨Z275,Z1226,(R Z2696 u115 115),(R Z4046 u91 91)⟩,⟨Z536,Z1516,(R u63 (R u59 Z3030 59) 63),Z4150⟩,⟨(R Z772 u111 111),Z1882,Z3615,(R Z772 u111 111)⟩,⟨(R u82 Z1007 82),(R (R Z2297 u47 47) u61 61),(R Z3923 u91 91),(R u82 Z1007 82)⟩⟩,⟨⟨Z328,(R u18 Z1297 18),Z2753,Z4067⟩,⟨Z599,(R u127 (R u95 Z1594 95) 127),(R (R Z3200 u61 61) u64 64),Z599⟩,⟨Z804,Z1958,Z3738,Z804⟩,⟨Z1069,Z2356,(R Z3955 u115 115),Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1154 u31 31) u55 55),Z2381,Z3986⟩,⟨(R Z404 u104 104),Z1411,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4104⟩,⟨Z659,(R u98 (R u65 Z1695 65) 98),Z3456,Z659⟩,⟨(R u18 (R u1 Z838 1) 18),Z2100,Z3848,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z194,Z1197,(R u59 Z2596 59),(R Z4034 u91 91)⟩,⟨Z486,(R (R Z1473 u31 31) u61 61),Z2997,Z4131⟩,⟨Z719,(R Z1796 u115 115),Z3540,Z719⟩,⟨(R u82 (R Z916 u66 66) 82),(R u59 Z2186 59),Z3902,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z288,Z1230,Z2710,Z4050⟩,⟨Z545,Z1536,(R u63 (R u59 Z3037 59) 63),(R Z4155 u115 115)⟩,⟨Z780,Z1894,Z3620,Z780⟩,⟨(R u82 Z1011 82),Z2307,Z3930,(R u82 Z1011 82)⟩⟩,⟨⟨Z334,(R u82 Z1319 82),Z2782,(R Z4073 u115 115)⟩,⟨(R Z614 u108 108),Z1606,(R (R Z3224 u125 125) u128 128),(R Z614 u108 108)⟩,⟨Z810,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3758,Z810⟩,⟨(R u18 Z1077 18),Z2361,(R Z3964 u91 91),(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u95 Z1163 95),(R (R (R Z2483 u104 104) u108 108) u111 111),Z3994⟩,⟨(R u1 Z417 1),Z1433,Z2948,(R Z4108 u115 115)⟩,⟨Z666,(R u98 Z1736 98),Z3464,Z666⟩,⟨(R u82 (R u65 Z866 65) 82),Z2109,Z3868,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1212,(R Z2617 u55 55),(R Z4038 u91 91)⟩,⟨Z512,Z1500,Z3007,Z4136⟩,⟨Z724,(R u98 Z1829 98),Z3572,Z724⟩,⟨Z936,(R (R Z2220 u108 108) u123 123),Z3909,Z936⟩⟩,⟨⟨Z305,Z1259,(R (R Z2726 u55 55) u61 61),Z4056⟩,⟨(R Z559 u91 91),Z1541,(R u59 Z3081 59),Z4167⟩,⟨Z785,Z1903,Z3641,Z785⟩,⟨Z1032,(R (R Z2328 u111 111) u125 125),Z3939,Z1032⟩⟩,⟨⟨Z342,(R u82 Z1329 82),Z2793,Z4078⟩,⟨Z621,(R (R Z1631 u31 31) u64 64),Z3318,Z621⟩,⟨Z815,(R u40 Z2020 40),Z3792,Z815⟩,⟨(R u18 Z1094 18),Z2367,Z3969,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1115 82),Z2374,(R Z3975 u115 115)⟩,⟨Z380,(R u59 Z1357 59),Z2805,Z4090⟩,⟨Z633,Z1644,Z3328,Z633⟩,⟨Z820,(R u40 Z2029 40),Z3816,Z820⟩⟩,⟨⟨(R u65 Z129 65),Z1185,(R u34 (R u18 Z2557 18) 34),Z4010⟩,⟨(R u65 Z437 65),Z1440,(R Z2962 u123 123),(R Z4118 u115 115)⟩,⟨Z702,(R u98 (R Z1745 u66 66) 98),Z3491,Z702⟩,⟨(R u82 Z902 82),(R u34 Z2137 34),Z3879,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1223,Z2690,(R Z4043 u91 91)⟩,⟨Z522,Z1510,(R u63 (R u59 Z3024 59) 63),Z4145⟩,⟨(R (R Z750 u31 31) u47 47),Z1874,Z3596,(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z981 18),Z2242,Z3917,(R u18 Z981 18)⟩⟩,⟨⟨Z317,(R Z1282 u91 91),(R (R Z2748 u119 119) u125 125),Z4063⟩,⟨Z593,(R u127 (R u95 Z1583 95) 127),(R (R (R Z3122 u108 108) u123 123) u128 128),Z593⟩,⟨Z793,(R u98 Z1936 98),Z3726,Z793⟩,⟨Z1048,Z2341,Z3949,Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1129,Z2378,Z3980⟩,⟨(R Z401 u104 104),Z1400,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4096⟩,⟨Z652,(R u98 (R u65 Z1689 65) 98),Z3341,Z652⟩,⟨Z824,Z2088,Z3830,Z824⟩⟩,⟨⟨Z184,Z1191,(R u98 (R u82 Z2583 82) 98),Z4019⟩,⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),Z2992,(R Z4127 u115 115)⟩,⟨Z714,Z1781,Z3524,Z714⟩,⟨(R u82 Z910 82),Z2170,Z3897,(R u82 Z910 82)⟩⟩,⟨⟨Z277,Z1227,(R Z2697 u115 115),(R Z4047 u91 91)⟩,⟨Z539,Z1533,(R u63 (R u59 Z3031 59) 63),Z4152⟩,⟨Z777,Z1887,Z3617,Z777⟩,⟨(R u82 Z1008 82),(R (R Z2299 u47 47) u61 61),Z3925,(R u82 Z1008 82)⟩⟩,⟨⟨Z330,(R u18 Z1299 18),Z2755,Z4069⟩,⟨Z605,(R u127 (R u95 Z1595 95) 127),(R (R Z3201 u61 61) u64 64),Z605⟩,⟨Z805,(R (R Z1984 u47 47) u55 55),Z3739,Z805⟩,⟨Z1070,Z2357,Z3956,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1155 u31 31) u55 55),Z2435,Z3987⟩,⟨(R Z405 u104 104),Z1413,(R (R Z2911 u104 104) u128 128),Z4105⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),Z3458,Z663⟩,⟨(R u82 (R u65 Z859 65) 82),Z2102,Z3849,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1199,(R u59 Z2603 59),(R Z4035 u91 91)⟩,⟨Z497,(R u95 Z1475 95),Z2998,Z4132⟩,⟨Z720,(R u40 (R u34 Z1810 34) 40),Z3543,Z720⟩,⟨Z924,Z2211,Z3903,Z924⟩⟩,⟨⟨Z293,Z1235,(R (R Z2721 u55 55) u61 61),Z4052⟩,⟨Z547,Z1538,Z3071,(R Z4156 u115 115)⟩,⟨Z781,Z1898,Z3632,Z781⟩,⟨(R u82 Z1012 82),Z2311,Z3931,(R u82 Z1012 82)⟩⟩,⟨⟨Z335,(R u82 Z1323 82),Z2783,Z4074⟩,⟨(R Z616 u108 108),(R (R Z1628 u31 31) u64 64),(R (R Z3225 u125 125) u128 128),(R Z616 u108 108)⟩,⟨Z812,(R u40 Z2013 40),Z3762,Z812⟩,⟨(R u18 Z1081 18),Z2362,Z3965,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u95 Z1169 95),(R (R (R Z2485 u104 104) u111 111) u128 128),Z4000⟩,⟨(R u1 Z420 1),Z1436,Z2958,Z4109⟩,⟨Z692,(R u98 Z1737 98),Z3465,Z692⟩,⟨(R u18 Z891 18),Z2112,Z3873,(R u18 Z891 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1215,Z2647,(R Z4039 u91 91)⟩,⟨Z513,Z1501,Z3016,Z4137⟩,⟨Z735,(R u98 Z1841 98),Z3582,Z735⟩,⟨(R (R Z965 u91 91) u115 115),(R (R (R Z2221 u108 108) u111 111) u123 123),(R Z3912 u115 115),(R (R Z965 u91 91) u115 115)⟩⟩,⟨⟨Z308,Z1260,Z2732,Z4058⟩,⟨(R Z562 u91 91),Z1542,Z3112,(R Z562 u91 91)⟩,⟨Z786,Z1905,Z3661,Z786⟩,⟨Z1038,Z2329,Z3940,Z1038⟩⟩,⟨⟨Z344,(R u59 Z1345 59),Z2794,Z4079⟩,⟨Z622,(R u95 Z1637 95),Z3319,Z622⟩,⟨Z816,(R u40 Z2021 40),Z3799,Z816⟩,⟨(R u82 Z1103 82),Z2368,Z3970,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1120 82),Z2375,Z3976⟩,⟨Z385,(R u59 Z1361 59),Z2859,(R Z4091 u115 115)⟩,⟨Z634,Z1649,Z3335,Z634⟩,⟨Z821,(R u40 Z2031 40),Z3826,Z821⟩⟩,⟨⟨(R u65 Z130 65),Z1187,(R u34 (R u18 Z2560 18) 34),Z4012⟩,⟨(R u65 Z443 65),(R Z1441 u91 91),(R (R Z2964 u123 123) u125 125),Z4120⟩,⟨Z704,Z1746,Z3495,Z704⟩,⟨(R u82 Z903 82),(R u98 Z2148 98),Z3881,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1224,Z2691,(R (R Z4044 u91 91) u115 115)⟩,⟨Z525,Z1513,(R u63 (R u59 Z3025 59) 63),Z4146⟩,⟨(R u95 Z756 95),Z1880,Z3613,(R u95 Z756 95)⟩,⟨(R u82 Z998 82),Z2247,Z3918,(R u82 Z998 82)⟩⟩,⟨⟨Z320,Z1288,(R (R Z2750 u119 119) u125 125),Z4064⟩,⟨Z594,(R u127 (R u95 Z1588 95) 127),(R (R Z3198 u61 61) u64 64),Z594⟩,⟨Z796,(R u98 Z1937 98),Z3733,Z796⟩,⟨Z1058,Z2343,Z3951,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1151 u31 31) u55 55),Z2379,(R Z3983 u91 91)⟩,⟨(R Z402 u104 104),Z1401,(R (R Z2907 u119 119) u128 128),Z4098⟩,⟨Z653,(R u98 (R u65 Z1692 65) 98),Z3385,Z653⟩,⟨(R u18 (R u1 Z833 1) 18),Z2093,Z3831,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z185,Z1192,(R u98 (R u82 Z2586 82) 98),(R Z4028 u115 115)⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),Z2994,Z4128⟩,⟨Z715,Z1790,Z3536,Z715⟩,⟨(R u82 Z912 82),(R u59 Z2173 59),Z3900,(R u82 Z912 82)⟩⟩,⟨⟨Z282,Z1228,Z2700,(R Z4048 u91 91)⟩,⟨Z542,Z1534,(R u63 (R u59 Z3035 59) 63),(R Z4153 u115 115)⟩,⟨Z778,Z1892,Z3618,Z778⟩,⟨(R u82 Z1009 82),(R (R Z2300 u47 47) u61 61),Z3928,(R u82 Z1009 82)⟩⟩,⟨⟨Z331,(R u18 Z1306 18),Z2776,Z4070⟩,⟨Z612,(R u127 (R u95 Z1599 95) 127),Z3221,Z612⟩,⟨Z807,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3741,Z807⟩,⟨Z1074,Z2358,Z3960,Z1074⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u95 Z1157 95),(R (R Z2458 u47 47) u64 64),Z3988⟩,⟨Z406,Z1418,Z2912,Z4106⟩,⟨Z664,(R u98 Z1731 98),Z3460,Z664⟩,⟨(R u82 (R u65 Z862 65) 82),Z2103,Z3854,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1200,(R u59 Z2609 59),(R Z4036 u91 91)⟩,⟨Z498,(R u95 Z1487 95),Z3003,Z4134⟩,⟨Z721,(R u40 (R u34 Z1811 34) 40),Z3553,Z721⟩,⟨Z934,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3906,Z934⟩⟩,⟨⟨Z300,Z1236,(R (R Z2722 u55 55) u61 61),Z4053⟩,⟨Z551,Z1539,(R u59 Z3074 59),(R Z4157 u115 115)⟩,⟨Z783,Z1900,Z3633,Z783⟩,⟨Z1023,(R (R Z2323 u111 111) u125 125),(R Z3934 u115 115),Z1023⟩⟩,⟨⟨Z336,(R u82 Z1325 82),Z2788,Z4075⟩,⟨(R Z617 u108 108),(R (R Z1629 u31 31) u64 64),(R (R Z3226 u125 125) u128 128),(R Z617 u108 108)⟩,⟨Z813,(R u40 Z2016 40),Z3763,Z813⟩,⟨(R u18 Z1083 18),Z2363,Z3966,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1178 u119 119),(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),(R Z4005 u115 115)⟩,⟨(R u1 Z421 1),Z1437,(R (R Z2959 u123 123) u125 125),Z4110⟩,⟨Z694,(R u98 Z1739 98),Z3467,Z694⟩,⟨(R u18 Z894 18),Z2117,Z3874,(R u18 Z894 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1217,Z2653,(R Z4040 u91 91)⟩,⟨Z517,Z1503,Z3017,Z4139⟩,⟨(R (R Z747 u31 31) u47 47),Z1852,Z3589,(R (R Z747 u31 31) u47 47)⟩,⟨(R (R Z967 u91 91) u115 115),(R (R Z2222 u111 111) u123 123),Z3913,(R (R Z967 u91 91) u115 115)⟩⟩,⟨⟨Z309,Z1268,Z2733,(R Z4059 u115 115)⟩,⟨(R Z564 u91 91),Z1545,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z564 u91 91)⟩,⟨Z787,(R u40 (R u34 Z1906 34) 40),Z3684,Z787⟩,⟨Z1039,Z2332,(R Z3944 u91 91),Z1039⟩⟩,⟨⟨Z347,(R u59 Z1350 59),Z2795,Z4080⟩,⟨Z625,(R u95 Z1638 95),Z3321,Z625⟩,⟨Z817,(R u40 Z2025 40),Z3801,Z817⟩,⟨(R u82 Z1107 82),Z2369,Z3971,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1121 82),Z2376,Z3977⟩,⟨Z387,(R Z1362 u31 31),(R (R Z2881 u55 55) u64 64),(R Z4092 u115 115)⟩,⟨Z645,(R Z1658 u128 128),Z3337,Z645⟩,⟨Z822,(R u40 Z2033 40),Z3827,Z822⟩⟩,⟨⟨Z139,Z1188,(R u34 (R u18 Z2561 18) 34),Z4014⟩,⟨(R u65 Z446 65),(R Z1442 u91 91),Z2965,Z4122⟩,⟨Z706,Z1777,Z3496,Z706⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z3895,(R u82 Z906 82)⟩⟩,⟨⟨Z244,Z1225,Z2693,(R Z4045 u91 91)⟩,⟨Z531,Z1515,(R u63 (R u59 Z3029 59) 63),Z4148⟩,⟨(R u95 Z767 95),Z1881,Z3614,(R u95 Z767 95)⟩,⟨(R u82 Z1000 82),Z2285,Z3919,(R u82 Z1000 82)⟩⟩,⟨⟨Z323,(R u18 Z1290 18),(R (R Z2752 u119 119) u125 125),Z4066⟩,⟨Z597,(R u127 (R u95 Z1589 95) 127),(R (R Z3199 u61 61) u64 64),Z597⟩,⟨Z797,(R u98 Z1948 98),Z3735,Z797⟩,⟨Z1064,Z2345,Z3952,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1153 u31 31) u55 55),Z2380,(R Z3984 u91 91)⟩,⟨(R Z403 u104 104),Z1406,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4100⟩,⟨Z654,(R u98 (R u65 Z1694 65) 98),Z3424,Z654⟩,⟨(R u18 (R u1 Z836 1) 18),Z2096,Z3832,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1196,(R u98 (R u82 Z2587 82) 98),Z4030⟩,⟨Z460,(R (R Z1471 u31 31) u61 61),Z2995,Z4129⟩,⟨Z718,(R Z1795 u115 115),Z3538,Z718⟩,⟨(R u82 Z914 82),(R u59 Z2180 59),(R Z3901 u91 91),(R u82 Z914 82)⟩⟩,⟨⟨Z287,Z1229,Z2706,(R Z4049 u91 91)⟩,⟨Z543,Z1535,(R u63 (R u59 Z3036 59) 63),(R Z4154 u115 115)⟩,⟨Z779,Z1893,Z3619,Z779⟩,⟨(R u82 Z1010 82),(R (R Z2302 u47 47) u61 61),Z3929,(R u82 Z1010 82)⟩⟩,⟨⟨Z333,(R u82 Z1316 82),Z2781,Z4072⟩,⟨(R Z613 u108 108),(R u95 (R Z1600 u91 91) 95),Z3223,(R Z613 u108 108)⟩,⟨Z808,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3756,Z808⟩,⟨Z1076,Z2359,Z3962,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1158,(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3992⟩,⟨(R u1 Z408 1),Z1432,Z2946,Z4107⟩,⟨Z665,(R u98 Z1735 98),Z3462,Z665⟩,⟨(R u82 (R u65 Z864 65) 82),Z2106,Z3866,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1202,(R u59 Z2614 59),(R Z4037 u91 91)⟩,⟨(R Z509 u66 66),(R Z1498 u125 125),Z3004,(R Z4135 u115 115)⟩,⟨Z723,(R u98 Z1828 98),Z3560,Z723⟩,⟨Z935,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3908,Z935⟩⟩,⟨⟨Z302,Z1247,(R (R Z2724 u55 55) u61 61),Z4055⟩,⟨Z556,Z1540,(R u59 Z3075 59),Z4161⟩,⟨Z784,Z1901,Z3639,Z784⟩,⟨Z1027,(R (R Z2325 u111 111) u125 125),Z3938,Z1027⟩⟩,⟨⟨Z341,(R u82 Z1328 82),Z2789,Z4077⟩,⟨Z618,(R (R Z1630 u31 31) u64 64),Z3317,Z618⟩,⟨Z814,(R u40 Z2019 40),Z3764,Z814⟩,⟨(R u18 Z1087 18),Z2364,Z3968,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1182,Z2488,(R Z4006 u115 115)⟩,⟨(R u1 Z426 1),Z1438,(R (R Z2960 u123 123) u125 125),Z4112⟩,⟨Z695,(R u98 Z1740 98),Z3488,Z695⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2119 34),Z3875,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1218,Z2654,(R Z4041 u91 91)⟩,⟨Z518,Z1504,(R u63 (R u59 Z3019 59) 63),(R Z4141 u115 115)⟩,⟨(R (R Z748 u31 31) u47 47),Z1866,Z3591,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z972 18),Z2236,Z3914,(R u18 Z972 18)⟩⟩,⟨⟨Z310,Z1271,Z2736,Z4060⟩,⟨Z565,Z1546,(R (R Z3119 u123 123) u128 128),Z565⟩,⟨Z789,(R u40 (R u34 Z1917 34) 40),Z3696,Z789⟩,⟨Z1043,Z2333,Z3945,Z1043⟩⟩,⟨⟨Z350,(R u59 Z1351 59),Z2802,Z4082⟩,⟨Z628,(R u95 Z1640 95),Z3325,Z628⟩,⟨Z818,(R u40 Z2026 40),Z3803,Z818⟩,⟨(R u82 Z1109 82),Z2370,Z3972,(R u82 Z1109 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
