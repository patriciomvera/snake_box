import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2575312 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128652524994576) (lf 90119) (lf 90119)) (lf 12416589993) (lf 58829979639883) (lf 130307900154029)) (node (node (lf 25840603750411) (lf 12482723875) (lf 25840603750411) (lf 25840603750411)) (lf 35737416622097) (lf 114912858284177) (lf 13798705061769037660214)) (node (node (lf 118207768879239) (lf 119859250413626) (lf 118207768879239) (lf 118207768879239)) (lf 35737953443865) (lf 1117015867118911640) (lf 3227941)) (node (node (lf 15100797081) (lf 138552827412566) (lf 15100797081) (lf 15100797081)) (lf 175926223011888) (lf 827491) (lf 3539291))) (node (node (node (lf 2617368583) (lf 123155503644696) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 8634004080183119200394) (lf 132507057660081)) (node (node (lf 7600842271574581174410) (lf 15704342563) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 106114751766673) (lf 120410953392339) (lf 1711436585126035516)) (node (node (lf 50031738724379) (lf 15369502784) (lf 50031738724379) (lf 50031738724379)) (lf 12685107379) (lf 120410617757850) (lf 3522863)) (node (node (lf 1008911880251703440) (lf 136354475212896) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 630851) (lf 127008828350631) (lf 3342697))) (node (node (node (lf 1138699) (lf 117658213859356) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 14832738445) (lf 134706483585203)) (node (node (lf 1812127763) (lf 117659421818926) (lf 1812127763) (lf 1812127763)) (lf 133602810945683) (lf 6241820693) (lf 3293443)) (node (node (lf 120407194820747) (lf 15435874371) (lf 120407194820747) (lf 120407194820747)) (lf 68723570860061) (lf 123709890977949) (lf 3440961)) (node (node (lf 1482921) (lf 136354877866086) (lf 1482921) (lf 1482921)) (lf 56630151028807) (lf 136905372803273) (lf 3309941))) (node (node (node (lf 13624500363) (lf 13087522846) (lf 13624500363) (lf 13624500363)) (lf 97318524510351) (lf 53331750412365) (lf 139104664576181)) (node (node (lf 29139004497941) (lf 14362001462) (lf 29139004497941) (lf 29139004497941)) (lf 16443220149) (lf 118211594469526) (lf 3424537)) (node (node (lf 1302559) (lf 15369617486) (lf 1302559) (lf 1302559)) (lf 139101174472877) (lf 9298167940976811278492) (lf 3342667)) (node (lf 783718705347707014) (lf 8486466154191170060422) (lf 1062978719843958954) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 138548129792016) (lf 1138823) (lf 1138823)) (lf 58827026571307) (lf 120410416455883) (lf 139104127393965)) (node (node (lf 43433863667727) (lf 1597603) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446957) (lf 132506252353741) (lf 8121032761)) (node (node (lf 963857191810515078) (lf 126456320278586) (lf 963857191810515078) (lf 963857191810515078)) (lf 136902151184565) (lf 1558296054712647754) (lf 3162407)) (node (node (lf 10537345169) (lf 126458467762266) (lf 10537345169) (lf 10537345169)) (lf 1581241) (lf 1876195) (lf 3473761))) (node (node (node (lf 13355786375) (lf 131951596797976) (lf 13355786375) (lf 13355786375)) (lf 8633859947400709554314) (lf 6241755211) (lf 1085497268139327664)) (node (node (lf 44533509398537) (lf 16241279011) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607913) (lf 133605361377491) (lf 139104127525053)) (node (node (lf 50029859659787) (lf 133053792796736) (lf 50029859659787) (lf 50029859659787)) (lf 103916399648923) (lf 68725987057755) (lf 3359031)) (node (node (lf 811043) (lf 15705350250) (lf 811043) (lf 811043)) (lf 1646787) (lf 127558852591782) (lf 3506539))) (node (node (node (lf 1812062219) (lf 128653330300956) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 44535523139599) (lf 134156727763122)) (node (node (lf 5570256915) (lf 15369355310) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 16443416787) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 16107044931) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723839311917) (lf 121510733389981) (lf 3547567)) (node (node (lf 1876149) (lf 138554169589866) (lf 1876149) (lf 1876149)) (lf 98531217821732469624815622) (lf 9150634525732254580904) (lf 3252619))) (node (node (node (lf 9887797121270329483274) (lf 123155906297886) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11745452199) (lf 62128917192783) (lf 9298262528114529304756)) (node (node (lf 17044108140551) (lf 1876022) (lf 17044108140551) (lf 17044108140551)) (lf 3691405351) (lf 15101255881) (lf 3375389)) (node (node (lf 157232243326990) (lf 133054732320846) (lf 157232243326990) (lf 157232243326990)) (lf 7084401006900703232156) (lf 23623114844) (lf 3490127)) (node (lf 3288670247) (lf 7047094345) (lf 1941613) (lf 85771570872336)))) (node (node (node (node (lf 1204363) (lf 95667712540696) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 120410282221707) (lf 1974385)) (node (node (lf 113811198713999) (lf 14362632278) (lf 113811198713999) (lf 113811198713999)) (lf 62125695639569) (lf 132506252353681) (lf 16712114361)) (node (node (lf 1261038683667218440) (lf 136351925076026) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 136901614182553) (lf 121510733439179) (lf 3244331)) (node (node (lf 15100780689) (lf 136354072559706) (lf 15100780689) (lf 15100780689)) (lf 614467) (lf 1892455) (lf 3162467))) (node (node (node (lf 11208417415) (lf 86871887822876) (lf 11208417415) (lf 11208417415)) (lf 3288703019) (lf 14027432139) (lf 1990771)) (node (node (lf 14026940557) (lf 16912449571) (lf 14026940557) (lf 14026940557)) (lf 8855301943827363070096) (lf 8043744303020015894674) (lf 139104060407996)) (node (node (lf 85231410240267290920763402) (lf 13826023502) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1548349) (lf 68725718605853) (lf 3391803)) (node (node (lf 1859747) (lf 16242221170) (lf 1859747) (lf 1859747)) (lf 1745097) (lf 62129454243881) (lf 3342701))) (node (node (node (lf 5033385995) (lf 138548935098396) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 1504245711217672206) (lf 68727597867123)) (node (node (lf 10403111059) (lf 133052584837166) (lf 10403111059) (lf 10403111059)) (lf 4094107701) (lf 1761367) (lf 3195149)) (node (node (lf 10478020865789331144716) (lf 16643981379) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 95509714830349899516968988) (lf 139103322218701) (lf 3342661)) (node (node (lf 56628003282983) (lf 136355683172466) (lf 56628003282983) (lf 56628003282983)) (lf 127008023060679) (lf 1630362445917470794) (lf 3449251))) (node (node (node (lf 918820095555379338) (lf 131951999451166) (lf 918820095555379338) (lf 918820095555379338)) (lf 792729753094504590) (lf 62128917192777) (lf 991319)) (node (node (lf 30238650327059) (lf 16241279030) (lf 30238650327059) (lf 30238650327059)) (lf 1515577) (lf 14430052505) (lf 3359007)) (node (node (lf 10671579287) (lf 123159664394326) (lf 10671579287) (lf 10671579287)) (lf 1532079) (lf 15101305041) (lf 3277139)) (node (lf 3825606697) (lf 14027399367) (lf 68727060930605) (lf 102264245534736)))) (node (node (node (node (lf 1597587) (lf 10201096216) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 129206509461643) (lf 1657386792527724592)) (node (node (lf 113811198697607) (lf 15033720928) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 1728595) (lf 68727329366109)) (node (node (lf 32437673631771) (lf 113262583201856) (lf 32437673631771) (lf 32437673631771)) (lf 1414163272303001642) (lf 120960977617098) (lf 3359023)) (node (node (lf 15101075609) (lf 126458870415456) (lf 15101075609) (lf 15101075609)) (lf 1663171) (lf 6913024039) (lf 3342691))) (node (node (node (lf 13745036271623) (lf 102265050841116) (lf 13745036271623) (lf 13745036271623)) (lf 7315267629) (lf 14832771277) (lf 7718330419)) (node (node (lf 1204243) (lf 105564793733166) (lf 1204243) (lf 1204243)) (lf 63225878470707) (lf 6241820755) (lf 3187075)) (node (node (lf 102814874558603) (lf 14631329882) (lf 102814874558603) (lf 102814874558603)) (lf 68723839311931) (lf 68725987057693) (lf 3277117)) (node (node (lf 1384611) (lf 16913309820) (lf 1384611) (lf 1384611)) (lf 1876181) (lf 132506789404873) (lf 3482023))) (node (node (node (lf 11476787339) (lf 10603642910) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 114363102478478) (lf 139104933028083)) (node (node (lf 14161240211) (lf 12885426230) (lf 14161240211) (lf 14161240211)) (lf 12416622771) (lf 14430134471) (lf 3490065)) (node (node (lf 103914386186381) (lf 117661569302606) (lf 103914386186381) (lf 103914386186381)) (lf 103916399599773) (lf 139103053652125) (lf 3342663)) (node (lf 88859811120682653817520134) (lf 127007486173319) (lf 130307900334283) (lf 3375485))) (node (node (node (lf 43431850270727) (lf 11677319203) (lf 43431850270727) (lf 43431850270727)) (lf 62125695688749) (lf 132505178595533) (lf 942135)) (node (node (lf 47832447049751) (lf 12482797626) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023607) (lf 16711950537) (lf 3490079)) (node (node (lf 12953313437) (lf 128657222615126) (lf 12953313437) (lf 12953313437)) (lf 1581121) (lf 133606435250403) (lf 3359067)) (node (lf 11879653543) (lf 15638077641) (lf 132507057873101) (lf 117657408552976))))) (node (node (node (node (node (lf 155655) (lf 131951059927056) (lf 155655) (lf 155655)) (lf 15637815465) (lf 58829979607051) (lf 139104396091597)) (node (node (lf 43432789794827) (lf 12885426211) (lf 43432789794827) (lf 43432789794827)) (lf 62126769446959) (lf 132506252353743) (lf 2039929)) (node (node (lf 118208171532435) (lf 123157785346106) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023593) (lf 1794139) (lf 3260709)) (node (node (lf 12953313425) (lf 123159932829786) (lf 12953313425) (lf 12953313425)) (lf 175926222979120) (lf 860261) (lf 3318163))) (node (node (node (lf 4764852231) (lf 10201374744) (lf 4764852231) (lf 4764852231)) (lf 129204361715851) (lf 8634058123378647646346) (lf 132506789224625)) (node (node (lf 7600842271574581174406) (lf 15704809578) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 132504104607917) (lf 133605092925651) (lf 139104664527069)) (node (node (lf 32437673615379) (lf 126456722931776) (lf 32437673615379) (lf 32437673615379)) (lf 12685107371) (lf 1810525) (lf 3162419)) (node (node (lf 319523) (lf 138553498501216) (lf 319523) (lf 319523)) (lf 696387) (lf 127558852821190) (lf 3359083))) (node (node (node (lf 1006739467) (lf 119857237147676) (lf 1006739467) (lf 1006739467)) (lf 12684992683) (lf 15906480269) (lf 133605898215603)) (node (node (lf 3422740499) (lf 119858445107246) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 7852433429) (lf 3326211)) (node (node (lf 120409073901723) (lf 15436636262) (lf 120409073901723) (lf 120409073901723)) (lf 35738221977629) (lf 139103053766869) (lf 3473729)) (node (node (lf 1876137) (lf 138553901154406) (lf 1876137) (lf 1876137)) (lf 56630687948871) (lf 136905372803241) (lf 3342709))) (node (node (node (lf 7453250302387237781643) (lf 113260301500446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879702695) (lf 53331750412361) (lf 139104933028053)) (node (node (lf 46731190542357) (lf 14630469686) (lf 46731190542357) (lf 46731190542357)) (lf 3825655859) (lf 15101255893) (lf 3490073)) (node (node (lf 17044242358287) (lf 126457662455886) (lf 17044242358287) (lf 17044242358287)) (lf 139101174472861) (lf 9298167940976408625308) (lf 3359055)) (node (lf 1035920284480454790) (lf 1646665) (lf 129758144315562) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 129206509478091) (lf 8855504637150434525356)) (node (node (lf 113809185431691) (lf 13825064995) (lf 113809185431691) (lf 113809185431691)) (lf 62125695672337) (lf 132505178579089) (lf 1693419988130267192)) (node (node (lf 1253401) (lf 128655343566906) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 1558296054712647706) (lf 3211559)) (node (node (lf 12953297049) (lf 128657491050586) (lf 12953297049) (lf 12953297049)) (lf 1581233) (lf 1908965) (lf 3490145))) (node (node (node (lf 10134610055) (lf 133051108442136) (lf 10134610055) (lf 10134610055)) (lf 8633913990596238000266) (lf 6241787981) (lf 132506990543024)) (node (node (lf 10035389090457605750796) (lf 16241680498) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030800529) (lf 120410953375891) (lf 139104597410012)) (node (node (lf 50031738740763) (lf 136352327729216) (lf 50031738740763) (lf 50031738740763)) (lf 12550824107) (lf 53332555816989) (lf 3522871)) (node (node (lf 1368227) (lf 16107044965) (lf 1368227) (lf 1368227)) (lf 1679555) (lf 127008761233574) (lf 3539307))) (node (node (node (lf 2885804043) (lf 131951865233436) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 1504246261309063238) (lf 1099011914909499570)) (node (node (lf 5570453523) (lf 126455514972206) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 1810645) (lf 3547567)) (node (node (lf 1286173) (lf 16107724912) (lf 1286173) (lf 1286173)) (lf 68723839311901) (lf 139103053766813) (lf 3178821)) (node (node (lf 1026919682631073954) (lf 133057014022256) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 118211393167559) (lf 9150666052578913616040) (lf 3277175))) (node (node (node (lf 9887797121271134789642) (lf 15369224222) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96218744414351) (lf 53331750412305) (lf 9298276040562678857908)) (node (node (lf 30238650343447) (lf 15435874358) (lf 30238650343447) (lf 30238650343447)) (lf 3691405335) (lf 16711950551) (lf 3391773)) (node (node (lf 1288046537603203086) (lf 136353267253326) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1581243) (lf 193520556802128) (lf 3539279)) (node (lf 3825541159) (lf 5436416009) (lf 68727060930667) (lf 86871082516496)))) (node (node (node (node (lf 1335435) (lf 10200989720) (lf 1335435) (lf 1335435)) (lf 90067113590792198824411146) (lf 129206375243915) (lf 62129722695761)) (node (node (lf 113810124955787) (lf 14630469667) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446929) (lf 8855446076609906966728) (lf 16712016057)) (node (node (lf 1253527) (lf 138550948364346) (lf 1253527) (lf 1253527)) (lf 864792845361676440) (lf 121510733439131) (lf 3309867)) (node (node (lf 15101075613) (lf 138553095848026) (lf 15101075613) (lf 15101075613)) (lf 680003) (lf 7047274595) (lf 3195235))) (node (node (node (lf 13355901063) (lf 10469269532) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 14832738507) (lf 7852679267)) (node (node (lf 14026940553) (lf 16912769148) (lf 14026940553) (lf 14026940553)) (lf 1466419) (lf 8929188018558074372242) (lf 1139544861982818492)) (node (node (lf 120407194837147) (lf 14362001475) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026805) (lf 68725987057749) (lf 3473723)) (node (node (lf 368681) (lf 16643981413) (lf 368681) (lf 368681)) (lf 1876169) (lf 66528037642281) (lf 3285391))) (node (node (node (lf 5033517067) (lf 10603487262) (lf 5033517067) (lf 5033517067)) (lf 26941189349391) (lf 114912858267791) (lf 68727329415221)) (node (node (lf 12013723795) (lf 136351119769646) (lf 12013723795) (lf 12013723795)) (lf 7852204085) (lf 5839151127) (lf 3293453)) (node (node (lf 10478164998020038606868) (lf 16644595832) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 139101174472891) (lf 123709890863261) (lf 3162439)) (node (node (lf 30239724199943) (lf 138554706460786) (lf 30239724199943) (lf 30239724199943)) (lf 118210990497927) (lf 1630362445917470762) (lf 3539321))) (node (node (node (lf 1171471) (lf 133051511095326) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 62128917192721) (lf 991287)) (node (node (lf 47830836371475) (lf 16643981366) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558581) (lf 16711868569) (lf 3408159)) (node (node (lf 10671546511) (lf 14362124374) (lf 10671546511) (lf 10671546511)) (lf 1532063) (lf 1843409) (lf 3342675)) (node (lf 3288670217) (lf 1646791) (lf 110016824868412175078228012) (lf 105562780467216)))) (node (node (node (node (lf 873787397950750854) (lf 113259898847256) (lf 873787397950750854) (lf 873787397950750854)) (lf 129204361732267) (lf 129207314768011) (lf 1657386792259289136)) (node (node (lf 113811198828687) (lf 1876131) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 63228026216531) (lf 1711436585663037532)) (node (node (lf 50029859676187) (lf 117660629778496) (lf 50029859676187) (lf 50029859676187)) (lf 1414163272303001626) (lf 120960977617050) (lf 3408175)) (node (node (lf 15101075601) (lf 128657893703776) (lf 15101075601) (lf 15101075601)) (lf 1728707) (lf 6912794663) (lf 3178857))) (node (node (node (lf 84122371432583) (lf 105563585773596) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 15906513101) (lf 7718199347)) (node (node (lf 1812111379) (lf 11677491246) (lf 1812111379) (lf 1812111379)) (lf 92487031301390908245950482) (lf 7852433491) (lf 3195139)) (node (node (lf 120407060603019) (lf 15033172035) (lf 120407060603019) (lf 120407060603019)) (lf 33539064504349) (lf 123709890978005) (lf 3350935)) (node (node (lf 1417379) (lf 128658296356966) (lf 1417379) (lf 1417379)) (lf 1026937276964864194) (lf 132506789404841) (lf 3506545))) (node (node (node (lf 13624270987) (lf 102265185058846) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 114363102445710) (lf 136905641320661)) (node (node (lf 14161436819) (lf 548918) (lf 14161436819) (lf 14161436819)) (lf 12685058227) (lf 14430134423) (lf 3522833)) (node (node (lf 14832345229) (lf 119860592590926) (lf 14832345229) (lf 14832345229)) (lf 139100906021037) (lf 9298167940976811344076) (lf 3375433)) (node (lf 127005338443943) (lf 127008023044231) (lf 130307900137643) (lf 3391869))) (node (node (node (lf 25840603766799) (lf 11678277678) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622121) (lf 114912858316945) (lf 843863)) (node (node (lf 84023517546404981246148614) (lf 13087752250) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279136281) (lf 16711950489) (lf 3522847)) (node (node (lf 15100797085) (lf 131955757547606) (lf 15100797085) (lf 15100797085)) (lf 1441187618913452080) (lf 8634112179769926238370) (lf 3391835)) (node (lf 12416524455) (lf 1908937) (lf 132507057873069) (lf 119856431841296))))) (node (node (node (node (node (lf 548871) (lf 133050571571216) (lf 548871) (lf 548871)) (lf 8560118009301034123400) (lf 99739700883462732043010058) (lf 139104396091565)) (node (node (lf 25840603750407) (lf 12886237248) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688721) (lf 123709085573265) (lf 8121131113)) (node (node (lf 118208171532423) (lf 12483076154) (lf 118208171532423) (lf 118208171532423)) (lf 66524816023577) (lf 51133398278219) (lf 3309861)) (node (node (lf 15100797073) (lf 14630559834) (lf 15100797073) (lf 15100797073)) (lf 12953559217) (lf 893029) (lf 3375457))) (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 129205167022219) (lf 1679437) (lf 132506990739664)) (node (node (lf 7600842271574514024582) (lf 16107044899) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132503030833297) (lf 133605361361107) (lf 139104664527037)) (node (node (lf 50029859659795) (lf 128655746220096) (lf 50029859659795) (lf 50029859659795)) (lf 12685107355) (lf 53332555817045) (lf 3309875)) (node (node (lf 352291) (lf 15435874405) (lf 352291) (lf 352291)) (lf 696393) (lf 127558852821158) (lf 3391851))) (node (node (node (lf 1812045835) (lf 123155772080156) (lf 1812045835) (lf 1812045835)) (lf 15906218155) (lf 8707854109071898132620) (lf 134156727894226)) (node (node (lf 5570224147) (lf 123156980039726) (lf 5570224147) (lf 5570224147)) (lf 837768498751226002) (lf 1745107) (lf 3350935)) (node (node (lf 120409073868947) (lf 15704342595) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311925) (lf 121510733455517) (lf 3506497)) (node (node (lf 1482925) (lf 131957099724906) (lf 1482925) (lf 1482925)) (lf 47834057990151) (lf 136904835670185) (lf 3162487))) (node (node (node (lf 15944059559947) (lf 117658348077086) (lf 15944059559947) (lf 15944059559947)) (lf 97318524477583) (lf 62127843434569) (lf 139104933028021)) (node (node (lf 1237015) (lf 15033172022) (lf 1237015) (lf 1237015)) (lf 3825655847) (lf 16711868629) (lf 3522841)) (node (node (lf 157232243359766) (lf 128656685744206) (lf 157232243359766) (lf 157232243359766)) (lf 139100905971869) (lf 1843297) (lf 3408207)) (node (lf 1035923583015338118) (lf 5436416071) (lf 1062978719843958954) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 86871619387416) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 113813212455051) (lf 9298226494919463764140)) (node (node (lf 113809185431687) (lf 13825761358) (lf 113809185431687) (lf 113809185431687)) (lf 35737416572945) (lf 132506252353737) (lf 16712114409)) (node (node (lf 31337759285257) (lf 131953878499386) (lf 31337759285257) (lf 31337759285257)) (lf 136902151184553) (lf 1558296054712582170) (lf 3309863)) (node (node (lf 15100780697) (lf 131956025983066) (lf 15100780697) (lf 15100780697)) (lf 1597507) (lf 1941733) (lf 3514795))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 8633913991695749628042) (lf 7315529805) (lf 132506722107568)) (node (node (lf 10035389090457605750792) (lf 16643981347) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607889) (lf 133605092909203) (lf 139104597409980)) (node (node (lf 50031738707987) (lf 138551351017536) (lf 50031738707987) (lf 50031738707987)) (lf 12550824091) (lf 51133398294557) (lf 3211577)) (node (node (lf 1400995) (lf 16108003440) (lf 1400995) (lf 1400995)) (lf 1745091) (lf 1908841) (lf 3178861))) (node (node (node (lf 5033287691) (lf 133051376877596) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 1504246261309063182) (lf 133605831098546)) (node (node (lf 12013707411) (lf 128654538260526) (lf 12013707411) (lf 12013707411)) (lf 4094074931) (lf 2007253) (lf 3383707)) (node (node (lf 33537051025429) (lf 16241279043) (lf 33537051025429) (lf 33537051025429)) (lf 68723570810909) (lf 139103322218709) (lf 3195205)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 127007486189767) (lf 1925227) (lf 3342711))) (node (node (node (lf 112709673787531) (lf 126454441230366) (lf 112709673787531) (lf 112709673787531)) (lf 11745452175) (lf 62127843434513) (lf 991347)) (node (node (lf 47830836387863) (lf 15704342582) (lf 47830836387863) (lf 47830836387863)) (lf 3691307031) (lf 15101255833) (lf 3490077)) (node (node (lf 1302679) (lf 138552290541646) (lf 1302679) (lf 1302679)) (lf 1581231) (lf 23623114832) (lf 3342673)) (node (lf 2751782921) (lf 7047028745) (lf 68726792478765) (lf 95667175669776)))) (node (node (node (node (lf 1597579) (lf 102264782405656) (lf 1597579) (lf 1597579)) (lf 90068884478223274941366282) (lf 129207314800843) (lf 1657386792527921232)) (node (node (lf 113811198697611) (lf 14631067738) (lf 113811198697611) (lf 113811198697611)) (lf 97318524526737) (lf 8265082710607389065360) (lf 136905574121656)) (node (node (lf 1253513) (lf 12885450816) (lf 1253513) (lf 1253513)) (lf 1531963) (lf 121510733373595) (lf 3326251)) (node (node (lf 12953264273) (lf 15033213024) (lf 12953264273) (lf 12953264273)) (lf 811075) (lf 7047274567) (lf 3228003))) (node (node (node (lf 13356032135) (lf 95667980976156) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 15906480331) (lf 7852679219)) (node (node (lf 14027202705) (lf 11677384750) (lf 14027202705) (lf 14027202705)) (lf 32439284441139) (lf 8929206032956583854226) (lf 1139544861982818492)) (node (node (lf 102814874558611) (lf 14362894422) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026797) (lf 53332555767837) (lf 3506491)) (node (node (lf 434217) (lf 16644874360) (lf 434217) (lf 434217)) (lf 1745101) (lf 108807751456828358694338600) (lf 3375473))) (node (node (node (lf 11476770955) (lf 10940039198) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417126) (lf 114363102478534) (lf 68727597867061)) (node (node (lf 14161207443) (lf 138550143057966) (lf 14161207443) (lf 14161207443)) (lf 4094074901) (lf 5839052823) (lf 3375377)) (node (node (lf 10478164998020038606860) (lf 16912449603) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 103916399665309) (lf 139103322218653) (lf 3211591)) (node (node (lf 56628540203047) (lf 138555109113976) (lf 56628540203047) (lf 56628540203047)) (lf 127008023109831) (lf 1630362445917274154) (lf 3187075))) (node (node (node (lf 17043571204107) (lf 136350046027806) (lf 17043571204107) (lf 17043571204107)) (lf 35737416622125) (lf 101553310987325458780586000) (lf 942183)) (node (node (lf 30238650327047) (lf 16912449590) (lf 30238650327047) (lf 30238650327047)) (lf 35737953558569) (lf 16711950549) (lf 3440927)) (node (node (lf 10671595673) (lf 15369683030) (lf 10671595673) (lf 10671595673)) (lf 1433759) (lf 1859683) (lf 3359063)) (node (lf 7046832169) (lf 15638012103) (lf 110016824881924623227781164) (lf 9664225296)))) (node (node (node (node (lf 1006706695) (lf 117657945423896) (lf 1006706695) (lf 1006706695)) (lf 129205167038635) (lf 8634058124478226456770) (lf 132507057856721)) (node (node (lf 6420178585566483398790) (lf 15435874339) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132504104607919) (lf 63228026183699) (lf 1711436585663037500)) (node (node (lf 32437539397651) (lf 119859653066816) (lf 32437539397651) (lf 32437539397651)) (lf 1414163272302936090) (lf 120960977551514) (lf 3457327)) (node (node (lf 864778000343957648) (lf 131956428636256) (lf 864778000343957648) (lf 864778000343957648)) (lf 1859779) (lf 128108608643271) (lf 3211625))) (node (node (node (lf 900803498022609030) (lf 10469531676) (lf 900803498022609030) (lf 900803498022609030)) (lf 7315234829) (lf 14027432077) (lf 134706483716307)) (node (node (lf 3422724115) (lf 13087653934) (lf 3422724115) (lf 3422724115)) (lf 92487031319405306755432466) (lf 5704933397) (lf 3227907)) (node (node (lf 120409073885339) (lf 15033983072) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 123709890977997) (lf 3375425)) (node (node (lf 1482915) (lf 131956831289446) (lf 1482915) (lf 1482915)) (lf 1630279) (lf 136904835915977) (lf 3539313))) (node (node (node (lf 11476885643) (lf 105563719991326) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 113813011087502) (lf 136905641320629)) (node (node (lf 1220629) (lf 1597494) (lf 1220629) (lf 1220629)) (lf 16443154611) (lf 14430036119) (lf 3211543)) (node (node (lf 14832607389) (lf 123159127523406) (lf 14832607389) (lf 14832607389)) (lf 139100906021021) (lf 8265136760400524181660) (lf 3162443)) (node (lf 127004935774343) (lf 7896134315035445444742) (lf 129758144512202) (lf 3416479))) (node (node (node (lf 43432789811215) (lf 442403) (lf 43432789811215) (lf 43432789811215)) (lf 26941189333009) (lf 123709085573321) (lf 843831)) (node (node (lf 118207768879251) (lf 113262180548666) (lf 118207768879251) (lf 118207768879251)) (lf 35737953542169) (lf 16711753881) (lf 3178789)) (node (node (lf 10671562897) (lf 133055269191766) (lf 10671562897) (lf 10671562897)) (lf 1441187618913452080) (lf 8929260084949279064226) (lf 3473755)) (node (lf 11342766217) (lf 1646729) (lf 139104127639757) (lf 123154966773776))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136349106503696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 99740291233316286277107722) (lf 132507057627309)) (node (node (lf 43432789794823) (lf 548899) (lf 43432789794823) (lf 43432789794823)) (lf 35737416605713) (lf 132505178595473) (lf 8121131065)) (node (node (lf 711652314142883974) (lf 15369453626) (lf 711652314142883974) (lf 711652314142883974)) (lf 94300641405253634983526424) (lf 51133398212635) (lf 3326245)) (node (node (lf 15101075615) (lf 15369715802) (lf 15101075615) (lf 15101075615)) (lf 1581245) (lf 958565) (lf 3408225))) (node (node (node (lf 11208302727) (lf 128653061865496) (lf 11208302727) (lf 11208302727)) (lf 6862972516324592599178) (lf 5436448843) (lf 132506990739632)) (node (node (lf 1187857) (lf 16107462768) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 133604958691475) (lf 139104664395965)) (node (node (lf 32437673615371) (lf 131954281152576) (lf 32437673615371) (lf 32437673615371)) (lf 103916399648939) (lf 53332555817037) (lf 3326259)) (node (node (lf 417827) (lf 15436914790) (lf 417827) (lf 417827)) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 3457387))) (node (node (node (lf 5033271307) (lf 126454307012636) (lf 5033271307) (lf 5033271307)) (lf 12685025453) (lf 1695823) (lf 134156727894194)) (node (node (lf 3422773267) (lf 11677769774) (lf 3422773267) (lf 3422773267)) (lf 8929061900174174208146) (lf 14832804051) (lf 3482023)) (node (node (lf 120409073868939) (lf 15705071722) (lf 120409073868939) (lf 120409073868939)) (lf 35738221912093) (lf 139103053766861) (lf 3522881)) (node (node (lf 1876141) (lf 136355146301546) (lf 1876141) (lf 1876141)) (lf 56630151012359) (lf 8855486620552901755048) (lf 3211639))) (node (node (node (lf 24740957921293) (lf 119857371365406) (lf 24740957921293) (lf 24740957921293)) (lf 11879702671) (lf 44535523123217) (lf 9150688575524852891828)) (node (node (lf 17044108140563) (lf 827446) (lf 17044108140563) (lf 17044108140563)) (lf 3825655831) (lf 14430150809) (lf 3244315)) (node (node (lf 157232243359758) (lf 131955220676686) (lf 157232243359758) (lf 157232243359758)) (lf 139100905906333) (lf 193520556802128) (lf 3457359)) (node (lf 1384489) (lf 7047028807) (lf 129207784521898) (lf 83572547584016)))) (node (node (node (node (lf 1597575) (lf 10200834072) (lf 1597575) (lf 1597575)) (lf 58827026554891) (lf 129207314784459) (lf 9298240007367613317292)) (node (node (lf 113810124972175) (lf 14362001443) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446953) (lf 132505178546321) (lf 136905641238713)) (node (node (lf 1261038683667218452) (lf 133053390143546) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 136902151184537) (lf 1558295504352788506) (lf 3326247)) (node (node (lf 12953297041) (lf 133055537627226) (lf 12953297041) (lf 12953297041)) (lf 581699) (lf 2007269) (lf 3539297))) (node (node (node (lf 13355835527) (lf 138548666662936) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 6241755149) (lf 1085497268139327664)) (node (node (lf 11879456911) (lf 16644333688) (lf 11879456911) (lf 11879456911)) (lf 7084346957107568115856) (lf 133605361344659) (lf 139104597278908)) (node (node (lf 50031738707979) (lf 13825065027) (lf 50031738707979) (lf 50031738707979)) (lf 846779546229620890) (lf 51133398229021) (lf 3359035)) (node (node (lf 1466531) (lf 16241279077) (lf 1466531) (lf 1466531)) (lf 1679561) (lf 62129454243913) (lf 3244397))) (node (node (node (lf 2885902347) (lf 136349911810076) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 1504246261309030414) (lf 2007157)) (node (node (lf 14161191059) (lf 131953073193006) (lf 14161191059) (lf 14161191059)) (lf 7852171315) (lf 16443482325) (lf 3178765)) (node (node (lf 51131384569877) (lf 16241942642) (lf 51131384569877) (lf 51131384569877)) (lf 95509714816837451367415836) (lf 123709890928797) (lf 3293509)) (node (node (lf 30239724216359) (lf 138554572243056) (lf 30239724216359) (lf 30239724216359)) (lf 113812943986823) (lf 59930564976683) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 128653464518686) (lf 112710479126669) (lf 112710479126669)) (lf 11745419407) (lf 62128917192781) (lf 991335)) (node (node (lf 47832447000599) (lf 16107044918) (lf 47832447000599) (lf 47832447000599)) (lf 11437233557518980268054) (lf 16711868617) (lf 3522845)) (node (node (lf 1302671) (lf 119861129461846) (lf 1302671) (lf 1302671)) (lf 1581215) (lf 1843421) (lf 3162451)) (node (lf 7046766631) (lf 12101532530700077023240) (lf 68727060930637) (lf 9664118800)))) (node (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (lf 90068884532266470469812234) (lf 120410416439435) (lf 1657386792527921200)) (node (node (lf 113810124955783) (lf 15033172003) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849709) (lf 8855446076609772716176) (lf 2072701)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (lf 33539064422427) (lf 120410684874907) (lf 3375405)) (node (node (lf 15100747921) (lf 15369764960) (lf 15100747921) (lf 15100747921)) (lf 1630403) (lf 7047274535) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 10469425180) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288702989) (lf 13758980237) (lf 7718330451)) (node (node (lf 7674638247921714299016) (lf 102266258800686) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284424723) (lf 8929206034056095482002) (lf 3162371)) (node (node (lf 120407060603027) (lf 14630469699) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026781) (lf 68725987057741) (lf 3522875)) (node (node (lf 10773348927599370633250) (lf 16912449637) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1876173) (lf 136905372803303) (lf 3457393))) (node (node (node (lf 10403045515) (lf 95668115193886) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 936862535504150670) (lf 112434528969722038816768052)) (node (node (lf 12013756563) (lf 12482723894) (lf 12013756563) (lf 12013756563)) (lf 7852236853) (lf 1540278906820018198) (lf 3457297)) (node (node (lf 14832345243) (lf 16913031292) (lf 14832345243) (lf 14832345243)) (lf 139100906021045) (lf 139103053717661) (lf 3293511)) (node (lf 56628003266567) (lf 118211393151111) (lf 1630361895557480490) (lf 3219847))) (node (node (node (lf 17043571204103) (lf 138549069316126) (lf 17043571204103) (lf 17043571204103)) (lf 26941189365777) (lf 123709085573325) (lf 942167)) (node (node (lf 47830836371463) (lf 105565599039546) (lf 47830836371463) (lf 47830836371463)) (lf 35737953558553) (lf 16711852185) (lf 3473695)) (node (node (lf 10671595665) (lf 126458199326806) (lf 10671595665) (lf 10671595665)) (lf 105565599940766) (lf 106994141352965631956762658) (lf 3539287)) (node (lf 7046897705) (lf 1712329) (lf 139104396091627) (lf 113259361976336)))) (node (node (node (node (lf 1543626759) (lf 119856968712216) (lf 1543626759) (lf 1543626759)) (lf 129204227498123) (lf 8043708269824413548682) (lf 132507057856689)) (node (node (lf 7600842263877932630150) (lf 15436374118) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132503030849681) (lf 102158438002440724053245970) (lf 1711436585662906428)) (node (node (lf 32437539397643) (lf 123158187999296) (lf 32437539397643) (lf 32437539397643)) (lf 1414162721943142426) (lf 990912328639266970) (lf 3506479)) (node (node (lf 1008911880251736216) (lf 133055940280416) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 598083) (lf 128108608413863) (lf 3309929))) (node (node (node (lf 900812294652502150) (lf 113260167282716) (lf 900812294652502150) (lf 900812294652502150)) (lf 90673421238059478307651596) (lf 15906611405) (lf 134706483716275)) (node (node (lf 5570207763) (lf 113261375242286) (lf 5570207763) (lf 5570207763)) (lf 133603213615283) (lf 7852499029) (lf 3260675)) (node (node (lf 120407194820755) (lf 1876163) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860077) (lf 139103322218715) (lf 3408193)) (node (node (lf 1417385) (lf 133056342933606) (lf 1417385) (lf 1417385)) (lf 47834058006599) (lf 136904835915945) (lf 3277173))) (node (node (node (lf 13624369291) (lf 10603749406) (lf 13624369291) (lf 13624369291)) (lf 11879702699) (lf 1712209) (lf 139104664576213)) (node (node (lf 15944596496403) (lf 13825065014) (lf 15944596496403) (lf 15944596496403)) (lf 12685090997) (lf 118211661586583) (lf 3375385)) (node (node (lf 8117414155484147122316) (lf 13825253454) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472885) (lf 9298167940976811344028) (lf 3293515)) (node (lf 127005338427527) (lf 8486430125394151096454) (lf 129758144512170) (lf 3473789))) (node (node (node (lf 43433863553039) (lf 1335350) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688745) (lf 132505178595529) (lf 712759)) (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023605) (lf 1008923978503880856) (lf 3195173)) (node (node (lf 12953313433) (lf 136353804124246) (lf 12953313433) (lf 12953313433)) (lf 175926223011896) (lf 8929278099347788546210) (lf 3490139)) (node (lf 15637749927) (lf 1663051) (lf 139104127639725) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x275e3fe82851189 0x22e22f9c5850be5 0x1fca4ecc2850526 0x27664ec87ed0506) (w 0x26f24edc4690895 0xeea4eec9cd0cde 0xfc422c49df87ee 0x19ec4bf49e188ba)) (q (w 0x279633e88f293c7 0x1bc24f3c07b04ad 0x27a639e86f18fca 0xe024f5c7e50e79) (w 0x4ac0b249ed93d2 0x27c623d845893df 0x1b2c3a349f38122 0x1d124fbc38313eb))) (q (q (w 0x27e637c83830d92 0x240a3e7c7d10f9d 0x15e42d149fb8256 0x27fe27883ba93fb) (w 0x1e12500c7e50e31 0x28160b48a038de2 0x19bc4f24a078ada 0x270433988ea93cb)) (q (w 0x280c2b649e593ca 0x282e3f2872e9413 0x1faa506c31d0f0a 0x592507c87108e6) (w 0x19bc4cc4a119412 0x1c664f587189427 0x172a50ac4150a31 0x12a428c4a1783fe)))) (q (q (q (w 0x277e21889de9433 0x1f943da4a1b88b6 0x11ec24083ba943b 0x288620683ba943f) (w 0x1b6237dc6cb0df5 0x28043da46d98f1a 0x289614183829447 0x289e4c6852b1095)) (q (w 0x28a638e87b90ded 0x28ae484866f1221 0x15b2516c6711341 0x19c44bb4a2f88e6) (w 0x278c4e04a318cde 0x4ac0b349c19462 0x234c33888c093c7 0x19c433f88f29463))) (q (q (w 0x25fc33988e09467 0x286c22e4a359466 0x28de10682569437 0x28e60d782c30035) (w 0x1bf4391c7d50e45 0xdf251dc1b70576 0x11e41dd4a3d8672 0x59a51fc3f107be)) (q (w 0x3ac0b44a419452 0x291616c82c49487 0x291e12182450d59 0xc64524ca0b0e79) (w 0x17dc3124a4b86fe 0x1b1c38e8258949b 0x29460b486f7149f 0x5a2529c6590c91))))) (q (q (q (q (w 0x1e1a52ac38113d2 0x15ac52bc7db0fba 0xdbc1b6885694b3 0x24d4448801a94b7) (w 0x297e3c6878a94bb 0x298e2b58a618e8a 0x1ee43b34a658702 0x1c7c3c687688ecf)) (q (w 0x299e12c844f0ed3 0x1cfa534ca030ad5 0xe02535c7db0fba 0x29b63c586c90e8a) (w 0x1e14537c7e50ef1 0x29ce364873494e3 0x1bcc53ac7dd0e61 0x29ce539877e94ef))) (q (q (w 0x225649c88950035 0x6a53cca6f0fb1 0x6a459c8b312ae 0x6a442c917110a) (w 0xeea44cc899127a 0xf5422a4a7b88fa 0x29ee29e8a7a94fb 0x29fe2a8854d0775)) (q (w 0x151c540c4090a39 0x27fe27389fe9507 0x1d0a38ec6c70e39 0xda43564a4f949e) (w 0x71c0e4858d0b1e 0x2a1e23b83ba950b 0x2a2600a80190291 0x226e1dd889b0035)))) (q (q (q (w 0x2a2e1cc839b0a31 0xc6a394c7e50e51 0x163c3554a8d8566 0x1f943ba4a8f8b1a) (w 0x186c36587bc8eeb 0x19cc46f47478e8e 0x19fc46c4a9192d6 0x219254ac91b1527)) (q (w 0x2a6642c8a978cfe 0x21fe46e887f0035 0x25fa390c6cb0e41 0x2a6e48d88e105f2) (w 0xeea54ec67f11e9 0x1dd43c24a9f8a8e 0x2a863ee87da8eeb 0x2682364c6c90df1))) (q (q (w 0x1be6472891f05f2 0x72a516ca2d12e1 0xe9a448c9751122 0x163c3564aa38e96) (w 0x13ec51a4aa58b1a 0x21d2554c4ed154f 0x1c1a555c8590ce6 0x191a362c1b70d8a)) (q (w 0x1e12383c5890b1e 0xe6c2704aad9402 0x1d8c2274aaf872e 0x8842f14ab18d9a) (w 0x2ac655887848443 0x2ace46c86731255 0x239455ac6731341 0x2ae633f88e4956f)))))) (q (q (q (q (q (w 0x177a55dc6590c8d 0x293c1c04abd8af2 0x2b063f28762957f 0x1f743bd4ac38f0a) (w 0x2b1e1e5845a958b 0x2b2646a829d139d 0x113c565c7670ded 0x25ec2db8976959b)) (q (w 0x2b46301862a959f 0x2b4e0ed85bb0b51 0x116c22a805b0139 0x2b5e1cb83e095ab) (w 0x214256cc4170a31 0x5a256dc339066e 0x22f400d4add93f2 0x223400d4adf90f6))) (q (q (w 0x163c322488d9262 0x18042f04ae18b12 0x18922f0c40b0436 0x28fe1dd8a3f0c0e) (w 0x2b8e0fc81ff0c59 0x18ac31383f90b91 0x162c2c7869495cb 0xfdc1fd862c95cf)) (q (w 0xfdc218849695d3 0x1eda575c45b08ba 0x14c44c14aed8d8e 0x178a577c8451346) (w 0x183a578c2430496 0x1e8a579c58d0876 0xf6422d4af58fca 0xd04106831c95ef)))) (q (q (q (w 0x2bee140838295f3 0x1e8a527ca4f0705 0x2bf62e98617143a 0xdfc3d1c9eb0f45) (w 0x2c06535837e95ff 0xdfa581c58d0c19 0x292418d4b058e7a 0x1ada584c37f160f)) (q (w 0x1c37e8b0b8faa 0x8241078b0d836e 0x2c46139862a961f 0xe02589c20d04b5) (w 0x1a58ac2570e32 0x2b5a35bc6b90d6e 0xcc22d46b987e2 0x2c66327869c962f))) (q (q (w 0x1ae622e86b908b1 0x1cc458dc7dd0e35 0x2c76198837e8e63 0x2c7e17b82f91059) (w 0x234a590ca490639 0x235a591c911041a 0x50c28d4b2585ee 0x2ca60bc891e964f)) (q (w 0x1cda595c47f0775 0x16242be46cb8d96 0x282c3ec457d8362 0x2cb629c869a8e6f) (w 0x1172597c5e90d39 0x16c2f34b31882a 0x17dc2ef4b3380b2 0x1d8e50e8762966b))))) (q (q (q (q (w 0x1b1e3db86c70e85 0x17dc3554a1d8706 0x245c17c8952966f 0x2a7e2a18a9e9673) (w 0x2bfc2e84b3b8a32 0x2cf60a2851a95ff 0x1aaa59fc7b90f4d 0x17525a0c6b105c2)) (q (w 0x1f743d24b43841a 0x2d1e23f845a968b 0x2d2619885e90d61 0x95a5a5c5b90c49) (w 0x2c6c3d24a239446 0xe641cd85208f4b 0x1d2c3ea876e9637 0x1d763ea875c8edf))) (q (q (w 0x2d361d384050e96 0x2b7a53dc53b14f5 0x14825a7c0970136 0xa044014b51882a) (w 0x9441418b53919e 0x2d4e4ec8b5296ab 0x24aa5abc5eb0d41 0x13141dd42fb85f6)) (q (w 0x2d6e254852096b3 0x11725aec5eb0c31 0x14f41dd4b5f87aa 0x2d8e1a0883a96c3) (w 0x2d96018803509c1 0xfdc5b3c4cb0775 0x26c22c4b698872 0x2db61e5845496d7)))) (q (q (q (w 0x17225b7c1c50561 0x1726312862b0406 0xeea5b8c4cd0775 0x13825b9c4e309d2) (w 0x13e41dd4b7587ae 0x2de61f983ba96ef 0xda25bdc4c70775 0x14ec5b04b7d85b6)) (q (w 0x2a1e23e8a868a77 0x1a825b0c48308a9 0x1d2a366c6cd0fb2 0x2c2e1d380071616) (w 0xade15a82b71619 0xeea0dcc1b90035 0x16b434a448d891a 0x2e0619886b096ff))) (q (q (w 0x15ea5c1c4cd0d55 0xfcc1ee457b8b12 0x29b65368568970b 0x157e2af83b50ac1) (w 0x14722b0c78d0f75 0x19125c3c547081e 0x129428d8b89899e 0x2e3620a84549717)) (q (w 0x1fba5c7c3f309c1 0x2e4e45a8b9180f6 0x2e5621c8441016d 0x10d412585d90c15) (w 0x2e5e35786ab0c8a 0x5945ccca030ad1 0x1484219851a9737 0x2e7e0768164973b))))))) (q (q (q (q (q (q (w 0x1bca2d0c5a10af9 0x29dc0b34ba18fba 0x2e9619c831b1747 0x2e9e1fc83f10b51) (w 0xc725d4c5790c89 0x4645cf8bab94ee 0x2eb612586aa973f 0x146c28c805f0841)) (q (w 0x2ec61a5837e975f 0x1de2306c43f0c19 0x189a366c5090d9a 0x2b0c2b34bb38552) (w 0x2ede2348bb5889a 0x18b25dcc5eb0ba1 0x2e843bd4bbb8b6e 0x4ac28689ef0ef7))) (q (q (w 0x2dde27a8b769743 0x1432246c4890919 0x18325dec4010236 0x183631686250492) (w 0x1e9e3d387b90ef9 0x2efe20085d70a12 0x2ba431386070775 0x2f0e50481669783)) (q (w 0x5925e2c07d08d6 0xf542704bc78232 0x2f2e294850c9793 0x2f3602f805708b1) (w 0x142c5e7ca710ad1 0x2f4e2fe85dc97a3 0x185a2b0c5610f15 0x230a2d9c5b3051e)))) (q (q (q (w 0x2b0c225478b8952 0x19f44654bd58ada 0x11a430a4bd7916a 0x2f6e33e88b497b3) (w 0x2f76460867b1195 0x15a25efc469119d 0x1f6c3ee8be18f0e 0x2f8e33988b48fb7)) (q (w 0x23545f2c35d1069 0x18525f3c5290a56 0xe9a5f4c5690ac2 0x148c2b447518ea2) (w 0x2fb601a85a497d7 0x22da5f7ca6b0d41 0x28e25f8c8b90672 0x441134bf3844a))) (q (q (w 0x280c0b24bf5858a 0x1e3c4fa8bb097ef 0x1cae3a4872a97f3 0x2fee22c802f08a9) (w 0x2dd41eb802b08b9 0x296c1b98bf097fb 0x2fe42b44bf190ae 0x2ffe1a0831a97f3)) (q (w 0x234a600c48317f5 0x191432d8c0397c6 0x15aa602cbd70af2 0x2fec1f04c0788d2) (w 0x280c0b343e188aa 0x302e23486189813 0x169401a8bf317e9 0x72c33585bf0b46))))) (q (q (q (q (w 0x191432685e705ba 0x17f43008bd70af2 0x21ec60283bb086a 0x15aa5fac8bd1192) (w 0x29643504c0d94e2 0x1ee43c4856a94b3 0x1e242b64c0f8f6e 0x18543dbc7b70f72)) (q (w 0x1d2a609c45f1823 0x1d2e1d387910faa 0x2fa42d684d90b45 0x29f429488bf08d2) (w 0x10d42fe843b11aa 0x128c25483bb1186 0x2fd42f488bd1192 0x22d260acbd70af2))) (q (q (w 0x305460bc8c10cfe 0x13ac60b4c15919e 0x15a260acc15118a 0x2f3c2844c198f0a) (w 0x169401a83dc9837 0xf642d54c1d8b46 0x168c50b85aa983f 0x28c426c8bf4942f)) (q (w 0x2f5c4648579142e 0x17e45ac4c15982a 0x2fd445e88c9182a 0x30560958bf097eb) (w 0x178a610c6590d55 0xc7a611c20707fe 0x309e45b8c258256 0x1462614c40b07c1)))) (q (q (q (w 0x1432615c40f0a7a 0x1d3c1d34c2d8256 0x30be20785188e9f 0x19aa618c5750c89) (w 0x30ce322864d05ba 0x2ed261ac6c70701 0x22da61bc46b00fa 0x2f96095811b17ca)) (q (w 0x15b23b7c76f074d 0x1e343bf4ab19562 0x30ee0a385209873 0x1de261ec5230ad5) (w 0x309a3bcc37f13d6 0x27ae15982070656 0x27ac45b8bf10631 0x27ae15982070656))) (q (q (w 0x125a613c5430d55 0x18420f4c3f811e 0x1aaa620c5df0bba 0x311632f8c438a9a) (w 0x148c29486ab11a9 0x312653f86aa988f 0x312e1938243044d 0x3072626c4cd0c89)) (q (w 0x1ac461984eb0d1a 0x31341dd84330816 0x312c32288bd1192 0x15e432685dd00c2) (w 0x21ec5fa8bd7157a 0x1a7c60a8bca989b 0x1f943c687d90efe 0x27ac45b872f0e6a)))))) (q (q (q (q (q (w 0x1ac446a85290656 0xeec20784331186 0x232462688c5180a 0xffc322864f117a) (w 0x19342ee80611896 0x2fd45eb8abd0af2 0x16dc312472f90f6 0x1f9603e81668eff)) (q (w 0x59a43dc2f70705 0x15f245bc07d159a 0xe5c2d0457d873a 0x15ee0d8857a8b43) (w 0x782163c1af058d 0x6ac0f241e18356 0x12c61cd84b083cb 0x19a2333c58f0ccd))) (q (q (w 0x6c42bf46698b1e 0xf761cb83dc8aff 0x89a25ac39b0969 0x6b41154227835a) (w 0x8a60d682288457 0x12ca20fc399083d 0xe6c25b44b38736 0x78e0d581e2896f)) (q (w 0xb121efc39707bd 0x163c33542c5835e 0x8b60d6822c8cd7 0x182a211c3990845) (w 0xe64210460b8b1a 0x10761cc841c8843 0x171a4efc39913bd 0x162c2e545c78b16)))) (q (q (q (w 0x183e2c6860e8b97 0x2d4a4f5c1af1489 0x24c5a74a4586f2 0x2d3e1cb8b84959b) (w 0x8525a9c1af1895 0xe3c1e44215834a 0x101e1c884068793 0x85a202c3910809)) (q (w 0x160c2da4217834a 0x195e2c386568b6b 0xaea15ec1a70579 0x16142fa42bb834e) (w 0x127e1c9849e8beb 0x762109c1a50425 0x6a42bb41d98346 0x28ee0d38a3a8aef))) (q (q (w 0x28fa587c1a5161d 0x1b040034a3f838e 0x1b0e36180068d83 0x1a35dc6bb000d) (w 0x1afc00346bd8d7a 0x1afe37e81b6800f 0x6da37ec6ff036d 0x1c0c0db46ff8e02)) (q (w 0x6de38281b68e03 0xe9a11fc717047d 0x1d6c1f743a78e9a 0x1c0e3e5868087df) (w 0x1a02382c7c70d01 0x1f1434047178f9a 0x1bae3ee86ea8d03 0x1b5a370c7d10dc1))))) (q (q (q (q (w 0x1e3437146d78f72 0x1bb63c686ec8dc7 0x1b9236dc7490db5 0x1d2437746e58e92) (w 0x1d263ea87908ddf 0x1c223a6c7d50ea5 0x1f5434047098faa 0x1d4e3eb87928d03)) (q (w 0x1aea368c7d70da1 0x1f5c37e46bb8fae 0xe9e3eb83a68dfb 0x1af23adc7c90f29) (w 0x1f2437f46bd8f92 0x1e3d980068dff 0x1b4a380c7b30e01 0x1e0c3ab46d38f06))) (q (q (w 0x1d7e3c1875e8eaf 0x1d3a360c7830d81 0x1cec387474f8f06 0x1c5639d87148e1f) (w 0x1b0a393c73b0e4d 0x6ac00d46c38e76 0x6f60de801a8357 0x6a0d8c1b10035)) (q (w 0x6bc00d41ad835a 0x6ee0dd801a835f 0x6a39dc8550035 0x22ac00d4783913e) (w 0x1e46453801a8f1b 0x6a3c9c8af0035 0x340e5401b9146 0x4e00981ca801b)))) (q (q (q (w 0x72a00bc0170395 0xe542bb41cb9112 0xe742bd45778b02 0x15fe2c4857e8f2b) (w 0x72a0d8c39d0361 0x218439d41cb927e 0x1e0e4a187828e77 0x1e423c6c94f0f19)) (q (w 0x254c3c947919296 0x6e4a3801a8f27 0xb123d9c397147d 0x36c1958227038a) (w 0x6bc1ed84b08f73 0x29d418d47c581b6 0x1f260908bfe8f8f 0x1f2e18d87370d39))) (q (q (w 0x1f36009800d035d 0x18aa3e8c33706fd 0xc5c2ea47d5887e 0xe0436386188faf) (w 0x21563bd81668fbb 0x1bca444c40907c1 0x180c2e447c78f8e 0x228e2638b88913f)) (q (w 0x229e32384c90c99 0x1144455cacb02cd 0x24fe0b38856915f 0x115451fc05b0845) (w 0x9245814b8588b6 0x143a5c4c6250c5a 0x92c3054bff8ef6 0x30566218c058d5e)))))))) (q (q (q (q (q (q (q (w 0x1432621c3490d89 0x14c409086a114f2 0xefc5854c4b8682 0xce461a43bf878a) (w 0x30d62988bbc878b 0x2ee2618c4991861 0x2bb430c4c4d967e 0x31462ba85d0989f)) (q (w 0xe02629c4991791 0x36c2584bef97de 0x315e2ba864c98ab 0x300a62cc0590451) (w 0x29f445f4c5b89d6 0xe0262ec3ff0802 0x2e8c18e4c5f84e6 0x316e62d8c169747))) (q (q (w 0x4c00b800d15bd 0x318e24c864898c3 0x7342d44c658566 0x31a61de8c678b5a) (w 0x1f4455c8ab0899 0x1f423688aa98d7 0xacc24c8c5698db 0x31be2db860c98af)) (q (w 0x18b42f4827317dd 0x1ac25f7c5b70c4a 0x91c1574c7186a6 0x189431586b10b76) (w 0x27d41bf4c738c06 0x17ac20086cc98eb 0x31de33c88b48d9b 0x234263cc6771181)))) (q (q (q (w 0x27a41bf4c7798ee 0x1aba63ec16518f7 0x9143074c7f86ba 0x1774641c5e71903) (w 0x321e01681aa990b 0x2b7a644c4150a39 0x145e28b8bcd17f6 0x1f22645c5eb0c29)) (q (w 0x30143554c8d8d96 0x1472647c663180b 0x1462648c3ff022e 0x10546424c9387fe) (w 0x1d1e3a38382990b 0x325608d85310a15 0x199a64bc2e10d61 0xbc270466785c2))) (q (q (w 0x1aac33386b09933 0x326e21985dc8ccf 0x314264ecc5f0c4d 0x297c2b64c9f8bd2) (w 0x327664e8ca18e8a 0x3272630c8c918c1 0x31842dd862508be 0xcc41b183671172)) (q (w 0x180c62386b10cc2 0x327629588350a46 0x1ac23b7c76f093d 0xf225f3c52317ce) (w 0x21c5854ca38046 0x155c2ac83ba994b 0x2f9441a86b1194f 0x2f9646488bd0236))))) (q (q (q (q (w 0x12642ee83ff0a11 0x1daa654c72f0af2 0x1b143d84cab93ea 0x32b61038abc8f63) (w 0x1a6a5c1c4cb1705 0x16e42d14caf9542 0x168a659c3d11963 0x15e46594cb587a2)) (q (w 0xfd41f88624996f 0x18ac1fc86269973 0x1134651844a9977 0x32f6156862c9947) (w 0x15a265fc5791865 0x330e3d48cc194be 0x1d5424f83a51945 0x32400386bb0ee2))) (q (q (w 0x143428480490046 0x2b04537844b089a 0x1772662c5670f0a 0x128c3224cc78af2) (w 0xf442d44cc98cbe 0x333633086469997 0x112c026801f0d85 0x103c2ee401f889e)) (q (w 0x4ec56f4ccf8bf2 0x334628c851d0956 0x113c225804d080d 0x3356234856c99a7) (w 0x1a7a66bc6c50f41 0x29842b44cd98fb6 0x27f266ec37f19b7 0x337e39783d107f6)))) (q (q (q (w 0x1692670c243044d 0x1ac2671c5ab07ea 0x1bec0b24ce5864a 0x45c5084ce781ca) (w 0x29b228fc51f19d3 0x14e42b44ceb866e 0x331c2198c4099db 0x29a40b24c418af2)) (q (w 0xfdc1fd8a4c99df 0x147406c84b299e3 0x192408b8a8c99e7 0x442584cf58a36) (w 0x17bc30a4cf7883e 0xebc2dc8b8899f3 0x33f61ff851c99f7 0xdfa67fc6c50f85))) (q (q (w 0x15141dd4d0185e2 0x10fc6404d038a92 0x1a52640c5dd0bce 0x1a7c1788d058c9e) (w 0x1e1c4fa8aa106fe 0x2fbc22f856b0f1e 0x1bfc388821497df 0x2fbe2db8bee9a0f)) (q (w 0x2962684ca570d41 0x78252cc5390682 0x180c3554d0b806a 0x169468585a29a1b) (w 0x343e17883829a17 0x1772688c4c513bd 0x17041dd4d138bf2 0x13bc27283ba9a2b)))))) (q (q (q (q (q (w 0x34662de85a29a2f 0x307265ac5bd1969 0x343a68dc5a307e6 0x13dc1dd4d0f93ea) (w 0x20c6524d1d89fa 0x347e2fc8624994b 0xdfa679ccf30a31 0x4dc28d4d218672)) (q (w 0x349619c83809a47 0xef426c8c9317a9 0x2f4e2078bd29927 0x349e33283570d5d) (w 0x33965c385fd19c9 0x1ac2694c5ad0b45 0x34b62ff8d2b86ce 0x186a697c241055d))) (q (q (w 0xd9c63043c5878a 0x2f9442b4d3186ca 0x34d619c8a6c9a67 0x148c2958d2d1069) (w 0x347e2468d1e9a6f 0x34e623487870acd 0x32a44678d3b958a 0x34f65eb8bf50b6e)) (q (w 0x232a69fc3fb0a52 0x103c460867b198e 0xeec69f88c30952 0xfec3978bf5098a) (w 0x1cba69fc8c9117a 0x15e41f98d1b09b2 0x1cbe5eb88bd13fa 0x111c63b8c031a7e)))) (q (q (q (w 0x12a466f8bd69a7f 0x3506257864c99bf 0x34fe4628d3f11a9 0xfec5fa8c471a79) (w 0x231432c84470e5e 0x311e54f8c208e5f 0x34f646488bd17ea 0xfec27789fd17b9)) (q (w 0x1cbc4618d3d07e6 0x1cbe6018c771a7e 0x232c66285b717bd 0x2fa25efc8791176) (w 0x306a5f4c4690bd6 0x34fe3228d3d8932 0x13445ef85910af6 0x100463b8631117a))) (q (q (w 0x300c46685290d1a 0x350c2db8bdc9a87 0x300c2d68be9119e 0x1a525eec529119a) (w 0x15a432e878f1a1e 0x9cc15282ab18c2 0x1fb465e862d1172 0x117c234846b119e)) (q (w 0x18c443c88bb198a 0x2f6c662cc0318ee 0x343e200852909a2 0x18ba6a1c3390ef1) (w 0x23326a2c607054a 0x2fba5eecbdd1a1e 0xfdc67d4d0f8672 0x23545ee8c169a8f))))) (q (q (q (q (w 0x20d25eec8c50e5e 0x148c29586af1a62 0x2f7e4658bdf0b7e 0x11a445c8ca106fd) (w 0x20d4467833106c6 0x148c2958c9d0d5e 0x2f7c34a8cc505e2 0x134468b8bdb1196)) (q (w 0x100431888c9117a 0x31dc6018659119a 0x1cbc4628bdd182e 0x233c2db857a9173) (w 0x16b43468be90c8a 0x16d25edc8cd117a 0xb121d2c657074a 0x192416c80d7065a))) (q (q (w 0x3ac0b24bdd8d2a 0x2a8434f8bf117bf 0x15a43c787870df6 0x10d428c4be9916a) (w 0x35146304bf1887e 0x11ac31787ed0556 0x193c5f44cc588be 0x13cc4088bdb17ba)) (q (w 0x300c68b8b9d022e 0x31dc25488bd1192 0x2f6e2a38c209023 0x345c5f8881111aa) (w 0x300c46488bd0952 0x1cbc4628c1718ee 0x2842408c8b91186 0x138446780e508d2)))) (q (q (q (w 0x19142bd859d0b6e 0x13825f4c8bd0d1a 0x324c5088d3181ca 0x3312649c51b022e) (w 0x11a44678bdd0cba 0x4cc42b8be91926 0x345c28d8bf1022e 0x2f7646488bd0952)) (q (w 0x305a3a5c74b0aed 0x235429c883517ba 0x1cbc4628c0318ee 0x204429188b91186) (w 0x12a45f88d168e5f 0x1cbc6108c1717bb 0x232445e88110a46 0x31dc45c88c31806))) (q (q (w 0x204621c83ba8e5f 0x192245cc4691915 0x2f6a5f4c65d057e 0xdfa5edcd1717ba) (w 0x180c6104bdd868a 0x324e2528a9f0776 0x31563228c550c8d 0x1cba65ac5791969)) (q (w 0x24083472f98b6 0x35162fc83ba998b 0x2d326a4c3d50b45 0xfcc1f0405380a6) (w 0x131450a4d4b88aa 0x1cc566893e9a9b 0x353e2048cf2927f 0x89a6a8c40b0775))))))) (q (q (q (q (q (q (w 0x22c56f4d53848a 0x17fc3564adf811a 0x133c2648a149aab 0x323e64783ba8993) (w 0x215a6a7c3b51a9d 0x45c49f4d5782d2 0x356e2b086189ab3 0x355a6aecd030a39)) (q (w 0x5ce03980e502e6 0x355e1dd85fd0ccd 0x179c6afc05908b1 0x132c6a64d618832) (w 0x358e1e684549a9b 0x3562689c40b1a25 0x105450a851d0956 0x147406c85169ab3))) (q (q (w 0x78228bc415142a 0xf5422d8d65805a 0xec42ae4d6783fe 0xa2414786c49ad3) (w 0x35b608b81669ad7 0x32a26b7c0f902d1 0x28ea654ccb517ea 0x32a45eb4d718596)) (q (w 0x337c461878514de 0x1162654cc1718ee 0x32a42b44cdf87fe 0x30c42844ca9918a) (w 0x1f0c1d24c319772 0x8d41d2c6c50f42 0xb5c30a861903ea 0x30c420488c283eb)))) (q (q (q (w 0x117c53e83ff1a2e 0x232445e859103ea 0x234c3188879118e 0x2bb43c28af514de) (w 0x1a6c32786a10f12 0x2f5c2f587871542 0x1cbc45f8c17119a 0x1f0432b41f591aa)) (q (w 0x7d42b442d78e9e 0x233c63b88c51952 0x102c66341f591a6 0x32d46648bf50776) (w 0x1e862bc88c9117a 0x1cbc45f8bd7182e 0x5cc62985088f83 0x1e3c37d845b18ba))) (q (q (w 0x21e61ea878514de 0x2f2427281731435 0x231e1ea88c9117a 0x215c5f2c43b17c9) (w 0x2b7c56683f7092e 0x142428583ff08ba 0xf543c28a6f10f2 0x231c24c84ad0f16)) (q (w 0x22fc5eb878f0df6 0x7d43e088cd0e5e 0x23142b48c7711a6 0x1e2e2198b6683eb) (w 0x7d65f181f5182d 0x27f43e0c3fb142d 0x21e61ea88c90af2 0x195a463c07308b1))))) (q (q (q (q (w 0x106422c4c3199fe 0x317632d864498a7 0x5142904ca98946 0x102c4f84cff895e) (w 0x35ce21a862493e3 0x35d623c85b714fa 0x232445e8d1717ae 0x7d460b872f117e)) (q (w 0x2f5e205845483eb 0x2e22595c4791655 0x35de1dd847f0b82 0x30a25b6c47f16d9) (w 0x7d44694c29875e 0x33c45c183ba83eb 0x27dc3c74d798bee 0x35ee100862c93ef))) (q (q (w 0xf5453e8a3f08b5 0x35f669e8bc8947f 0x2e120facbe303e9 0xb6c1624be38796) (w 0x35ce6b98b889aff 0x13825d9c5bb1765 0x116c56f84ad01fa 0x2dee2198b7a95bf)) (q (w 0x15e432284c518a9 0x28c433d86591196 0x304c6b34a319182 0xf546a485ab0b5a) (w 0x232c2db8d489827 0x2304336867511a6 0x35626b3c72f117e 0xf5c3c7845d0df6)))) (q (q (q (w 0x105422f8cd10ada 0x14e441a85230a2e 0x23140fa85291186 0x232a41ac72f117e) (w 0x15fc33a85eb1826 0x22fc45e8835119a 0x233c46888c50e5e 0xf6422e483591aa)) (q (w 0x234441a8c78919b 0xeec2508c78906b 0x145c50a847908fe 0x230c29188c9117a) (w 0x234446281f50a52 0x359a28bc72f117e 0x20d428b857f0cee 0x145e46a88d1117a))) (q (q (w 0x102441acd171805 0x232445e84a90a32 0x145c39788bf0a46 0x7d446a85291186) (w 0x348a28bcc17118a 0xf642d448d5895e 0x31e60ba85009827 0x334606c80d11791)) (q (w 0x17742ef8419044d 0x2f9e2fb8d3717ce 0x199a3e0c7c10b45 0x782333c3b50c06) (w 0xf3468c4d2396ca 0x34de0fc81e09a33 0x21e26acc43b0775 0x15e45f38a310f42)))))) (q (q (q (q (q (w 0x230c0fa872f117e 0x1e8628b8c77118a 0x234c61084ef17e9 0x232c2918a310cde) (w 0x7d428b8c770f42 0x286c32f8b968f43 0x22f45e4817308ba 0x34ca0b9c3d51192)) (q (w 0xebc21a893f159a 0x230c51f8a7d08b6 0x13bc469487987aa 0x10c41dd88b50ce6) (w 0x28c625188c9117a 0xfdc42b8be50775 0x28c422e893f159a 0x5cc25184ad10f2))) (q (q (w 0xf5446188c9117a 0x10d4610850082e7 0x29f456f83af076a 0x28bc22f87ed147e) (w 0x5cc37887850ada 0x231439788bf07aa 0x31dc3d081f50a46 0x20d20b9c8cf0a2e)) (q (w 0x22f460b8173193a 0x31dc0fa88c51192 0x11520b9c8c30a2e 0xeec26c843b086a) (w 0x1964610864509de 0x19bc46088d31992 0x148c46488bd0cf6 0x22f40b988cb0af6)))) (q (q (q (w 0x145c63b872f117e 0x28420b9c7a103ea 0x2f6c60141f588be 0x145c63b88c9117a) (w 0x186a0b9cc1702e6 0x11cc51785178ac2 0x5ce62d81728af7 0x355a397ca730639)) (q (w 0x33c45c247a194fe 0x2e823f6c3af07e6 0x2da4355483581d6 0x22f633086ae90f3) (w 0x22fe1dd843f0c49 0x180c355868d0c49 0x19a62668668918b 0x23262398d5b145d))) (q (q (w 0x142a465c5170ad9 0x15e450b48cf8242 0x285e2948d34927f 0x28c651a83d513c9) (w 0x2fe2566c9f70ad9 0x14e45364adf8a72 0xc144794b978696 0x2f9e33a88ea97cb)) (q (w 0x34925fac3370701 0x179a5fcc52914c6 0x11ec2114c038af2 0x131450d4c1788ba) (w 0x23aa62dcb7507ae 0x1b1c5ae4c778cf6 0xc161828cdc993b 0x34ce09181270d85))))) (q (q (q (q (w 0xd141bf82d30d3d 0x9d413d86be9a6b 0xce45908d249aaf 0x49409486c09ab7) (w 0x154c2a783ba9acf 0x360e2958cea9b03 0x361619982fd06fd 0x6da568c48b15a1)) (q (w 0xe026c3c27504f6 0x4c43f4d898662 0x34da6c5c8e9002e 0x2f42132c02d04ca) (w 0x346c54d8d8a56 0x34a62ba8d289b17 0x19126c7c17b10b1 0x2fe26c8c4cd098a))) (q (q (w 0x15e46c84d938502 0x365e04a845c9b2b 0x1aba6ccc4c50961 0x64c46c4d9b85b6) (w 0x168631885a09b3b 0x367e28e80d90a31 0x347e27a8d1f16ed 0x116a6d0c1db0b49)) (q (w 0x10c42114da38136 0x369e561844c9b4b 0x1ac26c5c8e91b15 0x78a6d4c2470492) (w 0x22c43f4dab83fe 0x15e46414dad811a 0xfec1dd4c83998e 0x15e46ca8d1b1b5f)))) (q (q (q (w 0x21fc51c8d409b63 0x19743234d4191ba 0x23c46f4db3857e 0x36d623984690fde) (w 0xeea6dbc11b02cd 0x36ee5418db9879a 0xbdc37c84f31041 0x36f6198831c8df3)) (q (w 0xd0457c873716ad 0xf5c046845a8e6f 0x370654f851a9b7f 0x11526e1c1cd04b1) (w 0x78c1384dc588fe 0x371e1b481bf048e 0x288e5ae820d1445 0x12526e4c2451605))) (q (q (w 0x132c28d4dcb8862 0x2c841c04dcd8776 0x373e06981ae9643 0x148428e84c71021) (w 0x191416e82c49023 0x369422d4dd18c9a 0x3446688845a9b4b 0x374e27083f307bd)) (q (w 0x19326eac4a90c99 0x375e254864505ba 0x19326ecc2331619 0x376e2548dd7058a) (w 0x34926e6cb9d1b99 0x78264ec293193a 0x37762d185ab03fe 0x23926efc7310639))))))))) (q (q (q (q (q (q (q (q (w 0x13145ba46f98df2 0x378e1e88ddc9bc3 0x1772398c7310631 0x16a26a9c5e71aa6) (w 0x2e3c6e64de587f6 0x37a61ea85aa9bcf 0x117422c83f11021 0x37ae1ea8ddc87e3)) (q (w 0x7460eb81d11619 0x15720ebcc0f16b9 0x303e35786ad087e 0x26d26f6c2850fe1) (w 0x10e424b4def95ce 0x162c6a489a69be3 0xa0c43d4df38b12 0x2d7c6888bc89beb))) (q (q (w 0x136450d4d1187aa 0x1c6412a4df7898a 0x37e61ff85d68e33 0x16aa6fdc3d50b51) (w 0x3732017c02d005e 0x373655784e107a2 0x2f8e1d783f717c5 0x37f6099854b0a39)) (q (w 0x12ca66fc45f19bd 0xf3c5a344b3898e 0x2d1e2db85a4879f 0x342c0fd84cd0d29) (w 0xcf418c4dff8b4a 0xf346f242b5856a 0x380e1e68a7e9c03 0x2c326a2cae91a89)))) (q (q (q (w 0x1892032c06500ce 0x345c62a40678b82 0x179c357858d0a22 0x191c19583210bbe) (w 0x381632c86450736 0x27ac0e48daf0d29 0xe6c7028daf858a 0x1964323864501b6)) (q (w 0x179419382c49c0b 0x1aac356843305b6 0x364470245e58bfa 0x191c32280db0bca) (w 0x18b430745e58cb2 0x1a5418981bf0402 0x34741dd89df07f6 0xdac2ef85e70b1a))) (q (q (w 0x17946d7832b1b66 0x191c32280db0736 0x10d42f34daf9b22 0x1f45d24e058bbe) (w 0x24344388927139e 0x21da703c9671006 0x11b414988b7078a 0xf1433f87f8878b)) (q (w 0x25b41498d5a9c13 0x22da704ce090fee 0x1fc442d8e0b88da 0xf143f74e0d91fa) (w 0x383454a8e0911be 0x13641ee43c59c0e 0x241118d611bba 0x81c15983c49c0f))))) (q (q (q (q (w 0x2dc5fd83db077a 0x45c017825f0052 0x77c2d587c50a3a 0x89c1ba839b035a) (w 0x36c19582c5038a 0x171c703822706da 0x10ec21a84430bf2 0x7140e083af087e)) (q (w 0x36c702832b058a 0x16ac2e343c58b5a 0x136412f82690c56 0x104c2188c55044e) (w 0x1a541e285dd081e 0xb144f581c1038a 0x36bc1d78e050656 0x191c32280db0bca))) (q (q (w 0x19ec49143c59b22 0x25ec33d89bc8b8f 0x1fc04487ea8f8b 0x218c03d87f69b5f) (w 0x19f446c4e079b5e 0x19f44b14e099246 0x19f44cc4e0d91be 0x11b430d4e0f91ca)) (q (w 0x23bc33e89bc9c23 0x30462348c109c27 0x369e2348da70ad9 0x238270ac67d134d) (w 0x386633d8e178cfa 0x38644bb867f11d5 0x38760758adc9c37 0x25ba70fc5fb0bbd)))) (q (q (q (w 0x2602710c8e30cfe 0xa0c50e4a9d953a 0x216433e886c9c47 0x270c33e88f49c4b) (w 0x38a6234844c9c4f 0x2172715c67b12c5 0x1e32716c9190112 0x38be4d88013001a)) (q (w 0x23ba718c19911c9 0x38ce22f846d0c56 0x21ac00680130e75 0x1d8e3b1844c9c6b) (w 0x38d643580171c69 0x3400980171109 0x10ec58148859242 0x38de313862d1607))) (q (q (w 0x169271cc5790b55 0x17fc2ef4e3b8af2 0x11ac23989669c7b 0x14a429588509c7f) (w 0x390e246862c9c83 0x3916481852b1071 0x189a723cac10899 0x1e642bb4e498bee)) (q (w 0x10042254e4b8d8a 0x393e200844c9c9b 0x10826e9c4ad1ba5 0x264a210c521173a) (w 0x390672088430a72 0x182a728c6590d59 0x16b42d24e53887e 0x318e3278c629cab)))))) (q (q (q (q (q (w 0x3952577ce4115dd 0x17ac4374e418aea 0x1ab472986ae9cab 0x395e1228e349ca7) (w 0x10e453f8a9f0ab9 0x147272cc4cf194e 0x125272dc41b0276 0x123467d4e5d876a)) (q (w 0x2cda67dc3b10752 0x21e264bc5f7192e 0x39643584e5f8cb2 0x16dc3134e598d5a) (w 0x398e02f81489cc3 0x399633283570d59 0x1572733c67510e5 0x52c2b285030996))) (q (q (w 0x39a453f88689cd3 0x2a7c65388671062 0x21ac430862d0b82 0x39a67328d27087e) (w 0x39ae435886116d1 0xc2442e89f70ad1 0x148c332869505e2 0x21a427c8a7e93ef)) (q (w 0x39a4139861f13ee 0x21846938e651cd6 0x19e442c49f790d6 0x1964735c8731cd3) (w 0x2da42e18d7a9cdb 0x18926bdc86110d6 0x2da46bd86950d46 0x35ee2e1886b10c2)))) (q (q (q (w 0x1aac3018d171531 0x35ec736886b10c2 0x27de4fb8e6d9c6a 0x21845bb8a7f1a19) (w 0x30847334e6f90d6 0x345c33d88649ccf 0x21844358e670c06 0x360a733c5b710da)) (q (w 0x1ab41af885d1622 0x219c41883bb0c06 0x2a7c6538b690996 0x38d473788691cce) (w 0x21842e185c10d1a 0x27de4fb885b10d6 0x1994588c2df0d29 0x180c68b8a969ccf))) (q (q (w 0x1ab442c886110d6 0x38d254bc6651cce 0x2a5e4fb8a971af6 0x1a526bdc67f10b1) (w 0x2c443574e67861a 0x27dc54b8e6d0cca 0x2a5e200886693ef 0xeea588c4010a19)) (q (w 0x16dc4364e6d891e 0x39c609e851a9cdf 0x3662739c3650d5d 0x6d415d4e759a2e) (w 0x1b04386872503b2 0xc6418e8021018e 0x2804505825504ae 0x39de106837d0e7a))))) (q (q (q (q (w 0x282c12b80490639 0x39dc39e8e799402 0x39e273bc20d06fa 0x8342e94e79841a) (w 0x39f629488669cf7 0x39fe1fd83f313f9 0x76c16280111aa5 0x193432e8bf31c6a)) (q (w 0x3a062bc88610c8a 0x1692741c3d51531 0xcc40af4e858b7e 0x86c2e58d0a9d0f) (w 0x2c2584e89837e 0x12b439d4e8b87ba 0x103c7454e8d87b6 0x106c39d4e8f8776))) (q (q (w 0x2da67bccf7095e 0x96c12a8e0704e6 0x11b431688709d23 0x2dc3f58daf089e) (w 0x331c2df8e569b5f 0xeec7478c1d1c0a 0x21ac4308e8d07e6 0x197432d8e830af2)) (q (w 0xd47404e579556 0x91471a85bf0b4a 0x3a065558579198e 0xd40ed8bf3044d) (w 0x218471a85bf0b4a 0x1daa746caab0af2 0x57c4ed8831191a 0x13ac06b80cd10d2)))) (q (q (q (w 0x218c1de83dd0e76 0x2c16240cd8566 0x90c10e885b019a 0x219c3bf88711d1a) (w 0x10c42198435086e 0x381474083ff081e 0x3a0c43588610776 0x1934555865d0cb6)) (q (w 0xf4454c40cd8af2 0x33643b8e57019a 0xf12646c0db0589 0x3365558579019a) (w 0x2de272bc5790bc9 0x19741628bf31c0a 0x15e443588610cb6 0x395c06680110012))) (q (q (w 0x2aac2bc83c51556 0x36bc3b48e909d03 0x2bcc42b81f903fa 0x91411180551c6a) (w 0x7f60e68863040e 0x38141dd83d119ed 0x3a0c43588610bce 0x2aac72b80cd0012)) (q (w 0x15e474088a70c9a 0x3a0c1de81fc90af 0x16940308cc71666 0x215c10f8e350b7e) (w 0x191c32e8e57019a 0x35142bc8aab1d02 0x38d42df85a503f2 0x215c030821f198e))))))) (q (q (q (q (q (q (w 0x3a0432388a70cba 0x21845558e57019a 0xeea066c57910d6 0x37720fec5f90b72) (w 0x3342bc80090446 0x36c0ef873a843f 0x36cc3228647044e 0x16ac0e28aab0cba)) (q (w 0x87e10f80cd0af2 0x1e0239dc00b1bb9 0x1a3433548578e42 0x8746468647114e) (w 0x7fc10f8e350d2e 0x3344fe85790b56 0x1cee39d82c495e7 0x2bcc43b86591555))) (q (q (w 0x87439d86470c9a 0x7fc10f8e350436 0x3344fe85790b56 0xeec6548a98843f) (w 0x381406689fd0b7a 0x21844358579043e 0x105422c40cd9556 0x12140488458843f)) (q (w 0x329c1b386b4890b 0xfe61fc85ca8d6b 0xb7432080db058d 0x190620089c8858f) (w 0x1cee24c8c39119d 0x2164555867d1cdd 0x30e6066887295e7 0x13346a24cf790da)))) (q (q (q (w 0x27826a2ce370d2a 0x38da6d7c3af0846 0x140ec4e358b86 0x1e6c3ce8709074e) (w 0x162c181ef0b6a 0x237a1d3c5fd0d61 0x178a3cdc8ef08d2 0xa9c6c54e6f840e)) (q (w 0x10ec2f14e818542 0x3a3604488de9d07 0x3964357843b16e1 0x29925b8c3f716d2) (w 0x13a429d4a65866e 0xebc1da84fe9d1f 0x15fe1ce857e9d23 0x2dea3c5c3990f15))) (q (q (w 0x197c6134b7b8736 0x1f3600b87cc984f 0x1fb2033c47f00cd 0xde437c47ed87ee) (w 0x39d61cd8e748df3 0x27fa0fec58d03f9 0x2a2c5d74e93801e 0x30ce5708c32975f)) (q (w 0xb5a3b7c3930edd 0xe6c64942d78b0e 0x204658d88109927 0x36ea6fbc39b1bed) (w 0x71c35a4dbb872e 0x38d60df8e348d6b 0x22225e0c1c71781 0x3c62d4889875e))))) (q (q (q (q (w 0x7460d181d098b7 0x28a6f3caaf1bcd 0x107a050c0a10012 0x28e2ee85df00c2) (w 0x33923e6c1cb0f99 0x19ac3234ce58a8e 0xac64c4e95914e 0x2400581489933)) (q (w 0x3a6614f8e429d2f 0x27f42bc8bed07b9 0x2fb620a83f087bb 0xd601a859f1b55) (w 0x36ae4b6846b1011 0x28a74dc4011895 0x16343134e9d8b1a 0x2a845ab4e9f8b16))) (q (q (w 0x17ac2e94ea18f0e 0x169467185ca9d47 0x177403082269d4b 0x9041134ea78bbe) (w 0x3aa655e8cc700c2 0x1a5266bccd70b69 0x11b44ae42e185c2 0x38143074eab8ffa)) (q (w 0x5c3c94ead8bbe 0x3abe4da800d0026 0x3ac600484190d71 0x175a759c4010a1d) (w 0x3440834eb58802 0x325453c869e9d6f 0x3aee2a98b729d73 0x3400980170361)))) (q (q (q (w 0x5c0d54ebd8b12 0x201423689689d7f 0x213c29889909d83 0x3b1638087389d87) (w 0x352e6a5839708a9 0x301a466c0991199 0x3840324a5794ae 0x1960aa815301be)) (q (w 0x301a06fc4a90c89 0x3a43614ec79d42 0x3b2e09e851c9d93 0x2d9a61dc41b1875) (w 0x2d9e2708aaf07e6 0x3b363ca83db0b51 0x1a7a767c2850fd5 0xf82631c50b18c6))) (q (q (w 0xf8620a8b8d072e 0x3b4643980cd10dd 0x1a5473383091d79 0x16dc6ff8b789ccf) (w 0x37fe26a816896f3 0x6a5d6cbad0d5d 0x26a400b8013001a 0x5c00681ac8037)) (q (w 0x4c006888c9da7 0x189a446c961002e 0xf276ac6950d4a 0x79410281150166) (w 0x15fc00783971bba 0x18b4574865916e2 0xaa42e18e490d2a 0x2dc201ec36d0386)))))) (q (q (q (q (q (w 0x18b433286050396 0x1a0c6f786950c4e 0x56c05880708167 0x8b431586b1049e) (w 0xeac0e58d530c0a 0x18aa038c0150732 0x1c41dd86031cb2 0x196433286630afa)) (q (w 0x1e0c33e887e80e3 0x3c00a80190163 0x1abc30184cb0776 0x17042db80710d5a) (w 0x1a0c1b58def0166 0x23c201ec03d06da 0x464421407197ce 0x7960b389e30167))) (q (q (w 0x341201ec38b0079 0x19e471742058b5a 0x5c75e87cd1576 0xd7c1b086831bde) (w 0xd7c1b08d8b007a 0x170c76a422d807a 0xf611682a9007a 0x260a116c6590d29)) (q (w 0x113a127c95d0802 0x4ac05946638b36 0x1e3433c8d8a8167 0x1e360098017001a) (w 0x3af42c687cd1576 0xf418683090c0a 0x37be2008ba09a0b 0xc346c5867d0f05)))) (q (q (q (w 0x362a717c03d0612 0xc241868ed58cfa 0x38bc00689a7007a 0x38be01e830d0612) (w 0x362c7178e150025 0x385601e8309061a 0x385400b8ed5134d 0x385601e8309061a)) (q (w 0x3854717c5b71a15 0xc241868ebd04a2 0xdb46304e15807a 0xf418683091c2a) (w 0x25f433c88e098c3 0x3b5603f89689c2b 0x1c433c867d137d 0x26fe151862680e3))) (q (q (w 0x3b5e07c80eb1039 0xf4356868f137d 0xf66828c6106c2 0x2092347c67d12ed) (w 0x19f44c448258cfa 0x19d433c88ea937f 0x235c10688ec98c3 0x5c00688989a0b)) (q (w 0x19e44794ed98026 0x19cc4784edb93a2 0x20c276dcedb0cda 0x20e276ec1210256) (w 0x3b44704edf8236 0x237a770ced71026 0x278a771c8ed1c9e 0x3b62772c2571452))))) (q (q (q (q (w 0x2ab412b4ed9932e 0x5c0068782955b 0x1132773c9a70026 0x3b92774c2570ed2) (w 0x1ec4f14eeb80f6 0x3bbe1068eea9ddb 0x379a778c4870c59 0xfec3c54de78952)) (q (w 0x3bce254851b16b6 0x3bd660380891409 0x114277bca871799 0x4645ef4ef98112) (w 0x3bf615f8ccc9df7 0xe0271ec21d1c79 0xbdc1bf4eff8506 0x110e221860e9e03))) (q (q (w 0x7be2cb81ef0b69 0x5a2781c08914a1 0x1ec56e4f058112 0x1c9c3e14f078502) (w 0x1c9e16782bb0cae 0x25bc420854b0d5d 0x19fc4be47c39302 0x27644934f098cf2)) (q (w 0x7544dd49d996aa 0x2d5612c8a3711da 0x3c2e4e48a3d1249 0xb12786c5eb1cf5) (w 0xc9c5a98f0f8022 0x193453f86610d62 0x30ca193c58f1866 0x3c461ce839b075a)))) (q (q (q (w 0x3ae61a585311d71 0x1b7a789c72f0a19 0x1ec0b346df8de2 0x3c5e03d88649e2b) (w 0x310a78cc5330e9d 0x11bc67c4c43868a 0x14cc16982d688df 0x2d5c34e837f0a6e)) (q (w 0x14cc3a842d78bd6 0x106c2f34cf98a6e 0x3c6629b8f189e37 0x15da398c73104a9) (w 0x19547254f1d8f2e 0x77c60f46518ca2 0x307e6b587988cab 0x762725c1890ff1))) (q (q (w 0x3c7e12a82570042 0x14cc31984710e95 0x2d5c34e8b5d0a6e 0x1cfc3a18aa115da) (w 0x11c42b646338702 0x18ce2f586328e97 0x14dc29984691699 0x2d5c5ae874b0a52)) (q (w 0x1d145508aed14be 0x2d361c0873f0e86 0x3222790c13514b9 0x1c2478f4c89827a) (w 0x15e44bb4f1f8d7e 0x2cf2791c67d1e12 0x23457b4f25895e 0x32b62f48cac811b)))))))) (q (q (q (q (q (q (q (w 0x2102580cb010d39 0x14a429c896f11aa 0x14a42b54f278a46 0x1b0c3ac83c89e53) (w 0x3cb60c188649e57 0x342a797cbfb14b9 0x10545fd4f3183f2 0x33643438cdc9e67)) (q (w 0xc7464885d69e6b 0x191a648ca0b15ea 0x3cde4bc88e11e46 0x1a5279cc1270d6d) (w 0x76c7424f3b8b6e 0x1a3c79ec5791d0b 0x3cdc51a865d1122 0x3c244bc821b11c2))) (q (q (w 0x634420421b91c2 0x3c0418e881d0232 0x91471b4f378d96 0x16444bd8acf1cc2) (w 0x13fc18588909e7f 0xa6c14b8d47098a 0x3d064bd8f3f1e76 0x120c316859d08b5)) (q (w 0x3d16248862a9e87 0x297c3ec874b05ad 0x1eac3d48af513ea 0x3d0416bc5eb0ba6) (w 0x81c34b89330aca 0x97c79f4f418b9a 0x1eac4fa8f369e8f 0x25c47a385eb0ba6)))) (q (q (q (w 0x1e5451a86731e82 0x238432386490aea 0x219448d83390d2e 0x23fc10d85cd040e) (w 0xa5c4484f378c62 0x3cfe4bd8f3f0536 0xb8c2bb8c1f1479 0x2bd418c82b50ba6)) (q (w 0x1f8c3ec89f50d96 0x25dc79f85eb0d3a 0x193c51a867d0cba 0x238444789731e6e) (w 0x81c48d83390d2e 0x18c447f821b0b9a 0x3cba10dc8e11e12 0x148c793851d0276))) (q (q (w 0x178a60fc52912de 0x3cde2fc8f2f8816 0x229c79fce7f0775 0x19f479189771c0a) (w 0x25e4470893512ea 0x99c22c4f419c2a 0xa6c4484f47886a 0xa4c3fc4f498c0e)) (q (w 0x3d3634788e09e97 0x307c3bf84351711 0x14e442085b70d2e 0x307e22f856c9713) (w 0x14a7a7cbef1712 0x1d2c29b85330a52 0x25ec5ab8bb905ae 0x25cc49984471e9e))))) (q (q (q (q (w 0x15b2029c6310b9a 0xa7c3fc82d788d6 0x307e60f85b70c5a 0x307e60f8cd512f5) (w 0x15d42f58b190c8d 0x25647a7805312f6 0x2bd45508a5f183e 0x19cc39e873f0e8a)) (q (w 0x23844b8837f146a 0x3bdc52e4b198b9a 0x2c063278b009def 0x148c28e8bfb1ded) (w 0x2a845dc8b5707fe 0x2a1c39e873f15ea 0x12bc1bf8975126a 0x191c3248575094a))) (q (q (w 0x390c7a386249def 0x16dc27a84830776 0xbac4f74f4799f6 0x1bc4505831b1ea3) (w 0x3d4e19c8b050256 0x2c0419c8ef712de 0x25d47a3897b0bd6 0xce434b88e1126a)) (q (w 0x3b8277bca350b9a 0x1f4378816909f6 0xa7c51e87f90e7a 0x16dc27a8e4304e6) (w 0x5927a3c93512ea 0x147408b84fb1dc2 0x2ee45ab83ff0a46 0x1cfc3788af51542)))) (q (q (q (w 0x3d4c4b7837f0e7a 0x15d451a833911c2 0x25ec2f58b010c8e 0x28d477b89591e8e) (w 0x2c0643283391632 0x24d44ba8b2b1711 0x1dfc7a4862c9633 0x277c28f4b898b6e)) (q (w 0x346c31e8b8908be 0x197468e896f1632 0x3cec29185290cb6 0x24d44ba85b717de) (w 0x2447a58a548a3f 0x30444ac8a1b00e6 0x1a542d6859d09ee 0x2c6649a89750c8e))) (q (q (w 0x11bc2bb84051771 0x335c3cc876117b2 0x1d2c1448d6b0092 0xe044f7816902ca) (w 0x1bec57a8aed14be 0x1f643ef87e113ea 0x2c64327869d0fc6 0xb9c28f897b0bd6)) (q (w 0xce4447897312e2 0xbc42c886310b9a 0x207417982f505f2 0xbdc40e84fb05ee) (w 0x23847a68b011536 0x3c247a088651236 0x86e47f88e10436 0x1fe2237c2931c21)))))) (q (q (q (q (q (w 0x229c258451f830a 0xdd410d474b8c9a 0x1a842e7850c8437 0x2c0627a848c8fc3) (w 0x2c665508ac518c5 0x2e2608c81931081 0x301a631c18f0ff1 0xdb410d4e118f0a)) (q (w 0x3bde2418bba8437 0xc7453bca7702d5 0x3ca62398f289e83 0x190c5a881571429) (w 0x2c325a8c4150bce 0x3c417a82f3050e 0x1cf40b2837f0702 0x282c03b80750d92))) (q (q (w 0xce418d8ba50e6a 0x19f460f89769e8f 0x14c319897a983f 0x25645a889791e9e) (w 0x28d433e8977183e 0x25cc49989710ce6 0x2a8439e8af511c2 0xe043a28a5f0e7e)) (q (w 0x3cec158405384e6 0xb1c4bb81c1038a 0x28d433e82c513d6 0x15040c888d50a36) (w 0x81c4b7884100a6 0xc6408b812b0232 0xe0439e8a0b0636 0x86c15988e104e6)))) (q (q (q (w 0x23fc432891b0672 0xac607a86b680a7 0x146c4f582c71e75 0x23fc68785231e4e) (w 0xb1c7938dd08c67 0x297c79183c50ad6 0xe0464e874512f2 0x18cc4bd829308e6)) (q (w 0x25bc51a867d12ee 0x1fe47a381170256 0x24cc0c6818912e2 0xacc470888f12e6) (w 0xb1e47f83390436 0x1cc0e6820704e1 0x282c0b482ef0632 0x3c0439e86f10e52))) (q (q (w 0x238440e8ee105ee 0x1fe25a8c3390c67 0x33b44b881971e8e 0x46418d873514be) (w 0x14c5a882c71082 0x238444789731266 0x246c19c821b0566 0xdfa029c8ff10ca)) (q (w 0x27bc39e821b85ce 0xc6c39a8a0b0d92 0xb1e432896f0256 0xdd447080531e11) (w 0xc6c660873480a7 0xd0408c853916a3 0x4ac2948cee983f 0x14e1b680529983))))) (q (q (q (q (w 0x3c9e1b283671121 0x8b44bfc67312fd 0x260479382030402 0x3d266108a349e8f) (w 0x1abc7a5c6591469 0x25fe32c897e9e9b 0x28d27a7cf4d1301 0x1dec5de4f539ca2)) (q (w 0x3d5e79d8a349eab 0x1aba65dccbb153d 0x25bc2a58f4712fe 0xe0c39e86f113de) (w 0x238413982f71302 0x1cf43788bde9e8f 0x210419b811906f6 0xbdc43282731e8e))) (q (q (w 0x31ec77d437b91c2 0x3c0263dc33705ee 0x2f7c7a3c6f10e7a 0x17642e889789eb3) (w 0x17662f4857507fe 0x45c095851d12dd 0x282c175831a9eb7 0x17647ad81651ebb)) (q (w 0xdfc39e86f115ea 0x3d2c32386ab0662 0x3d7e432891b11c2 0x34747b0c5fd0f29) (w 0x2aec1168c210b7e 0x25d47af82f11536 0x3d7e0ae8f27126a 0x3d463c086fb1ea1)))) (q (q (q (w 0x142c24c8f4b0c91 0x4ac47082c71ea2 0xb1e48d886512de 0x3d8e324849917a1) (w 0x4ac7b186a31ea5 0x152c2aa896f12e2 0x23fc7af8f4d0a46 0x1a8e029898110ca)) (q (w 0x25fc32385d90d55 0x1bc457a81651eb6 0xcc47a645d98e7a 0x207477085d91e02) (w 0x14c432898111c2 0x2e644f745d991fe 0x15544b7897112ff 0x17647a9c5230a96))) (q (q (w 0x246c47f86a31dc2 0x1766029898110ca 0x1cf43788f5d178d 0x246c19b88e10702) (w 0x1a8e47f88410232 0x1e527aec52b119d 0x25627abcb371eae 0x3474608843513e6)) (q (w 0xa4c11687f90b5a 0xb7c7ab897b146a 0x17a412583690d46 0x24d44ba86470d56) (w 0x260448d8f4d12e2 0x1a947a446a380a6 0x14c4c08f4d0d46 0x1a8e43285d9154e))))))) (q (q (q (q (q (q (w 0xdfc27ec4fd1535 0x25c41638a9f19b6 0x246c19b893512ea 0x3d4418d42c78a46) (w 0x25bc46787810d96 0x192424c82c70a7e 0x46448d833711c2 0x1a8c7a5852310ca)) (q (w 0x176442080531302 0x31ec40e42c791fe 0x23fc2ec8841058e 0xb1e432891b11c2) (w 0x46418d45d99c2a 0x19142df8f608d47 0xc4406d822d1a3a 0x1abc1b28f27058a))) (q (q (w 0x385451a86591842 0x17644c0893512ea 0x92c5be49f380a6 0x28d432c8c210d5e) (w 0x17644c089f31c2a 0xb1c4be45d980a6 0x238447f82b30572 0x3b841bd8f088573)) (q (w 0x18cc470881d10ca 0x1f1c77d42c790ca 0xcc47a7437b8232 0xae42ec891b058e) (w 0x9c2163c8ff00a6 0xb1c78445d983be 0x4ac5a842c791c2 0x152c2aa896f12e2)))) (q (q (q (w 0x2c1a319c52310ca 0x10c35b47c78232 0x2f1c0b380f101ea 0x55411b86bf0232) (w 0xc6c39a86ed0d92 0xe041bf82f505e6 0x238444789731266 0x1f1c08c85231236)) (q (w 0x10e43286331082 0x13418f8a731859 0x3c407a86b70096 0x12e095816502ce) (w 0x12c35f828d1c95 0x2e6444789731266 0x25c466d84fd0706 0x152c653855512de))) (q (q (w 0xcd419b83331082 0x238449a89750086 0x10e29188651236 0x3d4c420833706f5) (w 0xb1c021881d1dc2 0x260447088ff0572 0x10e432891b00a6 0x10a025c4fb1535)) (q (w 0x14ac532404386ea 0x8de64b836880a7 0xc6a15cc6590d5d 0x1162163c37f05c6) (w 0x1f921bdc9e11be2 0xd8444844fd8df6 0x10e1b680428c67 0x1bb612a82e90631))))) (q (q (q (q (w 0x3cec6a284cd1781 0x25d44bd8acf1cc2 0x390a3e3c977126a 0x25d44bd8acf09ea) (w 0x344c5bc497d926a 0x39ea4f9c57913fa 0x32b434e4a9b8bd2 0x28045058aa10dda)) (q (w 0x349419c873d0e7e 0x1f1a553cf090d1e 0x2a9c13982830d22 0x164479183c50c9e) (w 0x23044c08f090d1e 0x282c376469191c2 0xb943984aa79402 0x2a9c39e8a3d05c6))) (q (q (w 0x347418947318672 0x38dc316843b038a 0x25ec5678e611c6a 0x1cc413982830f8e) (w 0x16443488979041a 0x24d44ba8a350d1e 0x10c46088e111fe 0x147a347c91b1302)) (q (w 0x16b4685451f8502 0x2ba421f83ba8d23 0x1ec6314b078c56 0x290c0c5881c96a3) (w 0x8344bc4b798d92 0xc64175816896fb 0x1c6c38f8a750d92 0xa1463188409783)))) (q (q (q (w 0x16947a08acf0232 0x95c12d81cd05da 0x19f44bb8f231782 0x442588dd098c7) (w 0x11ec205821f1aa6 0x25643fc8d190776 0x318c039808900f6 0x25d479183c50cb6)) (q (w 0x10c46088ff126a 0x238433e89770d1e 0x207418787c6843f 0x1b242bb8a431e1a) (w 0x1ccc39a8799167e 0xba47a083191a66 0x96c13981d305da 0x223c4998bc104ae))) (q (q (w 0x1f1e33e86311302 0x2f064bd8acf1de1 0x10163cb875f0809 0x2d5c2bb84290a52) (w 0x2cfc3ec8f0d0baa 0xadc18c87331416 0x2f042f5827904fe 0x223c4b9893304e6)) (q (w 0x10142bb442992b2 0x39ec2ea842f0a52 0x1f642f6823f0d42 0xb242388cd6847f) (w 0x22442f58b5d0c2e 0xab415382a112f6 0x185a150c88f12e6 0x2f042f58f0d1c82)))))) (q (q (q (q (q (w 0x1ccc59f823f0542 0x95437681cd039e 0x25dc4ac86310d06 0x8fe55387b50cfa) (w 0x1e642bb8df907e1 0x45c0958d3312de 0x1c6c53a8b45063a 0x25643fc8429047e)) (q (w 0x204042808900f6 0x87c4bc87c700e6 0x24d444789751266 0x23fc4c080431182) (w 0x238433e86310d1e 0x8fe5bc871e843f 0xc7a150c1231e71 0x73c35f82a114ee))) (q (q (w 0xa9e0e982ed05d2 0x24cc153823f04b5 0x2384460888f12e6 0xd04420833d067e) (w 0x87c1a0884116a2 0x23fc4c080431182 0x381479f421f8d1e 0x3c8c4bb83c50cb6)) (q (w 0x81c10689790cfa 0x23fc49a8975043e 0x25c402188c111c2 0x21944708a351e12) (w 0x8fe07882b0843f 0x96c13981d512f9 0x75612b828504ae 0x21040ea83411bbd)))) (q (q (q (w 0x66c3fc819300f6 0x7564328b8911c2 0x25d47918e0516ed 0x8344bc88e1126a) (w 0x230451a81d5040e 0x10c347821f1302 0x756347836f11fe 0x25ea10fc5290d3d)) (q (w 0x17a413982831cc2 0x25e410685d304aa 0xdf2153c5750af2 0xeea158caa70e7a) (w 0x398457484c50c06 0xac4139828312f6 0x19247918979041a 0x25d415982e31576))) (q (q (w 0x1792158c659126a 0x346a202c8e11e46 0xa0456787f91782 0x95415382730506) (w 0xc64399871d167e 0xac42028979041a 0xa9e4bb88e1126a 0xb944bc820d1495)) (q (w 0x23fc15382b1080a 0x75402188c111c2 0x28d44708f0912ee 0x39ea158c91b1c2e) (w 0x15e44bc84299986 0x155c2a58c550aea 0x394415c85e90a46 0x3c244bb89710cb2))))) (q (q (q (q (w 0xcdc42083310cfa 0x23fc48d82b1146a 0x75402188c111c2 0x58c1b788648563) (w 0x18ce1af86328d1f 0xd8431985bf1ccd 0x148c2f484288ddb 0x15d437686af1ca2)) (q (w 0x25e432c89771576 0x39ec2f48e508853 0x1bb632c85750dda 0xec41da88a3191d) (w 0x1e5e54f86ae8ebf 0xb14116835f0b7a 0x1d7c06d8c5513d6 0x1ccc59f86ed0c8a))) (q (q (w 0x24d44ba82b30632 0x25e41068659007a 0x230447f81d51cae 0x25dc72b84290086) (w 0x7544b882b11c2e 0x28d447f80431182 0x1b0206dc8e11e12 0x3cb4040c0850102)) (q (w 0xa1413f87f9036e 0x24cc12d825504f2 0xf44bd888f12e6 0x19140e28c8c84f3) (w 0x1aba13fc60b1576 0x1bb413f475f8cbe 0x394415c8979087e 0x230447f8e570cb2)))) (q (q (q (w 0xf406d83310086 0x25dc51a82b103aa 0x654770427f9c2e 0xa143fc818310ca) (w 0x16d2347c68f04ae 0x8ec30c861707d2 0xacc21446ed846a 0x2e413c47c79e12)) (q (w 0x10a417782c505a2 0x10fc30581c50e56 0xc7c3478e510572 0x83436589710f8e) (w 0x1eac390840512f2 0x25ec4708f0904fe 0x28d40ea8e17007a 0x230415880db0662))) (q (q (w 0x1b0213cc8ff0086 0x1ce41a8811f023a 0x21921a8c1b70e02 0x21043e1812b02f2) (w 0x74c0e783510676 0x8bc3e3831f04f2 0x1eac106860b0d96 0xae413f8979087e)) (q (w 0x3c2420286591ca2 0x24cc70b8a35007a 0x238447f888f12e6 0x75434b80431182) (w 0xcc4158837912e2 0x17dc31540db81b6 0x9fe770886484f3 0x18b2158c4cb160d)))))))))) (q (q (q (q (w 0x10d45bb433b8906 0x21042aa8c211eb6 0xd4649a89750232 0xcdc15c85551081) (w 0xba415344298662 0xa9e21488e10cfa 0x238417b804b1039 0x13ec40e404b9236)) (q (w 0xc6c505873d1e02 0x23841a88429054e 0x23fc78488651236 0x75402188c111c2) (w 0x2a9a153ca3501b6 0xdf439e840516fa 0x23fc214804b11c2 0x36c153851f03aa))) (q (q (w 0x10c460891b146a 0x2dda021c8e11e12 0x18cc4488e510c12 0x24d44ba8309061a) (w 0x191425782c48097 0x16fc3ca8abb18aa 0xae42fe835f0c66 0x13e427a85511892)) (q (w 0x1964025822d16ee 0x36c0ea893512ea 0x23847848043146a 0x12e51482568087) (w 0x36e294812b1631 0xfc20eac5291e69 0xa9e2f38b3300ba 0x36e0958a8d01b5)))) (q (w 0x30b21a8c7e10639 0x81434e437d8802 0x90412485e2840b 0x39e45a685d48853) (w 0x1cf457a820d0bd6 0x147e19c82830702 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,297137347494770285183347638311),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,1053941280395296874),(15,8296332496021207130562548075782162),(23,127008760782983),(26,15637995687),(30,139104932995265),(33,14362820694),(37,1292559484488859662),(41,29319808793399880902377501),(50,3166841946425577600608726120151796729356886022),(51,1121528814205788361),(56,1982694),(64,122406174417886809864421391),(70,1040445877024596103),(80,927837191354318991),(81,8707921672962785788108),(88,126453636219014),(89,981870484633411611),(102,1094503917570736158),(109,8458542304514273450104985848602655),(111,1099011914909573335),(185,1425454),(213,873790146729820294),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(219,14905419600110310195234),(220,873791246241448070),(221,873793445264703622),(222,873797843311214726),(229,107214464712872),(232,2089335797133173826439968242941962),(234,4612231007314721120316),(235,37783101309056312685494320),(236,10847144912192706764806),(240,95668787273862),(241,126455112851590),(242,10552519480646496935950),(247,1621361843598065703),(250,941305650514968598),(254,72846525446946367144100034),(258,114857140170669537115316284),(265,10994520702001000833034),(266,10994736874783114616842),(267,10994736881380184383498),(269,1441187618913443863),(271,14020088509750865256508),(272,1062978718233223343),(275,837765199746654346),(276,1053937981860438154),(277,1053944578930204810),(278,1139547611231748280),(283,5132046387855317505098096957554844),(287,117570471175457090184601610),(295,8265123242997524987979),(306,11879637135),(316,1139543212648169648),(319,963857191877132311),(336,117570471193471488694116358),(339,581900735574761486513669161099),(344,8892357585753039454384),(346,11585118260682304167978),(347,16616688732438838669006218255830958086),(348,1139547611231649980),(349,11289920813158069854226),(350,11289920815357093109778),(354,102266662445202),(355,96725650417215588662698010),(363,193520556695569),(368,1121523863249158325),(381,9150449786876590481433),(386,4464548965583463874585),(403,2765625921717467369494812263307431251170148523),(413,1085495068646301872),(424,63145348290970494991996903881989120026),(445,72543814313632103021019278),(446,104576031414278396255363103),(466,19940793260979432362414474015183011874),(467,1139539913106628796),(479,16617114724944771795730637837180223498),(482,1121530463943221474),(484,12027736550504451858438),(487,1085481323139809415),(494,73450914556265487358607560),(495,1035941177416278150),(496,71032878391039350506381512),(503,15200585535083281694728),(504,68916852324294334302339214),(508,1117024664621293736),(514,9335174031210683482198),(515,12175328519691929477130),(526,1053962173398221003),(527,981897982156300426),(528,8634062630277010899082),(529,1053962173263995018),(532,129206173704365),(545,1135039063398908045),(567,13577312602188029632529),(578,1013423729169260689),(582,8892357587952331268290),(591,12470512451469814947858),(600,981902380739747986),(601,1089992620221554834),(602,1089990970819895442),(603,1089990970954113170),(612,1103511116020621519),(638,1950102071441309713),(651,1589832797848731696),(655,2535581007247792759327058047754287),(669,8412728729038447247554),(687,1135030266232520860),(688,3023201),(699,194621209362531),(701,508963939007463441),(702,16242229475),(703,16242262243),(720,124807925784691),(729,13577348635934797078569),(730,13282196222757367775272),(739,126456722808896),(740,74962293209726508034818248),(741,1117024664621220008),(748,8523188491806907154567),(752,8670987641972487217325),(754,1139547611231772898),(761,13429788191944845393964),(762,13429788193594314162220),(774,76171219020335037466517712),(775,1135039063399170220),(800,9298212923638247186507),(808,2535600817310809674953263623241762),(810,1040455772629491847),(811,13724918087124272185396),(817,12322888955985366671374),(819,9335169527061703000269),(820,138554908754100),(821,1135043461982617780),(832,14352107383980324208694),(840,1040455770414841961),(849,11584825526706189361181),(858,76473561164692741804105885),(859,14351864145614343323654),(860,8486466158039661658246),(861,14499438098204019736582),(862,14647012050793696149510),(863,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,3023169),(868,3514655),(869,3547451),(870,309519165923766794971811274812),(872,3219725),(873,3318029),(875,3481873),(876,3514641),(877,3547409),(879,2351385),(880,3449113),(881,3514649),(882,3547417),(885,3416349),(886,911232676665532739478851264552),(887,3547421),(888,3383583),(892,1008924520473960505),(893,3547423),(894,14499591230488700059682),(895,14647165183078376472610),(896,14794739135668052885538),(897,14757935753601934344246),(898,14462787848422581518390),(899,16309330098),(900,3186983),(903,3350823),(906,3350827),(907,15053083658781287170102),(908,1445681871819456550),(910,3481903),(912,3547439),(913,3186995),(915,36272091640008663909163026),(916,3383607),(919,1562782060006162458),(920,37781330205429361757511722),(923,309519165923766777377276010522),(925,15828256725347812728861),(931,4169432579004432842800),(932,3187043),(933,8966135553199758000274),(934,3187015),(935,14942313105852063088706),(936,15052993570294320398402),(937,3219811),(939,3318087),(941,3252579),(942,3187019),(943,1139544311153205436),(945,1661872248267030542),(947,3481935),(948,2744623),(951,282280555275775397087943393298),(954,2892119),(956,190769629986872),(957,2842911),(959,1121528814205984976),(961,1035908187906162790),(965,125359158288584),(966,1089996466230231208),(968,1080944184179867760),(969,1116972981198831736),(970,15705358563),(971,76473561128674390548431036),(973,1080977166776803382),(976,5132063721132041249219137427275970),(977,2974017),(978,2973999),(979,2974043),(984,13466573562360965169186),(985,596757225119548087985425981574),(987,24763965520),(988,950357939344203914),(992,9150666051479402201286),(994,131956832125040),(996,11585118278274758623261),(997,37783211994004011390222362),(998,1026919683100868776),(999,3449209),(1000,1441187618846343197),(1002,1085489020191482032),(1003,109411771653769707727052827),(1005,25569271900),(1006,4169450593402942357552),(1008,7708172341677700124820318760296474),(1010,1288072926217846801),(1014,1139543211507310793),(1032,8412701700842472407194),(1042,126454038192152),(1050,27808651491856697866313753),(1066,190767348006926),(1067,2842927),(1084,9335151509363786129602),(1085,1441187618577842201),(1087,80273610948662),(1090,864790096045736000),(1092,69521315265630145689002178),(1094,927840490828922958),(1096,963869287847886934),(1098,981864992377716826),(1100,1008886590141939808),(1101,64080595611984007657504902),(1103,626472622171585122908373622984),(1105,133605831188693),(1107,133605831123122),(1109,2951834876848101343246),(1111,2914918868503522131982),(1113,1134987379708313724),(1115,2951834874649078087697),(1116,111225787599529900205940815),(1118,1139544311153000629),(1119,596757225045801650684908077250),(1122,9335174030110165172429),(1123,114363102478351),(1124,508966138030718993),(1125,508963939007725616),(1126,1040445326933483655),(1127,12765561280206010277917),(1130,1094495670428213395),(1183,614091710584585833374241325254),(1215,3579082731497109839894),(1247,126458467663927),(1248,16644882646),(1259,8264925050529462878257),(1260,8855301942176215605295),(1261,12322934001327489499206),(1262,136355549855856),(1263,125358554357963),(1264,113813011112078),(1265,1288079525166702606),(1266,2031846),(1267,11142049619144025038865),(1268,2629919),(1270,157784281153584),(1271,1288079525166702614),(1272,1058459725644046478),(1273,41377150591097325787829372972053315758),(1274,3547457),(1275,9335174030106943537182),(1276,157784281120816),(1277,8264979067335235330075),(1278,1094503917638443206),(1279,1026938926232256665),(1280,3383599),(1281,2892063),(1282,194065882857486),(1283,436893146400604174),(1284,19261038672),(1285,3383611),(1286,1589803657770385434),(1287,8855148803293056737310),(1288,436893146400636950),(1289,126458870571104),(1290,1058466873409683663),(1291,4612122917623384465456),(1292,1094495670428688586),(1293,8412670174545300701326),(1294,202864257859632),(1295,8412670175645416308881),(1296,68916594069877852527411339),(1297,309519165923712734181814820878),(1298,1441214007528063023),(1299,8855419025868775497821),(1300,2482463),(1301,136354878406714),(1302,136354475982944),(1303,193521630584849),(1304,16644694215),(1305,2031703),(1306,2031830),(1307,11142315338119512449038),(1308,8965991420966902775942),(1309,282280554095039643588122443794),(1310,11806479192865622130736),(1311,70730683825120790760251596),(1312,166578092195854),(1313,1288059732078305294),(1314,1080959577744744497),(1315,139104596893867),(1316,2629947),(1318,1139543212648366288),(1319,2398328957552807952398),(1320,1771099121151404851214),(1321,1139547611231568050),(1322,2398346971950243561486),(1323,1715933586945441871),(1324,4612172460518827057181),(1325,12952387614),(1326,963850593868234838),(1327,3514721),(1328,2892097),(1329,176478126571600),(1330,29319845686888028321480733),(1331,24181431293134594952708110),(1332,157786428899408),(1333,3121473),(1334,436899745752383536),(1335,3383643),(1336,2892123),(1337,2842939),(1338,3416379),(1340,3121499),(1341,68917073748282960456048834),(1342,1040449725382910154),(1343,9335079445721964413122),(1344,990912328437964954),(1345,1139531116141191322),(1346,1139536612692541596),(1347,8412728724089973891266),(1348,878304192523108507),(1349,14765744323),(1351,16980418780),(1352,16644685902),(1353,12885614656),(1354,14362869824),(1355,8043492043707663343646),(1356,14362591262),(1357,13356510121307851415599),(1358,16913186940),(1359,9335079443522806939842),(1360,3416445),(1361,14315123807345938333762),(1362,16980418748),(1364,1843353),(1365,16644292638),(1366,1589797059895312398),(1367,14430003350),(1368,436893149622222862),(1369,16644571200),(1370,136354475016247),(1371,16644833376),(1372,15033172055),(1373,1139547611231699122),(1374,1094504467595583658),(1375,2398346971951317434382),(1376,3383631),(1377,2892111),(1378,3416411),(1379,968388282987126926),(1380,9298028305192797995054),(1381,2744607),(1382,436893148682584112),(1383,9187528005075795230806),(1384,1139543210634641553),(1385,1085494517078286505),(1386,62871780463815627174445190),(1387,1035945575462789254),(1388,990912328639307915),(1389,1134992872366907451),(1390,2398328957551734079502),(1391,563003284097794077),(1392,16309330130),(1393,132505111175335),(1394,74962293209726508034556072),(1395,16711983288),(1396,16174882992),(1397,8855446075509857976462),(1398,3481969),(1399,1135030266030686301),(1400,129206173802669),(1401,132506788806686),(1402,3383659),(1403,1040445877024571527),(1404,94905289007684416478355482),(1405,1441187618644942865),(1406,34156139382775536758947882),(1407,32644945174220211336216632),(1408,9187564041576979767490),(1409,1135037413930442924),(1410,226503757889592),(1412,2398346977999235465242),(1413,2028448957264014187361744988487686),(1414,2028404384168011861222355525255174),(1415,2170465435547780508135207559380998),(1416,12765628834750780792858),(1417,11142315338119445266446),(1418,2398346971951317467150),(1419,936862532081139847),(1420,1032515441575152628765896966170),(1421,14698438810),(1422,175934544551992),(1423,1116976274834137143),(1424,2398346977998698528794),(1425,9150422825756194070571),(1426,837705268711596057),(1427,990912328639144095),(1428,1008893738242277440),(1429,8892357580805304344770),(1430,14020088509751603503133),(1431,1711498158918238268),(1432,1058466322848465038),(1433,129207784038539),(1434,1139543212648317098),(1435,1139544862318485724),(1436,1116999922856960055),(1437,76472970792326687528386754),(1438,990912328639144083),(1439,3481963),(1440,139104060407989),(1441,13355929156954310008879),(1442,3416427),(1443,1121528813870399654),(1444,139102985756733),(1445,1085497268072218825),(1447,117661570228358),(1449,851278747542053002),(1450,91282533492991351870316558),(1451,14020088508102268911676),(1452,1026936727209050306),(1453,1094495120404332698),(1454,13577366650333239574576),(1455,1040449725315760270),(1456,1085491219147604166),(1457,7084252354570109820987),(1458,118211594215559),(1459,8412710711340798935190),(1460,125359158337730),(1461,936862535503962271),(1462,1085485721589465289),(1463,8855301946026721869968),(1464,1139536064077643964),(1465,1026944424528675010),(1466,968389382498336903),(1467,1121521666641985730),(1469,1026942225236975816),(1471,136905573728361),(1472,139104060407869),(1473,16980476117),(1474,8634058125577939419334),(1475,1139539913039519898),(1477,1094498968963555482),(1478,1058466322915647686),(1479,118211594494102),(1480,648548036309671951),(1481,783705503623798799),(1482,8154384215269987958920),(1483,563003284097728541),(1484,19261038684),(1485,436899743470403606),(1486,120410617782426),(1487,26296350451642499535708185),(1488,3394610777814538117142),(1489,2213875024314985824270),(1490,37781330205426611837419534),(1491,127007620407462),(1492,1099011915513651410),(1493,1292566082363932698),(1494,139104597278893),(1495,8634067138824709456076),(1496,1441220604597829661),(1497,1085497268072095913),(1498,3579082725451138416654),(1499,4169401060405050687502),(1500,13356005721448725102666),(1501,1121528813870252208),(1502,104576031414278396255133725),(1503,32342381650910976496230442),(1504,616558824733213519332892262486),(1505,436893146400636942),(1506,436892596644823057),(1507,1288061931101593622),(1508,1040449725517127830),(1509,12765709902292852490266),(1510,114363102093451),(1511,23287570524),(1512,436899747497394202),(1513,1139539913509396685),(1514,436893149622255686),(1515,1058460275534569670),(1516,13577312604388730871887),(1517,76473745663674071132070082),(1518,1441220604597829685),(1519,1288059732078313497),(1520,27918082140),(1521,1053962174002225353),(1522,1116928445541433369),(1523,15435980854),(1524,1121529911972421813),(1525,23624130657),(1526,71032804604059206437519502),(1527,616566985867709923647262564412),(1528,130306826453197),(1529,73450914385104509913620614),(1530,1441187618846277661),(1531,194065882890262),(1532,37782510941179012280967216),(1533,114363102478471),(1534,968389382498762887),(1535,1292583126337929242),(1536,1085491219147604103),(1537,1094503917571096746),(1538,9335151511563212128460),(1539,1585329197751697487),(1540,194065882890254),(1541,13577312604388260962352),(1542,190771777732688),(1543,76473561110659443088392348),(1544,508966138500882511),(1545,1044962121035858055),(1546,626471413208890032881827225804),(1547,579421832554398342737652990090),(1548,27649646684),(1549,436899747497394250),(1550,70126220951341723301773506),(1551,4612122900030191558685),(1552,1139547611231781084),(1553,129758143275051),(1554,11584965138294637936671),(1555,1139544312226996437),(1556,71032878368518053767520450),(1557,1058469622188753101),(1558,12765561280205473407007),(1559,1058466873409683661),(1560,2434178864865468816020628893401122),(1561,9298276039463033012434),(1562,104576695564619044209549341),(1563,3579082724901046706193),(1564,1058472916629209118),(1565,1058466323049701515),(1566,193528878342224),(1567,594278926414552331282430550159),(1568,601710194387062244390360170690),(1569,123617277192009961460531234),(1570,1139544312227045589),(1571,626472924476854024459007885506),(1572,76473561164708137047490754),(1573,4612172457219889520669),(1574,15680295474736128606282),(1575,1914091971287842864),(1576,1630427866926506058),(1577,1058460275534053515),(1578,9003105606939157643476),(1579,133597307232307),(1580,1053937981860438159),(1581,8412683685340961161351),(1582,1121529913046376658),(1583,175933739245628),(1584,1884275),(1586,134156726722611),(1587,127006881423399),(1588,127000640020519),(1589,2951834876848101343249),(1590,4169319985712931749905),(1591,623997044324487282064988283088),(1592,1139540462862344379),(1593,5132046386646391757549858316468368),(1594,238048629981240),(1595,15435751478),(1596,9150593983438124212381),(1598,2398346976348290105366),(1599,1139544860908806301),(1600,9298240006267967611082),(1601,76171292834334579537576138),(1602,76171182131347190535807180),(1603,873790146729861258),(1604,8670960626971927077021),(1605,13577366650333239771216),(1606,116010960453811),(1607,5132066196407620016681475903127746),(1608,1022604971449958754996294475818),(1609,626472924476876542457144828104),(1610,12765709898993713274909),(1611,1139543212648267957),(1612,118211594018951),(1613,1062978719844114637),(1614,37783101309046965024546833),(1615,1630433372470599754),(1616,21542740048),(1617,827042477460455760500823244872),(1618,16617053865335653605904364094353457167),(1619,9335079443521531822237),(1620,1121529913046393045),(1621,2744641),(1623,1878069771875745884),(1624,1085494518957547718),(1625,1085494518957662409),(1626,9187573052624927908041),(1627,8966203116541158547657),(1628,132506990485703),(1629,626470506366924345523415040176),(1630,1085495067505336465),(1631,623996742166823858302160109778),(1632,37782510941179011878084630),(1633,24361312348),(1634,711652314142883979),(1635,1094504467595583690),(1636,1139544311555875029),(1637,1044962121573015718),(1638,1139544311555596466),(1639,1085496717980950733),(1640,1040449725315375251),(1641,827043686533867342118183862342),(1642,193521630584911),(1643,2434149150677748454006948261855266),(1644,563013731606036540),(1645,21542740060),(1646,436899745752383544),(1647,113808983597131),(1648,851282595832750218),(1649,127008761258150),(1650,1139539913039519931),(1651,238054401105946),(1652,698111273925337110),(1653,3579082717203458818077),(1654,193522435891229),(1655,3579082725447916797974),(1656,139104396075209),(1657,8929215044004330766538),(1658,777500098112323837167787278395),(1659,1058432781501906974),(1660,123315045737123898500644930),(1661,76171219020334487710736585),(1662,120960977158219),(1663,1094495119531794579),(1664,175934276116540),(1665,8412710713539151020189),(1666,1053944571010342955),(1667,2150183021712667094620374800023562),(1668,1589839395187032124),(1669,1044962122310992040),(1670,1139544862318362829),(1671,616566985867709923647262564411),(1672,8523422700980246069390),(1673,1085496717980852429),(1674,75264524651118265860980930),(1675,1121521665970897090),(1676,1121523315976560841),(1677,8560329705974331457730),(1678,1121521665232617625),(1679,75264524660127665212891330),(1680,1441220604597854264),(1681,968389380283891879),(1682,1441220604597854256),(1683,1139547609687875765),(1684,127006881423459),(1685,1139540462862180509),(1686,1139539913106366621),(1687,7084346957107501006992),(1688,118211594469399),(1690,14020966716625669070901),(1691,97318457368710),(1692,1873559573903409231),(1693,1562811199614845007),(1694,950312853863882826),(1695,73753441131979050773602378),(1696,73450582456301171074187318),(1697,1562817794536857656),(1699,1135039612953878729),(1700,1044962122311327951),(1701,1035945575999725770),(1702,129207314849999),(1703,8929215044004330725581),(1704,71032804572534009650282690),(1705,8670987639222433071242),(1706,1139544861915447469),(1707,117269494144196338226946082),(1708,8744783628215627874498),(1709,4611978784841981575194),(1710,68916852301775236653883546),(1711,936862535503929483),(1712,1058470171206344843),(1713,1040445877025063113),(1714,95668787273871),(1715,122407096840658888262115334),(1716,8265136760399987286172),(1717,123616834470152191827386402),(1718,157240564899854),(1719,1288077325875011598),(1720,282280554205729115229634494482),(1721,9298244509318241714379),(1722,9187564043225576104141),(1723,5111783787106199801156788100366530),(1724,9335137998015148163266),(1725,10603913246),(1726,571993285550277613113884500042),(1727,103916332540050),(1728,8412728729037172129949),(1729,3579078213603831447581),(1730,1441187618846318617),(1731,122105197422654854925770786),(1732,175934544551984),(1733,98967590600758),(1734,436899197137166362),(1735,123705594658846),(1736,16309305557),(1737,309514329630138468605683425297),(1738,133606435250389),(1739,932356186829086859),(1740,119861130453138),(1741,1139544860908757171),(1742,123705594740790),(1743,120960977551507),(1744,1044962122311000233),(1745,936862535235526815),(1746,70730204160228680669446282),(1747,508960089509019662),(1748,139102986313901),(1749,9298086833846011830353),(1750,932325396946477110),(1751,8634058125027780444298),(1752,601709892008019873495411949762),(1753,1121529913046163637),(1754,5866708692315268587574),(1755,1288079523287638030),(1756,69823878752919380542677186),(1757,626467483757186866425871523994),(1758,1414234190802927642),(1759,968388282986668167),(1760,76472970792326687394119834),(1761,1360178899908419598),(1762,1085481323207401670),(1763,38219199569457789008807764962986541190),(1764,1135037413930401963),(1765,8265082710607321956496),(1766,69823878784448976383066262),(1767,873796744135131270),(1768,1094498968359354514),(1769,73450730012249808406995078),(1770,1094498968963571890),(1771,1094498968963571893),(1772,16616688737389691836617105506075492358),(1773,8966135553749580988562),(1774,1040455772025503878),(1776,968391031765778567),(1777,8523413693780588871814),(1778,127007083511974),(1779,8966144560948835467414),(1780,1040455773166624934),(1781,8523413693780991524998),(1782,6862837375892594237487),(1783,32342160285471893740576790),(1785,125908511481958),(1786,11806425149669825175577),(1787,1026938926702125198),(1789,1044962121573064870),(1790,1139531115805270173),(1791,1288077326948753422),(1792,127007486189734),(1793,626467483757213892971438072002),(1794,129207784546474),(1795,927828394320977935),(1796,15436611648),(1797,4169319983513908494353),(1798,15436726350),(1799,15436873824),(1800,1855545175393927247),(1801,16108011632),(1804,1753191),(1805,1884374),(1806,19647110851798349423779854),(1807,1085496717980573866),(1808,14631485530),(1809,1661890389269217327),(1810,15436333086),(1811,16913318012),(1812,12322934001327489499150),(1813,126457662333006),(1814,7600923336362504347663),(1815,9187564043226314031272),(1816,106113140523062),(1817,8707655880860848537617),(1818,9298280541963685331113),(1819,9298244509318241452204),(1820,1094503917571063974),(1821,1094503917638443174),(1822,1139539913509134509),(1823,1080977166776803345),(1825,72846340947976033335263408),(1826,8264979100320718872634),(1827,1860030631871332366),(1828,1139543212648366256),(1830,12322906976431257542726),(1831,12322906976431257542670),(1832,1139547611231781052),(1833,9335151511563211866284),(1834,8633787863964255625246),(1835,1139547611231772903),(1836,76473265980763713637466300),(1837,1058466873409249419),(1838,8265100726655300206736),(1839,76473745663678469782511810),(1840,1121528814205984944),(1841,7490215850328657715346),(1842,1139547610761617589),(1843,9187577554575019221164),(1844,10604142622),(1845,16241639454),(1846,72846193301957052991029393),(1847,129758144315435),(1848,990912328639144093),(1849,1139544860908757149),(1850,9187505489283326247058),(1851,1271288134118283426971757827006145081196797986),(1853,13355929156955920621615),(1854,8043492053604476100638),(1855,133606435250377),(1856,869293696008462390),(1857,1058460825156141226),(1858,1121523315976298665),(1859,8117274542246028476477),(1860,614090803705735664516096958635),(1861,65894353330339971014918343),(1862,927771213206642703),(1863,8412728729038447370434),(1864,123159665287320),(1865,1026938926231920775),(1866,9298276039463032750258),(1867,837756402579759239),(1868,596757225045819665082477830289),(1869,37782916841612276182507549),(1870,8671001163217602461900),(1871,16175112368),(1872,13023964328121953124412),(1873,13356005721448725102634),(1874,9150666051479267508390),(1875,8707921672960638042284),(1876,73450951463264431780536494),(1877,8265069165717538734161),(1878,9298240006267967209642),(1879,1116991675178483832),(1880,8671005660219421343883),(1881,12765628834200420999194),(1882,13355924648408021327914),(1883,711653963477475462),(1884,37783211917454912755327005),(1885,8412728729038178762909),(1886,124806650757288),(1887,564559297457987292910505246854),(1888,8929151952371149840465),(1889,9150566931049000927325),(1890,11695686131284848214050),(1891,37783101309056312685486140),(1892,1012654900665982928595003260938),(1893,990912328102273181),(1894,8634121186418619629703),(1895,5829819707764255350814),(1896,1040418382992457758),(1897,68915929865476964667949194),(1898,8929151935873978343439),(1899,963853886832238615),(1900,1008905284121591904),(1901,2031858),(1902,711654509138894875),(1903,6862891406993494630427),(1904,117657944973335),(1905,100953939941839588544659470),(1906,27505239328232134907518990),(1907,1035926881885814886),(1908,24181431311148993462222862),(1909,27505239328232134907518993),(1910,10551947470166701629457),(1911,32342123247851515010080785),(1912,1085495067438088337),(1913,8966167083895043580058),(1914,34155733486838173420216342),(1915,9187564043226247192752),(1916,12322780866295170981919),(1918,1139544311555645621),(1919,1441214007528095791),(1920,1441187618913443865),(1921,2914801762269296582678),(1922,1288072927291629590),(1923,2398328957001978265617),(1924,16242098231),(1925,792357796103220073476047437872),(1927,102266662445195),(1928,138555110088899),(1929,27808651491857247890653210),(1930,1288055334031802385),(1931,7895918079570966880271),(1932,122408351372412926619615298),(1933,1058470171944239243),(1934,222109000056931),(1935,411078048925814595148352666896638757109794),(1936,64684431138816591129526358),(1938,1094495670428459155),(1940,12987070839973862924305),(1941,2069018727022511956627962493747206),(1943,1062978718568915114),(1944,8560329705971848167591),(1945,1058466322915647623),(1946,4612231007314788229180),(1947,1085496716705767594),(1949,1121530463808970936),(1950,9187573052624927580329),(1951,73450914551760238329561282),(1953,72846304049984285953097870),(1954,1085497267669303441),(1955,1292568831210217497),(1962,86744375574962615928217629),(1964,2398346975798534291481),(1966,12765583798204147130397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575312,get4 s2575312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac31686071a29 0x182e2458e6c8c0f 0x83418c46338c0e 0xaac15288908d1f) (w 0xc640638d708e57 0xfec65340c7863a 0x113239cc22d0572 0x123c5a547c380fe)) (q (w 0x23060c488408f8f 0x18b23d8c7b10be9 0x394a247c5b9091e 0x2d142eb46658cca) (w 0x25be01282a091ff 0x2c624bbc08913c5 0x2f043fc497d8a62 0x10045a149eb8506))) (q (q (w 0x14a45cc8eec9497 0x2754294899094ef 0xd541ac8d8a951b 0xd662948b9886ab) (w 0x3bc2553c3bd0b51 0x28a412d4b078b76 0x27a40b34a2982d2 0x15a42698bf69633)) (q (w 0x37fc2274b4397a2 0x1e3c3c286fb1582 0x3b141a74b4d8ada 0x2d4603d8a54869f) (w 0x3982300c6010bc5 0x18025bcc24b048e 0xa045a84601843a 0x23ac2db88ee96a3)))) (q (q (q (w 0x1fdc234880296fb 0x46c5cd4b899c7e 0x318e2df85a89737 0x31da63dc0851acd) (w 0x11ac4ad4c778cfe 0x32b62b4856d0a52 0x1a5426583fb09fd 0x170c155862c9a2b)) (q (w 0x3a3442c4d33890e 0x2c7c5f288129a8b 0x2c7c17d881697cb 0x2a9e0e68aa685f7) (w 0x134477080ef1019 0x3b60768f0481df 0x3b4a4f9c5b713e5 0x31526efc1cb0026))) (q (q (w 0x17f47974df18cb2 0x17741cc8d509bf3 0x37fe1418a6c9aa3 0x385657d82e504b1) (w 0x1cf40b482e715f5 0x95c38f8a010d92 0xbfc1a381b69c2f 0xa0c51283810606)) (q (w 0xa9415587cc868f 0x2e6e2958b9a9c7f 0x2c52720cae11361 0x1bda725c28100fe) (w 0xa0c6054c4f989e 0x302c2b08c069817 0x301c2b08bd89cdb 0x11a428b8c068ac3))))) (q (q (q (q (w 0x39e62008bca8a2f 0x3a3640485290ff5 0x96273ece7d10ed 0x3b1639e8a0105da) (w 0x3b4e425811b1319 0x3bee6038a611449 0x3c363f7867d0ffd 0x3c8e4c8867311c5)) (q (w 0x3c9e4ea867311e9 0x14ac796cf551b6d 0x3ce6339884e9e5f 0x2d0a7a0c6fb1b6d) (w 0xd2c5f74f498256 0x23d42358d929e97 0xa040294d938fde 0x16b42bd405388d6))) (q (q (w 0x256c090883e9e9b 0x14ac338884e9e9f 0x3d4e2958f489ea3 0x1bc438e873d1c29) (w 0x36a70ac2810dee 0x24227aaca750672 0x94c18e4f578cfa 0x3d6e3a287350702)) (q (w 0x168a79ccf39106d 0x22ca7afc39d072e 0x4e479048b38a52 0x3d8616e87cc9e43) (w 0x3d227b1c12b11ad 0x2c8c4e34f658a52 0xb941738f029647 0x29d439e82c69ecf)))) (q (q (q (w 0x2c1a163c6f30de2 0x93c4cd4b078556 0x1af437381309ed3 0x19e467b40c98192) (w 0x23fc38d41318cfa 0x1af60e682550aea 0x1b9e4b285eb12cd 0x23fe18885bf0d29)) (q (w 0x4c00680170f21 0x2724294898a99ef 0x3db670283ba9ed7 0x35427b7cdcb0efd) (w 0x1a527b8c3bb0bfa 0x8346124f738cba 0x3dd6295883a984b 0x143a7bbc6030efd))) (q (q (w 0x377a7bcc1290806 0x59a101c2030482 0x3d043c04f7b8232 0x3df60448f2e9e83) (w 0x3dfe3e680170e95 0x3af27c0c2a31d79 0x3e0e2df836106be 0x3e161b0835f1d5d)) (q (w 0x3e1e0e2835f1ca5 0x21c27c4c1e11d49 0x1f343a54ecf9d9e 0x243410689c49f17) (w 0x30d67a08c349f1b 0x3d0647e808910b5 0x21626f6cded1219 0x81c6de41318262)))))) (q (q (q (q (q (w 0x3e3e2c68ea69b7b 0x235c7c8c6731221 0x3d2476f8b429f27 0x19cc4e64b439ea2) (w 0x20944094edf91de 0x22161b28884904b 0x3d4600b8ebd1f15 0x5c009800d1129)) (q (w 0x33de4d68cf69f17 0x3e564c8812b1221 0x1fca7c5c9871f15 0x1ec0b44f9782ee) (w 0x273c29c884a9f33 0x1fe478a88649f37 0x260433d89c29f3b 0x256c03f87fa9f3f))) (q (q (w 0x25b437386a09f43 0x59c3bd8b109f47 0x3e963e68aba8ef7 0x8b46c885c509fd) (w 0x3e9e2fb8ea68b8b 0x269a7d4c5291de9 0x32b43fd4fab8cde 0x25fe294897e995b)) (q (w 0x3eb6489812b1325 0x28127d7c4390ab5 0xed42804a0580e6 0x25a423588049f63) (w 0x3ed60448da69f67 0x3ede489820d1391 0x281a7dcc4350a39 0x168a503c08908d2)))) (q (q (q (w 0x19b44e64fbb8b16 0x14e475085689f7b 0x1e142358e469d43 0x3efe11285e69c8f) (w 0x4c0e5800d1d7d 0x35561b08d549d7f 0x3f0627083f30a01 0x2d7c50dc3991435)) (q (w 0x39144804fc387aa 0xaa42dd8e369c8b 0x10d45c24fc5837e 0xf5453e862b1f8f) (w 0x3f2e76e831a9f93 0x2d3a604cc09145d 0x11727e6c03309ba 0x46c4804a1b9436))) (q (q (w 0x7960b381e51072 0x9625a1cb431321 0x1ed43908ac10cc6 0xa142bd46638f7a) (w 0x3f3e0d685e68af7 0x212a520ca4104ad 0x26323f4c7e908e6 0x17ac52c4fd196ae)) (q (w 0x3f4e33789c294b3 0x3f564c4866f1321 0x12a40a08ae11bcd 0x201c03f896a9faf) (w 0x3b5676a88049fb3 0x2762126c24d0885 0x162c779444384a2 0x33ee1d98cfa93b3))))) (q (q (q (q (w 0x30a2444c3ab1111 0x101451a4c298756 0x2b9674f8ae4880b 0x335a60ac54d1829) (w 0x6a43284cd78b06 0x19462c287b08353 0x1bb23d8cb1b1ab9 0x69c15b41b38366)) (q (w 0x181e0e38606856f 0x1912319c1c70c65 0x197c60a4327864e 0x6a62c381a88ddb) (w 0x18ca158ce9f0561 0x11ac2264633854a 0x35761d88e5c982b 0x363272ec2451bbd))) (q (q (w 0x17ac4cd4d8d8242 0x3f6e1cd86449de7 0x8347c682851001 0x288e2368a229fbb) (w 0x26727efc5290ad1 0x275e0c1818713ae 0x3a327f0ca6f1929 0x98422c4e8d88e6)) (q (w 0x319446742618bc6 0x3f8e5058a6f0636 0x1a8a511c2851445 0x46470546a38682) (w 0x3f960cd88069c17 0x119e3ac84670791 0x7623acc8a31865 0x1bf451d870b0006)))) (q (q (q (w 0x161473d4003834e 0xb340f480030b02 0x309418e825b046a 0x1c74001c20d146e) (w 0x1bcc37b8a75168a 0x1f3432341a78256 0x35543568ebd0b1a 0xb36295899083d3)) (q (w 0x16066038a711621 0x2c42356c1210a56 0x69c4bb4a718242 0x6b47564fe78112) (w 0x3fae52f8cd49fd3 0x367a7f6c4cf0c91 0x11a47264fef882a 0x1ace2f486b29fe3))) (q (q (w 0x289238cc7190701 0x22c6294ff393ea 0x1e3c3448ff298a7 0x1a26141856d1196) (w 0x192278dc2231e35 0x3dd448e4ff38946 0x3fd62a5851a9eeb 0x16562ca859714cd)) (q (w 0x3bfa533c189100d 0x1846af4ff793ea 0x227e44f83ba9abf 0x14a47fcc3391e69) (w 0x6bc59a8e949ff7 0x3ff60d881ad037a 0xebc1db84350b91 0x3e9a2e4cb8508aa))))))) (q (q (q (q (q (q (w 0x32ea7d3cb350486 0xb746cd46a98d52 0x248c7fc89c29977 0x11526cdca2b0cde) (w 0x2a2c7e74fff9656 0x400616f83689f9f 0x400e06b80d90c99 0x156a802c48718a5)) (q (w 0xacc34750079146 0x402e2048b76a013 0x2c6f084b516e9 0xebc2fe8c489bc3) (w 0x16240e38f8ea01b 0x3fce32f8ff29f1f 0x1462807c05b08b5 0xe6422a50118822))) (q (q (w 0x16343125013872e 0x51c28e50158b16 0x3eec3e044118822 0x3eee1cc900a8f83) (w 0x2eba255c4ab1679 0xa0c30b4b3da022 0xe642048b72a017 0x405e1498746a023)) (q (w 0x9fa80cc20d0bad 0x1bb454340ef81de 0x2f2213fc48308ee 0x17ac657501b81ca) (w 0x29f42198a3e995f 0x288e03f8a22a03b 0x407e08e811f0d6d 0x40861da84a5175d)))) (q (q (q (w 0x3a920ddc1bb1fd1 0x6ea7f4c1ab0372 0xd2c5ab41bb8362 0x70c1898ae6a047) (w 0x2be446b50258392 0x23ba57cc8ed106e 0x409e46f87ef08de 0x2602814c5b71a35)) (q (w 0x21044bc897b2046 0x16940fc8e34a057 0x1172816ce2f0b6e 0xa4c3f8502f8846) (w 0x1fbc64e88d6a063 0xe6c00c8dd0a067 0x17dc0515035873a 0x40e621d85dca06f))) (q (q (w 0x23ba17dc2fb11b1 0x23d447688370e6e 0x25b458889928e6f 0x10cc20e503b9392) (w 0x40f67ab88d6883b 0x1c027e8cfd11315 0x8c42c3877103e2 0x12ec24f8d251a6a)) (q (w 0x86a3b8c37f0d3e 0x17ac74d421b93ea 0x24744928919125a 0x271a74dc9271076) (w 0x4ac285503f8ce6 0x18342e08a2aa083 0x36042a7848d19f6 0x1d8c5ae4a2b920e))))) (q (q (q (q (w 0x26fe4df88e28ec7 0x23b27d7cd5d1f5d 0x20d4434503fa07e 0x23944cd8821049e) (w 0x23b433e89ba906b 0x30b453c8b569377 0x266c12788690672 0x410e48f899d1306)) (q (w 0x34262f583391a11 0x19cc4848c6f1221 0x2c42822c9070cfa 0xd04789504794de) (w 0x1e02824c4010242 0x30b409587fd09fa 0x246227ec869031e 0x13cc417504b942e))) (q (q (w 0xc0c18089d5209b 0x40ec18b85d50ca2 0x27d45378af50706 0x1e3c3c283350666) (w 0x22c44e4856914da 0xce43ed8fa28607 0x11a40eb43179232 0x30c20ebca17124e)) (q (w 0x22944d584bb0bda 0x2d5c10f86a103e2 0x12ee19c8d351a42 0x249c5ab85eb0fad) (w 0x100428481d70976 0x29bc3c789f51622 0x1e1c550878515ea 0xce47e841d78ad2)))) (q (q (q (w 0x5dc40044bb923a 0x263452b84ba8bdb 0x24941be885c8977 0x27d45378d25123a) (w 0xdf62b4878f0f0a 0x75c6168ffb10b9 0x15a43c28a6f0802 0xc7406287708fb7)) (q (w 0x4ac4f790410672 0x1f6c43788a1124a 0x1bec3658a6f1542 0x1e3c3c2878713ea) (w 0x237a3b8c4bb0ad2 0x1f5c58847db81d6 0x1f5e57a8a6f0802 0x1fec471807d1485))) (q (q (w 0x22863c786fb031e 0x21fa618cac30ad1 0x8348244fd18ce6 0x3a762c48e9c9ff7) (w 0x41261d783b10ab5 0x1a3c2eb8c570a11 0x29bc5058401041a 0x285c4cd4c5795ea)) (q (w 0xce4692873d18ae 0x1fc723856aa09f 0x1f0c4044e4788d6 0x25aa3e1c96d1b56) (w 0x201a828c95d1e6a 0x3d5479a86f30fca 0x4ac19c9051156e 0x414e5558ab31e46)))))) (q (q (q (q (q (w 0x29bc7aa8f691859 0x349439e873f15e6 0x18ac13989bf1c12 0x1e54451855b087e) (w 0x4054306905318de 0x4142579cfaf0a46 0x10fc8034f698672 0x34827d7cc410af2)) (q (w 0x1f92524c31b1492 0x1f52803c46b14d2 0x3fe44c847d58872 0x1d627fcc983123a) (w 0x63c3f750518aea 0x415633e8ee6a0a7 0x279282bc36d02e5 0x10a43ea50599f5e))) (q (q (w 0x19f43f7505b8866 0x417e7d78e26a0bb 0xb127e9cfaf1fa5 0x401c3ff5061895a) (w 0x315c3ec5063831e 0x1f5c708506596ae 0x249c492891f0bd6 0x34a23ebc3391232)) (q (w 0x39342e888b9077a 0x1f7c5608af515da 0x2d5c2f584690fb2 0x29e458847df8802) (w 0x295c34f4a7996ae 0x29d406d4a578c9e 0x25fa694c6f301b7 0xbac6124e4d81d6)))) (q (q (q (w 0x3bd60758ef4a0cf 0x417272ace5510e1 0x4ac7079063200e 0x3034616505d831e) (w 0x148c7b48918a0c7 0x1a1c4794f698ade 0x1f643988a3d043e 0xce462b820d0e7a)) (q (w 0x5cc55b8ab3207e 0xa7c1bb421f86ea 0x87c18a8af3147b 0x9cc7b48faf0a46) (w 0x15bc2ad84390562 0x1dc4821421f8996 0x3da410f81750ee3 0x157c318852309a2))) (q (q (w 0x412426585011f5e 0x2f3c616421f8ade 0x2f3e7aa8be095e7 0x2f8649589a110ea) (w 0x15bc291821f1ff1 0xc5e18b895c843f 0x266a779cef31339 0x75a7aac99d20ca)) (q (w 0xa0c5fc41d78c62 0x75c4e28469124a 0x260a0ebc7d71eaa 0xdd40b944bb8976) (w 0x1dc425d81d70faf 0x87c3418c6f062e 0x18c429184d11f5e 0x132c2ad8439076e))))) (q (q (q (q (w 0x2f3c43141d78ade 0xc5e11385e2843f 0x366a25dc4cb18f1 0x12ec5f08a13062a) (w 0x41242af8fd50a46 0x402225dc1d70ade 0x1e3c0b986470d96 0x33642b483750c9e)) (q (w 0x24644b28a138672 0x29cc3474bcf92ba 0x191c24c82b30a12 0x1f6434f864f0c8a) (w 0x266c19c840118ae 0x315c60c4a73923e 0x413c14085ec97c3 0x1e54539833917c2))) (q (q (w 0x2f3c1ba81731c12 0x15bc0eb855f0f2a 0x284c4c545ed8a46 0x148c2f6891d1306) (w 0x17b60eb87950ade 0x25744ad821f1231 0xdf413982b0843f 0x26fc291821f106a)) (q (w 0x13442f6821f0ee2 0x156c21c86310a46 0x13cc0eb856f0996 0xb8c063421f8976) (w 0x7c411c8e6f0632 0x1b2c5508d210d42 0x1e3c3c3858713ea 0xce42b48a6d19b2)))) (q (q (q (w 0x18c47078e090a46 0x10fc21981d7043e 0x75e265856f0ab6 0x1004291817909f9) (w 0x157c4c1895d1336 0x157c0c58500843f 0x75c2b784cb2092 0x12ee2f58a4a86fb)) (q (w 0x59227ec6d10f39 0x15a43c786fb0fb6 0x148c40d88630256 0x278c60a87ea8bdb) (w 0x26ec37d8ac10802 0x15a4703878f0f0a 0x31bc0c7836d02e6 0x1b4621c83b70a46))) (q (q (w 0x20a44388e4d11dd 0x23b477a886e8ee3 0x1e1457a84bb104e 0x5cc3b884690ace) (w 0x5e42f686d106da 0x132c2ad855f0a46 0x15a22f6c4f3043e 0x207c0bc88671142)) (q (w 0xdf427985ed12b6 0x15bc2af8523043e 0x11a44c6421f83ae 0x4174098437d92b6) (w 0x5e44df85231c1a 0x87c2b7855f1f5e 0x10045dc41d783ae 0x260c4bb8868843f)))))))) (q (q (q (q (q (q (q (w 0x2bcc0ba88768bdb 0x268c4b689c90802 0x14044ea8fd31326 0x132c824855f0a46) (w 0x18ba368c56f03ae 0x1e5413986450d1a 0x26e43088c6f0606 0x272420085090932)) (q (w 0x1e14537899312da 0x127a181c5230ad2 0x1dcc17b810f097a 0x138436188f501ca) (w 0x2edc4ed83bd0046 0x142424c8303139e 0x40ec200812f025a 0x22c431884d11392))) (q (q (w 0x1b944c9896d12aa 0x1e145378ac10f1e 0x148c279882f0ad2 0x10fc49686d120be) (w 0x268c265855b084a 0x75c2b789b916d2 0x5e457988768607 0x264c4e484010a46)) (q (w 0x268c181905f12da 0x75e0eb856f0abe 0x40fa181c3371c95 0x29bc7918f3914e2) (w 0x2acc5fa8f38897b 0x70c2c58d0a8da3 0xcdc78947718b12 0xcdc582479d8242)))) (q (q (q (w 0x228614f848e8fb7 0x329c6598c9f1695 0x1df422f8b3f202a 0x40fc2008b1120c6) (w 0xeea458c12b0a46 0x33242ae4a139bc6 0x29c66208579087e 0x2792539c3af1ad1)) (q (w 0x2f3e0eb8b0594e2 0x26d25f0c2ff0d7d 0x41843234c799f56 0x29fc0e4858915c2) (w 0x327c2c783ba993f 0x7a264fc54d0aa2 0x7a60e481c30b1e 0x3ce45488f7d1555))) (q (q (w 0x29fa6b4cab7207e 0x360c41f4d9b89d2 0x1e3c4fa86d09bc7 0xac41398ab70ad2) (w 0xc545428b690a46 0x15a425e87848da3 0x100469e44bd9522 0x2a146cd86d09cdf)) (q (w 0x2ada368c31503ae 0x75c3688f558aaa 0x2a444588aaa9ed3 0x16a2458c37513ca) (w 0xfcc65982730d7a 0x2da465382b107f6 0x2a4410684010ee2 0x1af60b989e5207e))))) (q (q (q (q (w 0x1b440eb8f691162 0x3da674e8d789163 0x3c8a7becaf51cf5 0x1b442ac8f691162) (w 0x2a146cd46d183ae 0xc540eb8ab71163 0x27141418d82950b 0x2a127b4c9251092)) (q (w 0x22c45828523097a 0x3d5425ec31503ae 0x6942eb48b183ae 0x4b43a986bb0aee) (w 0xe3c0118755025e 0x2bd44ed8ca31622 0x159c3c28ac114de 0x16442008469176e))) (q (q (w 0x279481f8a911dbe 0x134428083e3025b 0x4be26586310a46 0x25845708e6f1351) (w 0x1b44291812f13fe 0x75c25e85590aaa 0x39fc4f2412f9162 0x1d4e26585010da3)) (q (w 0x27fc2c68c4118f1 0x15642aa812f0ea6 0x4be79181d7097a 0x327a25ecbe50705) (w 0xc540eb8ab709d2 0x5cc0bf8d688ea7 0x29cc280856506da 0x1d4c2b2812f0996)))) (q (q (q (w 0x5fc1b686bc82ff 0x4b235ec12f03ae 0x329c1f186bd0c62 0x13440bf8363154a) (w 0x1d4c0eb812f0a46 0x1d4c2b28bce825b 0x1b44653417f825a 0x4b40bf836303d2)) (q (w 0x4b6791812f03ae 0x8340b983751069 0x211412781211e26 0x4be27984eb1336) (w 0xb6c1b482470561 0xc543bf87951576 0x10e40eb8659181e 0x13ac265855d087e))) (q (q (w 0x3d3c18e417f825a 0x1e3c3c286cb18ae 0x1af67b481e9841a 0x3b747e58c650a15) (w 0x1e14537878f0d96 0x1af40b983750ea7 0xcc4097817f0ad2 0x13ac32c84cb181e)) (q (w 0x5fe29181d7025a 0x212435ec1211fc5 0x415c2b4878503d2 0xcc4291812f02fe) (w 0x75c32c84cb181e 0x238a097c12d09d6 0x1e3c4fa837f05ee 0x148c0bfc91d0ad2)))))) (q (q (q (q (q (w 0x19642658c0f0662 0x260c279881f03ae 0x7a609684eb025e 0xc3411685bf137d) (w 0xf47c383611f16 0x132c607812f03d2 0x75c096865909d6 0x14243bc8920825f)) (q (w 0xbc4200833106c6 0x2b9c4d48aa50932 0x329c4c3896115c2 0x13bc0eb8523025e) (w 0x1cec39a412f825a 0x81c16d831d0c92 0x170c2f18af11db2 0x4841988659149a))) (q (q (w 0xf042d783ee83d3 0x35ac086875108ca 0x7a44ce838106fe 0x1ba40a980e101c6) (w 0x247c0908fe30e7a 0x257441088451332 0x13ac4ca893b112e 0x38e19884f30cb2)) (q (w 0x20ec090872f119d 0xb6c324849914da 0x2bc41398ebd040e 0x9e42e185dd0bc6) (w 0x4361988659149a 0x1af441d8dff1095 0x1e143a9837502e6 0x1964071810d0ad2)))) (q (q (q (w 0xe403240e38662 0x1ff4755807f015a 0x24ec4ca818313ae 0xe64ce895d112e) (w 0x2b147e58c652081 0x21a42f686f314ea 0x4844ae81730072 0x211435e86e90daa)) (q (w 0x208476c81e706da 0xe632c8d55007a 0x196423867d106d 0xd7c01c8c190d7a) (w 0x13cc32c84eb01c6 0xcc40bf40398662 0xe44c184f3103e 0x109421c843f0866))) (q (q (w 0x19642658c0f0aba 0x148c0eb812f14e2 0x54a071c12d09d6 0x334c07083c7203e) (w 0x1eb43d7875d0dfe 0x2f6428b82390be6 0x1bbc5608aed0b5a 0x1e3c3c28789045a)) (q (w 0x11a460381e7061a 0x35541af898d1f16 0x210c4c480e3007a 0x224c4ad8983103e) (w 0xcc401c8937130a 0x109421c843f0866 0x148c538855d181e 0x196427584cb0d2e))))) (q (q (q (q (w 0x173409684f303ae 0x3a746534039825e 0x13bc09780390ab2 0x156a01cc1d7025a) (w 0xeac1d68f1109d6 0xc5481a803881c7 0x4362b7855e8073 0xdac096c0391f25)) (q (w 0x23cc08d8bde825f 0x5fe416884f10ea 0x75e41482f711dd 0xeea0f4ca6b1dfd) (w 0x154c67d8571202a 0x100472342798a9e 0x242c0b987f11206 0xdd41b9830d91fa))) (q (q (w 0x156c1db8c6e86c3 0xeb682484cb0a02 0x5dc1b083731201 0x43413c80390a46) (w 0xf062008c3686c3 0xf1e01c83711f25 0x34bc3ea8dc90c55 0x11962638fec87df)) (q (w 0x10e41db8c6f078d 0x43413c84cb0ab6 0x15762b48ab6878f 0xda2afc71f14be) (w 0xcbc0318a3907b6 0x16ec12c83ef039a 0x5cc158860d04e6 0x31bc291830d0abe)))) (q (q (q (w 0x2840b98e071e46 0x62408a8113078e 0xedc21c8c6f075a 0x107401c84cb0ab6) (w 0x9e40ad815702ba 0x32201bc361021a 0x1424588804900f2 0x1e145608a6f089a)) (q (w 0x1e6200846b0ad6 0x21bc42f88530fd6 0x33ec3b883ba8193 0xf22089c54f0aa6) (w 0x355c07484630e9a 0x12f4782844d08a2 0x1e144fa86fb1582 0x22440985690f1e))) (q (q (w 0xeb208ac8e710fa 0x132c279855b0872 0x56e01b89e482af 0xa7c3f88c3700f1) (w 0x28ac2ad89030faa 0x23f448588f90802 0x52c01c85231102 0xdc3ca88a3021a)) (q (w 0x411446b407986e2 0x13ac13cc55b0872 0xdc3ca88a30072 0xd861b9830d82b6) (w 0x381c0648a430fdd 0x18bc3c78e3f0df6 0x13cc3468569104a 0x306c24c864d0c8a))))))) (q (q (q (q (q (q (w 0x1e544dd84011c8e 0x3260b98e0d1c1e 0x36cc0a580390a46 0x156c21f8439076e) (w 0x4340ad830d09d6 0xd8401b87951146 0xde01b89bf00f2 0x44c0ab4079825e)) (q (w 0x55e0c982788227 0x52c29181790191 0x10fc21c83b71b66 0x228c0ab84eb0ab6) (w 0xe41b681130f2a 0x1e601b810d00f2 0xe403c836b1201 0x16cc0d44037806e))) (q (q (w 0x2cfc3ec821f0d36 0xd243be8a6f15da 0x17ac20086cd0a12 0x1ea452f856680f3) (w 0x414410f40c988d2 0x126475d89030192 0x23dc486891100f2 0x241c47e890b1226)) (q (w 0x26d2089c5910a46 0x26a449089ad00f2 0x55e2c48eba80f3 0x2a4479380791d75) (w 0x30cc24c85910a46 0x6c203cc54f02ae 0xdc40894157826a 0x3b7c2008da68227)))) (q (q (q (w 0x2adc5558089207e 0x132c28081751522 0x1e4824811302e6 0x1e601c810d006e) (w 0x1ed2089c4691389 0x84c5ae804f208e 0x15dc3cc87151ad6 0xd140648bb90baa)) (q (w 0x1f7c2f584690692 0x23dc48689030802 0x23f448589051226 0x56e12885911102) (w 0x25b44b286e70ba5 0x84e0ed8c628353 0x9e61ed81df0b55 0x18c4291837102b5))) (q (q (w 0x1e427580370072 0x240c064821e82b7 0x23f44858913121a 0xc3666d8df48193) (w 0x24644b388df1036 0x1e8c512436192ba 0x247c4ce86f9043e 0x55a1d6c9a31336)) (q (w 0x100408941578272 0x39b2089c451089e 0x38b443b88711caa 0x1e1456081130112) (w 0x13841de83ad0ad2 0x95a1e3c361020e 0x381c1d681130ed2 0x16a45ca83bd0886))))) (q (q (q (q (w 0x9040df81e1007e 0xcbc34682070452 0x4416180a50c92 0xd841b98157078e) (w 0x15d4275852302e6 0x2962c48d1709e6 0x21dc437821f10e1 0x1e1437d8af51e0a)) (q (w 0xd841d685690f1e 0x1384072810502e6 0x412427980a507b6 0x13ac0ad85750192) (w 0xe401b810d00f2 0x3bd441340a58a46 0x266c43788ed138a 0x15a44cd421f977e))) (q (q (w 0xf1e77989a2875b 0xeb420085d10ad2 0x1df45378b3f0f0a 0x87a1d6c1170a16) (w 0xeb41978373040e 0x190c0b984f306c2 0x15d406480a50932 0xdc03c84eb02b6)) (q (w 0x16a2052c5230072 0x57405240c983f6 0x17ac73640a5821a 0x23dc486890302e6) (w 0x57647e890b1226 0x38720f4c1e916ad 0x21a441082830112 0x247c472899d0df2)))) (q (q (q (w 0xeb60758f04843f 0xf2647788711052 0xb4411d82e51e3d 0x3bec7368eff0b06) (w 0xfbe0d182830a2e 0x1cc10f8c310225 0xcb41958a3900c6 0x37741de84d90c9a)) (q (w 0x13cc0b9836106e6 0x232c1398b948227 0x16ac01785ad004e 0x1bec1e484690b46) (w 0x87c0d085690f1e 0xf6c0b9836106e6 0x110427585230226 0x228c2ad815d09e6))) (q (q (w 0x1e4275815b014a 0xdc20e80390a46 0xdc473688c2804f 0x17ac79184eb1306) (w 0x240448e898b131a 0x148c013895b1326 0x4bc013c0370072 0x296080850080f3)) (q (w 0x5e447e8f41176d 0x240c200836d02e6 0xdac47e890b121a 0x219a089c4eb0a46) (w 0x230c4718ef502f2 0x260c0c5836d103e 0x13ac089895b131a 0xe4291802700f2)))))) (q (q (q (q (q (w 0x2794013c037021a 0x34ec709407989d6 0x1e1a089c4010a12 0x193c2b48e13195e) (w 0x26ec08984990c8a 0x38343ca8e0f1c4e 0xdc01380790a46 0x882013c027137e)) (q (w 0x3aea01bc43f0866 0x4342a980271d3a 0x436013905900f3 0x40f2089c73d1449) (w 0x1e40138faf0072 0x1c840448256825f 0x383c2b4878f0262 0x9cc1b982071c1a))) (q (q (w 0x10fc29187d50bc6 0x156c01b81730866 0xa0c0448aac82b7 0x87c70981310ad2) (w 0x81c7048e0d09e6 0x5cc29183730bc6 0x10cc21f810d02b6 0x132c2ad812f006e)) (q (w 0x9e01380791f5e 0x9e013836b025d 0x1e601c89071b36 0x23f442d8f411e5d) (w 0xcc417b8c74821b 0x15a460788150f1e 0x240c29184cb09e6 0x4be32c88f711ae)))) (q (q (q (w 0x4bc0adc5591a2d 0x1e448380271f26 0xdbc086412f8072 0x2404485836d02e6) (w 0x4b40ad80391072 0x240c4838027025e 0x3d5a03cc03900f2 0x235c03c812d1cae)) (q (w 0x366a01cc0270072 0xe41b889e50ee2 0xa4c56e4079804e 0x1d02096c07d021b) (w 0xdc4469412f8dc2 0xe41b98d690ce6 0x22d20adcf2300f2 0x3cbc044815d86e2))) (q (q (w 0x239441b837310b2 0x56c46f88ed11c6 0x3cfa03cc0790072 0x310466485510b1a) (w 0x2794013857914e2 0x3a4c416407980f2 0xaac5cc81e11486 0x2247238807091e)) (q (w 0x26444e388750802 0x16e42d48ab70ce6 0x5cc54883d106e6 0x3bea0adc52306e2) (w 0x273443a82831ece 0x56c1b98ab50ce6 0x15542ac85231522 0x1e41ae8aa5194e))))) (q (q (q (q (w 0xe41b88173004e 0xb24278811482b7 0xaac42c86051b16 0x13441b987c7091e) (w 0x16441ae8aa5194e 0xdc40b98e470fde 0x456291855511ca 0xdcc4778fb510b1)) (q (w 0x23944768401022a 0x5cc0ad88e311be 0x1e401c855506e2 0x329c36889e5004e) (w 0x1e401c835d154a 0x1eaa03ccab3004e 0xdac03c41158df6 0x2a5c43740798072))) (q (q (w 0x67c1b9803882b7 0x3e9210fc07909d6 0x13cc10f42219d7a 0x170c312421f80f2) (w 0xe41b5821e883b 0xd745528d16843f 0xe403c821f0ab2 0x27a477f4027804e)) (q (w 0x1e60c788388073 0x3c00a80191fa1 0x38c322865912a6 0x9e013839d0736) (w 0x38e339867913a1 0x398479d86050cd1 0x153e1ce8fda843f 0x308432c86030776)))) (q (q (q (w 0x3bc42c4553951e 0x40547dd40ef9dc2 0x156e27584831a96 0x157e62a865d1efd) (w 0x15c62fd84290c55 0x14fc62a858916ed 0x19642a7854d0aa2 0xd04484454d89d6)) (q (w 0x3cb441c45b3908e 0x17b648088fd1216 0x156a2f9ca891635 0x3c5c3fc455b9dee) (w 0x190e03e81688c5f 0x1f5a334c40914f9 0x11ec68b46cd9daa 0x1bec0b446d194fa))) (q (q (w 0x1b9e5018a428dab 0xac22d84311a2d 0xf544a789b11bc2 0x1bbe07180711e12) (w 0x253c4d884091a2d 0x1bbe78480e30dde 0x39ac40280eb0219 0x15fc6ee8da30122)) (q (w 0x102c03982f71396 0x3f0c4ef882b1aea 0x26c427284f31a2e 0x3c241ea80e3129e) (w 0x377237cc6ef00e2 0x345c205857f06da 0x24a41ea894f1362 0x3c2407186ef0df2))))))))) (q (q (q (q (q (q (q (q (w 0x319c12c46ef80e2 0x26c46882851196 0x1c8437d8a4310e6 0x272c4028a2f0f1e) (w 0x267c7ff882b08f6 0x13ac27284f31a2e 0xf54071894f1362 0x2d7c0398a7d08be)) (q (w 0x1bbe78480710dde 0xa0c5128ec515b9 0x2241418f670df3 0x38c2798f088e2b) (w 0x1cee1a5869e8e5f 0x1d3617582e71611 0xe0a3aac6fb0c85 0x1da656e875d9d8a))) (q (q (w 0x1de603e829314a9 0x1e6678484eb01c5 0x3984316843b1a2d 0x2b742db82730f47) (w 0x26c438a80891396 0x1c478480e3129e 0xbdc07586ef12d2 0x1e8a3d6c72f1056)) (q (w 0x253c4d885b7053e 0x1eb40b98f0901c6 0x21323d1c0711cd6 0xcc406e814d02be) (w 0x27d43728f01021e 0x15b421e81170f1e 0x26c468b8b691422 0x3ac78480e3129e)))) (q (q (q (w 0x376397882b05ee 0x2c320a6c4691941 0x20c04382d50176 0x1bec3728a43021e) (w 0x3ac508856d0f1e 0xa24147814d1e02 0xbdc454894d135e 0x267c234872f1056)) (q (w 0x2b3437789690f32 0x11a4397882b05ee 0x1bbc4b48799133e 0x57e73587a31396) (w 0x9cc2db80dd0c59 0x1f40968add1396 0x267c0af88051f66 0x1c407182f70f32))) (q (q (w 0x39ac07586ef12d2 0x25a206ec72f1056 0x267a0afc6ef05ae 0x1e140af82d789d6) (w 0x38c03e81690de2 0x3ac37789691e12 0x345a0afc72f1056 0x57c4028cbd0916)) (q (w 0x38c4a789b10b6e 0x415a0afc0711e12 0x15b43c786fb1e0a 0x13ac4cf843d88d2) (w 0x1bbc4b48f0901c6 0x272c397882b01d6 0x39ac06e892902be 0x24a46508df481bb))))) (q (q (q (q (w 0x374397882b0306 0x2344377896908d2 0x1bbc36680dd06ea 0x1fc3eb415f81ba) (w 0x1b3606e86ef12d2 0x267c36681851009 0x23420afc0dd02be 0xdbc1ba89291bea)) (q (w 0x10041068ee88d9b 0x11a40c2899e8f33 0x113a3d1c9691d82 0x2b043a3825918d2) (w 0x1cf417b82831402 0xdd4366892911a2 0x25a4038815f06de 0x3743d1872f1056))) (q (q (w 0x103c6b9415f8dde 0x147425089df1a2e 0x263c42681330a36 0x343c29185290a72) (w 0x16dc4a789b113a6 0x9cc22f8acc8d9b 0x3982377ce49149a 0x16940fc8d170c06)) (q (w 0x253c4d886ef0afe 0x20ac36682f70b6e 0x24a41b9890f0e5e 0x3740af89cb06de) (w 0x1d1e0718f0900e2 0x1d1c71786ef0afd 0x24a448782f70d9a 0x3c241b7837506e6)))) (q (q (q (w 0x16dc06e872f1056 0x1c4071815f1396 0x3760718f0905ae 0x38e12c8aa7089d) (w 0x12247bb415f9582 0x278c4f48d2085af 0x1bbe0398adc8d9b 0x1cbe08c8b1917e9)) (q (w 0x113a3a3c08b08b5 0x149c2b547a38112 0x12c0b447ad88c2 0x2c2a3e3c07b0097) (w 0x43a260c4c10176 0x3762097ca25025e 0x304027802503d6 0x5a40b3825904ae))) (q (q (w 0x201616886fb0e42 0x304012804f0d85 0x3c140b3825904ae 0x20ae04486f11402) (w 0x2eea41ac5c10c59 0x335a124c77f0492 0x20141c0484383ee 0x592402c9f50706)) (q (w 0x2ee073810f0176 0x172a06ec0dd11e1 0x74c15b45cb8382 0x29d438e8c2504b6) (w 0x1bcc37b827704fa 0x83403d8eed1dde 0xfe1fe803e84ef 0x1aca13ec4691561)))))) (q (q (q (q (q (w 0x2bb41c08c0b0662 0x15b43c7878913ea 0x3bfa15bc4690506 0x144464043fd8696) (w 0xfdc1f98b8c8a23 0x213614289e68d67 0x214e0a280d50841 0x1e8a439c3ff0a1d)) (q (w 0x16dc68f4897877a 0x404c7018b849153 0xeec3bf8c289163 0x3d42033c0671656) (w 0xae43248b7905b6 0x168c2d4857f03f6 0x3d7a461cf3b0b6e 0x2f9417d48cf8b6e))) (q (q (w 0x614140880685f7 0x154030844491a3 0x1d563aa876a80ab 0x234e30185f7175d) (w 0x3072129c25302e5 0x45c45748f19ebe 0x2a2c28c8dc107fe 0x243e3028d2a920f)) (q (w 0x24860958bff13c5 0x28a494cb552079 0x1ac24a6c5dd0862 0x181459a905b0486) (w 0x25a61498618929f 0x1d8a4c3c4d302c9 0x121c31547638802 0x263e2dd862c9313)))) (q (q (q (w 0x23b22f6ce450bd9 0x16924bcc9790cfe 0x8040fc86950c7e 0x263c5b88e369323) (w 0x25d449a88911322 0x13dc18986949323 0x9247178b2b0c7e 0xcbc15f8991037e)) (q (w 0x25ec70d8975126a 0x28d4470867d159e 0x2646021837106d6 0x2afa16fc2df05c1) (w 0x18bc1408b5105da 0xb7c4488b070ff2 0x2b3c4bd833116f2 0x3e72170c8650cfa))) (q (q (w 0x26563fc862f1c2a 0x267e5f480d90379 0x121c5e6808d0e56 0x24d408b89951782) (w 0x246c1b9897b0cfa 0x26b61b8817306d6 0xafc1978d5f0451 0x27cc24382a50e56)) (q (w 0x24d44bd82e11782 0x19f451a8e1b12ea 0x246c1b988e11e12 0x10c1b8817306d6) (w 0x1841f88d988e57 0x2fa41148c590022 0x19224d7c371038a 0x357c50f865b098a))))) (q (q (q (q (w 0xb9412a49b18656 0x272e4fa87210706 0x174c30b85750d21 0x272c3d587bd0d23) (w 0x2a744bd85eb0506 0x9041228e511cc2 0x3c2451a8e1b037e 0x5cc1b5891b11c2)) (q (w 0x10c191820706e2 0x1d76173875c93a3 0x1fe431782811c2d 0x81c4e882291362) (w 0x3c2451a8975126a 0x246c1b9886511c2 0x10c1b8817306d6 0x397c4c049b192f2))) (q (q (w 0xffc2f485eb08b2 0x16942ba85d70ba6 0x26024e8c975126a 0x21042df834b045a) (w 0x1fe415f81891122 0xcc440e87c7065e 0xe0417882f705ce 0x3c2451a8e1b0706)) (q (w 0x246c1b9886511c2 0x10c1b8817306d6 0x17ac732898093a7 0x16fc30b88910bd2) (w 0x18bc39589d10b5a 0x95412b81cd00e6 0x386c4e9873d1402 0x25e41b98f09146a)))) (q (q (q (w 0x272c3de87ab1362 0xdac48d837102e6 0x3942395c8e10086 0x17a42f5898106b6) (w 0x3c2451a8e1b0d22 0x5cc4e587bd0f56 0x10c1b5891b06e2 0x2642348c1bf11c2)) (q (w 0x1cac34882e185c2 0x23847848a351c36 0x5cc1b5891b06e6 0x26c44bc804306e2) (w 0x9cc14089ea8d23 0x28d41708e1a8e57 0x246c1b988e11e12 0x10c1b8817306d6))) (q (q (w 0x230440e42e19362 0x20146fa83fd0c5e 0x24cc447897313ea 0x246c1b9886511c2) (w 0x10c1b8817306d6 0xfa41a28cd68c5f 0x1f8c30b8b5d0d3a 0x79c2f5862f0f7a)) (q (w 0x1a3432c8d0b153a 0x28d470d888f0c9e 0x238433e86731e12 0x10c1b5891b06e2) (w 0x148c3f190229183 0x1ec428e862f1082 0x31543cb8409153a 0x364468c83bb1182))))))) (q (q (q (q (q (q (w 0x82470d8975126a 0x25e41708f090d22 0x246c1b881730e56 0x238433e804306d6) (w 0x1cc37c4797946a 0x117c34a845905e2 0x185c5ae83ff0b5a 0x18bc3d587bd1772)) (q (w 0x1cac1b988650bd6 0xdac48d837102e6 0x28d4470867d0086 0x34741898d149183) (w 0x394c30481bf16ee 0x23044c08e510572 0xafc3cb85750c7e 0x3c244ba8935065e))) (q (q (w 0x28d4470804306d6 0xb8430889b112f2 0x38405d8b0e8c7f 0x20740778085025e) (w 0x1a5417883110df2 0x224442081e70b7e 0xd5c1ad865906ba 0x28d470d893312e6)) (q (w 0xdcc43288e11e12 0x1d04370873d0de2 0xdac48d83311dfe 0x386021837102e6) (w 0x193c32385751181 0x38454e85eb0d3a 0xc8477f873f1542 0x1a44170863f0662)))) (q (q (q (w 0x5cc3958f0912f2 0x10c1b5891b06e2 0x38651a88e10cfa 0xd141a483e919ad) (w 0x1a7430b861903ce 0x354470285e91cba 0x196c1dd87bd0fc6 0x34644bd862f0c9e)) (q (w 0x27cc54e8db3078a 0x24d444784050af2 0x3c243398e1b12ea 0x246c1b881730e56) (w 0x238433e804306d6 0x14c4710412f946a 0x3c840a288412056 0x117c5e6808d14ba))) (q (q (w 0x18bc3de87e316ba 0x25e433e872b0d2e 0xdc40b98117132a 0x18441b9836b1236) (w 0x28d409780e1135a 0x10c4708f091c36 0x3642898d9885c3 0x260415c86590c92)) (q (w 0x384192832d05c2 0x23847848a35025e 0x1b9c2b640e18086 0x182c4b884f7103a) (w 0x2eec3fc845f0922 0x25d449a82730502 0xb867b38768825f 0x22438a897b025e))))) (q (q (q (q (w 0x246c0b980e112b2 0xdcc1b5837110ca 0x238451a8e1b0086 0x4be04482e081c3) (w 0x36e2170c3091ee5 0x287c22c845b0812 0xc46295850c8613 0x13fa202c1c50cc9)) (q (w 0x340c644462f8996 0x996132845a8c7f 0x1152332d02711b1 0x19dc07046918866) (w 0x1be60b488588dcf 0x1c8412c81cd174d 0x2394142856b0f1e 0x11fc23e852311de))) (q (q (w 0x22d43f788110a3a 0x23a404a808b00ae 0x1174039845508be 0x2e9c2578c8688fb) (w 0x1cae58d88110a42 0x27432484cf143d 0xe740d8813f01ae 0x1dc439585131bba)) (q (w 0x192204ec45508ba 0xeec74b84cf065a 0x25c0168ba71a06 0x1cac289809d001e) (w 0x1dc422a843908ba 0x96c7ee8dec813b 0x19fc07044cf84b2 0x15c23e8b5b0a27)))) (q (q (q (w 0x43a04ec45d013a 0x31405f81650dbe 0x48418840bf893e 0x8d416a8b0c8623) (w 0x2ec08781f3003a 0x2ee0b481110706 0x2f820f9c0ef15b9 0xe041bf8287051a)) (q (w 0x15b436b878885ab 0xfcc3c5447d8156 0x146a36bc45908b6 0xdfa36fc5191cc6) (w 0x4ac48640bb8176 0x12a4038472b931a 0x6fc3028ae48ed3 0x1ef614182548f2f))) (q (q (w 0x251224bc3f7092d 0x1fe61c883950ba2 0x357c12285db0455 0x17e4033422b84e2) (w 0x1b1e3638c0a80cf 0x177e35882430bbd 0x116422d80350455 0xa7c0488ef11312)) (q (w 0x88c2f34035890e 0x313c0b3422b8832 0xa9a40ec07b08e6 0x1b1c77f42a7882a) (w 0x210620a89e08d8f 0x3872432c8050f1d 0x2cac050488f85ee 0x117c57b40a18c16)))))) (q (q (q (q (q (w 0x268c714896c9123 0xa4c4f687e49183 0xac65b482b091c3 0x2d7248dc67701b9) (w 0x10c474149598506 0x25d61a581e892e7 0x3be24c0ce7d10d1 0x26724c8cf051596)) (q (w 0xf024cacb891d56 0x3fec42243c18a52 0x260c4cd89a312ba 0x32524d6caef1206) (w 0x29bc378811b130e 0x261c0668e54930f 0x1cf439f8aa10d42 0x1892066c5311236))) (q (q (w 0x21a42f484f5091a 0x3345f786a10b6e 0x21ac430886d0696 0x261c550887510ba) (w 0x19c433d873d0e7e 0x21f438040cd8a62 0x130c2c386570f7e 0x1cec69a86a1047a)) (q (w 0x1ba43ec815502a6 0x19fc6bd811b130e 0x7c429886710cee 0x23645d8834b0702) (w 0x59a066c67f019a 0x5ca0aac12b034e 0x1e3c37d83711f32 0xa04432423d9e52)))) (q (q (q (w 0x117c0b98b930ad6 0x8f4477824906e2 0x239c43e88db014e 0x13dc189423d8a52) (w 0x714319865b1e76 0x1e3c2b444c3837e 0x62440945878a52 0x20416881b70602)) (q (w 0xdc40b98a251dfe 0x1bec0b28169024a 0x130c477858713ea 0x8bc48d823d0fde) (w 0x236c33888f310b2 0x239c2688e1b10fa 0x2a4c066883711ba 0x201211ec67f11ca))) (q (q (w 0x34d435f817304f6 0x27d455086b706e2 0x1e3c3c3805102c6 0x134c2b48c1b17a2) (w 0x14a411e80f301ee 0x21641178a9311ca 0x19fc473887d11b6 0x71c580824880a3)) (q (w 0x8f60c68ee081ef 0x134e33f84d110b2 0x2e4a32bc37102e5 0x210a374c3710322) (w 0x2564380c61707d2 0x76400082170bd6 0x1bf437f870b0e22 0x12c528834503d6))))) (q (q (q (q (w 0x2bb41418a251dfe 0x5a4378873d0dee 0x134c37486570003 0x237402880f711de) (w 0x21f441b8e1b11ce 0x1344117885911e6 0x334338867b0cfe 0xc2c0f940519526)) (q (w 0x7ce32e8f3b05e2 0x141427d80ef09ad 0x1dfc2f485d10d36 0x3f7c1dd88e50912) (w 0x193c32d8d47077a 0x8040fc8f3b0b52 0x1eac3f181f31ea2 0x9cc40287770f1e))) (q (q (w 0x1a5c28185b71c6e 0x236c33888f310b2 0x237447388e910fa 0x246c2bc88ed0aea) (w 0x7ce33f84d11c36 0x2394104823d0001 0x20143d585871d46 0x23b40f988ef0506)) (q (w 0x19ec48d85750af2 0x21f446d867110b2 0x19fc47384d11c36 0x41a48a5483e7) (w 0x161c4728aa901de 0x216433d8283100a 0x134443e88db0ce2 0xf72000c67f11ce)))) (q (q (q (w 0x23bc8168e7f13e6 0x36cc7a885bf0002 0x140c1b8817303e6 0x19c4479891b0d2e) (w 0x237447484d11c36 0x34cc46f40018cfe 0xdc40b98b930112 0x359c079816483e7)) (q (w 0xd2478f81b7161e 0x1c8437d8381068a 0x644472421793ea 0x23b410bc2170b0e) (w 0x236c33d891b1c76 0x23bc14188e710fa 0x8be2688e1b0cfe 0x21f446d867b042d))) (q (q (w 0x85e141867f11ce 0xeec126843f1d0d 0x354438c8135019e 0x8940d6864d114e) (w 0x3ab45f98d19040e 0x77410b89790af2 0xa0c46f822f039a 0x5cc5c98089010a)) (q (w 0x16fc0f988ef06e2 0x23cc48d869703ce 0x23a42688e1b0ce2 0x40ba067c67f11ba) (w 0x55c25883d9076a 0xcba09ac139026a 0x22446f8135135e 0x1cc46e88e902e6)))))))) (q (q (q (q (q (q (q (w 0x36cc2bc8be9057e 0x33c6c5835506e2 0x23cc41b8e1b0002 0x19c433f84d110b2) (w 0x334028891b0a06 0x633f88d71526 0x13fa028c8cf1295 0x2eec2668ae9091a)) (q (w 0x23bc067ce9f1e76 0xf941f38614826b 0xe5c1cc845c8273 0x1174218845a82af) (w 0x85e151888c83e7 0x338a117c5471a9d 0x102422e423d83be 0x3702126c09907ae))) (q (q (w 0x18b21aac3b10942 0xec0cf448d8b86 0x163472e403b816e 0x197c252864889a7) (w 0x16363a38ad48a0b 0x191234dce7b1389 0x87470f46e98cb2 0x1bb61da86ec8dff)) (q (w 0x3da333c5470ccd 0xedc80640f7919e 0x1c2e56c8b3c876f 0x22a2388c3af1d25) (w 0x44429473b919e 0xac674f82b08e8f 0x18321aac3b906a9 0x3d7c68d43b9a02a)))) (q (q (q (w 0x1dde5528e588c1b 0x130a3dfc1a51a0d 0x242c644c3919e 0x1f8e142881c8b1b) (w 0xeda1f7c3ef0f79 0xecc38843b78756 0x87e0e2821e8767 0x40a2153c015054d)) (q (w 0x14a43ef4711919e 0x207659b88c28fbf 0x59a001c12b0005 0x214e03d828113da) (w 0x2c0a430c2810f8d 0x130e7308bbb0986 0x3af2432c5bf0f29 0x3942435c35b06ae))) (q (q (w 0x1aba446c6af087e 0xf6c0d848a990d6 0x3f5c6f384e1027e 0x287c6df48c38952) (w 0xc94353851a9237 0x37ac0178fc2864b 0x27846ac84588d4f 0x14bc296874e930f)) (q (w 0x14be01386aa8a5b 0x31aa1afc35f1179 0x111c4c1824f0256 0x32ec3e6474f8ffa) (w 0x215642a850a917b 0x26be19c8d2913c5 0x253431582030c49 0x238a101ce050bf2))))) (q (q (q (q (w 0x3c9a4a6c81f01d6 0x19cc40949b18a52 0x2fe442e49d1905a 0x274e433885b10ee) (w 0x89a4ebc12b1d65 0xb0c32649e79e1e 0x1d3c48149eb895a 0x1d3e434895d1336)) (q (w 0x264a4f6cee311c5 0x25b44e788c10c82 0x1a3c5a48a4a8c83 0x308412587cc9183) (w 0x27324f9cabb0572 0xbe6477892705f2 0x3082501c203206d 0x3482515c2b90496))) (q (q (w 0x10042e84a5d85ce 0x29c67918a91207e 0x3d62539c88f1041 0x3ac6604a858672) (w 0x21c414987ea951f 0x274e4e98a9390ba 0x1eaa539ca7311c9 0x14a44b64a979396)) (q (w 0x21c40448966954f 0x27d41c18ab2955b 0x2a1448f4ab58f1e 0x197433089d4957f) (w 0x40f477681729597 0x3cec156829d1e1a 0x20e41a58912959b 0x19847394acf95b6)))) (q (q (q (w 0x2a9e553895a95ab 0x12ce28e84b30a41 0x134e2ee84d30bcd 0x345a2eeca0d0ad5) (w 0x17467985e30bfa 0x106c28c851d098a 0x1ac467085e2941b 0x151c506840f0bfa)) (q (w 0x132c5b488be941b 0x14462888644917f 0x2b6649384691231 0x33aa572c4691219) (w 0xa6c2464ae784e6 0x10762fc841c891b 0x134c580c65d0789 0x36406b8a529607))) (q (q (w 0x153c5ac8648960b 0x226a2a7c6611976 0x3af400b81cb114e 0x153c00987cd001a) (w 0x4e7fb878e801b 0x15a42b6846319f1 0x34d411c86be8397 0xe041bf81f10d42)) (q (w 0x1a8668b89e48a9f 0x2c1e3ca889b881e 0x45c18d82b31baa 0x250c4d38a190a36) (w 0x2e743504b098952 0x1924159831b022e 0x2c24291869f0c9e 0x29d44a189a70952)))))) (q (q (q (q (q (w 0x8c43df4b099542 0x13e18d8319009e 0xf2c595900f16d9 0xeec30186b09617) (w 0x16dc45f4b0d994e 0x2cd60138eda9633 0x240408d8edd1071 0x18145a540b38166)) (q (w 0x2cf633b8042966f 0x2d2e4958f011059 0x2d5640f82f71239 0x25a25accf6311c5) (w 0x2d6c013496988da 0x2e260058dd296db 0x2e364278177100d 0x2c6c5cacb9d1a2d))) (q (q (w 0x109c21685d0976f 0x10b62ff85de884f 0x177e730843b1775 0x20d2033c3b500cd) (w 0x2caa2ffc3bb1656 0xba447248359a9a 0x29d438e86a304b2 0x1ec7bd86f30dee)) (q (w 0x26744228869050a 0x33b44e74bbf9346 0x2f0c37884730f0a 0x2f0603d81191ef6) (w 0x21c446481311ca9 0x29c5e08ecf10ee 0x5a44b786ce9783 0x1bec022806b04b2)))) (q (q (q (w 0x17bc23e8bc30e42 0x232403d878f0be2 0x20f44198a2f050a 0x212c3f4883110a2) (w 0x11f60538bbf1782 0x1f6a2f7c5792005 0x1b3e19b831d1416 0x2f52034c42f00d1)) (q (w 0x155c3af442f88d2 0x1d7e7be873c8aaf 0x98c2f4838302e6 0x18942d4857504e6) (w 0x32cc57483f7138e 0x2c341e88cb70b72 0xce442789d50aae 0xcc44da8953066e))) (q (q (w 0x29f401347db9256 0x180c35885470866 0x20ce51f80268fd3 0x1abc41984a91a45) (w 0x2b8c1318ebd0cc2 0x32cc5748b370b52 0xeec6bc83d10b72 0x1fa65528b710fd2)) (q (w 0xe5c81a83711bb9 0x1fa63f4839d001e 0x40b4419cccf0405 0x25b454b8eb4907b) (w 0x21467db88f51392 0x264a4b7cfc51f01 0x834398485190a2 0x353435983ba952f))))) (q (q (q (q (w 0xfae1f584c0954b 0x40da260c4a91931 0x38ba574c5f71936 0x2cde5a38e6103f2) (w 0x196468e8b771a29 0x126c24e8f2a977f 0x2c4428480230092 0x2b045378e4f0896)) (q (w 0x365479f40238802 0x372c21c85188937 0x12561fb84a9092a 0x129474b8d031429) (w 0x143a24ec3b117da 0x110c5ae4a158256 0x1ec4024bc1924e 0xd2c4234bcf8502))) (q (q (w 0xcc477f4be19386 0x223632c888c97db 0x354a5f9c43317f5 0x10e45f94c1d8816) (w 0x34844f489ee97e7 0x2c5e0158b1693d3 0x249a2e4cb2b0b91 0x30a648f87f3145e)) (q (w 0xda2465c2831195 0x178a618c6af175a 0x18a627c4191abe 0x2f34206806d1abe) (w 0x7045b740638116 0x2dbe7c18e6680db 0xedc3578bad0f2a 0x13d432c85511be2)))) (q (q (q (w 0x3a41834bad96ee 0x28ec360872d0cda 0x30c16581b70dfa 0x17a47308c7698af) (w 0x3614479869d01f6 0x1afc16a86dd05a6 0x239c19c86b70d76 0xa3413988db10fa)) (q (w 0x38d44f242d3850e 0x10c62d8d1103c6 0x1cf43ec82d301e6 0x1dc505827111be) (w 0x2e9418d807300fa 0xc54103821118ae 0x214c0b986970b9a 0x21f447488e70672))) (q (q (w 0xa3413980e511b6 0x13cc4f242d5850e 0x39c02188131a22 0x1d403b82d301e6) (w 0x1f940b388df00e6 0x282c364873d0fb2 0xc5416a831d0e6a 0xb4e07288e90672)) (q (w 0x1b7415d867701f5 0x1b0435d83010e4a 0x1dc06182cb18ae 0x1bc450581670636) (w 0x356c39e82110416 0x239c19c82d30702 0x362a07dc8db10fa 0x17a431382970536))))))) (q (q (q (w 0x16dc16482cf0d3a 0x19dc5198c770576 0x26fc43984588593 0x19346ea8b2b0932) (w 0x34443ca80711b22 0x237447482c90086 0x1a1439340718566 0x18d425f82930c2e)) (q (w 0x23bc2f58b570d3a 0x30c360872500e2 0x237c039807500ee 0x2bb43f281670636) (w 0x1bc45058a6f1542 0xc5439e873f0e86 0xce442981730b9a 0x1c607288db10fa))) (q (q (w 0xdfc14980fb11dd 0x1c619c80711a4a 0x3b6c2db821f1c6d 0x1c1203ac63118c2) (w 0x1a0c2c880cf09a2 0x193c2e7869c80ef 0x376c4df86470a1e 0x42c03b87951c36)) (w 0x1cb446e8683060e 0x1a5c178807501ba 0x778b9a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7084261361771176714298),(1,4036862325767564787853464871448049601174822926),(2,297137347494770285183347638311),(3,14794586003383372562438),(6,626471110534650209514506518696),(9,1589832795231322159),(11,1026919682631073939),(13,1053941280395296874),(15,8296332496021207130562548075782162),(17,562165579976300144974562315531499812175906),(19,1094496220117393614),(23,127008760782983),(26,1085481322133446801),(27,1058467422225785007),(28,1292595219824869423),(29,37222603098597377640277616519279640711),(30,139104932995265),(31,92369178402950),(33,14362820694),(37,1771099123350428106766),(39,52174349017582079009859655311515041832),(40,136904701403248),(41,240187873598638336204790276113),(42,8707854109071897878667),(49,936862535705043083),(50,15436316700),(51,616566986015747811327707029698),(52,9887873682463994781706),(54,1080969475833340048),(56,2535566139272087402122080692658193),(58,9298244509315020226675),(59,10823219011582943346494056169564940159234392007636828601568477697945174042),(60,869296992395149340),(64,122406174417886809864421391),(70,1040445877024596103),(78,601708682713224841146840694958),(80,596756015529632172603612577935),(81,8707921672962785788108),(82,74961665925842512251117703),(88,126453636219014),(89,8043618172539943247899),(93,3568508561317665513108070039277691316413317130),(95,6855736722358226218545315873767449),(99,52174511276858908223245567086349860904),(100,1044962120432033961),(102,7084261361771176714269),(103,616566985868110797346587410584),(109,1032515439619671655611281924127),(110,1982578),(111,1099011914909573335),(112,1753174),(113,6775072593529606585026371066912782),(118,10551929466763308425241),(119,117658348617751),(123,1121528813870391469),(134,34154552733061479466672142),(137,1855545173246148655),(138,2973983),(150,34155069282441684479819793),(151,2914878327861679611935),(152,15771877406),(154,5050891984292105296092227779297334),(156,1657386792527667271),(166,176479200354383),(170,2312459644815663473045342135771150),(171,13893132430),(173,8634058098081557733406),(174,12549799982),(175,8377382952218088548518203918508046),(185,1425454),(191,86447346399161059162128475),(211,47688366808428672603897123629693132814),(212,896344759624742151614636867626),(213,873790146729820294),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(217,111234457600773039487164461),(219,14905419600110310195234),(220,873791246241448070),(221,76171182131329593450250374),(222,873797843311214726),(229,123323420671525002857275458),(232,2089335797133173826439968242941962),(234,4612231007314721120316),(235,1080947480969355321),(236,10847144912192706764806),(240,95668787273862),(241,126455112851590),(242,10552519497145680912398),(244,37783101309053562094321711),(247,1621361843598065703),(249,113813212414094),(250,941305650514968598),(254,72846525446946367144100034),(257,596758131740188882953326665908),(258,114857140170669537115316284),(265,1121523314097250473),(266,10994736874783114616842),(267,72845381559633472119963726),(269,1950094376806309911),(272,76473745663674068514472104),(275,837765199746654346),(276,1053937981860438154),(277,1058470171138973835),(278,1139547611231748280),(279,9335142492817743012045),(283,5132046387855317505098096957554844),(286,1040455772226838663),(287,117570471175457090184601610),(292,1121528813870252205),(294,8080642292017880490119),(295,8265123242997524987979),(297,95660800303119),(304,71335294263840300300902575),(306,936862535235543207),(315,17780452909908651570057190087237705738),(316,1040455773166362759),(318,508960089508986894),(319,626471110756047178741516460226),(336,117570471193471488694116358),(339,8670996659618042208395),(344,132505983795376),(346,11585118260682304167978),(347,626471412470475264000325591087),(348,1139547611231649980),(349,11289920813158069854226),(350,11289920815357093109778),(354,102266662445202),(355,10588723865274370416666),(358,9150566911255912357917),(363,9335174030110903509197),(367,136904768463029),(368,1121529913448865973),(380,1117024661869035577),(381,136352327991353),(385,23878683279856727799078929),(386,4464548965583463874585),(388,571997215002192502084613578894),(390,34155733486830477375823897),(392,12765583798203610259485),(395,71335294236807155785498762),(402,9335156003616356540603),(403,337600488073151205944757994323605647114411),(413,1085495068646301872),(419,8194885798074592952549515871928349),(423,2515266397298923014271456770277404),(424,63145348290970494991996903881989120026),(426,9335038907827223019674),(428,157788307988571),(431,1139544311153041589),(432,594278926303804284251211939887),(445,72543814313632103021019278),(446,8855419053355559501905),(466,19940793260979432362414474015183011874),(467,1139539913106628796),(470,10551893424772149927961),(473,118210990121095),(475,1139544861915750605),(476,9298244509318241820880),(479,16617114724944771795730637837180223498),(480,37782879903088132489469969),(482,1121530463943221474),(483,9298240005718076661856),(484,86447051251253678101356591),(487,1085481323139809415),(494,73450914556265487358607560),(495,1035941177416278150),(496,71032878391039350506381512),(501,136128400686889749762659555718424179056646),(503,435611610307806968107820274095735599087656),(504,68916852324294334302339214),(508,1117024664621293736),(510,11806479219254303776797),(514,9335174029561348718773),(515,12175328519691929477130),(520,990912328303599755),(526,9187564045424129581225),(527,981897982156300426),(528,8634062630277010899082),(529,1053962173263995018),(531,1630361895557537869),(532,129206173704365),(534,1139539913509404845),(535,508960089509019718),(542,7120952172541395591190),(545,1080969473349263407),(562,133605495578802),(563,1010189902838475293044974428166),(567,13577312602188029632529),(574,623994323613861535828511416337),(578,1013423729169260689),(582,1121528812326477993),(583,1085494517279621265),(586,73450508669340274164088976),(587,1080987069898653840),(589,8966176092744169652418),(590,330793511344460040142892241302565749375111),(591,12470512451469814947858),(597,990912328974688403),(600,981902380739747986),(601,8929210537655118545042),(602,1089990970819895442),(603,1089990970954113170),(605,896306371543924372040243961903),(606,1441288230401482800),(608,1094495120403849351),(609,5111783787710920992413176739266705),(612,1103511116020621519),(615,747788327911460538984306098190),(617,1058470170803470504),(638,2957581),(642,1139544311086096562),(648,623995533241026763870011367643),(649,1753143),(651,4169432588352093806640),(655,2535581007247792759327058047754287),(662,122407429003680743806222365),(663,76473561196237732015956174),(669,8412728729038447247554),(678,1139547611231690973),(679,7870515857365382719099762832277538),(681,76473745663681218024734920),(683,1139544310683238557),(685,9187564039927309656240),(686,193530691321948),(687,5050921699085469258634026959601832),(688,4169450606599229636687),(696,1085496716772851885),(699,194621209362531),(701,508963939007455249),(702,16242229475),(703,16242262243),(704,34156102444244795526864922),(707,237502901002331),(710,7674777888649368551563),(714,31738103154494604124217358),(720,124807925784691),(729,8486340029207381065789),(730,13282196222757367775272),(738,5132066197314019215469570044534936),(739,126456722808896),(740,41210956509472332145473198879034360002),(741,1117024664621220021),(748,8523188491806907154567),(750,29319845686885279542362138),(751,1121528813870227632),(752,8670987641972487217325),(754,1139547611231772898),(758,4746638510286148794877766455779342),(759,1094503917570711699),(761,986395533261389980),(762,13429788193594314162220),(767,616566985757421332853243265200),(768,1058458625931436205),(771,75264524556531677361733805),(773,8892357580805304238225),(774,1044962122311319758),(775,1135039063399170220),(791,1008927826928795800),(793,9187564032778806075537),(799,581900735316453022437379367069),(800,6774948801943641015287354764525582),(801,1288072926217814033),(808,307042983687456028022492430370),(810,1040455772629491847),(811,1531950),(817,111527207249060129654824974),(818,111230030769548350676860982),(819,9335169527061702992077),(820,8523382168583667310797),(821,1135043461982617780),(832,14352107383980324208694),(836,4464621025927287545903),(839,11585037196439035723823),(840,995409880751382726),(845,896341132625372885811989012527),(848,1035953273050857666),(849,11585118260681968443421),(851,69823878815974173909311662),(852,626470506071744914045481230512),(854,34156102444244244965580829),(857,129207314800841),(858,76473561164692741804105885),(859,14351864145614343323654),(860,8486466158039661658246),(862,1022612225890252600466699935773),(863,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,34156139337725794375401519),(868,3514655),(869,3547451),(870,37782289463144991978414094),(871,2398342472749400956954),(872,616563963442885807079054393489),(873,3318029),(874,238046347968526),(875,1026942225035681934),(876,3514641),(877,3547409),(879,66499000698567076326113426),(880,3449113),(881,3514649),(882,3547417),(883,1753203),(884,1139547611231699154),(885,3416349),(886,9335147007963584798933),(887,5276061569846257901590),(888,3383583),(892,1288116358470615054),(893,3547423),(894,14499591230488700059682),(895,1085496717980688557),(896,500915584819737903047902408737638804979746),(897,14757935753601934344246),(899,16309330098),(900,3186983),(901,1053963273782313099),(903,3350823),(904,9187564043226314358990),(906,4169319980766740209695),(907,15053083658781287170102),(908,2398346971951317467174),(910,3481903),(912,3547439),(913,3186995),(916,3383607),(917,8855419042361449373723),(919,2398342468350616248334),(920,37781330205429361757511722),(923,5111761502066994175337067939487770),(924,626472924476817976968210743453),(925,9187564045425673273569),(931,8634062628076712550547),(932,3187043),(933,8966135553199758000274),(934,2398346977999168159767),(935,4746638510286148794878871739301968),(936,15052993570294320398402),(937,7160294778276284340555670570369083),(938,1508749307958968337),(939,3318087),(940,9298276039463033086162),(941,3252579),(942,2398324453953180459022),(943,11843296142911737389103),(945,309519165923762285324668370958),(947,3481935),(948,126458535796947),(951,282280555275775397087943393298),(952,15504023726),(954,2892119),(955,9335115465721481019580),(956,34155069282443883503075345),(957,32342160285471891861487630),(959,1121528814205984976),(961,1035908187906162790),(965,125359158288584),(966,1089996466230231208),(968,1080944184179867760),(969,1116972981198831736),(970,15705358563),(971,9335169526511208628397),(972,264946674421302480245042307086),(973,1080977166776803382),(974,27808651491859996669722653),(976,5132063721132041249219137427275970),(977,12322785372643577421855),(978,2973999),(979,2974043),(982,1585320401255915597),(984,8412701696994047139994),(985,596757225119548087985425981574),(987,24763965520),(988,950357939344203914),(990,11142342363015744405542),(991,262473513392659557448776220682),(992,1117024664487215302),(993,827020116169976890161529176111),(994,131956832125040),(995,1771099123350428106769),(996,11585118278274758623261),(997,37783211994004011390222362),(998,1026919683100868776),(999,3449209),(1000,1441187618846343197),(1002,132505983885488),(1003,1302574),(1005,41210997091623001750531784185324462136),(1006,4169450593402942357552),(1007,571966081251154743316013768764),(1008,7708172341677700124820318760296474),(1009,34156139337708199907377169),(1010,1288072926217846801),(1012,76473524293739636361691324),(1014,1139543211507310793),(1020,199027308986435),(1026,8782530966338704686193726175043598),(1032,8412701700842472407194),(1038,344407132494863230745301159405556894154950),(1042,15436283928),(1045,1022662088029662530512739385375),(1049,72846451628441024945823924),(1050,72846451628437176856469698),(1054,41875732783973082076774746991415951534),(1056,1058466322848489614),(1057,297137347494716231541116469282),(1062,11142342353119804121105),(1064,41875428490876228158232374968326684719),(1065,2398346971400487780369),(1066,3394610782210705539086),(1067,2842927),(1072,2398288421856552861713),(1074,1121524965713928361),(1077,1139535512979595432),(1084,9335151509363786129602),(1085,1441187618577842201),(1087,80273610948662),(1090,76471642491624498616574016),(1092,8486488679886492393677),(1094,1139547611231527100),(1095,2398324453952106733582),(1096,1040445322906624081),(1098,981864992377716826),(1099,12323321301549594304543),(1100,1008886590141939808),(1101,71032878431574496401514690),(1103,5132063720829625326867595944067266),(1104,1085494517279613073),(1105,133605831188693),(1107,133605831123122),(1108,9335151504415446753448),(1109,2951834876848101343246),(1111,2914918868503522131982),(1112,42041582022542434195056071352195342540),(1113,76167713706561583562072155),(1115,2951834874649078087697),(1116,111225787599529900205940815),(1118,9335079442970366541992),(1119,8892375604000712097986),(1120,60153936112347144619904715392758988847),(1121,601708682971515293573735243926),(1122,9335174030110165172429),(1123,114363102478351),(1124,508966138030718993),(1125,4169432588351288385583),(1126,1040445326933483655),(1127,136905372786883),(1128,74961702567078493942063151),(1129,76473450488742895968469198),(1130,1094495670428213395),(1136,34155069282443883503108113),(1144,8560329705974331457736),(1151,1121530463137374361),(1155,42041460300847410784164054476481880078),(1159,1139543211641249949),(1165,68916704772862491541774471),(1168,3357676757270472679438),(1172,91282533493061170858680334),(1183,614091710584585833374241325254),(1190,981868287690530839),(1191,9335137998015013953709),(1196,111225787599529898595065903),(1204,13577312604387052888081),(1207,623994626214580122774450634929),(1209,129206643695786),(1210,37783101309053562094215197),(1211,10551947481162623344671),(1212,15705227370),(1214,1032515441575152628214060523546),(1215,4612122917622981582870),(1216,9298167939323516395550),(1219,71637267482341324170477710),(1220,1085497266461343889),(1223,1085494517749383337),(1224,2914918868504595914774),(1226,1080987069696835665),(1231,616567588965839938867956891782),(1238,5111746643766496111482519551737903),(1239,601676641603635984366515249166),(1240,1135043452049530971),(1245,15705358442),(1247,15436824666),(1248,16644882646),(1253,15975173132048042156074),(1256,16644243480),(1257,41875550185329618828039415127968710686),(1259,104576031409769848825667615),(1260,1094502817254269082),(1261,12322934001327489499206),(1262,136355549855856),(1263,125358554357963),(1264,113813011112078),(1265,1288079525166702606),(1266,2031846),(1267,6862999541770848927915),(1268,37782289463144991978414102),(1269,1094498968694907027),(1270,100953939995946005991702542),(1271,1288079525166702614),(1272,1058459725644046478),(1273,626472924476817994562544238760),(1274,3547457),(1275,9335174030106943537182),(1276,157784281120816),(1277,8264979067335235330075),(1278,1094503917638443206),(1279,1026938926232256665),(1280,3383599),(1281,626470506330030860124707995828),(1282,194073399123990),(1283,4169401053256077271062),(1284,19261038672),(1285,3383611),(1286,42041886285923285565246572305038393518),(1287,8855148803293056737310),(1288,436893146400636950),(1289,4685801187413691864390696734933126),(1290,12765556771658043711519),(1291,4612122917623384465456),(1292,1094495670428688586),(1293,1026937277166174350),(1294,202864257859632),(1295,8412670175645416308881),(1296,68916594069877852527411339),(1297,37783101309046414865981457),(1298,1441214007528063023),(1299,8855419025868775497821),(1300,1734183115005848895502),(1301,1139547611231649965),(1302,136354475982944),(1303,193521630584849),(1304,16644694215),(1305,2031703),(1306,2031830),(1307,11142315338119512449038),(1308,8965991420966902775942),(1309,282280554095039643588122443794),(1310,8892195436922919960721),(1311,70730683825120790760251596),(1312,1771099123350428139534),(1313,1288059732078305294),(1314,1080959577744744497),(1315,139104596893867),(1316,37781330209935160945033242),(1317,109411771653779054783848495),(1318,1139543212648366288),(1319,2398328957552807952398),(1320,1771099121151404851214),(1321,1139547611231568050),(1322,2398346971950243561486),(1323,74051318646374554720133180),(1324,37783101309056311880015901),(1325,12952387614),(1326,11806479192865622122519),(1327,3514721),(1328,2892097),(1329,176478126571600),(1330,29319845686888028321480733),(1331,1116979029519302672),(1332,157786428899408),(1333,3121473),(1334,436899745752383536),(1335,3383643),(1336,109416937314146673645944930),(1337,67705454140998943064186894),(1338,3416379),(1339,37782510941167466200686609),(1340,309519165923766794971609792538),(1341,68917073748282960456048834),(1342,1040449725382910154),(1343,9335079445721964413122),(1344,990912328437964954),(1345,1139531116141191322),(1346,37781330205429360616488985),(1347,8412728724089973891266),(1348,878304192523108507),(1349,14765744323),(1350,9298276025712023183453),(1351,309514329630138465306879975449),(1352,16644685902),(1353,8855301933380122583070),(1354,14362869824),(1355,37782879758955350617096239),(1356,14362591262),(1357,13356510121307851415599),(1358,16913186940),(1359,9335079443522806939842),(1360,3416445),(1361,14315123807345938333762),(1362,8670996655768946180290),(1363,9298140911124588765262),(1364,1843353),(1365,16644292638),(1366,8855364983772758269967),(1367,14430003350),(1368,436893149622222862),(1369,16644571200),(1370,1589907020788990000),(1371,16644833376),(1372,15033172055),(1373,1139547611231699122),(1374,1094504467595583658),(1375,4543735157975533664551676160458777),(1376,3383631),(1377,2892111),(1378,3416411),(1379,968388282987126926),(1380,9298028305192797995054),(1381,1103515511516266616),(1382,47524951773489635795425003978667810847),(1383,1135009371148263485),(1384,1139543210634641553),(1385,1085494517078286505),(1386,1139544311152943261),(1387,1035945575462789254),(1388,8855365002463449587776),(1389,1134992872366907451),(1390,2398328957551734079502),(1391,563003284097794077),(1392,16309330130),(1393,132505111175335),(1394,8855274878243026100282),(1395,6530584301838933647389),(1396,76473450479738995382894798),(1397,8855446075509857976462),(1398,3481969),(1399,1135030266030686301),(1400,129206173802669),(1401,3579082731498116702239),(1402,3383659),(1403,1040445877024571527),(1404,777497073694557694128294322202),(1405,1441187618644942865),(1406,34156139382775536758947882),(1407,32644945174220211336216632),(1408,1121529913650462901),(1409,9187573052624592257192),(1410,1139547611231117459),(1411,69521647365576315467555010),(1412,8458366513103154531687713296842811),(1413,596756015640326154993389813899),(1414,626470506071704371203474423965),(1415,2170465435547780508135207559380998),(1416,12765628834750780792858),(1417,11142315338119445266446),(1418,2398346971951317467150),(1419,114363102060679),(1420,75264524642111067210186946),(1421,14698438810),(1422,175934544551992),(1423,1116976274834137143),(1424,2398346977998698528794),(1425,9150639005139001606187),(1426,837705268711596057),(1427,990912328639144095),(1428,1008893738242277440),(1429,8892357580805304344770),(1430,14020088509751603503133),(1431,1711498158918238268),(1432,1058466322848465038),(1433,129207784038539),(1434,1117014218254246094),(1435,9187564045975429071022),(1436,1116999922856960055),(1437,76472970792326687528386754),(1438,14362820723),(1439,3481963),(1440,139104060407989),(1441,614084152805609036579018039327),(1442,3416427),(1443,1121528813870399654),(1444,139102985756733),(1445,96723216019005593306497079),(1446,3579060207453001211918),(1447,117661570228358),(1448,2398346971400487747601),(1449,851278747542053002),(1450,8043645190834743615543),(1451,14020088508102268911676),(1452,981886976972283931),(1453,1094495120404332698),(1454,13577366650333239574576),(1455,1040449725315760270),(1456,1085491219147604166),(1457,7084252354570109820987),(1458,118211594215559),(1459,8412710711340798935190),(1460,125359158337730),(1461,936862535503962271),(1462,8966113033551817031834),(1463,626472924513724994056789401772),(1464,1139536064077643964),(1465,1026944424528675010),(1466,968389382498336903),(1467,1121521666641985730),(1468,1121528813870096557),(1469,1026942225236975816),(1470,1121524407836917814),(1471,136905573728361),(1472,139104060407869),(1473,16980476117),(1474,8634058125577939419334),(1475,1139539913039519898),(1476,8966153565948462940307),(1477,1094498968963555482),(1478,1116980126815584272),(1479,118211594494102),(1480,648548036309671951),(1481,783705503623798799),(1482,75264044972714807669571738),(1483,563003284097728541),(1484,19261038684),(1485,436899193714614294),(1486,120410617782426),(1487,26296350451642499535708185),(1488,3394610777814538117142),(1489,2213875024314985824270),(1491,127007620407462),(1492,1099011915513651410),(1493,1292566082363932698),(1494,5132066197314093006951665546838209),(1495,8634067138824709456076),(1496,1441220604597829661),(1497,1085497268072095913),(1498,3579082725451138416654),(1499,9187505489833350545562),(1500,13356005721448725102666),(1501,1121528813870252208),(1502,104576031414278396255133725),(1503,5132066197314092988935067343012024),(1504,7464521003396424265348751452274735),(1505,436893146400636942),(1506,436892596644823057),(1507,1288061931101593622),(1508,1040449725517127830),(1509,12765709902292852490266),(1510,114363102093451),(1511,1072086299601892661338254336017),(1512,436899747497394202),(1513,1139539913509396685),(1514,436893149622255686),(1515,1058460275534569670),(1516,13577312604388730871887),(1517,76473745663674071132070082),(1518,1441220604597829685),(1519,1288059732078313497),(1520,9298194926832661831741),(1521,1053962174002225353),(1522,136349642924089),(1523,15435980854),(1524,1121529911972421813),(1525,23624130657),(1526,1441255792191217711),(1527,616566985867709923647262564412),(1528,130306826453197),(1529,121509928083591),(1530,1441187618846277661),(1531,194065882890262),(1532,37782510941179012280967216),(1533,114363102478471),(1534,968389382498762887),(1535,1292583126337929242),(1536,1085491219147604103),(1537,1094503917571096746),(1538,9335151511563212128460),(1539,1585329197751697487),(1540,4169401026866388803598),(1541,111225344855148633803726895),(1542,190771777732688),(1543,76473561110659443088392348),(1544,508966138500882511),(1545,1044962121035858055),(1546,12322861933837510909966),(1547,579421832554398342737652990090),(1548,27649646684),(1549,436899747497394250),(1550,71032730763038616022532234),(1551,4612122900030191558685),(1552,1139547611231781084),(1553,129758143275051),(1554,94904624852840169098043423),(1555,1139544312226996437),(1556,12987588814960281649216),(1557,1058469622188753101),(1558,12765561280205473407007),(1559,1058466873409683661),(1560,76473561092630749182853276),(1561,9298276039463033012434),(1562,37782879876059934434238478),(1563,3579082724901046706193),(1564,1058472916629209118),(1565,1058466323049701515),(1566,193528878342224),(1567,594278926414552331282430550159),(1568,601710194387062244390360170690),(1569,123617277192009961460531234),(1570,1139544312227045589),(1571,626472924476854024459007885506),(1572,76473561164708137047490754),(1573,4612172457219889520669),(1574,15680295474736128606282),(1575,1062978718636040331),(1576,1630427866926506058),(1577,1058460275534078091),(1578,9003105606939157643476),(1581,8412683685340961161351),(1582,1121529913046376658),(1583,175933739245628),(1584,1884275),(1589,2951834876848101343249),(1590,4169319985712931749905),(1591,623997044324487282064988283088),(1592,1139540462862344379),(1593,5132046386646391757549858316468368),(1595,1884247),(1597,1002758937318736161087940681743),(1598,2398346976348290105366),(1599,1139544860908806301),(1600,9298240006267967611082),(1601,76171292834334579537576138),(1602,76171182131347190535807180),(1605,13577366650333239771216),(1606,116010960453811),(1607,5132066196407620016681475903127746),(1608,1022604971449958754996294475818),(1609,626472924476876542457144828104),(1611,1139543212648267957),(1612,118211594018951),(1614,37783101309046965024546833),(1616,21542740048),(1617,827042477460455760500823244872),(1618,16617053865335653605904364094353457167),(1619,9335079443521531822237),(1620,1121529913046393045),(1621,2744641),(1622,106393515834324201203572826),(1624,1085494518957547718),(1625,1085494518957662409),(1626,9187573052624927908041),(1628,132506990485703),(1629,139102986346675),(1630,1085495067505336465),(1631,623996742166823858302160109778),(1632,37782510941179011878084630),(1633,24361312348),(1634,711652314142883979),(1635,1094504467595583690),(1636,1139544311555875029),(1637,1044962121573015718),(1638,1139544311555596466),(1639,1085496717980950733),(1640,1040449725315375251),(1642,193521630584911),(1644,563013731606036540),(1646,436899745752383544),(1647,113808983597131),(1649,127008761258150),(1650,1139539913039519931),(1651,238054401105946),(1652,698111273925337110),(1654,193522435891229),(1655,3579082725447916797974),(1656,139104396075209),(1657,8929215044004330766538),(1658,777500098112323837167787278395),(1659,1080962878159519856),(1660,123315045737123898500644930),(1662,120960977158219),(1663,1094495119531794579),(1664,175934276116540),(1665,8412710713539151020189),(1666,1053944571010342955),(1668,106692315775975039995224123),(1669,1044962122310992040),(1670,1139544862318362829),(1671,616566985867709923647262564411),(1672,8523422700980246069390),(1673,1085496717980852429),(1674,75264635291046463315312792),(1675,1121521665970897090),(1676,1121523315976560841),(1678,1121521665232617625),(1680,1441220604597854264),(1682,1441220604597854256),(1683,1139547609687875765),(1686,1139539913106366621),(1687,7084346957107501006992),(1688,118211594469399),(1689,1121528812259319953),(1690,14020966716625669070901),(1691,97318457368710),(1692,1873559573903409231),(1694,950312853863882826),(1695,73753441131979050773602378),(1696,73450582456301171074187318),(1697,1562817794536857656),(1698,927828388281180175),(1699,1135039612953878729),(1700,1044962122311327951),(1702,129207314849999),(1705,8670987639222433071242),(1707,117269494144196338226946082),(1710,1008923428546789520),(1711,114363102224523),(1712,1058470171206344843),(1713,1040445877025063113),(1714,95668787273871),(1715,122407096840658888262115334),(1718,157240564899854),(1719,1288077325875011598),(1720,282280554205729115229634494482),(1721,9298244509318241714379),(1722,9187564043225576104141),(1723,5111783787106199801156788100366530),(1724,9335137998015148163266),(1726,571993285550277613113884500042),(1727,103916332540050),(1728,8412728729037172129949),(1729,3579078213603831447581),(1730,1441187618846318617),(1731,122105197422654854925770786),(1732,175934544551984),(1733,98967590600758),(1734,436899197137412125),(1735,123705594658846),(1736,16309305557),(1737,5111523776171343925250159546908719),(1738,133606435250389),(1739,932356186829086859),(1740,119861130453138),(1741,9335079445721964536002),(1742,123705594740790),(1743,120960977551507),(1744,1044962122311000233),(1746,70730204160228680669446282),(1747,508960089509019662),(1748,139102986313901),(1749,9298086833846011830353),(1750,932325396946477110),(1751,8634058125027780444298),(1752,601709892008019873495411949762),(1753,1121529913046163637),(1754,5866708692315268587574),(1755,1288079523287638030),(1757,626467483757186866425871523994),(1758,1414234198319259674),(1759,968388282986668167),(1761,1360178899908419598),(1762,1085481323207401670),(1763,38219199569457789008807764962986541190),(1766,69823878784448976383066262),(1767,873796744135131270),(1768,1094498968359354514),(1770,1094498968963571890),(1771,1094498968963571893),(1773,8966135553749580988562),(1774,1040455772025503878),(1775,1026919682631098536),(1777,510078447871619864547312492592),(1778,127007083511974),(1779,8966144560948835467414),(1780,1040455773166624934),(1781,8523413693780991524998),(1783,32342160285471893740576790),(1785,125908511481958),(1786,11806425149669825175577),(1787,1026938926702125198),(1788,1139539912234213546),(1789,1044962121573064870),(1790,1139531115805270173),(1792,127007486189734),(1794,129207784546474),(1796,15436611648),(1797,34155069304961331884171281),(1798,15436726350),(1799,15436873824),(1800,1855545175393927247),(1801,16108011632),(1804,1753191),(1805,1884374),(1808,14631485530),(1809,1661890389269217327),(1810,15436333086),(1811,16913318012),(1813,126457662333006),(1814,7600923336362504347663),(1815,9187564043226314031272),(1816,106113140523062),(1817,8707655880860848537617),(1820,1094503917571063974),(1821,1094503917638443174),(1822,1139539913509134509),(1823,8892357563211104788625),(1824,15369650290),(1825,72846340947976033335263408),(1829,2914878330610391531537),(1830,37782510941167466737557529),(1831,12322906976431257542670),(1832,1139547611231781052),(1834,8855491084563197567006),(1835,1139547611231772903),(1837,1058466873409249419),(1840,1121528814205984944),(1842,1139547610761617589),(1844,10604142622),(1846,34156139337732942140547119),(1848,990912328639144093),(1850,9187505489283326247058),(1851,1271288134118283426971757827006145081196797986),(1852,104576695564622343550132250),(1853,13355929156955920621615),(1855,133606435250377),(1856,869293696008462390),(1858,1121523315976298665),(1860,614090803705735664516096958635),(1861,65894353330339971014918343),(1862,76170370064718250629636177),(1863,8412728729038447370434),(1864,123159665287320),(1866,9298276039463032750258),(1868,596757225045819665082477830289),(1869,5111761502069282085085689812615227),(1871,16175112368),(1872,4612194984015662907421),(1874,9150666051479267508390),(1875,8707921672960638042284),(1876,73450951463264431780536494),(1879,1116991675178483832),(1880,8671005660219421343883),(1882,13355924648408021327914),(1883,711653963477475462),(1884,37783211917454912755327005),(1885,8412728729038178762909),(1886,124806650757288),(1887,1026919682631073959),(1889,9150566931049000927325),(1891,37783101309056312685486140),(1892,1012654900665982928595003260938),(1893,990912328102273181),(1894,8634121186418619629703),(1895,8855148803289835233310),(1896,1040418382992457758),(1897,8855419025868774957083),(1899,963853886832238615),(1901,2031858),(1903,16644964464),(1904,117657944973335),(1905,100953939941839588544659470),(1906,27505239328232134907518990),(1907,1035926881885814886),(1909,27505239328232134907518993),(1912,1085495067438088337),(1913,8855491120847081283680),(1916,12322780866295170981919),(1918,1139544311555645621),(1919,1441214007528095791),(1920,1441187618913443865),(1921,2914801762269296582678),(1922,1288072927291629590),(1923,2398328957001978265617),(1925,792357796103220073476047437872),(1926,15436218384),(1928,138555110088899),(1930,1288055334031802385),(1932,122408351372412926619615298),(1933,1058470171944280203),(1934,222109000056931),(1937,16644784218),(1938,1094495670428459155),(1939,16913465468),(1943,32342344752912628957028366),(1944,8560329705971848167591),(1945,1058466322915647623),(1946,4612231007314788229180),(1947,1085496716705767594),(1948,16644276252),(1949,1121530463808970936),(1950,9187573052624927580329),(1953,72846304049984285953097870),(1954,1085497267669303441),(1955,1292568831210217497),(1956,3579082731498989117471),(1957,616566985867709923647262564381),(1958,1049400842094247953),(1960,73450656238788712510881960),(1961,3579078225698459213853),(1964,2398346975798534291481),(1965,129357461045743320324849679),(1966,12765583798204147130397),(1967,15571148995),(1968,1103507265045233832),(1970,4612122917624860860447),(1971,2914842299064660647967),(1973,9298212975316300472413),(1974,71032804635587153011163306),(1975,5050916749743348250800121921994896),(1976,626468692683038006252437831874),(1978,8043645193034236928064),(1979,9335174030110903369933),(1980,12765628834200420605963),(1981,1288061931101593614),(1986,9335169500120178032760),(1987,9335151511563211907253),(1988,74962256293718159831400582),(1989,981883686357368922),(1990,8855491099955487432747),(1991,129207985717422),(1992,136351924568119),(1993,16644522042),(1994,9150566947541339070491),(1995,864778550166159376),(1996,1288055334031769617),(1997,9298239962829606887517),(1999,138553901891708),(2000,8043708236831480209423),(2001,940910601039015841510602686524),(2003,76473450479738993235148974),(2004,309519165554827403298573901846),(2006,9298140900131283918875),(2008,1117015866649149592),(2011,9298212957725321977899),(2012,1067474072664383642),(2013,9187505493132153839819),(2014,136355548913776),(2015,1058470170803527819),(2016,74961665925842512922214550),(2017,8523422700980582080654),(2018,9298244509318174482601),(2019,71637488870292356540752070),(2020,596757829619378413292138127536),(2022,13826056343),(2023,581900130890490747562029564038),(2028,9150512881256066572303),(2031,193522435891291),(2032,15237573604870793191453),(2034,1117016415599001616),(2035,2312459644815663563120083932143647),(2036,614090803558139176332473483398),(2037,235852828254287),(2039,1058466873409659027),(2040,100949475383920686996774982),(2041,1139544310817661106),(2042,1139531116342124698),(2046,614091710621479301175191879814),(2047,72846193301955953345216706),(2048,7084401006901038776476),(2049,133605830647955),(2050,1085496716705276043),(2051,3579082724898160984081),(2053,13577312604388730609711),(2056,8412728727938667241675),(2057,13960339651),(2059,4169432579004432842769),(2060,13355924648406880313391),(2061,1040449725517127703),(2062,70730683838633239379574991),(2064,8966171583096624423118),(2065,114852565058373786924490781),(2066,136904567160984),(2070,76171514199766513923932334),(2072,6862837375893064073265),(2073,460557220555862572927285731382),(2074,16309051578),(2076,1058470171273437386),(2078,15436562490),(2079,16644915306),(2080,12765561280206010277919),(2085,510089329237041093083081957424),(2086,1135044009724444696),(2089,106113408614416),(2090,1035926881885814839),(2091,1581102),(2093,1085496717645291693),(2096,8966086009753687195827),(2097,29319845736435871566487583),(2099,777458686794466667999950790679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fc0ef8c9904e1 0x143c47184a90e16 0x1a7434f85cf0a46 0x23cc51a89e50d0e) (w 0xaec05c80cb00ee 0x23bc391807501ba 0xa4c17886bf0dfa 0xacc1658273051a)) (q (w 0x34941bf82070416 0x2a8439e831d0636 0x1bcc3788a75158a 0x239c43e807102ca) (w 0x5cc34b85cd062a 0x592038c33910a6 0xce403882c70e9a 0x4fc0a18dda80e3))) (q (q (w 0x3b7a03acde71186 0x3841bf8df50fb6 0x279433c80dd0cfe 0x1d203bc6731256) (w 0x37433f80e102da 0x19cc4da89e50cf2 0x3ce4029896a8187 0x5d46888ab7100e)) (q (w 0x3fc0b7818102fa 0x26d44f2867f01c2 0xdcc48880c31e46 0xdbc495837502e6) (w 0x81c60140538ce6 0x28dc12b83ff138e 0x201c7ec8281182a 0x25ac4f2867901ba)))) (q (q (q (w 0x3d745c640fb8ce6 0x15e46c88fc10932 0x29c2b283731222 0x3c9c17488c0814f) (w 0x17d207fca9704aa 0xa0c3d78d57056a 0x3fc11c875b0e92 0x2c8c75a8a4b0aee)) (q (w 0x1eb407d80a7138e 0x22b44d989e50cfa 0x282c500892b1e46 0x1cf457a8a6f1582) (w 0xbec03b874514be 0x24441b7837502e6 0x25ac029882d06e6 0x38406180270ce6))) (q (q (w 0x29e33c80dd0cfe 0x271c59188d101fd 0x280449580c31e46 0x1dc39e8af51416) (w 0xdbc1ba817305f6 0x14c41683731222 0x338c7b640fb8ce6 0x293c12b81cd040e)) (q (w 0x6144038fd90502 0x2adc07d85791b22 0x34444b58027014e 0x19e406e867f01c2) (w 0x30c4da895313ca 0x1dc39e8a011256 0xdbc1ba817305f6 0x14c41683731222))))) (q (q (q (q (w 0x137c6e840a78ce6 0xffc5af40fb9bba 0x2c8c75a85d712d6 0x3ec2ba8579138e) (w 0x38405381050206 0x279433c80dd0cfe 0x1cf457a80c31e46 0xdd40b982fb00ee)) (q (w 0x20b41b9891106de 0xc62053c67300a6 0xa0c1748edf0fb6 0x271c5918a3704b6) (w 0x19e406e867f01c2 0x24ac0b9891113ca 0x61428040c38ce6 0x1a9c0178e7f013e))) (q (q (w 0x30c2bc8b331b22 0x280450580a700e6 0x20b417d80770e7a 0xdbc488817300a6) (w 0x19fc070837306ea 0x26d44f2867901ba 0x298469040538ce6 0x19cc029887480ef)) (q (w 0x186c0f78258813f 0x5c45db40a7850a 0x3f7a061c4a900ea 0x3ad43d480ff94be) (w 0x26b2085c575041a 0x5cc54b810b1652 0x13ac223837306ea 0x140c139867f01c2)))) (q (q (q (w 0x42c1ba902c8217 0x2b2443d892c8217 0x1e144fa8ac10f86 0x9cc6d5856d0f1e) (w 0x40b42ba885082fb 0xab414f892d02e6 0x42c41789a302fa 0x184418a85cd0802)) (q (w 0x154c13984f309d6 0x3742238503004e 0x38427784e50cf2 0x20f2085c0530cfe) (w 0x15e468b83751602 0x5f646789c91372 0x38ec1ba83db1a6d 0x285c492418193fa))) (q (q (w 0xa8c00d421f9336 0x5f410f8fc505c2 0x140c01385530216 0x9cc27284ef09d6) (w 0x37402985b70302 0x111c33f80e10cf2 0x262c4d480c28037 0x12a457080c28217)) (q (w 0xa7c52f8cac8187 0x2a5c69281730e8a 0x3e2a0bec273123a 0x5f47e282e10546) (w 0x9c4c185531326 0x111c00d810b0186 0x60427284ef09d6 0x19e406e80530b6e)))))) (q (q (q (q (q (w 0x85a00dc67f01c2 0x412c2db8fc505c2 0x22fc4ad855312da 0x233c4b0895d0186) (w 0x9cc27284ef09d6 0x345a061c5b70302 0x42e4678d751be6 0x25840bec5df1a2d)) (q (w 0x5f2061c8cf0186 0x30c00d817d9d3e 0x19fc070867d0216 0x14c467867901ba) (w 0x14e467817c8037 0x30e75f8ebd168d 0x25ba085c31506ed 0x154c2bc810b05c2))) (q (q (w 0x16dc4678771117e 0x6c02984ef09ca 0x19fc070867901ba 0x5f679885a48217) (w 0x38402985b70216 0x98c2d4410b8cfe 0xb64324818189b2 0x4094061865d1e76)) (q (w 0x42c14d8297053a 0x3842db805309e6 0x42e33c80dd0cfe 0x146c5b985230ab9) (w 0x4ac52f8f23173a 0x34940388745022e 0x26d44a9867f01c2 0x132c3f442178ce6)))) (q (q (q (w 0x19241608d7f1976 0x24ac10b8f271596 0xa5c14e88071d5e 0x19fc070829f0536) (w 0x21d418a867901ba 0x9cc00d86730216 0x1fa4265835e842f 0xaa415183851d5e)) (q (w 0xe2c559421f86ee 0x38410f8f27152e 0x271c139801b0cfe 0x3742bc810b02e6) (w 0x87e33983150cf2 0x6046fb861f0a5d 0x4ac0388f2704ce 0x24ac254863d1e46))) (q (q (w 0xa7c14e8217100e 0x21d433f80e1043e 0x15e44e389b50036 0x19cc085867901ba) (w 0x187c66583ba8303 0x3fcc3308b411a1a 0xa6c13188bd1d5e 0x85e6d489b512a6)) (q (w 0xddc154835f1d5d 0xeea10fcda9042e 0x81c5918e051b22 0x8e665989b512a6) (w 0x3abc7758dd71e45 0xab415482a3100e 0x3c9c11c87311566 0x37433f80e1043e))))) (q (q (q (q (w 0x42c43a83150cf2 0x604139801b0ce6 0x2a7c3ac421f82e6 0x132c35342398952) (w 0x37410f8239004e 0x42c4da89530cf2 0x3840c08cb30ce6 0x188c132421f8cfe)) (q (w 0x8e61ea8d491bd2 0x85c16383391e4d 0x8e44b580270fca 0x24ac6eb8f230256) (w 0xa5c14e88071d5e 0x60410f829f0536 0x19e406e867f01c2 0x6c339810b10ea))) (q (q (w 0x85e19c82c68303 0x292210fc193156d 0x85c4f782eb05ce 0xdb449582398672) (w 0x19cc43a8f230256 0x9560858f270036 0x201c19882c70fc9 0x24ac3018ad10d62)) (q (w 0x954664836d0776 0x26d44a9867901ba 0x19fc0708cb30302 0x42c43a8f230256) (w 0x3e1212ac01b0ce6 0xeec30186b11766 0x26d44a98cc906ee 0x87c76142579966)))) (q (q (q (w 0x3c8c3398855151a 0x364461984991e4e 0x3c8c095867901ba 0x6c43a81730112) (w 0x87e085867312d6 0x21d4095821713c5 0x3c9c10f86731256 0x9540b9808904ae)) (q (w 0x37433f80e112d6 0x21d479183150cf2 0x87e00d86730216 0x37ac6b2803118b5) (w 0x330455b42559bd2 0x344422f848301ca 0x26d400d887508b6 0x3841ea86730216))) (q (q (w 0x42c791826f0cfe 0x9960f983ba84af 0x95c7938cc904de 0x35246f485bb04aa) (w 0x19e406e821f07aa 0x19cc08589b512a6 0x87e33f80e11966 0x12a46ed90030a35)) (q (w 0x37433f80e1043e 0x18a210fc3150cf2 0x2ebc2ce89df17e2 0x34466884e12042) (w 0x12a428c851b0af2 0x277c5f8862a84af 0xaee28c9021175e 0x117c163ca11156d))))))) (q (q (q (q (q (q (w 0x39415d8b171e86 0x1e4c64c83db09c2 0x146c385811704ae 0x21d433f80e10952) (w 0x3742bc8673136a 0x2a3467742578cf2 0x120c30e8ab71706 0x254c43a845f1656)) (q (w 0x15e47e48673136a 0x3c8c095867901ba 0x21d40c0821f04ae 0x38400d86730216) (w 0x3f1c31442bb8cfe 0xcec55b81f508aa 0xf545e480e50576 0x3742bc867f01c2))) (q (q (w 0x95c791812b0cf2 0x42c43a8181043e 0x284215dc01b0ce6 0x139c41682c981d6) (w 0x2adc33f80e10ce6 0x31ac403860b0922 0x4ac4da895308be 0xaec4b5840110ea)) (q (w 0x19e406e8579138e 0x87c12b8f230ce6 0xb3e085801b0302 0x3c8a169c1810c59) (w 0x60410f825713de 0x6c339810b10ea 0xc1e2f4862a85ab 0xb543798b4514e2)))) (q (q (q (w 0xb4c2ce84e101ca 0x19fc07082bb059e 0x19e406e85790aea 0x6c0c0821f04ae) (w 0x182c18342bb8216 0x1f459f880714e2 0x10044eb89210efa 0x26d44a98875088e)) (q (w 0x19cc2bc89c70aea 0x60410f82571e46 0x128c24c810b0036 0x37433f80e10576) (w 0x1cc49042cf8cf2 0x2cac7ff845b07fe 0x128c167896b07aa 0x95c79182bb0932))) (q (q (w 0x37433f80e1043e 0x254c00d88750cf2 0x604339810b136a 0x407473f878a8037) (w 0x2da401383d508aa 0x6c0c082b0843f 0x6e339810b12a6 0x269c085c4ef1a05)) (q (w 0x2c243c341819286 0x15a415dc5b304af 0x13ac5ed89991386 0x250c4d383150302) (w 0x148c00d89e50cfa 0x19e406e867f01c2 0xb3e54b89228303 0x19f414b82a302e6))))) (q (q (q (q (w 0x3c3214bc2730036 0x22c0b9886d14ee 0xb040d780950126 0x192c4e182971dce) (w 0x26fc4dd87950dd2 0x26641588b690dae 0x170c68b8bf309d6 0x9c4a188bf0d1a)) (q (w 0x269c33c80dd0302 0x19fc07084ef0cfa 0x89a169c01b13ca 0x3cdc82d8261189e) (w 0x1e2c158843f05a6 0xc545b484ef1a2e 0x279433e8943134e 0x3840c080270036))) (q (q (w 0xb4e33c80dd0cfe 0x24a216acbf31a2d 0x21b40b9904110ae 0x9cc0398093012a) (w 0x3cdc5bd87d508b2 0x1e0c5858d5f0776 0x12b42518b2b05aa 0x26fc01382d30932)) (q (w 0x19fc07085230302 0x269c18a867901ba 0x6c4f2867d1286 0x21b413b81728303) (w 0x26fc04980951376 0x286422c8f0d1e6e 0x11e420680631abe 0x19e406e867f01c2)))) (q (q (q (w 0x19f400d89a51282 0x38468b80410302 0x19f44a189a70cfe 0x345a020c01b13ca) (w 0x89a031c943134e 0x17e42b8862b04c2 0x9de23c8f370816 0x5c0b982a9059d)) (q (w 0x18b43d9827304ce 0x193432282c10d1a 0x2fec22c8783095a 0x270c23c89a708aa) (w 0xebc0c083b50aa6 0x18c13b87951376 0x38418a80410cfa 0x279433c80dd0cfe))) (q (q (w 0x197469f40178036 0x18ac29482971dce 0x35cc21a89bf0b86 0x270c00b83ff0812) (w 0x26641d783b50aa6 0x26ec0c0847909d6 0x19f403182770f2a 0x38418a89e50082)) (q (w 0x6c33c80dd0cfe 0x19340698b88802f 0x2b3443640419ba2 0x1e3c49186fb06de) (w 0x266418a8fdf142e 0x37427285531386 0x38427781810cf2 0x6c33e89e50cfe)))))) (q (q (q (q (q (w 0x30bc4df406384e6 0x1894349868d00c6 0x1043ca85f90c56 0x5c18a867901ba) (w 0x13ac4a189a71a2e 0x27940c0867f01c2 0x89a031c67d0036 0x17e42f1837500aa)) (q (w 0x100409589bb10da 0xc5460d8bd107fe 0x269c68b801712c6 0x26fc29484991286) (w 0x154c4e180630952 0x13bc33c80dd09ca 0x19fc07084eb1332 0x19f400d89e50302))) (q (q (w 0x19fc27980e080ab 0x337214bc01b13ca 0x13ac4cc833905ee 0x28ac4e1867f01c2) (w 0x3744f2818100aa 0xa5c412867d0cf2 0xdbc49142a98036 0x266429482a9059f)) (q (w 0x270c33f80e109d6 0x27940c080551456 0x6c33e867901ba 0x38425480628553) (w 0x18e33c80dd0cfe 0x6c03182a9137d 0x26ec1ff85708553 0x21b40758def1742)))) (q (q (q (w 0x18c4df85290552 0x28ac4e18297104a 0x384275899900aa 0x279433c80dd0cfe) (w 0x6c00b89630302 0x4ac5e240558cfa 0x3c34275899912c6 0x279400b84e50c16)) (q (w 0x269c02a867f01c2 0x18e00d867d1286 0xb3c14bc3391e01 0x270c2b6878f13ea) (w 0x13bc2798553104a 0x117c0c0806310da 0x19f402a84eb1332 0x37400d89e509ca))) (q (q (w 0x18e33f80e10cf2 0x182c0318495137d 0x5c02a84eb09ca 0x6c4f289a71286) (w 0x37433f80e10cfa 0xaec2b340178cf2 0x270c50c85230a92 0x269c68b8bdb081e)) (q (w 0x19f44b184691286 0x1043ca80171c26 0x37418a89e50952 0x266433f80e10cf2) (w 0x95c676401b8cfa 0x286468188470b66 0x345c5ed84091386 0x279418a801b09de))))) (q (q (q (q (w 0x19fc0708943134e 0x19f44cc867901ba 0x279433f80e109d6 0x16cc35e8e108037) (w 0x19e406e867d108e 0x14a400b8e13062a 0x21b40bc801b137e 0x27d414b8923151e)) (q (w 0x26fc29485670f1e 0x5c70984690036 0x2094275899912c6 0x19fc07089e509e6) (w 0x5e42d940418cfa 0x21b4020864f0d3e 0xc5414b8923151e 0x1e3c4fa84f3104a))) (q (q (w 0x14a42b387871542 0x384c234801b137e 0x13ac4cc8963002e 0x19f433f80e113ca) (w 0x191c16f90608083 0x30443ca85ad0dd2 0xae432c85e90bfa 0x26640208e271842)) (q (w 0x258c01384eb1a2e 0x19e406e867f01c2 0x279400b8e13062a 0x6c33e8943134e) (w 0x191c2568d7e8083 0x89a02ac6590dd2 0x313c36b87530136 0x148c21c8ca70ad2)))) (q (q (q (w 0x17f457885e31842 0xcc402a87950816 0x10400d89bf062a 0x13bc33c80dd0cb2) (w 0x269c33f80e11a2e 0x1064f2867d1286 0x10415c8ca7181d 0x19fc07084ef09ca)) (q (w 0x6c33e8943134e 0x279433c80dd0cb2 0x13ac4cc40418aca 0x279433f80e10082) (w 0x3ac4f740418cfa 0x18c1b7886c80c7 0x27d437d82971246 0x13cc2b488250f1e))) (q (q (w 0x38427589990a52 0x6c4df89e50cfe 0x6e33e80411386 0x6a2020c1031791) (w 0x20020c0c20d1d6a 0x3e840c0896500fe 0xc6c090880a8303 0xdfc1718b5505ee)) (q (w 0x2b6c3c789f50d96 0x5c5778e9b0ad2 0x158457a869a84af 0xa5e2b483610f0a) (w 0x30441418de312b5 0x16b414b8a271eea 0xdd42f482df02e6 0x196461082b91862)))))))) (q (q (q (q (q (q (q (w 0x5c18a802704ae 0x58404f84f309d6 0x15d41b7867f01c2 0x6c33c80dd0af2) (w 0x6c42568040852f 0x16247e180970126 0x40c0a081b08083 0x12a403a8b9d020a)) (q (w 0xb9478540758b12 0x2bd40c084cf146e 0x1e3c3c289f50e42 0xc544ca84430ada) (w 0x18644e24181802e 0x17a457a8aed1cf6 0x15b461087850f12 0x5dc4ca84430302))) (q (q (w 0x13ac00b837502e6 0xa5c2bc857506de 0x162468b8075004e 0x27c2728041073a) (w 0x19fc070801b02c2 0x20220c0c67901ba 0x34841c189cf0526 0x209c64e87e6852f)) (q (w 0xa5c17b8829105e 0x26c7e14297802e 0x15415c42a99be6 0x13ac0bb825680ab) (w 0x3840b0809f09e6 0x373212bc36f0cfe 0x376c09f8ae10206 0x6fc68542bb8952)))) (q (q (q (w 0x381432e868d13ce 0x3e3c24d8ba90c9a 0x12b46f586e904ae 0x58404f800b0032) (w 0x6c0c082bb06ea 0x38433c80dd062a 0x1a341e242cf8cfe 0xb4e6e884d90b46)) (q (w 0x95a16acdf30d4d 0x9c02a82cf05a6 0x19f4272837505aa 0x27c0c0801b0576) (w 0x19e406e831502c2 0x342a12bc67f01c2 0x89c5d481bf0d1a 0x345c00884ad1c0a))) (q (q (w 0x89e7c782d3206a 0xa5c4968bc11249 0x1e244fa8aed044e 0x95c4ca856d0f1e) (w 0xaec16a802700aa 0xdbc0c0837502e6 0xc5433c80dd0cfa 0x13cc275801b002e)) (q (w 0x3840b0809f09ca 0x63c48f41818cfe 0x1ff43d589f51bea 0x268c4d68a230976) (w 0xb544ae802700aa 0x2674272867d02e6 0x266c2798821002e 0xc5400d82bb1306))))) (q (q (q (q (w 0x13ac0c0867901ba 0x19fc0708161013e 0x1ff464e8b2884af 0x312c4228177132a) (w 0x93c02a89a3078e 0x260c12b82a9004e 0x19e406e867d0576 0x2674272801b062a)) (q (w 0x27c275899b002e 0x60433f80e102c2 0x37d41b7891e84af 0x8342eb87ab13ea) (w 0x1d4127837502e6 0x266c12b85750082 0x139400d867901ba 0x13cc4108017133a))) (q (q (w 0x60449e89971a2e 0x27c33f80e109d6 0xdd4113418182c2 0x19fc07081810af2) (w 0x6c18a867901ba 0x9920c0c161013e 0x1382113c3d51be6 0x1914324859d01a6)) (q (w 0x1f1a12bc68d049f 0x9cc1584265850a 0xffc2918bb4852f 0x1462154c5210a36) (w 0x1bc41ff8785187a 0xaa408b81671156 0xaee1e68dc48553 0x5aa167c47717ad)))) (q (q (q (w 0x28da0b5c1a70256 0x13ac4e841a78886 0x18ac4fa8c5e85a7 0x48428685e90f02) (w 0xb7e19c85311896 0x2c2a171c3290d61 0x2dac0ce43078762 0x333c6d84329853a)) (q (w 0xa7c778435f8af2 0xe1671c80dc86c3 0xf1e29285271545 0x37224ac88d01b9) (w 0x375406e44bb8bca 0x36e06d80dc897f 0x133e3f7807d11bd 0x137e403807d12d5))) (q (q (w 0x235a286c53f1161 0x38433f8979041a 0x14be2c78f608a4f 0x15fa2aec0eb05a5) (w 0x15862db902d05c2 0x24c22b3c64d01b9 0x15de1cb839916c2 0x3e1a2c7c18710b1)) (q (w 0x310406e45b38cc2 0x173e52980dc8b87 0x3b5a2f2c0271841 0xbec5d8455d8aba) (w 0x14362a8850c8beb 0x190a30bc0730d99 0xc7a30ec46b14d2 0x2af406e461f85d2)))))) (q (q (q (q (q (w 0x189e2bc8b008c47 0x372254c4a901b9 0xb0406e42bf857e 0x18a632e80dc8583) (w 0x372323c64701b9 0x192406e46458c8a 0x15e62bc80dc8c93 0x15fa325ca3901b9)) (q (w 0x18f406e457f8c62 0x12d631884b48c7b 0x372326c65901b9 0x128c06e46598cbe) (w 0x129625280dc8947 0x12da253c4a701b9 0x12bc06e44b78c62 0x12b625680dc895f))) (q (q (w 0x37232dc65b01b9 0x2d6c06e42c38586 0x15f6318857c8cbb 0x37232fcb8b01b9) (w 0x308406e46619866 0x1a1e62280dc8d0b 0x372349c6ed01b9 0x332406e469b997e)) (q (w 0x1aee4fe80dc8d3f 0x37236ec8a301b9 0x309c06e46ed914e 0x1c1665480dc8dfb) (w 0x372391ccb501b9 0x2f6c06e4727998e 0x1d2667a80dc8e5b 0x3723a6c63119e5)))) (q (q (q (w 0x315406e47539926 0x1d6e67f80dc8eb3 0x3723b8c6310f41 0x364406e47a1927e) (w 0x1ebe6ca80dc8f5b 0x3723d9c8d501b9 0x375c06e47c39bb6 0xf161e280dc8f8f)) (q (w 0x3723eacc8301b9 0x350406e47d99b66 0x1f9e55d80dc8fb7 0x3723fece9501b9) (w 0x37c06e43dd87ba 0x200672880dc81bf 0x372405cccd01b9 0x8b406e483d9e22))) (q (q (w 0x21165f480dc845b 0x372193c32701b9 0x311c06e48479ba2 0x215e4ec80dc90a3) (w 0x372439cde701b9 0xae406e48759dfa 0x1ce639c80dc8573 0x37243dcea901b9)) (q (w 0x395c06e474b8e96 0x228e60180dc911b 0x372453cf2501b9 0x18c43c648b19e7a) (w 0x17162e280dc8f1b 0x199a45ecff301b9 0x3ff406e46678c62 0x230e80180dc9183))))) (q (q (q (q (w 0x372468c6311db5 0x408406e4027804e 0x248e50c80dc91ab 0x37235ec6bd01b9) (w 0x3d4406e4929a06a 0x157e2af80dc9257 0x372374c6e901b9 0x154c06e454d8a9a)) (q (w 0x24c64cf80dc8aa7 0x37249fce3b01b9 0x27406e42e185c2 0x130e26180dc813b) (w 0x8ba4a1c97d01b9 0x141406e422f8c62 0x1c1e38380dc8a0b 0x12ca4b0cc5d01b9))) (q (q (w 0x28ac06e44b38c62 0x25f658280dc92c7 0x372110c22101b9 0x2b5406e499596da) (w 0x26664f980dc932f 0x3724cfc9eb01b9 0x18c450645118a22 0x3600680dc8c63)) (q (w 0x3724d3c9af01b9 0x87c06e49a99606 0x1fa63f480dc843f 0x37202ac05501b9) (w 0x39fc06e45578aae 0x26be5df80dc935b 0x3722f7c5ef01b9 0x126c06e424f849e)))) (q (q (q (w 0x10602080dc8937 0x37207dc0fb01b9 0x1d406e427f84fe 0x127624e80dc80eb) (w 0x3724dacbad01b9 0x130406e425784ae 0x119623280dc8983 0x3721afc35f01b9)) (q (w 0x179406e45b38b66 0x37631380dc8bcb 0x1752313c0191a2d 0xb344d045d58f4e) (w 0x10862548420859b 0x484298834106a1 0xd941218d8a86a3 0x1e9e81688d08a63))) (q (q (w 0x17724dcc49913ad 0x177609083370a56 0x1ad230cc7010c31 0x3fc446f46b58c12) (w 0x2362380c8ed11de 0x5cc1fe89c386d6 0x270a4e8c0371393 0x23bc4e888ed2046)) (q (w 0x2da447a8c610efe 0x23a446e8d17087e 0x1e1c550878f13ea 0x239429188370ad2) (w 0x94c75a49d189d6 0xf9c31b83750a2e 0x2ef40118c1b10b2 0x23b43808ee30802))))))) (q (q (q (q (q (q (w 0x29bc56088db10fa 0x19d42b4878515ea 0x8e47788df08d2 0x81c0f383ef1385) (w 0x18042f181730f1a 0x23bc46f8023006e 0x318433a877f14fa 0x27442a38e6511c6)) (q (w 0x15a43c789f50e42 0x13ac21f843311ca 0x23745b485231a2e 0xde468883711d2) (w 0xd2c29c8bef18c1 0x13642d18c6083cf 0x1ac43578bf10d1a 0x237468b8ce50afe))) (q (q (w 0x29f4630425391d2 0x1a9447782b711be 0xade301843b086a 0x31841ed81dd0b51) (w 0x362c15b86ab0d1a 0xdac46c825306b6 0x5cc255841110fe 0x345c69384eb11ca)) (q (w 0x23ba129c8e911ba 0x3bfc13982b78bbe 0xcc41a988d914da 0xfbe2b4878f13ea) (w 0x10ec21a8a7d0045 0xfbc35885fd0c06 0x94c471852b18c2 0x345c1b88173006e)))) (q (q (q (w 0x13ac47288e911ba 0xe2c46c4023906e 0x345c47781e70bbe 0x23d463088e911ba) (w 0x20dc27588e50046 0x33b43c789f51392 0x13ac472802311ea 0x8e4688371106e)) (q (w 0x15fc3018b3718c1 0x237a01bc8f511a2 0x45c52f8a8319aa 0x360c590874511c6) (w 0xdc47782831dfe 0x23d446b8837066e 0xde0b980231a0a 0x2394129c4eb11a1))) (q (q (w 0x1dc201bc03707df 0x10461da83af09d6 0x238c52f81211eb5 0x103c4778cd51b4e) (w 0x25cc52688df07fe 0x90c3468df90bc6 0x2d0435886ab06d2 0xcdc46885fd06f2)) (q (w 0xada121c8d7106e 0x29b463082730506 0x239446882430a46 0x23a40b980370822) (w 0x235c41b833711ba 0x67a01bc8f50046 0x13cc2b2837906ea 0xde01b83ef11a2))))) (q (q (q (q (w 0x23744748d1711a1 0x2d5c08f87be8487 0xc6418d82830512 0x18d447786cb1542) (w 0x79c3c787870ca6 0x23446768cd903e2 0x239c29c8adf172e 0x8c46b8837066e)) (q (w 0xde1f78243006e 0x39ea0f3c3af1f61 0x90e57a8c911692 0xcc408b8fb90d61) (w 0x90c31c8319063e 0x33543c787850d96 0x5cc16a8d0511be 0x23744748a9f06da))) (q (q (w 0x23b433a8c6111ae 0xd0475042438afe 0x235c12188f50633 0x239401b88d90046) (w 0x237468b883704a6 0x234427784e511d2 0xa74816424391da 0xb521f7c03d0bbe)) (q (w 0x237c7e18de904de 0x23bc12188e30d5a 0x235c476857f07de 0x20dc12988e50046) (w 0x139447488dd1a2e 0x318401b88d911a2 0x308c18842438cea 0x1e143658a6f063e)))) (q (q (q (w 0x14ac31d85690f1e 0x238a188c1211b1a 0x17f41b683110c62 0xdc46c802311ae) (w 0x345c41b825311ca 0x90c47488dd11a2 0xc461b788588487 0x336436586350d46)) (q (w 0xd0467685390f1e 0x235c41b824311ea 0x239401b88d90046 0x13143a6402384a6) (w 0x8c37340378a32 0x234427586e68047 0x9cc14482b68487 0x20dc2918a6484a7))) (q (q (w 0x3b650480ec856f 0xeec2718d790925 0xfdc2548431175e 0xacc32443ef9246) (w 0x236417d80ba8823 0x236417d8d208927 0x174434c868a8957 0x1eac3e988f50a12)) (q (w 0x2f3c2d68c7f0f02 0x22d42d485750c7a 0x235c04c802d005e 0x1264256892110fe) (w 0x1cc46d887d11ce 0xa4c7e488ee805b 0x13840728add04e6 0x404420688e3005a)))))) (q (q (q (q (q (w 0x29f4476885907fe 0x11dc5eb807302f6 0x2dcc75d84e31f86 0x28c40c988d905f6) (w 0x23a451a89e511a2 0x23cc0c887ef11ba 0x2a449189ec805b 0x18ac08884350bf2)) (q (w 0x9cc37087670912 0x2b7437a86f711de 0x21642678643025a 0x1fbc46c82fb02f6) (w 0xb446f88130322 0x237475d8b730486 0x64c0728a3511d2 0x1e62054ca3509c2))) (q (q (w 0x32ac25e412d80fe 0x1e8423682931dc6 0x142646f88e911de 0x20ac771846708a1) (w 0x2f3c39e80e90ed6 0x22d41408afb1e0e 0x100449088d706e2 0x236c43e88e711da)) (q (w 0x97c697446791be 0x17e47028ae30c56 0x14242338579070a 0x15cc0c988d905f6) (w 0x204c0c887ef099e 0x19bc4f28a33005a 0x23a446e8b7311e6 0x12a4471849909d2)))) (q (q (q (w 0x363c51a82430152 0x236417d8b1c8153 0x22d45e789c288cf 0x21644f188d706e2) (w 0x11443b586fb02f6 0x1fbc46d887d11ce 0x100405483bd0322 0x363a284c02d11be)) (q (w 0x1c2c43f407d80fa 0x23b428488e30f66 0x23a446e8ebb0486 0x2a41ed807d09b2) (w 0xb446f8a3513ca 0x405a03ec1910fde 0x236417d8e330b5a 0xd8c12f8da111de))) (q (q (w 0x1ac429883270406 0x1a6c70289970bfa 0x136403e85791856 0x3aec27484e30152) (w 0x23a451a89e516e6 0x237c0c887ef11ba 0x28d203ec243005a 0x16dc33240a9966a)) (q (w 0x368426942038b5a 0x1a346b08c1d0816 0xf1432d8a870776 0x97e27c80dd0af2) (w 0x45c0958a8111c5 0x1cf46c482b8864f 0x59403886f111ea 0x64c46c8293064e))))) (q (q (q (q (w 0x13ec2758b7701de 0x5ec42c88dd11d2 0x23bc0c887ef0486 0x13e46c0825f11da) (w 0x90c46b88dd11d2 0x13a62758e1a84bf 0x3bc3bc425f84be 0xae40c684eb0662)) (q (w 0x150467e45098aaa 0x4ac56088e3089a 0x3494470873d022e 0x11b40bd88590672) (w 0x142447a45178526 0x90c0bd88590a2e 0xae2284c1910fde 0x14246ce451786c6))) (q (q (w 0x5ec42c8191099e 0x235c477825f11be 0x23641788adc84bf 0x18a417080ef1e76) (w 0x9cc0fc8d8b09f6 0x13d407b85a91c86 0xef41e188eb16fa 0x184442c88dd11d2)) (q (w 0x1cf462f40f781c2 0x386c37883390bbe 0x36042a9864311ea 0x13e45bb84f501de) (w 0x1fbc46e88e909f6 0x90c46f88590322 0x97c46b88d902f6 0x19a1e1c4eb0326)))) (q (q (q (w 0x23d403888ed09d6 0x13d42b78553064e 0x64c46c84f916ee 0x6443f7825f0786) (w 0x5ec42c88dd11d2 0xb212fc8d70486 0x97c519402d831a 0x63412f807c864f)) (q (w 0xf0e0c6807c84bf 0x3b2c1a7800111c5 0xc0417e83ff0466 0x2bec4308ef916a2) (w 0x21f44738371116a 0x236412f83150296 0x1bc439e88130326 0x1fbc32186f70ece))) (q (q (w 0x3dc070818d01de 0x133c12183c309d6 0x237c0bd88590322 0x18f45f840f78ade) (w 0x1dfc8168f3b11c6 0x23d41788e1b0002 0x384077806715ba 0x13d42b782810aa6)) (q (w 0x2e4c27c84eb16ee 0x3dc2418371116a 0x216446e88e90786 0x90c12f831502f6) (w 0x23640c681910fde 0x18fc47640f78326 0x430c88e30bd6 0x22d442688f50466))))))))) (q (q (q (q (q (q (q (q (w 0xdc4576871d0572 0x1bdc19882d109f2 0x5a452a8add0cf6 0x216446e88e910fa) (w 0x90c12f831502f6 0x64c46c88ef0526 0xb434181910fde 0x13ac07080ef01ee)) (q (w 0xb41b88b93031a 0x5ec42c819104be 0x3bc3aa402d8ade 0x39c41ff84a9089a) (w 0x193403e444d9d96 0x634121825f18fe 0xf0e27583c280fb 0x238c03e800111e9))) (q (q (w 0x97c18a8243089a 0x11b442c84cf0326 0x3dc477802d11be 0xf0c07081910fde) (w 0xb62b7818d02f6 0x28d203ec4e913c9 0xb1207bcb7716e6 0xf0e65d86af0642)) (q (w 0x1aa2226c0171f25 0x71c4b18801048e 0x32e465842478c0a 0x14c608088988a13) (w 0x154e00480151425 0x27922aac3f31bc9 0x23a42a3856f8936 0x34c439457391ba)))) (q (q (q (w 0x34e3e184bf1186 0x2e7447488dd0d41 0x38fc05b46018952 0x11a423588ef0fde) (w 0xb8c5ce460591d2 0x2dcc330853d17e2 0x1eb425f84a909d6 0xfec2d389e485c7)) (q (w 0xb8c3d686e90a02 0x1f6c080803111ba 0x23a4069851b028e 0x33b229ec4a909c2) (w 0x216429e88f517ee 0x146c5938837022e 0x12a427080e51ce2 0x23a406982e311ca))) (q (q (w 0x23745ca453d91ba 0x67a31bc8e90952 0xa426780b71d02 0x39403984e116ea) (w 0x1bc442c816502ce 0x13cc2b487850286 0x158c3ed84390882 0x18dc08b813d028e)) (q (w 0x34c3e384a90cc2 0x1b74291856511d2 0x1e3c6738b66833f 0x23940cf85690a8e) (w 0x23740a1885905c6 0x148c47480d30952 0xcc2d38600833f 0x23a4439885716ca))))) (q (q (q (q (w 0x154c30044418952 0x2e74220887f06e2 0x34c25f82c30952 0x67a161c6dd11d2) (w 0x2f520cfc2c3022e 0x237c47284370c0a 0x1eb417189df0776 0x13041e983d70052)) (q (w 0xffc0a383bd0fb6 0x67c491851b0a7a 0x237425f87c701a6 0x33ba014c4a911d2) (w 0x23d4477853908d2 0x159428086850efe 0x17d446c419f90b2 0x119c35842c386d6))) (q (q (w 0x1cf416188f518e2 0x239427581650de2 0x13840728101033e 0x10c446f879507b6) (w 0xed45f88409081e 0x45c4918029075e 0x216473888370a36 0x2bda0cfc4a9164e)) (q (w 0x45c2bc8baf03ea 0x33b447a41f58a36 0x1bc447787851af2 0x237c45a8f05140e) (w 0x7d43ca841506e2 0x1304491802901ca 0x2c9c42c8e71106e 0x67c5b988e50952)))) (q (q (q (w 0x22ba0cfc8dd11d2 0x237c1b888b51a8a 0x67c2708b75077a 0x248c1ff8b2710b2) (w 0x67e254851b022e 0x237427083db160d 0x248c01484a911d2 0x23741c2889a8587)) (q (w 0xcc5b2892311d2 0x23ba171c4a90586 0x79c46f877f19aa 0x1e540fa8af717e2) (w 0x1e14508845f05c6 0x59401686f111ca 0x40408288590dbe 0x13040cf82c301ca))) (q (q (w 0x146c08b80290016 0x1a0c381419f8952 0x184c34541f589a2 0x2bd43e7844b0ba2) (w 0x1f4439e87411582 0x10bc47284ed05f6 0x236447781f511e6 0x22d4003836d0c4a)) (q (w 0x16746a28083010e 0xf7c47688af0b22 0x2fc4204840f11be 0x193c26689df0776) (w 0x20dc32483bd07e6 0x35c46b885909c2 0x229c09f80d10f66 0x17c0cf887f0172)))))) (q (q (q (q (q (w 0x248c28d83ff022e 0x23a446e88db10fa 0x1e01485750952 0x336418d864f0821) (w 0x17e47a88d70682 0x9f40aecd4502b9 0x33bc69888df077a 0x45c02f814310b2)) (q (w 0x2a7c3c58837132a 0x11a429184a91a06 0x239466a878f0d96 0x237447480071d1e) (w 0x2d94766414391be 0x22d20cfc1470362 0x1d5c1ba88d9068e 0x24651810706d6))) (q (q (w 0x67c32e842107fe 0x15cc3ca87470b22 0x21f4473814b0ac6 0x11a4265802909a2) (w 0x1e14560878f13ea 0x237474788e519aa 0x13c41fd83e311be 0xebc5b384ef11e6)) (q (w 0x23a425480070286 0x2ee42b788ec833f 0x4f447a865d07fe 0x15d40cf88370a96) (w 0x33543c28af50052 0x237c46e8e8f11ca 0x13bc4748007075e 0x15e4476419f8286)))) (q (q (q (w 0x15d447a8bb913ca 0xdd445a41f591de 0x2f1c2eb8859041a 0x152c2b9883711da) (w 0x1bec014857503ea 0x33543c28af50f1e 0x237c46e8e8f11ca 0xebc5b380e509de)) (q (w 0x23a425480070286 0x67e477819f11ae 0x45c677817110b1 0x3940cf83ff132a) (w 0x11a40a183af16ce 0x239429184a911de 0x237447480071d1e 0x2b9c46c414391be))) (q (q (w 0x4cc1b788370562 0x1c74788e50a46 0x20da0b8c8dd11d2 0x2d9c2a4854700be) (w 0x5c442c816501ca 0x1b2c37d84a9022e 0x3a3c47285690f1e 0x1c29188dd11d2)) (q (w 0x12ac47a405f91ae 0x20dc3f7854b197a 0x5c62918bc7186e 0xac446c82730979) (w 0x27fc0b8885906de 0x2e7407283ff1a2e 0x17c42b88730cba 0x27d45b484a911ae))))) (q (q (q (q (w 0x23942b4878f0df6 0x148c46e88e91d1e 0x17e0a188df000e 0x1243f78cbd0925) (w 0x204c0b28c3702d2 0x21cc68b89ff01ca 0xffc28a843310ae 0x2da446d887d11ce)) (q (w 0x1e3c37286fb13ea 0x23a474788e50ad2 0x237c003852311ba 0x50c02f837310b2) (w 0x45c0ae81668287 0xdcc42c8143132a 0x15a43c786fb00be 0x23744748e8f11ca))) (q (q (w 0x1be202fc0070a46 0x21cc0d880e50206 0x1bec0148515082e 0x3a3c47285690f1e) (w 0x1c29188dd11d2 0x50e260807300be 0x59c0d8813f10b1 0x50c32e8117179a)) (q (w 0xa436b80730982 0x15a43c786fb16d2 0x23744748e8f11ca 0x1e02f80070a46) (w 0x65c41b8e0b0fdd 0x1c70c4029805a 0x1f5425d8a3480bf 0x1343b08407084a)))) (q (q (q (w 0x276c227801f07fe 0x1c28188db10fa 0x15e423486110b9a 0x1363c28cd4803f) (w 0x17c475801f1582 0x1bf428483ba803f 0x17e2bc8ccf0bee 0x1c47488dd06bd)) (q (w 0x33c44284143888e 0x50c70d415d8bee 0x384079801f11de 0x1e5c11b401f800e) (w 0x14fc358805f02ba 0x35c4351405f8bee 0x1cf43e8805f11ea 0x9cc143828d14ea))) (q (q (w 0x1f9439786f30de2 0x6643f784cf11b2 0x23a446e88e7032e 0x3cc0b080ef088e) (w 0x20dc08c800701c2 0x23ba02fc8d7005a 0x7c472805f0052 0x1c0b080ef11ae)) (q (w 0x1c26a80e0803f 0x1a5c3d3401f803e 0x382014c57f11de 0x237433b88d11a2e) (w 0x2314333405f91d2 0x7dc168834e8287 0x289477f88cb0476 0x1e3c4fa84691816))))))) (q (q (q (q (q (q (w 0x5c666a878915da 0x237416a86310afd 0x1b9c02f83b511d2 0x67e630867511ea) (w 0x17f472d8d2d062d 0x2f0a0fac559081e 0x1ec442c8d45022e 0x23620fbc8e91bfa)) (q (w 0xcc41b18cd50026 0x10d43bf86b111de 0x2cda009c5590862 0x7dc23488ef0c06) (w 0x237c0fa857f0026 0x23940118c61033e 0x22d402f83af0486 0x3b8a009c8d111ea))) (q (q (w 0x11ac03f856d1586 0x31842c882d511be 0x23ba0cfc8b50afe 0x15b4517845f083a) (w 0xa041c0874514be 0x362c198836311b2 0x17f46968b410d62 0x22d41da819f0ab2)) (q (w 0x1dfc630419f91ea 0x239423488ef0c06 0x7d622f805f0486 0x7de33a82d518c1) (w 0xed420582378afe 0x29f45f3423b80be 0x117c0fa88df0476 0x7d647a86e711a2)))) (q (q (q (w 0x7dc1ea8bd70afd 0x7de63083b5143e 0x237c4bb81771cd1 0x15b43c786fb03ee) (w 0x23440cf87ef03ea 0x237446b801311c6 0x22d412188e511d2 0x4e373805f0046)) (q (w 0x21f447381711385 0x8dc46f4171862a 0xed458688ef02e2 0x22d447483af11ba) (w 0x1b9c0a5824311ca 0x4c1ae86b10bfa 0x17c47a80230ab2 0x1fc390815e8027))) (q (q (w 0x15b43f7878f0f0a 0x9cc3bf845f0916 0x35d42ef85f911be 0x23944778b7d0052) (w 0x4c45a805f0486 0x384630867511a2 0xa0c40240298cee 0x5dc46c88591a8a)) (q (w 0x236c43e88e7031e 0x57e66a878f088e 0x11c03584fd014d 0x2b460a83ed0be2) (w 0xa14464807f0156 0x2bb40af87ef0af6 0x1e2439086db1582 0x11a466a878f0f0a))))) (q (q (q (q (w 0x90c47280230296 0x4c45a805f084a 0x4e01488d10d06 0x16b43908dc31bf5) (w 0x28bc2bd82850f1e 0x3f0c0fb80730fde 0x90c47288e911ba 0x318445a805f076a)) (q (w 0xa6014867701c2 0x4e014801311bd 0x4a014c29f0bbd 0xa43f7404786e2) (w 0x237c234846b11de 0x29e0c487ee80d7 0x18ec09c8b490635 0x1e3c365850f085e))) (q (q (w 0x1e24576878514de 0x36f42f1413999aa 0x100447685fd0d62 0xf1c47a813907fe) (w 0x236c47385230a52 0x33543c786cb11ae 0xc7c11982148273 0x4104588863b0636)) (q (w 0x1adc36087130272 0x1e1407386cb14de 0x11a466a8a110f1e 0x21c041802911de) (w 0x1cc7e188df099e 0xed447488db10fa 0x13cc4098c610256 0x216402388d70dce)))) (q (q (q (w 0x90c472805f04a2 0x2447e141398026 0x11a423988df0fde 0x3f7c47a8f7711de) (w 0x2f0c378845f0f0a 0x4ac630813913c6 0xed412188e511d2 0x235c42c801300be)) (q (w 0x1aa09cc6e7008e 0x2362035c45f0cd2 0x23d4139829d1a4a 0x8c2a481430bbe) (w 0x23620a1c01300be 0x4a0a5cd2506da 0x17ac102415f86da 0x2a843c48aed1172))) (q (q (w 0x2cbc22241718f0e 0x23b4027840f0c6a 0x1fbc037817111ce 0x3484147829305e2) (w 0x57c46c8d850672 0x204c12888f50296 0x1b2c011854909e6 0x19a446f87871542)) (q (w 0x1e3c4fa814311de 0x4c373806b0ada 0x318412188e500be 0x11c46b813911c6) (w 0x5a407482a0809f 0x1bc05b80731786 0xa4c12987ef0d7e 0xdfc1c0830104e6)))))) (q (q (q (q (q (w 0x1bec46d887d11ce 0x15b43c789f51b0a 0x1014304878c80df 0xfc03783310d62) (w 0x23a42bf82791d0a 0x1524279881310b2 0x27d40a188ef0046 0x17c035856d0f1e)) (q (w 0x11c46b824311ca 0x1b9c027836d11b2 0x4c630813911c6 0xe9c0ac8444807f) (w 0xfc5c3840f0bfa 0x17c0118549009e 0x362a01fc13911c6 0x1ddc26c83670426))) (q (q (w 0x23a446e8b411676 0x1cc10385d8809f 0x2f0c18e887f04e6 0x45c09d8d250672) (w 0xdb44088d9f11b2 0x1e3c36589f511d2 0x10c402788f50ada 0x3184035803f0876)) (q (w 0x4c1d7824311ca 0x152402388d710b2 0x4e4471805f0046 0x4a011c8d10dce) (w 0x2682009c02306ea 0x2d40364023951a 0x2b3c5b1892c807f 0x13e33c88e8808f)))) (q (q (q (w 0x16241b88d0b20a9 0x71c0e481c30b16 0x3234720405f91d2 0x301a035c1c90e0e) (w 0x13c035406d8a46 0x1504545404f80be 0x28847ff405f9512 0x2b72035c04f060e)) (q (w 0x4ac5ff406f84e6 0x12941dd40b793de 0x2c5c0f9857f174e 0xac2d5839b1662) (w 0x2b3c47b4139809e 0x4e470d4047808e 0x35408480330062 0x108c1c28e1a8273))) (q (q (w 0xcc018800908ba 0xed425b81090056 0x136c06a81390962 0x35600d903c8067) (w 0xca084cb5f18c1 0x2964496403382da 0x247c492892711ee 0x1dd426b41399076)) (q (w 0x1a2447941438ada 0x5663b48e1a8297 0x13c26e84e71435 0x235c66088f482bf) (w 0x5b642c88e511c6 0x345a0cfc4b5004d 0x13c41941c3809e 0x13c1dd41c79a26))))) (q (q (q (q (w 0x7d60278a7e8393 0x2a7a0fbc04f13fd 0x13c5434205809e 0x8de0278b72842b) (w 0x2dda11dc04f1435 0x13c34d4253809e 0xa360278c6e850f 0x35da14ec04f1891)) (q (w 0x13c64742b1809e 0xb8e027872c8587 0x1d4a183c04f16d1 0x13c6814317809e) (w 0xd3e0278878868f 0x1e821b3c04f1a39 0x13c65343a7809e 0xf4e0278c5a8777))) (q (q (w 0xfc21efc04f1a21 0x13c3e643ed809e 0xfce0278b3a87e3 0x29ea1fdc04f1b75) (w 0x13c5954407809e 0x10760278e748823 0x390a219c04f0f15 0x13c5b84441809e)) (q (w 0x112e0278850888b 0x1ce2227c04f10e5 0x13c6ef445d809e 0x122e0278fc288cf) (w 0x227a249c04f0f61 0x13c7ff44ab809e 0x12de0278fba896b 0x366a25dc04f2021)))) (q (q (q (w 0x13c74c44cd809e 0x136e027853a89af 0x1b4226ec04f0c15 0x13c48344fd809e) (w 0x143e027892a8a13 0x157a28ac04f1039 0x13c36b453b809e 0x14fe0278a1e8a7b)) (q (w 0xa9a184c04f0611 0x13c6bc42a7809e 0x15260278f708a83 0x3afa2a9c04f1235) (w 0x13c050455f809e 0x15be02786a68143 0x8822b9c04f130d 0x13c2ff4221809e))) (q (q (w 0x162602789988af7 0x22fa2c5c04f1619 0x13c39d459d809e 0x19e02780668b4f) (w 0x322ecc04f1069 0x13c501400d809e 0x87e027821e8be3 0x2c622fac04f135d)) (q (w 0x13c24d45ff809e 0x95602782548937 0x1722061c04f0185 0x13c13f45c9809e) (w 0x1276027849c84ff 0x26d2300c04f1549 0x13c0854605809e 0x1436027850c8217)))))))) (q (q (q (q (q (w 0x189a1afc04f06bd 0x13c1f74609809e 0x3de02780f687df 0x3a3a069c04f01a5) (w 0x13c0ae460b809e 0x57621c83b8809f 0x24f40e18ab912e1 0xee615c8801087e)) (q (w 0x10ac08783eb0221 0x10ae621837e87d7 0x184e42e8a930701 0x1c342cb82ed03b1) (w 0x9406081ed0d82 0x59c056861b0346 0x1b6c576825902d2 0x1e3c3c487210df6))) (q (q (w 0x2aa012c285145e 0x2134022871f0db2 0x116142820f1482 0x1c7c055ca5f145d) (w 0x28941728004815b 0xdac48a86890b2e 0xe843a287bb0c36 0x23e405583a3073e)) (q (w 0x940568a3704b2 0x160398045050a 0x245451282e711b5 0x175c10688f906d6) (w 0x2d14364873d02d2 0xe4438d871f1402 0xbb446d4025872a 0x2b7417288da808b)))) (q (q (q (w 0x9641b58915008a 0x960128a3711f2 0x1164a884f31031 0x1bec0b4867301d6) (w 0x2b633f89330f56 0x94141836b1229 0xcc44008950804b 0x27d41bf86790ce6)) (q (w 0xbcc4978ef90ed6 0x9ec3fa86511312 0xe441c782730502 0x25542f488870742) (w 0x223c02241ed9292 0x24540f680458ce6 0x82433f893306d6 0xe541c885d7004a))) (q (q (w 0x7b62e680ad0ff2 0x11633f80451265 0x40b4730856112dd 0x964339895084b3) (w 0x19f44a08045122a 0x944a485e904a2 0x1a5c2e680ad0ff2 0x19fc499402583da)) (q (w 0xdc400b88f8808b 0x9cc044802483db 0x24cc1b9805310be 0x19cc33f88f912a2) (w 0x24bc0f68173002e 0xa166ba81c2804b 0x19cc33f89511266 0x126a012c025071a))))) (q (q (q (w 0x12d2176c5791a26 0xe4450a439f9a9a 0xf541cf43a18726 0x14a460d439f882a) (w 0x16dc0be80528747 0x19fc2bc89511266 0x944a286790ce6 0x196c0e4402583da)) (q (w 0x158633e894083db 0xd1430c4025804a 0x1ed41c083830412 0x1eac57a89f51396) (w 0xe541c88bb90bd6 0x944a48283110e 0x70a312c6730cfa 0x18944aa8627892a))) (q (w 0x19cc4a88915071a 0x8b2318c67f1266 0x173c2df84d90192 0xd6c1ab83210442) (w 0x32431289548193 0x25044a889330c62 0x245433e86730cfe 0x6258cf2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084261361771176714298),(1,4036862325767564787853464871448049601174822926),(2,354085007338062996816653443089),(3,120410952581174),(6,76472675576862014193336434),(9,942134),(11,16173719607),(13,15435522103),(15,581898014015454879361710415895),(17,9298276029017134923869),(18,16173785143),(19,995415378846400626),(20,9187564043224904753297),(22,15100780598),(23,127008760782983),(25,14161666199),(26,1085481322133446801),(27,990912328907702387),(28,1292595219824869423),(29,37222603098597377640277616519279640711),(30,139104932995265),(31,1080978822420406449),(32,69823841872944780985753714),(33,14362820694),(34,14361845815),(35,1135012671697158205),(37,1771099123350428106766),(38,226506979418191),(39,76473745654670720167854194),(40,136904701403248),(41,1121528813870309552),(42,76473745587108479151587442),(47,8302021228702559617179),(49,10551947470167238500377),(50,15436316700),(51,75264524660117768198791362),(52,9887873682463994781706),(53,72845713686610036628406411),(54,1585388572453380175),(55,6530440166857366487054),(56,37782879758955349006303249),(58,69823841890960828628459634),(59,1589839392301080632),(60,869296992395149340),(62,1884385),(64,122406174417886809864421391),(70,1040445877024596103),(78,571995099381985655736910594162),(79,16643448862),(80,72845602992627647052497039),(81,8707921672962785788108),(82,74961665925842512251117703),(83,86321930878992),(84,136354274689230),(85,235852828254225),(86,1634843502066262030),(88,126453636219014),(89,8043618172539943247899),(91,3357676757270472679446),(93,3568508561317665513108070039277691316413317130),(95,6855736722358226218545315873767449),(97,9187564043223227007144),(99,52174511276858908223245567086349860904),(100,76473745609623726764548210),(102,7084261361771176714269),(103,616566985868110797346587410584),(105,1017933926738903154),(106,15436562487),(109,1032479775902164654429017956383),(110,1121525515335147634),(111,1099002568590942322),(112,1753174),(113,6775072593529606585026371066912782),(118,29319661219454987001913369),(119,117658348617751),(123,15101165762),(125,4685796232327918636607165634232434),(127,235853633560667),(132,968387732895285363),(133,9187473964635958821021),(134,34154552733061479466672142),(137,1855545173246148655),(138,2973983),(150,264946674421302480245042307089),(151,2914878327861679611935),(152,15771877406),(154,5050891984292105296092227779297334),(156,5111761502069503382960881009295424),(161,3579060208552580268054),(165,74957570217160815873015855),(166,176479200354383),(170,2312459644815663473045342135771150),(171,13893132430),(172,15436832979),(173,8634058098081557733406),(174,9298244509318241820877),(175,968387729607024782),(181,18943669410329915171187442776237326350),(182,623989487689348250317785317398),(184,7160307139843803676287237167374396),(185,1425454),(190,1044962122311016622),(191,86447346399161059162128475),(192,10670792759),(207,66801195282514881545879698),(211,747788326361744865268194467854),(212,896344759624742151614636867626),(213,873790146729820294),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(217,111234457600773039487164461),(219,14905419600110310195234),(220,873791246241448070),(221,76171182131329593450250374),(222,873797843311214726),(225,136903627735234),(227,1085496717980836020),(228,116561924391106),(229,123323420671525002857275458),(232,2089335797133173826439968242941962),(234,4612231007314721120316),(235,1080947480969355321),(236,10847144912192706764806),(240,95668787273862),(241,126455112851590),(242,10552519497145680912398),(243,136354475909272),(244,37783101309053562094321711),(246,9187582042779671871602),(247,1621361843598065703),(249,113813212414094),(250,1139534415615557826),(251,118211191783577),(254,72846525446946367144100034),(257,911199133143534076117038268470),(258,1139532216458084546),(265,1121523314097250473),(266,1013426478418354370),(267,10588994084000791715866),(269,1950094376806309911),(271,8523391177432659148914),(272,9335173996571838972018),(275,571993285735001815661434486886),(276,1053937981860438154),(277,1058470171138973835),(278,1139547610493157490),(279,9335038907277064642675),(283,123709488201922),(284,37782289463144991911305242),(285,116562125701262),(286,1040455772226838663),(287,117570471175457090184601610),(289,1843315),(291,76473745654661922396938354),(292,1121528813870252205),(294,8080642292017880490119),(295,73753072219680453824766066),(297,136904298823874),(298,8523413693780991525032),(299,75264229494198740293148786),(300,623997044324496290913711562926),(303,123707541659702),(304,71335294263840300300902575),(306,4169175852932669816849),(315,8892389103253648261258),(316,1040455773166362759),(318,508960089508986894),(319,76473192180276620386910322),(322,9187564043225576104130),(323,76171477279255118197964914),(326,76171514199766513923891408),(331,132505983795249),(334,9335151509363584729282),(336,117570471193471488694116358),(339,1058470171944542347),(340,66196436693305054948745230),(344,623997044324487271618218393794),(346,11585118260682304167978),(347,547216649050131726051156869168),(348,1139547609687883890),(349,1085494517682487497),(350,11289920815357093109778),(351,102816485367922),(352,99517816004722),(353,626472924366164548418442690754),(354,102266662445202),(355,9150593910859014291478),(356,3579028668508493004825),(358,9150593986731289845789),(359,1058469621383405766),(361,123709487775768),(362,69823804979456633566773350),(363,9335174030110903509197),(367,596749967690269139898234003485),(368,1121523863517569138),(369,9335174018015201607794),(374,8892389116447922077810),(380,1117024661869035577),(381,136352327991353),(385,23878683279856727799078929),(386,4464548965583463874585),(387,14832771266),(388,69823546711526053099217038),(390,34155733486830477375823897),(392,12952453150),(395,76473745654661923538010226),(396,4612194984015662899229),(402,9335156003616356540603),(403,1013412181276549174),(404,4888575760105759737261835827740816),(413,1085495068646301872),(419,995415927595483293),(423,1139544861982728386),(424,940939013525403961419945697309),(426,9335038907827223019674),(428,157788307988571),(431,596758131850837819999169036402),(432,1085495067438080145),(435,136902889455769),(445,72543814313632103021019278),(446,8855419053355559501905),(450,1058472919313989746),(463,72846451641947976141234370),(464,1558295503346032671),(465,563003285842837578),(466,19940793260979432362414474015183011874),(467,74962256311735308865028210),(470,10551893424772149927961),(473,118210990121095),(475,1139544861915750605),(476,9335174020762168082528),(477,1139532215182966941),(479,16617114724944771795730637837180223498),(480,37782879903088132489469969),(481,1139544860908740754),(482,1121530463406276722),(483,117269494288334069109948482),(484,86447051251253678101356591),(487,1085481323139809415),(489,968387729405624455),(494,71032952232058840738758770),(495,1040449725315334286),(496,71032878391039350506381512),(501,3122240456194974104802940117469849163925635078),(502,8080606260471344087182),(503,626464158879123516821025079410),(504,98968060395688),(505,9335038905077705801922),(508,1117024664621293736),(509,76473081472792229632860314),(510,11806479219254303776797),(514,9335174029561348718773),(515,8302030249097497796802),(520,1085484072456282306),(526,1121516168144322706),(527,981897982156300426),(528,70730241089747271422132338),(529,1053962173263995018),(531,1630361895557537869),(532,129206173704365),(533,1012731670813146649329471389730),(534,1139539913509404845),(535,508960089509019718),(537,14832722120),(542,7120952172541395591190),(544,8892375602350840627376),(545,1080969473349263407),(546,139102248255676),(549,76473745632143924662911090),(550,136355616604215),(551,986406526230118514),(558,76473745442975696809074802),(562,121510330515570),(563,98967590625448),(567,13577312602188029632529),(574,623994323613861535828511416337),(578,1013423729169260689),(581,1040449725651345550),(582,1121528812326477993),(583,1085494517279621265),(585,986399382491603098),(586,1139547608681250930),(587,1080987069898653840),(589,1058472919716872306),(590,39050514751310129287283688011530821746),(591,12470512451469814947858),(593,118211795902578),(594,120410819158130),(595,117112149532786),(596,120410953375858),(597,626472622171585114112280559810),(598,118211661160562),(599,120410684416114),(600,981902380739747986),(601,8080637785666051260531),(602,8892285520462017511618),(603,1121520016971915467),(605,1013430327111704779),(606,1441288230401482800),(607,1017933926738837618),(608,986406525491798130),(609,5111783787106199814656589785342066),(612,1103511116020621519),(614,1139534415615680706),(615,927820691699654671),(617,1058470170803470504),(619,72846340934458086419456145),(621,1013431426891710658),(622,1085484072456175761),(623,9150512881256066441231),(628,16711991521),(638,75264155635160452834017425),(642,1139531116543623282),(644,5131994389537595341754876398133262),(646,76473192207307015183794383),(647,8043744285425212391538),(648,623995533130323776481479319666),(649,1753143),(650,42041886290876859221802490538449584326),(651,9335174018563480723570),(655,2535581007247792759327058047754287),(659,1053959973031501867),(662,122407429003680743806222365),(663,134702188298408),(664,67707778687504694805348448),(669,616562451916671906465533198450),(670,121509995208846),(671,954878033860771985),(672,1139543212648136898),(676,76473229078270016700874946),(678,1139547610023698546),(679,7870515857365382719099762832277538),(681,7933054828628583522439),(682,15503794342),(683,1139527816330846322),(685,9187564039927309656240),(686,1013393482733314071),(687,98967590600871),(688,15435587639),(691,124258908258418),(695,8523413693781327339694),(696,1085496716772851885),(697,8744711567872341065870),(699,132506252238926),(700,129208120270962),(701,75264524556531128277156016),(702,15436898419),(703,15705333875),(704,34156102444244795526864922),(707,237502901002331),(708,76473745587108476802629746),(709,76473450376141908490027165),(710,7674777888649368551563),(711,123708010577950),(714,31738103154494604124217358),(718,1085495068377809090),(720,124807925784691),(723,1121528814138876129),(729,9335133493863415980146),(730,13282196222757367775272),(737,584378731457993026648455790706),(738,5132066192176010650078611258933362),(739,126456722808896),(740,5030634339535196750062413703332034),(741,1117024664621220021),(743,1139547609016713330),(746,1562808451506716714),(748,8892389109850986635458),(750,29319808793399880902328349),(751,1121528813870227632),(752,8670987641972487217325),(754,76473745632143375913828466),(758,4746638510286148794877766455779342),(759,1058472916428152946),(760,76473450479738995181469876),(761,986395533261389980),(762,626472923665098192828168077426),(767,9187564043225978699970),(768,1058466322848514242),(770,626472923812690165313912184946),(771,75264524556531677361733805),(772,136903627735187),(773,1013431426891833538),(774,1044962122311319758),(775,1135039063399170220),(777,96722920871103714099167262),(779,43223710147104724562149407),(780,61146921975065661993044060364001869858),(782,3579082724898160951313),(783,11584821020907001929754),(785,1062978720179241074),(786,7084391956263154933807),(787,9335174015814769016946),(788,136905640812658),(791,1008927826928795800),(793,9187564032778806075537),(798,134705409843314),(800,6774948801943641015287354764525582),(801,1288072926217814033),(802,134155586912370),(803,134155586650226),(804,134154512908402),(805,7158178972145177116786),(806,139104933027954),(810,1040455772629491847),(811,1531950),(812,139104664330354),(813,136905641074802),(814,986406529451376754),(815,1017933926604423282),(817,111527207249060129654824974),(820,8523382168583667310797),(821,1135043461982617780),(832,14352107383980324208694),(834,1139547610761887858),(835,1139540463198052466),(836,4464621025927287545903),(839,11585037196439035723823),(840,995409880751382726),(841,9335133493865563725938),(847,1139534964968824946),(854,34156102444244244965580829),(857,129207314800841),(858,76473561025081153355620509),(859,14351864145614343323654),(860,8486466158039661658246),(861,1058473471284658290),(862,1022612221130992629449635618845),(863,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,34156139337725794375401519),(868,3514655),(869,3547451),(870,37782289463144991978414094),(871,2398342472749400956954),(873,3318029),(874,238046347968526),(880,3449113),(881,3514649),(882,3547417),(883,1753203),(884,1139547610090717298),(885,3416349),(886,124259109585010),(887,5276061569846257901590),(888,3383583),(893,3547423),(895,1085496717980688557),(896,827016490425814922734827257910),(898,1121520566459342962),(900,3186983),(901,1053963273782313099),(903,3350823),(904,9187564043226314358990),(906,4169319980766740209695),(907,15053083658781287170102),(908,2398346971951317467174),(910,3481903),(912,3547439),(913,9187537021627811831922),(915,1062978720179503218),(916,3383607),(917,8855419042361449373723),(920,37781330205429361757511722),(923,5111761502066994175337067939487770),(931,8634062628076712550547),(932,777500097263769101223275757627),(933,8338910223695174844530),(935,4746638510286148794878871739301968),(936,15052993570294320398402),(940,9003029041347177382002),(941,986399381619105906),(942,2398324453953180459022),(943,11843296142911737389103),(945,309519165923762285324668370958),(947,3481935),(951,282280555275775397087943393298),(957,32342160285471891861487630),(959,1121528814205984976),(961,1035908187906162790),(968,1080944184179867760),(969,1116972981198831736),(970,15705358563),(973,1080977166776803382),(974,27808651491859996669722653),(977,12322785372643577421855),(978,2973999),(982,15168348274),(983,129208120156274),(985,990912325082046578),(987,24763965520),(988,950357939344203914),(990,11142342363015744405542),(992,1117024664487215302),(994,131956832125040),(995,1017933926738862194),(996,11585118278274758623261),(997,37783211994004011390222362),(999,3449209),(1000,1441187618846343197),(1002,76171182131349938308202610),(1003,1302574),(1004,1121520564580032626),(1005,68312389324379838768627766),(1006,4169450593402942357552),(1007,571966081251154743316013768764),(1008,7708172341677700124820318760296474),(1009,34156139337708199907377169),(1011,1139547610090455154),(1012,76473450461718548955234418),(1014,1139543211507310793),(1022,9298276030114096889970),(1024,1139547610761625714),(1026,8782530966338704686193726175043598),(1029,1139534962686836850),(1042,15436283928),(1045,1022662088029662530512739385375),(1054,138555109695602),(1056,1058466322848489614),(1057,297137347494716231541116469282),(1058,1121511768487010418),(1059,1017928976990093426),(1065,2398346971400487780369),(1066,3394610782210705539086),(1074,1121524965713928361),(1077,1139535512979595432),(1082,1139534963089514610),(1085,71335294367411545180586098),(1087,80273610948662),(1090,76471642491624498616574016),(1092,8486488679886492393677),(1094,1139547610694869106),(1095,2398324453952106733582),(1096,1040445322906624081),(1098,981864992377716826),(1099,12323321301549594304543),(1104,1085494517279613073),(1105,1058472919582457970),(1107,990912327095312498),(1108,9335151504415446753448),(1109,2951834876848101343246),(1111,2914918868503522131982),(1112,9187537021625127215218),(1113,76167713706561583562072155),(1115,2951834874649078087697),(1118,1139528917520367730),(1120,614091105937023891002551746674),(1123,114363102478351),(1124,508966138030718993),(1126,1040445326933483655),(1127,136905372786883),(1128,2031731),(1129,76473450488742895968469198),(1130,8634067138824910782578),(1136,34155069282443883503108113),(1144,8560329705974331457736),(1151,1121530463137374361),(1159,1139543211641249949),(1168,3357676757270472679438),(1169,990912328974811250),(1172,13087752306),(1176,616552779366268206736076750962),(1183,1058473471284396146),(1185,1032495794575179479080858001434),(1190,981868287690530839),(1191,9335137998015013953709),(1196,111225787599529898595065903),(1200,1121520566325100658),(1201,1139547609687761010),(1204,13577312604387052888081),(1210,37783101309053562094215197),(1212,15705227370),(1214,1139547605325471858),(1215,4612122917622981582870),(1216,9298167939323516395550),(1220,1085497266461343889),(1223,1085494517749383337),(1224,2914918868504595914774),(1227,1139531664151781490),(1231,1017931725836279922),(1235,309519467786282299260091490318),(1236,9187537018878160076914),(1238,129208120057970),(1240,1135043452049530971),(1244,104579868404599722252656671),(1245,15705358442),(1247,15436824666),(1248,16644882646),(1253,15975173132048042156074),(1257,41875550185329618828039415127968710686),(1259,104576031409769848825667615),(1261,12322934001327489499206),(1262,136355549855856),(1264,113813011112078),(1265,1288079525166702606),(1266,2031846),(1267,6862999541770848927915),(1268,37782289463144991978414102),(1271,1288079525166702614),(1272,1058459725644046478),(1274,3547457),(1275,9335174030106943537182),(1276,157784281120816),(1277,8264979067335235330075),(1280,3383599),(1282,194073399123990),(1284,19261038672),(1287,8855148803293056737310),(1288,436893146400636950),(1291,4612122917623384465456),(1294,202864257859632),(1297,37783101309046414865981457),(1298,1441214007528063023),(1299,8855419025868775497821),(1300,1734183115005848895502),(1302,136354475982944),(1303,193521630584849),(1304,16644694215),(1305,2031703),(1306,2031830),(1309,282280554095039643588122443794),(1310,8892195436922919960721),(1311,70730683825120790760251596),(1312,1771099123350428139534),(1313,1288059732078305294),(1314,1080959577744744497),(1315,139104596893867),(1318,1139543212648366288),(1319,2398328957552807952398),(1320,1771099121151404851214),(1322,2398346971950243561486),(1323,74051318646374554720133180),(1325,12952387614),(1326,11806479192865622122519),(1327,3514721),(1328,2892097),(1329,176478126571600),(1331,1116979029519302672),(1332,157786428899408),(1333,3121473),(1334,436899745752383536),(1335,3383643),(1337,67705454140998943064186894),(1338,3416379),(1339,37782510941167466200686609),(1340,309519165923766794971609792538),(1342,1040449725382910154),(1346,37781330205429360616488985),(1349,14765744323),(1352,16644685902),(1354,14362869824),(1355,37782879758955350617096239),(1356,14362591262),(1357,13356510121307851415599),(1358,16913186940),(1360,3416445),(1363,9298140911124588765262),(1364,1843353),(1365,16644292638),(1366,8855364983772758269967),(1367,14430003350),(1368,436893149622222862),(1369,16644571200),(1370,1589907020788990000),(1371,16644833376),(1372,15033172055),(1375,4543735157975533664551676160458777),(1376,3383631),(1378,3416411),(1379,968388282987126926),(1384,1139543210634641553),(1385,1085494517078286505),(1387,1035945575462789254),(1388,8855365002463449587776),(1390,2398328957551734079502),(1391,563003284097794077),(1393,132505111175335),(1394,8855274878243026100282),(1396,76473450479738995382894798),(1397,8855446075509857976462),(1398,3481969),(1399,1135030266030686301),(1401,3579082731498116702239),(1402,3383659),(1403,1040445877024571527),(1404,777497073694557694128294322202),(1406,34156139382775536758947882),(1407,32644945174220211336216632),(1415,2170465435547780508135207559380998),(1416,12765628834750780792858),(1417,11142315338119445266446),(1418,2398346971951317467150),(1419,114363102060679),(1421,14698438810),(1423,1116976274834137143),(1424,2398346977998698528794),(1425,9150639005139001606187),(1426,837705268711596057),(1430,14020088509751603503133),(1432,1058466322848465038),(1435,9187564045975429071022),(1436,1116999922856960055),(1438,14362820723),(1440,139104060407989),(1441,614084152805609036579018039327),(1442,3416427),(1443,1121528813870399654),(1445,96723216019005593306497079),(1446,3579060207453001211918),(1447,117661570228358),(1448,2398346971400487747601),(1449,851278747542053002),(1451,14020088508102268911676),(1452,981886976972283931),(1454,13577366650333239574576),(1455,1040449725315760270),(1463,626472924513724994056789401772),(1466,968389382498336903),(1468,1121528813870096557),(1470,1121524407836917814),(1471,136905573728361),(1472,139104060407869),(1473,16980476117),(1474,8634058125577939419334),(1479,118211594494102),(1480,648548036309671951),(1481,783705503623798799),(1483,563003284097728541),(1484,19261038684),(1485,436899193714614294),(1486,120410617782426),(1487,26296350451642499535708185),(1488,3394610777814538117142),(1489,2213875024314985824270),(1493,1292566082363932698),(1495,8634067138824709456076),(1496,1441220604597829661),(1500,13356005721448725102666),(1501,1121528813870252208),(1505,436893146400636942),(1506,436892596644823057),(1507,1288061931101593622),(1508,1040449725517127830),(1509,12765709902292852490266),(1511,1072086299601892661338254336017),(1513,1139539913509396685),(1514,436893149622255686),(1515,1058460275534569670),(1516,13577312604388730871887),(1518,1441220604597829685),(1519,1288059732078313497),(1520,9298194926832661831741),(1521,1053962174002225353),(1522,136349642924089),(1525,23624130657),(1526,1441255792191217711),(1528,130306826453197),(1530,1441187618846277661),(1532,37782510941179012280967216),(1534,968389382498762887),(1536,1085491219147604103),(1538,9335151511563212128460),(1539,1585329197751697487),(1540,4169401026866388803598),(1541,111225344855148633803726895),(1542,190771777732688),(1543,76473561110659443088392348),(1544,508966138500882511),(1545,1044962121035858055),(1547,579421832554398342737652990090),(1548,27649646684),(1549,436899747497394250),(1550,71032730763038616022532234),(1551,4612122900030191558685),(1554,94904624852840169098043423),(1556,12987588814960281649216),(1558,12765561280205473407007),(1560,76473561092630749182853276),(1562,37782879876059934434238478),(1564,1058472916629209118),(1565,1058466323049701515),(1567,594278926414552331282430550159),(1574,15680295474736128606282),(1575,1062978718636040331),(1576,1630427866926506058),(1577,1058460275534078091),(1584,1884275),(1590,4169319985712931749905),(1593,5132046386646391757549858316468368),(1595,1884247),(1597,1002758937318736161087940681743),(1598,2398346976348290105366),(1599,1139544860908806301),(1600,9298240006267967611082),(1602,76171182131347190535807180),(1605,13577366650333239771216),(1606,116010960453811),(1611,1139543212648267957),(1612,118211594018951),(1614,37783101309046965024546833),(1616,21542740048),(1618,16617053865335653605904364094353457167),(1629,139102986346675),(1630,1085495067505336465),(1632,37782510941179011878084630),(1633,24361312348),(1634,711652314142883979),(1640,1040449725315375251),(1642,193521630584911),(1644,563013731606036540),(1647,113808983597131),(1649,127008761258150),(1652,698111273925337110),(1654,193522435891229),(1655,3579082725447916797974),(1659,1080962878159519856),(1660,123315045737123898500644930),(1664,175934276116540),(1666,1053944571010342955),(1668,106692315775975039995224123),(1669,1044962122310992040),(1670,1139544862318362829),(1671,616566985867709923647262564411),(1673,1085496717980852429),(1674,75264635291046463315312792),(1676,1121523315976560841),(1680,1441220604597854264),(1682,1441220604597854256),(1689,1121528812259319953),(1690,14020966716625669070901),(1692,1873559573903409231),(1694,950312853863882826),(1697,1562817794536857656),(1698,927828388281180175),(1699,1135039612953878729),(1700,1044962122311327951),(1705,8670987639222433071242),(1707,117269494144196338226946082),(1710,1008923428546789520),(1713,1040445877025063113),(1715,122407096840658888262115334),(1718,157240564899854),(1719,1288077325875011598),(1721,9298244509318241714379),(1722,9187564043225576104141),(1726,571993285550277613113884500042),(1727,103916332540050),(1729,3579078213603831447581),(1731,122105197422654854925770786),(1733,98967590600758),(1737,5111523776171343925250159546908719),(1739,932356186829086859),(1740,119861130453138),(1743,120960977551507),(1744,1044962122311000233),(1746,70730204160228680669446282),(1750,932325396946477110),(1751,8634058125027780444298),(1754,5866708692315268587574),(1755,1288079523287638030),(1759,968388282986668167),(1763,38219199569457789008807764962986541190),(1767,873796744135131270),(1774,1040455772025503878),(1780,1040455773166624934),(1781,8523413693780991524998),(1786,11806425149669825175577),(1788,1139539912234213546),(1789,1044962121573064870),(1792,127007486189734),(1794,129207784546474),(1796,15436611648),(1798,15436726350),(1799,15436873824),(1801,16108011632),(1805,1884374),(1808,14631485530),(1809,1661890389269217327),(1810,15436333086),(1811,16913318012),(1813,126457662333006),(1814,7600923336362504347663),(1815,9187564043226314031272),(1816,106113140523062),(1822,1139539913509134509),(1829,2914878330610391531537),(1830,37782510941167466737557529),(1831,12322906976431257542670),(1834,8855491084563197567006),(1846,34156139337732942140547119),(1851,1271288134118283426971757827006145081196797986),(1852,104576695564622343550132250),(1853,13355929156955920621615),(1858,1121523315976298665),(1860,614090803705735664516096958635),(1861,65894353330339971014918343),(1862,76170370064718250629636177),(1864,123159665287320),(1874,9150666051479267508390),(1875,8707921672960638042284),(1880,8671005660219421343883),(1882,13355924648408021327914),(1883,711653963477475462),(1884,37783211917454912755327005),(1886,124806650757288),(1891,37783101309056312685486140),(1892,1012654900665982928595003260938),(1893,990912328102273181),(1895,8855148803289835233310),(1896,1040418382992457758),(1897,8855419025868774957083),(1903,16644964464),(1904,117657944973335),(1906,27505239328232134907518990),(1907,1035926881885814886),(1913,8855491120847081283680),(1916,12322780866295170981919),(1919,1441214007528095791),(1920,1441187618913443865),(1921,2914801762269296582678),(1922,1288072927291629590),(1923,2398328957001978265617),(1926,15436218384),(1930,1288055334031802385),(1932,122408351372412926619615298),(1933,1058470171944280203),(1934,222109000056931),(1937,16644784218),(1939,16913465468),(1943,32342344752912628957028366),(1945,1058466322915647623),(1946,4612231007314788229180),(1948,16644276252),(1949,1121530463808970936),(1954,1085497267669303441),(1955,1292568831210217497),(1956,3579082731498989117471),(1957,616566985867709923647262564381),(1958,1049400842094247953),(1961,3579078225698459213853),(1964,2398346975798534291481),(1967,15571148995),(1970,4612122917624860860447),(1971,2914842299064660647967),(1973,9298212975316300472413),(1975,5050916749743348250800121921994896),(1978,8043645193034236928064),(1979,9335174030110903369933),(1980,12765628834200420605963),(1981,1288061931101593614),(1988,74962256293718159831400582),(1990,8855491099955487432747),(1992,136351924568119),(1993,16644522042),(1994,9150566947541339070491),(1995,864778550166159376),(1996,1288055334031769617),(1997,9298239962829606887517),(1999,138553901891708),(2001,940910601039015841510602686524),(2003,76473450479738993235148974),(2004,309519165554827403298573901846),(2006,9298140900131283918875),(2011,9298212957725321977899),(2014,136355548913776),(2015,1058470170803527819),(2018,9298244509318174482601),(2020,596757829619378413292138127536),(2022,13826056343),(2023,581900130890490747562029564038),(2031,193522435891291),(2032,15237573604870793191453),(2034,1117016415599001616),(2035,2312459644815663563120083932143647),(2036,614090803558139176332473483398),(2037,235852828254287),(2039,1058466873409659027),(2042,1139531116342124698),(2048,7084401006901038776476),(2050,1085496716705276043),(2051,3579082724898160984081),(2053,13577312604388730609711),(2057,13960339651),(2060,13355924648406880313391),(2061,1040449725517127703),(2062,70730683838633239379574991),(2070,76171514199766513923932334),(2072,6862837375893064073265),(2073,460557220555862572927285731382),(2076,1058470171273437386),(2078,15436562490),(2079,16644915306),(2086,1135044009724444696),(2089,106113408614416),(2091,1581102),(2097,29319845736435871566487583),(2099,777458686794466667999950790679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575312 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6c318c1dd0709 0x89410e81ad08ce 0x1c144cf81c91c0a 0x254449987d90e46) (w 0xe342bc86730cfe 0x189433c8561128a 0x61449d421d9176 0x11444ed807f0fea)) (q (w 0xe441c78ef910be 0x17a417185e488a3 0x11443b28b450ba2 0x24bc1ca838d0722) (w 0x8761b5821c88a3 0x15e42b0d0191289 0x2d141d0893701a6 0xe3c77c8765158a))) (q (q (w 0x189647c83950722 0x19e4312836f10bd 0x189645d821d01aa 0x23e454b845112a9) (w 0x252445d8283043a 0x81c7024451804a 0x255438287310392 0x251444687230af2)) (q (w 0x189448a828308a2 0x35433c867312a2 0x22ec0128949071a 0x114223821d11f2) (w 0x139402082d4808b 0x19e433f809f1266 0x8740b080d50cfa 0x1582228c045125e)))) (q (q (q (w 0xb540398579015a 0xf540e184e503e6 0x19cc33f89511266 0xe4406a867d0cf2) (w 0x23e445d8395071a 0x217c022892f043a 0x1eb42b7404588a2 0x1acc1f940ad8af2)) (q (w 0x8ea10ec4a9082a 0x8da16ac09907ae 0x276c49742cf859e 0x1cc072876707be) (w 0xe8449080b70efa 0xdc41ba88f910be 0x25241c98391071e 0x19f44a08045004a))) (q (q (w 0x2e721c9c67f1266 0x13cc12683959d6e 0x24ba126cbc90386 0xe3c1ba824d085e) (w 0x944a4838d0722 0x254433e8941008a 0xe4c49b84a90ce6 0x9633c867f1266)) (q (w 0x1162bc837101a5 0x24cc01284eb1275 0x236c339867f12a2 0x9362a182c2804b) (w 0xd7a1c6c4a512c1 0x34340e1435f85da 0x14e47a5438f8c9a 0xe4e1838a7c8723))))) (q (q (q (q (w 0xe861ea84e30475 0x2bdc10a865b07f1 0x188c70285fb083e 0xb7419583f109a6) (w 0x7fc3228567108e 0x3c00580090d76 0xb761c28579005e 0x3c9c7918eb91e71)) (q (w 0x6443278c391566 0x21ec157864706e6 0x18ac3dc82410716 0xe9c702848903fa) (w 0x12643d789ad0392 0x3c35d81ff05ba 0xe140ef80090af2 0x90634683c483fb))) (q (q (w 0x7f635d857903fa 0x10b41d38c970abd 0x12c41d08027135a 0x7f444682dd0f5e) (w 0x7fc2bc800b005e 0x126a0fec3850d76 0x9a449482dd9c0a 0x15e46ee838506e2)) (q (w 0x129c4b041fd83fa 0xe5c2bc82dc8657 0x17f424d42dd83fa 0x3a2a1fcc1fd072e) (w 0x28c1d7841f89b2 0x15e40fe83f90d0e 0xf3420581c888a3 0x19cc26f4489872e)))) (q (q (q (w 0x1a2c5a5454382d2 0x1bd437887cf0e7a 0x16b461c855d0a86 0x97c0c6819105f6) (w 0x2d4c1b48da106ea 0x14bc1988323070e 0x10b45a085670c9e 0x11441db86b10d0a)) (q (w 0x18424480a30b86 0x15e41fc86870e4e 0x63616e81fd072e 0xa1c275868d07b9) (w 0x7f42bc841f0c8a 0x28c1d7825f831a 0x1c9c0fe85790912 0x342a051c5790f5a))) (q (q (w 0xdd616285790382 0x342a12fc7af04bd 0x1f5422081f904ba 0x15e41d78ce307ea) (w 0x176c0c681fd072e 0x7e63d782dd0146 0x5bc61c80ef1451 0x7840e0866b09f6)) (q (w 0x81c0e6826b02e6 0xf543ac83d9031a 0x97c2b980730af2 0x176c0fe839703f2) (w 0x9763d782dd0146 0x9ae0e085bf0cd5 0x1694135853b1d49 0x344c1ea825d0eb2)))))) (q (q (q (q (q (w 0x1ebc0fc81c904be 0xb740c680a3048a 0x28e2bc81fd072e 0x636041812902cd) (w 0x7e601280e71d91 0x18aa0fec027071d 0x27e40b3424589ba 0x105481c8f3284bb)) (q (w 0x103c0e4425f990a 0xb767a383ac84d7 0x52628e8d9f0291 0x5921dbc4871b7d) (w 0x196c27f43f59756 0x107e50789d287f3 0x8b2216c28314a9 0x2052220c5c510ca))) (q (q (w 0x27d450b8383164a 0x126a228cfdf0f1e 0x12262bc8aaf17a6 0x306a297caaf0935) (w 0xffc55b8f231362 0x28c1d385f90e4e 0x1ac41918fa68a87 0x9041d385430bee)) (q (w 0x381424c84a9033e 0x126c24586bb09c2 0xbc13c89ad0f5e 0x15e4557800b07b6) (w 0x3a9c0ed8466805f 0x67e2cf8a4d1d12 0x76e1d7894f1d11 0x2adc76f842f1521)))) (q (q (q (w 0x24fc0ed84670b76 0x138416083bd033e 0x6b4256899f0ace 0x10c420584130bca) (w 0x38142fe872707fe 0x122429780a3075e 0x67e0178579155e 0x15e425687ad050d)) (q (w 0xb142e5837483b7 0x1ff40e08f8884f3 0xebc702822304f2 0x76c0dd85790a5e) (w 0x10d47df802f155e 0x15e455785f90376 0x1c9c01781db0a5e 0x2abc0ed81ad00c2))) (q (q (w 0x15e42978e05005e 0x377426c884680c3 0xbc0088223044a 0x9e62bc852f1c0a) (w 0x9a40f081bf13cd 0x95c2b3893f0582 0x9e40d684ad133e 0x38140178aaf00c2)) (q (w 0x1860cf85790a5e 0x67e1bc819705f5 0x7864bd867f11dd 0x940b48c7b02c9) (w 0x9a6279882884af 0x17a43528b7f17b1 0xa1e5748c9684f3 0x17c2191c65b0c91))))) (q (q (q (q (w 0x941df4287850e 0x1f6c003804286eb 0xde633d86750cfa 0xe121d3c53f18a5) (w 0xbe017803107b6 0xd744938ed31eb1 0x3b7a018c33106a6 0x2d7a1a9c0270572)) (q (w 0xc41a943bf9b4a 0x21c4080882911de 0xf6c01583bf020a 0x259a018c02f0012) (w 0x26721a9c6570792 0x1e1476f84eb1fbe 0xc44e783530de2 0xac0808105077e))) (q (q (w 0xbc1ed8009131a 0x31fc5138c1a8057 0x273c76f898d0c9a 0xac27084990746) (w 0x27144c6840107b6 0xc62238027005e 0x26741a9c4eb1dbd 0x21c2018c0310747)) (q (w 0x110c447441386e6 0x13cc1b58829124e 0x25c0b988711dbe 0xf7c2a980730132) (w 0x1384251803112ce 0x252c1ed88ef0056 0x3f7c34289ce8057 0x13f43c28433086a)))) (q (q (q (w 0x223c5218a450de2 0x104039892710e2 0xf546f581f306d6 0x252c0e184ef133a) (w 0x23bc279882909ca 0xae47ef89ce8063 0x1bc419887851dbe 0x23bc41483c905ba)) (q (w 0x13cc76f43c990e2 0x111c01383730792 0x249c4ce898d02e6 0x10c61ea87c08793) (w 0x10ce0a281470f21 0x119e4ee8fbd0bdd 0x336432786350c91 0x148c4e78c1f0682))) (q (q (w 0x70c207814907e6 0x4400c8467171e 0x243406c80d701a2 0x4dc425899d028a) (w 0x17ba06bc13f10e2 0x35c4bd87c50cee 0x26f43ca837881af 0x23ba0a2c0110016)) (q (w 0xde609f887101d6 0x3e6c29a8ca50a11 0x11843c285690a46 0x59450886f108c6) (w 0x514668896706f2 0x2e42708b8f077a 0x34408b89ab114a 0x21c409b884b01b2))))))) (q (q (q (q (q (q (w 0x159406b8025027e 0x3b7c4bd82690746 0x1822068c8ef0cfe 0x3b7c4bd84af173a) (w 0x344477867f0cf2 0x35e33f897a81a3 0x18206cc18111dd 0x298c69041378206)) (q (w 0xdcc48641458a52 0x1cac54240d981b2 0x13ac4bd4379921a 0xe8e477867f1dbe) (w 0x11860b2818d03f1 0x249a231c4990b9d 0xae419883631eb2 0x15a47ef8523139e))) (q (q (w 0x2e6c378884b0f0a 0x9a613480eb02ca 0x263447781e11dbe 0x267406c887101a2) (w 0x9458740d98746 0x119e01286c08747 0x1d42244c0250d85 0x9435b44fd804a)) (q (w 0x14d60128d668a5f 0x39da0e8c02503a1 0x9478c4543804a 0x15860128cf88aa7) (w 0x20228fc0250a3d 0x9411f4081804a 0xa8601282a0847f 0x20aa2cfc0251009)))) (q (q (q (w 0x9405d45bb804a 0x14b6012852c8177 0x2f3a0e5c0250395 0x941e345c3804a) (w 0x9601283ea878f 0x259a1e4c5030791 0xac1b583c90062 0x78470985030aca)) (q (w 0x10cc227402b86e2 0x290c02481648063 0x27d437d86e50176 0x20a42b48b1f0f1e) (w 0x40429181c311de 0x113c28d8b9d01ca 0x12a44a588a51356 0x43c0a785688093))) (q (q (w 0x1bd437886e10f0a 0xbdc0758f5917be 0xa643e38cf6821f 0xec3ca8173052a) (w 0x142421b840f155a 0x151c1f783f31006 0xef41ed89cf178a 0x2dd42708adf12ce)) (q (w 0x13cc08081f705f2 0x212c08788290766 0x5840248117027a 0x26741b589271296) (w 0x104c25488ef0982 0xdcc0fb81068077 0xec2198031173a 0xd4c06884a91296))))) (q (q (q (q (w 0x26340158ede8063 0xae1a9899d0062 0xd2018c0950f21 0x584059403586e2) (w 0x105c00a83ec8077 0x2ce1e6858c8093 0x15cc5a08dc70d61 0x541f982050942)) (q (w 0xdb409d837113c2 0x2420b8b5f00ba 0x105c08440d1812a 0x18841384109812a) (w 0x7040e281e30c1e 0x158c2f18465058a 0x34c26d84390f2a 0x4ec06881091246))) (q (q (w 0x4400a800900ba 0x2d7c1b8845913c2 0x1972068c095082e 0x105c5af80d118c2) (w 0xc1c38540d1812a 0x19dc084c015094a 0x32743f7414f81c2 0x2a7481988ee8383)) (q (w 0x38433f8a9512f2 0x235c0e088f483c3 0x70647788ed11b2 0x117c0a7853f03c1) (w 0x105c04a80d108b2 0x53e1b68147002a 0x104408485ff006d 0x11644f08015029e)))) (q (q (q (w 0x2404a80d10d72 0xdc18b414f882e 0x10ec117844a806f 0xfcc10280370586) (w 0x11644f08015029e 0x28cc0688417012a 0x30c201bc0d101c2 0x10a43078205007e)) (q (w 0x15cc13884c90c42 0x178c45185a10876 0x541b68037054e 0x1ae422c8d9713c2) (w 0x4ec02e8417012a 0xfb40688009028e 0xde20b8015012a 0x5426d84070165))) (q (q (w 0x105c28e403f806e 0x2cc01f8e1a8167 0x2cc30580490126 0xe4c630403f802a) (w 0x105c32e851d002a 0x1623980048167 0x3463f7847d11ad 0x53e20b81590a41)) (q (w 0x28c43bf800511dd 0x23943f788ed087e 0x114c1e6867f0392 0x5cc00a814f013a) (w 0xfc024808b006e 0x2cc00884b301c2 0x105c290851d098e 0x2cc02480931532)))))) (q (q (q (q (q (w 0x144518158800b 0x16405985210966 0x1620b80110092 0x3ac42be80d5000d) (w 0x140a38057054e 0x31840698e1a807f 0xfc02cc7950093 0x34201fc005028e)) (q (w 0x15cc20882150896 0x28d433f81090612 0x4ec01b8173002a 0x11644f08141028e) (w 0x228c02b8b5f01c2 0xfc002805d082e 0xfc5af80e10cee 0x1620b800500ae))) (q (q (w 0x6c40028fef1f9d 0x146a01bcd9f000a 0x313c13b403f8952 0x186a02bc4790bf2) (w 0x9202ec6630b2a 0x15a42b6801d0252 0x297c08881651486 0x7607586e30d92)) (q (w 0x967998415006d 0x134a045c579108d 0x24a40d6409d9d7a 0x6b433c88dc8167) (w 0x19cc4a940b38166 0x8640ff855e81a3 0xe5c6ee8f5f0b56 0x44623482a88213)))) (q (q (q (w 0x42433c82bf0acd 0x2cc0d6839b0362 0x278a058c0b110fe 0x2c6a059c52914d2) (w 0x152c2f9405f80be 0x8fc1e341099516 0x4ee0c5883e8253 0x1e3a0a3c2ab131d)) (q (w 0x4ac47b414f8b3e 0x17e40e44159923a 0x78607e8530835b 0x78e16086290c91) (w 0xf7a10cc5791a15 0xa0c54b415f82be 0x8fe0488172845f 0x722138c5fd0d09))) (q (q (w 0xf6460b42778c06 0x40fa004c009011a 0x6c214ac97909e6 0x10d4342429981fa) (w 0x117c3348a7d1ed6 0x1e142b4856d0a46 0x21bc07581690de2 0x15bc039857f0082)) (q (w 0xf540e184e503e6 0xa5441388ed128e 0xa9e4bc89bb06da 0x3ac153843d12c9) (w 0xa5614a882711da 0x23b400b836b1215 0xa541b7886e854f 0x40fc14ac2a7138a))))) (q (q (q (q (w 0x84e1098172854f 0x27d437d86e50175 0x15b4508878f024e 0x1de03b8fde8177) (w 0x2093c579050d 0x7b2143c1611eca 0xa544cd41ed8816 0xb06233870c852b)) (q (w 0xd8217cc9fb1305 0x2c42f343538b6e 0x96a058c0190732 0x20da1b0c1a50346) (w 0x388447288d71ea6 0x28b21b8c0430cfe 0xe4e02186711686 0x7e07c801f11bd))) (q (q (w 0x1fbc2358a090c85 0x135455843978cfe 0x3e43f784cf08d6 0x2b4427381c88737) (w 0x204c3f7829f1142 0x14ac19b8305200e 0x2acc79c8f9311e6 0xc162268929156e)) (q (w 0x2acc47a8f3511e5 0x11345778047156e 0xecc18288e28767 0x11341c988d10076) (w 0x266c2958b988077 0x29d42f680031092 0x1bdc38e86f3168a 0x76c07d400383ca)))) (q (q (q (w 0x15e4030802f024e 0x238c0b985910006 0x113401d81730112 0xe46884470726) (w 0x2b4c22f83bd17a9 0x243c6c5829b131e 0x2adc0548401132e 0xee2238127207e)) (q (w 0x3c9c19c81d5156d 0x3e4c0eacab311e6 0x113446880030076 0xc0b083768007) (w 0x240c73c890a8007 0xe0018f228077 0x8dc0ce829f15a1 0x28d446e802d09da))) (q (q (w 0x3ce424882de83cb 0x1c401684010fde 0x7945598f27207e 0x79609580a302c2) (w 0x7940b98fe7207d 0x28c2c8844d1f26 0xe791800311a2 0x39407c80610085)) (q (w 0x7dc075882c83cb 0xa6e4d089531422 0x2e0a001c0031521 0x1044222800d0496) (w 0x6ac6f4424b88f2 0xc163488b8485bf 0x92c22d82671f91 0x87c3f682ed15a6)))))))) (q (q (q (q (q (q (q (w 0x5841bb8a3507aa 0x92e46880031252 0x3f40f088b31859 0x12643798bc9158a) (w 0x1cc04c892113c6 0x116c0f3840d07fe 0x7861ea8a3f14fa 0x39450889e91345)) (q (w 0x7dc25182fb1792 0x78422f84790822 0x9720f0c12b05da 0x3f2403982fb04e6) (w 0x78424183a109da 0x3e4c559812b05da 0x28d4001824b11a2 0x2f2464c829883c3))) (q (q (w 0x1cc2b789210932 0x116c1da81e707fe 0x58451f8a7d0b1a 0x7841bb429987aa) (w 0x2ce430b41e182c2 0x23ec0ab88dd12ae 0x92c00181e1122e 0xf9c42140039e46)) (q (w 0xcd41998aed08de 0x22dc47086f704ba 0x201c4f1829308da 0x786456812b09be) (w 0x2bac23980731785 0xb3a125c9a1100e 0x1cc0af42cf87aa 0xcd60018ede8667)))) (q (q (q (w 0xb1e7c9812b058d 0x127c4eb8a6f0099 0x149404184890ee6 0x271c20090631156) (w 0xb1c0f280f501e2 0x11a451988ad11e6 0x3e4c0958a91156e 0x3c60958a10809b)) (q (w 0xef453789b909c1 0x100466a842f0f0a 0x3c4072806111da 0x3e4c234804d0ce6) (w 0x3c8c55b8a91146a 0x213a026c33511a2 0x65c0c882fb0fa2 0x20b2163c6f10e7a))) (q (q (w 0x7841638063032e 0x31f20f0ca9111e6 0x67e19b812b033e 0x275c61684b9017d) (w 0x8442448a6f0ee6 0x1b3c07380e90e7a 0x65c17d88130fa2 0x20dc43e812b0802)) (q (w 0x1fbc41b819f005a 0x31b40f08673005a 0x28cc7c984010256 0x28c81f8f231522) (w 0x23442c88335009a 0x2fe2f48622809b 0x57c1df8011020d 0x26048800907be))))) (q (q (q (q (w 0x19cc0398c090fdd 0x28c476f824b15d6 0xa6c479419f956e 0xa6422f847b0d12) (w 0x2adc0cf800902e6 0x28d45188edf02c2 0xdfa0cfcf230256 0x3c9c21a873d1702)) (q (w 0x1b3453e901d0de2 0x1cc17d821513c6 0xe8455484e3046e 0x1f041ce8579033e) (w 0x3c8c51a8f931462 0xe02688d10006 0x2aca018c0990061 0x1b140e540038006))) (q (q (w 0x34c51a404d85fa 0x26646885790006 0x197c25285ef0115 0x101c6b1419f8af2) (w 0x120422a41e189b6 0xb040ec4215879a 0x7dc22f86688537 0x1cc3d28b128583)) (q (w 0xffc22d81cd0bae 0x16e415d847f0b52 0x113447941cd879a 0x284410d878e8577) (w 0x213c08c833719aa 0x86e23488f31222 0xebc1ed80a509c1 0x1ecc5d7870b0f26)))) (q (q (q (w 0x2752052c4a911aa 0x148c2a58c071a12 0x244451a821b014a 0x27344b589c71342) (w 0x26446880030576 0x2844160882c814b 0x43e4a98119021e 0x13c43c789f51695)) (q (w 0x254c29183470ad2 0x12a480d810e8437 0x2242087c8f3146a 0x45c3c98a110982) (w 0x142a58ff50f66 0xaee2548bc901ca 0x45c160c21702c9 0x275419c821b007e))) (q (q (w 0x12a45e480e50576 0x43c42788f3146a 0x234448889a1014a 0x8145d740a58006) (w 0x86e3398006821f 0x28d207ac0f502d1 0x1ef4452421b8436 0x42441e42bb8346)) (q (w 0xe4e0038a34866b 0x19642c543b3889a 0xcc419b86af106e 0x6c422f8b16877f) (w 0x39408b8cd11422 0x234410d80a48793 0x2b4408740a58006 0x43e1bb829f1142)))))) (q (q (q (q (q (w 0xeca052c0a51565 0x15721edc00311a2 0x201c16381651552 0xfc1ff811718da) (w 0x3b7c003860b1246 0x2a4451a8f930436 0xc4688335014a 0xb1e55983db02c2)) (q (w 0x248a1edc0910611 0x28d41f3c60b0976 0xc0b088d1066a 0x1e72001c2c7014a) (w 0x261435f40a58a56 0x2392150c12b0542 0x2b1c0e442c7805a 0xf2c25543eb8a7e))) (q (q (w 0x1e5434f84110b92 0x19641e784aa8797 0x6be2b38645035e 0xf3e4e681111341) (w 0x3f7a001c00313c9 0x337c5d043ed8f0a 0x70a1f7c5291982 0x3eb45e243f38bf2)) (q (w 0x101e4d1896d1012 0xaba206c6790025 0x9245dd8ae304c6 0x51c14f8e2e84c7) (w 0x71c24d42af9776 0x233c06e8579038f 0x15542ce800c8827 0x2eec7bb82630402)))) (q (q (q (w 0x16dc11688cf0492 0xd3c1fb8276801b 0x233c326800d1aba 0x18a418586948403) (w 0x30c246837684c7 0x58412481a104c6 0x242a0d0c0030b6e 0x1fc448088fd0782)) (q (w 0x177c4fa82731a4a 0x101c2b681c90f1e 0x117c6ae874f1a8e 0x233c0b082010342) (w 0x686001840d0826 0xc0b08a3d1775 0x2c5a742638342 0x9de2e785150786))) (q (q (w 0x131413b80b50985 0x137432d84e50996 0x103420981a104c6 0x167a05ac003119e) (w 0x235a0d0c72106c2 0x23d426788e30166 0x9de1e3856884c7 0xa82185c28f0705)) (q (w 0x2b9447e42f385e6 0x35e13480d6869f 0x13cc1988f591035 0x10a134c0270572) (w 0x11a413483c78cfe 0xdf41a7812b01ae 0x13cc1e340d78f36 0xee41988f591042))))) (q (q (q (q (w 0x1ea2134c2f911ca 0x15d42e882f7003a 0x13cc02a85e9102a 0x220448280270bca) (w 0x240447e840111ae 0xee646b890b078e 0xb2c47386c50e2d 0x7c417381a50462)) (q (w 0xe041bf831d0636 0x28443c789f50d96 0x9c15c83310ada 0x1c02118c68309a2) (w 0x19fc3c284d51582 0x8c4021856d1422 0x3c02118c3b90256 0xae440f83311942))) (q (q (w 0x238c710802709e6 0x223413480d70462 0x350c5e540d78b22 0x278c4f7844905ce) (w 0x4ac23489cf042e 0x3e8c5358d208463 0x85c4f781e505ce 0x2a9c4b683390256)) (q (w 0x1e6c1be834f0462 0x8c617a830a842f 0x1e7c0db81b30a9d 0x49469a85350a5e) (w 0x3d604380f48367 0x6cc01d81e519dd 0x2a840c6823101ea 0x27d437d8a6f15da)))) (q (q (q (w 0x1e3c3c287890f0e 0x243446b85290ad6 0x2414440891311fa 0x184476403b8b22) (w 0x3d942948a790086 0x237c47780e50672 0x4ac0b0816d11ea 0x5141738cc082db)) (q (w 0x3c4075904c828b 0x5b40a28a9d028a 0x35c10b86830076 0x373c25685668077) (w 0x7247028223112a 0x1c8c030802f0e0a 0xbca078c9390af2 0x27d437d8d2101ea))) (q (q (w 0xa24160856d0f1e 0x262c2f587dd051e 0xc38a817301e2 0x240419c898d1126) (w 0x3c4279894c81e3 0x264c71088e30006 0x35c10b803b12b6 0xee00180b5081a)) (q (w 0xbe44d1823911c9 0x35c01d89031306 0xee00180b5081a 0x70a05ac3f30c55) (w 0x137405a40d784e2 0x3d601d8c6081e3 0x269a078c29f01e1 0x26fc00d8e27099e))))))) (q (q (q (q (q (q (w 0x24a427281fd01e2 0x5841bb903d1c36 0x3c607a80030076 0xce429480db1a71) (w 0x35c7068e131c4e 0x40f44948e1b004e 0xc07a80f1137e 0x14a457940f18076)) (q (w 0x26ec7068e270802 0x1e540138055207a 0x3c407a89bf1c36 0xec707803b0006) (w 0x3d6640851c81e3 0x1f2a084c10905c5 0x146c159864f022e 0x50a0a2c5670c8a))) (q (q (w 0x20c091816306ea 0x2abc27981068247 0x3dba00cc00f0032 0xddc5f889230052) (w 0x24a42db81c302ba 0x15e427781090952 0x3ac674402981a6 0x70c40a8143973a)) (q (w 0x12a4494834f09e6 0x45c7ac415d800e 0x70c414816d973a 0x12a44e7833909e6) (w 0x20ba0c6c1610212 0x12a427981c30286 0x28420a1c1610212 0x1e3c08b89f514ba)))) (q (q (q (w 0x50c0e18cd5173a 0x50e254818d08d2 0x13cc0e1816d1035 0x5740a1896d0672) (w 0x12a400381090052 0x1034078892902c2 0x228418b40298006 0x24a40278201021e)) (q (w 0xe6c1cb404f86ee 0x22841ee84c2821f 0x237a0a1c5b7053e 0x13c0a1867f021e) (w 0x1034078816106ee 0x13e01480430006 0x17d441b82f10fa1 0x9e2087c54b0a8e))) (q (q (w 0xae434283311a02 0x1e244fa8aed021e 0x1442087ccd50f1e 0x146a0a1c52314ae) (w 0x26a20b6c8470bde 0x6ec11e81c9081e 0x67c0a1816d095e 0xce447789291e36)) (q (w 0x50e74288d711ea 0x15842d683e311e1 0x284407984891822 0x14dc0a284990246) (w 0x17ac76385230a66 0x21f4473814312f2 0x23bc08788f50672 0x20c04388d71252))))) (q (q (q (q (w 0x10c5a68d4502e6 0x20e0b088df0f36 0x27d469082f102e1 0x15e44bc8cd50f1e) (w 0x43c47a83390106 0x235c49488df11de 0xa4021804f0cfe 0xa6001840d01e2)) (q (w 0x3f92027c0071c35 0x10047ca808398da 0x19cc5488edf1e46 0x2344051844d207e) (w 0x3ce7f39056810f 0x237c46b810f91da 0x28c043812391c6 0x20a043c59111a2))) (q (q (w 0x146c28c811707fe 0x28d476f84a90c16 0x17c226821b1522 0xe4c0b0808711a2) (w 0x10a02fc08711a2 0x48c02f867f09d6 0x20e2c882430146 0x193c10380bf0d39)) (q (w 0x15e400f83c507ea 0x29d408c8af90682 0x35147bd86f31542 0x7e46b883702c2) (w 0x23bc68280ef04c9 0xf444684fb0fde 0xc9c00f88f50336 0x5cc27580430cfe)))) (q (q (q (w 0x20c02f816106da 0xcfc150401f8486 0x190418f868f056a 0x68c17481d3039e) (w 0x1bdc5148a750ece 0x3c14044820d0de6 0x3f7c1be405f802e 0x17c82b40838ada)) (q (w 0x168a02fc01f052a 0x1842bc82411f9a 0x25fc4b6405f80be 0x7c02f895b12ba) (w 0xae44b18b6e80bf 0x160202ac64d00aa 0x20bc414812b0a52 0xa54279894d1042))) (q (q (w 0x206c60f813a810f 0xbac043895d12da 0x5c02f81e501d6 0x17e0138055003e) (w 0x18743f88b9b00f1 0x244c480852911fa 0x7c481802700aa 0x3ac279881480f3)) (q (w 0x17e1e3805f00f2 0x185481f85ad0d75 0x1e8c2f48e4f077a 0xd8c0b986b10112) (w 0x2bb43b38f3906da 0x33bc37b8023059a 0x2adc2348f2302ca 0x1ab40c58f388047)))))) (q (q (q (q (q (w 0x79407589c7105a 0x3c8c76f8f950046 0x19cc54880a91f26 0x17c00f8ab7089a) (w 0x23947ef88f48047 0x2234087405f91c6 0x1e1446f859100be 0x235c47189ef0de2)) (q (w 0x1e62c880f280bf 0x1840ed836d01f5 0x3772043c579005e 0xdb43cd8173112e) (w 0xbc2bc8087024e 0x17c51a8079054e 0x23944f786f70ece 0x17e46b88df11c6))) (q (q (w 0x11843f781951025 0x23b447a83590782 0x9c030871700aa 0x237c471859109a2) (w 0x1e6341887d16b2 0x23d4043c36308b9 0xdc40778f65061e 0x23940b080790086)) (q (w 0x39446b88e311ba 0x1e600f802300be 0x1e451a8061021d 0x7c2c8805f01ca) (w 0x8c46b88df11c6 0x1fba02fc6790047 0x1e6c23585b7197a 0x4a03cc8df08be)))) (q (q (q (w 0xf3a011c02300be 0x3e4c00b8a350952 0xdb40b980890436 0x17e0118679003e) (w 0x2a42054c1dd0abd 0x9f4414405f80be 0x13cc1de82591042 0x4240e184e117e2)) (q (w 0x3e407580430952 0x7c0b080e503ca 0xdb40b980891252 0x2fe33c805f0046) (w 0x240c4d18ef31cf5 0x3e3430f8b1281e7 0x964079811102ba 0x2e745f88295022e))) (q (q (w 0x4240e185750af2 0x2d1438e84a901a6 0x1bcc37b804314ea 0x22405f81690cfe) (w 0x5cc494801f02c2 0x19e402f802306da 0x10c279881a817f 0x6a2079c0f901d6)) (q (w 0x9641068165022a 0x2e745f88295022e 0x4240e185750af2 0x24a40b084a901a6) (w 0xf1c47e836d02e6 0x17c33c80bf01e6 0x4c02fc023003e 0x8c02f8393017f))))) (q (q (q (q (w 0x5cc6a28b4c81e7 0x10c079807906da 0x239446f80bf000e 0x58400f802300be) (w 0x8e0d882de803f 0x1cc4a689e31029 0x3ac02183df09e6 0x89a02fc0e501f2)) (q (w 0x1e60ab859109ca 0x5cc4668d970045 0x12b4490815507fe 0x238c47680730932) (w 0x1c03083df1792 0x16440728a3507aa 0x235c46e840d003e 0xdb40568298817f))) (q (q (w 0x3ce2b2856d08be 0x1cc476816b20ad 0x3cc55b83a1059e 0x238c4f786f10f0a) (w 0x164405f8a35000e 0x235c46e840d003e 0x1cc1848b92817f 0xb1c41b410f91ba)) (q (w 0x52420483668223 0x1446e85690a46 0x3dec37887851c62 0xdb4087818b106e) (w 0x3bc27b88d7003e 0xdc208ac0bf02c2 0x23947b288f5010e 0xc3c08a88e30332)))) (q (q (q (w 0x10340b0804301de 0x21e05f88d711ba 0x2f0c6d684730fdd 0x1cc25688e511de) (w 0x2f242758b591aea 0x21c00381c307be 0x2374206801f01ca 0x2343f74087817e)) (q (w 0x23bc43f8473022b 0x117c2918bbb0f66 0x48e002856d0ad2 0x45c25285450a35) (w 0x1bec0b48165021e 0x3012087c1230f1e 0x940a4864d0812 0x15a4676852311ea))) (q (q (w 0x1bc422f87851776 0x20dc08c8bc71422 0x21c46b8161021e 0x10341c5836d000a) (w 0x992012c01f017e 0x5243f784150a4e 0x156c26d88ef0336 0x94472819309f2)) (q (w 0x141b6838b02e6 0x2fc46e801f02c2 0x148c28b4025810e 0x3d947a4837111ea) (w 0x238c02188d70aca 0xd4430288f4821f 0x64c051883711da 0x2b14550810f11ca))))))))) (q (q (q (q (q (q (q (q (w 0x238c4f786f314ea 0x235c46e840d004a 0x9da012c087017e 0x1a0437884710f0a) (w 0x23944f788ef1422 0x13ac4718b591aea 0x9426880070386 0x235c05f8683010e)) (q (w 0x7c2c888dd11ce 0x28142454025881a 0xfc29184cb0ad2 0x2f2407280050792) (w 0xf9c043cab70952 0xcd451a80d3017f 0x43e206801f02c2 0x1b2c0b9906713dd))) (q (q (w 0x92c3c780090df6 0xf540b0856501e6 0x40fc33989cd1e46 0x2c8a079c4310af2) (w 0x2d141ff85d706da 0x5fc23b86f314fa 0x2adc0c984ed046e 0x15d42bc903f01e6)) (q (w 0x11344a98f950862 0x940b086731e46 0x7c206810f146a 0x19fc01240f39f26) (w 0x2f2464c8394821f 0x70c25484f300f2 0x24a4087804309de 0x3cc206801f02c2)))) (q (q (q (w 0x48e1e38024821f 0x21547bc84710251 0x4ac24c8ac51786 0x208c40788290de6) (w 0x17c4a68bc9052a 0x103407281e501d6 0x13cc275810f004a 0x70c0f980731aea)) (q (w 0xf540b080f30032 0x3c7202fc01f0246 0x264c2388bb90aa6 0x8a094c985131a) (w 0x11c464c876f0172 0x2dc4db89cf0932 0xa540948fdf0a4a 0x2f5c02a83ff00b6))) (q (q (w 0x15a422f852314fa 0x1bc45a287850ada 0x164402f81690de6 0x13ac268810f081a) (w 0x7cc0398d75084a 0x58407980190386 0x17e00f812307aa 0x5cc61282e91625)) (q (w 0x2b205cc29506da 0x1c7405c412986da 0x278c37986f714ea 0x1cc275805f1306) (w 0x58400c81c303e6 0x4a4012810f07aa 0x7c20680f30246 0x148c02a891280bf))))) (q (q (q (q (w 0x1bc43c285691fbe 0x240448188151486 0x13cc0f9807300be 0xf5400c81c309d6) (w 0x94079810f0246 0x7e0b0801f081a 0x9607e81010045 0x2d7c53e8091092d)) (q (w 0xcc6e7856680ab 0x1e3c4a686d48067 0x17e5e1856d0256 0x233c1cf80670c01) (w 0x246467828480cf 0x318205cc2a71335 0x7c02c40f3803e 0x1cdc3f1905281fb))) (q (q (w 0x2e447a85290bd6 0x2d6447188e502e6 0xb1207ec8ef01fa 0x386c37487e7095a) (w 0x1e5407e85b313ca 0x7c06a80f3003e 0x7c06a40fd86da 0x43e4f883ea8203)) (q (w 0x13a091c04f16b1 0x35c7134129803e 0x1e6c6a280270166 0x279447188dd02c2) (w 0x389c5f580d68257 0x279437883590f0a 0x1fbc039810e8277 0x4ac09d8f1502ce)))) (q (q (q (w 0x238c46e89e509ca 0x3cc0b981230252 0x3f41b6801f11ca 0x3ce00f8e1b0202) (w 0x2cc40e4849d15ad 0x2d6207ec1571082 0x40400f87950092 0x5cc53b87ee821f)) (q (w 0xffc2ea8bca8247 0x121c4c484590bd2 0x742094c0731a8a 0x2f2c58980cb0806) (w 0x29d4562871d063e 0x1bcc37b8235067a 0x278c77288551746 0x14a409182ad0252))) (q (q (w 0x12401e88e311ea 0x23ac473810f13ca 0xdb40b9820d0202 0x7c0b087950172) (w 0x1374131404981e6 0x139405a845f0822 0x1c4f2838b007a 0x3cc0808c6111ba)) (q (w 0x7c70d8049003e 0x6b2024c01f1c1e 0x7c81e40cb8b82 0x7e00f807d0092) (w 0xe7400780150161 0x102421c8922801f 0x7c18840158cd2 0x2c67f587a88093)))))) (q (q (q (q (q (w 0xea48098c3f02ad 0x7c04f40f38756 0x7c1b781308203 0x1f9c64686e8821f) (w 0x12540e185f48247 0xe1c1c482b90253 0x4ae33c81011252 0x296a09dc31910e1)) (q (w 0x63c3f588c91d9e 0x21dc72a813b1062 0x4ee00f885b10e2 0xe920a1c1811071) (w 0x2d5c148828b069a 0x2a846458b5d165a 0x15ac3c4878715da 0x1fc42f5853908e6))) (q (q (w 0x60448288811226 0x5e42c886830286 0x4ac06a813b0306 0x19e408780b90202) (w 0x50c0c0890c8287 0x43c05c812b0276 0x21a40c089028173 0x27a05cc01f0172)) (q (w 0xf600f80b9007a 0xb8402982a30185 0x16dc33f86790086 0xf47e2801f013e) (w 0xf608780d50172 0x78420a80050291 0x6c47f440b9882a 0x43e0ef81728187)))) (q (q (q (w 0xdda095c2510451 0x9b40b9413b84a2 0x51613781728287 0x5ca04ac09502e5) (w 0x99c0b9409b8136 0x5562f081728293 0x354a0abc25118e5 0x9446ee415d84a2)) (q (w 0x5b61288dea82d7 0x38ba0b8c48502e5 0x944753417984a2 0x60e458817282ff) (w 0x40b20c5c26102e5 0x135c0b9418d84a2 0x64e1158172831f 0x163201ac03502e5))) (q (q (w 0x944050419584a2 0x666128856e8143 0x9520cdc251166d 0x94407d41a984a2) (w 0x6b61288c1c81f7 0x5ca0bec25102f9 0x19540b941b38652 0x2b612880ac839f)) (q (w 0x5ca022c04502e5 0xd4c0b941d185aa 0x76e128821883a7 0x5ca018c03102e5) (w 0x1540b940098012 0x5ce1ed817280ab 0x2c4201ec03d0091 0x13ac54c4049981a))))) (q (q (q (q (w 0x7c01e810103bb 0x1fa2080c03d030e 0x4042c7418789c6 0x9a00fc01f007a) (w 0xae201ec0d705c6 0xda080c5230662 0xde20a825f1902 0x18aa0efc9290385)) (q (w 0x17e423c840b0316 0x3fe07f87348317 0xf840a483b10af5 0x1f5c02b85d901fa) (w 0x269c03983ee81fb 0x914065862c8293 0x26404f40cb89ba 0x3ea04cc01f01aa))) (q (q (w 0x15e40178061026e 0x4de2df860c81f7 0x1560e1839900a9 0x78600f841f10d1) (w 0x1862106c5291a1d 0x2b428942178bd2 0x11cc11f87f28433 0x249c48e8cc107de)) (q (w 0x26a2111c91f125a 0x7220f6c3c503da 0x184195853b02aa 0x73c0c981bb0066) (w 0x15e468c80370306 0x24a444682190067 0x55606a86790132 0x7c47b80291205)))) (q (q (q (w 0x24740228a948327 0x247c4968ad91982 0x19e40228512839f 0x7c0e7803b01aa) (w 0x64c0f28099111a 0x19e42e68ed102aa 0x34c48e403b81aa 0x24b456c8cc1152a)) (q (w 0x2572022c01f123e 0x114014899d0e2a 0x7940aa81930076 0x22342e6801f1da2) (w 0x35433c85790132 0x11607d85128077 0xec02287d70075 0x144a01dc0d50cf2))) (q (q (w 0x26401d804589d6 0xcac0d681c88077 0x183c0bf41558022 0x12c40e283b502ff) (w 0x554045874b058a 0x223401b8d190066 0x3d2045c9290af2 0x5fa07ac41b0282)) (q (w 0x7242de81db037e 0x67c07a815d081e 0x3d64948579111a 0x24a401d80dd038d) (w 0x35404c86790af2 0x2661d8824c8077 0x13cc40a82f70039 0x7c47b89051102))))))) (q (q (q (q (q (q (w 0x1e411f8c288283 0x48c16d840482ab 0x19e401d815d8fce 0x67e0228f9082ff) (w 0x1d1440a83311e01 0x1540a084f3092a 0x216c08481931202 0x40f47c980e10fae)) (q (w 0x19e40cf89030cfe 0x223a0a0c01f11ee 0x2054039823f2062 0xf5427984e50476) (w 0x243400f88f70326 0x40f433f80e11f26 0xf540f98054835b 0x4cc01f409b8136))) (q (q (w 0x14e44808839037f 0x71676387df0a46 0xa4c4b482f71439 0x5dc0ba87f1102a) (w 0x26c47e81c5008e 0x19e448181ad10b6 0x244c2f5801f11ee 0xec485890d0282)) (q (w 0x40f433f80e11f26 0x19fc7c980e109d6 0x50600f813a8137 0x17a452f806d0d09) (w 0x1b677f86c70e8a 0x200429185e91cd9 0x1b603683310572 0x13940a0804111fa)))) (q (q (q (w 0x5fc3ca867f01c2 0x23dc01d86791f22 0x240c04d890d003e 0x7162288900835b) (w 0x3840e1801509e6 0x19e406a81930cfe 0x244c481828311f6 0x26c0d686731222)) (q (w 0x64e00f88f7121a 0xed40ccc0410331 0x6fc48041c78386 0x39b402385230a52) (w 0x3840e388fd0d8e 0x64c42d867f207a 0x244c33985eb1222 0x23ec33c8903035a))) (q (q (w 0x7c47b803b1216 0x11e0cf809b121a 0x26e00f8003013d 0x125435a82131109) (w 0x193402a83d5075e 0x67e16488168327 0x1e120d6cad909e6 0x3dd40aa83310d7a)) (q (w 0x64c1d784951076 0x24740ac81ad00aa 0x7c48f8a950212 0x1f5c494864d008e) (w 0xec0bf87950cf2 0x2ac3a241558136 0x7c01440ab8706 0x37ec256824e8327))))) (q (q (q (q (w 0x7cc04a81450046 0x3c402a83d503a2 0x19fc07084e50212 0x24a4326801f02aa) (w 0x5fc3ca86790fae 0x184a04ac09b0076 0xcc43f58a2f14c2 0x1541ea84950012)) (q (w 0x2bfa0a2c7d710d2 0xae42f482f70662 0x9c2f2815b101a 0x4240a2886309e6) (w 0x25442e886f1532 0x1e543eb8575003e 0x26c33c803b02fe 0x1cac06c8030804f))) (q (q (w 0x21c427281090916 0x21c40c985130fae 0x7c0138927133a 0xec0bf87950fae) (w 0x4ea013c09b0cf2 0xc6013801f02c2 0x7c09d81c70a25 0x5fc3ca86791252)) (q (w 0x25601d80270136 0x21a4438806d10c5 0x2540c080d990ba 0x19e4023801f0062) (w 0x88a013c0270136 0x13cc00a881701d6 0x45c0cf403180aa 0x245c085803f09e6)))) (q (q (q (w 0x14a40244055803e 0x4e402a891d02b2 0x2174018891915b2 0x19e406a87d7152a) (w 0xec492809b008e 0x7c48f8027125a 0x205c726891c8063 0x245c0e184f3002a)) (q (w 0x154059891c8093 0x12456c8e2d0272 0xc406a8a9502c2 0x9c04d892d123e) (w 0x7c33c80470076 0x288c7cb81388093 0x21740e3891915b2 0x19e406a8a950092))) (q (q (w 0x249c48b809b008e 0x9c496803b124a 0xc6018801f123e 0x3ac039810d1011) (w 0x540f9800905ee 0x13cc0e183d5105e 0xec00f88770052 0xffc57940498032)) (q (w 0x11cc7468a7d0ff6 0x24039805f08be 0x70c1ea801503e6 0xec00f802909e6) (w 0x35401880270cf2 0x26c33f80e10032 0x78202ac0470fae 0x70c1ea80150012)))))) (q (q (q (q (q (w 0x35401386790076 0x26c33f80e10032 0x2c45dc40098fae 0x34c491857507fe) (w 0x218c76385231302 0xce402a8ed10012 0x26c01386790092 0x11c3eb80d50062)) (q (w 0xde2004c67f01c2 0x70c4148049802a 0x273c438802909e6 0x19fc07080190012) (w 0x19e400f80d50fae 0x26018809b004e 0x208400a82f9157d 0x19e400f84f30386))) (q (q (w 0x268c49e809b008e 0x45c55f4055804e 0x13cc0e18821173a 0x21a402a80f10952) (w 0x2ae407087d70036 0x7c004893d1346 0x26c01380470cf2 0x1cc44740098062)) (q (w 0xf54417887703e6 0x255c27981c70386 0x6c66a896c8037 0x19e47db89cb0f1e) (w 0x35401d809b004e 0x38400480310506 0x18c4c540558cfe 0x70c413886f002a)))) (q (q (q (w 0x18e4a384f3038e 0x297c0318cd512c9 0x2a5c39e87450de2 0x19fc07080551a4a) (w 0x26c02386790506 0x35401d80090062 0x20a4024887080ab 0x19e427981c70386)) (q (w 0x273c4a580310136 0x6044384049804e 0x19fc07080490326 0xc402380d500aa) (w 0x8bc4d140498012 0x24024899d1336 0xc401380470076 0x9e27b83088013))) (q (q (w 0x24018c0450135 0x1161e681c88013 0x216c01480910a25 0x7c47b809b0012) (w 0x11e06a87d71206 0xb6416d81291975 0x33a024c7e70246 0x180c0fd83670386)) (q (w 0x16940cd817902fa 0xb8c0fe40558b6e 0x19fc070809100c7 0x11c06a80550afe) (w 0x26c004803b11f6 0x94a023c009002e 0x11c06a805105ae 0x11e04d80090c22))))) (q (q (q (q (w 0x2561d7859d1a19 0x2c620888890561 0x2400f801711ed 0xa43eb885a8167) (w 0x5c07089030122 0x26c06a801f0cfe 0x712067c0b30012 0x216c27981c300ea)) (q (w 0x244029802904e6 0x5c07089131206 0x1844028801f0cfe 0x33c0c6857f0166) (w 0x26c06a80470012 0x304a004c0310076 0x14e46874017821e 0x6c40d58b468063))) (q (q (w 0x351c1a387b30077 0x5c3088051000a 0x129428d40178b6e 0x7c0018858808f) (w 0x1d63eb80518012 0x386c06b83070a79 0x237463080490f2a 0x17a04dc0750012)) (q (w 0x37e423983670c02 0x1cc11f81430fde 0x318402487950136 0x23bc46e88d700ea) (w 0x17e004885911ca 0x238c06d87871fbd 0x23946308e1b000e 0x17c47a833910b2)))) (q (q (q (w 0x2400f88d911ae 0x2234019405f8fae 0x70c1d780788067 0x2661da809880f3) (w 0xf641fd897d10fd 0x237400280990476 0x143c47f8e908133 0x258c602883706ca)) (q (w 0x3d24291852b0572 0x1e4021809911c6 0x2447288dd11ae 0x3d34116409b8c9a) (w 0x1fbc14980ab05e2 0x7c46c809b047e 0x237401988e511de 0x2403a805f081a))) (q (q (w 0xffc62687328137 0x20dc1a385190e92 0x19242ba82b3183e 0xec432d84a5071a) (w 0x11cc0e040ab91ba 0x24477801f0fde 0x238c05581728167 0x8fc03c8043050e)) (q (w 0x26c47a83390166 0x23bc46b801f11b2 0x237401988ed11ca 0x2403a805f081a) (w 0x17e3eb88588067 0x1f4019c0090066 0x2e437380a28137 0xcc04d82cf005a)))))))) (q (q (q (q (q (w 0x26e3eb800911ba 0x13ec21a81710339 0x13e40fa86850586 0x238c25b81708157) (w 0x23d403880cd0fde 0x13ac021840d0156 0x237442c80030232 0x2364019802d106e)) (q (w 0x26c47688d7003e 0x4a019c7d70012 0x3bc0a4409b8012 0x77c07e88e306ce) (w 0x235c46c88e50136 0xc0c5854111ea 0x2374019801f10b2 0x237412940ab8012))) (q (q (w 0x7c42c80030316 0x1f5c00480ab0066 0x60c68c81ec8157 0x2446e80130af2) (w 0xc02f40ab8156 0x2ae004801f0156 0x2d6432f80070161 0x12447a8071022e)) (q (w 0xc01a87ef18c2 0x235c00f88d90066 0x243ca88ed11ba 0xd6004805f0156) (w 0xbc440980ef0175 0x8b404a836708be 0x235c46c864d001a 0x103446e88e710fa)))) (q (q (q (w 0x74c2c8861116fa 0x2442c80030122 0x17e01a8033003e 0x238c29c8017106d) (w 0x17c47a820d1a1e 0x2ac46b88d90066 0x2164001840d006a 0x6ca00bc01f0012)) (q (w 0xcec0068d7309f6 0x5c4728483005a 0x21640018b7d03a6 0x240198611003e) (w 0x103401a85910156 0x129c19140038fae 0x1cc04781a6801b 0x12bc09f851a802f))) (q (q (w 0xf0a019c00510fe 0x196445e8bc90206 0x75410f81990946 0x26c51a821b11c6) (w 0x7c46b88dd11e6 0x1444f280030012 0x25c020816c806b 0x19c402183a109c6)) (q (w 0x1444f280030cda 0xd600488f3006a 0x1012020c0ad0115 0x504001405f9afe) (w 0x1564523836880e3 0x35c0e18df9092a 0xd4326800f003e 0x23e2758b3c801f))))) (q (q (q (q (w 0x1ef42cb859915f9 0x31428540ab8506 0x2043788a6f04ae 0x1d62040c0850a6a) (w 0x1934349879509d6 0x2ce02b8540810b 0x2c5205ccd7308b1 0x11e41398d73118e)) (q (w 0x236205dc5b70bbe 0xdea062c009003e 0x3cc20c8093074e 0x33e25681e28127) (w 0x34e04b810507a5 0x3c04980cf10fd 0x2427280f301ae 0x3e038803501a6))) (q (q (w 0x238c0078a1711e9 0x23bc70d8283000e 0xc00488d711ca 0x23d2007cc61018a) (w 0x23bc476851f02ba 0x236446b88e711ca 0xd40018009003e 0x3e007879518c2)) (q (w 0xd4001840d0081 0x17c1624041801e 0x26404b887e80bf 0x17c2e78d99000a) (w 0xd40018071038e 0xada02fc00911ba 0x12bc0198db51fea 0x25f400588ef0132)))) (q (q (w 0x5dc6c188368067 0x5d47488c048127 0x11cc2ee88370776 0x239446e80930fde) (w 0x238c6d7864d11de 0x2d1454d88008127 0x5c58a871b0662 0x44019809300e6)) (q (w 0x1240e3857500be 0xa0c28f88f50026 0x23944778d0511da 0x236446b88e711ba) (w 0x1c401a8009003e 0x3e0018041001e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7084261361771176714298),(1,13893058606),(2,14698537099),(3,120410952581174),(4,1523767),(6,1121513417150193778),(7,131956429414586),(9,942134),(10,8523382168583600185458),(12,136903627661470),(13,343046002763443771904540787769430352724015),(14,8701401337294232373236341236031513),(15,1581242),(17,69823399115048315239088262),(18,69823399115048315708956810),(19,616563963110808377805149184142),(20,571996005596667457995060813855),(21,1080982120619196528),(22,15100780598),(23,1058472920454586482),(24,616566985867709923645450575901),(26,16644694202),(27,9298240006267967594703),(28,1292595219824869423),(29,75264524642092370478841990),(30,76473745627638126414938226),(31,990912328974418034),(33,14362820694),(34,8523350638987960705218),(35,990912328840200306),(36,9335174021862082953330),(37,1771099123350428106766),(38,479138343840596640478417246265181223534617),(39,126458534969398),(40,16644522142),(41,1121528813870309552),(42,76473745654668521614360623),(43,1085496716705767610),(44,128658297282746),(46,34155954793723862473629710),(48,1058472920454709362),(49,76473745654659724179161202),(50,15436316700),(51,9187564045425673199823),(52,9887873682463994781706),(53,72845713686610036628406411),(54,626472919717040038660369031215),(55,6530440166857366487054),(56,13893058718),(58,16644522030),(59,4612122917623384465464),(60,9187518998432672399502),(62,1884385),(64,1022660879583570851240069029903),(65,12987588811662686134369),(66,626472924366164553917410263154),(67,5030609578618569501707679044616223),(69,616566683784306418469295308914),(70,1040445877024596103),(71,136904298676339),(72,1121528813870309583),(74,9335151512112833601730),(77,1523827),(78,1058456975187476648),(79,16643448862),(80,72845602992627645978632239),(81,1058472921126355058),(82,29319808766378283138105373),(83,86321930878992),(84,1040430481513177223),(85,747749939867752461023859564586),(86,8671010164368804298799),(88,41875732783973988844894913459260088514),(89,9335137998013738795194),(90,75264524660118318021623984),(91,3357676757270472679446),(92,76171219020335036124225678),(93,343046002966314916919167823490926292361258),(95,5030609578618385016248144520691743),(97,74962256293700565766062214),(98,1523776),(99,52174511276858908223245567086349860904),(100,76473745609623726764548210),(101,75264524660116667814510737),(102,7084261361771176714269),(103,1121514516863148146),(104,16644595767),(107,76473745627640875797987442),(108,42041886280968200050322748698159079454),(110,1121525515335147634),(111,1099002568590942322),(112,1753174),(113,6775072593529606585026371066912782),(118,29319661219454987001913369),(119,117658348617751),(120,67707889606682459985420319),(122,5050914273561038202606918623445039),(123,15101165762),(125,71032915266497702964117551),(127,173181470777435),(128,1139547602573566013),(136,6442893340),(137,1855545173246148655),(138,8523332624584819523600),(147,76473450479741743960539250),(149,1053936882281431087),(150,264946674421302480245042307089),(151,2914878327861679611935),(152,15771877406),(154,5050891984292105296092227779297334),(155,9187519004480456212649),(160,12483543087),(163,1085494517749325969),(165,74957570217160815873015855),(166,176479200354383),(167,874015893279261768013310058510),(171,5132046386646391757549858316222511),(175,1040449725315358862),(181,1040455772025176111),(193,9187537021624724111406),(195,76473450461724046714699890),(198,76171514199766513923932207),(199,72846340934458086419210286),(202,7674777888648294653999),(208,130869909614858717284786190),(212,8523413693780991475759),(215,23112760260769941792373380069988960975714641854578),(216,124804368777350),(219,14905419600110310195234),(220,873791246241448070),(221,76171182131329593450250374),(222,873797843311214726),(225,136903627735234),(228,116561924391106),(229,15054128499942016950351),(230,4888632705347529655972022144327722),(234,76171477229694073698738230),(235,1080947480969355321),(236,10847144912192706764806),(237,8671014676761907445807),(238,136904298446878),(239,1121514518406971506),(243,136354475909272),(244,37783101309053562094321711),(247,1621361843598065703),(250,1139534415615557826),(251,118211191783577),(252,15089589791725851959306),(256,5132066196709740773098595042852978),(257,911199133143534076117038268470),(258,1139532216458084546),(262,616566985867709923647195455547),(266,1040445326933696657),(267,61149295034321960945753504327458455586),(269,136354139676786),(270,76473229046746468576673906),(271,8523391177432659148914),(272,9335173996571838972018),(278,1139547610493157490),(283,123709488201922),(291,76473745654661922396938354),(292,1121528813870252205),(297,136904298823874),(299,122414291183444772698447894),(302,2398328957551734112270),(309,8670956119523740680386),(319,76473192180276620386910322),(326,76171514199766513923891408),(331,132505983795249),(333,252556089988697558548417167366),(334,9335151509363584729282),(340,66196436693305054948745230),(343,9187564043226314309777),(344,623997044324487271618218393794),(348,1139547609687883890),(349,11142914320168420458531),(350,11289920815357093109778),(351,102816485367922),(353,626472924366164548418442690754),(361,123709487775768),(363,9335174030110903509197),(366,23878683284364725808521241),(369,9335174018015201607794),(374,8892389116447922077810),(381,136352327991353),(385,23878683279856727799078929),(386,8634071641874446803142),(387,14832771266),(390,34155733486830477375823897),(402,9335156003616356540603),(409,1040449725315358735),(426,9335038907827223019674),(428,157788307988571),(431,72846451641947976074018930),(432,166029410197518),(435,136902889455769),(450,1058472919313989746),(454,1121520566727778418),(455,76473745654662473562210418),(456,75264524642054434038751261),(457,136354139619382),(459,5313099190226263466006),(464,1040455223410811022),(465,264949393471234821048244518918),(470,10551893424772149927961),(473,1117025213437395058),(475,1085485721588998279),(477,1139532215182966941),(479,42041723972166515267553268678324084790),(480,37782879903088132489469969),(485,42041866001037499677332962344336638066),(502,226507784724571),(504,98968060395688),(508,75264672184530761503932530),(510,11806479219254303776797),(514,9335174029561348718773),(518,115),(520,1085484072456282306),(521,1121528814138876018),(526,1121516168144322706),(528,70730241089747271422132338),(529,1053962173263995018),(531,1630361895557537869),(533,1012731670813146649329471389730),(534,34154552751084674673197070),(544,5132066194593862289307869608345714),(545,1080969473349263407),(546,139102248255676),(551,986406526230118514),(561,1139547606868705363),(583,1085494517279621265),(585,986399382491603098),(586,1139547608681250930),(593,118211795902578),(596,120410953375858),(598,118211661160562),(602,8892285520462017511618),(605,1013430327111704779),(606,1441288230401482800),(607,1017933926738837618),(608,986406525491798130),(614,1139534415615680706),(617,1058470170803470504),(621,1013431426891710658),(622,1085484072456175761),(628,16711991521),(638,1837523629186318408),(642,1139531116543623282),(646,76473192207307015183794383),(649,1753143),(655,309519165923802827066224107567),(662,14942313110800872046621),(673,155186539809358292502740654338078587346978),(676,76473229078270016700874946),(678,1139547610023698546),(683,1139527816330846322),(686,1013393482733314071),(696,1085496716772851885),(697,8744711567872341065870),(699,132506252238926),(700,129208120270962),(707,237502901002331),(708,76473745587108476802629746),(709,76473450376141908490027165),(718,1085495068377809090),(719,1072086299564922611997169934350),(723,1121528814138876129),(730,13282196222757367775272),(733,124836680667673518697365535),(737,130869909614858166656557073),(739,126456722808896),(743,1139547609016713330),(748,8892389109850986635458),(771,75264524556531677361733805),(785,1062978720179241074),(787,9335174015814769016946),(791,1008927826928795800),(792,8671010155020405497970),(793,9187564032778806075537),(798,134705409843314),(804,134154512908402),(805,7158178972145177116786),(806,139104933027954),(811,1531950),(834,1139547610761887858),(836,4464621025927287545903),(841,9335133493865563725938),(847,1139534964968824946),(861,1058473471284658290),(873,3318029),(884,1139547610090717298),(885,3416349),(886,124259109585010),(887,5276061569846257901590),(888,3383583),(895,1085496717980688557),(898,1121520566459342962),(900,3186983),(903,3350823),(904,9187564043226314358990),(906,4169319980766740209695),(908,2398346971951317467174),(910,3481903),(916,3383607),(931,8634062628076712550547),(933,8338910223695174844530),(941,986399381619105906),(942,2398324453953180459022),(943,11843296142911737389103),(945,309519165923762285324668370958),(957,32342160285471891861487630),(961,1035908187906162790),(970,15705358563),(973,1080977166776803382),(985,990912325082046578),(987,24763965520),(996,11585118278274758623261),(1003,1302574),(1004,1121520564580032626),(1005,68312389324379838768627766),(1006,4169450593402942357552),(1008,7708172341677700124820318760296474),(1012,76473450461718548955234418),(1014,1139543211507310793),(1024,1139547610761625714),(1029,1139534962686836850),(1042,15436283928),(1058,1121511768487010418),(1065,2398346971400487780369),(1077,1139535512979595432),(1082,1139534963089514610),(1087,80273610948662),(1094,1139547610694869106),(1095,2398324453952106733582),(1107,990912327095312498),(1108,9335151504415446753448),(1109,2951834876848101343246),(1111,2914918868503522131982),(1118,1139528917520367730),(1120,614091105937023891002551746674),(1124,508966138030718993),(1127,136905372786883),(1128,2031731),(1129,76473450488742895968469198),(1130,8634067138824910782578),(1136,34155069282443883503108113),(1151,1121530463137374361),(1169,990912328974811250),(1176,616552779366268206736076750962),(1185,1032495794575179479080858001434),(1190,981868287690530839),(1196,111225787599529898595065903),(1201,1139547609687761010),(1210,37783101309053562094215197),(1212,15705227370),(1216,9298167939323516395550),(1224,2914918868504595914774),(1231,1017931725836279922),(1236,9187537018878160076914),(1245,15705358442),(1247,15436824666),(1248,16644882646),(1266,2031846),(1272,1058459725644046478),(1274,3547457),(1275,9335174030106943537182),(1280,3383599),(1291,4612122917623384465456),(1298,1441214007528063023),(1304,16644694215),(1306,2031830),(1309,282280554095039643588122443794),(1311,70730683825120790760251596),(1312,1771099123350428139534),(1313,1288059732078305294),(1319,2398328957552807952398),(1320,1771099121151404851214),(1322,2398346971950243561486),(1327,3514721),(1331,1116979029519302672),(1334,436899745752383536),(1335,3383643),(1337,67705454140998943064186894),(1338,3416379),(1342,1040449725382910154),(1352,16644685902),(1354,14362869824),(1356,14362591262),(1358,16913186940),(1360,3416445),(1363,9298140911124588765262),(1365,16644292638),(1366,8855364983772758269967),(1369,16644571200),(1370,1589907020788990000),(1371,16644833376),(1376,3383631),(1388,8855365002463449587776),(1390,2398328957551734079502),(1391,563003284097794077),(1398,3481969),(1402,3383659),(1418,2398346971951317467150),(1424,2398346977998698528794),(1442,3416427),(1446,3579060207453001211918),(1448,2398346971400487747601),(1454,13577366650333239574576),(1468,1121528813870096557),(1474,8634058125577939419334),(1480,648548036309671951),(1483,563003284097728541),(1487,26296350451642499535708185),(1496,1441220604597829661),(1500,13356005721448725102666),(1507,1288061931101593622),(1508,1040449725517127830),(1515,1058460275534569670),(1518,1441220604597829685),(1520,9298194926832661831741),(1521,1053962174002225353),(1522,136349642924089),(1525,23624130657),(1526,1441255792191217711),(1530,1441187618846277661),(1532,37782510941179012280967216),(1534,968389382498762887),(1536,1085491219147604103),(1541,111225344855148633803726895),(1543,76473561110659443088392348),(1548,27649646684),(1560,76473561092630749182853276),(1562,37782879876059934434238478),(1564,1058472916629209118),(1565,1058466323049701515),(1576,1630427866926506058),(1584,1884275),(1595,1884247),(1598,2398346976348290105366),(1599,1139544860908806301),(1612,118211594018951),(1633,24361312348),(1634,711652314142883979),(1649,127008761258150),(1654,193522435891229),(1666,1053944571010342955),(1670,1139544862318362829),(1671,616566985867709923647262564411),(1673,1085496717980852429),(1674,75264635291046463315312792),(1682,1441220604597854256),(1689,1121528812259319953),(1694,950312853863882826),(1698,927828388281180175),(1699,1135039612953878729),(1700,1044962122311327951),(1707,117269494144196338226946082),(1718,157240564899854),(1719,1288077325875011598),(1721,9298244509318241714379),(1726,571993285550277613113884500042),(1731,122105197422654854925770786),(1733,98967590600758),(1737,5111523776171343925250159546908719),(1750,932325396946477110),(1755,1288079523287638030),(1780,1040455773166624934),(1786,11806425149669825175577),(1792,127007486189734),(1794,129207784546474),(1796,15436611648),(1798,15436726350),(1799,15436873824),(1805,1884374),(1808,14631485530),(1809,1661890389269217327),(1810,15436333086),(1811,16913318012),(1813,126457662333006),(1822,1139539913509134509),(1829,2914878330610391531537),(1834,8855491084563197567006),(1864,123159665287320),(1882,13355924648408021327914),(1886,124806650757288),(1893,990912328102273181),(1903,16644964464),(1904,117657944973335),(1907,1035926881885814886),(1916,12322780866295170981919),(1921,2914801762269296582678),(1922,1288072927291629590),(1923,2398328957001978265617),(1926,15436218384),(1937,16644784218),(1939,16913465468),(1943,32342344752912628957028366),(1945,1058466322915647623),(1946,4612231007314788229180),(1948,16644276252),(1949,1121530463808970936),(1954,1085497267669303441),(1971,2914842299064660647967),(1981,1288061931101593614),(1996,1288055334031769617),(1999,138553901891708),(2004,309519165554827403298573901846),(2015,1058470170803527819),(2020,596757829619378413292138127536),(2031,193522435891291),(2032,15237573604870793191453),(2048,7084401006901038776476),(2050,1085496716705276043),(2053,13577312604388730609711),(2079,16644915306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575312 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4600488dd0165 0x23d4106806711c5 0x318402b81de802f 0xd400880171c36) (w 0x2446b801f11b2 0xdfc2f4875e8023 0x16741788685077e 0x1e540e685b71e76)) (q (w 0x4c32680490aea 0x235c00f88d9006a 0x244768d0511ba 0x3fc06340178006) (w 0x1dc50b81f104ea 0x244630800711c6 0xce47a833911ce 0xac441b8133008d))) (q (q (w 0x2ec291853911c6 0x386c0098d0f041a 0x5c47a83390066 0x237447280111a0a) (w 0x2400f88d911ae 0xd400780710006 0x461fc8f3a801f 0x3a009c8cf0075)) (q (w 0x23c007401780fa 0x8414d4033806a 0x150c08e811f03d6 0x23b45908b150e32) (w 0x22c14183371a0a 0x21f4477802d106e 0x2400f88d911ae 0x5c27585910006)))) (q (q (q (w 0xe0198035001e 0x72416b816f0171 0x120c2db85a709ea 0x5c27c80030aee) (w 0x1c401a8447001e 0x3c4014804e8007 0x7c46c885911ca 0x3e20680030012)) (q (w 0x1b447a40178fae 0xa0c47189e517f2 0x235c46f879b000e 0xc004801f11b2) (w 0x2704010c0170136 0x10c00f85c68067 0xc71540358042 0x24240a68d248077))) (q (q (w 0xec036867b1f3e 0x10c01980350506 0x8600b809b0042 0x24019c79b0295) (w 0xd600b80c50006 0x2fe447680f511c5 0x1e6c03688f50a3e 0x2446b88e711be)) (q (w 0x8404d800f0006 0xd400b80c50506 0x24472800911de 0x2c8200bc07d001f) (w 0xcdc4718d050242 0xa0c41b800701f6 0x235c01688d1146a 0x3c004801f11b2))))) (q (q (q (q (w 0x23bc0288075002e 0x103c12940218012 0x60c05180dd09a6 0x1a40a940358af2) (w 0x1b4c51d80bd02a2 0x1bac53a81b70636 0x844379830105fa 0x2e7c5e38c7d0416)) (q (w 0x65c0218ee11026 0xcdc473887d000e 0x20dc08c801f11b2 0x243f788d7005a) (w 0x30c416d84628077 0x3b840fa8495016e 0x19340cb84f901ee 0x13ac02180cd11ea))) (q (q (w 0x23b401d88e30802 0x23843f7809b006a 0x216441b83370232 0x236446b802d11be) (w 0x840018009003e 0x3dea01ac017001e 0x351441b83370072 0x236446b802d10b2)) (q (w 0xd40018009003e 0x244774035801e 0xe63eb8035806a 0x2b04576820301c5) (w 0x2fd439e87431402 0x1fbc41b846d00fe 0x7c46c88d711be 0x110c0bd80030012)))) (q (q (q (w 0x3c010801f030a 0x3e01c8017006a 0x1fbc41b8d050605 0x236446b802d11be) (w 0x5e0018009003e 0x2374004800f11dd 0x1034027400f8012 0xc004801f01e2)) (q (w 0x13ac0284021818a 0x2442c8e1b0042 0x7c01488e48043 0x8406280030012) (w 0x63c016819c8053 0x13ec2db8009003e 0x504028800f09ea 0x1112010c0210052))) (q (q (w 0xa64fb824916f2 0x86004802110b1 0x1fbc23582810259 0x1004052883702ee) (w 0x49c3eb88ed1a0a 0x23941d988e303aa 0x7c46c88d711be 0x26c01080030012)) (q (w 0x3a01ac00f13ca 0x1f5a01cc09b0766 0xe40518185002e 0xd44f2809b0042) (w 0xe61af8e1a806b 0x3c04d8009000e 0x7c0bb82008077 0x26c01a800f0006)))))) (q (q (q (q (q (w 0x13746b940418042 0x392c46a851d0fde 0x23d468783390a46 0x341470d85b70082) (w 0x1c09987d70076 0x26c01a800f0042 0x237c46b801f11b2 0x10600488e50006)) (q (w 0x364a023c7d70041 0x84007806302ee 0x7c46c80350136 0x239400188df11ae) (w 0x11c004804111c6 0x3c2098e1a8093 0x15a2027c0350136 0x27d452f837f0202))) (q (q (w 0xbc475a87ab0f52 0x23d402a822d0aea 0x341470d85b7041a 0x11c024804f11da) (w 0x26c007804111c6 0x235c00f88d9006a 0x24472800311be 0xae414b85428083)) (q (w 0x91c116900105e2 0x236441b833710fa 0x1f5c00488d7003e 0xd42db80210136) (w 0xc447a4049801e 0x23b402c867b0092 0x3c003803b0086 0x7c46c809b006a)))) (q (q (q (w 0x10441b88e511ae 0x117c05a40318012 0x1e1c692856b04e6 0x1f2415989430e7e) (w 0x386c03188f501fe 0xd400780030826 0x7c46c83370136 0x238c09088e50a56)) (q (w 0x10441b88d70062 0x34143eb403b8012 0xec4768401014a 0x10441b803111c6) (w 0x7c46c802111ca 0x2400188df11ae 0x1f5c01c80168007 0xc04d8007030a))) (q (q (w 0x3e004800f0042 0xc04d80a309d1 0x5a007c00f006a 0xc0078047030a) (w 0xe00488dd0042 0xdac0014009862a 0x5e15f8002801f 0xa00fc3570005)) (q (w 0x192c0014021844a 0xd609e80028063 0xa01cc32f0005 0x2415e403b86ba) (w 0x10e32b80028083 0xa023c3730005 0xc840014049865a 0x1461ad8002809f))))) (q (q (q (q (w 0xa02bc75b0005 0x1f6c00140598fb2 0x19e61d800280bf 0xa034c8450005) (w 0x229c001407190ea 0x1de765800280eb 0xa03fcfbf0005 0x24c4001408b8e8e)) (q (w 0x60048000811f 0xa004c3250005 0x38f4001409390d6 0x26637f8002812f) (w 0xa04dc8a90005 0x31fc00140a5933e 0x2d606480028167 0xe02001c02b0005))) (q (q (w 0xb441b88f50696 0x4710402b91b2 0x220a000c0e1153a 0x96a05bc1a50576) (w 0x7fc0d440b98746 0x1f7205dcde91a92 0xdfa05ec2830696 0x1012062c2ff0686)) (q (w 0x134215401f803e 0x31e0e5827504f6 0x96a064c73d0f0a 0x1c3c0fc81d9041e) (w 0x76405c40cd81d2 0x2e613d8d570e12 0x27d405c82fd17b9 0x9ec06681cb0f1e)))) (q (q (q (w 0x59c78280c101d2 0x280404480c90de2 0x2b041f640b98192 0x26aa060c4011df2) (w 0x3362c185852016 0x2f82069c41900fd 0x85424940d58322 0x14e44ba40db806a)) (q (w 0x223401e8e1a81bb 0xf440b5403d881a 0x38e20680430af2 0x15e403080a5020d) (w 0xf420689e501e3 0x3cc01789e481e7 0xf451a840d007a 0x3c601780f0807b))) (q (q (w 0x246440b8ad901d9 0x19fc6a240ed923e 0x3bc070828315ba 0x2b7437880c881e7) (w 0x22944e788ef1ade 0x26744b388291356 0x3bc07080f3155a 0x2bb410b862281e7)) (q (w 0x68c103823305a2 0x3c0c0258a550dee 0x164420680891e0a 0x237a07ac0430506) (w 0x75a07dc81b05ee 0x3b407980fb01ea 0x38461c803d0086 0x1c4420680f101de))))))) (q (q (q (q (q (q (w 0x103407885790d06 0x3b620680f1146a 0x76c4d485bd04d5 0x10c1c680f3826e) (w 0x28d420680a30af2 0x3b620680f101da 0x383c078c5bb0395 0x1cf41418e0d1c4e)) (q (w 0x3894512874514be 0x280457680b7019a 0x3824512873d0e86 0xc02180ed007a) (w 0x1e6c02e40b7881a 0x2247b38e0f11d6 0x10c20680030506 0xbdc42c405d81f6))) (q (q (w 0x382402e80cd901a 0x23d202ec0ed016e 0x239c4728813018e 0x20944d280c8816f) (w 0x2dc33e8e271c1e 0x1c7439e878506c2 0x2b7478286f70de2 0x32c3f740b78112)) (q (w 0x31e02182730502 0x68439e878f01e1 0x21f447380c70706 0x383c41284e501d6) (w 0x22405b89e51c4e 0x32e0988e0d0086 0x31c4df81a10b0d 0x209417b88e7000e)))) (q (q (q (w 0x10c0448e271c1e 0x13940668be5081a 0x1740658be501f6 0x386c01e80ed1c12) (w 0x2ec441b403d81da 0x1cf202ec8f5005a 0xf2065c8371fc2 0x15b201ec0ed00fa)) (q (w 0x1034559806315b2 0x21741d686f10f0a 0x10c40b891911b2 0x247203ec91f152a) (w 0xa346b98fdf1246 0x15b422f8ad90b6e 0x1f44968ab3152a 0x1e1401e891f081a))) (q (q (w 0x236442e83ad0de2 0x382402188171232 0xa0c0368a7280fb 0x22420680630006) (w 0x26c2c4406d8086 0x19342208d15019b 0x1c540198ab681db 0x1034001804300da)) (q (w 0x3c620682e28067 0x1d14078801d12b5 0x237c54880fb1bea 0x257c445895d1036) (w 0x103402180030066 0x123c10288d2803b 0x11ac139862b100e 0x20b4154888f08be))))) (q (q (q (q (w 0x224003821b0952 0x10c20680631522 0xec2ab87e88067 0xcc7918f2f1e72) (w 0x2adc81f8a910112 0x1034021801d00c6 0x15a4291809a803b 0x1e6c3c28147055e)) (q (w 0xe5c5a686f108be 0x351446f88e502d2 0x3bc51a867f0c9a 0xf4206801d01c2) (w 0x238a00ec07d0086 0x2394003879b0ec6 0xa0c38a88ed11ea 0x10c044840d0006))) (q (q (w 0x6842c388e28067 0x239c47a88e5000e 0x10340298273025e 0x290a04dc0430112) (w 0x20b445680c90de2 0x224339812f1366 0x238c55a8fde81e3 0x239c40980070172)) (q (w 0x40fc79380f110fa 0xcc04d82fb156e 0xce2c88043081a 0x113c210808b1989) (w 0x59408b80830117 0x1cf43a286f114be 0x103402180031bea 0xf44b6895d00fa)))) (q (q (q (w 0x20e46f881b01d6 0x297c2548aa70ad1 0xe0c75e874500d2 0x63413982ab054a) (w 0x3c1c3fb808300a6 0x237c54880fb01d6 0x10c019895d1036 0x74206807d007a)) (q (w 0xc04104804c8067 0x1bc456e804b0f0a 0x204c47281690172 0x21f44738d4511be) (w 0x3bc54e89790cfe 0x164400e803301c2 0x7603e8043007a 0x1f44f2806d1c19))) (q (q (w 0x3ac05b4033803a 0x324781404b85ee 0x3c144c886f10b36 0xef469e84e0809b) (w 0x100402680e50182 0x1c47589bf0a52 0x2094025887d11ce 0x10c4dd8e271c1e)) (q (w 0xf40198e0d081a 0x7470d801d00fa 0x10c03180d8803b 0x388c6054033881a) (w 0x10340218e550006 0xd45cb88308097 0x3f7c433404d8116 0xe0c3a28a5f009a)))))) (q (q (q (q (q (w 0x21dc025805304e6 0x2aac33e886d0066 0x21a4431803d081a 0x203403e885905ee) (w 0x7600e8a99003a 0x74019c4eb1565 0x18c0c389e48097 0xb7438a83310006)) (q (w 0x361a026c40d0086 0x14b447984bd018a 0x1bc41f284eb0e7a 0x36dc45588af0ef6) (w 0x238c41b84010236 0x239c4768007005a 0x1034044804d10fa 0x13ac548404d8086))) (q (q (w 0xf4025804d00c7 0x3ce2025c01d05a6 0x3c9c403834b0322 0x14c06a8f0c809b) (w 0x3c1c0018273009a 0x1c5433e812f05ba 0x10c2ae82f70ce6 0x30d441b404d881a)) (q (w 0x23d4003802d11c6 0x10c044804d11da 0x12c0198063081a 0xce00e803d05a6) (w 0xb5c15c8bed11dd 0x103402180f70aa2 0xbc41398134807b 0x2a7402e802b07fa)))) (q (q (q (w 0x20dc378873d007a 0x19fc6a2802d02d2 0x3bc63b8a95146a 0x74021803301c2) (w 0xcc0ee8aaa8067 0x94a00ec047003a 0x1034326854d1a1a 0x13645eb841c8067)) (q (w 0x35c10e84ad060e 0x13c313403d881a 0xf6206803d0b9e 0x103402180ad13c9) (w 0x5aa01ec01d007a 0x15241e68ce30152 0x15e440586ed012e 0x18c2025c40d0086))) (q (q (w 0x25c01883f107b2 0x15e4025807101a6 0xf470d404b881a 0x22f201ec01d0096) (w 0x2d424a404b809e 0x8a026c40d0386 0x65422d80750982 0x15a422f8523170a)) (q (w 0x2adc3a28a5f0ada 0xc0f38ab3144a 0x7417d83d50086 0x44c5594023881a) (w 0x2aac07281690de2 0x10d4355863d09c2 0x8dc2668a7d00e6 0xbec011827f0742))))) (q (q (q (q (w 0x7405d83d5009a 0x1034001803d0086 0x14ac0598064809b 0xeec60740538a46) (w 0x14c53683310572 0x38241418e0f137e 0x193406f808509de 0x1e5434f80030086)) (q (w 0x2794206803d009a 0x12c222404d809a 0x27a025c40d0822 0x79c51f8007010e) (w 0x24402180bb007a 0x74026804b081a 0x55c0578fc880a7 0x14c28684bb0846))) (q (q (w 0x12c53e819508b6 0x7401e804307aa 0x13641824053809a 0x10441c786e905c6) (w 0xc2031c40d0d3e 0x12a425f81af1932 0x104403183cb000a 0x14c3ca869f014a)) (q (w 0xf400e840d009a 0x3a4431782c2809b 0x3b418981fb1c02 0x14e206801f003a) (w 0x2a5454c842d11dd 0xcc42b980730cfe 0x94c14e8495086a 0x1934029869309f2)))) (q (q (q (w 0x103402680ef01c2 0x28d400e803d0086 0x14e0268e1b009a 0x23400b808f0071) (w 0x34cc24383130126 0x2a54783867f0fde 0x38400282470256 0xbc400e804300aa)) (q (w 0xe6206864d1e76 0x131415c804f0b9d 0xe43f684ff0b3a 0xf401985b70052) (w 0x14c206804d01de 0x386c0268a35003a 0xd640b44029809a 0x247c48e892d01d6))) (q (q (w 0xce42e881711b2 0x207c01cc14f1fbd 0x223c4108823101e 0x5427580430036) (w 0x1e4039840d0386 0x239401c88f48037 0x6c43e88e711c6 0x70c00a84eb0086)) (q (w 0x6e03c8073081a 0x21644c0830d10d1 0xcc141801b101a 0x1e4001801500e6) (w 0x7402184eb0386 0xda00dc029081a 0x1edc4ac40338af2 0x2ee42918cc2806f)))))))) (q (q (q (q (q (q (q (w 0x17c0d885750f66 0xffc01b845f011a 0x232441b87ef01b6 0x23d414185eb172e) (w 0x144c47788e511da 0x10c2068033000a 0x74014801b152a 0x2d4422f8114807b)) (q (w 0x20dc2f5834b017a 0xb447688f510fe 0x2a64021867f11de 0x13e426d8075152a) (w 0xa40028033007a 0x7400d80ef01c2 0xa400d8001081a 0x121c6b980da8037))) (q (q (w 0x3c1c56f87ef106e 0x38433f8a9d11ca 0x16dc048801105e2 0x103402182ed1a8e) (w 0x1d460080128023 0x16dc24184db1ae6 0x1420682ed1a8e 0x4c0088a988027)) (q (w 0xa404880ef152a 0x244000801d0036 0x46014801d0036 0x6ec70d84a917f9) (w 0x1034014841500ae 0x4e008801d000a 0x102422b83071245 0xc40e183d70982)))) (q (q (q (w 0x6e002840d097e 0x7400987951c36 0x6e404e40138022 0x15c402b8f33037a) (w 0x103400284150bb2 0xe3400d80b0807b 0x1034009803d0f2a 0x4e0088029003a)) (q (w 0x70a00dc0111c11 0x1cc3ff803d93e2 0x19f417b888f1e0e 0xe2026c8250086) (w 0xf45c840398506 0x44201ec04300e6 0xf452a80390696 0x26fc026887d11ce))) (q (q (w 0x14e02182831c4e 0x1e3c7ef84eb11c9 0x239c01e859f00ab 0x389c41280eb10fa) (w 0x4c0148053129a 0x10340018283003a 0x4c402180110036 0xbbc0da804080a7)) (q (w 0x1e7c1f481ef0b6a 0x2d7480581250e4a 0x1ca4576816504ae 0x227439e87430de2) (w 0x3ac33e82f71bea 0x17ac0218283081a 0xd1428381e88083 0x164c2d881b71772))))) (q (q (q (q (w 0x95c055900b0412 0x280457a8aed02ca 0x17ac39e87430de2 0xe40408c1880af) (w 0xd2447281b70a52 0xe04015830105fa 0x10c14180570706 0x1f8201cc8e710fa)) (q (w 0x58c1a284750a66 0xe8c3b684fd00f6 0x16c40fc8427149e 0x83c2d785930b2e) (w 0x2bb40558b5d2016 0x28045378af51542 0xe0c39e873f0e86 0x39c07485eb0506))) (q (q (w 0x174c2c9900a80af 0x1c6c5008b450f6a 0xc0417e83a30156 0xe407480e700ae) (w 0x10443e88e711d6 0x389c41289bf0bd6 0x10c00e84471376 0x386c00180531c4a)) (q (w 0x1a0c014840d0036 0x3b9a01cc0130022 0x18cc6c540418c66 0x14e20680590e0a) (w 0x33c00686071d79 0x1e0c0188273014a 0xedc33e9005009a 0x3c1c78684871a66)))) (q (q (q (w 0x10c41280eb05ee 0x1c14020400d881a 0x34cc006879500b2 0x3ac17b8f071e1a) (w 0x103441280430cfa 0x1067ef88e4801b 0xf406381a100a9 0x26fc71384e50086)) (q (w 0xa4009800d11ce 0x7400880390036 0x1366998052807b 0x1bc439e802b0081) (w 0x102015c2811f32 0x10608d8837005a 0x290416883010745 0x39c020885304ba))) (q (q (w 0xa043c7802b01d2 0x1347868b910b86 0x239c01e879511da 0x20944df800d10fa) (w 0x4c01480431c4e 0x74008801b0072 0x4470d80111c4a 0x112008cab3001b)) (q (w 0x10c018816b0dda 0x7fc1f84013881a 0x1d2c35d8385002e 0x2e009800b07b2) (w 0x103451a80bf0175 0x1bbc1d040138086 0xbec00180230506 0x10340568011001a)))))) (q (q (q (q (q (w 0x223a001c01d0086 0x79c0398f4504e6 0x29f451f845b086a 0x19cc4168807090e) (w 0x1cc0378f44802f 0x28fc22d843503ce 0x5c3f7848714fa 0x4417d8f070006)) (q (w 0x28d402180ad1462 0x740068013081a 0x17401680ca8007 0x126425185010aba) (w 0xc0728bc917c6 0x3c9c05680131e46 0xbec0148043146a 0x742068011001a))) (q (q (w 0x344f2800d1556 0x13cc001c00f008e 0xd7c01980f2801b 0x10c446838d001a) (w 0xc2008c40d0af2 0x12a425f802f00ce 0x4e51a840d0af2 0x3470d40118022)) (q (w 0x279200dc011002f 0x1fba008c01b0022 0x34000401b8b86 0x1034008888d003b) (w 0xa62798e1a8047 0x2b72011c023002d 0x3812015ca5105ca 0x38c06181c90042)))) (q (q (q (w 0x15e401780a50d3e 0xffc4c84021881a 0x2a447d48f26805b 0x184056802101ca) (w 0x28d455b8edf1e46 0x4420680431872 0x8601189e50046 0x8400b840d0825)) (q (w 0xef4016807e802f 0x294072816b1182 0x28d45488061005e 0x15e400b80210086) (w 0x34c005402d881a 0x26401680bb1a26 0x4420680430af2 0x4c400b89e50042))) (q (q (w 0x4627d80028017 0x2792009c0230025 0x2792009c0130046 0x103401180130146) (w 0x151c066400b8016 0x7c326836711fe 0xd9a009c003081a 0xc206864d012a)) (q (w 0x382010c5b7002f 0x8e07280f9089e 0x2e42006c00d0a25 0xc0218073004e) (w 0x17c3d58c50804f 0x36c04681a107fe 0x1e6c3f78005004e 0x20dc01b88c908be))))) (q (q (q (q (w 0xa0c47a85eb01ba 0x23b447388ef0026 0xa002c40d0086 0x35cc03b40138312) (w 0x15a42b6852308be 0x4c3f785c30f1e 0x8447a8391106e 0x239c43e80050b6e)) (q (w 0x1c70d804311b2 0x2c206800d11ca 0x200421f8366800b 0x23fc110896300a2) (w 0x1034001801f0c9a 0x2003c00b003a 0x1d74015400189e6 0x16dc00b8000801b))) (q (q (w 0x140148003000e 0x13cc54c40018006 0x2acc000c0010006 0x2a44199800c800b) (w 0x28d476f87150506 0x10c0008003000a 0x942568bc8800f 0x29f40af805b1b5a)) (q (w 0x28d4006c003081a 0x117c3cd84730fde 0x239447988ef0d12 0x10c000800711b2) (w 0x13c1aa87e8800f 0x1fa2009c40d0092 0x4c28286490012 0x451a840d0952)))) (q (q (q (w 0xaac0ab4009800e 0x1fa40258fc90126 0x10c05d81f709ce 0x4e206821f0006) (w 0xec273848f0b15 0x9cc140884f100e 0x2a44044812f1e5e 0x2adc81f8f230ce6)) (q (w 0x2c00180430026 0x2400280070002 0x1fa2002c001146a 0x3cbc41b803b09ce) (w 0x10c0098d4511be 0x2c476840d0006 0x23940048a3511c6 0x160038001000a))) (q (q (w 0xfa004cd6d0045 0x4e378878517d6 0x4c01a8ced1e71 0x4e79386f10f0a) (w 0x22400980091e09 0x140218ab71522 0x7da004c40d0002 0xc2068009002a)) (q (w 0x10341c98001146a 0x299c42740098002 0x10c0448f2f0782 0x35f2009c6730006) (w 0x1ac25a802507fe 0x4c54883d509ce 0x40fc7918f270a52 0x1c0008003156e))))))) (q (q (q (w 0x28d400580050012 0xf0405340138002 0x1e3a00ac00311be 0x2847ef800d0036) (w 0xc00a815f09ce 0x10c47188e710fa 0x3cd41a58837146a 0x23cc47a88e30a52)) (q (w 0x4c46c88e511da 0x2c00380050012 0x2aac00089e50002 0x13b400140018002) (w 0x11c0008011146a 0x640684001801e 0x2374000867f126a 0x470002))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h80 h91 h95 h108 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575312 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3913,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1007 82),Z1866,Z2789⟩,⟨⟨Z314,Z3985,Z314,Z314⟩,Z1190,Z2044,(R u59 Z3042 59)⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,Z1411,(R u108 Z2275 108),Z3491⟩,⟨⟨(R u80 Z810 80),Z4123,(R u80 Z810 80),(R u80 Z810 80)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3741⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3931,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,Z1901,Z2901⟩,⟨⟨Z350,Z4007,Z350,Z350⟩,Z1222,Z2091,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z628,Z4072,Z628,Z628⟩,(R u95 Z1474 95),(R (R Z2328 u111 111) u125 125),Z3543⟩,⟨⟨(R u80 Z828 80),Z4139,(R u80 Z828 80),(R u80 Z828 80)⟩,(R u34 Z1715 34),Z2636,Z3800⟩⟩,⟨⟨⟨Z194,Z3950,Z194,Z194⟩,(R u82 Z1103 82),(R u98 Z1949 98),Z2948⟩,⟨⟨(R u1 Z417 1),Z4023,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1271,(R u34 Z2135 34),Z3325⟩,⟨⟨Z659,Z4091,Z659,Z659⟩,Z1510,Z2359,Z3616⟩,⟨⟨(R u82 Z907 82),Z4156,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1752,Z2690,Z3848⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3968,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1158,Z2013,Z2998⟩,⟨⟨Z471,(R Z4039 u91 91),Z471,Z471⟩,(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),Z3434⟩,⟨⟨Z724,Z4107,Z724,Z724⟩,Z1541,Z2379,Z3670⟩,⟨(R Z964 u91 91),Z1796,(R Z2749 u119 119),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3917,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1027,Z1880,Z2799⟩,⟨⟨Z320,Z3992,Z320,Z320⟩,Z1197,Z2051,(R u59 Z3080 59)⟩,⟨⟨(R Z564 u91 91),Z4059,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1433,(R (R Z2297 u47 47) u61 61),Z3498⟩,⟨⟨(R u80 Z814 80),Z4127,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u95 (R u80 Z1638 80) 95),(R u98 (R u82 Z2577 82) 98),Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3936,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1072,(R u34 Z1910 34),(R Z2908 u119 119)⟩,⟨⟨Z372,Z4011,Z372,Z372⟩,Z1226,Z2102,Z3223⟩,⟨⟨Z633,Z4076,Z633,Z633⟩,Z1479,Z2332,Z3572⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4144,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u98 Z1730 98),(R (R Z2645 u119 119) u123 123),Z3808⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3956,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),Z1962,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4027,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,(R u98 Z2151 98),Z3337⟩,⟨⟨Z665,Z4095,Z665,Z665⟩,Z1515,Z2364,Z3620⟩,⟨⟨(R u82 Z914 82),Z4161,(R u82 Z914 82),(R u82 Z914 82)⟩,Z1770,Z2697,Z3854⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3972,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u95 Z1166 95),Z2019,Z3016⟩,⟨⟨Z517,(R Z4043 u91 91),Z517,Z517⟩,(R u59 Z1356 59),(R u108 Z2254 108),Z3451⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4111,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1547,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3686⟩,⟨(R u18 Z971 18),(R u34 Z1811 34),Z2753,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3922,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,Z1887,Z2859⟩,⟨⟨Z336,Z3996,Z336,Z336⟩,Z1201,Z2057,(R u108 Z3113 108)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4063,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1440,Z2307,Z3521⟩,⟨⟨(R u80 Z818 80),Z4131,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u34 (R u1 Z1666 1) 34),Z2594,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3940,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1077 18),(R u98 Z1932 98),Z2912⟩,⟨⟨(R u80 Z394 80),Z4015,(R u80 Z394 80),(R u80 Z394 80)⟩,Z1234,Z2112,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z639,Z4080,Z639,Z639⟩,Z1500,Z2339,Z3591⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4148,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 Z1736 98),Z2654,Z3817⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3960,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,(R (R Z1984 u47 47) u55 55),Z2966⟩,⟨⟨(R u65 Z443 65),Z4031,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1299 18),Z2170,Z3373⟩,⟨⟨(R Z692 u16 16),Z4099,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1526,Z2369,Z3641⟩,⟨⟨Z924,Z4165,Z924,Z924⟩,Z1780,(R (R Z2721 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3977,(R Z295 u66 66),(R Z295 u66 66)⟩,(R Z1178 u119 119),Z2028,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z524,(R Z4047 u91 91),Z524,Z524⟩,Z1394,(R u108 Z2258 108),Z3460⟩,⟨⟨(R u95 Z762 95),Z4115,(R u95 Z762 95),(R u95 Z762 95)⟩,(R u127 (R u95 Z1594 95) 127),(R u80 Z2476 80),Z3703⟩,⟨(R u18 Z981 18),(R u98 Z1826 98),Z2768,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3926,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1051,Z1894,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z345,Z4000,Z345,Z345⟩,Z1214,Z2064,Z3194⟩,⟨⟨Z621,Z4067,Z621,Z621⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3536⟩,⟨⟨(R u80 Z822 80),Z4135,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u98 (R u65 Z1692 65) 98),(R u59 Z2609 59),Z3774⟩⟩,⟨⟨⟨Z146,Z3945,Z146,Z146⟩,(R u18 Z1089 18),(R u98 Z1942 98),(R u59 Z2927 59)⟩,⟨⟨Z406,Z4019,Z406,Z406⟩,Z1248,(R u34 Z2122 34),Z3318⟩,⟨⟨Z652,Z4084,Z652,Z652⟩,Z1504,Z2345,Z3602⟩,⟨⟨(R u82 Z901 82),Z4152,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u98 Z1742 98),Z2679,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3964 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),Z2992⟩,⟨⟨(R u65 Z450 65),(R Z4035 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1316 82),(R u108 Z2198 108),Z3397⟩,⟨⟨Z705,Z4103,Z705,Z705⟩,Z1534,Z2375,Z3651⟩,⟨Z941,Z1791,Z2732,Z3873⟩⟩,⟨⟨⟨Z307,Z3981,Z307,Z307⟩,Z1186,Z2040,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z531,Z4051,Z531,Z531⟩,Z1401,(R u108 Z2266 108),Z3465⟩,⟨⟨(R u80 Z806 80),Z4119,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1606,Z2525,Z3733⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),Z2782,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3914,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1009 82),Z1872,Z2793⟩,⟨⟨Z315,Z3987,Z315,Z315⟩,Z1191,Z2045,Z3071⟩,⟨⟨Z551,Z4056,Z551,Z551⟩,Z1412,Z2276,Z3493⟩,⟨⟨(R u80 Z811 80),Z4124,(R u80 Z811 80),(R u80 Z811 80)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3932,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1065,Z1903,Z2904⟩,⟨⟨Z351,Z4008,Z351,Z351⟩,Z1223,Z2093,Z3220⟩,⟨⟨Z630,Z4073,Z630,Z630⟩,(R u95 Z1475 95),Z2329,Z3553⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4140,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 Z1716 34),(R (R Z2641 u119 119) u123 123),Z3801⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3951,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1107 82),(R u98 Z1950 98),Z2958⟩,⟨⟨(R u1 Z420 1),Z4024,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,(R u34 Z2137 34),Z3327⟩,⟨⟨Z660,Z4092,Z660,Z660⟩,Z1512,Z2361,Z3617⟩,⟨⟨(R u82 Z909 82),Z4157,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1763,Z2691,Z3849⟩⟩,⟨⟨⟨Z244,Z3969,Z244,Z244⟩,(R u95 Z1160 95),Z2016,Z3003⟩,⟨⟨Z472,(R Z4040 u91 91),Z472,Z472⟩,(R u59 Z1345 59),(R u108 Z2250 108),Z3437⟩,⟨⟨Z735,Z4108,Z735,Z735⟩,Z1542,Z2381,Z3680⟩,⟨(R Z967 u91 91),Z1799,(R (R Z2750 u119 119) u125 125),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,Z1881,Z2802⟩,⟨⟨Z330,Z3993,Z330,Z330⟩,Z1198,Z2053,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,Z1436,(R (R Z2299 u47 47) u61 61),Z3500⟩,⟨⟨(R u80 Z815 80),Z4128,(R u80 Z815 80),(R u80 Z815 80)⟩,(R u95 (R u80 Z1640 80) 95),(R u98 (R u82 Z2583 82) 98),Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3937,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1074,(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z377 u16 16),Z4012,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1227,Z2103,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z634,Z4077,Z634,Z634⟩,(R u95 Z1484 95),Z2333,Z3579⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4145,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 Z1731 98),(R (R Z2646 u119 119) u123 123),Z3809⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3957,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),(R (R Z1979 u47 47) u55 55),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z426 1),Z4028,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),(R u108 (R u98 Z2154 98) 108),Z3339⟩,⟨⟨Z671,Z4096,Z671,Z671⟩,Z1516,Z2365,Z3632⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z4162,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,Z1777,Z2699,Z3855⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3974,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1167,Z2020,Z3017⟩,⟨⟨Z518,(R Z4044 u91 91),Z518,Z518⟩,(R u59 Z1357 59),(R u108 Z2255 108),Z3452⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4112,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R u127 (R u95 Z1583 95) 127),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3688⟩,⟨(R u18 Z972 18),(R u34 Z1812 34),Z2755,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3923 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1044,Z1888,Z2871⟩,⟨⟨Z341,Z3997,Z341,Z341⟩,Z1202,Z2058,(R u108 Z3117 108)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4064,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,(R Z1441 u91 91),Z2309,Z3524⟩,⟨⟨(R u80 Z819 80),Z4132,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u34 (R u1 Z1668 1) 34),(R u59 Z2596 59),Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3941,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),(R u98 Z1936 98),(R u59 Z2914 59)⟩,⟨⟨(R u80 Z397 80),Z4016,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1235,Z2114,(R Z3228 u125 125)⟩,⟨⟨Z648,Z4081,Z648,Z648⟩,Z1501,Z2341,Z3594⟩,⟨⟨(R u18 Z890 18),Z4149,(R u18 Z890 18),(R u18 Z890 18)⟩,(R u98 Z1737 98),Z2665,Z3823⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3961,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1132,Z1991,Z2972⟩,⟨⟨(R u65 Z446 65),Z4032,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1303 18),(R u59 Z2186 59),Z3378⟩,⟨⟨(R Z694 u16 16),Z4100,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1530,Z2370,Z3642⟩,⟨⟨Z934,Z4166,Z934,Z934⟩,Z1781,(R (R Z2722 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨Z300,Z3978,Z300,Z300⟩,Z1182,Z2031,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z525,(R Z4048 u91 91),Z525,Z525⟩,Z1395,(R u108 Z2259 108),Z3462⟩,⟨⟨(R u95 Z767 95),Z4116,(R u95 Z767 95),(R u95 Z767 95)⟩,(R u127 (R u95 Z1595 95) 127),(R u108 (R u80 Z2479 80) 108),Z3706⟩,⟨(R u18 Z982 18),(R u108 (R u98 Z1827 98) 108),Z2778,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3928,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1053,Z1898,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z346,Z4004,Z346,Z346⟩,Z1215,Z2076,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z622,Z4068,Z622,Z622⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3538⟩,⟨⟨(R u80 Z823 80),Z4136,(R u80 Z823 80),(R u80 Z823 80)⟩,(R u98 (R u65 Z1694 65) 98),(R u59 Z2614 59),Z3793⟩⟩,⟨⟨⟨Z172,Z3946,Z172,Z172⟩,(R u18 Z1094 18),(R u98 Z1943 98),(R u59 Z2928 59)⟩,⟨⟨(R u1 Z411 1),Z4020,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1259,(R u34 Z2125 34),Z3319⟩,⟨⟨Z653,Z4085,Z653,Z653⟩,Z1506,Z2356,Z3613⟩,⟨⟨(R u82 Z902 82),Z4153,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u98 (R Z1745 u66 66) 98),Z2680,Z3831⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3965,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),Z2994⟩,⟨⟨(R u65 Z452 65),(R Z4036 u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1319 82),(R u108 Z2200 108),Z3399⟩,⟨⟨(R u80 Z712 80),Z4104,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1535,Z2376,Z3652⟩,⟨Z950,Z1792,Z2736,Z3874⟩⟩,⟨⟨⟨Z308,Z3982,Z308,Z308⟩,Z1187,Z2041,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z536,Z4052,Z536,Z536⟩,Z1404,(R u108 Z2268 108),Z3467⟩,⟨⟨(R u80 Z807 80),Z4120,(R u80 Z807 80),(R u80 Z807 80)⟩,(R (R Z1627 u16 16) u31 31),Z2537,Z3735⟩,⟨(R u82 Z998 82),(R u108 (R u98 Z1839 98) 108),Z2783,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3915,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1021,Z1874,Z2794⟩,⟨⟨Z317,Z3988,Z317,Z317⟩,Z1192,Z2046,(R u59 Z3073 59)⟩,⟨⟨Z556,Z4057,Z556,Z556⟩,Z1413,Z2281,Z3495⟩,⟨⟨(R u80 Z812 80),Z4125,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u95 Z1634 95),(R u34 (R u18 Z2560 18) 34),Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3934,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1069,Z1905,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z352,Z4009,Z352,Z352⟩,Z1224,Z2096,Z3221⟩,⟨⟨Z631,Z4074,Z631,Z631⟩,(R u95 Z1476 95),Z2330,Z3560⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4141,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 Z1720 34),(R (R Z2642 u119 119) u123 123),Z3803⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3952,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1109 82),Z1955,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4025,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1282 u91 91),(R u108 (R u98 Z2145 98) 108),Z3328⟩,⟨⟨Z663,Z4093,Z663,Z663⟩,Z1513,Z2362,Z3618⟩,⟨⟨(R u82 Z910 82),Z4158,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1764,Z2693,Z3850⟩⟩,⟨⟨⟨Z249,Z3970,Z249,Z249⟩,Z1161,Z2017,Z3004⟩,⟨⟨Z512,(R Z4041 u91 91),Z512,Z512⟩,(R u59 Z1350 59),(R u108 Z2252 108),Z3439⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4109,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1545,Z2435,Z3682⟩,⟨(R Z969 u91 91),(R u34 Z1800 34),(R Z2751 u125 125),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,Z1882,Z2804⟩,⟨⟨Z333,Z3994,Z333,Z333⟩,Z1199,Z2054,(R u108 Z3111 108)⟩,⟨⟨Z579,Z4061,Z579,Z579⟩,Z1438,(R (R Z2300 u47 47) u61 61),Z3505⟩,⟨⟨(R u80 Z816 80),Z4129,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1659,(R u98 (R u82 Z2586 82) 98),Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1075,(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z378 u16 16),Z4013,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1228,Z2106,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z637,Z4078,Z637,Z637⟩,(R u95 Z1485 95),Z2336,Z3582⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4146,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1732 98),Z2647,Z3810⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3958,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),(R (R Z1982 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4029,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1293 18),(R u108 (R u98 Z2157 98) 108),Z3341⟩,⟨⟨Z677,Z4097,Z677,Z677⟩,Z1519,Z2367,Z3633⟩,⟨⟨Z917,Z4163,Z917,Z917⟩,Z1778,Z2700,Z3857⟩⟩,⟨⟨⟨Z277,Z3975,Z277,Z277⟩,(R u95 Z1169 95),Z2021,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z519,(R Z4045 u91 91),Z519,Z519⟩,(R u59 Z1361 59),(R u108 Z2256 108),Z3456⟩,⟨⟨(R u95 (R u80 Z756 80) 95),Z4113,(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z756 80) 95)⟩,(R u127 (R u95 Z1588 95) 127),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3696⟩,⟨(R u18 Z973 18),(R u34 Z1815 34),Z2762,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3924,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1046,Z1892,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z342,Z3998,Z342,Z342⟩,Z1211,Z2059,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4065,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,Z1447,Z2311,Z3525⟩,⟨⟨(R u80 Z820 80),Z4133,(R u80 Z820 80),(R u80 Z820 80)⟩,(R u34 (R u1 Z1669 1) 34),(R u59 Z2602 59),Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3943,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1087 18),(R u98 Z1937 98),(R u59 Z2916 59)⟩,⟨⟨(R u80 Z399 80),(R Z4017 u91 91),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1236,Z2115,(R Z3229 u128 128)⟩,⟨⟨Z650,Z4082,Z650,Z650⟩,Z1502,Z2342,Z3595⟩,⟨⟨(R u18 Z891 18),Z4150,(R u18 Z891 18),(R u18 Z891 18)⟩,(R u98 Z1739 98),Z2671,Z3826⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3962,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),Z2978⟩,⟨⟨(R u65 Z447 65),Z4033,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1305 18),(R u59 Z2190 59),Z3392⟩,⟨⟨(R Z695 u16 16),Z4101,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1532,Z2371,Z3644⟩,⟨⟨Z935,Z4167,Z935,Z935⟩,Z1789,(R (R Z2724 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z302,Z3979,Z302,Z302⟩,Z1184,Z2033,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z529,(R Z4049 u91 91),Z529,Z529⟩,Z1399,(R u108 Z2261 108),Z3463⟩,⟨⟨(R u80 Z804 80),Z4117,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u127 (R u95 Z1599 95) 127),Z2488,Z3716⟩,⟨(R u18 Z983 18),(R u98 Z1828 98),Z2779,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3929,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1058,Z1899,Z2897⟩,⟨⟨Z347,Z4005,Z347,Z347⟩,Z1217,Z2083,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z624,Z4069,Z624,Z624⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3540⟩,⟨⟨(R u80 Z824 80),Z4137,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u98 (R u65 Z1695 65) 98),Z2623,Z3794⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3947,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1095 18),(R u98 Z1944 98),Z2946⟩,⟨⟨(R u1 Z414 1),Z4021,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1260,(R u34 Z2126 34),Z3321⟩,⟨⟨Z654,Z4086,Z654,Z654⟩,Z1507,Z2357,Z3614⟩,⟨⟨(R u82 Z903 82),Z4154,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1746,Z2681,Z3832⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3966,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,(R (R Z2010 u111 111) u119 119),Z2995⟩,⟨⟨Z459,(R Z4037 u91 91),Z459,Z459⟩,(R u82 Z1323 82),(R u108 Z2205 108),Z3424⟩,⟨⟨(R u80 Z713 80),Z4105,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1536,Z2377,Z3661⟩,⟨Z953,Z1794,(R (R Z2747 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨Z309,(R Z3983 u91 91),Z309,Z309⟩,Z1188,Z2042,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z542,Z4053,Z542,Z542⟩,Z1406,(R u108 Z2269 108),Z3488⟩,⟨⟨(R u80 Z808 80),Z4121,(R u80 Z808 80),(R u80 Z808 80)⟩,(R (R Z1628 u31 31) u64 64),Z2538,Z3738⟩,⟨(R u82 Z999 82),(R u108 (R u98 Z1840 98) 108),Z2787,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3916,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,Z1877,Z2795⟩,⟨⟨Z318,Z3989,Z318,Z318⟩,Z1196,Z2047,(R u59 Z3075 59)⟩,⟨⟨(R Z559 u91 91),Z4058,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1418,Z2285,Z3496⟩,⟨⟨(R u80 Z813 80),Z4126,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u95 (R u80 Z1635 80) 95),(R u34 (R u18 Z2561 18) 34),Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3935,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1070,(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z353,Z4010,Z353,Z353⟩,Z1225,Z2100,Z3222⟩,⟨⟨Z632,Z4075,Z632,Z632⟩,Z1478,Z2331,Z3561⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4142,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z3806⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3955,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1113 82),Z1958,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4026,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1286,(R u98 Z2148 98),Z3335⟩,⟨⟨Z664,Z4094,Z664,Z664⟩,Z1514,Z2363,Z3619⟩,⟨⟨(R u82 Z912 82),Z4160,(R u82 Z912 82),(R u82 Z912 82)⟩,Z1765,Z2696,Z3852⟩⟩,⟨⟨⟨Z261,Z3971,Z261,Z261⟩,(R u95 Z1163 95),Z2018,Z3015⟩,⟨⟨Z513,(R Z4042 u91 91),Z513,Z513⟩,(R u59 Z1351 59),(R u108 Z2253 108),Z3445⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4110,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1546,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3684⟩,⟨Z970,(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3920,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,Z1886,Z2805⟩,⟨⟨Z335,Z3995,Z335,Z335⟩,Z1200,Z2056,Z3112⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4062,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1439,(R (R Z2302 u47 47) u61 61),Z3506⟩,⟨⟨(R u80 Z817 80),Z4130,(R u80 Z817 80),(R u80 Z817 80)⟩,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3939,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R u34 Z1923 34),(R Z2911 u128 128)⟩,⟨⟨(R u80 Z387 80),Z4014,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1229,Z2109,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z638,Z4079,Z638,Z638⟩,(R Z1498 u125 125),Z2338,Z3589⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4147,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 Z1735 98),Z2653,Z3813⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3959,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R (R Z1983 u47 47) u55 55),Z2965⟩,⟨⟨(R u65 Z441 65),Z4030,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1297 18),(R u98 Z2160 98),Z3372⟩,⟨⟨Z690,Z4098,Z690,Z690⟩,Z1525,Z2368,Z3639⟩,⟨⟨Z922,Z4164,Z922,Z922⟩,Z1779,Z2710,Z3860⟩⟩,⟨⟨⟨Z288,Z3976,Z288,Z288⟩,(R u95 Z1172 95),Z2025,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z522,(R Z4046 u91 91),Z522,Z522⟩,(R Z1362 u31 31),(R u108 Z2257 108),Z3458⟩,⟨⟨(R u95 (R u80 Z758 80) 95),Z4114,(R u95 (R u80 Z758 80) 95),(R u95 (R u80 Z758 80) 95)⟩,(R u127 (R u95 Z1589 95) 127),(R u108 (R u80 Z2474 80) 108),Z3697⟩,⟨(R u18 Z974 18),(R Z1824 u44 44),Z2767,(R Z3901 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3925,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,Z1893,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z344,Z3999,Z344,Z344⟩,Z1212,Z2063,Z3177⟩,⟨⟨Z618,Z4066,Z618,Z618⟩,Z1455,Z2320,Z3527⟩,⟨⟨(R u80 Z821 80),Z4134,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u98 (R u65 Z1689 65) 98),(R u59 Z2603 59),Z3773⟩⟩,⟨⟨⟨Z139,(R Z3944 u91 91),Z139,Z139⟩,(R u18 Z1088 18),(R u98 Z1938 98),(R u59 Z2926 59)⟩,⟨⟨Z402,Z4018,Z402,Z402⟩,Z1247,Z2116,Z3317⟩,⟨⟨Z651,Z4083,Z651,Z651⟩,Z1503,Z2343,Z3596⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4151,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u98 Z1740 98),Z2678,Z3829⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3963,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2006 u111 111),Z2989⟩,⟨⟨(R u65 Z449 65),(R Z4034 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1306 18),(R (R Z2192 u44 44) u47 47),Z3395⟩,⟨⟨(R u80 Z701 80),Z4102,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1533,Z2374,Z3649⟩,⟨Z936,Z1790,(R (R Z2726 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z305,Z3980,Z305,Z305⟩,Z1185,Z2039,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z530,Z4050,Z530,Z530⟩,Z1400,(R u108 Z2265 108),Z3464⟩,⟨⟨(R u80 Z805 80),Z4118,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u95 (R Z1600 u91 91) 95),Z2512,Z3724⟩,⟨(R u18 Z985 18),(R u108 (R u98 Z1836 98) 108),Z2781,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3930,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1059,Z1900,Z2898⟩,⟨⟨Z349,Z4006,Z349,Z349⟩,Z1218,Z2088,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z626,Z4070,Z626,Z626⟩,(R (R Z1473 u31 31) u61 61),(R Z2327 u125 125),Z3542⟩,⟨⟨(R u80 Z826 80),Z4138,(R u80 Z826 80),(R u80 Z826 80)⟩,(R u34 Z1714 34),Z2630,Z3799⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3949,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1100,(R u98 Z1948 98),Z2947⟩,⟨⟨(R u1 Z415 1),Z4022,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1268,(R u34 Z2134 34),Z3323⟩,⟨⟨Z657,Z4090,Z657,Z657⟩,Z1509,Z2358,Z3615⟩,⟨⟨(R u82 Z906 82),Z4155,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1751,Z2682,Z3847⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3967,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1157 95),Z2011,Z2997⟩,⟨⟨Z460,(R Z4038 u91 91),Z460,Z460⟩,(R u82 Z1325 82),Z2211,Z3432⟩,⟨⟨Z722,Z4106,Z722,Z722⟩,Z1539,Z2378,Z3668⟩,⟨Z962,Z1795,(R (R Z2748 u119 119) u125 125),Z3877⟩⟩,⟨⟨⟨Z310,(R Z3984 u91 91),Z310,Z310⟩,Z1189,Z2043,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z545,Z4054,Z545,Z545⟩,Z1407,(R u108 Z2271 108),Z3489⟩,⟨⟨(R u80 Z809 80),Z4122,(R u80 Z809 80),(R u80 Z809 80)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2539,Z3739⟩,⟨(R u82 Z1000 82),Z1852,Z2788,Z3912⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
