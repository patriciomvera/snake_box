import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s1558841 : Store4 := (node (node (node (node (node (lf 90119) (lf 16443187381) (lf 132507057856689) (lf 90119)) (node (lf 10035244958226898321416) (lf 12953526449) (lf 3440927) (lf 10035244958226898321416)) (node (lf 10671546511) (lf 132505178595533) (lf 3375473) (lf 10671546511)) (node (lf 1433647) (lf 6376054863) (lf 126457662455886) (lf 1433647))) (node (node (lf 13356032135) (lf 100617260679318) (lf 7986798679) (lf 13356032135)) (node (lf 14161240211) (lf 127008023044231) (lf 3506479) (lf 14161240211)) (node (lf 1482925) (lf 5839167571) (lf 3416479) (lf 1482925)) (node (lf 96218677297294) (lf 1044962122311188646) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 11476885643) (lf 136902151184553) (lf 1056879) (lf 11476885643)) (node (lf 100615985488007) (lf 1486230763086635018) (lf 3408193) (lf 100615985488007)) (node (lf 1035927981128999046) (lf 118761685926086) (lf 1179664) (lf 1035927981128999046)) (node (lf 132503030849709) (lf 136905372803241) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 43432789811215) (lf 4362575925) (lf 3326211) (lf 43432789811215)) (node (lf 1946378259) (lf 100949364644900102929465358) (lf 3359063) (lf 1946378259)) (node (lf 11745452171) (lf 16711885013) (lf 113260301500446) (lf 11745452171)) (node (lf 3691421747) (lf 1639371844329504812) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 1204359) (lf 65424767508531) (lf 132506990543024) (lf 1204359)) (node (lf 9731956873) (lf 1679561) (lf 3178789) (lf 9731956873)) (node (lf 1302673) (lf 16174948559) (lf 3539313) (lf 1302673)) (node (lf 61026184060943) (lf 1777873) (lf 126458199326806) (lf 61026184060943))) (node (node (lf 756688309946753158) (lf 66524279136281) (lf 2039929) (lf 756688309946753158)) (node (lf 954862087519248530) (lf 1646665) (lf 3277107) (lf 954862087519248530)) (node (lf 30239724199943) (lf 1744981) (lf 3408255) (lf 30239724199943)) (node (lf 62126769446959) (lf 66528037642343) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 15944059559947) (lf 9150449853405299277976) (lf 909407) (lf 15944059559947)) (node (lf 6715326495144419672198) (lf 7315496973) (lf 3522881) (lf 6715326495144419672198)) (node (lf 3825606697) (lf 1777753) (lf 126454038577176) (lf 3825606697)) (node (lf 106114751783057) (lf 1941731) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 96217938927759) (lf 106115557073053) (lf 3514795) (lf 96217938927759)) (node (lf 253979) (lf 114912858267791) (lf 3391835) (lf 253979)) (node (lf 3020251149) (lf 16711884953) (lf 1294366) (lf 3020251149)) (node (lf 100617462112403) (lf 7584211047) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 2617368583) (lf 11437512781245968695318) (lf 8121131093) (lf 2617368583)) (node (lf 3422724115) (lf 1630279) (lf 3326245) (lf 3422724115)) (node (lf 1581213) (lf 14027432081) (lf 3342711) (lf 1581213)) (node (lf 11142328842871013457934) (lf 61029942616135) (lf 1884262) (lf 11142328842871013457934))) (node (node (lf 5033287691) (lf 94300641405253634983526424) (lf 136905574121688) (lf 5033287691)) (node (lf 30238650343447) (lf 14564270279) (lf 3424567) (lf 30238650343447)) (node (lf 127005338443943) (lf 16443416787) (lf 85771570872336) (lf 127005338443943)) (node (lf 62125695672337) (lf 13282160193960348811304) (lf 62125695672337) (lf 62125695672337))) (node (node (lf 9887797121271134789642) (lf 172627352436762) (lf 1056833) (lf 9887797121271134789642)) (node (lf 14563877015) (lf 14832771277) (lf 3457353) (lf 14563877015)) (node (lf 12416589993) (lf 66526426767385) (lf 86871887822876) (lf 12416589993)) (node (lf 132504104607917) (lf 1859787) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 113810124955787) (lf 1581121) (lf 3293453) (lf 113810124955787)) (node (lf 10478164998020038606868) (lf 113813011087502) (lf 3359079) (lf 10478164998020038606868)) (node (lf 11879686315) (lf 1810525) (lf 1425454) (lf 11879686315)) (node (lf 7852171315) (lf 7449927727) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 11208351879) (lf 101167352135846) (lf 16443408564) (lf 11208351879)) (node (lf 12013707411) (lf 127007486189767) (lf 3309867) (lf 12013707411)) (node (lf 864778000343957648) (lf 132505178546321) (lf 3187075) (lf 864778000343957648)) (node (lf 97318524477583) (lf 128108608413863) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 9597722763) (lf 136902151184567) (lf 1711438234930348092) (lf 9597722763)) (node (lf 118209782161559) (lf 15638143177) (lf 3506491) (lf 118209782161559)) (node (lf 127005338427527) (lf 1761367) (lf 113259361976336) (lf 127005338427527)) (node (lf 62126769446929) (lf 132506789404841) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 17043571204103) (lf 4362575901) (lf 3187075) (lf 17043571204103)) (node (lf 17044376608787) (lf 15906480269) (lf 3490127) (lf 17044376608787)) (node (lf 1400875) (lf 16711885015) (lf 126454307012636) (lf 1400875)) (node (lf 7084346957107568115856) (lf 1941613) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 113811198828687) (lf 1441222253865271344) (lf 3490073) (lf 113811198828687)) (node (lf 1288081172555055118) (lf 62127843434513) (lf 3244397) (lf 1288081172555055118)) (node (lf 15906250925) (lf 121510263619740) (lf 1490998) (lf 15906250925)) (node (lf 12685058227) (lf 62129856946225) (lf 12685058227) (lf 12685058227))))) (node (node (node (node (lf 155659) (lf 16443220149) (lf 132506789224625) (lf 155659)) (node (lf 10035389090457605750796) (lf 106115490054320) (lf 3473695) (lf 10035389090457605750796)) (node (lf 87421510402190) (lf 114912858316945) (lf 3408241) (lf 87421510402190)) (node (lf 26941189349391) (lf 6376054815) (lf 131955220676686) (lf 26941189349391))) (node (node (lf 13745036271623) (lf 1515577) (lf 7986798647) (lf 13745036271623)) (node (lf 14161436819) (lf 963883583378350214) (lf 3522863) (lf 14161436819)) (node (lf 12081004712) (lf 1522263958689046546) (lf 3539325) (lf 12081004712)) (node (lf 1450033) (lf 127558852591782) (lf 1450033) (lf 1450033))) (node (node (lf 13624369291) (lf 7084382990303170461848) (lf 1056863) (lf 13624369291)) (node (lf 118208171532423) (lf 13893214411) (lf 3440961) (lf 118208171532423)) (node (lf 1384489) (lf 118761685926038) (lf 136349106503696) (lf 1384489)) (node (lf 106114751783081) (lf 1080992019110232232) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 43433863553039) (lf 35738221912093) (lf 3350935) (lf 43433863553039)) (node (lf 1946378259) (lf 100949364644900102929432590) (lf 3424599) (lf 1946378259)) (node (lf 95669055742090) (lf 14564368537) (lf 117658348077086) (lf 95669055742090)) (node (lf 3557187603) (lf 16175177933) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 1204363) (lf 65424767508503) (lf 132506722107568) (lf 1204363)) (node (lf 14026940559) (lf 1745097) (lf 3195173) (lf 14026940559)) (node (lf 1581215) (lf 14027448465) (lf 3309941) (lf 1581215)) (node (lf 61026049810471) (lf 14765719760) (lf 131955757547606) (lf 61026049810471))) (node (node (lf 900812294115631238) (lf 35737953542169) (lf 66528440393833) (lf 900812294115631238)) (node (lf 1237015) (lf 4899528713) (lf 3309875) (lf 1237015)) (node (lf 56628540203047) (lf 5704933397) (lf 3473791) (lf 56628540203047)) (node (lf 62125695688721) (lf 62129454243913) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 24740957921293) (lf 4094058539) (lf 1720445434319454302) (lf 24740957921293)) (node (lf 7895918115861830975622) (lf 14027432139) (lf 3178821) (lf 7895918115861830975622)) (node (lf 11879653543) (lf 48934106603545) (lf 131951596797976) (lf 11879653543)) (node (lf 132504104607919) (lf 1941707) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 113810124972175) (lf 105565801316508) (lf 3547567) (lf 113810124972175)) (node (lf 85772310036618) (lf 114363102478534) (lf 3539291) (lf 85772310036618)) (node (lf 7315234859) (lf 136903761928345) (lf 136350046027806) (lf 7315234859)) (node (lf 12081062034) (lf 7584211023) (lf 12081062034) (lf 12081062034)))) (node (node (node (lf 2617434119) (lf 11437512781245968597014) (lf 8121131061) (lf 2617434119)) (node (lf 1812127763) (lf 56630687948871) (lf 3162407) (lf 1812127763)) (node (lf 1253521) (lf 132505178579089) (lf 3375481) (lf 1253521)) (node (lf 11142328842871013425166) (lf 65427989127239) (lf 136354877866086) (lf 11142328842871013425166))) (node (node (lf 2885902347) (lf 106115288719541) (lf 136905574121656) (lf 2885902347)) (node (lf 47830836387863) (lf 15638012103) (lf 3211577) (lf 47830836387863)) (node (lf 127005875314855) (lf 14832836821) (lf 86871082516496) (lf 127005875314855)) (node (lf 35737416572945) (lf 13282196222757367775272) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 918820095555379338) (lf 1548349) (lf 8658034753) (lf 918820095555379338)) (node (lf 12416393353) (lf 15906513101) (lf 3342667) (lf 12416393353)) (node (lf 15637815465) (lf 14564384981) (lf 100066027552796) (lf 15637815465)) (node (lf 132503030833297) (lf 1859755) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 113811198697611) (lf 35738222010417) (lf 3326221) (lf 113811198697611)) (node (lf 10478164998020038606860) (lf 1712209) (lf 3424615) (lf 10478164998020038606860)) (node (lf 12684992683) (lf 761885) (lf 136351119769646) (lf 12684992683)) (node (lf 4094107701) (lf 7449731119) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 13355835527) (lf 101167352135830) (lf 8121147495) (lf 13355835527)) (node (lf 12013723795) (lf 127008023060679) (lf 3326251) (lf 12013723795)) (node (lf 160532187676712) (lf 16174948497) (lf 3219847) (lf 160532187676712)) (node (lf 96768768688294) (lf 127008828350631) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 10403045515) (lf 136901614297257) (lf 1711438234393477180) (lf 10403045515)) (node (lf 100615985488019) (lf 8560262142083443769480) (lf 3522875) (lf 100615985488019)) (node (lf 127005875298439) (lf 65426780905495) (lf 117657408552976) (lf 127005875298439)) (node (lf 91882494582086001678942224) (lf 136904835915977) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 25839664226311) (lf 532541) (lf 3227907) (lf 25839664226311)) (node (lf 17044376608779) (lf 1695823) (lf 3539279) (lf 17044376608779)) (node (lf 3154468875) (lf 14564384921) (lf 131951865233436) (lf 3154468875)) (node (lf 8855234388183685070992) (lf 7584194637) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 6420178585566483398790) (lf 106115557171377) (lf 3391773) (lf 6420178585566483398790)) (node (lf 1288081172555022350) (lf 62127843418129) (lf 3309933) (lf 1288081172555022350)) (node (lf 15906349229) (lf 778327) (lf 136351656640566) (lf 15906349229)) (node (lf 12148170901) (lf 111225898279995991999184944) (lf 12148170901) (lf 12148170901))))) (node (node (node (node (lf 141838208024582) (lf 9002857885867424759956) (lf 132506990739664) (lf 141838208024582)) (node (lf 10035389090457605750792) (lf 696397) (lf 3490079) (lf 10035389090457605750792)) (node (lf 1302685) (lf 14027448521) (lf 3457393) (lf 1302685)) (node (lf 61026184060971) (lf 6375989279) (lf 1687630) (lf 61026184060971))) (node (node (lf 22541666230281) (lf 35737953558553) (lf 7986667575) (lf 22541666230281)) (node (lf 1220629) (lf 1035941177416278150) (lf 3244337) (lf 1220629)) (node (lf 1368103) (lf 118211795902611) (lf 3359103) (lf 1368103)) (node (lf 35737416622125) (lf 127008761233574) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 13624500363) (lf 9150449853405433594008) (lf 974959) (lf 13624500363)) (node (lf 118209782210711) (lf 13893197963) (lf 3473729) (lf 118209782210711)) (node (lf 3825541159) (lf 118761685827734) (lf 85772107743256) (lf 3825541159)) (node (lf 97318524493969) (lf 1117020816129196200) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 43433863667727) (lf 4362575917) (lf 3449251) (lf 43433863667727)) (node (lf 1946378251) (lf 100949364644899552838074382) (lf 3490135) (lf 1946378251)) (node (lf 3288703019) (lf 16711885001) (lf 126454441230366) (lf 3288703019)) (node (lf 3691405331) (lf 16175177901) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 9799024774) (lf 65424633258007) (lf 1085497268139327664) (lf 9799024774)) (node (lf 14027202705) (lf 1745101) (lf 3227941) (lf 14027202705)) (node (lf 1286297) (lf 132505178595473) (lf 3342709) (lf 1286297)) (node (lf 61026049810447) (lf 1884387) (lf 1753174) (lf 61026049810447))) (node (node (lf 1138699) (lf 35737953443865) (lf 113643749955258445145505848) (lf 1138699)) (node (lf 17044108140563) (lf 99135754527527676485877768) (lf 3326259) (lf 17044108140563)) (node (lf 10847144912192706764806) (lf 14564368595) (lf 3506559) (lf 10847144912192706764806)) (node (lf 35737416605713) (lf 62129454243881) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 42333143965709) (lf 172627352502314) (lf 1056889) (lf 42333143965709)) (node (lf 48932092846089) (lf 14832738507) (lf 3293509) (lf 48932092846089)) (node (lf 12416524455) (lf 48934106505241) (lf 1245208) (lf 12416524455)) (node (lf 132503030849681) (lf 1941675) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 113811198713999) (lf 105565801250972) (lf 3383707) (lf 113811198713999)) (node (lf 86871821664394) (lf 114363102478478) (lf 3318163) (lf 86871821664394)) (node (lf 7315267629) (lf 1558297154291384346) (lf 105564793733166) (lf 7315267629)) (node (lf 3825639475) (lf 7584210991) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 9597689991) (lf 101717107859607) (lf 1675405039931916340) (lf 9597689991)) (node (lf 3422740499) (lf 56630151012359) (lf 3326247) (lf 3422740499)) (node (lf 1581209) (lf 16174948553) (lf 3424633) (lf 1581209)) (node (lf 97318524510375) (lf 65427854647335) (lf 1966192) (lf 97318524510375))) (node (node (lf 5033517067) (lf 136901614297269) (lf 136905573990584) (lf 5033517067)) (node (lf 47832447000599) (lf 14564335817) (lf 3359035) (lf 47832447000599)) (node (lf 100617059360903) (lf 16443449557) (lf 95667175669776) (lf 100617059360903)) (node (lf 62126769446953) (lf 136905372803303) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 1171471) (lf 4362575925) (lf 8657969217) (lf 1171471)) (node (lf 7969822186296669536392) (lf 14027432077) (lf 3359055) (lf 7969822186296669536392)) (node (lf 15637881001) (lf 136903762043093) (lf 113260167282716) (lf 15637881001)) (node (lf 132504104607913) (lf 1663147) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 113810124955783) (lf 1441222253865304120) (lf 3457297) (lf 113810124955783)) (node (lf 10551960965571011592206) (lf 44535523155985) (lf 3457383) (lf 10551960965571011592206)) (node (lf 15906218155) (lf 14832803997) (lf 126456051843126) (lf 15906218155)) (node (lf 7852204085) (lf 1974385) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 11208417415) (lf 828762948696850582) (lf 8121147479) (lf 11208417415)) (node (lf 14161207443) (lf 127008023109831) (lf 3359023) (lf 14161207443)) (node (lf 1417385) (lf 8855378520966094717072) (lf 3375485) (lf 1417385)) (node (lf 96768768688270) (lf 127558852821190) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 11476787339) (lf 136901614297241) (lf 1711431637323710524) (lf 11476787339)) (node (lf 118208171532435) (lf 1663051) (lf 3350935) (lf 118208171532435)) (node (lf 819750800968704134) (lf 103367511432038939215052822) (lf 126453501706256) (lf 819750800968704134)) (node (lf 106114751783085) (lf 136904835915945) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 43431850270727) (lf 4094009373) (lf 3260675) (lf 43431850270727)) (node (lf 2080612379) (lf 61028197523471) (lf 3293521) (lf 2080612379)) (node (lf 1342097980676988938) (lf 136903762043081) (lf 1277980) (lf 1342097980676988938)) (node (lf 8855301943827363070096) (lf 7584194605) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 7600770206283894702214) (lf 12953559225) (lf 3359007) (lf 7600770206283894702214)) (node (lf 10671579287) (lf 12396716465226540220488) (lf 3342701) (lf 10671579287)) (node (lf 15906218125) (lf 778319) (lf 1572928) (lf 15906218125)) (node (lf 16443154611) (lf 111225898279995991998988336) (lf 16443154611) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 1499191) (lf 132506990739632) (lf 1138823)) (node (lf 10035389090457605734408) (lf 178126521466952) (lf 3522847) (lf 10035389090457605734408)) (node (lf 1302681) (lf 132505178595529) (lf 3482023) (lf 1302681)) (node (lf 61026184060967) (lf 1810649) (lf 136353267253326) (lf 61026184060967))) (node (node (lf 40133852274697) (lf 66524816023607) (lf 13798705064517816729654) (lf 40133852274697)) (node (lf 15944596496403) (lf 1035945575462789254) (lf 3162419) (lf 15944596496403)) (node (lf 30239724216359) (lf 14228807826) (lf 3383707) (lf 30239724216359)) (node (lf 35737416622097) (lf 1908841) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 7453250302387237781643) (lf 9150449853405433495704) (lf 974943) (lf 7453250302387237781643)) (node (lf 118209782145159) (lf 5436448843) (lf 3506497) (lf 118209782145159)) (node (lf 2751782921) (lf 118211594469526) (lf 100065759117336) (lf 2751782921)) (node (lf 132503030849705) (lf 1117024664621220008) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 113809185431691) (lf 4362575901) (lf 3482023) (lf 113809185431691)) (node (lf 237595) (lf 114912858300615) (lf 3359067) (lf 237595)) (node (lf 4094009387) (lf 14564270233) (lf 131951999451166) (lf 4094009387)) (node (lf 1378131176279400466) (lf 131957301805228) (lf 1378131176279400466) (lf 1378131176279400466)))) (node (node (node (lf 1543626759) (lf 65424633159703) (lf 2007157) (lf 1543626759)) (node (lf 1204243) (lf 14228750536) (lf 3309861) (lf 1204243)) (node (lf 1286289) (lf 16174948557) (lf 3252619) (lf 1286289)) (node (lf 11142328842871013457958) (lf 1892455) (lf 131956831289446) (lf 11142328842871013457958))) (node (node (lf 2885787659) (lf 66524816023577) (lf 136904835801273) (lf 2885787659)) (node (lf 17044108140551) (lf 14027399367) (lf 3359031) (lf 17044108140551)) (node (lf 100617059377319) (lf 14832804051) (lf 3539327) (lf 100617059377319)) (node (lf 62126769446957) (lf 66527500509225) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 9887797121270329483274) (lf 172627352502298) (lf 1056881) (lf 9887797121270329483274)) (node (lf 10330573028832560988168) (lf 15906480331) (lf 3342661) (lf 10330573028832560988168)) (node (lf 15637749927) (lf 66526426882073) (lf 136349643374616) (lf 15637749927)) (node (lf 106114751766673) (lf 15906463915) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 96217938911371) (lf 103915929829532) (lf 3391755) (lf 96217938911371)) (node (lf 1286173) (lf 114363102445710) (lf 3514795) (lf 1286173)) (node (lf 7315365933) (lf 1558297154291318810) (lf 131953073193006) (lf 7315365933)) (node (lf 3557187605) (lf 7449927759) (lf 3557187605) (lf 3557187605)))) (node (node (node (lf 10134610055) (lf 100617327796375) (lf 136905641074869) (lf 10134610055)) (node (lf 3422773267) (lf 118211393167559) (lf 3244331) (lf 3422773267)) (node (lf 1581201) (lf 14027399313) (lf 3449251) (lf 1581201)) (node (lf 97318524510351) (lf 108203214782563847118569510) (lf 2031736) (lf 97318524510351))) (node (node (lf 80396297311661228071944203) (lf 106115288719529) (lf 136904768684216) (lf 80396297311661228071944203)) (node (lf 47832447049751) (lf 15638077641) (lf 3391803) (lf 47832447049751)) (node (lf 127005875364007) (lf 16443482325) (lf 105562780467216) (lf 127005875364007)) (node (lf 62125695639569) (lf 132506789404873) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 17043571204107) (lf 4362575917) (lf 3162371) (lf 17043571204107)) (node (lf 1269787) (lf 15906611405) (lf 3457359) (lf 1269787)) (node (lf 15637749897) (lf 14564384969) (lf 117658213859356) (lf 15637749897)) (node (lf 132504104607889) (lf 129757540335786) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 113811198697607) (lf 1441222253865304112) (lf 3490065) (lf 113811198697607)) (node (lf 1288081172555055126) (lf 44535523123217) (lf 3342697) (lf 1288081172555055126)) (node (lf 12685025453) (lf 14832738461) (lf 131953610063926) (lf 12685025453)) (node (lf 12416622771) (lf 62129856946257) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 13355901063) (lf 101167352037526) (lf 8121147447) (lf 13355901063)) (node (lf 12013756563) (lf 118211393151111) (lf 3457327) (lf 12013756563)) (node (lf 1482921) (lf 1728595) (lf 3391869) (lf 1482921)) (node (lf 96768768655502) (lf 127558852821158) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 13624270987) (lf 136902151184565) (lf 1056887) (lf 13624270987)) (node (lf 118209782145171) (lf 5302214667) (lf 3375425) (lf 118209782145171)) (node (lf 1035923583082487942) (lf 119311441649815) (lf 131951059927056) (lf 1035923583082487942)) (node (lf 97318524526737) (lf 136905372803273) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 25840603766799) (lf 499741) (lf 3293443) (lf 25840603766799)) (node (lf 2080612379) (lf 100949364644900102929465414) (lf 3293523) (lf 2080612379)) (node (lf 11745468587) (lf 136903762043033) (lf 136349911810076) (lf 11745468587)) (node (lf 1466419) (lf 7315497005) (lf 1466419) (lf 1466419))) (node (node (lf 1187857) (lf 12953559217) (lf 3408159) (lf 1187857)) (node (lf 10671579279) (lf 14027448525) (lf 3285391) (lf 10671579279)) (node (lf 8707709976289488486540) (lf 778271) (lf 117661569302606) (lf 8707709976289488486540)) (node (lf 12685090997) (lf 111225898279995991730552880) (lf 12685090997) (lf 12685090997))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b60d581b90ad9 0x15b429a81a90a6d 0xfa41f585808a6b 0x15b615a828e8a6f) (w 0x13c22ccc2910681 0x149c23e44f18a4e 0x3dc2cdc4bf08fb 0x167e29384be8b3b)) (q (w 0x9e4264c46b0991 0x9e423484c68b43 0x145c28a45a3890a 0x9e22d2c4c30a2b) (w 0x149c24e45a78372 0x11b4292844a893b 0x12d629384b488db 0x86a27ac46709e9))) (q (q (w 0x53c1e345a98446 0x16b600b82ee8b57 0xbbc2d7c2cb0ad9 0x16ce23584868b63) (w 0x112a23bc4ef08ed 0x11ac297452d8a5a 0x120a243c4870896 0x86a2dac49f0a0e)) (q (w 0x3a407c45b78156 0x16c62d882f08b73 0x129a2ddc30b05dd 0x46c0f384890a32) (w 0x16f60628102894f 0x16fe15983990789 0x170615782b50689 0x12fa2e1c5b501f1)))) (q (q (q (w 0xed420345c5896a 0x16be19685ae8b8f 0x10da2e4c137073d 0x166c07d45cb86be) (w 0x141c26b45cd84ee 0x136627784d889af 0x1302232c4650961 0x139a258c51f0a42)) (q (w 0x148425b44e78a4e 0x133a2e7c47f096f 0x133e248828708c6 0x127a2e8c29d05d5) (w 0x13140c9849f88ce 0x175617f828e8ba7 0x84c25f8527095d 0x120428b84e2895f))) (q (q (w 0x149c27044e3867a 0x175e232848089c3 0x17661ff846b0a11 0x8822edc46b0945) (w 0x148428f45dd826e 0x11a623484848a3f 0x46c259851b0915 0x122e0de8122890b)) (q (w 0xec207ac4e301e9 0x12421d8c3ed07e2 0x122a231c11b08c6 0x1c4006448b8386) (w 0x12ce03c81028923 0x9da28dc1cb0505 0x149c26a45df8ba6 0x149e29084e889ab))))) (q (q (q (q (w 0x120a2f0c29d05dd 0x179617185e389ae 0xbbc175803f00f5 0x17a60fc82188bcf) (w 0x122a271c4e301f5 0x158a2f4c1370bd2 0xe8a2f5c37f06f6 0x4dc0d045ed826e)) (q (w 0x15941f785608bdf 0x9dc2cf85248be3 0x9642ae45258896 0x10240ba819a8b3f) (w 0xe5a2f9c3090382 0x168c07d45f58752 0x8c624282308b47 0x3ea0fdc1fb0151))) (q (q (w 0xf12242c1930b6a 0x16d62048407056e 0x16322fbc1fd03d5 0x3742ac45f98842) (w 0x121c07d45fb8aca 0xad415c840a8bfb 0x180623385048bff 0x772301c2d307cd)) (q (w 0x47c122460582e2 0x69c13c4245848e 0x174e2e98278848f 0x181e2248443034e) (w 0x9d2304c15103b1 0x4ac303460b8962 0x1836289842c8c0f 0x93a307c0bd0019)))) (q (q (q (w 0x184e13a86118b8a 0x122430ac51908ad 0x1230bc11b000a 0xa9a22bc45908ae) (w 0xabe17882ed055e 0x116611282270a9d 0x9d42a7c5c504a1 0xa0a2e2c44304b6)) (q (w 0x47c30cc1d504de 0xc1c147461b823a 0x11ae23584ba860f 0x131225dc3a90859) (w 0x672233c50508ce 0x672282c17302ee 0x8dc141461d8296 0x1886184838a8c3f))) (q (q (w 0x14fa2d3c4430b4d 0x14d629a856f034e 0x12ee22384430975 0xd4c1ab82c3051d) (w 0xa5c1a9828e8adf 0xd12311c3470686 0xd12312c357052e 0xcb4197838b05ce)) (q (w 0xb9e3128623051e 0x86a279c51709e5 0x86a28bc13f029a 0x4fc08f814d03d6) (w 0x18a614e82f08c4f 0xa3a315c03b05d9 0x1e4176462d8666 0x18c609081dc8c5f)))))) (q (q (q (q (q (w 0xf122d7c5af0689 0x18ce202840902a6 0x18d61a98357051d 0x102231bc29f068d) (w 0xd9414746398612 0x18f608e82488c77 0xa3a31fc6350689 0x80420c4641865e)) (q (w 0xbb2321c431086e 0x5541e14645858a 0x1752323c431086a 0xc2417545d5860a) (w 0x128e2ec84a28c93 0x132a28bc5170441 0x132e14380050c2a 0x17660f081e50c2d))) (q (q (w 0xa3a30ac37d0b0d 0xdec2bf464b862a 0x133c08d457f86fa 0x193615882a2899f) (w 0x3da308c61104ed 0xe32327c3830166 0x148423f439b8736 0x193c2e782508ca3)) (q (w 0x99c13a465381ba 0xed4205465588a2 0x196607480f68caf 0xa3a274c65109d1) (w 0x102a1b1c36706c6 0x9e421681a3074e 0xd8431d4367845e 0x192e187864a8c77)))) (q (q (q (w 0xd1a328c0dd01ed 0x18740d0465b853a 0xbbc00c85e68c3b 0x18ae021862a8cbb) (w 0xe7a108c5d70421 0x112a2ebc1330772 0x12c421d45298a52 0x139627784e48963)) (q (w 0xd0a32fc46b0a5d 0xbaa330c341003e 0x93a331c2ed0036 0xa941a0466584be) (w 0x198c15346618cc2 0xd64323466385d6 0x19a61ac838a8ccf 0x86410d801d027d))) (q (q (w 0x19b605b80f68cd7 0xb4e16b82d30715 0x10da337c09d0435 0x19c61de839f029a) (w 0x19ce1de8133073d 0x16ae1ce85ab0749 0x198a33ac3b50861 0xa3c2ea86778586)) (q (w 0x19ee0a783c28cf3 0xa1a33ec0e906dd 0xd643304287899a 0x197e32f844a899b) (w 0x93a33fc3530cc1 0xa741a0465f8cbe 0x1a0e1da84048d03 0xb8a342c06101f1))))) (q (q (q (q (w 0x179407c46878522 0x8e421a45e580c2 0x26604c81fa8d13 0x19620fdc2710a69) (w 0x9ec2f4453586fe 0x17961c285e484f7 0x1222fc45f0009 0x116c002446188c2)) (q (w 0x1622e800488b7 0x46a01bc46f006d 0x123408d445d8912 0x46e247811a88df) (w 0x109a156c4d10559 0x14bc22544278a22 0x112e295844a8913 0xda23dc52108f5))) (q (q (w 0x141c23a40378a42 0xab628382ac88eb 0x124a23cc4ef08f1 0x143c22d448d8a32) (w 0x11be287846e88b7 0x11c2002c4ff0009 0x13b426e447189da 0x124e27684de891f)) (q (w 0xa1a22fc4ed08bd 0x12f4239428789da 0x125625e849488e7 0x12b224dc4bd0935) (w 0x12f423044ad897a 0x12f60a785be88c3 0x93a268c3830cd9 0x39c33244dd896e)))) (q (q (q (w 0x13b616b840889bf 0x79c19184930955 0x2404e85168647 0x12ae23684be8927) (w 0x3e226ec4dd08fd 0xb9617284ef8bc6 0x9da132c26508c5 0x79a27fc25b08ce)) (q (w 0x1694216450783e2 0x68c1d3850f84f2 0xb82288c409080a 0xb8603082f909de) (w 0x16a2277c0df0c9d 0x52c10c451983be 0x14b423480f68a43 0x14be28f84388a57))) (q (q (w 0x11fa2dfc4c904e9 0xf64204452f8a5e 0x17a61f284088bc7 0x16da32cc0190019) (w 0xa1c27d45b783be 0x18407a44fb87c2 0xf6c26740f58526 0x119c1ff43db87ba)) (q (w 0xdcc1b643dd84f2 0x28c249436d81be 0xd1a249c32708cf 0x6c1a344cf8522) (w 0x19b604e83268ccb 0xf82345c3450682 0xedc1ce44f989f2 0x75c205468d8536))))))) (q (q (q (q (q (q (w 0xc400784608d1f 0xd12018c2e305be 0x118c27b42df8522 0xe94159839e8d23) (w 0xa8615083448d27 0x86a34ac4bf04f1 0x96c2924697813e 0x1a6e05985fc8d33)) (q (w 0xa6e145829b0d15 0x1a76237849702b9 0xa0a061c0c30689 0x7dc0f5469f8472) (w 0x4ec350c221043e 0x15434346a38182 0xa3a343c103068a 0xe72352c35d06aa))) (q (q (w 0x31c15046a78776 0x1aae19b86428d53 0x15b2356c3b50cea 0x190a2b6c33305a2) (w 0x1012357c28b077e 0x96c13a46b187c6 0x1ad612d82768d67 0xef435bc23b086d)) (q (w 0xb2c16686688d73 0x13fe27f83fe8d77 0x1af61e1811f0831 0x193226dc5a109b5) (w 0x192c35845a1803e 0x182e30584388d63 0xa3a35fc0b101ed 0xa741ce46c187c6)))) (q (q (q (w 0xbac15886628d87 0x1b1e20b84348d8b 0x16b614f85ad0689 0x4fa364c331051d) (w 0x1a2a365c3c1076a 0xbb2366c28b052e 0x7b425346cf807a 0xa1c28584148da3)) (q (w 0x142e166862c850f 0xc1a161c2c305d5 0xa2433b43018602 0x18b61668640860f) (w 0x1a02320c32d064d 0x27614e8345013a 0x19de1ce82b90b55 0xa3a353c2990d4d))) (q (q (w 0xa4c2f246d3866e 0x1b5e23582508dab 0x1b1616b86830d89 0x18ea36cc3b50739) (w 0x90421b46db85fe 0x1b7e19a84188dbb 0xd6c1a246e18866 0x1b96117857a8dc7)) (q (w 0xa7c1a2832d0b61 0x12c435a46e78c6e 0x9d40fa84388963 0x153c35a46e984c2) (w 0xdd414746eb84b6 0x1bbe1c586ed86ee 0x95612a822b04e9 0x672378c1cd0339))))) (q (q (q (q (w 0x1cc17846f38382 0x18740a081a08deb 0x138e05984e28def 0x1be61b086b10c75) (w 0x143a37dc3cd0811 0x502287c1a90752 0xb5c31946fd829e 0x1c061da83a28dff)) (q (w 0x240de81cf00f5 0xdfc07c41cf8016 0x64a382c0df0e07 0x1aac2184707824a) (w 0x190c35e86468d57 0x128e25181928d7b 0xd12257c4af04f1 0xa7c31b86418c82))) (q (q (w 0x1c2604d800c8c6f 0xa922d7c5af05dd 0xd1e1a383430562 0x87a385c1670c2d) (w 0x96413b470d826e 0x1c4614e83a48e1f 0xf5a313c6270d41 0x16bc32d4713871a)) (q (w 0xd122d7c29d0c52 0x1a8238ac2b90566 0xb7a38bc6270032 0x6c1d242df8692) (w 0x28c1a147198032 0xc9419983428e37 0x1c7e0d386b48e3b 0x1c8606080bb0019)))) (q (q (q (w 0x30438447238206 0x1b02392c21f0432 0xb1415746c18bfe 0xacc15342af800e) (w 0x1ca60bf81228e4f 0x185a158c2b1054d 0x3c2024c0490096 0x14ca053c0e3014e)) (q (w 0x14e2071c06300ca 0x38e071856100be 0x17f2395c2f907fd 0x3742aa472d80ca) (w 0x3742ad472f8ac2 0x4840b147318ace 0x117e22f84988e67 0x7262a081c90af9))) (q (q (w 0x6740cd803b0cb1 0x126619783268077 0x19660a8814d0335 0x16d239ac1350341) (w 0x192c205473787ca 0x1cee1e983a48e73 0xa3a39ec1350441 0xa2c1bc473f864a)) (q (w 0xc5c14742898512 0x740cf43118622 0xae433d4741802e 0x10da3a1c433086a) (w 0x106419a828b0cf6 0xfb41ff47458e86 0x1d26325838a8e8f 0xa923a5c3310ba9)))))) (q (q (q (q (q (w 0x1d36193868b0012 0x10bc0aa82b9078d 0x9ac090826c885f 0x9b611c821884d7) (w 0x10da3a7c2b7078d 0x28c0f547518472 0x100c0ce475383fa 0xc723aac2b70786)) (q (w 0xe2c3abc28b051a 0x8623acc6ab0c86 0x1d4c10d475b83fa 0x1d4e11c86890686) (w 0x1d761a082b30cc1 0x7aa3afc03d0335 0x87c10c87618136 0x1d7e3af819e8ec7))) (q (q (w 0x1d96184831b01c5 0x10dc21983350d81 0x54c0a7819e8d83 0x1c9c3aa82ee829f) (w 0x134e24d84d28ecf 0x812285c50b0d89 0x10e405281df081e 0x12dc28f80f1049e)) (q (w 0x1262052c25f08f6 0x114435a42058142 0x19f61bf867c8933 0xdb235ac0c70e79) (w 0xe14342436d86fe 0x16e61bf85b88d0b 0x1a8a362c3eb0e55 0x47439b46a38012)))) (q (q (q (w 0xb861c282e08e57 0x13fa305c4510c15 0x114437444ff889e 0xe0e1c184e28dd3) (w 0x144207ac38101e9 0x114c1b344e388a6 0xd761ae86cc86cf 0x1c7a229c4510dd5)) (q (w 0xfac170451188a2 0x1a66228869885c3 0x143a07ac42101e9 0x18743b3450f88aa) (w 0x199600b86648dd7 0x182a38fc1350d41 0xe6437e473784ce 0xa0a3b3c0210e7b))) (q (q (w 0x18ec34447698466 0x1db614487488ed7 0x4fa3b7c293072d 0x1dc63b181eb0012) (w 0xa941a2477383f2 0x4dc09785b48eeb 0x1de600b821e8eef 0xf1a3bdc1370e85)) (q (w 0x14ca1e3c39f0d26 0xc741c54693822e 0xc76145828d065e 0xeca02ec05d0109) (w 0xa441d143b38d22 0x1c9409a800c8d23 0x1df6039800c8e4b 0x86a3bfc1e90431))))) (q (q (q (q (w 0x165a3c0c43303fa 0x1a5a3c1c5910752 0x1c8425986978176 0x19cc0ee47218e4a) (w 0x187e0ea861e8ce7 0xf1a1bbc3770c69 0xcc420c43c7826e 0x150417c85848e4b)) (q (w 0x1e1e1b9855c8f0b 0xbba3c4c3370d79 0x364230478b8042 0xcfc06540d981b6) (w 0x1de600c877881b7 0xad615b82b5086d 0x1e361ac83690195 0x86a299c1ab0a65))) (q (q (w 0x1b843a8478f817e 0x10cc36f84368f23 0x1c323c9c241077a 0x110c2574795818a) (w 0x4041a244af888e 0xa5e14b835705de 0x164219dc33b01f5 0x18c2c247978256)) (q (w 0x108e21185908f33 0x1e6e07380e90aa1 0x1e761be837f0ac1 0x164a3b9c7730cd5) (w 0xb923cfc57b0256 0x113c22542e5870a 0x1e8e06e86be8f43 0x9d23d2c1a904ed)))) (q (q (q (w 0xb641f347a7844a 0x9440c5821285b3 0x11a425b84650a5a 0x168a0c5c47f0902) (w 0x14321f3c1a700be 0x7c40f38415095a 0x7c6212858c83cf 0xe601e80390e51)) (q (w 0xf614983ef05c5 0x3e2256c1210c79 0x99231ec0e900be 0x44096426184c2) (w 0x19f2008c18f0322 0xed42194265857a 0x1ca61b484348cfb 0x122227cc46f09f1))) (q (q (w 0xc6c20546d78dae 0x1eae0dc86c48f53 0x1eb60fc81f70a35 0x1ce237ec0190df9) (w 0x8241274739877e 0x121c342420984ea 0x1ab41c5448787d6 0x17fc16b828e8f5f)) (q (w 0x1be421b47b18812 0xcce19987b08f67 0x102a3d8c5010d89 0x25c36847b58612) (w 0x1c2204bc251049a 0x1c3410c875f0e82 0x7f43a246d1826e 0x16dc12747b78e86)))))))) (q (q (q (q (q (q (q (w 0xedc18c840a8f73 0xeec1b584368633 0x7fc10c436b847a 0x1b0420341ff83f2) (w 0xed40e5866a876f 0x10742cb46c18472 0x1ef602f85cc8f77 0x5de0bd81770b8d)) (q (w 0x1ef203bc0770341 0xfcc39647bd834e 0xef61de83a28e5b 0x151a3dfc151033d) (w 0x1a4222cc4590dca 0x32c10f4691824a 0x2cc03280fa8dcb 0x714097819e8f83))) (q (q (w 0x2a605480d48f87 0x1f161f983ed0b05 0x14aa3e3c5b30e09 0x61413b47c981d2) (w 0x11f425b84bf04a2 0x4cc3b1418588fe 0x6240c684528f97 0x96c07481850b72)) (q (w 0x11a40c185b8830b 0x61429686990dae 0x87a0c1c0e904b6 0x9e409281858446) (w 0xed421b41898326 0x1c00480ec831b 0x1f3600382a481db 0x8223e7c2590a61)))) (q (q (q (w 0x11fc23e84b7097e 0x60e22881828413 0x16423ddc7bb0b19 0x5c409147d18bf2) (w 0x108e21185788fa7 0x76a299c5330acd 0x14e23eac11f0242 0x14c229cc5830356)) (q (w 0x1f5e39881ab01ba 0x79a36ac0dd0da9 0xdb421c80910656 0x149c28f80f109be) (w 0x1c1423f847b096e 0x1d8a048c25f00be 0xfc42c8432b83fe 0xe8c3a785e689bf))) (q (q (w 0x31c006474f853a 0x106c2c847d9817e 0x8e43c087908fb7 0x19dc14d85aa8fbb) (w 0x4ec00645ab853a 0x1e2c31346778d42 0x1f2a38bc6a10e2e 0x1f6c2cb478b823e)) (q (w 0x1f6e30086c48f97 0xa7434083310d15 0x1836236860c8fbf 0x864335814b0505) (w 0x7c19f864c8fc3 0x1f961f685948fc7 0x1a7a3f3c3b50ea1 0xb8a3f4c7d50406))))) (q (q (q (q (w 0x13542368193072a 0x1b1428485010bb6 0x1d8a1cac1ab07e2 0x8409f47458e8a) (w 0x1dc63b8866a8fd7 0x15403285af0b09 0x170e2e181908fdb 0x162a30cc11d0c31)) (q (w 0x155a3f7c58f0842 0x15023f8c5590842 0x5f416c47998f32 0xf61c0803c82fb) (w 0x1e0216cc4550f55 0x47c3c94455846a 0xcee223833a8f03 0x143a360c3c10d81))) (q (q (w 0xcb418e441b8836 0x143e1458738863b 0x14ca1c0c3810f81 0xe1439645338fae) (w 0x1ce611c87908e5b 0x18f21c2c385090d 0x6c320448786fe 0x5d4091463d8cca)) (q (w 0x19063cc819282eb 0x15042a6805f0d35 0x16343f287bb0ad2 0x1a6e1a7854c8ccb) (w 0x19743c8c3d10749 0x16142c883090c92 0x16cc244872d07e2 0x2cc1c180fb0522)))) (q (q (q (w 0x15a42a0854d00be 0x1a6c33287bb0302 0x45c08a85970b1a 0x42c2b446658216) (w 0x1cb612f86528d37 0x1f9a048c3730121 0x1eae1da87938df2 0x81c2a080dd0121)) (q (w 0x157408b86650852 0x24608585690222 0x1832332c1ab0909 0x13bc2ae460d8f06) (w 0x1e0e2a6858d0ad2 0x15042ae805f0e09 0x11a42dc47c18ad2 0x70c2b847d78a5a))) (q (q (w 0x1fd6088826e8fe7 0x1fcc141811d023e 0x16423f9c2370122 0x1fe62ca87f787d2) (w 0x14dc2c783ef0b05 0x1cc432785668b1f 0x1e0a2c5c58b0a96 0x16441f4852d08d2)) (q (w 0x45408887bb0b2a 0x26c06547838216 0xa0438682190ef2 0xf1c1e985ef0336) (w 0x42c3c18571026e 0x1e0e3f98091022a 0x15c23f9c1370655 0x3ec2f847fb8da2)))))) (q (q (q (q (q (w 0x148c28e85b308da 0x17c60af819a8a47 0x48c2f883e50eed 0x15c40e5861f0ed2) (w 0x102a30fc7830122 0x1f432483090e4e 0x67c3af83cf0ef2 0x17fc3b647278336)) (q (w 0x102c1e2c3c50516 0x1e1c21d45ff8612 0x2c065821a8edb 0x17fc1e6819d00fa) (w 0x9bc3d68727026a 0x1fcc30d85b502f6 0x15c40e5861f04fa 0x44408a810b022e))) (q (q (w 0xaba048c0910f06 0x52c3b842af80e6 0x133c1cb461f8ec6 0x7ac09282170146) (w 0x1942267c1f90ec6 0x42c2b285fb0f72 0x65c17647278ab2 0x1f5430f41978e26)) (q (w 0x47c08e826e8c3f 0x187c14184cf0cd6 0x39c05281228c3f 0x9fc0de81c306e6) (w 0x2ac29a85688eef 0x1ddc14184cf0436 0x13d41d4861f0aba 0x14a424485b30f42)))) (q (q (q (w 0x156412f8726899f 0x11ac0858117099e 0x1f2c04884890b66 0x1f02267c5950fee) (w 0x12242d9810b022e 0x17d42c8461f8f96 0x49410a83450522 0x187c2b8815f0336)) (q (w 0x183427a83490246 0x8cc11180910f42 0x133c14087cb046e 0x165c08887f90b2a) (w 0x15043328568842b 0x1d3c1a281250156 0xbac02a87790712 0xa742d583d10c52))) (q (q (w 0x1f5c2b444cf87da 0x10e421586c48beb 0x120c1b9851f0c02 0x1f040d5825f08fe) (w 0x17d42a085850aba 0x15c4215c0e307da 0x1e2c0858117099e 0x133e2b882150122)) (q (w 0xbac01c82d500a5 0xf24091817f0c52 0xa742d583d307a2 0x12242d987c08073) (w 0x45c01c842a80a7 0x8dc140827d0216 0x2442b884cf0466 0x8dc3c54039842a))))) (q (q (q (q (w 0x39c052847e82ff 0x15a42ae865106e6 0x1e5438687630156 0xf4c0cd827b0502) (w 0x24401c8137078e 0xe62ca821502fe 0x5fe12f80dd049d 0x1b4201cc1110071)) (q (w 0x165a10ac2370386 0x14c2b840398072 0x42c3e581170222 0x38a029c57109be) (w 0x9ee02a87650bc2 0xc8a16ac10b0cb9 0xdb421c84110826 0x147c0bf8373014e))) (q (q (w 0x11fc23d84b70a4e 0x15a412f80dd01f2 0x45c13d854d0aba 0xce4103810b022a) (w 0x15c401c80530122 0x1862029c5970222 0x1db207cc11f046e 0x86c12980ab0a46)) (q (w 0x8cc3b485ff00aa 0xf34091819d0f5a 0x16d41ec810b0e56 0xe402981cb01f2) (w 0x1f213dc1110f96 0xf4c38887190216 0x8cc0ba84090116 0x67c3af82150da2)))) (q (q (q (w 0x72c13d81370336 0xe6048803900a6 0x1562029c5210cd5 0x106a045c5650ca2) (w 0x8bc2a64091845e 0xbb40bc860282eb 0xb14039819d0e26 0x28c350421582c2)) (q (w 0x2ec259427b8442 0xf1e25582468647 0xc9c145832d0ee9 0x11602286ce865b) (w 0x15a2196c32d068d 0x28c337441b8b72 0x9d428c824e8857 0x1842255c4c70972))) (q (q (w 0x41407644b38886 0x3b6004800701d6 0x12ca263c54f0e1d 0x19042b844b384b6) (w 0x1d40768722899f 0x1d62f580070afe 0x3b603a80ed0b79 0x18da26fc37d0b01)) (q (w 0x2431e45198012 0x148e1be85828a43 0x1e721bec37d0b09 0x31c28c852101da) (w 0x8bc1ee407580ea 0x31e22484430752 0x3b613a85a70f9d 0x153e312873f0c45))))))) (q (q (q (q (q (q (w 0x15a22c0c3570d99 0xdec2c6437f86fe 0x153404885708b4f 0x157c07384b28123) (w 0x164404885948967 0x77c1a183490966 0x119c083810503f6 0x16f4191806b0a2e)) (q (w 0x314085857d00ea 0xbb2048c37f0b4e 0x7741c4819d07aa 0x1e4084812f095a) (w 0xd0c28b822106b6 0x244050809f0d2e 0x31403a800d0216 0x1af2048c37f0b4e))) (q (q (w 0xd641a186470662 0x16041bf80c50122 0x5e438940918b4e 0x42430e803b03ba) (w 0x42c02180410c4e 0x24400580710b7a 0xdfc03a85a7018a 0x10e22180ec8077)) (q (w 0xea41cb82df0975 0x12fc27884470892 0x1af2048c4c30a2a 0x3b61ac87590e2a) (w 0x3b430a80910085 0x42c09281050afa 0x10ac11081090446 0xd1c19683250146)))) (q (q (q (w 0x15fc26f8523018a 0xee03a837f0076 0x24634485f704d9 0x28e31a83e30c65) (w 0x314312830906b2 0x3b601d85a706fe 0x18bc17684670921 0x3b431083430c5a)) (q (w 0xdfc2d380c50c4a 0x3b601d80750612 0x3b43ce41dd8afe 0x26604c821c85bf) (w 0xe2c1ab86690145 0xa9210ec1dd0076 0xcb61a281050512 0xd641ab86ff0c69))) (q (q (w 0xb7c062821d065a 0x774076803b00ea 0x3141c48344843b 0x87418a82a505be) (w 0x1d401d80ed03ba 0x3b603886448077 0x18d204ec09d0019 0xbbc01f809d0586)) (q (w 0xec03a85d1053a 0x155203ac37d0b4e 0x18fa0eec56102fe 0x3141be82ff053a) (w 0x169c1bf80750076 0x89c09584ae8077 0x151c063857480eb 0x18d2063c03b0aee))))) (q (q (q (q (w 0x1744051421d87c6 0x28e31083570ade 0x174416fc2c50139 0x1744319432d8b5a) (w 0x191a1a3c2cd05ae 0x1140b143a98f12 0x48416682d707ae 0x48619b8419051e)) (q (w 0x10a0b1c22f09c5 0x4142ca84bb0b4a 0xdfc085857d0212 0xb5e01384ca8087) (w 0xd24223821d09c5 0x8740218590843b 0xdfc085857d0692 0x876085837e8087))) (q (q (w 0x15ca223c10b0af9 0x119e2a185930c0e 0x3b42d6860f0685 0xa3c197849186fe) (w 0xd1e1c5837d068e 0x1e431783d50ded 0x15c2259c37f0076 0xf5c02a81590322)) (q (w 0x112416682d305da 0x16b4259838d0716 0x12441978379065a 0x7ec13c84bf093a) (w 0xe2c22185ad0966 0x424082821d0afa 0x11641a3832d06fe 0x41c01d821d0afa)))) (q (q (q (w 0x10a166c37d06fe 0x11641be856f0ba2 0x15ea021c03b06b6 0xec22c804308ce) (w 0x15431785d106b6 0xdfc2b782ed00d6 0xb341bf844706fa 0xdfc05e854e8087)) (q (w 0x10e02185a6817b 0xdfc1c581050511 0xa5c021857f06ae 0x10e2d3804306fe) (w 0x15ec2b9879f095d 0x103c30542978076 0xb3621b84310446 0x30e1bf829f0185))) (q (q (w 0xb4c121873307ad 0xcbc0908379086a 0x3b424884b30c5a 0x41435683c1071a) (w 0xdf41ae86ab0186 0xec1bf81070216 0xea2090c3870086 0xdf41ae8121065a)) (q (w 0xdec2c68043070e 0x48433485a68243 0x41c1bf40438086 0x105c12184368243) (w 0xa7e33a8671076a 0xdfa169c1b90a81 0x8941ee4347820a 0xff42ca43578372)))))) (q (q (q (q (q (w 0xf6413c84c50c02 0x18a437b871303f6 0x3ac07f8041058a 0xc2417984490886) (w 0xdec2c680430616 0x42c2be81050076 0x1c431440ff86fe 0xdfc2d5809d07a2)) (q (w 0xde606180430612 0xa5c06380750b21 0x40c2b881fb0156 0xc241798071042a) (w 0x1164021837d0616 0xec1bf810b0afa 0x11641be80ff001a 0xec1bf810b0afa))) (q (q (w 0xe240618379017a 0x1634021837d05fe 0x39c2e2407586f6 0x11240c787970aa6) (w 0x9e425f849d0076 0x5f438940c78886 0x13fc2bb4047808e 0x10c179803b0892)) (q (w 0x89427f854a8077 0x88c21b83a70076 0x3f40238159018e 0x15c40fd83310c46) (w 0xb1431482150cce 0x8742be800d00e2 0x30c05e85d5068e 0xdec2c6807506b2)))) (q (q (q (w 0xbfc179837f0892 0xdf4182830b0612 0xd1201dc1210086 0xa9400dc01b002e) (w 0x10e06285bd068a 0xec3d380b10b39 0x1d616884ec808f 0x1bb205ec3c10d6d)) (q (w 0x1f341a240c38552 0x31e02180c501d6 0xa82075c32f0cfd 0x4c41de40fd8e82) (w 0x1840dc85a281ff 0x3ac3a641218076 0x107c2cb40eb8cc2 0x1bb41bb829a8263))) (q (q (w 0x1ad405f800c82fb 0x77c309418f8442 0x4dc38682210446 0x3de01d80f683f7) (w 0xdba07dc03b01f5 0xec19e42158076 0xa5e01d82e2843b 0x17f2150c03b0b99)) (q (w 0xec24242a58076 0xb4601d85a28553 0x11b2171c03b0ca1 0xec244433d8076) (w 0xdbe01d8528868f 0x112a1bbc03b0a59 0xec01843798076 0xdee01d852a8063))))) (q (q (q (q (w 0x1a621bec03b0d0d 0xec35f437f8076 0xef601d865e871b 0x1e8a0c5c03b0315) (w 0xec292441f8076 0x112601d86d68887 0xf9a225c03b0f79 0xec0c143e78076)) (q (w 0x116601d85c28307 0xe21cac03b0729 0xec1e340398076 0x119e01d87c8878f) (w 0x1cd201dc03b0115 0x13a410a408b802e 0x163433184ef057a 0x16cc07b446d81be))) (q (q (w 0xb9c10a80ab09d6 0x15c2173c2bd0d76 0x8fc09581230be6 0xcdc3b584350af2) (w 0xe5c09283c1051e 0x154382848109e6 0x110435583a705da 0x11b417382eb0522)) (q (w 0x157406f81150a9a 0x15f408585690dda 0x10fc184837108a2 0x15e219bc6ad0b22) (w 0x1ec095800b0122 0xcdc03a81cb0ae2 0x12042798397024a 0xbb414880550e0a)))) (q (q (q (w 0x11b42d682e705d6 0xe9c2a6856901be 0x164408a81170216 0x110421f86ad0d56) (w 0x1bb42ae83710612 0x18ea048c4510afa 0xc2404883590a16 0x15f41c1869a8123)) (q (w 0xbb4228829100aa 0xc2421f82cf05d6 0xb3c3418678859f 0x18ec1b4858d0a9a) (w 0x1884334834906c2 0x1aba048c3090122 0x1eca048c09106ca 0x16441da840b0502))) (q (q (w 0x161408b854101ea 0x4542a680b30122 0x11442be810b0ad2 0xa4c3d7859081eb) (w 0x13ec21e42cf8692 0x3cc0f78169050e 0x179417a837301e2 0x3d41a6834b059e)) (q (w 0x5fc12f80dd0ca6 0x11ec21483f50882 0x3ec23f851f096e 0x18408a854d0166) (w 0x2442c281170a82 0x11442be810b0ad2 0x1abc35680ea81e3 0x3d62c683590cd2))))))))) (q (q (q (q (q (q (q (q (w 0x1572078c09101e2 0x11442be80f10222 0x7be228857c81e3 0x6742b842878222) (w 0x1632167c05500c6 0x42c3ae85690daa 0xf0436e42e78662 0x8fe11f86c685d7)) (q (w 0x161422082e70869 0x101c13e859106c2 0xc6c2a082f30122 0x5dc0bd82870aba) (w 0xd84175823f0246 0x11442be80f10c96 0xbac11f812303a2 0x15f4078864b06c2))) (q (q (w 0x1d04064427d88a2 0x15c42668345064a 0x1644149812b0b1a 0xa442bc83610b0a) (w 0xa5c09282910e02 0x120c23284d70426 0x15a405880fb0902 0x1a7c111810b0af2)) (q (w 0x8fc09181d10506 0xc54220843f05d6 0x192c1b081150a9a 0x9f4048858505e6) (w 0x4ae07884510afa 0x15f409580610d35 0x3c418d854108a2 0xbaa048c0910b0a)))) (q (q (q (w 0x47c1e082410dc2 0x4ae272821c81e3 0x462120c62d0681 0x97c2ac427d80ce) (w 0x19ac0fe8770850f 0xb9e11c87e70d12 0xbae0cd86fd0339 0xeca18ac06101f5)) (q (w 0xcde1ff83fd02de 0xc0c03386a50139 0x3ea181c6290ba2 0x128c284820f0b66) (w 0xed42ca81ab07fe 0x15c409e83a3074e 0x15a414e8445087e 0x18a402a85d105e6))) (q (q (w 0x81c21183030a82 0x27209ec13103e2 0x1e0409e86f506b2 0x81c211829d0262) (w 0x5c290413d83e2 0x81c2118629027a 0x743c8413d83e2 0x108c0f8829d0a32)) (q (w 0xd64098420f840e 0x83c16f430383e2 0x81c21181f10606 0x18a4038813c841f) (w 0x81c21181f1041e 0xc9c064865a827b 0x1ca216fc35506be 0x2ac06483e70446))))) (q (q (q (q (w 0x15f416f87df068a 0x15c42b48541027a 0x2c37a807100ce 0x18a414e843f000e) (w 0x4c41038423041e 0x6c04e407183e2 0x18a418180710193 0x81c21181f1041e)) (q (w 0x4f621f820880e3 0xb8c106820b0c25 0x15742cf80dd027a 0x4542be813d887e) (w 0x82408385688413 0x8043924209821a 0xa5a105c675031a 0x135c198820d8b32))) (q (q (w 0x165424186750e92 0x15040308121062a 0x5f41c5810f05e6 0x81c2118445087e) (w 0x89405880710b0a 0x4c41ac82090a9a 0x4f62b4813d03e2 0x832107c291052d)) (q (w 0xd6407a820b05e6 0x18407d848309ae 0x10940f88131088a 0x1c42c282070846) (w 0x82e104854d0162 0x1a9411f83e50245 0xc642e38313051e 0x82c2a081d70d1e)))) (q (q (q (w 0x7c409883b501e2 0x15f2078c2070846 0x82e2a0813d022e 0xd041a2831d0cd9) (w 0x1fc0f8813106b2 0x120c26b82970522 0x8242a680b101f6 0x165410582f900c2)) (q (w 0x15a409e857d01e2 0x3c60388585088a 0xe9c08583570af9 0x10fc03f82f90eb2) (w 0x15340388585088a 0xd641fa80f10412 0x1502038c1f10262 0x3c4038813d8212))) (q (q (w 0x82e10783a280e3 0x171a106c1090f09 0x90c14f81510792 0x63410086430216) (w 0x16541da83590cea 0x108c10480f100e2 0x1c6103813103e2 0x13540c98691052d)) (q (w 0x1e6413c84bf093a 0x7040e982f30ae2 0xf942e386830346 0x80409186210b0a) (w 0x2f4356857d0446 0x10fc3f384370cea 0xed40388579088a 0x1aca078c3b50df2)))))) (q (q (q (q (q (w 0x74e2dc81318b36 0x31a0f8c43f00c2 0x88c0f88569020a 0xcc434484350afa) (w 0x13342c28541064a 0x15e4184831b0c96 0x1f441ac86af00e2 0x18bc24940c781e2)) (q (w 0x3141a1862d065e 0x13ac02a87c683e3 0xc7c316836d05da 0x9f405e82e68413) (w 0x85415e82ed00e6 0x3dc006847f0a4e 0xd0c05580bf0172 0x7c42b480df0412))) (q (q (w 0x1bbc2d683710aba 0x1abc06380f50cd2 0x16443e8842106b2 0x2f6038857901e2) (w 0xcc408f81570151 0xd0c39485cb0786 0x2e411e800b0c4a 0xd6400d811900f6)) (q (w 0x1c741ae86bc8153 0xc2c0068669017e 0x2f4038857900ce 0x1d8a063c3590036) (w 0xd743a882390cf6 0xd6405486890fd2 0xd7414686bc8153 0x1cc00680bf0a9e)))) (q (q (q (w 0x1c42bc80c70152 0x6e1ac801b017a 0x4642ea83310d11 0xfc03380b90ba2) (w 0xa7434080c9068a 0xd6403885790036 0x1f7c34481188037 0x16bc17780b90616)) (q (w 0xd640388579053a 0x8e43a2401b8036 0xcc41a180b90232 0xc142ea8667082e) (w 0xd6405e80710af2 0xd741d440678036 0x19a054c3590cd2 0x2f400d80a90616))) (q (q (w 0x19e25f84988037 0xeb41d5822b07b5 0x12fc1ff83fd04f2 0x10fc241847d0c02) (w 0xd0c0558535088a 0x175433383290662 0x15341ac82f3060a 0x4442be81b9021a)) (q (w 0x2f42ca810f0a82 0xd7437740a98b22 0xe9c1ee40c786b2 0xcc421a84310446) (w 0xbcc2ea80a90d02 0x15f42a081b9018e 0x10fc00d8111021e 0x15a405e8595088a))))) (q (q (q (q (w 0x68c3fd401b86b2 0x6ac3fd40a98446 0x1c1c2b840c78346 0x111434f86d10656) (w 0x32603885790472 0x64c0e781250dc9 0x31c222857103b6 0x1542ca87d10a82)) (q (w 0x37e03885790ef2 0x1c3409b870904d9 0x127c06480df00e6 0x1543bc80fb0906) (w 0x15a42c6854d0166 0x1f4411c8541018e 0x37e03885790b2a 0x15e42f781590e59))) (q (q (w 0x3c63e8858d00e2 0x15e411c87d50ec5 0x120c24f80c900e2 0x17c15480fb024a) (w 0x1e0406f80f10ae2 0x16342a680b3088a 0x8e42a080c70ad2 0x1c42bc85950fa2)) (q (w 0x6c05e8115022e 0x12fc23e82e281bf 0x2ac0d1826704ee 0x15e421f870d0da2) (w 0x1f02078c55d00e2 0x11f4277854d0226 0x16340788571097e 0x15f42b4801b0fa2)))) (q (q (q (w 0x1532078c55d01be 0x3c423e823d09de 0x16340388579097e 0x3c62ae85690036) (w 0x9dc3d280a904e9 0x37c2be859f01e2 0x1c42bc843f0aba 0x6c3e880bd0b2a)) (q (w 0x5c41e986728153 0x4dc2f7819f01bf 0x112c150857100aa 0x88c3bf876281e3) (w 0x15403982d1001a 0x4dc21f80770bde 0xe2a039c0710af2 0x67c376842f05d2))) (q (q (w 0x1a9c2e483a50da2 0x4dc03983d301be 0x15f42a085950372 0x1ce0388579017a) (w 0x21404082fb00a1 0x11c409680010046 0x59c22e811b091a 0x120c23a849f0322)) (q (w 0x3ec15481f3045a 0x1cc2b8805f07ce 0x150405981b901e2 0x434087857d0a9a) (w 0x1f4405480ef0222 0x10fc00d858d0bf2 0x16540388579088a 0xa5a000c569017a))))))) (q (q (q (q (q (q (w 0x135c19b80850556 0x7cc116860108ea 0xe04090844b0906 0x194222843f0166) (w 0xcec14b401b8352 0x142428085b309aa 0xda421b83a705b2 0x1e1400d854d047a)) (q (w 0x1c42bc84450a82 0x19405e85950852 0x6e2b480010b0a 0x157405982670541) (w 0x6c089810f0a9a 0x42c28065087e 0x2f42ca81a90ad2 0x7cc118401b8b1a))) (q (q (w 0x9dc13c816f028a 0x127c25f83fb0326 0x6a4241847d0c02 0x6e1c7801a80a3) (w 0x7cc131822d08c5 0x1162039c2a105a2 0x118414882e5006a 0x2bc056834501b2)) (q (w 0x111421f80730156 0x1443e0407380ca 0x8f408985cb074e 0x5f42ae80730a9a) (w 0x1942bc8445087e 0x16540d480010b0a 0x10a419c8427017a 0x6c1ac838f00e2)))) (q (q (q (w 0x26406a40518ad2 0xd1401587570732 0x2e411e81130b96 0x1574039854d06d6) (w 0x16540d480010b0a 0x10a419c8427017a 0x15e435c86a9071e 0x19a42b4835900e2)) (q (w 0x9da015c01b00a2 0x176c231801102ce 0x1424115822d0992 0x12540d482d907ba) (w 0xd1414880308023 0x12fc05580ad09aa 0x10dc111827907ce 0x15342a08011074e))) (q (q (w 0xbcc015810d021e 0xd6421380510cd2 0x10fc0d4801b0672 0x16542148071088a) (w 0x42c28569017a 0xd643ac4011871e 0xae05583148037 0x142411185b30e1a)) (q (w 0x6c1d382d907ba 0x111421f85410f0a 0x2f42ca80710af2 0x15c400085850ad2) (w 0x2fc2fb40318022 0x4dc38684350432 0x63c05f871a80a3 0x1c42bc875f001a))))) (q (q (q (q (w 0x6fc11a812280e7 0x1cc0d1803100a2 0x4dc1ac86a90d72 0x1c42bc80110ae2) (w 0x8d43ad84348063 0x1ce0df85f080a3 0x32c045801f0e75 0x1dfc028870d06d2)) (q (w 0x442b88137046a 0x26601880710af2 0x48c11d81c50da1 0x1c42bc813700e6) (w 0x1c3400f82a280e7 0x1ae411d80ff06ca 0x2be09b87628153 0x8f409080b30a99))) (q (q (w 0x1cc2a080af0446 0x10fc018858d0132 0x2f42ca80710af2 0x15c400085850ad2) (w 0x1f6c24140118022 0x18421980fb074e 0x2ac0d181c903fa 0x1c34368876304da)) (q (w 0x15f411c843f026e 0x1ec2018c0710af2 0x324219849d074e 0x1fc06387d50fd2) (w 0x15e411c8595087e 0x45c2a0407380e2 0xc42b8806500e6 0x2f42ca80110afa)))) (q (q (q (w 0x1ce2b480010b0a 0x4942d9802b043d 0x19436284a30a12 0xac1d387388057) (w 0x45c2a08785018e 0x8e4018857100e6 0x2f42ca80010b0a 0x442be843f088a)) (q (w 0x462b480710af2 0xcc411c842b064d 0x15e43e883590d12 0x15e43a8875d00e2) (w 0x1f441ac800100e2 0xad435e40318022 0x266159868a80e7 0xcc403986690752))) (q (q (w 0x2f421a84370eba 0x443e883590002 0xea4145809880e7 0x2f400887d106b2) (w 0x443e883590d56 0x150405581208133 0x2be21f83170b82 0x12fc1c984d5052d)) (q (w 0x1840dc827907ba 0x199c19883110a82 0x19a417980af099a 0x15f403982230132) (w 0x442c887d10062 0x10fc2b480010b0a 0x605e8595088a 0x175402180a1064d)))))) (q (q (q (q (q (w 0x2f42e086670662 0x1c42bc80c50686 0x463e883590002 0x6e41be822309b5) (w 0x15043c28585086e 0x42431287150afa 0x19a41d482050216 0xd6406283430022)) (q (w 0x1654222843f0fa2 0x40388579017a 0xe640c283dc8023 0x15040dc801b074e) (w 0x42c084820d0afa 0xd640628345053a 0x2f42ca8445087e 0x4400080710af2))) (q (q (w 0x2f403f87588037 0xc600081090a82 0xf72021c1090001 0x6e4222843f0446) (w 0x15c43cc84a280e7 0x1cc10f870d024a 0x15e4222843f0372 0x111c3c2854100e2)) (q (w 0xc41d3804300e7 0x4400080bd0b2a 0x16541d380728063 0x1ce0088001017a) (w 0x15e403984550dc1 0x133a04cc03100e2 0x15e42228125026e 0x1e6410540a180e2)))) (q (q (q (w 0x2be0508585088a 0x15c42f686a30c99 0x12fc24e84d5015e 0x6e404c822304f2) (w 0x10fc2a0878500e6 0xc400d80bd0b2a 0x4008810b0afa 0x408480710af2)) (q (w 0x1ce19081e68063 0x180416c83a7015d 0x12fc262849d09aa 0x15040dc87850b0a) (w 0x99c082855c8133 0x4421f80990f4a 0x402180bd0b2a 0x1d7c30285ee815f))) (q (q (w 0x15c409b80a900de 0x2f41388043015e 0x2ec006801b0022 0x1c42bc80310182) (w 0x6e00084470002 0x8840ef80e7049d 0x4042b885df024a 0x15e4222805500f2)) (q (w 0x9dc25f84b500e2 0x12a42834031887e 0x16c00283730c16 0x944092815b0326) (w 0x27c1118221049e 0x2ec08180d70d2e 0x12d424e8445011e 0xc421f8277097e))))) (q (q (q (q (w 0x6e4082855d0b3e 0x15f42ca80430a82 0x1c42bc80bd0216 0x7ea002c0010036) (w 0x14081857101ae 0x167c018843f0176 0x15040dc81050aba 0x42c2be85950086)) (q (w 0x6c0388579017a 0x17ba002c0010022 0x16e09b875f01be 0x10fc3a382f301d9) (w 0x1b6c1b982cc80df 0x4142cf855d01da 0x14006810b0afa 0x4008801b0d46))) (q (q (w 0x1bc1d380710af2 0x10fc13b84c50c02 0x14006805b0ae2 0x15742cf80310d46) (w 0x16542a081b9020a 0x6c08580430afa 0x15e405e80010022 0x167c018400180e2)) (q (w 0x150408281a70aba 0x16bc03c806b0ae2 0x10fc01c857d0f96 0x1eec0388579018a) (w 0xf2420340058002 0xf4c2e44011873e 0x165404c85710cb2 0x1f2c0aa81510022)))) (q (q (q (w 0x1421f80390afa 0x43dd80c5043e 0x28200dc0710af2 0x1400087cb0212) (w 0x7dc00d8248800b 0x141108109043e 0x8bc13c84bf093a 0x15f406281070a9a)) (q (w 0x15e421f87bb0072 0x16000859700e2 0x12b40fb83b90245 0x1e5408382210022) (w 0x69c2ca8571026e 0xe42be87cb0372 0x1c42bc80c5087e 0x4f40d180010f76))) (q (q (w 0x11a42554005800a 0xa7406e85850d0a 0x2e4371855d0b3e 0xe42be87cb021a) (w 0x15e421f80010f76 0x46002856900e2 0x15f42a6822f0261 0x1c42bc843f0072)) (q (w 0x1efa00dc0010b2e 0x2c32d824900fa 0x1a8413d81f70012 0xc609b870d0442) (w 0x1f2c01884870ae1 0x1eec01c80050ad2 0x6c0388579087e 0x14d2018c0010a82)))))))) (q (q (q (q (q (q (q (w 0x4400d80310156 0x4600285690a82 0x374387859b0e05 0xc608980108037) (w 0x68c0d487a90b29 0x12f42c280650ba6 0x15a40088445053a 0xe42be822f000a)) (q (w 0x4942cb843f0f76 0x43e581370ae2 0x174a021c0710af2 0x102202dc445087e) (w 0x6a42ca806b87c6 0x10fc01c857d0346 0x15e43e581370ae2 0xd4c188863500e2))) (q (q (w 0x153402183450022 0x1be01880010f76 0x15a403787ed00b5 0xc42a6822f000a) (w 0x10fc3dd80390afa 0x4dc2b881250b2e 0x1c42bc80010f96 0x1942dd858480b7)) (q (w 0x43c2cf406f80aa 0x3ec23e84bf04ea 0x10c02d80ab00de 0x443e581370ae2) (w 0x153411780050ad2 0x10fc01c857d0062 0x42cb80710af2 0x16e32a855c8087)))) (q (q (q (w 0x16c25f847d0e09 0x8bc00285690aba 0x15e421f80390afa 0x43c000859700e2) (w 0xc6018854d0022 0xa742c2405b80aa 0x63a037c06500de 0x5843ec867703d2)) (q (w 0x17bc0cf81bf0246 0xc403785710f86 0x1c42bc804300b6 0x15a400087bb0f96) (w 0x1b22000c011000a 0x1621b8435077e 0x19f2008c1cd0a81 0x32a018c2350eb6))) (q (q (w 0x1c2a021c0070016 0x24c0198013028a 0x3ec38181930322 0x4e0f985b30bb6) (w 0x195a02dc3bf0815 0x9da037c68302f2 0x4e26482790026 0x1c626485db0311)) (q (w 0xe92049c7510071 0x1be433a4099826e 0x47c36f409f876a 0x5bc0b582508143) (w 0x2be19e86948153 0x2f600480c10d41 0x2fe16084d302b9 0x30610f85a1086d))))) (q (q (q (q (w 0xd1a064c30d0811 0x4e403b40d58b7e 0x366226856a80ef 0x37e25f851306cd) (w 0xdda076c259098d 0x3c61f782930256 0x3ae334835901d5 0x22400a80d30051)) (q (w 0xaec1d182ef029a 0xd941dd8299086e 0x64c2ed8346802b 0x173c0bf4029824a) (w 0x113c1f483768113 0x5140a380ce81a7 0x1043aa40cf825a 0xaba020c0790c56))) (q (q (w 0x8d439080410b7a 0x1632020c11f00f2 0x2de05580b70b5e 0x11342ca80910b2d) (w 0x4542a640f5889e 0x40e058846681ff 0xb4208cc1370af1 0xcca090c2250162)) (q (w 0x1ca4065412b8ada 0xbba096c43506b2 0xcfc15341318712 0x4f600080ae8273) (w 0xaa207dc0b301f5 0x1cc21c414581c6 0xdcc053817f06da 0xce421f87f1050e)))) (q (q (q (w 0x11ec20e8421084a 0x11fc28f8527096e 0x872039c0e90c9e 0xcd42d840a7816a) (w 0x10404984330562 0x8e4390800700f2 0x36c09840078072 0xd74375404181a2)) (q (w 0x66402080930d7a 0x2d601c801d026e 0x87c10d870d0f6d 0x1552068c0390472) (w 0xddc23482e30222 0x36c085856081b7 0x2ac09b85370002 0x1e3206dc58301a2))) (q (q (w 0xf4c2f7808b0202 0x10cc15c83c3074a 0x122c02881fd0fc6 0x9b404d82390386) (w 0xcac141408b8072 0xe411c80db0116 0x80c3a2408b81a2 0x1b44141832b0ef6)) (q (w 0x1a06dc0390472 0xac42d84007818a 0x2d20a3c6eb0126 0x105c00381470f1e) (w 0x1dec0ca81990e8a 0x8e400e8217026e 0x42c02040078072 0x1df2020c131003e)))))) (q (q (q (q (q (w 0x26c0288041002e 0x8e4003826d0ec6 0x34404580db0072 0xbc416582ee800f) (w 0x10cc1cc8130802f 0x10601c82390d12 0x140423483ff0b15 0x22e000833d06ee)) (q (w 0x44408a86810fca 0xbcc14783310216 0xeec1cc82ef002e 0x10436f8093074e) (w 0xe411c81a300a6 0x159a00bc2170ae2 0x2d62ad82e30216 0x1a4c07b81170a65))) (q (q (w 0x2d43a381ab0216 0xcf41bb850108d2 0x414182690ae2 0xe6417782f30fca) (w 0x8e42b88093074e 0x106402040938072 0x4cc091809306c2 0x24e01c80170156)) (q (w 0x2d6335811d0fe9 0x8e400b82830126 0x10200bc2170072 0x4fc08b80390fd2) (w 0x5e00e8017023e 0x85c11c80b50fc1 0x17443a586808083 0x4543c6812d0086)))) (q (q (q (w 0x40403d800b007e 0x102021c01d0472 0x10c3f087430406 0x5c08b82170472) (w 0x22417140178072 0x1de400f85b08083 0x17dc344812d06c2 0x26c11c810b003f)) (q (w 0x5e00b803904da 0x26c01c8239003d 0xe41ac8752803f 0x155c02f80fa8087) (w 0x2262a885310a8a 0xe642f382f30115 0x41de408b874e 0x68c299828304a6))) (q (q (w 0x15c408887e50116 0x4ec021811503be 0x87c10d87b70fba 0x42c01c8239002e) (w 0x4943b14017822e 0x1c14241849f0326 0x42c2aa856101c6 0x1f1401c82390222)) (q (w 0x1c2b880170a72 0x38c26e87048117 0x94c2aa85610e5e 0x8e414181110216) (w 0x24c3ea808a8127 0x15c400b803903be 0x5142b0408b800e 0x9b405581250216))))) (q (q (q (q (w 0x8e429c808b0436 0x15c400b87c50072 0x1e32003c117000e 0x2ac02040178216) (w 0x8e4136821f03be 0x1c22785948117 0x40409c82ee800f 0x2440034093817a)) (q (w 0xa042f48122816b 0x5fc0ef82190466 0x17c382847f096e 0x45c22685430abe) (w 0xc2408580d90222 0x7a05ac007016a 0x7fc34f84030126 0x1a2421983bf0ec2))) (q (q (w 0x87c04d85f70cfa 0x2d401c823904da 0x100c38b401f800e 0x7a40fe84550cfa) (w 0xbb2049c239042e 0x2ec03d809b8796 0xc0434180170016 0x743f3867d082e)) (q (w 0x75c049821b00a6 0x19f4335407b8472 0x1ec34f81f90406 0x5dc3b9407b8472) (w 0x24e11c869f0246 0x1ec04981d10245 0x11a4382808880f7 0x26a044c1930942)))) (q (q (q (w 0x1b0c202808900aa 0x19741cd84bd0fd6 0x454088810b01b2 0x4942b881a303ae) (w 0x1ec01c83090882 0x12f408b82d48127 0x1ec18480930f6a 0x7e0038571003e)) (q (w 0x1c00f811101f1 0xe42268586803f 0x77c3d5866a80f7 0x1c1423f84b703ba) (w 0x155407c856101c6 0x8e408b81110216 0x7c2b8800700f6 0xdec2db83bc803f))) (q (q (w 0x1ae1c4806a8127 0x1a7c10186890ed6 0x1c01c801f0396 0x1f401f87128137) (w 0x48c0bd81730a0a 0x158404581350136 0x444085855501f2 0x8e434f86d1022e)) (q (w 0x1c00f81cb0072 0x1c048807a807f 0xc242f4403f807e 0x72c11982370246) (w 0xf8c3b583c480f7 0x80c18484090f6a 0x10240bd80f90246 0x146c36883090222))))))) (q (q (q (q (q (w 0x7c0e5803f00f6 0xfc41e34007800e 0xfe14686b0803f 0x1aca00ac3050029) (w 0xc24051407b88a2 0x28e22881d28137 0xe5205ac42101e1 0xfcc01540bb85f2)) (q (w 0x18e03180ba8057 0xe205dc3b5076d 0x1042b2403981ea 0x1042b140bd8ab2) (w 0x10605e80b50aae 0x158c03087d10549 0xe1205ec0070a76 0x17ec2a4856500e6))) (q (q (w 0x3d405e80b50a7a 0x44408b810b022a 0xd2400382db0b1e 0x87a039c03906b2) (w 0x1cc055821b0f6e 0x1af2039c0390472 0x1c16d8757056e 0x2d601c8239086e)) (q (w 0x13d4055876f0075 0xde410d812508d2 0x1f440fe805106ee 0xb6c2c780f50e8a) (w 0x10dc1d38689000e 0x42c19c80390472 0x14ba01dc0730222 0x19a4143868506e2)))) (q (q (q (w 0x162429e85fb0aca 0x125c0f1845a817b 0x93c01a815d0d3a 0x6c434f825304a2) (w 0x180436281a3036e 0x11fc2418295096e 0xe434282e10bca 0x3a4003806305f2)) (q (w 0xe411c8437074e 0x19a4144867a806b 0xd4298853b0116 0x8e421b82db0b1e) (w 0x103c05a803b017a 0x45c08880730d12 0x1c01c80f50216 0x19a414480ea806b))) (q (q (w 0xb6c01a856300c7 0x44403980b50076 0x1c01c810b022e 0xd6405a8062806b) (w 0xb6c08881170072 0x97c04987ef000e 0xd42ad85670e62 0x8e400382db0b1e)) (q (w 0x44408580f50072 0xee0008092806b 0x22c09b857107e6 0x156c2b3873104be) (w 0xe407a8239000e 0x18e01a81110216 0x154412f83730871 0x140c2d9851f062a))))) (q (q (q (w 0x103c1d386c50a12 0x1a2421b80c70156 0x8e400383590086 0x44408580f50072) (w 0xa92039c063006a 0x8e438680ab0002 0x3041d1408b8072 0xac04483a7024a)) (q (w 0x18404585710356 0x8e416d80730d36 0x42c01c811501ea 0xfac01a8111022e) (w 0xae003806305f2 0xfac06e825f0075 0xac29f85310d26 0xe407a8239000e))) (q (w 0xae08881170216 0xd601587ad03d5 0x3ac266830f0009 0xd410d80170196) (w 0x1b44085807d0016 0xb6c0e581170a1e 0x1de408a802b000e 0x2c0390472)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,119),(2,106115154436239),(3,12953509966),(8,132503030849552),(9,1072094763705943442779546050574),(10,136904701501641),(13,4722659243235783974926),(15,38689980123176028550324241),(20,50477375866878870080053262),(21,16107708599),(24,9187564043223428407462),(27,126033247002113479417102347),(28,16644579511),(30,12322888959833724805134),(31,16175136973),(32,4665484094935024175703510519005206),(33,968380035038888064),(34,114363102224523),(35,38688024574643932124889113),(36,15717511525130361974661126),(40,1121515066753458342),(41,8486331036855090684078),(45,1121528812326690992),(46,82209907568657337390530567),(51,27649384496),(53,132505715450032),(55,1121528813870252205),(56,8782736489774992840212932943273998),(58,132505983885488),(59,1040445325121503367),(61,21475369016),(72,16712081537),(75,94902890705772103887831080),(76,1040455772025577647),(77,1117025213504741583),(78,8523368657784717525126),(79,136905574195431),(80,16443449513),(81,35737886253070),(82,1032498819066746077869668278298),(83,103367511405016790554042393),(84,172630640795674),(87,4722897968103176994864),(91,8523328085245695352855),(93,1121528813870055600),(95,23576857725379736531984394),(97,14832345161),(100,1085497266461343889),(103,5963721700726446187940274256396294),(105,235303408115815),(106,4722897968103177027640),(111,1020135437826175663019831861273),(113,927828394320977935),(118,4722659243236522172442),(122,129),(123,157232243359766),(126,8523368657782637453447),(127,1581080),(129,4722897968102505701401),(140,127005338427446),(141,222104838832168),(144,38688024552122085697331214),(149,132505983983792),(158,576521229805486128),(167,128104850071694),(177,596758433233301090717862993945),(186,83571004416057),(187,1121528813870096557),(191,172626681258013),(193,64875548499999),(197,5821368504563612009175459951755286),(198,1121528813870317752),(203,71335109796399563205386415),(228,97318523633680),(247,1572993),(264,10588962553855329320982),(266,190221686226970),(270,12618104419557713690646),(288,8154433776310258565318),(290,1116998273120780440),(291,11806492703664302841873),(298,1441222253865246745),(304,224854490456104),(306,190229135458335),(309,12886450332),(331,12322920481182758518798),(333,127008090284233),(338,4722897968100895014926),(342,128452205653182433972502536),(353,114363102503110),(358,9187523502574337007676),(359,792726998207307791),(361,79172421034033),(363,207996897112934841962662535174),(369,157232243384342),(373,8597218666330316988586),(384,132505379938511),(387,1035945575999725773),(394,1288072926217814033),(401,7637776301465502171283),(406,1040450275608494287),(414,227057742037102),(419,237503102500974),(433,14564294809),(439,228707009478766),(443,235304079245422),(444,233105055989870),(447,64878568546352),(454,1288059732078313497),(472,13282155690358707970088),(483,38689980154701225941917713),(525,19194429454),(527,1288059732078338073),(545,4722897968103177027632),(547,1302592),(548,4722897968102841335834),(553,35737349472282),(555,213856219643910),(558,213308745809960),(559,164378196393990),(561,224853617901608),(562,3449143),(564,3514655),(565,3547451),(567,218256548134952),(569,3350797),(570,3481873),(571,3514641),(572,3514649),(573,3416349),(574,3383583),(581,106114953126063),(582,3186983),(583,3318097),(588,21475369008),(589,3350827),(591,3481903),(595,1992482575181754466322),(597,129361814882706616601772058),(600,4722852922211298672688),(602,3383611),(603,3416379),(612,3547457),(616,1288077325875011610),(620,3514703),(624,3383639),(625,596758433233301090717862993976),(627,3383643),(636,4132561606655254822952),(637,4132561611054912176172),(648,175926222905361),(650,3449209),(655,3416445),(659,3416411),(666,19193389078),(717,2629919),(719,10469515325),(724,100617260548153),(729,3547423),(743,2580767),(746,14228791503),(747,1085494518957400233),(748,2029371555880986820614),(750,1040432131183337622),(753,132505111232621),(759,1040432130981970062),(772,7084382987553988771984),(773,522468138672422968),(779,1918659564040838266886),(781,1085473625417785500),(784,132505916866767),(792,8855301946026721869968),(794,14564384972),(796,132506990534832),(797,16711885004),(804,132505044336838),(810,175926222979101),(811,1121528813870252208),(821,8486331036855090659496),(830,1121530463808970936),(833,1121528814205984976),(834,1288072926217846801),(836,1121530462130938039),(838,1085494518957662409),(846,1918668573440794230794),(847,1121502422705299632),(855,136905372664009),(864,75264524651099022461124785),(869,9187564044322335940742),(872,1040432681274704047),(873,134705007132872),(876,1121528813870399686),(883,968387729405624455),(884,1711543786435780661),(886,14832697501),(888,1085463728873414798),(889,1085463729074946190),(890,932356186829086859),(891,8486322025257252274310),(892,136905372795097),(893,132505111232683),(897,157232243359758),(898,157232243384334),(902,1040432681274695830),(911,824254949143756935),(923,522468138672390173),(926,1049448126799470726),(936,1121523865061171383),(947,128106460790951),(952,8486331036855224877224),(962,113259362263121),(963,1278045),(969,9187564043776405545143),(972,113259361722383),(973,10604478491),(979,11806492703664571342873),(986,132506722099376),(992,1288116365316718639),(1000,15436791927),(1001,98967926169768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1558841,get4 s1558841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1558841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x8e402986c10f25 0x2e01581cb0072 0x1441a483590081 0x1c05582170062) (w 0x48c08880390122 0xac08581d503a2 0xa200bc00b03be 0x19f4021821f0fa2)) (q (w 0x38c00581fd002e 0x72c091857107e6 0xb6c0d181d103aa 0x24411c8117000e) (w 0x1e015810b0072 0x5cc01580050de5 0x2e01c80070d3e 0x2c11c861b0ee1))) (q (q (w 0x1a7c0fc811104de 0x5dc01580070072 0x44401581f904de 0x5e01c80070d3e) (w 0xac3a883890815 0x1bea014c039000e 0x80c0ce86890712 0xf043658123000a)) (q (w 0x1c34f802b0052 0x5c10d8219003a 0x19aa002c0390472 0x2ec002811d0016) (w 0x8e40158007002e 0x12fc3d340058072 0x2e12d84b0800f 0x1be400a86d30715)))) (q (q (q (w 0xed4184803f013e 0x5e22080ec802b 0x10ec374816d08b9 0x7613b82750292) (w 0x93401981650d39 0xc34e4029849e 0x7d4001c097094e 0xa3c180805a8057)) (q (w 0xa7416286f48063 0x17c0094033813a 0x14d2009c5690a82 0x2438f40358b36) (w 0xe608f86308013 0x17201dc0b90e19 0x4242b440238046 0x43c169857c807f))) (q (q (w 0xa1420a40418222 0x10e423184f90a1a 0x147c117822b0876 0x10e000836f01aa) (w 0x1462ae82670f0e 0x85424b82bf02b9 0x12d4273846f04a2 0x195439b84bf0826)) (q (w 0x14e0738267045e 0x16441da86f90599 0x10c02983ef0b2e 0x99c0f780ef0f0e) (w 0x15340c083f50afa 0x89400180288087 0x354221846b0456 0x10c2ca83eb068e))))) (q (q (q (q (w 0x99c0f781810002 0x15e2001c54d0afa 0x2ac02a85dd016e 0x161423e80f70e06) (w 0x110c13b83eb097e 0xa62be81ef0002 0x2c41c682290421 0x2c403282a48087)) (q (w 0xb1c17e405387e6 0x20c2478037004e 0x12408d85d90102 0x9740948127030e) (w 0x84c0f281e10496 0x165c11480430316 0x11d42ca8591002a 0x16141f683f108ca))) (q (q (w 0x40c23f84810906 0x1e6c02980b100be 0x15342b4855d0f82 0x408a810b0222) (w 0x3d42a080050af2 0x25a00ac1170ae2 0x95c2be402784e6 0x15c40d28443002a)) (q (w 0x400a81ef0afa 0x63405081d8806f 0x195c03780438cfa 0x15f4111822f0b2e) (w 0x15c41f88591002a 0x1bc30480428093 0x7c2c840438cae 0x15f40f780010086)))) (q (q (q (w 0x10e2a08571002a 0x163400f832d0b21 0x15c40008349069e 0x542be854d03de) (w 0x30c1d840538612 0x98413384f70aba 0x7bc2b883710876 0x29a02dc0150afa)) (q (w 0x175c1d085790522 0x26c2c683c90002 0xf1c00f859100b6 0x130428f84bf09c2) (w 0x50c18484e307b2 0x10b41d387b50296 0x7bc12384c30a2a 0x15c400a857d0a9a))) (q (q (w 0x764000859700a6 0x138c1d383e50f6a 0x10c2cb8053085a 0x412384c30a2a) (w 0x15f42a081ef0ae2 0x144200fc309002a 0x7c024833d097e 0x7bc2b880010612)) (q (w 0x542be854d0a82 0x419e8066803f 0x16541f6857d03de 0x15c40d3801f803e) (w 0x10e00a857d0a82 0x15f40d381ef0279 0x1262b883f3002a 0x3342c6803d019d)))))) (q (q (q (q (q (w 0x64c05580c5091a 0x1c422e8023010a 0x11e426c849f0026 0xde41a3803708ee) (w 0x8b4115857906ee 0x1e641f98049044a 0x7bc00080430b0a 0x15342a08571034e)) (q (w 0x142024c0150afa 0xd1c01b8013020a 0x15040d381ef0002 0x15c42c283f3045a) (w 0x15f42a680490f0a 0x15c40d3801f002a 0x4e00a857d0a82 0x10c2c283f3015d))) (q (q (w 0x42a081a70026 0x542be81ef0ae2 0x15c400081828027 0x4c01f80150afa) (w 0x7e08985408027 0x542be8571034e 0x17c00d40378026 0x15f40f781070ad2)) (q (w 0x4342ae8037002a 0x4c2b881130a82 0x5612d857c8027 0x15a200dc2770af9) (w 0x4342a64037862a 0x10e1bf857c807f 0x88c11386d10af1 0x41bf80d50346)))) (q (q (q (w 0x12612d80f50026 0x1460bf85cf0e09 0x15342c28061003d 0xb8c382841f016e) (w 0x9442bc84b908d2 0x6740cf8159026e 0x7e06e825f0026 0x1ed2029c6e70281)) (q (w 0x13442c68053029e 0xfa42ca819f040e 0x422483ef0b0a 0x2ac07a801f0b22) (w 0x94425c846905c6 0x374009819d02b2 0x7e2b4855d04be 0x48c13a81e90b51))) (q (q (w 0x4d4097857d001a 0x2ac00f8579000a 0x57c23484bf05c6 0x94425c84b502c2) (w 0x4c0ce819f02b2 0x15742b480dd04be 0x1a140e4401f81ea 0xfbc1a3837f0b66)) (q (w 0x14e0d180130002 0x142bc841f01fd 0xd1c1bf85b30afa 0x99202dc1a30002) (w 0x12fc17684e70f0e 0x72c2be82770612 0x14c2c283e90b2a 0x68c12f80130b22))))) (q (q (q (q (w 0x15742b4805b01ba 0x442ca405381ea 0x77c2c280290d0a 0xb8c1278579016e) (w 0x56423e84b50bde 0x9c413b8453097e 0x68c06e825f0026 0xa63c380a48023)) (q (w 0x161405b82e308fe 0x9fc2bc859507d6 0x140e5848b0502 0x16c02980110afa) (w 0x37407a8013003e 0x48a008c55d0ad2 0x6f4140827f0052 0x68c13b857d0386))) (q (q (w 0x157412f80f50026 0x214012854c803f 0xfdc1fc81150d3a 0x3cc21d8169005e) (w 0x3d400981810f0e 0x126c27e40298aba 0xbc026815d07c2 0x14e079843b02d2)) (q (w 0x1504014805b8f0e 0x147c23d818100da 0x12dc128848308ea 0xddc12f80dd08fe) (w 0x407a870508d2 0x142bc81e10026 0xa62ae805500a2 0x13c1f0847309f9)))) (q (q (q (w 0x14c0b4802f0592 0xfac3c380f30876 0x11ec0c080290b0a 0x11fc25b82510a3e) (w 0x11a41bb825f01ba 0x15742b480550e0a 0xa6009800101ea 0x57403f802d00f9)) (q (w 0x6042c283eb0376 0x16a016c1650026 0xb403685410372 0x5242378497094a) (w 0x9dc13a816503da 0x66c00c80290afa 0xddc1288159003e 0x11ec25b851f097e))) (q (q (w 0x14423f847d08d2 0x37400880550e0a 0x4c0c080010ad2 0x462ae825f01ea) (w 0x130423d851f00a5 0x5640ce81a304ee 0xf6431c40198302 0x12d40d1851d0876)) (q (w 0x97c00c8251002e 0x32200cc5950026 0x73418682ed079e 0x7e00980790de2) (w 0x7c2a080e70031 0x1e42ae80f50f0e 0x111c2ca80130022 0xc8c39e40198022))))))) (q (q (q (q (q (q (w 0x1124006840d01ae 0x56402283cf0042 0x3d4000819d033e 0x4c03c82ed05de) (w 0x68c0e5801a803f 0x1324184801f0037 0x42ca8019068e 0x157412f80f50026)) (q (w 0x9dc22340198022 0x85427584c9003f 0xbb415e878701ce 0x68c009807904be) (w 0x2fa014c0f50aba 0x8540b4802f009a 0x12dc29380f304a2 0x130400f402d88f6))) (q (q (w 0xb6c0c0802d003f 0x15043c3801301ce 0x3d40d18029011a 0x114a014c55d04be) (w 0x15f42a081b901ce 0x6740ac810b0212 0x4c03c80190052 0xab200cc0110aba)) (q (w 0x13427d83af06a2 0x94042808705ba 0xfac00980030366 0x97c00080f501aa) (w 0x8bc32a84c508ea 0x21a012c57d0a9a 0x8c07280e105ae 0x6b4054804b07be)))) (q (q (q (w 0x147c23a843b004a 0x13042628411096a 0x8bc32a860b097e 0x15f42a6825f01ea) (w 0x10e4207809e8047 0xfac28f85910b2a 0x4221801f07de 0xa00fc10b0afa)) (q (w 0x15f400981ad0366 0x8c00f85968007 0x4242a0800301ea 0x97c00881070216) (w 0x1e1c2ae80190b0a 0x13ec07380a8803f 0xf6434185970822 0xbd43c3800b0872))) (q (q (w 0x147c00f82f305ee 0x13042c88595096a 0x9dc1f783eb097e 0x15f42a080030886) (w 0x4083810b0212 0x4400c858501ea 0x117a001c55d04be 0x93c054815d012a)) (q (w 0x584006401184a2 0x68c22b819d011e 0x12d425f8277003a 0x15402b80590022) (w 0x12ac00484690e06 0x10ec00981810156 0x6cc015400981ea 0x93c054827504ee))))) (q (q (q (q (w 0x11fc23e84b7097e 0x4c0c0800901ee 0x15e407a843b0872 0x4142b4400981d2) (w 0xa004c0030012 0x2b430b400d8222 0x9540d6800f00ae 0x15342a0870301ee)) (q (w 0x414086810f0ad2 0x9d40a480f50006 0x12e425a8469097e 0x15f4229825b04a2) (w 0x4a007c0f5001a 0x8bc2cb40118036 0x3e0ac800e8033 0xe2a00dc76705dd))) (q (q (w 0x89c27183490482 0x100c200859707ae 0xe7436c81950af2 0x434683a50132) (w 0x4c2c681cb0afa 0x15a40828002803b 0xd140558315003f 0xc3c0b185968047)) (q (w 0xd6c31a83590a9a 0x12fc23e80230692 0xf2432485850932 0x68c00e800107a2) (w 0x7342a081cb0afa 0x153200ec0130b1a 0x89c11785790076 0x632012c2230026)))) (q (q (q (w 0x88c012859706b2 0x27c100818c804b 0x31401b402986b2 0xae00985dd0156) (w 0x1e6c3c38053002d 0x91408681070aba 0xfd40c081f70056 0x11f40098001015e)) (q (w 0x130428f847b097e 0x96c0f7802504f2 0x18405140178afa 0x1e1c07380a48057) (w 0x4140f7855d04d6 0xa400b802b0ad2 0x161401282790982 0x48c2a0801d053a))) (q (q (w 0x7040e681ef0afa 0x163400981cb038e 0x52c1d140178346 0xbfc161401d82a6) (w 0x1f4c03b80330c6a 0x161414e8039003a 0x42be837f07d6 0x16540d1858d0026)) (q (w 0xc0878111002e 0x5c0358634802f 0xac2b4401d8b1a 0xc2be8105004a) (w 0x15043108585001a 0x163400e838b0636 0xa6c3768002803b 0x5c2c6801d0256)))))) (q (q (q (q (q (w 0xfac0198584803b 0x163407e801d0b2a 0xdfa00bc013002e 0x742ca80010082) (w 0x15f200bc003002e 0x5e00180170222 0x161414e85d50585 0x342be804907d6)) (q (w 0x18d41ac83530b2e 0x163400e8595002e 0x340208042802f 0xd424c401d8006) (w 0x15a405981110afa 0x4342a68017020a 0x4640cd40178006 0x4342a6800f008e))) (q (q (w 0x96c0f781050ad2 0x15f400980170346 0x15a407480030222 0x167a007c003020a) (w 0x442f140178dda 0x7bc1b880170876 0x400e401784e2 0x1c2a6401d8b2a)) (q (w 0x15f4086833d04b6 0x3d4000800d0006 0x10241ea8196800f 0x16141848013079a) (w 0x16441f4859507de 0x6c0d04025801e 0x15403c841a8037 0x4425f847d0036)))) (q (q (q (w 0x81c0098409080a 0xfbc2c283090882 0x164400383e90b2a 0x1004175401b801e) (w 0x48401f87868053 0x2c02a80790ad2 0x81c014840b0346 0xfbc2c283090026)) (q (w 0x3c2c883e90b2a 0x9400d83d90882 0x1c006857d04b6 0xbbc01086f68017) (w 0x4c012800b0342 0xfbc2c28309040e 0x164400383e90b2a 0x1042ae4007801e))) (q (q (w 0x16541f4801c8017 0x1612006c00f0b22 0x3c2c883ef060e 0x10240d1837e8037) (w 0x142be800107c6 0xd6400d80070af2 0xa00ec00d0c76 0x406f854d021a)) (q (w 0x1c2bc80050afa 0x742cb800d0692 0x874059801e8043 0x130c28a842d0722) (w 0xd8c2a6822f00f6 0x161404d858d0036 0x84270833d07de 0x4006801d0b2e))))) (q (q (q (q (w 0x15f40f7800f0b22 0xd240038579000a 0x8a006c389070e 0xf414b858d0522) (w 0x6b40138159059e 0xdfc03d80110292 0xc6c2c2854104b6 0x3c2c882f30612)) (q (w 0xcf425f800d0afa 0x13641a3846b0b66 0x15e400281ef06ee 0x5d200dc001000e) (w 0x15f4001807b021a 0x140f7833d097e 0x165c00080070af2 0x147425f80170d5e))) (q (q (w 0x15f400081ef067a 0xe2c0038579000a 0x5200bc00d0036 0x560038579000a) (w 0xdd42a680310031 0x1d42be807b021a 0x140f780150022 0x161431080070af2)) (q (w 0x3c2c8801707de 0x1502001c003001a 0xf6420481cd0012 0xc260851f0876) (w 0xc243108371002a 0x4c00b83ef0b0a 0x15f40f7800f0b22 0x340038579000a)))) (q (q (w 0x16541f480428007 0x1400785910006 0x2600080070af2 0x1a42b487050015) (w 0x9c0ac819d00aa 0x6bc0da854100f6 0x4c00481a30372 0x12fc06984690afa)) (q (w 0xfa41a3846b067a 0x3c2c880030b2a 0x1c2bc800503de 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h57 h80 h112 h117 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u17 := (R (R Z4011 u57 57) u121 121)
  have u81 := (R (R Z4012 u57 57) u121 121)
  have u29 := (R (R (R Z4062 u57 57) u93 93) u121 121)
  have u33 := (R (R Z4097 u57 57) u121 121)
  have u97 := (R (R Z4098 u57 57) u121 121)
  have u45 := (R (R (R Z4130 u57 57) u109 109) u121 121)
  have u50 := (R (R Z4147 u57 57) u121 121)
  have u114 := (R (R Z4148 u57 57) u121 121)
  have u62 := (R (R (R Z4166 u57 57) u121 121) u126 126)
  have good : Claims4 f s1558841 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1329 82),Z2898,(R u1 Z8 1)⟩,⟨(R Z374 u16 16),(R u80 Z1649 80),Z3463,(R Z374 u16 16)⟩,⟨(R u80 Z755 80),Z2040,Z3826,(R u80 Z755 80)⟩,⟨Z1129,(R u63 Z2399 63),Z4108,Z1129⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1393 u95 95) u123 123),(R u63 Z3035 63),(R u65 Z130 65)⟩,⟨(R u65 Z450 65),Z1792,Z3542,(R u65 Z450 65)⟩,⟨(R u82 Z910 82),(R u45 Z2065 45),Z3875,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2643 u119 119),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1438,(R u63 Z3234 63),(R u65 Z237 65)⟩,⟨Z555,(R (R Z1875 u33 33) u53 53),Z3615,Z555⟩,⟨(R Z967 u81 81),(R (R Z2217 u111 111) u123 123),(R (R Z3915 u57 57) u121 121),(R Z967 u81 81)⟩,⟨Z1212,Z2691,Z1212,Z1212⟩⟩,⟨⟨Z309,(R u62 Z1513 62),Z3327,Z309⟩,⟨(R u29 Z624 29),Z1982,Z3716,(R u29 Z624 29)⟩,⟨(R u117 Z1065 117),(R u112 Z2261 112),Z3969,(R u117 Z1065 117)⟩,⟨(R u29 Z1236 29),(R (R Z2776 u50 50) u53 53),(R u29 Z1236 29),(R u29 Z1236 29)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1345,(R (R Z2909 u119 119) u128 128),(R u65 Z25 65)⟩,⟨(R u80 Z384 80),(R u98 Z1735 98),Z3488,(R u80 Z384 80)⟩,⟨(R u112 (R u80 Z812 80) 112),(R u112 Z2045 112),Z3832,(R u112 (R u80 Z812 80) 112)⟩,⟨Z1139,(R u112 (R u80 Z2479 80) 112),Z4118,Z1139⟩⟩,⟨⟨(R Z188 u66 66),Z1404,Z3071,(R Z188 u66 66)⟩,⟨(R Z510 u66 66),Z1799,Z3559,(R Z510 u66 66)⟩,⟨Z934,Z2117,Z3882,Z934⟩,⟨Z1191,Z2652,Z1191,Z1191⟩⟩,⟨⟨Z249,Z1446,(R u63 Z3244 63),Z249⟩,⟨Z559,(R u34 Z1924 34),Z3619,Z559⟩,⟨(R u18 Z981 18),Z2223,Z3934,(R u18 Z981 18)⟩,⟨Z1216,(R u125 (R u117 Z2731 117) 125),Z1216,Z1216⟩⟩,⟨⟨Z334,Z1540,Z3337,Z334⟩,⟨(R u45 (R u29 Z634 29) 45),Z1991,Z3735,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u18 Z1082 18),(R u112 Z2268 112),(R (R Z3978 u57 57) u121 121),(R u18 Z1082 18)⟩,⟨Z1264,(R u63 Z2811 63),Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1364 u31 31),(R u62 Z2977 62),(R u1 Z100 1)⟩,⟨(R u1 Z414 1),Z1746,Z3496,(R u1 Z414 1)⟩,⟨(R u112 (R u80 Z819 80) 112),(R u112 Z2052 112),Z3857,(R u112 (R u80 Z819 80) 112)⟩,⟨(R Z1153 u31 31),Z2600,(R (R Z4155 u57 57) u121 121),(R Z1153 u31 31)⟩⟩,⟨⟨(R u1 Z207 1),Z1418,(R (R Z3118 u123 123) u128 128),(R u1 Z207 1)⟩,⟨Z518,(R u98 Z1827 98),Z3575,Z518⟩,⟨Z950,(R u98 Z2151 98),Z3896,Z950⟩,⟨Z1198,(R Z2670 u50 50),Z1198,Z1198⟩⟩,⟨⟨(R Z272 u2 2),(R (R (R u29 Z1471 29) u31 31) u61 61),(R u63 (R u62 Z3268 62) 63),(R Z272 u2 2)⟩,⟨(R u80 Z598 80),(R u98 Z1942 98),Z3656,(R u80 Z598 80)⟩,⟨(R u82 Z1007 82),Z2243,Z3940,(R u82 Z1007 82)⟩,⟨Z1223,(R u125 (R u117 Z2743 117) 125),Z1223,Z1223⟩⟩,⟨⟨Z341,Z1606,Z3378,Z341⟩,⟨(R Z694 u16 16),(R (R Z2010 u111 111) u119 119),Z3784,(R Z694 u16 16)⟩,⟨(R u82 Z1103 82),Z2329,(R (R Z4031 u57 57) u121 121),(R u82 Z1103 82)⟩,⟨(R u18 Z1297 18),(R u63 Z2824 63),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1389 u95 95) u123 123),(R (R (R Z3016 u114 114) u121 121) u126 126),(R u65 Z126 65)⟩,⟨(R u65 Z440 65),Z1778,Z3524,(R u65 Z440 65)⟩,⟨(R u80 Z824 80),Z2056,Z3866,(R u80 Z824 80)⟩,⟨Z1161,Z2630,Z1161,Z1161⟩⟩,⟨⟨(R u65 Z221 65),Z1427,(R u62 (R Z3200 u61 61) 62),(R u65 Z221 65)⟩,⟨Z548,(R u98 Z1839 98),Z3595,Z548⟩,⟨Z962,Z2170,Z3906,Z962⟩,⟨Z1202,Z2680,Z1202,Z1202⟩⟩,⟨⟨Z305,(R u29 Z1503 29),Z3318,Z305⟩,⟨Z619,(R u98 Z1950 98),Z3686,Z619⟩,⟨Z1023,(R u112 Z2255 112),Z3955,Z1023⟩,⟨Z1229,Z2753,Z1229,Z1229⟩⟩,⟨⟨Z346,(R (R Z1631 u16 16) u31 31),Z3437,Z346⟩,⟨(R (R Z748 u16 16) u31 31),Z2021,Z3813,(R (R Z748 u16 16) u31 31)⟩,⟨(R u82 Z1115 82),(R (R Z2380 u109 109) u126 126),(R (R Z4047 u57 57) u121 121),(R u82 Z1115 82)⟩,⟨(R u82 Z1319 82),Z2863,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1332 82),Z2904,(R u1 Z12 1)⟩,⟨(R Z377 u16 16),(R (R Z1654 u95 95) u128 128),Z3464,(R Z377 u16 16)⟩,⟨(R (R Z776 u95 95) u111 111),Z2041,Z3827,(R (R Z776 u95 95) u111 111)⟩,⟨Z1132,(R u63 Z2401 63),Z4110,Z1132⟩⟩,⟨⟨Z146,Z1394,(R u63 Z3036 63),Z146⟩,⟨(R u65 Z452 65),(R Z1794 u97 97),Z3543,(R u65 Z452 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2088 u33 33) u57 57),Z3879,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1182,(R (R Z2645 u119 119) u123 123),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z238 65),Z1441,(R u63 Z3235 63),(R u65 Z238 65)⟩,⟨Z556,(R u117 Z1881 117),Z3616,Z556⟩,⟨Z970,(R (R Z2219 u111 111) u123 123),Z3916,Z970⟩,⟨Z1213,(R Z2696 u114 114),Z1213,Z1213⟩⟩,⟨⟨Z310,Z1514,Z3328,Z310⟩,⟨(R u45 Z625 45),Z1983,Z3719,(R u45 Z625 45)⟩,⟨(R (R Z1070 u81 81) u93 93),(R u112 Z2262 112),Z3970,(R (R Z1070 u81 81) u93 93)⟩,⟨(R u29 Z1241 29),(R u117 Z2782 117),(R u29 Z1241 29),(R u29 Z1241 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1351,(R (R Z2910 u119 119) u128 128),(R u65 Z28 65)⟩,⟨(R u80 Z388 80),(R u98 Z1736 98),Z3489,(R u80 Z388 80)⟩,⟨(R u112 (R u80 Z813 80) 112),(R u112 Z2046 112),Z3848,(R u112 (R u80 Z813 80) 112)⟩,⟨Z1142,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4120,Z1142⟩⟩,⟨⟨(R Z190 u66 66),Z1406,Z3073,(R Z190 u66 66)⟩,⟨Z512,(R u34 Z1803 34),Z3560,Z512⟩,⟨Z935,(R u34 Z2126 34),Z3884,Z935⟩,⟨Z1192,Z2653,Z1192,Z1192⟩⟩,⟨⟨Z261,(R u29 Z1452 29),(R u63 (R (R Z3247 u31 31) u61 61) 63),Z261⟩,⟨Z560,(R u98 Z1932 98),Z3632,Z560⟩,⟨(R u82 Z997 82),Z2227,Z3936,(R u82 Z997 82)⟩,⟨Z1217,(R u125 (R u117 Z2734 117) 125),Z1217,Z1217⟩⟩,⟨⟨Z335,(R (R Z1549 u93 93) u126 126),Z3339,Z335⟩,⟨(R (R Z669 u93 93) u109 109),(R (R Z2005 u111 111) u119 119),Z3741,(R (R Z669 u93 93) u109 109)⟩,⟨(R u18 Z1083 18),Z2269,Z3979,(R u18 Z1083 18)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R u63 Z2814 63),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1366 u31 31),(R u62 Z2978 62),(R u1 Z102 1)⟩,⟨(R u1 Z417 1),Z1763,Z3498,(R u1 Z417 1)⟩,⟨(R u112 (R u80 Z821 80) 112),Z2053,Z3858,(R u112 (R u80 Z821 80) 112)⟩,⟨(R Z1154 u31 31),Z2602,Z4156,(R Z1154 u31 31)⟩⟩,⟨⟨(R u1 Z211 1),Z1421,(R (R Z3119 u123 123) u128 128),(R u1 Z211 1)⟩,⟨Z519,(R u98 Z1828 98),Z3582,Z519⟩,⟨Z952,(R u98 Z2154 98),Z3897,Z952⟩,⟨Z1199,(R Z2671 u50 50),Z1199,Z1199⟩⟩,⟨⟨(R Z295 u66 66),Z1500,(R u63 Z3271 63),(R Z295 u66 66)⟩,⟨(R u80 Z608 80),(R u98 Z1943 98),Z3670,(R u80 Z608 80)⟩,⟨(R u82 Z1009 82),(R u112 Z2250 112),Z3944,(R u82 Z1009 82)⟩,⟨Z1224,(R u125 (R u117 Z2744 117) 125),Z1224,Z1224⟩⟩,⟨⟨Z342,Z1617,Z3380,Z342⟩,⟨(R Z695 u16 16),Z2011,Z3787,(R Z695 u16 16)⟩,⟨(R u82 Z1107 82),(R u62 (R u45 Z2339 45) 62),Z4032,(R u82 Z1107 82)⟩,⟨(R u18 Z1299 18),(R u63 Z2826 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1390 u95 95) u123 123),(R u63 Z3023 63),(R u65 Z127 65)⟩,⟨(R u65 Z446 65),Z1780,Z3525,(R u65 Z446 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u112 Z2057 112),Z3868,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2636,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1429,(R u62 (R Z3201 u61 61) 62),(R u65 Z231 65)⟩,⟨Z550,Z1850,Z3596,Z550⟩,⟨Z963,Z2190,Z3907,Z963⟩,⟨Z1205,Z2681,Z1205,Z1205⟩⟩,⟨⟨Z306,(R u62 (R u29 Z1504 29) 62),Z3321,Z306⟩,⟨Z620,Z1958,Z3688,Z620⟩,⟨(R u29 Z1037 29),(R u112 Z2256 112),Z3957,(R u29 Z1037 29)⟩,⟨Z1231,(R u62 Z2767 62),Z1231,Z1231⟩⟩,⟨⟨Z347,Z1643,Z3452,Z347⟩,⟨(R (R Z749 u16 16) u31 31),Z2027,Z3816,(R (R Z749 u16 16) u31 31)⟩,⟨(R u82 Z1120 82),(R u63 (R u45 Z2394 45) 63),Z4048,(R u82 Z1120 82)⟩,⟨(R u82 Z1322 82),Z2881,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1337,(R (R Z2906 u119 119) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z378 u16 16),(R u34 Z1723 34),Z3465,(R Z378 u16 16)⟩,⟨(R u112 (R u80 Z807 80) 112),(R u112 Z2042 112),Z3829,(R u112 (R u80 Z807 80) 112)⟩,⟨Z1133,(R u63 Z2402 63),(R (R Z4111 u57 57) u121 121),Z1133⟩⟩,⟨⟨Z158,Z1400,(R u63 Z3037 63),Z158⟩,⟨Z459,(R Z1795 u97 97),Z3547,Z459⟩,⟨Z917,Z2094,Z3880,Z917⟩,⟨Z1184,(R (R Z2646 u119 119) u123 123),Z1184,Z1184⟩⟩,⟨⟨(R u65 Z239 65),Z1443,(R u63 Z3241 63),(R u65 Z239 65)⟩,⟨Z557,(R u117 Z1894 117),Z3617,Z557⟩,⟨(R u18 Z972 18),(R (R Z2221 u111 111) u123 123),Z3918,(R u18 Z972 18)⟩,⟨Z1214,(R Z2697 u114 114),Z1214,Z1214⟩⟩,⟨⟨Z320,(R u62 Z1515 62),Z3333,Z320⟩,⟨(R u29 Z626 29),Z1984,Z3722,(R u29 Z626 29)⟩,⟨(R u18 Z1077 18),(R u112 Z2266 112),Z3975,(R u18 Z1077 18)⟩,⟨(R u29 Z1247 29),(R u117 Z2783 117),(R u29 Z1247 29),(R u29 Z1247 29)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1357,(R Z2911 u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u80 Z399 80),(R u98 Z1739 98),Z3491,(R u80 Z399 80)⟩,⟨(R u112 (R u80 Z816 80) 112),Z2047,Z3849,(R u112 (R u80 Z816 80) 112)⟩,⟨Z1145,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),(R (R Z4121 u57 57) u121 121),Z1145⟩⟩,⟨⟨Z194,Z1411,Z3096,Z194⟩,⟨Z513,Z1824,Z3561,Z513⟩,⟨(R Z941 u17 17),(R u98 Z2145 98),Z3885,(R Z941 u17 17)⟩,⟨Z1196,Z2654,Z1196,Z1196⟩⟩,⟨⟨Z262,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u63 (R u62 Z3265 62) 63),Z262⟩,⟨Z585,(R u98 Z1936 98),Z3639,Z585⟩,⟨(R u82 Z998 82),Z2232,(R (R Z3937 u57 57) u121 121),(R u82 Z998 82)⟩,⟨Z1218,(R u125 (R u117 Z2735 117) 125),Z1218,Z1218⟩⟩,⟨⟨Z336,(R (R Z1550 u93 93) u126 126),Z3341,Z336⟩,⟨(R (R Z670 u93 93) u109 109),(R (R Z2008 u111 111) u119 119),Z3756,(R (R Z670 u93 93) u109 109)⟩,⟨(R u18 Z1089 18),(R (R u45 Z2299 45) u61 61),Z4019,(R u18 Z1089 18)⟩,⟨(R u18 Z1290 18),(R u63 Z2815 63),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1375,(R (R Z2989 u50 50) u57 57),(R u65 Z115 65)⟩,⟨(R u1 Z420 1),Z1765,Z3506,(R u1 Z420 1)⟩,⟨(R u112 (R u80 Z822 80) 112),(R u112 Z2054 112),Z3860,(R u112 (R u80 Z822 80) 112)⟩,⟨Z1156,Z2614,(R (R Z4162 u57 57) u121 121),Z1156⟩⟩,⟨⟨(R u1 Z213 1),Z1424,(R (R Z3120 u123 123) u128 128),(R u1 Z213 1)⟩,⟨Z522,(R u98 Z1836 98),Z3589,Z522⟩,⟨Z960,(R u98 Z2157 98),Z3900,Z960⟩,⟨Z1200,Z2678,Z1200,Z1200⟩⟩,⟨⟨Z300,(R u29 Z1501 29),(R u63 Z3273 63),Z300⟩,⟨Z615,(R u98 Z1944 98),Z3680,Z615⟩,⟨(R u82 Z1011 82),Z2252,Z3949,(R u82 Z1011 82)⟩,⟨Z1226,(R u125 (R u117 Z2746 117) 125),Z1226,Z1226⟩⟩,⟨⟨Z344,(R (R Z1629 u16 16) u31 31),Z3395,Z344⟩,⟨(R Z746 u16 16),Z2015,Z3789,(R Z746 u16 16)⟩,⟨(R u82 Z1109 82),(R u112 Z2368 112),Z4044,(R u82 Z1109 82)⟩,⟨(R u18 Z1303 18),Z2859,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1391 u123 123),(R u63 Z3024 63),(R u65 Z128 65)⟩,⟨(R u65 Z447 65),Z1789,Z3536,(R u65 Z447 65)⟩,⟨(R u82 Z906 82),Z2060,Z3873,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1430,(R u62 (R Z3202 u61 61) 62),(R u65 Z232 65)⟩,⟨Z551,Z1852,Z3613,Z551⟩,⟨(R Z964 u81 81),Z2195,Z3912,(R Z964 u81 81)⟩,⟨Z1210,Z2682,Z1210,Z1210⟩⟩,⟨⟨Z307,(R u29 Z1508 29),Z3323,Z307⟩,⟨(R u29 Z621 29),Z1977,Z3694,(R u29 Z621 29)⟩,⟨(R (R Z1046 u17 17) u53 53),Z2257,(R (R Z3958 u57 57) u121 121),(R (R Z1046 u17 17) u53 53)⟩,⟨Z1234,(R u62 Z2768 62),Z1234,Z1234⟩⟩,⟨⟨Z348,(R u80 Z1644 80),Z3460,Z348⟩,⟨(R u80 Z751 80),(R Z2032 u48 48),Z3817,(R u80 Z751 80)⟩,⟨(R u82 Z1121 82),(R u63 (R u45 Z2396 45) 63),(R (R Z4076 u57 57) u121 121),(R u82 Z1121 82)⟩,⟨(R u82 Z1323 82),Z2883,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1341,(R (R Z2907 u119 119) u128 128),(R u65 Z24 65)⟩,⟨(R Z379 u16 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3467,(R Z379 u16 16)⟩,⟨(R u112 (R u80 Z810 80) 112),Z2043,Z3830,(R u112 (R u80 Z810 80) 112)⟩,⟨Z1136,(R u112 (R u80 Z2474 80) 112),Z4112,Z1136⟩⟩,⟨⟨Z159,Z1401,(R Z3042 u57 57),Z159⟩,⟨Z460,(R Z1796 u97 97),Z3553,Z460⟩,⟨Z922,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3881,Z922⟩,⟨Z1190,Z2647,Z1190,Z1190⟩⟩,⟨⟨Z244,Z1445,(R u63 Z3242 63),Z244⟩,⟨Z558,(R u34 Z1906 34),Z3618,Z558⟩,⟨(R u18 Z973 18),(R (R Z2222 u111 111) u123 123),Z3923,(R u18 Z973 18)⟩,⟨Z1215,(R Z2699 u114 114),Z1215,Z1215⟩⟩,⟨⟨Z330,(R u62 Z1516 62),Z3335,Z330⟩,⟨(R u45 (R u29 Z628 29) 45),Z1985,Z3733,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u18 Z1081 18),(R u112 Z2267 112),Z3977,(R u18 Z1081 18)⟩,⟨(R (R Z1259 u17 17) u57 57),(R (R Z2805 u114 114) u126 126),(R (R Z1259 u17 17) u57 57),(R (R Z1259 u17 17) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1361,Z2965,(R u1 Z99 1)⟩,⟨Z406,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3495,Z406⟩,⟨(R u112 (R u80 Z818 80) 112),(R u112 Z2051 112),Z3854,(R u112 (R u80 Z818 80) 112)⟩,⟨(R Z1151 u31 31),Z2594,Z4154,(R Z1151 u31 31)⟩⟩,⟨⟨(R u1 Z200 1),Z1413,Z3117,(R u1 Z200 1)⟩,⟨Z517,(R u98 Z1826 98),Z3572,Z517⟩,⟨Z948,(R u98 Z2148 98),Z3886,Z948⟩,⟨Z1197,Z2667,Z1197,Z1197⟩⟩,⟨⟨(R Z270 u2 2),(R (R (R u29 Z1470 29) u31 31) u61 61),(R u63 (R u62 Z3266 62) 63),(R Z270 u2 2)⟩,⟨(R Z590 u16 16),(R u98 Z1937 98),Z3641,(R Z590 u16 16)⟩,⟨(R u82 Z1000 82),Z2233,Z3938,(R u82 Z1000 82)⟩,⟨Z1222,(R u117 Z2736 117),Z1222,Z1222⟩⟩,⟨⟨Z340,(R (R Z1551 u93 93) u126 126),Z3363,Z340⟩,⟨Z671,(R (R Z2009 u111 111) u119 119),Z3763,Z671⟩,⟨(R u18 Z1094 18),(R (R u45 Z2300 45) u61 61),Z4030,(R u18 Z1094 18)⟩,⟨(R u18 Z1296 18),(R u63 Z2823 63),(R u18 Z1296 18),(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1381,Z3007,(R u65 Z125 65)⟩,⟨(R u1 Z423 1),Z1777,Z3521,(R u1 Z423 1)⟩,⟨(R u112 (R u80 Z823 80) 112),(R u112 Z2055 112),Z3861,(R u112 (R u80 Z823 80) 112)⟩,⟨Z1158,Z2619,(R (R Z4165 u57 57) u121 121),Z1158⟩⟩,⟨⟨Z218,Z1425,(R (R Z3122 u123 123) u128 128),Z218⟩,⟨Z531,(R u98 Z1837 98),Z3591,Z531⟩,⟨Z961,(R u98 Z2160 98),Z3903,Z961⟩,⟨Z1201,Z2679,Z1201,Z1201⟩⟩,⟨⟨Z302,(R u29 Z1502 29),Z3317,Z302⟩,⟨Z618,(R u98 Z1948 98),Z3684,Z618⟩,⟨(R u82 Z1012 82),(R u112 Z2254 112),Z3950,(R u82 Z1012 82)⟩,⟨Z1228,(R (R u117 Z2749 117) u119 119),Z1228,Z1228⟩⟩,⟨⟨Z345,(R (R Z1630 u16 16) u31 31),Z3397,Z345⟩,⟨(R (R Z747 u16 16) u31 31),Z2018,Z3800,(R (R Z747 u16 16) u31 31)⟩,⟨(R u82 Z1113 82),(R u112 Z2370 112),Z4046,(R u82 Z1113 82)⟩,⟨(R u82 Z1316 82),Z2862,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1392 u95 95) u123 123),(R u63 Z3025 63),(R u65 Z129 65)⟩,⟨(R u65 Z449 65),Z1790,Z3540,(R u65 Z449 65)⟩,⟨(R u82 Z907 82),Z2064,Z3874,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1433,(R u63 Z3233 63),(R u65 Z233 65)⟩,⟨Z554,(R u45 Z1867 45),Z3614,Z554⟩,⟨(R Z966 u81 81),Z2205,Z3914,(R Z966 u81 81)⟩,⟨Z1211,Z2690,Z1211,Z1211⟩⟩,⟨⟨Z308,(R u62 (R u29 Z1510 29) 62),Z3325,Z308⟩,⟨(R u45 Z622 45),Z1979,Z3704,(R u45 Z622 45)⟩,⟨(R u117 Z1053 117),Z2259,Z3959,(R u117 Z1053 117)⟩,⟨Z1235,(R u62 Z2773 62),Z1235,Z1235⟩⟩,⟨⟨Z353,(R u80 Z1646 80),Z3462,Z353⟩,⟨(R u80 Z752 80),(R u112 Z2039 112),Z3823,(R u80 Z752 80)⟩,⟨Z1126,(R u63 (R u45 Z2398 45) 63),Z4103,Z1126⟩,⟨(R u82 Z1325 82),Z2884,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
