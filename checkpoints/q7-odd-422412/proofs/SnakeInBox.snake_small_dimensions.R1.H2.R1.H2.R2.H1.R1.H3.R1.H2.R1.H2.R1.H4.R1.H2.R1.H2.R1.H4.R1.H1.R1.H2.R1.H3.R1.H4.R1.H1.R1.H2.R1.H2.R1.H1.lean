import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 827422) (lf 90119) (lf 90119)) (lf 127005875298439) (lf 128657491845258) (lf 68727597867093)) (node (node (lf 43432789794827) (lf 126456051843126) (lf 43432789794827) (lf 43432789794827)) (lf 792729753094504590) (lf 14564368533) (lf 3162391)) (node (node (lf 47832447049751) (lf 14362312790) (lf 47832447049751) (lf 47832447049751)) (lf 3825655859) (lf 68725987057693) (lf 3162439)) (node (lf 121508719730829) (lf 106115489988768) (lf 59930564976683) (lf 3277175))) (node (node (node (lf 2617434119) (lf 548899) (lf 2617434119) (lf 2617434119)) (lf 1044931881915957384) (lf 14832738445) (lf 712759)) (node (node (lf 792721504878035080) (lf 131953878499386) (lf 792721504878035080) (lf 792721504878035080)) (lf 132503030849709) (lf 118761685926086) (lf 3522847)) (node (node (lf 84628054252200188107210772) (lf 16643981408) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023605) (lf 133606435250403) (lf 3342675)) (node (lf 53328528793629) (lf 1876173) (lf 68726792478765) (lf 10200793112))) (node (node (node (lf 13490135177) (lf 16107462768) (lf 13490135177) (lf 13490135177)) (lf 129204361715851) (lf 16174948557) (lf 136905574121688)) (node (node (lf 10134659219) (lf 12885917760) (lf 10134659219) (lf 10134659219)) (lf 32439284424723) (lf 103972048106303450790821912) (lf 3408175)) (node (node (lf 17044376608787) (lf 133056342933606) (lf 17044376608787) (lf 17044376608787)) (lf 846779546229620890) (lf 7047274535) (lf 3539297)) (node (lf 1368227) (lf 5973286983) (lf 1657386792527921200) (lf 131951596797976))) (node (node (node (lf 11476885643) (lf 15369355310) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 981902380739747986) (lf 3227907)) (node (node (lf 99516071190675) (lf 1876046) (lf 99516071190675) (lf 99516071190675)) (lf 4094074931) (lf 1558296054712582170) (lf 3277117)) (node (lf 120407060603027) (lf 103916399665309) (lf 66528037642281) (lf 3309933)) (node (lf 1876149) (lf 14564270217) (lf 7718330419) (lf 128653330300956)))) (node (node (node (node (lf 9518817198302440800262) (lf 16107044894) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 7315497035) (lf 136905641320629)) (node (node (lf 43433863667727) (lf 136351656640566) (lf 43433863667727) (lf 43433863667727)) (lf 96218677297294) (lf 9003002018649834406036) (lf 3424537)) (node (node (lf 100615582834823) (lf 126458467762266) (lf 100615582834823) (lf 100615582834823)) (lf 3691405335) (lf 121510666338508) (lf 3162443)) (node (lf 8117414157133615939724) (lf 680003) (lf 1630362445917274154) (lf 3424633))) (node (node (node (lf 11208302727) (lf 14362001443) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 1504246261309063238) (lf 8121131097)) (node (node (lf 936845490254889096) (lf 12885450816) (lf 936845490254889096) (lf 936845490254889096)) (lf 12953460911) (lf 118211594469526) (lf 3260709)) (node (node (lf 119307280507029) (lf 15704342629) (lf 119307280507029) (lf 119307280507029)) (lf 94300641405253634983526424) (lf 1876069) (lf 3359067)) (node (lf 53328528777241) (lf 56630151028807) (lf 110016382146554406048989228) (lf 100065759117336))) (node (node (node (lf 2885787659) (lf 16644333688) (lf 2885787659) (lf 2885787659)) (lf 1417261) (lf 50033618231379) (lf 1990843)) (node (node (lf 10403111059) (lf 786499) (lf 10403111059) (lf 10403111059)) (lf 102816619602099) (lf 119311441666201) (lf 3211569)) (node (node (lf 32437539397651) (lf 133056611369066) (lf 32437539397651) (lf 32437539397651)) (lf 35738222026781) (lf 128108608643239) (lf 3342691)) (node (lf 368675) (lf 7047094345) (lf 132506990739664) (lf 10469228572))) (node (node (node (lf 1207006484530044938) (lf 133052584837166) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 15906349229) (lf 5973385299) (lf 3350935)) (node (node (lf 99516339658901) (lf 16241279054) (lf 99516339658901) (lf 99516339658901)) (lf 7852204085) (lf 990912328639266970) (lf 3408193)) (node (lf 120409073868947) (lf 864795044787683500) (lf 136905372803303) (lf 3408241)) (node (lf 56628003282983) (lf 58829174317131) (lf 16443662547) (lf 10469998620)))) (node (node (node (node (lf 1204363) (lf 11677319203) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 7315496973) (lf 991335)) (node (node (lf 10805698701) (lf 12482887738) (lf 10805698701) (lf 10805698701)) (lf 35737416622121) (lf 5973401623) (lf 3391773)) (node (node (lf 118209782145159) (lf 136354072559706) (lf 118209782145159) (lf 118209782145159)) (lf 12282380438) (lf 53332287299617) (lf 3359055)) (node (lf 17044242358287) (lf 696387) (lf 130307900137643) (lf 3375485))) (node (node (node (lf 13355835527) (lf 786467) (lf 13355835527) (lf 13355835527)) (lf 90068884478223274941366282) (lf 1712209) (lf 8120901689)) (node (node (lf 1812111379) (lf 12885688384) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 66526963769431) (lf 3211559)) (node (node (lf 119307280490633) (lf 16241279077) (lf 119307280490633) (lf 119307280490633)) (lf 1414163272303001626) (lf 958565) (lf 3539291)) (node (lf 106113677893785) (lf 98531217821732469624815622) (lf 132507057873069) (lf 10201186328))) (node (node (node (lf 2885902347) (lf 102266258800686) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 102158438002440724053245970) (lf 133056612221114)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 102816619585683) (lf 977398781112287384) (lf 3326259)) (node (node (lf 50029859659795) (lf 136355548954736) (lf 50029859659795) (lf 50029859659795)) (lf 68723570860061) (lf 1044962122311188646) (lf 3309929)) (node (lf 434221) (lf 14027399367) (lf 1085497268139327664) (lf 102265050841116))) (node (node (node (lf 112710479093899) (lf 105565330604086) (lf 112710479093899) (lf 112710479093899)) (lf 1360113478899417126) (lf 5973385237) (lf 3383707)) (node (node (lf 1237015) (lf 14362083414) (lf 1237015) (lf 1237015)) (lf 12685058227) (lf 68725987057755) (lf 3522881)) (node (lf 1286173) (lf 35738221944865) (lf 136904835915945) (lf 3506545)) (node (lf 88859811120682653817520134) (lf 58829174300683) (lf 134706483585203) (lf 12214255646)))) (node (node (node (node (lf 1105927) (lf 12482723875) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 14832771277) (lf 942167)) (node (node (lf 14026907785) (lf 12483076154) (lf 14026907785) (lf 14026907785)) (lf 62126769446953) (lf 119311441748167) (lf 3408159)) (node (node (lf 1253401) (lf 15435874400) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 1585320401054597152) (lf 3539279)) (node (lf 1288046537603203086) (lf 1679561) (lf 1941613) (lf 3506557))) (node (node (node (lf 40133852209159) (lf 15436374118) (lf 40133852209159) (lf 40133852209159)) (lf 129204361732267) (lf 62127843434569) (lf 136905641238745)) (node (node (lf 3422773267) (lf 128655746220096) (lf 3422773267) (lf 3422773267)) (lf 16174686377) (lf 53332287332377) (lf 3195179)) (node (node (lf 972861642219094152) (lf 1015909) (lf 972861642219094152) (lf 972861642219094152)) (lf 12685107379) (lf 2007269) (lf 3440993)) (node (lf 319523) (lf 117661167575174) (lf 1080994218402152620) (lf 10201374744))) (node (node (node (lf 13624254603) (lf 117659421818926) (lf 13624254603) (lf 13624254603)) (lf 7315234829) (lf 133605361377491) (lf 1711436585126035516)) (node (node (lf 15944596496403) (lf 14362001486) (lf 15944596496403) (lf 15944596496403)) (lf 8929043885775664726162) (lf 51133398212635) (lf 3391803)) (node (node (lf 50031738707987) (lf 16644014200) (lf 50031738707987) (lf 50031738707987)) (lf 95509714816837451367415836) (lf 66528037642343) (lf 3457387)) (node (lf 1482921) (lf 14564335817) (lf 7852679219) (lf 119857237147676))) (node (node (node (lf 13758734477) (lf 119858981978166) (lf 13758734477) (lf 13758734477)) (lf 97318524510375) (lf 16443416787) (lf 3326217)) (node (node (lf 47830836387863) (lf 128657222615126) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 68725987057749) (lf 3227973)) (node (lf 103914386186389) (lf 1441187618644951072) (lf 8855486620552901755048) (lf 3342709)) (node (lf 127005875314855) (lf 99740291233316286277107722) (lf 2007157) (lf 639006))))) (node (node (node (node (node (lf 155655) (lf 1875998) (lf 155655) (lf 155655)) (lf 6715398561535624495238) (lf 1679437) (lf 68727597867061)) (node (node (lf 25840603750407) (lf 128655075131446) (lf 25840603750407) (lf 25840603750407)) (lf 96768768688294) (lf 16443482325) (lf 3211543)) (node (node (lf 84023517546404981246148614) (lf 14630518874) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3825655847) (lf 68725718556701) (lf 3211591)) (node (lf 6936696433977169445004) (lf 12953452704) (lf 58830516477995) (lf 3309943))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 15906480269) (lf 13798705061769037660214)) (node (node (lf 936836692953890952) (lf 133053390143546) (lf 936836692953890952) (lf 936836692953890952)) (lf 106114751783081) (lf 118761685926038) (lf 3178789)) (node (node (lf 84628054252200188107210760) (lf 1015904) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953443865) (lf 1053968771944571042) (lf 3178841)) (node (lf 35736342749209) (lf 1876181) (lf 68727060930637) (lf 10200834072))) (node (node (node (lf 900812294652502150) (lf 16241279011) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913991695816810658) (lf 16174948553) (lf 16712007896)) (node (node (lf 10403094675) (lf 639043) (lf 10403094675) (lf 10403094675)) (lf 63225878470707) (lf 136903762043093) (lf 3457327)) (node (node (lf 17044376608779) (lf 136354877866086) (lf 17044376608779) (lf 17044376608779)) (lf 1548349) (lf 6913024071) (lf 3162467)) (node (lf 1400995) (lf 7047028807) (lf 1657386792527724592) (lf 133051108442136))) (node (node (node (lf 13624369291) (lf 126455514972206) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 1089988771796639890) (lf 3260675)) (node (node (lf 117108257235091) (lf 15435874382) (lf 117108257235091) (lf 117108257235091)) (lf 7852171315) (lf 1558295504352788506) (lf 3326269)) (node (lf 102814874558603) (lf 103916399599773) (lf 62129453998121) (lf 3342701)) (node (lf 1026919682631073954) (lf 15638012041) (lf 7718199347) (lf 131951865233436)))) (node (node (node (node (lf 1138823) (lf 16241279006) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 6241787981) (lf 136905641074869)) (node (node (lf 11745222795) (lf 12214829110) (lf 11745222795) (lf 11745222795)) (lf 1450033) (lf 1761367) (lf 3522841)) (node (node (lf 118207768879239) (lf 128657491050586) (lf 118207768879239) (lf 118207768879239)) (lf 3691307031) (lf 121510666338460) (lf 3195211)) (node (lf 8117414155484147122316) (lf 811075) (lf 1630361895557480490) (lf 3449251))) (node (node (node (lf 13355786375) (lf 14362632278) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 1504246261309063182) (lf 8121131065)) (node (node (lf 936845490254872712) (lf 12885540928) (lf 936845490254872712) (lf 936845490254872712)) (lf 132504104607919) (lf 1777753) (lf 3309861)) (node (node (lf 119307817394327) (lf 15705350250) (lf 119307817394327) (lf 119307817394327)) (lf 1531963) (lf 827491) (lf 3391835)) (node (lf 53330676293661) (lf 43435608825863) (lf 110016824868412175078228012) (lf 102264782405656))) (node (node (node (lf 1812062219) (lf 1015843) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 63228026200147) (lf 1925339)) (node (node (lf 12013723795) (lf 1876035) (lf 12013723795) (lf 12013723795)) (lf 100617462112403) (lf 136903762043033) (lf 3162419)) (node (node (lf 50029725442067) (lf 136355146301546) (lf 50029725442067) (lf 50029725442067)) (lf 68723839311931) (lf 128108608413863) (lf 3359079)) (node (lf 434211) (lf 7047159881) (lf 132506990739632) (lf 10940022812))) (node (node (node (lf 10537246859) (lf 136351119769646) (lf 10537246859) (lf 10537246859)) (lf 15906218125) (lf 7852433491) (lf 3482023)) (node (node (lf 117108525703317) (lf 16643981390) (lf 117108525703317) (lf 117108525703317)) (lf 4094074901) (lf 1810525) (lf 3440961)) (node (lf 981886983818403986) (lf 851282596235411612) (lf 132506789404873) (lf 3441009)) (node (lf 30239724199943) (lf 58829979623499) (lf 16443662515) (lf 286750)))) (node (node (node (node (lf 1335435) (lf 11678277678) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 14027432139) (lf 991319)) (node (node (lf 11879440525) (lf 117660227125306) (lf 11879440525) (lf 11879440525)) (lf 62125695688745) (lf 5839151175) (lf 3490077)) (node (node (lf 819738705199775878) (lf 14630748250) (lf 819738705199775878) (lf 819738705199775878)) (lf 12282282134) (lf 1585320401323098192) (lf 3408207)) (node (lf 1288047087694594070) (lf 630857) (lf 15772442827) (lf 3391869))) (node (node (node (lf 11208417415) (lf 1335392) (lf 11208417415) (lf 11208417415)) (lf 90068884532266470469812234) (lf 53331750412365) (lf 66528306077785)) (node (node (lf 1812127763) (lf 12885729344) (lf 1812127763) (lf 1812127763)) (lf 16174686381) (lf 53332287348761) (lf 3309863)) (node (node (lf 720660063086346376) (lf 16242221170) (lf 720660063086346376) (lf 720660063086346376)) (lf 1414163272302936090) (lf 1876195) (lf 3318163)) (node (lf 12953329821) (lf 127008023060679) (lf 130307900154029) (lf 117657945423896))) (node (node (node (lf 5033385995) (lf 105564793733166) (lf 5033385995) (lf 5033385995)) (lf 3288702989) (lf 120410953392339) (lf 1711436585663037532)) (node (node (lf 14161436819) (lf 16241279043) (lf 14161436819) (lf 14161436819)) (lf 133603213631667) (lf 1117012018828214424) (lf 3473717)) (node (node (lf 32437673615371) (lf 16107143280) (lf 32437673615371) (lf 32437673615371)) (lf 68723839311925) (lf 127558852591782) (lf 3342697)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 1990771) (lf 105563585773596))) (node (node (node (lf 112711552835723) (lf 12214362166) (lf 112711552835723) (lf 112711552835723)) (lf 1360113478899417102) (lf 7852433429) (lf 3424519)) (node (node (lf 17044108140563) (lf 14362124374) (lf 17044108140563) (lf 17044108140563)) (lf 12148170901) (lf 53332555816989) (lf 3547567)) (node (lf 51131384569883) (lf 1441187618913452080) (lf 136905372803273) (lf 3539313)) (node (lf 100617059377319) (lf 58829979607051) (lf 16309313715) (lf 12482723870)))) (node (node (node (node (lf 1543626759) (lf 12483584058) (lf 1543626759) (lf 1543626759)) (lf 11879653513) (lf 15906513101) (lf 942135)) (node (node (lf 14027202701) (lf 15369453626) (lf 14027202701) (lf 14027202701)) (lf 11216124826914795126824) (lf 119311441748119) (lf 3440927)) (node (node (lf 48932092846103) (lf 15704342624) (lf 48932092846103) (lf 48932092846103)) (lf 35737953558553) (lf 12986944727638820388896) (lf 3162451)) (node (lf 1318945) (lf 1745097) (lf 68727060930667) (lf 3539325))) (node (node (node (lf 1188989886728839174) (lf 15704342563) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 102815948431499) (lf 62128917192783) (lf 136905574121688)) (node (node (lf 5570256915) (lf 131954281152576) (lf 5570256915) (lf 5570256915)) (lf 16174817457) (lf 66526963769417) (lf 3244331)) (node (node (lf 972865490711134344) (lf 1876092) (lf 972865490711134344) (lf 972865490711134344)) (lf 12685107371) (lf 1892455) (lf 3473761)) (node (lf 352291) (lf 126457260597382) (lf 1067481769849749676) (lf 15369175064))) (node (node (node (lf 10403045515) (lf 119858445107246) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 120410953375891) (lf 3162371)) (node (node (lf 29138736029715) (lf 14630469710) (lf 29138736029715) (lf 29138736029715)) (lf 8929061900174174208146) (lf 50033349713947) (lf 3473723)) (node (lf 50031738707979) (lf 106115557187765) (lf 62129454243913) (lf 3506539)) (node (lf 1876137) (lf 15638077641) (lf 64329148555315) (lf 10469769244))) (node (node (node (lf 112711552966797) (lf 12214599734) (lf 112711552966797) (lf 112711552966797)) (lf 97318524510351) (lf 14295916693) (lf 3244301)) (node (node (lf 30238650327059) (lf 131955757547606) (lf 30238650327059) (lf 30238650327059)) (lf 16443154581) (lf 53332555767837) (lf 3260741)) (node (lf 103914654638221) (lf 106115489988768) (lf 9150634525732254580904) (lf 3162487)) (node (lf 100617059360903) (lf 129207314784459) (lf 68727597867123) (lf 14362001438))))) (node (node (node (node (node (lf 286727) (lf 15435874334) (lf 286727) (lf 286727)) (lf 8486285992611741450374) (lf 5436448843) (lf 112434528969722038816768052)) (node (node (lf 43432789794823) (lf 131953610063926) (lf 43432789794823) (lf 43432789794823)) (lf 96768768688270) (lf 14832803989) (lf 3277079)) (node (node (lf 100615582834835) (lf 14630559834) (lf 100615582834835) (lf 100615582834835)) (lf 3825655831) (lf 121510733455517) (lf 3342663)) (node (lf 8117288054694580748428) (lf 581699) (lf 1630362445917470794) (lf 3342711))) (node (node (node (lf 79187223900077411688054791) (lf 639011) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 58827026571307) (lf 8707854109071898132620) (lf 2039929)) (node (node (lf 936845489046913160) (lf 136351925076026) (lf 936845489046913160) (lf 936845489046913160)) (lf 11879702697) (lf 972895731106496662) (lf 3195173)) (node (node (lf 84628054252200188107194376) (lf 15435874405) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524816023593) (lf 1089997568963535010) (lf 3211609)) (node (lf 53328528793625) (lf 125358554317000) (lf 68727060930605) (lf 10939990040))) (node (node (node (lf 1138699) (lf 16241680498) (lf 1138699) (lf 1138699)) (lf 8633859947400709554314) (lf 131955422757064) (lf 1990891)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 63225878437907) (lf 119311441764505) (lf 3506479)) (node (node (lf 32437673631771) (lf 15436054630) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026805) (lf 6912794663) (lf 3195235)) (node (lf 1466531) (lf 4899528713) (lf 1657386792259289136) (lf 136349643374616))) (node (node (node (lf 13624500363) (lf 128654538260526) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 1089990970819895442) (lf 3293443)) (node (node (lf 99516339626131) (lf 15704342606) (lf 99516339626131) (lf 99516339626131)) (lf 4094107701) (lf 14832853203) (lf 3350935)) (node (lf 120407060603019) (lf 106115557138589) (lf 108807456308923179341512744) (lf 3285391)) (node (lf 1368103) (lf 1663051) (lf 13651113095330339110962) (lf 133051376877596)))) (node (node (node (node (lf 1204359) (lf 16643981342) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 5436448781) (lf 1103514964915290292)) (node (node (lf 11745222791) (lf 105565599039546) (lf 11745222791) (lf 11745222791)) (lf 35737416622125) (lf 5973401683) (lf 3244315)) (node (node (lf 118209782161559) (lf 131956025983066) (lf 118209782161559) (lf 118209782161559)) (lf 100617327796375) (lf 121510666272924) (lf 3244363)) (node (lf 8117414157133615890572) (lf 598083) (lf 15906726115) (lf 3187075))) (node (node (node (lf 10134610055) (lf 14630469667) (lf 10134610055) (lf 10134610055)) (lf 58827831861259) (lf 1504246261309030414) (lf 8121032793)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 16174686383) (lf 53332287348821) (lf 3326245)) (node (node (lf 119307280507017) (lf 16107044965) (lf 119307280507017) (lf 119307280507017)) (lf 33539064422427) (lf 860261) (lf 3473755)) (node (lf 53330676293657) (lf 56630687948871) (lf 110016824881924623227781164) (lf 105563317338136))) (node (node (node (lf 2885804043) (lf 1335420) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 63228026216531) (lf 1925307)) (node (node (lf 14161207443) (lf 15435874371) (lf 14161207443) (lf 14161207443)) (lf 133602945179827) (lf 136903762026649) (lf 3277107)) (node (node (lf 50031738724379) (lf 15704490090) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860085) (lf 127558852821190) (lf 3178857)) (node (lf 368681) (lf 5973286921) (lf 132506990543024) (lf 95667980976156))) (node (node (node (lf 13758472331) (lf 11677958190) (lf 13758472331) (lf 13758472331)) (lf 8707709976289488486540) (lf 6241853525) (lf 3514795)) (node (node (lf 954862087250813074) (lf 1015886) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852236853) (lf 53332555817045) (lf 3473729)) (node (lf 981886983818403978) (lf 1581121) (lf 132506789404841) (lf 3457393)) (node (lf 56628003266567) (lf 58829979639883) (lf 134706483716307) (lf 1335326)))) (node (node (node (node (lf 1335443) (lf 12214255651) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 15906480331) (lf 991287)) (node (node (lf 14027071631) (lf 119859250413626) (lf 14027071631) (lf 14027071631)) (lf 62126769446959) (lf 5839151127) (lf 3522845)) (node (node (lf 963853893275631750) (lf 827488) (lf 963853893275631750) (lf 963853893275631750)) (lf 100617260679318) (lf 1585320401323098144) (lf 3457359)) (node (lf 1288047087694594062) (lf 696393) (lf 15772442795) (lf 3416479))) (node (node (node (lf 13355901063) (lf 1335397) (lf 13355901063) (lf 13355901063)) (lf 102816082665643) (lf 62127843434573) (lf 66527500640313)) (node (node (lf 3422740499) (lf 15369502784) (lf 3422740499) (lf 3422740499)) (lf 12953460905) (lf 66526426882073) (lf 3326247)) (node (node (lf 7969714099905612644488) (lf 16643981413) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414162721943142426) (lf 1908965) (lf 3375457)) (node (lf 12953329817) (lf 118210990497927) (lf 132507057627309) (lf 119856968712216))) (node (node (node (lf 10403029131) (lf 11677491246) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 133605092925651) (lf 1711436585663037500)) (node (node (lf 7748434236364146507923) (lf 16643981379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945163411) (lf 1794139) (lf 3211577)) (node (node (lf 50029859659787) (lf 136355683172466) (lf 50029859659787) (lf 50029859659787)) (lf 68723839311917) (lf 127008761233574) (lf 3359083)) (node (lf 1482915) (lf 15638012103) (lf 7852679267) (lf 10469621788))) (node (node (node (lf 11611119757) (lf 12214452278) (lf 11611119757) (lf 11611119757)) (lf 1360113478899384334) (lf 14564368595) (lf 3178761)) (node (node (lf 17044108140551) (lf 15369683030) (lf 17044108140551) (lf 17044108140551)) (lf 16443154611) (lf 68725718605909) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 1441187618913452064) (lf 136905372803241) (lf 3359091)) (node (lf 127005338443943) (lf 99739700883462732043010058) (lf 16309182643) (lf 12885426206)))) (node (node (node (node (lf 2617368583) (lf 12885426211) (lf 2617368583) (lf 2617368583)) (lf 15637815465) (lf 14027432077) (lf 843863)) (node (node (lf 14027202697) (lf 126456320278586) (lf 14027202697) (lf 14027202697)) (lf 106114751783085) (lf 119311441649815) (lf 3473695)) (node (node (lf 84626873552489231146975240) (lf 16107044960) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524816023607) (lf 1859683) (lf 3277139)) (node (lf 18144022470681) (lf 1876169) (lf 62129722712141) (lf 3383707))) (node (node (node (lf 10268778631) (lf 15704809578) (lf 10268778631) (lf 10268778631)) (lf 102816082649227) (lf 62128917192781) (lf 16712106216)) (node (node (lf 5570453523) (lf 133053792796736) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 53332287234073) (lf 3309867)) (node (node (lf 972865490711117960) (lf 128658296356966) (lf 972865490711117960) (lf 972865490711117960)) (lf 12550824107) (lf 7047274595) (lf 3490145)) (node (lf 417827) (lf 1646665) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 11476787339) (lf 11677728814) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 133605092909203) (lf 3187075)) (node (node (lf 10182981059645553156114) (lf 786510) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 1558296054712647754) (lf 3506491)) (node (lf 85232590957988797898440714) (lf 106115557187757) (lf 62129454243881) (lf 3539307)) (node (lf 1482925) (lf 14027399305) (lf 64329148424243) (lf 15369207836))) (node (node (node (lf 1171471) (lf 12214640694) (lf 1171471) (lf 1171471)) (lf 97318524477583) (lf 14832836821) (lf 3424531)) (node (node (lf 30238650327047) (lf 133055269191766) (lf 30238650327047) (lf 30238650327047)) (lf 1098981675319574676) (lf 68725987057741) (lf 3293509)) (node (lf 103914386137229) (lf 12953551024) (lf 9150666052578913616040) (lf 3211639)) (node (lf 127005875364007) (lf 120410282221707) (lf 68727329415253) (lf 14630469662))))) (node (node (node (node (node (lf 548871) (lf 15704342558) (lf 548871) (lf 548871)) (lf 8486322021408760414342) (lf 6241755211) (lf 136905641320661)) (node (node (lf 43433863536647) (lf 133053121708086) (lf 43433863536647) (lf 43433863536647)) (lf 96768768655502) (lf 16443416725) (lf 3293463)) (node (node (lf 118207768879251) (lf 15369715802) (lf 118207768879251) (lf 118207768879251)) (lf 3691405351) (lf 121510733389981) (lf 3424585)) (node (lf 8117414157133615939732) (lf 614467) (lf 1630362445917470762) (lf 3375481))) (node (node (node (lf 9597689991) (lf 1335374) (lf 9597689991) (lf 9597689991)) (lf 58827831877675) (lf 44535523139599) (lf 8121131113)) (node (node (lf 936845490254889100) (lf 12483264570) (lf 936845490254889100) (lf 936845490254889100)) (lf 132503030849705) (lf 118761685827734) (lf 3227941)) (node (node (lf 84122774184073) (lf 15436914790) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023577) (lf 1089999767986790562) (lf 3277145)) (node (lf 53330676293663) (lf 1630279) (lf 68726792233005) (lf 95667712540696))) (node (node (node (lf 1006739467) (lf 16643981347) (lf 1006739467) (lf 1006739467)) (lf 8633913990596238000266) (lf 1728595) (lf 1990875)) (node (node (lf 14161191059) (lf 14630469699) (lf 14161191059) (lf 14161191059)) (lf 92487031301390908245950482) (lf 136903762043081) (lf 3522863)) (node (node (lf 50029859676187) (lf 131957099724906) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026797) (lf 13208337187768711561254) (lf 3309923)) (node (lf 1859747) (lf 5973352521) (lf 132507057856689) (lf 10201563160))) (node (node (node (lf 7453250302387237781643) (lf 131953073193006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992653) (lf 1744981) (lf 3326211)) (node (node (lf 117110136283283) (lf 16107044942) (lf 117110136283283) (lf 117110136283283)) (lf 3825639445) (lf 14698569931) (lf 3375425)) (node (lf 120409073885339) (lf 106115557073053) (lf 108807751456828358694338600) (lf 3375473)) (node (lf 30239724216359) (lf 50033081294923) (lf 16443662563) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 1015838) (lf 1335431) (lf 1335431)) (lf 3825606697) (lf 7315628109) (lf 991347)) (node (node (lf 95667109314694) (lf 12482797626) (lf 95667109314694) (lf 95667109314694)) (lf 62125695688749) (lf 5973401671) (lf 3293467)) (node (node (lf 118209782145171) (lf 133055537627226) (lf 118209782145171) (lf 118209782145171)) (lf 12282380454) (lf 53332555735073) (lf 3342667)) (node (lf 18144022454287) (lf 630851) (lf 15906726059) (lf 3219847))) (node (node (node (lf 11208351879) (lf 14631067738) (lf 11208351879) (lf 11208351879)) (lf 90067113590792198824411146) (lf 1504245711217672206) (lf 8121032761)) (node (node (lf 1543675923) (lf 119859653066816) (lf 1543675923) (lf 1543675923)) (lf 12953460909) (lf 53332287348809) (lf 3162407)) (node (node (lf 119307817394325) (lf 16108003440) (lf 119307817394325) (lf 119307817394325)) (lf 1414163272303001642) (lf 893029) (lf 3490139)) (node (lf 10805813401) (lf 56630151012359) (lf 132507057873101) (lf 10201096216))) (node (node (node (lf 5033287691) (lf 100067235512366) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 63228026183699) (lf 1794235)) (node (node (lf 12013756563) (lf 15704342595) (lf 12013756563) (lf 12013756563)) (lf 102816485367955) (lf 136903761928345) (lf 3309875)) (node (node (lf 32437673615379) (lf 133057014022256) (lf 32437673615379) (lf 32437673615379)) (lf 68723570860077) (lf 127558852821158) (lf 3211625)) (node (lf 434217) (lf 99135754527527676485877768) (lf 132506722107568) (lf 100066027552796))) (node (node (node (lf 95118293049483) (lf 102266795671606) (lf 95118293049483) (lf 95118293049483)) (lf 1433647) (lf 7852466261) (lf 3547567)) (node (node (lf 954862087519248530) (lf 119861129461846) (lf 954862087519248530) (lf 954862087519248530)) (lf 93091568025198314593337364) (lf 53332555817037) (lf 3506497)) (node (lf 981886983751221386) (lf 35738222010417) (lf 136904835915977) (lf 3482023)) (node (lf 88858040197222780681601030) (lf 50033081278475) (lf 134706483716275) (lf 11677319198)))) (node (node (node (node (lf 89070240874630) (lf 12215148598) (lf 89070240874630) (lf 89070240874630)) (lf 11342766217) (lf 13758980237) (lf 942183)) (node (node (lf 14027202703) (lf 12483035194) (lf 14027202703) (lf 14027202703)) (lf 62126769446957) (lf 5839052823) (lf 3359007)) (node (node (lf 963870385950048390) (lf 1876064) (lf 963870385950048390) (lf 963870385950048390)) (lf 35737953558581) (lf 1585320401323032608) (lf 3490127)) (node (lf 1288047087694561294) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 3473789))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 96218878664843) (lf 53331750412361) (lf 13872496542763149099064)) (node (node (lf 5570224147) (lf 126456722931776) (lf 5570224147) (lf 5570224147)) (lf 132504104607913) (lf 66526963769429) (lf 3162411)) (node (node (lf 972865490711134356) (lf 16644874360) (lf 972865490711134356) (lf 972865490711134356)) (lf 103916399648939) (lf 1941733) (lf 3408225)) (node (lf 105563922071704) (lf 127008023044231) (lf 1080994218402152652) (lf 10201333784))) (node (node (node (lf 11476770955) (lf 11677581358) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 118211795902611) (lf 1711436585662906428)) (node (node (lf 1220629) (lf 1015875) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 51133398278171) (lf 3359035)) (node (node (lf 50031738740763) (lf 16241361010) (lf 50031738740763) (lf 50031738740763)) (lf 68723839311901) (lf 1908841) (lf 3391851)) (node (lf 1417385) (lf 13490512009) (lf 7852679251) (lf 117658213859356))) (node (node (node (lf 13758603405) (lf 117659958689846) (lf 13758603405) (lf 13758603405)) (lf 1360112928808026126) (lf 14832804051) (lf 3293449)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 68725718605853) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 1441187618913386528) (lf 136904835670185) (lf 3309941)) (node (lf 100616656707719) (lf 99740291179273090748661770) (lf 1099011914909499570) (lf 548894)))) (node (node (node (node (lf 4764852231) (lf 12886237248) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 15906611405) (lf 843831)) (node (node (lf 14027202721) (lf 128655343566906) (lf 14027202721) (lf 14027202721)) (lf 11879702701) (lf 118211661586583) (lf 3490079)) (node (node (lf 84628054144109948558278664) (lf 16241279072) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35737953542169) (lf 106994141352965631956762658) (lf 3293523)) (node (lf 35736342749213) (lf 1745101) (lf 68726792478797) (lf 85772107743256))) (node (node (node (lf 11342651529) (lf 16107044899) (lf 11342651529) (lf 11342651529)) (lf 129205167055019) (lf 62128917192777) (lf 16712106200)) (node (node (lf 82814444134824463330082835) (lf 136352327729216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32439284441139) (lf 66526963769369) (lf 3359023)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 12550758555) (lf 7047274567) (lf 3514795)) (node (lf 811043) (lf 5436416071) (lf 1657386792527921232) (lf 128653061865496))) (node (node (node (lf 13624270987) (lf 11677769774) (lf 13624270987) (lf 13624270987)) (lf 11611234445) (lf 1089990970954121427) (lf 3195139)) (node (node (lf 86321931657363) (lf 827470) (lf 86321931657363) (lf 86321931657363)) (lf 3825639475) (lf 1558296054712647706) (lf 3522875)) (node (lf 102814874558611) (lf 106115557187741) (lf 66528037642313) (lf 3244397)) (node (lf 1876141) (lf 15638143177) (lf 7718330451) (lf 126454307012636))) (node (node (node (lf 25840603750411) (lf 15369420854) (lf 25840603750411) (lf 25840603750411)) (lf 96218744414351) (lf 16443449557) (lf 3277077)) (node (node (lf 47830836371463) (lf 136353804124246) (lf 47830836371463) (lf 47830836371463)) (lf 1499191) (lf 53332555702301) (lf 3342661)) (node (lf 121508719730837) (lf 12953551008) (lf 1925227) (lf 3252619)) (node (lf 127005338427527) (lf 128656552321162) (lf 68727329415221) (lf 786462))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10a24adc52f0b55 0xf641d2495d8876 0x1d2e3ce874a92bf 0x1b9c4b0c79d0d2d) (w 0x1ef24b2c19312c7 0x1e743734967897e 0x247425f87c092d3 0x55c0c9496b92a2)) (q (w 0x203445281a712db 0x19bc378496f9222 0x250c4b389188de3 0xde433686ee92cf) (w 0x1e2c3c449718d3e 0x25ce0ab88968f13 0x1afa4bac4c90749 0x69c28c49778f3a))) (q (q (w 0x25ee4b0873492f3 0x1e7436b497d832e 0x1afa4bfc7350daf 0x8642be498192d2) (w 0x26163ce87669307 0x1d7a4c3c66f0d41 0xe5c2d586f90efe 0x1d7e11f82888b57)) (q (w 0xde24c4c9770ecd 0x1dbc34e498b852a 0xd243f1498d8d86 0xdd41a487d8931f) (w 0x264e07883109323 0x23da4cac10b094d 0x23fa4cbc6110c26 0x265e4cb89430c3a)))) (q (q (q (w 0x69c4ccc1570329 0x21ac30988589337 0x184c3108888933b 0x23fc30a8876933f) (w 0x185444049a1933e 0x187c4a149a38c22 0x9ca4d1c9a31112 0x18d42e249a58452)) (q (w 0x1cd43b383790a32 0x148448446358dce 0x269e3078611121e 0xb1c351878d0d95) (w 0x152c2bd46cb83a6 0xd2c1b949a987aa 0x180c1a686549357 0x173c20d85ca935b))) (q (q (w 0x26c60148042935f 0x26ce01b83b30409 0x65a4dac3d10775 0x1b9a4dbc1a501ee) (w 0xdd419789b98dae 0x153a4ddc1a70696 0x132c32149bd83fa 0xddc4b18196937f)) (q (w 0x1e4c3ca87369383 0x271641580169387 0x1cf24e3c6710f21 0x272e37789c98e7e) (w 0x1dbc38a49cd8a2e 0x273e15b83828e2b 0x1b1438bc73f0e2d 0x1a5a4e9c42d13a3))))) (q (q (q (q (w 0x25ec28b49c7938e 0x1e4c3ca86e893ab 0x5840b2801693af 0x276e3ce872893b3) (w 0x19b436e49dd8e6a 0x27863ca86d893bf 0x277c39749e38d32 0x206c4ec889493bf)) (q (w 0x20be417801693b3 0x27640b3815f02c6 0x27664ed879082cf 0x5a4f2c84d002d) (w 0x20cc00b481f903e 0x206e40d80169067 0xdfc1c1826306d5 0xe5c33486fe93cf))) (q (q (w 0x13144ba49e98d5a 0x1b0e33586c292eb 0x9d24f5c6ed04ea 0x5aa35fc6710d7e) (w 0x25620b5c16d0022 0x1a5a0b6c9010c26 0x19bc3b94697930a 0x185443a49ed8b8a)) (q (w 0x188443849ef91d6 0x205c00b49f1915a 0x27ce33786c6902f 0xe024fac2370509) (w 0x188444549f7853a 0x27ee0fe831493f3 0x1a7a3c9c7950f25 0x132c31f49fd8cda)))) (q (q (q (w 0x1b543c786a493ff 0x184c4904a0183a6 0xa740f14a0391e2 0x9d433686c4940b) (w 0x20ac0f1466d8d3e 0x1bd41cb469f91ea 0x24ec42681e29057 0x224c30988a4909b)) (q (w 0x1fec309880c940f 0x282e30a880c9413 0x19a43564a0d8fe2 0xb9c37f866983a6) (w 0xa8c50242e7872e 0x28164e583768d5b 0xc52507c45b0945 0x22f2508c1c1038a))) (q (q (w 0x22fa509c8bf0c1e 0x248250ac8710c2a 0x22f250bc87b0c2a 0xdf250cc8ad0c32) (w 0x27ac1bb4a1b8556 0x287e3ce8710943b 0x288e2168a218e6a 0x254a512c7950e55)) (q (w 0x1a72513c9450ad2 0x28ae2168a298e2a 0x28b647d856911ed 0xc3a517c2b10701) (w 0x3ba518c1c1038a 0x5fe17b848502fe 0xc3a17bca2b032d 0x3040bf448585e2)))))) (q (q (q (q (q (w 0x7f424286ac82ff 0x7f42a946ad9462 0x28c60fe82889457 0x28ce1a583490fd1) (w 0x28d63f283491145 0xca24b8c971032d 0x28de49a8a019402 0x5a409c813002d)) (q (w 0x209c00b4a119422 0x3be17980ee904f 0x28e63ed81471205 0x28ee13a898d032d) (w 0x131451ec4570945 0x8160e08204947f 0x17342e583db0af5 0xbd42f582da9483))) (q (q (w 0x7cc15182869487 0x187430b88fc948b 0x20140a287de948f 0x14e431e4a49913a) (w 0xf7c2e74a4b8a6a 0x19ac3b64a4d87b2 0x248c27b8902949f 0x1e743aa4a518fb6)) (q (w 0x2956114833294a7 0x1e743ba4a5786a2 0x1e764eb83748eeb 0x196a52cc5370b75) (w 0x243518a5b8f1a 0x8941158a5d83a6 0x297e1148276844b 0x2986139898106ed)))) (q (q (q (w 0x196e32e865b0011 0x1da232ec7550b11 0x19c432e47558f26 0x298e12d82468cbb) (w 0x1b64532c7950d81 0x299e1b5837c8db3 0x29a60eb81d9056e 0x29ae452822910d5)) (q (w 0xc76427831d10a5 0x1492337c66f0dbd 0x1e42292c1c70a66 0x166432a46df8dae) (w 0x1c464c2871094db 0x19ae3b6866b0dd9 0x1b6c3b6c76f0eb1 0x9741318284930b))) (q (q (w 0x29c6161833094df 0xcca539c2290b11 0x1d5a4c2c589130a 0x15ac2e44a758f2a) (w 0x26264c4827294ef 0x1c6a3abca650ead 0x1c2238dc6f50f1a 0xfd437a87098f1a)) (q (w 0x166c32c43f5872e 0x29e62cd85c294cb 0x12a253dc3510fa5 0xe9253ec033006e) (w 0xaf418a4a7f88fa 0x2a0e114888c9503 0x2a162ab85f90c75 0x5a363c9ed0d8d))))) (q (q (q (q (w 0x1e4432c47a58f4a 0x296c37a46718ce2 0x29724f6c3970012 0xc5252dc2bf0582) (w 0x27a40e94a8785a6 0x2a26131837e93d3 0xee2291c5330a45 0x281428a4a8b87a6)) (q (w 0x142c1cf850c940b 0x143639f87708a17 0x2652546c4590945 0xf4c251499592ea) (w 0x10840524a8f8952 0xaa41424a918832 0x2a564bd85149527 0x3e40c94a978326))) (q (q (w 0x2a6e3ca86989533 0x2a761f383ef13d9 0x16ea54fc9e30665 0x19c439445bb883e) (w 0x1274244467189ba 0x28842894aa1893e 0x1612551c43b0856 0xf5c0214aa58b36)) (q (w 0x15a42e74aa78056 0x2aae0d8837e9553 0x25b4395ca9b0e55 0x138254dc15709c2) (w 0x16ea556c3ed028e 0x2abe2e785c904ca 0x13743ac876f0e59 0x16d41d247598b16)))) (q (q (q (w 0x11923b7ca4d0b96 0x1462558c64b0c8a 0x2ad60ca8ab392f6 0x10a55bc1450325) (w 0x9e05580a7004e 0x145255cc4f109c1 0x2af626f8abb93ba 0x16fa286c50d0e79)) (q (w 0x10a239ec55b087e 0x2b0628c8abf9442 0x64a561c2bb10a5 0x10ec2df4ac59566) (w 0x2b260d287ee958f 0x2b2e0fc856d0a9d 0x1452566c4370a31 0xad41c14acf897e))) (q (q (w 0x2b4e21d886695a3 0x216256ac4f110d9 0x8541024ad78c3a 0x2b5e56b886295b3) (w 0x2aaa252c3bb0949 0x1bfc1cb4adb86be 0x2b7601e81328dff 0x196256fc10d0f4d)) (q (w 0x6b41ba8ae193ae 0xeec2504ae38696 0x25ee4bd819295cb 0x128a573c1b50705) (w 0xcc2574c4a1006a 0x14342894aeb86a2 0x1c442df4aed8b7e 0x2b965748ae495df))))))) (q (q (q (q (q (q (w 0xdc578c0350625 0x170a57ac3bb15e7 0xcc1024af78876 0x145a57cc30f0622) (w 0x1e3437a4afb93ba 0xc4237ac3970e86 0x15c43214743819a 0x15c40fc854e95fb)) (q (w 0x1be637c839695ff 0x2c062df87550ca5 0xee2581c62d0c52 0x2c162a6854f006e) (w 0x260e2a689830aa9 0x1fba583c5690c75 0x1cd428b4b0982ae 0x2c360ab83349617))) (q (q (w 0x1382587c2190af1 0x4342694b1182ae 0xe5a589c4a10952 0x1a840cb46fd8dfa) (w 0xe5a350c6f301e2 0x288c28c471b8e36 0x2c562618ae49447 0x1cba561c1a71585)) (q (w 0x25a4394472f8e7e 0x3ac244472986ea 0xc741938ade8913 0x1b7c32b431d90a6) (w 0x2b7e2b485c892d3 0x26c258bc3a70859 0x31407749b1842e 0x148e0e3852281df)))) (q (q (q (w 0x80a16dc1c505b5 0x14e430642038382 0x149e0e385268c1b 0x90a16cc1c505b1) (w 0x70c12342438386 0x9160e18244848f 0x26a2103c1c1040d 0x71416b49a98a6a)) (q (w 0x15e629a857885af 0x16da2bec5350af9 0x14dc2dc45b78a6e 0x15ee29a857a8b73) (w 0x298a521c1c51485 0x6ec1184a638386 0x26ce0e089b28463 0xec22b2c52d0ac9))) (q (q (w 0xe1c1fc43b1870a 0xfde1c383f687f3 0x159a119c1bb0465 0x14c430245678a5a) (w 0xb1e0de82c68c0b 0x16b20f7c1b903dd 0x14bc2d445ad8a5e 0x11461c484508b53)) (q (w 0x7c2117c1bb045d 0x6fc28f41f18372 0x147e0838a3e837f 0x28da365c1bd0d95) (w 0x6ec1124a37908e 0x28fe1c38a9c844b 0x22332c6650011 0x197c00446678cce))))) (q (q (q (q (w 0x198633080088cbf 0x92004c6630011 0x19f405f40258ce6 0x198e35181d2817f) (w 0x74a339c6a503a5 0x1aa40e9467d8d4e 0x74e35581d28d47 0xe5a177c6d305dd)) (q (w 0x1bec1cb46a58dee 0xf3e38383ce872f 0x188a353c7810c45 0x1e0c31146a98efa) (w 0x1b4e3c286228d57 0x1a42311c77b0c45 0x1e2c34446918f2a 0x963c580248d13))) (q (q (w 0xf3a05fc78b017d 0x1cfc34943cf8f16 0x1a2e379868a8d27 0x1c0234ac6f30d29) (w 0x1e3434046f38f1a 0x1abe3c686ae8d03 0x188a35bc78d0d6d 0x1e3c3a246238f1a)) (q (w 0x1ae63c786b88def 0x197a37dc78f0e15 0x1e3c339465f8f1e 0x1a963c786a48ce7) (w 0x19f2330c77f0cc1 0x1dfc37c467d8efe 0x263b280088df3 0xe5a351c7650d45)))) (q (q (q (w 0x1ccc33b43978eca 0x1a1e39986868cef 0x1c7a347c7330d1d 0x1ccc33247018e66) (w 0x1bf639986fc8ccb 0x1ad233cc6e50cf1 0x1b9436846b58dca 0x1b8e37286e28da3)) (q (w 0x5a333c6e50ccd 0x75400b41c18382 0x71e0e3801683ab 0x5a0e1c1c3002d) (w 0x208c00b41c5838a 0x1c1e41a80168dcb 0x5a385c7ed002d 0x211400b471f9072))) (q (q (w 0x1cfe42080168e67 0x5a3a2c7cb002d 0x20f400b47659092 0x3e00781e2802f) (w 0x78a009c01303c5 0xe2c0df4015802a 0x14cc29341bf8a56 0x149e10c89a883c7)) (q (w 0xcc23bdca250e25 0x534575477d93c2 0x1e0636f86548eff 0x7123c1c0290409) (w 0xdd23c2c013001e 0x107c2e6478b8692 0x1e3e19685888f1b 0x6523cac66b0b85)))))) (q (q (q (q (q (w 0x79418947cb8e56 0x1df63be86988fdb 0x10bc411ca290329 0x173c1328a58906b) (w 0xd5433448398b92 0x19644ec84e0907b 0x21061a884f7029a 0xdda422c607160d)) (q (w 0x2ab2424c34b0cd6 0x293c2e149a989ee 0x2bae5708376953b 0x1d2258cc0cd08c1) (w 0xdda58dc1bf0cce 0x1d5432a47958f2a 0x2c7e09f8188963b 0x4c00a800f1025))) (q (q (w 0x2c8e2b48aae9643 0x2baa592c2bd0621 0x17242e785990516 0x8541874aeb8ad2) (w 0x2ca61db84a8964f 0xa2c595c3430701 0x28fe2278a3e965b 0x19c2597c6f106e9)) (q (w 0x137a338c59b07da 0x16642e64b318e56 0x10ba599c28b0cb2 0x177426f4b358e2a) (w 0x10a23bfc6570efe 0x1fba59bc5bf0e22 0x3c42534b398326 0x2cf601781c09677)))) (q (q (q (w 0x1d424c9c2bd1325 0x1bf43b04b3f8dfa 0x1e4c32a45a98b52 0x2d062cd85be8ec3) (w 0x128a5a1c5691609 0x17e431f4b45888e 0x13dc0a6877e968f 0xde433585c48eff)) (q (w 0x51c27b84de9693 0x62406180ec9697 0xc42544b4d831a 0xec41ca8450969f) (w 0x2ec33387050e42 0x1374270801f0096 0x21845904b5192ba 0x1c6e38d84509643))) (q (q (w 0x25745a9c01f0761 0x144a5aac43b0856 0x2b0c3f74b579392 0x14542188ac38b9a) (w 0x199c3824b598a26 0x2d54227804b003e 0x1374270895d0856 0x63c3f74b558876)) (q (w 0x2d76334876296b7 0x194a5afc1ad06e9 0x111c2504b618b36 0x2d9626e8b63874e) (w 0x11925b3c60f10d5 0x2da625384a1019a 0x2dae1d9856b0a99 0x15325b6c44709bd))))) (q (q (q (q (w 0x19144324b6f8766 0x21ac4368b030b36 0x219c21d8b6710d2 0x2dc605d84509607) (w 0x2dce2e683db0b95 0x6fc22887010e8d 0x2ae426e85850176 0x194c3c889db14a6)) (q (w 0x21941f6886d16eb 0x2dde43485990c8a 0x2de61db82010aa9 0xa2c15d837910a5) (w 0x2ae45b884dc96f7 0x10ac5a9842896e3 0x14445bd85cc96a7 0x1bc438a8b530862))) (q (q (w 0x1c745b887310e5a 0x167c35283970e06 0xfb442a885f16ea 0x2ddc322886510da) (w 0x12ec30886310c52 0x2d9c43484b70962 0x2a8a288cb0310d6 0x191443283ed16a2)) (q (w 0x184c39a8a1f13b6 0x215421d85130c22 0x2d9c434886b1022 0xaec2e7459f8a22) (w 0x7c05d8b1a9607 0x138426e85850096 0x276c52984290856 0xfb42898735143e)))) (q (q (q (w 0x2d4658488509637 0x2dc643484e10c92 0x21b437e86010ca5 0x1e442c281bf0e8e) (w 0x2dc439689db0eda 0x2194435885510be 0x10cc2cc88690c8a 0x21542cc8b1b086e)) (q (w 0x21941f685111022 0x21a443586110c8a 0xe545a9460196ce 0x197c38e870308a2) (w 0x12c00f80bb0012 0x10a421584e109ba 0x144c39a8a1f13b6 0xc741668310872b))) (q (q (w 0xacc15d86371642 0x17242e685570ada 0x2d6439c878910d6 0x137405d871b08d6) (w 0xfb442a885f09c2 0x21a4427864510ca 0x2b0c28a873513b6 0xe5421884370866)) (q (w 0x191443283ed0c02 0x18544ce861310c6 0x14442cf88670c22 0x21a4435881110aa) (w 0x43425340bb96ce 0x2ee56a80ba863b 0x144620584070851 0x204a2cfc41507fd)))))))) (q (q (q (q (q (q (q (w 0xd94009460182ca 0x10a402783f89027 0x444594404f885a 0x183c3238868933b) (w 0x2ee05d885b10d6 0x2ce2561c0010761 0x101c2c24ad581e2 0x19a43a94b1b881e)) (q (w 0x195c4e185149673 0xdd44e5851496b3 0xd2c597874096cf 0x2dc617a8b20965f) (w 0x4e2110c03f0441 0xf542a7413981de 0x261c0c94b758aaa 0xedc2534b7781e2))) (q (q (w 0x2df64ea819296f7 0x155c5bfc3a70a99 0x4ec0bf813c9703 0xecc5b4417f86fe) (w 0x15ac41c4b838736 0x3c45a24b858732 0x2e26169830e970f 0x64a5c3cb8709bd)) (q (w 0x19a43bc4b319662 0x2ee05d885c9717 0x141628385050749 0x18f25c6c2bb0705) (w 0x1e4c32b8b8f8bf2 0x2bac21885170e6e 0x19f435d823095d7 0x2bae2b48aea9723)))) (q (q (q (w 0x13a259fcb3f0acd 0x2c1420a86430932 0x15345c285c91072 0x19625c9c1e30ad2) (w 0xd4428b8b959386 0xdc1014b978a02 0x219a101c54f0a9a 0x10c421d8b999646)) (q (w 0x14143e64b9b90c2 0x159c11783bd172e 0x161c3a986bb07e2 0x1754334867d154a) (w 0x196410882510bfe 0x166c2df85c30ca6 0x294c408885f10c2 0x1e4c39d8a4f0e6a))) (q (q (w 0x8be27585170e6e 0xfc62d784410b91 0xe925cec5730749 0x2dba5cfc4c70986) (w 0x4445bd4b6f8ade 0x2e8e325885a9743 0x2e962a683d31609 0x133626784cd0749)) (q (w 0x218a267c61910b1 0x15a43214ba78c2e 0x11f420c895e9753 0x2eae2b9864292bf) (w 0x1f34282856f0c85 0x195a5d6c8610342 0xcca5d7c34b168e 0x183431f4bb1828a))))) (q (q (q (q (w 0x2ed60d9837e9767 0x19541a1834b10a6 0x1e4c05d863f0bf2 0xd2c1ba4bb78ed2) (w 0xf2c1088b3e9773 0x21445db85bf0b86 0x13e427e87cd0c9e 0x217c28b85190a02)) (q (w 0x10ec29d862510aa 0xc4a59fc0bb10da 0x2eee2538bb78a96 0x1e9c5dec10d0c86) (w 0x155c3214bbf834a 0x1cec52785bf1783 0x186c4278bbf167e 0x219c21d861910b2))) (q (q (w 0x166c43480bb1752 0x2ec4368ba910ce 0x18060b08600967f 0x10c42808b930f9a) (w 0x2e4e43685190a2a 0xc425e1c34b06ed 0x214c158863d16e2 0x2e4c3a086f11786)) (q (w 0x193c4d788510516 0x69430d884f15fe 0x132c1db849d0f4e 0x15a45d2854d173e) (w 0x2ec436886910c2 0x21940f18b3f0956 0x1e9c26584ce96e3 0x13a2267c0bb034a)))) (q (q (q (w 0xedc56083e50c02 0x1f342a683a70932 0x21442df8b970aae 0x18643278a4f10b2) (w 0x166c26785190e76 0x12ac5b888670876 0x21940f18869167e 0x216c4348ba710da)) (q (w 0x133e5d187ef10ba 0x2ea45d6822f10cd 0x2ec312853b1736 0x2e9c436886510d2) (w 0x8bc5cc460190d2 0x216426587a7034a 0x189429d8b9b0c32 0x257c43688650176))) (q (q (w 0x21a43008ba710c2 0x217442d8ba3099e 0x155c2a6422f8fde 0x180630c8868899f) (w 0x25723e6cb870325 0x16fa59fc4a1074e 0x1cec5278653150a 0x1832542c7370f26)) (q (w 0x276c3e64b7185f2 0x145c3a08735130e 0x55c30d884f177e 0x2ea4433843b0fde) (w 0x21a405d860110b2 0x2174117886d09e2 0x21a45d3864d10a2 0x1f3601f813a8c03)))))) (q (q (q (q (q (w 0x1832424c8490b89 0x2a925c3c57903b2 0x1d9c2ea8b9394a6 0x10ec2cd85bf1602) (w 0x185c431856910ce 0xfb443480bb0aae 0x2e6611784f110ca 0x166c5cdca850a2d)) (q (w 0x2eb632180ba9747 0x180442e886d1732 0x28fe2258a3e8c03 0x48c08f82e501b9) (w 0x3c43f78147031e 0x6441b7812281bb 0xdf43f78853031e 0x175c1e286570686))) (q (q (w 0x2ae426e842916aa 0x186440888551546 0x276c50f87410d16 0x144c39b87930e6a) (w 0x48e14584f10876 0x2b520c7cbb70951 0x111c26d818f1592 0x137c3268b508fdf)) (q (w 0x293c2e281230fde 0x1cd439d898713b6 0x219c21d85130e82 0x12ac2ab8b990ad2) (w 0x213c11784f10a76 0x216426587a70c36 0x180405d88690c32 0x20ac1e280dc8247)))) (q (q (q (w 0x196c25486570cfe 0x175c225844f0012 0xe9c00f804b088e 0x10a42158ab909ba) (w 0x1a2c50f89db0f26 0x144c3a087350e6e 0x13c4408885510be 0xc4206ec61910b2)) (q (w 0x1534428849d0592 0x2c840f18a050696 0xacc2d7828b0572 0x2e7c25585c90b9e) (w 0x2c0c42981ad10c2 0x10ec43384cb0f4e 0x374434467f8862 0x158c1e740dd8956))) (q (q (w 0x1be433e80390756 0xd3411886bb0cc2 0x194c32b83350b4a 0x112c22785e309b6) (w 0x204442a885f0bae 0x281201cc3ef07da 0x2c2426f43ab8696 0x21845cf84030072)) (q (w 0x186442c84cb0f4e 0x19bc39c80bb10d2 0x1e4c39a89db0e82 0x8bc27885130e6e) (w 0x219a01cc6010956 0x1934428803907e2 0x19fc06e83ed10ca 0x48c278861b109e))))) (q (q (q (q (w 0x2e7c20184cb0f4e 0x2184434861910b2 0xe611786010176 0x21b206ec9dd09c1) (w 0x21a45d3885d0072 0x48e304863e8073 0x8be21882b30b99 0xe21e7c79d0cad)) (q (w 0x15a456943ef8c8a 0x204442a8863072a 0x10ec2cd8aec87e3 0x276c58484e08897) (w 0x16d411785130e6a 0x21442fb82cd1642 0x126c188422f8c92 0x12ac11785f509b7))) (q (q (w 0x187c291884f045f 0x122c5cf83f10a76 0xfb401c85d310c2 0x112c43385750c72) (w 0x219425584f10aae 0x15a456b43f18176 0x155c225886707e2 0x13c425588650176)) (q (w 0x158e304863c87e3 0x173c15982b91642 0xe54218843b10ce 0xe42e9881110aa) (w 0x2e4c39a43958176 0x10ec22585130a7a 0x18060d683aa8897 0xadc5908609045d)))) (q (q (q (w 0xa2c30088530562 0xe432489af10a2 0x187c4278861173e 0x2ec26587a7072a) (w 0x219c25584f10916 0x13c424583950896 0x1ca2117c3ed0956 0x148c117444b8696)) (q (w 0xfb424583950a76 0xfc427884ab10ca 0xe561a58aea845f 0x2ec01c85e70c79) (w 0x19fe1ec8b848c03 0x218c1f886011749 0x21b411788590c3a 0x1372117c85d07de))) (q (q (w 0x287c4ed895d0926 0xfc621d85130e6a 0x276c2158b5b09c1 0x16fc28b8767143e) (w 0xfb421d859b150a 0x17a431f449389e2 0x15cc394cae50c03 0xe424988670ad2)) (q (w 0x2eb42ab88650176 0x123c59b449390da 0x219c21d859b07e2 0x13c41f685570ad2) (w 0x21645d6861d10c6 0x219405d886d0926 0x2ee1f7885d045e 0x2ec42d86470071))))))) (q (q (q (q (q (q (w 0x2ee37a81be8073 0x424117c2010625 0xfc64e4875a87df 0xdf2249c43b1681) (w 0xb4c57c46f586ba 0x1e9e2908b6e8f3b 0x1dfa0c8c19109bd 0x16bc1d2477f86a2)) (q (w 0x2046305863e8fdf 0xa6e14d86730d91 0xfda364c4790749 0x8121fbc82b0e12) (w 0x662384c5750ad2 0x38c06a485182ae 0x17ee2fd865681c7 0x19a242dc4470951))) (q (q (w 0x1b2a42ec2970532 0xa2c2e0485f85be 0x218631e837d0aae 0x1dde37e87770c09) (w 0x1dda431cb8b0c09 0x128a176c2ed08de 0x194a237c45d021e 0xb5a176c65905da)) (q (w 0xbe41bf486585e2 0x21b6286851890cf 0x8042a949af8b7e 0x2b4e23a84649593) (w 0x1712116c22d14b9 0x277c1994ad58a1a 0x2b5e15e830e93bf 0x1d6a01cc03910ad)))) (q (q (q (w 0x1f2c4d448578e2e 0xe9420f85c895db 0x2c862b4854c9613 0x18f45a8c47f0c19) (w 0x2d6e157838096ab 0x7024c1c5211305 0x222a5c5c033019a 0x13c41d54b9389e2)) (q (w 0x103423882e68757 0x5dc0ba820f04a6 0xb9e0d387f084a7 0x11c61ab85011409) (w 0x2c5e50f8b17094d 0x2e6627889cd1785 0xa125d3c3510cb1 0x2b845e14bad8446))) (q (q (w 0x2ede044887495c3 0x2d9a2b2c5650c6d 0x199a5dfc4bf064e 0xdd25e2c14f02a6) (w 0x2f261908bc786a6 0xd4c1ba82e90cad 0xa3414886629797 0x5440aa8664979b)) (q (w 0xd1418f8374979f 0xa3414881d297a3 0x54009881697a7 0x133a5eac00f10fe) (w 0xab42e744cf8a3a 0x2f66046828697af 0x144a5edc2ad0509 0xa1206ec15701ba))))) (q (q (q (q (w 0x11d42304bdd8542 0x2f8605e86ca97bf 0x298e1438a630511 0x17325f1c1f50a9d) (w 0x11d458c4be58b1e 0x14544ee84dc9633 0x2fa6510842a97cf 0x21ea5eac87f17a9)) (q (w 0x61a5f5c7f1034a 0xd941bf4bed82be 0x29c10d8aa697df 0xd945ea421b8146) (w 0x3945f64bf186ce 0x624061818c97db 0x87c1f180268187 0x86410340278156))) (q (q (w 0x2fd621d887497e7 0xa0a319c6330ca5 0xd6c5ea4bf783ea 0x1cd428a4bf986ba) (w 0x2ff60a68a5697f7 0x29925ffc1470329 0x1b7e1a88a570dbe 0x18fa600c1e504e9)) (q (w 0x129a5c3c643170e 0x9d25c5c4a11716 0x8a44c446c78d8e 0x2b4c253498994f2) (w 0x301606581c49807 0x128c603c3d30775 0x302e22d8c098952 0x13a2606c24d14b9)))) (q (q (q (w 0x7f41894c0f87fe 0x70c0e082889823 0x1b6636c832e9827 0xc4260ac7570b11) (w 0xc4c10281d905b6 0x7b40f48a5c982f 0x29e4286851a83d3 0x17e458e85c08a37)) (q (w 0x2c76321863f0aae 0x9c260cca4b126d 0xac437a49819302 0xf7c1ea84a69837) (w 0x198433d8068983b 0x128c0188c0680d3 0xbc189467b8952 0x1b6413b4c07982e))) (q (q (w 0xbc0188554982f 0x308606984a2983f 0x9c419781e515ad 0x153a56bc9f30cde) (w 0x7941384c238ad2 0xd341974c258516 0x29343f74c27857e 0x2a060f28a808fdf)) (q (w 0x3660a580d902e9 0x21d40a5c61f11c5 0x21ec30f89189853 0x221430f893e9857) (w 0x26be21d89ae985b 0x2fa621d8be90a31 0x30be30e861f10ed 0x30bc47b86211101)))))) (q (q (q (q (q (w 0x1fe40a287d4985f 0x5143f14c319122 0x1452619c8a11012 0x3dc4b84c358a02) (w 0x21e431088ee986f 0x30ee02d80a49873 0x22aa61ec43b0855 0x18744784c3f852a)) (q (w 0x22ac04487f49883 0x311615488bc9887 0x24cc009800f0e65 0xa8c14e800e988f) (w 0xa8c14e8c469893 0xa8c14e87849897 0x313e12e8246989b 0x226c009800f1035))) (q (q (w 0x70c0e0828298a3 0x4a629c013001e 0x200c0074c559006 0x315c62a870a98af) (w 0xa0c02d8b3c98ab 0x2c5c39a4b3d850a 0x315e0da8380962f 0xb62628c01518a1)) (q (w 0x314a62cc3410c92 0x5462a4c53802a 0x5440f4c559006 0x316e45a800f0026) (w 0x172c2e7841b14b1 0xee65ba83b898bb 0x155262fc5210a9d 0x11dc2304c61874e)))) (q (q (q (w 0xa2411c8a6288c3 0x13c427987e898c7 0x1f9c25f879e98cb 0x244425f87b498cf) (w 0x31ae274865098d3 0x31b644b84f30fa1 0x10aa637c3ed0851 0x11746044c7187da)) (q (w 0xe9c59a872c98e7 0x7ec18a4b3589ba 0x31de285842498eb 0x31943ec85011225) (w 0xd040658c5898cb 0x31ee1ad837e98f3 0x31f611e808b0509 0x201a528cc6514a1))) (q (q (w 0x2ba40894c658b36 0x78c2a74c7f8946 0xa1a640c64d0c92 0x3152641c02d0066) (w 0x2c3a642c2a70542 0x321e31e863f07be 0x11fc1cd8b0f0c85 0xc3a644cc870c1a)) (q (w 0x10ec28b4c8b84f2 0x15662ac85c0991b 0x323e15982b918a9 0x172a648c0410269) (w 0xfb43fe4c938ad2 0x325e1f684e0992b 0x201264cc4430749 0xfb43fc4c9b8ad2))))) (q (q (q (q (w 0x2da400683ba993b 0x73c1634c9f88ca 0x199435986cf03e2 0xcbc199801d0172) (w 0x25dc36b827104e6 0x73e11483730dce 0x1b5c139804b0665 0x73c3738ca192ee)) (q (w 0x32820e7c22906e6 0x8a42c34ca18452 0x329630e87fa9947 0x153a653c4f10ff9) (w 0x18c0b74ca98ae2 0x32b601b8b8a9957 0x32be0ef82691481 0x12d625884b50f6d))) (q (q (w 0x12d43e284b31241 0x23c425f87b2896b 0x32ce06982da9963 0x23fa65ac2f50be2) (w 0x253225ac4b51962 0x12cc46c4cb187da 0xbd41874cb78f62 0x32ee087870a9973)) (q (w 0x32f625083d515c9 0x32fe3e184b3123d 0xa0a660c2a906f9 0x32c16d4cc380ba) (w 0x3152662c313061e 0xa1a663c36706ca 0xac462a4cc39986 0x187c64d4cc9856e)))) (q (q (q (w 0x202a64dc7f1141a 0x33363078ccb8c8a 0x317431e847f0fdd 0xce418747ef8c86) (w 0x6ac5cc4ccf998a 0x334e2ba8c5c99a3 0x1abc352800703e1 0x8342b3874d0e9e)) (q (w 0xd7c1bf40078a5a 0x21dc266899e99ab 0x2fd65fa888499af 0x336615782b517a9) (w 0xbf266dc0e90279 0x195c06b82bd0bf2 0x27843c981750662 0x146206bc3510d22))) (q (q (w 0x2245f44cdd8876 0xe641cf84d099bf 0x2c6624d8b1899c3 0x2c3a2ddc5370b75) (w 0xd845f64b0f8a6a 0x1e1600a878497db 0x31d25eec23917b9 0xe2438d4c758222)) (q (w 0x1dde29887768e37 0x321a1fbc38707ed 0x6ac2384c879496 0x334e0eb8cd288e3) (w 0x7a23b7c1df0edd 0x6b45df41e98372 0x248c0d087e8977f 0x314644d8c508fd3))))))))) (q (q (q (q (q (q (q (q (w 0xa025a7c02d169d 0x152c5f94c4f989e 0x272428a4ce3806e 0x1f22673c50119cb) (w 0xe6452c4ce98366 0x23c45cb890099d7 0x111c6044ced8fae 0xb6c006820499df)) (q (w 0x33ce1788ccf19e3 0x33d629a85370b95 0x173267bc2f10621 0xeec2534cf9812a) (w 0x15ee675857a99f7 0x1cdc675c79314c9 0x33fe0fe8c8699fb 0xc4a680c0130381))) (q (q (w 0x16540f14d0399fe 0x153c5ba857c9a0b 0x2ce659c85669a0f 0xc42684c2f90c79) (w 0x78a685c63d05ea 0x546094d0d859a 0xa8c62480131a1f 0x5438f4d11853a)) (q (w 0xa8c14e8c490026 0x4c00a87649a27 0x155268ac937001e 0x186447843b98772) (w 0xfb42714d17923e 0x346e1f6858a9a33 0x10a11cc2390505 0xd6c6294d1d87c6)))) (q (q (q (w 0xaec1be4d1f86ba 0x348e08683109a43 0x1e763ce82151711 0x3c0098015038d) (w 0xb243c24d258a66 0x34a600a81c09a4f 0xa7437a4d2b8026 0x34be23c860c9a5b)) (q (w 0x34c63f384f71221 0xdf2370c6a30dc1 0x19344414d338546 0x33f46464d358b36) (w 0x34de07a866699fb 0xd741ad82b518a9 0x171269cc37f0706 0x6d41bf4d3b949e))) (q (q (w 0xabc15a8d269a7b 0x35060d983809a7f 0xc426a1ca851919 0x7de01981f71a4e) (w 0x29fa6a2c85d0dfd 0x29fe25184a907a6 0xa126a3c3d309a5 0x31d465d4d49853e)) (q (w 0xbc01683129977 0xf6c1ec86429a97 0x353e04582889a9b 0x183616982c90c19) (w 0xa026a8c1fb0511 0x22c5184d538116 0x355e08687a09aab 0x31726acc2ad050d))))) (q (q (q (q (w 0x43c188457b8af6 0x35760fe830e9ab7 0xc4418981f91a4d 0x3586308880c9abf) (w 0x17ea6b1c6111009 0x190a2fdc5151386 0x35962ba8b5596aa 0x20326b3c1110625)) (q (w 0x19144034d698c1e 0x2d526b6c80b1ad7 0x543d24d6f8ae2 0x1eec00787bb0026) (w 0x1eee24b81968f4b 0x54009800f002d 0x3c0e14d719256 0x3c4134d73802a))) (q (q (w 0x35d647080150026 0x1f626bbc2cb061d 0x6544cc8d79828a 0x8a460a89a49af7) (w 0x35f62b48202982b 0x26125c7c557171d 0xfb448149858452 0x55c6bc4d7f91ba)) (q (w 0x36061f68a9a9af3 0x25026c1c2230505 0x3dc3d94d858c3e 0x3c41941018202) (w 0x32b26c3c013002a 0x55c3e44cad8016 0x51c3e84d89829a 0x1ea407c88769b17)))) (q (q (q (w 0x183c48841018202 0x9cc4c689989b1b 0x361e48b8d869b1f 0x4c00a800f0e3d) (w 0x546234d91924e 0x9cc4e8842a988f 0x364e24e8ba493a3 0x32346cac08912f9)) (q (w 0x3666044842e9b2f 0x366e3ff808911b9 0xdd26cec29506ed 0x23c26cfc31b0346) (w 0x187c30e887b0222 0x150410685669b43 0x36960448a3a9b47 0x1de2428c08910a1))) (q (q (w 0xb8c16386050da2 0x186c31088fc85c7 0x14e429a863a8c0b 0xeb41f6893c8da3) (w 0x328a3bcc42d0856 0xaa41c04da78b36 0x36a64ef84e08703 0x18441a28321039d)) (q (w 0x29a0e7c60f0c2a 0x23626d5c26b04ca 0x1fea6d6c8fb0876 0x22b44788daf834e) (w 0x36ce27c86fc9b63 0x20f25afc32716bd 0x134119483d86a6 0x143e2878a64809b)))))) (q (q (q (q (q (w 0x36d627e84f90dfd 0x136138804d04e9 0x36ca566c4bb1599 0x1b641384db389fa) (w 0x9cc00e81f08db3 0x10fc05d401d84e2 0x29e427e84f90baa 0x1e4c5278a650caa)) (q (w 0x2ee1bb86e90dda 0x10fc2df83cb0a31 0x2ee2cd80ba9b6f 0xfd2319c6330a25) (w 0x13c427e84f90876 0x27245328a791b6e 0x1bb43778793149e 0xfd62cd83770dd2))) (q (q (w 0x60a6dcc08911b1 0x1abc00e4dbb80d6 0x3c40c9401d8cc6 0x36fe11183349b7b) (w 0xa122d5c40f0b55 0x1c141d84dc18482 0x8541014dc38cce 0x1e643188ce48407)) (q (w 0x2d9a672c657079e 0x2d9e672862b0c52 0x18f2672c1530cb5 0x7d46544dc58ad2) (w 0x324c1308c5c9953 0x372630288769b8f 0x2bac3748ceb11f5 0x23c40d384f106ea)))) (q (q (q (w 0x21dc4d0861f11ee 0x69c4784ceb8696 0xc043be896c9b97 0x55c6758dcb060a) (w 0x191c32288ef11f2 0x1fec456834b10ee 0x1df644988770c0a 0x160632c858109c1)) (q (w 0x1a7a549c2231525 0x2aac0804ceb86ce 0x1f45d6410192da 0xa1a5d6c1950666) (w 0xd945554dcb80fa 0x373e0d883829b9b 0x35026e8c7351919 0xbe41b54dd38552))) (q (q (w 0x261c3378bac9bab 0x17e458388f6975b 0x268430f84ab11f6 0x1e6c28a8a650cae) (w 0x13c41548bad0e82 0x23e4478815710ee 0x375e322864711de 0x16642cd8adf11f5)) (q (w 0x185430f82ed11ee 0xfac1e384311342 0x13c455c85150a2e 0x23c443b88f3118a) (w 0x258451287930e6a 0xd443eb81010d32 0x23e40ab8dd70686 0x174c323864511de))))) (q (q (q (q (w 0x4063fd877d1126 0x3734151829d0d3d 0xd9467543eb9b9e 0x4060808dc899d7) (w 0x6943eb83eb0f65 0x278c0cc43eb8342 0x23c26e7c3331b93 0x1df43fd810107d6)) (q (w 0xfae07e865a8203 0x27b23bec0850cb5 0x11cc057801b078e 0x145c32b840d008e) (w 0x5d40ca81930a2a 0x27f44e4879102ee 0xcc436e86d70d26 0x11e1a881450a02))) (q (q (w 0x5d60ab84f116f9 0x286a206c64711dd 0x10f46a2447385e2 0x27b63958aac8d27) (w 0x8b2556c4810319 0xc04198422d844e 0x2b0c1fc4dd786ea 0x40608089009587)) (q (w 0xa541a580bb1b4d 0x16642188ade8177 0x17e4255865512f2 0x23ec5168dc50c86) (w 0xc1c1974dd991ee 0x191447c4ddb84e2 0x376405dc0bb1bbb 0x1e4c4e4861f0c0a)))) (q (q (q (w 0x1b9c37486ef14a6 0x23cc462828b1786 0x24041a5885910ee 0x377e45687fb034e) (w 0x1fbc321847f0edd 0x23ec5168c931b8a 0x2ea3b7c8f711ea 0x2f0c373860514a6)) (q (w 0x377c30f876f052a 0x231447881a71342 0x22b442c887711e6 0x40444987fb1202) (w 0x16bc2208ade8177 0x25dc36b8dda91eb 0xc0418186d8945b 0xd2c51686e71356))) (q (q (w 0x293420f83a48db3 0x55c2064a2d8b9a 0x293636089e10666 0x1db40df8da70edd) (w 0xcbc5e286db0e92 0x7ac18583071b9e 0x293413982770516 0x174c4808829118a)) (q (w 0x191447c8db90c3e 0x21dc449810110b2 0x1d260a78ce48db7 0x198c3a48dc90669) (w 0x7ac185830703ce 0x26dc55587b2949b 0x293413b86c513fa 0x216441488f3118a))))))) (q (q (q (q (q (q (w 0xd341a7834310ee 0x1b6c6dc83510fae 0x224c480810110b2 0x8a46ee40bb8176) (w 0x40442c88930176 0x21dc4d0860511e2 0x3ec1f540bb8ff6 0xfae27886568203)) (q (w 0x159a36dc28b04e9 0x95c2e185c10792 0x11f451647b384a2 0x29364c68272945b) (w 0x69c5b384f10819 0x23fc449834b11e2 0x23f2672c9010ff6 0x339647f8ce50c1e))) (q (q (w 0x23fa6e7cdb317a5 0xcca6edc8fd0c1e 0x377e3c985818b02 0x1b9c37486d713b6) (w 0x37860ab84f11bba 0x1cc46f1c3ed1621 0x55c3228bad11f2 0x37845e1828b1126)) (q (w 0x224c480834b09e2 0x103446c88f1034e 0x1a9e1cb86a6975b 0x378635287250981) (w 0x1fea5c7cb8f0ca9 0xfd42c44bad975a 0x294c114859b1942 0xd2c14a83770dce)))) (q (q (q (w 0x11ac05e82e287eb 0x1e4c19884df0cae 0x266434c89e1144a 0x2e72650c4f102ae) (w 0x2e762e685cf0b6a 0x2e7464cc4411931 0x379e54f81949bcb 0x25dc600cc010625)) (q (w 0xddc4e086e701e2 0x224650840c9bd3 0x69c5d6885911b2 0xd2c47882ff0ff6) (w 0x339431288931202 0xcba206c5d30176 0x2e442f4bad8452 0x1dba650c333065e))) (q (q (w 0x185c6ec476f948e 0x1f41118a309bb3 0x3c415e89c1065e 0x23dc0fe8c11061e) (w 0xddc37386d70c2e 0x23f444989010696 0x27126f5c0bb081a 0x33146618d771906)) (q (w 0x291c47b81fd1822 0x21642068deb0516 0x26f242cc7fb0176 0x320c60249c58aae) (w 0x7f4608830f1986 0x1e4c4e48dd89bd7 0xa2c1bb86e90dde 0x224c480834b11e2))))) (q (q (q (q (w 0x22b420688fd19ca 0x1034672876f0ff6 0x36e46f4440d915a 0x2ec44989010696) (w 0x22b442c840d052a 0xbd4644440d8ff6 0x36bc206476f990e 0xcc2206c8f1115a)) (q (w 0x258436b896d1326 0x21660ab83770dce 0x264e66182470505 0x16b2672c43b0b89) (w 0x110c2e745ad96ba 0x2244cc4b5d8ad6 0x2f8616f8be09b5f 0x3312539c3ed14e5))) (q (q (w 0x14f42e04db983e6 0x1fbe3f785ca9bb3 0x1044024825900d1 0xccc32c80f301ea) (w 0x19bc3c98ab702ee 0x1d0439b89870d2a 0x33aa024c14506a2 0x10341bf8383056a)) (q (w 0x15a41558af880d3 0x184c30c895482ef 0x2564278891084b3 0x1a564be85188823) (w 0x1986330868d02b9 0x1a360cb898d04ed 0xe26f4c6171285 0x12544bd4ded850e)))) (q (q (q (w 0x2cc224acabd0a2a 0x125624a848d0922 0x261c50f87bb0859 0xbda4bdc7410e6a) (w 0x25ec28c8491091e 0x1b86370835885ef 0x324a4bdc4030749 0x1f92598c26904c6)) (q (w 0x2545ed4def8c32 0x37ce17a863e9be3 0x37d644085691109 0x154a54bc147152d) (w 0x120c3064df78ae2 0x37ee30c880a9bf3 0x37f64868dc51211 0x1fc26a4c2351a91))) (q (q (w 0x11fc3064bb7976e 0x37fe2b48dc50c86 0x3e4700c089032d 0xa940f982869c07) (w 0x1f1430787c29c0b 0x35ce0098d729c0f 0x2a5a704cbcf17a5 0x24cc6234a9789e6)) (q (w 0x1942c8859e988f 0x167e14a8af68b23 0x255257bc1c1061d 0x185c48c4de99bd2) (w 0x167c2868c8c9c17 0x32342868ac68b3f 0x383614a8c428a1b 0x2b5621d8ad51919)))))) (q (q (q (q (q (w 0x203a707c3ed1571 0x51c4864ca7994e 0x27b45ff4e118fc6 0x1bfa709c4f313db) (w 0x2ffa70ac4ff09f6 0x183c3f24e17930e 0x386e30789569c33 0x125270ec60f123d)) (q (w 0x7e4662449582ae 0x1f3c30a87e69c3f 0x388e6938af89c43 0x1f92712c83d1b69) (w 0x55c4374e278a02 0x38ae03b81849c53 0x32ae21280c31955 0x2bda716c0e90265))) (q (q (w 0x187444e4e2f838a 0x38ce27884949c63 0x252a71ac91112b2 0xd2c4ac4a6b94d6) (w 0x38e61a588ec9c6f 0x38ee18183051b49 0x25c4373830b0d7d 0x38f671d83790d7f)) (q (w 0x23b271fc60f11d1 0x185443c4e4189e2 0x39165c985149c87 0x2d9a341c6830205) (w 0x1b9c6eb4e4789e2 0x375e34c896113c2 0x1952724c2cd1a45 0xd2c4914e4b85d2)))) (q (q (q (w 0x393e306863e9c9b 0x376a655ccab0311 0x186c6654ddb84b2 0x138451f84de9997) (w 0x23942cd88e689c3 0x39464e58c8c947f 0x1d124fcc9f91201 0x394e009800f002a)) (q (w 0x291c47b86191281 0x291e6f787d691ef 0x4c00780150e7d 0x20b446389e89bdf) (w 0x85c3c14e55920a 0x2534278890a8f07 0x396630888b69caf 0x6843e94e5b917e))) (q (q (w 0x2c361148b0c9cbb 0x20aa72fc4f30fa5 0x9a42e54e618d02 0x39964ec86529cc7) (w 0x1cca733c25b1ae5 0x3c00980150c36 0x186c3f84bd597aa 0x2202735c80b1cd3)) (q (w 0x221a736c61b0c2e 0x1f426c2ce6d1b0a 0x22413b4e6f8342 0x39ce0a281949ce3) (w 0x186c4414e758342 0x385e70b87309cef 0x201c3f080891ce9 0x35ea73ac89f11ca))))) (q (q (q (q (w 0x1ff43ec80890342 0x349273cc89511b6 0x27545ff4e7b8562 0x390c4884e7d89e6) (w 0x1f9c5fe89109c87 0x39fe452894b12b2 0x1f9c406814514ad 0x39e2740c8a512b2)) (q (w 0x1fa44074e8397fe 0x228411489468fd3 0x222c30a89589d0b 0x3a261ae8b5a9d0f) (w 0x348a70bce171351 0x2e3209cc10d0272 0x6846d24e8b836a 0x3a3647288070fc2))) (q (q (w 0x3a3e44880890fe5 0x365a60bc229182d 0x1f5c46c8e918a02 0x3c408688fb1202) (w 0x3a5630b893c9d27 0x3a5e0868e930ff5 0x1fc274cc1a1156d 0x3a0c3e84ccb9996)) (q (w 0x229274dcd7b1d07 0x3a7e4378e9d8c2a 0x662750c5011919 0x2240a28275131a) (w 0x23b402387d4931b 0x2992751c8c311be 0x331c1bf4ea58f22 0x3aa60788e989d4f)))) (q (q (q (w 0x3aae0d381a50f59 0x3ab60d381ad0f41 0x3abe442861512a1 0x3ac63d4861f0f79) (w 0x54009800f105d 0x6940d0879e9d67 0x1e840d487c89d6b 0x24bc6f74eb79d6a)) (q (w 0x380c21d8ab29bdf 0x1ec425f88ea9567 0x24440ab88a49d73 0x3ace4838eb29d77) (w 0x281a75ec4bf1149 0x38d624586131c6a 0x3afe3e384bf12b1 0x3a0e3f98e8f1d05))) (q (q (w 0x12647688250091 0x1f1275ecebd0f55 0x122c3098a091c06 0x1f9a760c741130e) (w 0x14044764ec38a02 0x14043f14ec58faa 0x1243ea4ec792a6 0x1263a089871b5e)) (q (w 0x3b2615782bb1bdd 0x23aa761cec312b1 0x3a843e04e3f9c7e 0x299473a4ea18f3e) (w 0x183c6234e759012 0x3b360d983829d97 0x2e245aa4ecf856a 0x3b460ec8215043a)))))))) (q (q (q (q (q (q (q (w 0x25aa08fc03b023d 0x145428b8eb90876 0x23bc30e89089da7 0x240430e89449dab) (w 0x244430988ee9daf 0x3b6e30987d69db3 0x2ff63eb8bfd11f1 0x2ff276eca3f11d9)) (q (w 0x5b45038e7f0c26 0x184c4a8416d9db2 0x12146624bfd91f6 0x23b451f86589dbf) (w 0xc4434c8dbc9dc3 0x22aa771c14501ae 0x353453b4ee59b5e 0x11fc32984d10b32))) (q (q (w 0x15a46e286430bf2 0x6543958c9694ef 0x13c454a896c9dcf 0x3ba632388e8952b) (w 0x253c775c5691605 0x10ec3238ddb11ee 0x10c424586191dd2 0xd9c6a04eed8a32)) (q (w 0x3ba2778c2af1ddf 0x331c5da4ee98c32 0x3ba47018ef38f92 0x3bb477ac741130e) (w 0x30643c24eed8a02 0x2e360d98b8c9def 0x66c75b81a51d4d 0x3bb608c8eed1d4f)))) (q (q (q (w 0x39d2774ce031dd1 0x5c41a8864514ee 0x187477a880b100a 0x1fcc3fc8ec10c32) (w 0x261c08c848b1dd2 0x145439b87930e82 0x5c608c8ea71dda 0x5c430c864712ad)) (q (w 0x39d65d2864282e3 0x37f42b48ea78bce 0x37f62de8ed5121e 0x22443a089871c05) (w 0x69427884950a2a 0x37f4559890c9c07 0x6942458e0311b6 0x3aca6fec61d0c32))) (q (q (w 0x38d2701c36706ca 0x37f60d281711bfa 0xd0c1878c2506f9 0x8a45868333057a) (w 0x1a7472b89e10d86 0x25b40ab86450d32 0x229c4898957092a 0x6940b886191bfa)) (q (w 0x2a5446d40f981f2 0x3b3c5334a959122 0x75c0ec82b514cf 0x3e625980f9184b) (w 0x6944748ab3129d 0x10c45814ab38966 0x2acc04482f70ad2 0x69432488f711d2))))) (q (q (q (q (w 0x2ace07c86190916 0x122c55986491bb5 0xd9c3eb40f981f2 0x224c158804706fa) (w 0x240441488c511e6 0x6cc3eb4ab38d3e 0xdc6044dfd808e 0xdf271ac3130952)) (q (w 0x2624676828b19d6 0x23ec044859b0876 0x240444988d911f2 0x64c0448c3099d7) (w 0xa2c7664ced832e 0x1a60d980689dd3 0x1a645128c971bb9 0x23640ab84f11b5e))) (q (q (w 0x377647789011126 0x18fc31e84c70af1 0x3a0c4b68e789ddb 0x365a77ac741130e) (w 0x99c1be4ef989e2 0x2a6a133c2af014a 0x3acc4268c5109e2 0x294477a8ed29df7)) (q (w 0x3a6c0c88e789deb 0x1d0439a898713b6 0x6465288ef51da6 0x345477ec611124d) (w 0x6cc0c64eff8f0a 0x3a0c0248e789e03 0x35c41f68efa8093 0x39fa73cceb31aea)))) (q (q (q (w 0x25844f08735159e 0x2a52567ca510d32 0x39e273fc8ed1d72 0xa2c1bd836706ca) (w 0x7940d98e7f1b4a 0x3c0e188830f01e2 0x17a42fa84db0c7d 0x18f42a485f689b7)) (q (w 0x128431c854c9e0b 0x12742a586429e0f 0xc3c78285e71e0e 0x15522f3c4db0622) (w 0x18f40c7830d093a 0x179c2f985eb0c7e 0x22474d418f89b6 0x3c0c0788acf1cfe))) (q (q (w 0x136e0d281190622 0x2e340448acf032d 0x3c41868e7f1a0e 0xdf22f3c1a50232) (w 0x3c02731c2b11cc6 0x122780c36700de 0x6445678ed30712 0x1e147318f0114a2)) (q (w 0x134c1d1848108fa 0x128c50883b30a96 0x26742f383130952 0xb3416a85f30bea) (w 0x377408c818f09b6 0x19140d280f90c8e 0x65c7778ace8093 0x39fc73c82af0112)))))) (q (q (q (q (q (w 0x37920c8c1a50232 0x18fc77682b10986 0x2be416685eb1dee 0x377413786251496) (w 0x1240d280f90c8e 0x6440788e3489b7 0x9bc57c82cd0bea 0x69407c86471bba)) (q (w 0x309426d80490c8a 0x229c0ab89128093 0xdfc1b28d008323 0x229226dcef10366) (w 0x25f22f3c89d0c22 0xe7c269497d80fa 0x43c08881c6933b 0x1263248048838f))) (q (q (w 0x1a643c98a771b59 0x23bc0ba896d09e2 0x23b253bc9011126 0xdf41458da5152a) (w 0x2d5432182f90956 0x1cfa567c5691b8a 0x279441788271df2 0x10fc25c83f69a03)) (q (w 0x2a6c54a8175087a 0x236c46f88ed11ce 0xfaa1fbc1a51122 0xd4402387930bb2) (w 0x20fc49687e30d32 0x24344a788a111a2 0x2246cb8e9b12a6 0x136c0d28a5107ee)))) (q (q (q (w 0x6945678d01008a 0x356c0f28a4b0092 0x4642bf864b14ee 0x2be418780f9034a) (w 0x15a473a43f784de 0x190a54acceb14ef 0x2b3e2b48b21093a 0x5c11480890d19)) (q (w 0x1f526d6c81b104e 0x239c7628c310dbe 0x3694618c89111da 0x3a443f04ddd9d1a) (w 0x39d64a688e5128e 0x13a4218813f1589 0x25f428a4e79884a 0x1b473c84eb1522))) (q (q (w 0x12ac24d8b9f07fa 0x16e41be82f90c7e 0x229a4bec0f103ba 0x9dc74282290926) (w 0x65c34e8a4f0d86 0x2d542ab8c310112 0x37741458e7512fa 0x10c5678dad09b6)) (q (w 0x292c54a8d5b16de 0x78c0f2826f15f2 0x3c418780330ca2 0x14040a286de92fb) (w 0xcc1fb897c9523 0x3e40d28119061e 0x224a1fbc0f10092 0x20a446288f31bfa))))) (q (q (q (q (w 0x6cc63b497d9202 0x164c2c6806d013e 0x292c2aa81d5173e 0x3bb22c6c64b0c7e) (w 0x12742c685938576 0x163631f897d0222 0x25f424e85550b25 0xdfc31f858d03c6)) (q (w 0xb6c17882f506fa 0xfdc15e80cb061a 0xfde02480f9034a 0x31a4633877f12a9) (w 0x145475e8ebf097e 0x278451287930e6a 0x29440cb869912c2 0x46473f8b8d0112))) (q (q (w 0x3ba477a458d834a 0x192c73f858d1b4a 0x3c41fb830f03ca 0x163608c81a50092) (w 0x25022c9cecb1a29 0x204a618c60f0c22 0x3a044a54c7786ce 0x37f671389569b5b)) (q (w 0x36b425f860f0a2a 0x1a644b089e10e6a 0x3c40d28b8d19da 0x253a73cc3f70092) (w 0x14643078ec50876 0x278439a8dad1da6 0x36b6676869912c2 0x39fe60c860f1265)))) (q (q (q (w 0x1a6425f89e11d01 0x36b673a8ced1b5a 0x33ac0878e7f09b6 0x3c407c81a50232) (w 0x39e4019804907ee 0x3b1a2c6c58d061e 0x33ae76285190876 0x69408c864b1de9)) (q (w 0xfdc07882bb0366 0xc34242837f06fa 0x163402480cb05b6 0x39e60b284e89ceb) (w 0xb6c18684851a41 0x36b2740c0490196 0x3a040d981a50232 0xb6c242837f1cea))) (q (q (w 0xfdc2c680cb061a 0x2d521fbc04901e2 0xbc4679858d8ad2 0x36b6188826f1a42) (w 0x25f42618ab10951 0x342c1bf863f0a96 0xc4c17882f50596 0x1f5a4bec311057a)) (q (w 0x23144798893008e 0x34c25489011052 0x3bdc16d854b1de2 0x36b43b7897d16aa) (w 0xaf41898a4b0c4a 0x342c5aa48298622 0xb6c1788d2091e7 0x25f61378709001a))))))) (q (q (q (q (q (q (w 0xdf41bf809f0849 0x1b40ee82f10b72 0x13945cf82db1422 0x12a425380d309ce) (w 0x152c54a86510622 0x23cc4be876f0402 0xc44189882903c6 0x152c2e544e59496)) (q (w 0x34c13482050952 0xb6c559836b001a 0xaec5c6837d05e2 0x9bc1888313057a) (w 0x69407c804907ee 0x256402387e68b97 0x229446a8847126a 0x1e1422282669053))) (q (q (w 0x26cc26983a3073e 0x23c25484a3154e 0xc4416d801101a6 0x25f6307894e84cf) (w 0x145428c843b1d89 0x3a3c0dd8ea29367 0x2a5613a82710112 0x1b144e48ceb0a29)) (q (w 0xdf40d9828b152a 0xc4415e82f106fe 0x12fc26d8828952b 0x99c0f08a950596) (w 0xc4c15e81e50402 0x172c1378ddb0622 0x3e402483f709ca 0x2532133c119034a)))) (q (q (q (w 0x20a22e5c8a70452 0xbc41bf81b31862 0xaf4102800d05b6 0x9bc0d283110626) (w 0x6941fb84e504ce 0x39c2133c04901f2 0x30c46f443f78452 0x2ac60ec8e1e952b)) (q (w 0x1342133cc2504cd 0x190c23f83d3159e 0x15a46e28b210622 0xe9c42d4ab39bfe) (w 0x65c21784dd01e2 0x1cd44c38a1f13b6 0xfb404485150e82 0x23fc4ac88eb09e2))) (q (q (w 0x3b2a42dc94b1222 0xaec37a837d06b6 0x193c07c81a510b6 0x12432681e31566) (w 0x388a47fc11904ce 0x2a54567ca4b1836 0x9bc13388ff1863 0x10ec34a48ff8092)) (q (w 0x23ec46c86958112 0x348669f86f499d7 0x51c46d4dad9a4e 0x65c0c980890faa) (w 0x294428a8741130e 0x36b418784db0c9e 0x3c46758111021e 0x36b41884de99496))))) (q (q (q (q (w 0x37a66f48a4b1bff 0x183c4748d97129d 0x136c327885b14a2 0x43c73f8dad061e) (w 0x37a40788ceb0222 0x193447f81a501f2 0x36b242dc04904ce 0x216c47fc3111cfe)) (q (w 0x254242dc04904ce 0xf7c5d9497d92fa 0xb245aa85790736 0x7e46674bb395f2) (w 0x33ae15b837d03b2 0x2a546d6c1d91ac9 0x183c4a84ceb99d6 0x387e4c38e009bd3))) (q (q (w 0x25f44d987411c7e 0x3c415a837d06be 0x75c0ec8d6f1abe 0x185c49f4e2383b6) (w 0x23a273ac94f1ce3 0x380473fc8e30c2e 0x39d44d98741130e 0xdf4189835f01e2)) (q (w 0x76c0ec8ed11912 0x2a544d9cceb1c46 0x99c42d8ceb1c46 0x319a42dc049034a) (w 0x3ae40448e13171a 0x193c63481a518cf 0x12fc326894b0232 0x46432681e31566)))) (q (q (q (w 0x30c4024885b04ce 0x30c6133804904de 0x32dc4778ef911f5 0x152c5b44cb79202) (w 0x349c009830f0c16 0x384e31f86431496 0x340470982af0de9 0x193c65b8ba1021e)) (q (w 0x292c6ff84ab01e2 0x13c43278c68996f 0x2842680cebf1b2e 0x1984634804508b6) (w 0x654769850109e2 0x1c6450f89870e6a 0x128c25383a7085a 0x340407880f301ea))) (q (q (w 0x3ae45d080890876 0x12d446a884712a2 0x69408c8cb71d7e 0x12ac133832b0092) (w 0x30c407c885b097e 0x3e45d98a9481f3 0x99c024826f1862 0x3e40248cea81f3)) (q (w 0x3c468088ea896b 0x12ac57e8d5f12a2 0x2522330c1db03ae 0x333c1be4c319d2a) (w 0x76c0ec8ed11912 0x3e425a8661152a 0x124133885b097e 0x1f9a024c1a50232)))))) (q (q (q (q (q (w 0x3e64528a6b1762 0x34a2133c089182d 0x236a25ac013001e 0x64c0448e8f02ae) (w 0x351c2544661832e 0x8541be485b8946 0x22525d8c30f15f2 0x3a9c6e24c1798da)) (q (w 0x18744024c6d8ad2 0x37ec245804918da 0x339c36e4c6d8092 0xd0c6638bad0f92) (w 0xaf41668cc906fa 0x1914403826f15f2 0x203c3f9818f184a 0x31b60248c6d0ff6))) (q (q (w 0x15a473182bb0fdd 0x185c4024cb79006 0x31b44058cb71993 0x30940b84c6d8092) (w 0x4647608515194e 0xe9c58941718092 0x11440438467085e 0x2dac3a387010cca)) (q (w 0x564223851d037e 0x325c26e858b02b6 0x1cd450f89db14a6 0x1ff465383ed0a2a) (w 0x1fac3fb853b0c8e 0x358c11485d30ff6 0x20343f98645100e 0x1243fc8c6d02e2)))) (q (q (q (w 0x21c307880a810f 0x21e0248c6d101a 0x2e5c1458ecd0f91 0x566404859b14f2) (w 0x192c3fe877f1de5 0x202c30b88051562 0x1fcc0ac88070c8a 0x1fe4404843b101e)) (q (w 0x276c52787930092 0x1cd439d87370cde 0x10ec28c81598e82 0x1243fc80871012) (w 0xdfc7678cc6810f 0xdfc6128cc682b7 0x1c06313865482e3 0x66c75b804902e1))) (q (q (w 0x2b92043c119010e 0x15cc2b48af9196a 0x56464641718aea 0x190c31f81711012) (w 0x12cc3fd84bf101a 0x1fe413780870956 0x6cc0ad40878092 0x21c28087c902b3)) (q (w 0x3ada043c049101e 0x12408c808702b2 0xadc2b68c5c810f 0x2acc6b4417183ae) (w 0x17e41a18860856f 0x293c3c9865314ca 0x140428a873b0e6e 0x35a42cd81590f92))))) (q (q (q (q (w 0x202c08c82b71012 0x201c32481e3101e 0xade02480870c9a 0x203c329864f194d) (w 0x124c3fc47478bf2 0x166c3a38797149e 0x18fc2ab85691012 0x12ac25f880d0c86)) (q (w 0x203c3268807056e 0x3ada15bc049010e 0x46415b819b19aa 0x36b456742b7810e) (w 0x202c15b8cc88e8f 0x12602480870c92 0x21346288e330d3d 0x5c473186091d66))) (q (q (w 0x63c2b48dc50c8e 0x140477140878c8a 0x6cc3d2879f059a 0x63e1be837f055e) (w 0x1e7c77883650f49 0x1efc3e0818f1522 0x63e02487ab0f8e 0xade6e683671bdd)) (q (w 0x21866e683671ae1 0x1d0418889871d51 0x14040238515057a 0x20ec49488610fc2) (w 0x2ace44f894d119e 0x3c57bc01515ed 0x37341b380130f0a 0x4143238bde98db)))) (q (q (q (w 0x182424283111e0a 0x2f7e7248123059a 0x2f7c1b5826315cd 0x292c0c78d3d18da) (w 0x2a2a043c0870c8a 0x15440c7c035093a 0xc4c187863d0bde 0x2a2e0fc8afd0ae2)) (q (w 0x32de3d283651d6d 0x32dc6368bdf06d5 0x66c1bf838304c6 0x2a2c0438a8b1496) (w 0x6cc3cf40878092 0xdf415d87c11522 0x2f7e32287bf06fe 0x55c28a897f0665))) (q (q (w 0x10ec17b497f89e2 0x191c3da4ccf8112 0x8a45ef834312fe 0x1243d587c70f7e) (w 0x8a44bf4bdf8c8a 0xd9c7018c51109a 0x3a0a4bfc3431b9a 0x5b469182bd175a)) (q (w 0x14543a089870cde 0xd0c043897f14a2 0x19145ef8d3d1566 0x32da0b6cc250c8e) (w 0xdfc1c18263184a 0x143c53c497f8336 0x8a456b87730f36 0x218415b8c51109a)))))))))) (q (q (q (q (w 0x98c14583431b9a 0xade0cd837f0706 0xdac3f38e491db5 0xe0c15d82b68a1f) (w 0x25fc28782b50336 0x6841bf838304c6 0x21c024816d0336 0x31dc1bd40878c8a)) (q (w 0x2a443f3416d8362 0xdea15bc9511296 0x2ddc3a0450f86d6 0x25fc24a851509ca) (w 0x1f1c3da84f102ae 0x33b2272c0490f56 0x1d04188898701e2 0x29441b5851505e2))) (q (q (w 0xdfc1c18c6d04c6 0x192c2728a4b036a 0x291a430c0871562 0x98c72982f11a46) (w 0x6841bf838318da 0x292c27288610336 0x139632580871562 0x311c1a184f10bf5)) (q (w 0x2aac1b38e03109a 0x51c44a45fb9b9a 0x17ec68a48618fa2 0x348c6ed45fb9b9a) (w 0x98c2fd836b05e2 0x381c0da837f0706 0x37342c945fb8092 0x2dde70c87e69567)))) (q (q (q (w 0xdfc1c182631566 0x381c2fd819b0342 0x2ac4024864b09ca 0x364c47944e5810e) (w 0x17ee59085690c86 0x17ec559c60f0f89 0x164a5efc1e30f86 0x164e6e68aab06ce)) (q (w 0x21c0248e8b17bd 0x2fbc3d24bdf89ca 0x32de3cf8ef10366 0x1f1c3e087bf1522) (w 0x31b45554ce78f56 0x3c46ee4ceb9496 0x121417881e50622 0xe0c14582af06d6))) (q (q (w 0x33ac676cd3d036a 0x1242728bdf19ce 0x291a680c0871562 0xd0c1458b1d0996) (w 0xe0c3f187e10b36 0x66c0d087e906fe 0x2f7c6738ceb1a02 0x1240438ab109ca)) (w 0x163b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,297137347494770285183347638311),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1053922586415644778),(14,411078048925814595148352666896638757109794),(18,127242025229758921382625287),(19,8597119583838906024076),(28,1425454),(35,20771215915279992755492794126762762269),(36,869295339906392089),(38,747805852612901954708832616486),(39,827043686533867342118183862342),(52,963876435612901462),(67,4929197520323039568119527119380511),(93,117660227911766),(95,127242468005662085500534803),(97,8117414157133615882380),(107,8458230324886023307713366859161626),(108,703177750965524787600633831443),(110,240188176272918691969226989599),(113,64383048328715367900954771),(119,116560246309013),(124,6369290704535133481699118665924639),(128,117570471175457090184601610),(143,46528334626506628647488815721754034182),(145,136905506881717),(156,65289927314005407328051336),(165,15435677751),(172,12953296926),(173,106113610784798),(179,707150362641645626),(181,119859250954395),(182,68915892953972218776461451),(184,1085496168560468137),(186,309514329630138465305336471574),(187,616566985941803192001534238888),(191,8154433764212744593544),(199,14564253847),(200,981886981669904411),(223,194621209362531),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,1022435325195247754),(231,2454436501159933558788927737159714),(233,14905419600110310195234),(234,99515601338502),(241,16242262243),(244,2089335797133173826439968242941962),(247,10846928735012546469894),(248,10847144912192706764806),(251,8412557571358731853959),(257,70126220951324129169359015),(258,1035923583082487942),(259,1035927981128999046),(269,7674741838960152133772),(272,1044931881915957401),(274,2170465435547780508135207559380998),(278,17780452848009533727295386665674227718),(279,127005875159175),(280,10994736874783114616842),(281,10994736881380184383498),(284,1058442681200779430),(289,1053944579064430763),(290,1053937981860438154),(291,1053944578930204810),(297,212523165492200682788326650029407069528578917757329434),(300,16644980823),(307,264943046905883796468719206431),(333,277328793864097632646026559522),(347,41210936227040359565669209112549122079),(355,11289920813158069854226),(363,837769598330101906),(364,1089971177462849682),(365,1089973376486105234),(369,36272091640008663909163026),(371,819708462857895969),(374,517249969341432039186687935647780430217282),(375,128150416794022560659816468),(379,29319661219454985995280398),(398,972895730301067417),(448,106115489980576),(458,5050916748228279694518374927654944),(459,14794739153262386675778),(469,309514329630174497402702397472),(472,12027736550504451858438),(476,1040455773099180166),(487,37783211921949166198521888),(501,14020088509750865256508),(503,127005875183751),(504,2974049),(506,20771479611373918284407259527203119136),(507,91277847339953085844078623),(508,12175328519691929477130),(518,117660630597718),(520,1117012562409168989),(549,12802603372845937917984),(552,12470512451469814947858),(560,995415378779332754),(567,1094493471136735379),(568,4612122915974116933661),(569,1085473625216540847),(578,103916131229862),(580,73752592536779443454320793),(585,111225787599529900205940815),(586,29319845736439718850330655),(594,69521204589670402100478086),(602,1026919682631073959),(614,1121521666105114777),(615,127006881423459),(621,68915892917942872001626246),(624,57491443542417847953778846112267059206),(626,4766938243493826204727949109092383),(642,1026942225773822109),(645,14832844956),(646,34156139369260889183739936),(647,58337533795945979126743196),(648,1504253408134668358),(653,2535581007247682056356713288040480),(655,118211795427475),(657,15705358563),(658,16242229475),(659,136355079839911),(684,13577348635934797389872),(689,136905507012789),(690,62481017768964913116192491671568973864),(691,13282196222757367775272),(700,1080992019110232232),(701,614091106010991057464523587752),(702,1117024664621220008),(704,63145348290970494991996903881989120026),(710,1121529364297343156),(712,15906463915),(713,9150675037783908917401),(719,279807093454708262015361998880),(724,2271899778577775247328590166507564),(725,2515288693821595332952751874785324),(726,2515296122368525333366585419956258),(731,131957302051020),(732,131957302050988),(733,130307833176236),(741,1053944575707963435),(755,136354878406714),(765,9187568552323835510967),(768,136905506881747),(770,16242098231),(774,1103498469489172659),(785,14352107383980324208694),(793,7708187196958688130282974519984208),(794,1020099166546597742856454406176),(813,14351864145614343323654),(814,1860046026913169450),(815,14499438098204019736582),(816,86446239720557494717898774),(817,14315123789751604543522),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,3023169),(822,1292559484488826894),(823,3547451),(824,309519165923766794971811274812),(825,14499591230488700059682),(827,3318025),(828,3350793),(829,1035946125889290383),(830,14647165183078376472610),(831,1085496168560664777),(832,3186967),(833,118477903405421912725274630),(835,3318039),(836,3449113),(837,3547417),(838,14206428078128464511811598),(839,3318043),(840,3416349),(841,153824247165813226898073070772647151149090),(842,279803768576604364068803043350),(843,3023135),(847,963869287847886934),(848,1950141653927059470),(849,14794739135668052885538),(850,14499591248083033849922),(851,19940732384038548716911702532657004598),(852,14462787848422581518390),(853,14905509706191610757174),(854,69823878667341090608521391),(855,3186983),(858,3350823),(859,3186987),(860,3219755),(863,6510814431904284138174343830298638),(865,3481903),(867,34155991687194967395319822),(868,1103507267192979656),(869,282280554095039643588122443794),(872,16711983320),(873,15053083658781287170102),(875,3383611),(876,37781330205429361757511722),(877,1360184397399375886),(879,309519165923766777377276010522),(880,2515266397298923014271456770277404),(881,3350845),(882,80273610948675),(888,3547457),(889,3187015),(890,106115422879917),(891,3219811),(892,14647165200672710262850),(893,3219787),(894,14942313105852063088706),(895,15052993570294320398402),(896,14020088512500382638140),(899,80273610948709),(900,9187564044322335940742),(901,80273610948638),(904,3023183),(906,3481935),(907,3514703),(909,282280555275775397087943393298),(911,1035908187906162790),(916,9187573049875142205640),(917,2842911),(919,3514715),(921,1089951383434608754),(926,13577312604388663763017),(927,1080944184179867760),(929,116010759110803),(930,702641815480746012),(931,616567288468572639522555617454),(932,117570471193471488694116358),(933,3383655),(938,3121521),(939,2973999),(940,32342381650910976496189482),(943,1058448728514674830),(944,1878069771875745852),(946,1116972981198831736),(950,3481963),(951,75264561576132711256842407),(954,3383667),(955,297140974714950986839901093940),(956,827014676888993628745944915982),(957,2842959),(958,963141229284086599958348816394),(959,940939013525403965817992208413),(960,1418702609883955260),(961,126455515504777),(962,1026919683100868776),(964,3449209),(965,11806208973589243494429),(966,1085489020191482032),(967,109411771653769707727052827),(969,3416445),(970,34156139261156903793066016),(974,8966153550553756868782),(978,810742502202212376),(979,9187573052624927908041),(985,911232676665532739478851264552),(989,10551929462364255281166),(997,1562766664964194318),(998,972870438983245974),(1012,10469998625),(1014,12282150951),(1015,9187564043776204079276),(1032,136903694917813),(1033,68915893012521213693763723),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1041,1508723469435748366),(1043,80273610948686),(1044,614074480292085332888923668511),(1045,14315123807345938333762),(1047,981864992377716826),(1049,80273610948704),(1050,23879015370781403396653070),(1052,1085496168627699916),(1054,123617277192009961460531234),(1056,4612172457219889520669),(1058,9187573055923462799573),(1060,309519165813032273038830600224),(1062,98967590600828),(1064,86441553765684210439544854),(1067,2974031),(1068,453113559839192391425502478367),(1069,9150553451042148909206),(1070,123616834470152191827386402),(1071,282280554205729115229634494482),(1072,8043618171433854951451),(1073,2434178864865468816020628893401122),(1074,851282596369686674),(1075,134703127896224),(1078,1661881594719895584),(1145,1121529363692970134),(1146,1121528814138876109),(1147,16242229462),(1151,8929093429220124983446),(1197,13429788191944845393964),(1198,12322934001327489499206),(1199,125359158403281),(1200,3383583),(1201,2629919),(1202,1445673074652561430),(1203,1117019161626460249),(1204,1418702609883824188),(1205,1117024659184681049),(1206,10551947470165694996502),(1207,708176663915671775896394014742),(1208,19647110820264355939139598),(1209,837722313356206107),(1210,1026940026482163865),(1211,3383599),(1212,12986944725439260139551),(1213,125358554284109),(1214,136355684155504),(1215,7121280965551971377176),(1216,1445681871819456550),(1217,614091710584585833374241325254),(1218,32644945066126123295170586),(1219,3547423),(1220,309519165923712734181814820878),(1221,11806425149669892284448),(1222,195612359634028520365793452054),(1223,8855139778499468304443),(1224,792347517355601883927392223264),(1225,8633913992795529773222),(1226,8412683683694915035271),(1227,16644882646),(1228,10551947470165694996494),(1229,86441775180659589822799886),(1230,1117012018358452376),(1231,16644489303),(1232,16644751542),(1233,16644882614),(1234,11142315338119512449038),(1235,1058470721632542810),(1236,104576695564619044209549341),(1237,11806479192865622130736),(1238,14020088512500382261301),(1239,34156139369260888915304480),(1240,109962371203209),(1241,338961450515095301708733256973990481887263),(1242,126457864577158),(1243,10551974489564368805902),(1244,2629947),(1245,309514328670813196232205615135),(1246,1044962122311065775),(1247,136904768675993),(1248,19647258394216945615552526),(1249,3121505),(1250,1040455771018879081),(1251,3121439),(1252,3514721),(1253,2892097),(1254,1445708812874547232),(1255,132504104542368),(1256,24181431311148993462222862),(1257,1364634672860545038),(1258,1292586425543950368),(1259,3121473),(1260,3121499),(1261,3383643),(1262,2892123),(1263,1562782060006162458),(1264,3416379),(1265,2580767),(1266,80273610948732),(1267,869296994744795292),(1268,2028448957264014187371642338213922),(1269,1445681871819423758),(1270,264946977058585738679398146062),(1271,16644489294),(1272,117660630564928),(1273,3547439),(1274,792729753295634571),(1275,869298093920985248),(1276,14362787964),(1277,1040432131183337622),(1278,3514655),(1279,136905573982361),(1280,2434136757675242939008448914014232),(1281,16644751456),(1282,29319845722916825407553568),(1283,136353804664890),(1284,16644751390),(1285,16643448862),(1286,16644489246),(1287,986407080079573139),(1288,824241204979908742),(1289,136355683762240),(1290,136352328237120),(1291,16644489312),(1292,133055269830720),(1293,132504104698031),(1294,19647258394225192422604814),(1295,3383631),(1296,2892111),(1297,29319698112943135964528654),(1298,3416411),(1299,1121524408642306150),(1300,2744607),(1301,1044962120432017583),(1302,8892357585753643548848),(1303,1085473625686253728),(1304,1040432130981970062),(1305,85766269542459),(1306,8929061886975671803965),(1307,614054529363309102598229131288),(1308,981870487116439579),(1309,14508844000472858901004302),(1310,972895731307430035),(1311,1080992561818869838),(1312,74962293209726508034556072),(1313,134702658117778),(1314,869295345141883022),(1315,133055269535772),(1316,1035930179346415643),(1317,2040037),(1318,1292559484488859662),(1319,3481969),(1320,14631010397),(1321,3383659),(1322,11585037196439035699226),(1323,94905289007684416478355482),(1324,130307833036972),(1325,16616688732438838669006218255830958086),(1326,2028404384168011861222355525255174),(1327,11142315338119445266446),(1328,19647258394225192691040270),(1329,8633913992245169733770),(1330,14020088508102268911676),(1331,7121280980950436905129),(1332,1085473625552003228),(1333,9150639005139001606187),(1334,1711498158918238268),(1335,103915594293390),(1336,11585073225236054728730),(1337,109411771653779054783848495),(1338,3416427),(1339,1121528813870399702),(1340,13577366650333239574576),(1341,7084252354570109820987),(1342,118211594215559),(1343,8412710711340798935190),(1344,100615380688935),(1345,7084387452663326171179),(1346,874060931337305936670510252112),(1347,1094477526070509718),(1348,106114751766688),(1349,1121529913381675177),(1350,1094495120471548054),(1351,118211594494102),(1352,309519165923789295375412879389),(1353,106114617294891),(1354,16644980966),(1355,29319808829410534100279318),(1356,10551929440923711389721),(1357,27808651491856696322809878),(1358,1914091971287842864),(1359,1292566082363932698),(1360,73752592532275843088703636),(1361,34155733486843123370377230),(1362,13356005721448725102666),(1363,109412682498185),(1364,1121528813870252208),(1365,106115489833113),(1366,66498926925102680015872140),(1367,8892384613399460028624),(1368,1089998115900416169),(1369,136349643333656),(1370,29319698112917294823981070),(1371,10551803340134145040406),(1372,12765709902292852490266),(1373,1562802403186245664),(1374,29319845736440270149648410),(1375,1589814654229102662),(1376,29319698112943136233275424),(1377,54837267154132689459542323985201561671),(1378,29319698112917294823981078),(1379,13577312604388730871887),(1380,1044962120432017543),(1381,1085494518957400233),(1382,12987052816778052313120),(1383,616566985831122729758635704488),(1384,12953395360),(1385,1089990971155439762),(1386,34155991763780352463994912),(1387,130872971751863002314694698),(1388,1035925232752582790),(1389,106115422724249),(1390,720660063086346375),(1391,1121528814205984976),(1392,309517654212968340240143351840),(1393,309517654397557380915957006361),(1394,1035946675981140168),(1395,12953452697),(1396,118761685926023),(1397,5050916748228279694518374927663136),(1398,2535566147130843000300927109513230),(1399,1508768004824694864),(1400,109413689245831),(1401,13356163207),(1402,126457260597431),(1403,564555972912010376477129392262),(1404,1035928531555958952),(1405,1562802403186180128),(1406,136904701575337),(1407,1121523315976364201),(1408,37783212016548400826384464),(1409,132506722107585),(1410,1044962122311319752),(1411,1121530463808970968),(1412,72846340947973834312122568),(1413,1855536378965262368),(1414,94904624852840169098043423),(1415,1080992019110232231),(1416,12765561280205473407007),(1417,74961333870937287085834423),(1418,9187514494833447813320),(1419,106695673542787255820214286),(1420,119861331779735),(1421,1630361895557636173),(1422,5050891977944949590663210627096607),(1423,8117414157133615824923),(1424,1121528813870399686),(1425,75264524655623515829674192),(1426,12282150963),(1427,100617260769449),(1428,1040449725516660871),(1429,106114684551229),(1430,106113609998385),(1431,13023964301730452537376),(1432,1121528813870096557),(1433,114856845130850747745271857),(1434,60147454136610015368790030),(1435,34156139369251542462447686),(1436,2434149150677748454006948261855266),(1437,118761685827607),(1438,792729753094414482),(1439,827009236169938983353821290570),(1440,13577366650333239771216),(1441,9187564043226314358984),(1442,118761685434451),(1443,16711876725),(1444,34155991687204313848217632),(1445,12765709898993713274909),(1446,544757697290793403921059741836),(1447,118211594018951),(1448,134706416525492),(1449,827042477460455760500823244872),(1450,136905439903924),(1451,1932097572630626384),(1452,37783211944482009621430304),(1453,106115489964192),(1454,132506654941360),(1455,11806461196059701379097),(1456,14020088509751939129436),(1457,118761684885575),(1458,104580053358429769665429575),(1459,37783396411922745173442592),(1460,8929206035155875692742),(1461,1085494518957662409),(1462,1558361475721682970),(1463,1121523315976626377),(1464,134706416484541),(1465,132506990485680),(1466,127008761258150),(1467,136355683467292),(1468,1040455773166428295),(1469,1040450275608019079),(1470,29319845686869884500394006),(1471,127558852821063),(1472,127008760471623),(1473,8929264583050610270409),(1474,1085496168560591049),(1475,75264561576132710451806408),(1476,133603213631654),(1477,972895730300936330),(1478,16174817437),(1479,14020646961053199835196),(1480,2150183021712667094620374800023562),(1481,819708464737247286),(1482,1589839395187032124),(1483,37782916796570231252451357),(1484,309514329630138468605683433504),(1485,5050854819189338533401534304747552),(1486,75264524628591471362441389),(1487,1121521666105204940),(1488,1040450275608289415),(1489,5050854819189338528897934677377056),(1490,1044962122311344342),(1491,14020088505352482938909),(1492,136905372786904),(1493,136905372664009),(1494,11585037196439035723823),(1495,114857140314784724117102651),(1496,8486371572000851640494),(1497,616567288431679148076333121704),(1498,12953551005),(1499,100059182391311),(1500,11806479192865622130720),(1501,8597223188624259342486),(1502,9187518998982964994201),(1503,4464548965583463874585),(1504,16711876713),(1505,11806479192865622065184),(1506,123615100291544634567647238),(1507,11806479192865420779552),(1508,11806479223652350337056),(1509,114859759342597481028821024),(1510,117269494144196338226946082),(1511,122407096840658888262115334),(1512,11806208973589042167833),(1513,122105197422654854925770786),(1514,8929251052458102587560),(1515,132506722107567),(1516,96768768655495),(1517,132502896590990),(1518,1085496714558021774),(1519,4888632701115736227271632616808479),(1520,282280555164973319511150526504),(1521,1044962122311000233),(1522,1085496716772638891),(1523,29319845736440270149992480),(1524,34155733468823776722681870),(1525,100059182276633),(1526,8117409665079062012051),(1527,106115020095645),(1528,7121294492848293650486),(1529,1049465169229701254),(1530,1080963972637270070),(1531,1040428282691272873),(1532,7121294495598012334134),(1533,1855536378965327904),(1534,136355549724784),(1535,10551947455322220896270),(1536,11142657661718971670542),(1537,73148055835491134084399250),(1538,98416425255046),(1539,599232499111764944048062873743),(1540,1035946125889290374),(1541,8486488680432355401862),(1542,16616688737389691836617105506075492358),(1543,70730278001252019729547402),(1544,127005875363990),(1545,788210208669253766),(1546,32644945066125572801159182),(1547,981886983817895994),(1548,1876088),(1549,132504104689837),(1550,128107534688406),(1551,127008760782983),(1552,972895729025728659),(1553,1121528813870399654),(1554,12953534633),(1555,11585118260682304167978),(1556,15436529742),(1557,15436529760),(1558,131956831862896),(1559,15436791990),(1560,133056612319338),(1561,1080966175620202523),(1562,12987070831177165439005),(1563,160949132097932079029763121166),(1564,119861130215514),(1565,7674638253419138211976),(1566,12322934001327489499150),(1567,864753256096997423),(1568,14362140768),(1569,105557411618831),(1570,1089968428347703360),(1571,1089970077414260850),(1572,8412584591307564245127),(1573,73147133340642768407642226),(1574,68915892971992665942253714),(1575,579413066993516285054074077322),(1576,837768498281513018),(1577,8412526042313250930856),(1578,98967590600734),(1579,106115489988761),(1580,56826413423925238221193362),(1581,864790096045736000),(1582,1085496168627437740),(1583,1094503917638443174),(1584,127008760971335),(1585,6862977020473640075402),(1586,1053911039865626654),(1587,337600154893825395965398738103521432043551),(1588,9150566928848098377817),(1589,73148646153818941439819930),(1590,68915893012527261007716505),(1591,12322906976431257542726),(1592,12322906976431257542670),(1593,8966153565944704819334),(1594,968374537145409671),(1595,8412584596254762442891),(1596,56826413423925238221193367),(1597,106115422920864),(1598,102816149790859),(1599,7969961829223346929810),(1600,127558852501670),(1601,96768768532615),(1602,1085466478122491934),(1603,1121530463741853863),(1604,75264561576132711256850599),(1605,824256600223375531),(1606,12987016787981905813536),(1607,132503232192542),(1608,7969898751338826875028),(1609,1121528814205984944),(1610,981843547941068830),(1611,12765628834750780792858),(1612,132506453704913),(1613,132506789003294),(1614,58829979607070),(1615,599232500292505206097327055048),(1616,52174511276858908223245567086349860904),(1617,13355929156955920621615),(1618,14362140702),(1619,119853277749278),(1620,1121523315976298665),(1621,39216688545572550453213186462837874828),(1622,118761685573767),(1623,74962293182682366792278184),(1624,1053910488633172043),(1625,1089987120784113843),(1626,134704335896755),(1627,869287097260015640),(1628,134702456807590),(1629,64986515114354246910296094),(1630,1049465171511795922),(1631,1089954680358510679),(1632,12953551023),(1633,96768768655499),(1634,1089973376687440038),(1635,869298643206905886),(1636,15435980830),(1637,15772074014),(1638,15771574302),(1639,34155733464320175283372063),(1640,309514329630138468605683433501),(1641,1121528814071316649),(1642,106115422748829),(1643,68916778568844335562039350),(1644,869294795721678902),(1645,7969808679346547925128),(1646,12987016787981637378080),(1647,279803768576604378913216659487),(1648,119311374590104),(1649,128106460790951),(1650,13577312602189237706800),(1651,39881586435295807091552891072135028760),(1652,106113676853276),(1653,9187347844052028727449),(1654,326709956077943256227620933399447234412575),(1655,1035946121862627411),(1656,599232499111751435999570624679),(1657,599232499222458924238951006376),(1658,16175112368),(1659,103916131229846),(1660,1085497264380846223),(1661,8486475169636828758150),(1662,309519165923789313519502458912),(1663,9187577558970112794791),(1665,9187577558970112794774),(1666,16242204843),(1667,9150666051479267508390),(1668,136904768463029),(1669,1121523862846480534),(1670,1053967119656853683),(1671,564555066033151200969620537478),(1672,8412584591307564245134),(1673,69521647212432485109850214),(1674,1116991675178483832),(1675,16242098272),(1676,12765628834200420999194),(1677,13355924648408021327914),(1678,1049431082355728518),(1679,68915893012529460567990440),(1680,8412584595156257628333),(1681,118209782366361),(1682,124806650757288),(1683,8412557571359201657000),(1685,8412526040113757872262),(1686,106115422871725),(1687,134706416476340),(1688,9150566931049000927325),(1689,106115489980585),(1690,6899902007426614665270),(1691,1012654900665982928595003260938),(1692,106115422748702),(1693,1914091971019407408),(1695,8412584595156257628337),(1696,106115489988765),(1697,41376602678799061265625369024492331040),(1698,18777373889419200718953653516160606242),(1700,102816082665614),(1701,12282093703),(1702,16711819465),(1703,96218677297291),(1704,824254950485901447),(1705,792729753094504587),(1706,1040432130981970059),(1707,968374535332282392),(1708,132502896558222),(1709,118209782366355),(1710,127005875388591),(1711,8523422685585472848022),(1712,16643842078),(1713,15436029982),(1714,1121529364296925353),(1715,118209782268039),(1716,16643940382),(1717,16308322334),(1718,7651278878),(1719,1121529363625836713),(1720,1053941280395296874),(1721,1026919682631098536),(1722,98967590600782),(1723,100617462005907),(1724,981870484633411611),(1725,86446239585456102966550542),(1726,75264524642109965081100456),(1727,119853948862539),(1728,264946977058585753522872246294),(1729,96768768655403),(1730,16242229430),(1731,98967590600800),(1732,85768014356507),(1733,6862891406993494630427),(1734,136354072518746),(1735,225322920576877649162462814222),(1736,1035926881885814886),(1738,13023757126250176700438),(1739,279803768724178316658479456278),(1740,12322780866295170981919),(1741,6442835983),(1742,11806425149670160719904),(1743,11806208974138932191257),(1744,83022188437600),(1745,1621361843598065703),(1746,23878056036510077672480790),(1747,109412398870107956040917039),(1748,27808651491857247890653210),(1749,1067467472507240590),(1750,136905439977641),(1751,86441553765684210439553055),(1752,117660629778465),(1753,122408351372412926619615298),(1754,123315045737123898500644930),(1755,111234162421339913628229664),(1756,8929061901823508865193),(1757,6936696433977169445003),(1758,1288112508703596570),(1759,1414224295198343194),(1760,1058442681200525451),(1761,2069018727022511956627962493747206),(1762,136905574195431),(1763,75264524655624065786445995),(1764,1418650926796947470),(1765,96768768655375),(1766,106115020071065),(1767,170157800778040553344717729201773397532706),(1768,15200626076827052007456),(1769,106115489980573),(1770,1103485825038254236),(1771,86742825904327642453377050),(1772,13577312604388663779376),(1773,16644980950),(1775,69293027771475730904177011535785713690),(1776,2434136767347830231678982132613144),(1777,104576031414278396255363103),(1778,9187564041576107081901),(1779,18136064199188913963876366),(1780,136355548913776),(1781,127005875372207),(1782,96768164479022),(1783,1080962878159519856),(1784,1085482420906836129),(1785,136903694655667),(1786,9187527987483609186358),(1787,1121523314097201318),(1788,1103503417291497651),(1790,1089956879381831773),(1792,10551893420373096783894),(1793,8043649714780571410522),(1794,100617059377294),(1795,136355683434520),(1796,136128068075627420567365118791552516448262),(1797,15435980896),(1798,864753254150823951),(1799,104576695564622343550132250),(1800,8855419025868774957083),(1802,123314123386407213708361757),(1803,309517351944682983435171766286),(1805,16241361017),(1806,16241336416),(1807,15975236178043704958998),(1808,136351656935452),(1810,20771215915288153484462613428554760226),(1811,8928926761944420720733),(1812,6863008500583537827867),(1813,8117490718327281238164),(1814,6678442016945168629896),(1815,100615112966278),(1816,126456320155706),(1817,37782510941182860168790047),(1818,1035946125889560726),(1819,1116958682648125499),(1820,42885316059195),(1821,23878388113937700028153887),(1822,195614173281016867888986054670),(1823,16644980814),(1824,53332555817038),(1825,136354073067610),(1826,106392187177829395190956064),(1827,37783396411922195417628704),(1828,1094492919233421465),(1829,14020088505350335438901),(1830,52780920709179),(1831,9187451442787652133043),(1832,11843318655411913613344),(1833,8412526040113757782044),(1834,539769061058762446553242501160),(1835,1053962166686457949),(1836,126456723087424),(1837,136354878455872),(1838,7084252339176946802719),(1839,7084252339178893434944),(1840,10293733599277256081474),(1842,1562817797959811164),(1843,1026919682966642856),(1844,12214755358),(1845,16241836062),(1846,15436529779),(1847,6862891410292029530143),(1848,131956831314032),(1849,10551803340134145040398),(1850,133057014972528),(1851,128655075205226),(1852,8117553796212875042955),(1853,8892353066758370107560),(1854,29319808793381737081315342),(1855,16242229326),(1858,8855491099955487432747),(1859,16644489340),(1860,106115422855328),(1861,16174817433),(1863,102258474082319),(1865,39880551940788483683794306196148846623),(1866,128658296430698),(1867,4868231438084531699681922143084576),(1868,10551974491763392094230),(1870,136351924568119),(1871,136351925583930),(1872,7140002438857960309933614586658840),(1874,15200680128819680215100),(1877,864774697848676383),(1878,83569393803297),(1879,136355549462640),(1880,126456052252696),(1881,981883686357368922),(1882,702645111263338527),(1883,85772108308513),(1885,9150566947541339070491),(1886,9150422813660022513722),(1889,1116978477548707933),(1891,1080949679992873053),(1892,869293696008650864),(1893,1089970077414260857),(1895,12953395357),(1896,1121499123834822825),(1897,106394622792095407274688544),(1898,126458468679770),(1899,15436791932),(1900,136354073329754),(1902,131957099700302),(1903,1089975026156232870),(1904,14020606488578863251516),(1906,708159734268174703672722456607),(1907,264946977058585738679398121486),(1909,1121528813870252225),(1912,12953428125),(1915,810746350761476216),(1917,36225235859035640898850823213917921302),(1918,15436914809),(1919,9150620987442293211304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x339c58e859319d9 0x2ac4272804917be 0x6845bb4ced810e 0x339c58e859319da) (w 0x2ac402484e517be 0x2e042e24087810e 0x25dc38b8767085a 0x22421d82750d8a)) (q (w 0x1396145897d1c7e 0x1efc3da897f18cd 0x348c2fa84a292fb 0x3a2c4be4b1d821a) (w 0x2ea402486450c8e 0x381a4bec0870956 0x12ac5d480491d16 0x1e924bec97d010e))) (q (q (w 0x18fc77881b310ce 0x19143e18ab31562 0x219e02480870956 0xc440788d970f61) (w 0x1e7c2808047057a 0x1f1c3e088671d6a 0x1ee43d187af0f56 0x164a433c97d0092)) (q (w 0x164e3228ab119d6 0xe0c1bf82631ba9 0x12ac31f8ab3836a 0x2dde04388670b26) (w 0x128c09b847b01dd 0x376c077c10d1a46 0x164c3228b77036a 0x11ee04384ab10ce)))) (q (q (q (w 0x18fc6738ceb1565 0x21c255804915fa 0x339a2c9c47b12fa 0x1244be847b184a) (w 0x1e6c314865490cf 0x34541148ad70b36 0x35c4628884d1bde 0xe0c1a1828b056a)) (q (w 0x3bc40da8dcd1556 0x256415b88a49567 0x24045488892856f 0x12c447c88fb0fae) (w 0x6d455980ef056e 0x25f404384ab10ce 0x3312043c59308f6 0x32da077ca4b1912))) (q (q (w 0x309457c82bd008e 0x1ebc3d587c712fe 0x2be215bc7b90f46 0xabc636836b05e2) (w 0x6d41c1837f056a 0x1241378a4b056e 0x43471a42b7810e 0x12c601b820488f7)) (q (w 0xc4c22a82170271 0x1ef209cc10d0946 0x21c02487c50c22 0x3bf43c242b7856e) (w 0x75c15a850e8b27 0x33c4662450f83b2 0x191454a47a395f2 0x1ee630b87c28f5f))))) (q (q (q (q (w 0x2be455583671dfd 0x37341c182b519d6 0x3bda433c1b104de 0x9bc57c82cd0b26) (w 0xadc04388668b27 0x11ec65a863e90cf 0x164a23dcaf90996 0x6d41bf838304c6)) (q (w 0x21c43381b50a1e 0xbc41bf4593856e 0x6d42878af90f46 0x9bc15b859310ce) (w 0x2a2c6754087810e 0xc4c0fc8784856f 0x28240868d231c92 0x1e8440182b71de2))) (q (q (w 0x36a215bc0870092 0x191c3fe8d89193a 0x14041a88645100e 0x201c11482b70f92) (w 0x21c3f9880f0c8a 0x143e2658bbc856f 0x202c28786190ff5 0x1e8415b880b1ad2)) (q (w 0x56215bc0870092 0x4e423d4159810e 0x35844028ca50996 0x1243d0826f02b2) (w 0x4e604382b7100a 0x201409c86171015 0x23a2043c087056e 0x4e630c894f199e)))) (q (q (q (w 0x56655b896d0fb1 0x21c15bc35f1769 0x12ac4d988fe88f7 0x10ec6cb8a8501e2) (w 0x1f042cd87b11d42 0x1efc32481e30bf6 0x1e7c28080870c9a 0x11ee02487c708f6)) (q (w 0x11ec3de86490f71 0x11ee04380490f8a 0x1bd42ab828b15a9 0x23642808d5f11e6) (w 0x4e448088fb1d26 0x143c0438adb148e 0x348c6908d5e8273 0x21c60c8ddb021a))) (q (q (w 0x192460c8e8b0272 0x21a09cc08708f6 0x3b4457345938c92 0x21c13787471766) (w 0x4e423d8593152a 0x66c66a8eb48273 0xd747688e5288f7 0x292c1bf838306b6)) (q (w 0x2b6c3f3459395b6 0x66c0d0847b0b26 0x1f0a09cc0870272 0x4e4043860f0c92) (w 0x794272447b8092 0x357c1898c1b0dea 0x183c6ed8933021a 0x189423d864903c6)))))) (q (q (q (q (q (w 0x1396043864d0272 0x164e0fc821d0a9d 0x1394137879d15cd 0x2b4223dc08708f6) (w 0x11ec54a45fb836a 0x4e609c862509ca 0x34e223dc7dd1ca5 0x21c09c87a1036a)) (q (w 0x127426840498092 0x2994486408788fe 0x1f7c30e87d68273 0x16dc20d8daa88ff) (w 0x184444e44e58b72 0x29c1ee80428b6f 0xd9c51743dd8142 0x1e7e10f8d1c8e8f))) (q (q (w 0x10323dcc2b51d91 0x249c689406980d2 0x224e0ec8d6e90cf 0x29020bbc57502ed) (w 0x14b459c48ff99ea 0x16a629785a892fb 0x16b22d5c52f0b55 0x72c0e745ad8a5e)) (q (w 0x11e0d08046839f 0x296a3d9c1cd0f65 0x77c5ce497f837a 0x28be0ef8de49367) (w 0x1dba520ca4b1911 0x33d43f7476f9496 0x28b667a8a2c8fdf 0x2a5a517c2b3145d)))) (q (q (q (w 0x68473e4a478342 0x2d3c0188c0294b7 0x2a461308d729517 0x2a5e1888cb31c69) (w 0x1f6a559c59b1235 0xd6c6234adb8366 0xd946c34ae786ba 0x2dde1b28d149673)) (q (w 0x3bdc007801315ed 0x18941ad8ed115ef 0x2d525c0c2631496 0x18f25cec1d9043a) (w 0x5de17882f902ee 0x15621d6c3ad1211 0x6cc1b545598b36 0x2ef616881c49767))) (q (q (w 0x219a5efc1fd1a0d 0x15ec47f45598ab2 0x14cc356837e8af7 0xe247fc2a317be) (w 0x17cc1874c038552 0x319e2788514984b 0x2512595c2a91655 0x15646b84c898c22)) (q (w 0xa2c151829d06ca 0x2dda2acc38306fe 0xe0c1bf82a3053a 0x27de1b389f696ef) (w 0x286c5348caf0af5 0x8644c94a698556 0x29a41b38c5d0af6 0x192401c82ab1436))))) (q (q (q (q (w 0x6743ed4a698c8a 0x24643088920993b 0x2cea657c0390092 0x192454a4b3b874e) (w 0x15742ad89e89967 0x242427889188abb 0x24624f4ca650c8e 0x194c1a781d31b66)) (q (w 0x189c2b0855f0caa 0x184449288cd106e 0x191c484455f935a 0x189e5d384f70ac3) (w 0xe44d6c22915ad 0xd0c1b2886715af 0x189c3ef81b306fe 0x22742af85c10ee6))) (q (q (w 0x157e145859b0c22 0xa2c1a889ad1805 0x15641a18ad68c4f 0x189c3ef81b306fe) (w 0x157c3cd8797149e 0x184449e889d0516 0x30d40da89668ab3 0x6cc0cd87df1232)) (q (w 0xd0c4f487991392 0x24f42ac838306fa 0x2a546598611128a 0x1564308893e8ab3) (w 0x2e9c3238d308ab3 0x3b0c769455f8fce 0x2482313c9210336 0x6d431348299052)))) (q (q (q (w 0x203415480f88c4f 0x1f9c1a886270706 0x1e644e4879b0cde 0x25444a5859b0abe) (w 0x369a07cc959114a 0x26b43ae87731bb2 0x2ddc1a1828b0072 0x22940d9837f0706)) (q (w 0x3e44ac89510b36 0x2a542ac89431296 0x184448c40f99966 0x3e63d780f88ab3) (w 0x157e01c80491245 0xdf2313c1d91b71 0x24823d7c367053a 0x3872433c0390092))) (q (q (w 0x37aa4b3c0390092 0x78c4b38bdf0b26 0x1a624d6c0f90c9a 0x13dc0a680d781ae) (w 0x269c45187e5156e 0x386c0f1860f199a 0x1ab46088cc501e2 0x78c2ca864b0506)) (q (w 0x259c0fe8bdf0a66 0x3e44d68ab10336 0x1b7c3238a50934f 0x225c3ff891b028a) (w 0x51419849ad8fb6 0x26b256bc35113d3 0x191432480390092 0xe4024891d134e))))))) (q (q (q (q (q (q (w 0x2dde01c80491246 0x37ac2f982a31a0d 0x2ddc5d3c1fd061e 0x24724d3c0f9134e) (w 0x1243228923135a 0x26b64b386490072 0x269c4d688ff0705 0xade15b88ff81f2)) (q (w 0x3b2a4d3c1b311fd 0x269c558837f06ca 0x23fc77882b701f2 0x26b659c837e856f) (w 0x1244d38ad11de2 0x37aa47fc8ff0072 0xaa414149a78546 0x269c5ef81e30b2a))) (q (q (w 0x2e9c15b49a783fa 0xade43380f911fe 0xadc5d380f9134e 0x12ac5a240f981f2) (w 0x1d1e3a389ac856f 0x36a2433c96710cd 0x28e411483511afe 0x1f6c48d890314a2)) (q (w 0x12444b855f0ffe 0xc0f8455f8072 0x6f433986cb0d62 0x14ac2978ca28007) (w 0x94417082090006 0x2694586833304ee 0x19142af40038452 0x29d43618002837b)))) (q (q (q (w 0x82634c869d13c2 0x6f2170c1b30379 0x55c10441bd8c8e 0xb843a381bc8413) (w 0x5c432380390092 0x219c3228caf0c92 0x58c1a041bd81f2 0x9bc5348a9485c3)) (q (w 0xaac6f580f9037a 0x2be207cc0f9037a 0x1cc21241bd964e 0x32344ee8c9680e7) (w 0x1f7a295c14d09e6 0x36ba297c805156e 0x356a2afc0890412 0x183c490474785a2))) (q (q (w 0xb441648c4c90cf 0x23fe0fe830f1bd6 0x356a4b3c1f31985 0x22c6e049a785aa) (w 0x29a61548dea935b 0x1fd2507c10f141d 0x6da593ceab1d5a 0x2dde05480a500d6)) (q (w 0x5ee054817b0149 0x9c61388e0d04ed 0x358a5d3c34b1145 0x13c42b04c03834e) (w 0x16dc1a5861116ce 0x2a5472c8c031912 0x31ba2b0c0f91966 0x26041bb45b78876))))) (q (q (q (q (w 0x300e378898a9303 0x300a436c86d0b89 0x146443687410c5e 0x19ac4c5462f852a) (w 0xa5431686310b8a 0x37c0d781329807 0x322672e87f4989b 0x40c233811910b5)) (q (w 0x24390868508a2 0x266400d80b70cce 0x1d04223898712da 0x216e0ab8515157a) (w 0x22ba55ec1af0305 0x69c3e44ca39cbe 0x1fe2644cc890356 0x2012657c8ab034e))) (q (q (w 0x1c2a65bc8b7034e 0x22aa666c81f034e 0x333e45c88af1a32 0xfd454a86451295) (w 0x21ac49a88d512b2 0x22fc65988a512a2 0xdd2435c56101f2 0xbcc0c54cd59c96)) (q (w 0x1d044c3896e99cf 0x211c42d851501e2 0x203448888a511aa 0xd1c1a2855c90b7) (w 0x30222aec3770b8a 0x1cd407889db16da 0x33ae21d8c8d16fa 0xfb403382411295)))) (q (q (q (w 0x1ac22384e307ca 0x1cd407889db1812 0x19e4758519158a 0x1b9c34e8a4f0ab9) (w 0x2f446a2455d92c2 0x26d40534ced897a 0x1f1408681af094e 0x1574145806b19da)) (q (w 0x235442389610dce 0x23ac21d8943126a 0x3cc26049b58956 0x1a9437f87250cce) (w 0x21425383bb077a 0x26d44b7899901e2 0x235442380670956 0x11407c88bf126a))) (q (q (w 0x13bc21d89430c3a 0x33ac27987e709da 0x21ac40688eb02ae 0x254465988a5132e) (w 0x21ac04585611222 0x2a52033ca950c8e 0x19c3b28997134e 0x33ac47540678ac2)) (q (w 0x4fc4cb8911101a 0x19e2b0895100ce 0x2562392c77b18dd 0x1584488806709e2) (w 0x19c3238a9480cf 0x1dee0d3880c80cf 0x3e42b088bf00ce 0x121e243818a80cf)))))) (q (q (q (q (q (w 0x11941cd847519f5 0x15860d780a688eb 0x2f6a435c0f119dd 0x184448449438116) (w 0x11d623a8c08936b 0x13c45edc34b16cd 0x259e15389669967 0x1d0a675cbc91b9d)) (q (w 0x11f4572474381a6 0x323c0d38c5a99db 0x200c0d388b4991f 0x1b7459283309007) (w 0x2a2e0068a8a964b 0x4a677c28b1985 0x17224facd1113ea 0x302a678c5350a6e))) (q (q (w 0x19bc1994c0b821e 0x262c14a89ea99f7 0x298c03084e893d7 0x440648c0e9a03) (w 0x344e1458d82981f 0x2ca232ec2230cb9 0x181c31f4d1581e2 0x34862b48ba49a3b)) (q (w 0x153c694c21519a5 0x29e2698cd7d0ad2 0x24bc1d24d39965a 0xdce33583729a7b) (w 0x2212335c725192d 0x222c44187cf0dbe 0x23b464b89128e4b 0x4e44854d45929a)))) (q (q (q (w 0x28946a284df0273 0x83c3514d478f26 0x2f2c12585310e3a 0x195c23584511786) (w 0xb4253453186ea 0x2c8c39440318062 0xc52351ccf10c8a 0x128c25385f50a4e)) (q (w 0x209c6c0882e8e3b 0x3c4088870b002e 0x17d465683148e53 0x191439484a31422) (w 0x55c26f472988de 0x18063008cbc9423 0x2efc4758643072a 0x237445587b10696))) (q (q (w 0xd2c5df4d6189d6 0x22e44a587bf1ac7 0x2ccc4d54d6f9236 0x2cce1a586e70f22) (w 0x287c4ed8b6518dd 0x2c8c0a54b6587da 0x52e678887513de 0x1fd44068d630f41)) (q (w 0x8a46c74d838ffe 0x220c30f893c9b13 0x21e430f89089b27 0x180659186009b57) (w 0x32cc59983051111 0x325c50b89db142a 0x252a599c1571b02 0x2ccc6dcc8830c2a))))) (q (q (q (q (w 0x18043228a0d1c86 0x13ac6788aaf0296 0x5d446d414b8c8a 0x5d448d4b3391ba) (w 0x28345998e431b02 0x11dc25180f11a3a 0x52c21884190a12 0x23720a5c64509d6)) (q (w 0x69c50a4b33995e 0x69c45c4caf942e 0x69c4574dc19236 0x326e6578c9a9b9f) (w 0x19146788aaf0c02 0x55c33546018296 0x19ac6e789028cd7 0xe9c68e8a0d1b82))) (q (q (w 0x106428484770942 0x52c59986010862 0x28ba0a5c64509d6 0x32f462a860188ee) (w 0x360c59185750246 0x33c45578b1d09d6 0x358c3da4a0d8c8a 0x32be4818911115e)) (q (w 0x1c746b780f11b02 0x4a38ecb1d0c8a 0x15d40918cbd0c02 0x1ca46b0871d1646) (w 0x33c45578b1d09d6 0x18060a58a0d0c8a 0x2c9c45881a30f6d 0x52c58e8a0d0c02)))) (q (q (q (w 0x19ac5998d608c03 0x2c1c6b78d83195e 0x128c57283a7021a 0x142423b84830942) (w 0x180421884190886 0x52e32284eb0296 0x10c428482ad0f19 0x36bc28b84770072)) (q (w 0x3c44c387350946 0x2c4454d873113b6 0x244c46083ed034e 0x248c407894d11da) (w 0x19142758b8d0296 0x2d94585414b8a16 0x120e5b28ea48887 0xc14300c0b50d95))) (q (q (w 0xcc4107829705be 0x19bc5e1837512da 0x3b843cd86f1130e 0x236c45581570696) (w 0x1c763fc88df11ce 0xd2c58889d914c9 0x240c48d8d7f0ffe 0x22ea394c8b1123a)) (q (w 0x1cc418286f11772 0x20244428d811622 0x28361f684430876 0x32342cd8a851c85) (w 0x2836506890d0876 0x2a6e078872f1649 0x55c6c08b110696 0x110c21d88091176)))))))) (q (q (q (q (q (q (q (w 0xd2c5ca4b0b87da 0x24344578c8d0b36 0x351a506ca0d1616 0x2df439b80f1168a) (w 0x55c1a5843b191a 0x201c48588b9128e 0x1ca42e9871d141a 0x10ec2414a0d8c8a)) (q (w 0x120e1a581a71012 0xf0c1a6853f12f9 0x18cc532824b0422 0x1e4453c84930b12) (w 0x19ac527876d0e6a 0x10ec2cd872d13b6 0x1fd445d881d1622 0x1ff2108c3ed0906))) (q (q (w 0x370440344839b9e 0x2ccc24182110c67 0x19142758729141a 0x69c40742118296) (w 0x254c460843b0886 0x248c4a688ed1226 0x52c32284eb0422 0x2a1407c8e428423)) (q (w 0x145c221890d0b36 0x276c2238a10941b 0x145c07887350946 0x2b446ba4a8582ea) (w 0x2c2e77881b317de 0x162403e8a930071 0x261c3b689991b5e 0x166c58887310e5a)))) (q (q (q (w 0x240c48d8d7f0ffe 0xaa40534a93923a 0x142403e80390842 0x261c23b89991b5e) (w 0x2c4407887310946 0x10ec40481b31b02 0x13ac22183ed0862 0x10ec5064b458a16)) (q (w 0x28362758b45121a 0x242c4a3843b1509 0x2c2c5498a0d100e 0x2836285864509d6) (w 0x35d40bfc03f02fd 0x6943d88dcd1de2 0x2a160cd88dd0ff2 0x170c585cb2d14c9))) (q (q (w 0x2cb62cd87670f22 0x29cc5328b2b0071 0x1cb44ed876d0f22 0x35fc3ff859b1622) (w 0x2cae48e89031236 0x1f046e687b90705 0x1ee60cd8809034a 0x1ee421d8b651659)) (q (w 0x2b447594b458336 0x6943da8dcd1de2 0x2d160cd8b450ffa 0x3734778817f1ae1) (w 0x2d1440381a50f7e 0x28340cd8a851656 0x5fe285864509d6 0x37347788ad11099))))) (q (q (q (q (w 0x66c40781a50f8e 0x244c4a9843b0886 0x5fc491894d11da 0x1914275814b0422) (w 0x1e2431b414b8a16 0x145442d8739064e 0x12e42358b2305fe 0x111c38d8cbd18fe)) (q (w 0x122c64b84dd02a2 0x10cc1f688990ba6 0x10c45578557086e 0x227c3f981a70886) (w 0x13ac44b88951122 0x52c3d586451136 0x15cc351417f8c92 0x276c39a85151d7a))) (q (q (w 0x2abc40d804502fe 0x1fcc0d384430862 0x191444f81af1136 0x13ac44b88951122) (w 0x846285814b0c92 0x15d45178123001d 0x111c23b8be71d7a 0x10c455783ed15d2)) (q (w 0x13ac448889f0886 0x1a8e32486451136 0x32f44378b231d39 0x226c557845d08de) (w 0x842237c6450c92 0x10c423781af0d46 0x142c3f981a70886 0x2244322889f111a)))) (q (q (q (w 0x13ac3248897112a 0x46c28a42118296 0x261c39a83791c02 0x1cc44ed80390de2) (w 0x9c0bf828b055a 0x11bc44d8aaf0f56 0x1fcc0d384430862 0x223403580450422)) (q (w 0x22544488645113e 0x52c32484eb112e 0x2c8c452417f8a16 0x226c30f8615113a) (w 0x1a8c0bf881a8423 0x11bc108886f163a 0x1fcc0d384430862 0x224444a84eb111a))) (q (q (w 0x52c44b8645113e 0x5fe2858b8d0c92 0x29e453283711119 0x66c3b38791165a) (w 0x228421d844316ca 0x224444f88a702fe 0x13ac0a58897112a 0x248a0a5c6490c8a)) (q (w 0x67c3ec417f8e52 0x8a401c44438ffa 0x28b46d482ad08df 0x1ffc20c834b02ae) (w 0x240c48d88b11afe 0x11f427585091246 0x52c32284eb02fe 0x5341a88da882ff)))))) (q (q (q (q (q (w 0x2e3428546a387da 0x237239cc17f0e53 0x13ac39c89231526 0x237239cc17f0c8a) (w 0x66c39489231656 0x1914275817f0e72 0x256426587c682ff 0x16242d683250646)) (q (w 0x294c1bc8d45065a 0xd1c1a286f113b6 0x145450287410e6a 0xc96425894d0956) (w 0xeac45d843b0a35 0x11ac2d088628b5b 0x1964107883f125a 0x2f2c5dc8a6507d6))) (q (q (w 0x166c3c7446b8696 0x16b423588bb14ca 0x1bc464b83ed09ba 0x1cd452989db0e82) (w 0x11ae28a87370f26 0x4e6457834b0271 0x10ec2d0cb570f31 0xeaa2d6c90d0272)) (q (w 0x23b446d88ab1666 0x22e46f187f48757 0x1bc44ed8bc3115e 0x1ce628a87410e6a) (w 0x132c6478e491935 0x191439c8b270566 0x12ac14583ab043a 0xfb40d383248e73)))) (q (q (q (w 0x253448988c1101e 0x28b414583ab0e72 0x191427585bd155e 0x106420183a10956) (w 0x5fc0a5847d0a12 0x23b4599871c864b 0x2c4465987f48757 0x1cd44ed83ed08d6)) (q (w 0x2dc298446b8a2a 0x25b4508834b0666 0x201c41d88b902ae 0x19bc4ed879308d6) (w 0x1cd439b86f1130e 0x2992235c5150e82 0x69c404843b0b42 0x10ec06e45318696))) (q (q (w 0x14c445d87f501bb 0x16b4235863307da 0x203c1f680dc88d7 0x3764a6891312a6) (w 0x122c19283ab08d6 0x12ac32285d309d6 0xdfa192c17f0296 0x1cdc3c98ee10686)) (q (w 0x3e46dc43ab8a2a 0x14c6394832488d7 0x12ac27581b30755 0xad405543ab8a16) (w 0x3bc46e68d75007e 0xeac0cd81a50f62 0x108420c850b0ff2 0x20221d5c47d0a12))))) (q (q (q (q (w 0x34e22d0c90d1bc6 0x168453281b30876 0x1cec527873513b6 0x12ac28a87370f26) (w 0x6cc05345ad89d6 0xe403e871d8552 0x201c4858daf1332 0x14543a089870b5a)) (q (w 0x29e22d6c4ab09d6 0x1cdc52787931616 0x1ee421d85130e76 0x132c23547298336) (w 0x1ca440381a50f7e 0x37425584eb0b5a 0x108419285310756 0x5fc28585090832))) (q (q (w 0x11f4255864509d6 0x149c18940dd8296 0xf7c2698b13021a 0xc96150803882ff) (w 0x3c416686611df6 0x18e42918e350bee 0x261c437817f1646 0x2f9c3a084470422)) (q (w 0x87444b81a70a2a 0x12ac2758aaf145a 0x52c44d895f08fa 0x191444f889507da) (w 0x3743f9888d1122 0x197414242118c92 0xe403e87350516 0x167c5518c8d0a36)))) (q (q (q (w 0x166c44b81a70876 0x22343f982111142 0x229c0a584ab09d6 0x191444f889507da) (w 0x84632480dd1122 0x226c4af82bb1459 0x374324814b0422 0x3a3c38e80388757)) (q (w 0x225c2108aa300fa 0xeac450850b0a12 0x227c4af83ed0422 0x37444d88951122) (w 0x13ac0a584ab08fa 0x1a8a06ec6490c8a 0x3dc4b2414b8452 0x182458342119b3e))) (q (q (w 0x11ae30f89448757 0x36ba269c4831205 0x142e01c86e712c2 0x146e19889b91771) (w 0xe2293c4190f19 0x277c50845318112 0x32c25245ad82ae 0x15d432144a5801a)) (q (w 0x124c1d384ce8cbb 0x294c5278c6f0b0a 0x10ec3c88797143e 0x133e1f68a650b36) (w 0x1c762cd8e65192d 0x1ca653289d9192d 0x365a39cccfb0f35 0x20223c6c1a501ee))))))) (q (q (q (q (q (q (w 0x2bec588478f98ca 0x2acc48e4797834e 0x206e07c8a168f73 0x243242dc59b14e5) (w 0x12a2431c8db0876 0x16844a3421b8436 0x26e61f68aa48b43 0x1ffa4eccc110071)) (q (w 0x2c424efc9031b5e 0x2652506c1a71576 0x67c3ff43b5876a 0x29ce64488b10fb6) (w 0x4d606f81070269 0x2a163fc843b1011 0x3742549cefd126d 0x263c45d4aa393b6))) (q (q (w 0x11ae235888a931f 0x2abe3218575159d 0x251c4048e1115d9 0x2aee51f86529567) (w 0x1fca574cbcb1799 0x7fc5ec4aed834e 0xacc15c8c509617 0x129c2238b34963b)) (q (w 0x4445434b238946 0x2bb444b4a878402 0x1db44dc4aed911a 0x10ec4a34b2b8e5a) (w 0x32341b88a78965b 0x1d6c52989c90ece 0xfc09e43718876 0x7d60fa8df6966b)))) (q (q (q (w 0x2d161db81ff0aa9 0x10bc21683ed1659 0x2d5e3dc8922965b 0x2d960b1815f104d) (w 0x21ba5cac9c91919 0x8f40e14bd98c3e 0x319623b8cec97df 0xe861d083a30a11)) (q (w 0x9ca1d1cbd91139 0x71a5ecc2951d1e 0x3c458b41c78482 0x2c5e21d8d97191a) (w 0x22e263fc0891dcd 0x24723e9c7d313da 0x24820d5c7e30356 0xb9c43d477b8ef6))) (q (q (w 0x32261f68b2285cf 0xc42647cc95100d 0x319464f4b199632 0x2552632c0dd15ca) (w 0x222264ac6150c36 0x32544438c9b8c1e 0x31d408781c2995f 0x20a440641c3862a)) (q (w 0x32ce0168d509053 0x3bda676c3ed0b11 0x2c642fb4cf1859a 0x30561f68c149633) (w 0x33ee3ef83511139 0x224444f89ed0fa1 0x33cc57c49ed912a 0xbc1034acf959e))))) (q (q (q (q (w 0x2be417a87a299e7 0x23e23d1cba90c7e 0x362a3bcc3ed0ef2 0x25f268ec19312da) (w 0x34e62e285c304ae 0x3516451864f121d 0x10ec5be8145028e 0x1f943e180f711d2)) (q (w 0x6cc0da891f1cd6 0x2a2a6a3c19b05fe 0x1afc4c54a8b805a 0xe0c45e46bf852a) (w 0x2f526a8c28b052a 0x69c48f4d6185f2 0xa5471d86be9ac7 0x387c3b946bf8112))) (q (q (w 0x35be36385c50616 0x35ba6c1c43b123d 0x6d46c18d510112 0x253c321855711d2) (w 0x361430284cb1752 0x35826a8cc9505fe 0x2bf41c1837f055e 0x132c31f82ff1b0a)) (q (w 0x66c4998c950c0a 0x354617f8e6b1aa2 0xe0c1bf829d1ac1 0x18fc17f8d8515fa) (w 0x6d464a86050996 0x35464998d510072 0x195a6b0c50112ad 0x5043be4d6f86ae)))) (q (q (q (w 0x64c0cb86630286 0x9b20a0c305062e 0x35bc4ab477d846a 0x358464687370f26) (w 0x23a40d787e5123e 0x253c0cd8d51117a 0x132c31f85f91752 0xbfc6c28c950c0a)) (q (w 0x2cee59d842c9adf 0xc6428089d50281 0x1ccc14f8cc28283 0x87c0638ce317aa) (w 0x34bc09d81370c82 0x129c5bd8d6f1266 0x2ea44a786bf0072 0x361430284cb0946))) (q (q (w 0x39ac6a888bd192a 0x18fa10fc8e905fe 0x132c10f813705f6 0x87e6b78c950c0a) (w 0x2bac1ba8e51129d 0x23a417f8d85192a 0x1f9417088a29b07 0xb861a183570696)) (q (w 0x58c1708df318f1 0xd2c3f288a3047a 0xd02170c34306ae 0x362e1b0823d1be6) (w 0x41c3998d6f1b75 0x3706302821f0216 0x14146e6c06b0309 0x370417c86410ade)))))) (q (q (q (q (q (w 0x362c4518175121e 0x41c39980f11266 0xe421d821f0216 0x36145d4894f0d7e) (w 0xbfc7358d51117a 0x132c6b780e911d2 0x243a6e0cc950c0a 0x4fc0b28b7d09e2)) (q (w 0x1ccc0788e6b1b82 0x10ec10f810b020e 0x18142658ba9129e 0x23a464a82ff1b0a) (w 0x169414b8a9c9b83 0x360c64681410e76 0x210c46989310a02 0x25220a0c8e90876))) (q (q (w 0xddc532828b135a 0x1d0439b86f10f26 0x1afc01c82e1191a 0x39ac6c28ba9129e) (w 0x42c083873311d2 0x132c6a888bd043e 0x169617f8c950c0a 0x28414f82a517a9)) (q (w 0x1ac0458185024e 0x13ac278890f02ca 0x5043f28dc10b4a 0x253c35f803905c2) (w 0x41c08587331752 0x23a46c28933043e 0x22f464a86050996 0xbfc7358d6f1aa2)))) (q (q (q (w 0x39aa0a0c957123e 0x354445e81411ac6 0x38944ab414185fe 0x10c428b8979097a) (w 0x1b9c39a85cf1b3e 0x25842b4828b0522 0x224700894f12e2 0x210c46989310d7e)) (q (w 0x23a417f8d85192a 0x1f0c0d1831b01ee 0x2ea210fc91f0282 0x324c2e7841b173e) (w 0x32544998569055a 0x39ac10f80390c0a 0x1f9210fc2ff1b0a 0x36c08e42e18316))) (q (q (w 0x19e442e86670076 0x21425c84bd0dfe 0x27244db89790102 0x1bac37789610d12) (w 0x68c18d80f70dce 0x1bfa2d2c2990876 0x297235fc4b9097a 0x20404282eb0162)) (q (w 0x261c34589b70242 0x3dc56285190e82 0x2a7641e895694bb 0x367c52e8d518d7e) (w 0x24c414b82990b4a 0x68c18d884311a6 0x247c21d81410f86 0x190a6b1c40311d2))))) (q (q (q (q (w 0x155c4e489790956 0x358c1bc8b490dde 0x1f0c0d1831b192a 0x23a448f843b0282) (w 0x68c5e08b489ac7 0x2a746cf4bc18876 0xa6442185a50d7e 0x24cc6b18b9f1782)) (q (w 0x1f0c18d891f0c0a 0x234c64a88e90282 0x168c5cd45a59262 0x2b1a2d1c83d1b6a) (w 0x287c5278b530812 0x102621d87350e76 0x101c2078aef16a5 0x1d4c2b38409191a))) (q (q (w 0x255a204c43b0e0a 0xa6421d8d9f0b46 0x2e7c5e088430346 0x247c4a786051266) (w 0x23a40a087c30636 0x168e49888d3192a 0x199c01d80b10239 0x26dc0c98081010a)) (q (w 0x1b9c37589610d12 0x169420486790b46 0x3dc3108843097a 0x2e7c5e082990346) (w 0x247c30289331ac6 0x23a40a087c30636 0x234c30f8c950c2a 0x1bc46cf411d929e)))) (q (q (q (w 0x47428c8a5d0e82 0x2e7c5e082970532 0x87c4a7843b1ac6 0x210c46989311266) (w 0xc6c4748605192a 0x247c0a087c30346 0xe0208ec2ff1cd6 0x16c40f18d7d1be2)) (q (w 0x20445ea8a911662 0x324c22083a5173e 0x36b415d8b0316ba 0x181464a89330ad2) (w 0x111410fc2ff1b0a 0xf721c0c11d117a 0x22401c8c451616 0x1c0c56143dd80fa))) (q (q (w 0x12f437c86a50e1a 0x323428c84f909e2 0x1cd4249842d0856 0x1a744b08a4f0e2a) (w 0x351a204c1a5032e 0xf742d1c1b31c4e 0x100c20e891f0812 0x353432185570702)) (q (w 0x187c46989310862 0x1f0c07b88e90c42 0x39ac10f894f0282 0xbfc6c28c9515fa) (w 0xe064ab811d117a 0xe41eecc450705 0x190a204c8bd0112 0xf7445e4027804e))))))))) (q (q (q (q (q (q (q (q (w 0x247c280878c87bb 0xdea2d2c0750fca 0x2f54408863f16e2 0x23a449980270b4a) (w 0x87c4a781410f86 0xbfc6c28c9515fa 0x2dc41bf402792ae 0xabc5ea88110c7e)) (q (w 0x325457e8933004e 0xe2013c2ff1b0a 0x9e45e802707ba 0xe0401385a3123d) (w 0x22f410f894f12ae 0x9e17f8e6b023a 0x10240d98dfd1a8d 0x14643a08987136e))) (q (q (w 0x12ac48f81a50876 0x5043e188e9004e 0x47445e821f129e 0x2742013c2ff1cd6) (w 0x320208ec3ed0452 0x5062b4864d1a52 0x266410fc9631771 0x197455787a28703)) (q (w 0x10266f5803887bb 0xddc6ce85a38516 0x82c1728a008b4b 0x9d41bb837904ae) (w 0x293c36186e70b82 0x19e614a869d12c2 0x1ccc0e1810f1841 0x9c4438cc30506)))) (q (q (q (w 0x1c1665c863e8df3 0x65a224c44905c5 0x258450f870d9676 0x1e3604488e88ea7) (w 0x1e8e25184790c7d 0x2ddc1ee881113e9 0x444087879f0e66 0x2e7c1d287a3021a)) (q (w 0x15a401388871266 0xf762e785750ae6 0x18fc4d882f51a45 0x26c46b347a38e0a) (w 0x311c3d184cb0f3e 0xf7421185b5014a 0x15cc2e68027110e 0x6da1eec5cf0aea))) (q (q (w 0xdf4179805b0316 0x35dc242830f03aa 0xb2c6ad41b79a96 0x1c2404581c10f3f) (w 0x28bc6a58c47036e 0x221c26184cb145a 0x2442e78575004e 0x22c6ad81c08123)) (q (w 0x1c1431f870905ea 0x18fc6978ae4836f 0x26de0878a3c9023 0x24401881b71021) (w 0x173c2b4857307ba 0x22f2048c027110e 0x9c4438049052a 0x307432141b7923e))))) (q (q (q (q (w 0x7f45c5810f0776 0xc404586f90e66 0x128a37cc027110e 0x221c399810f0e86) (w 0xf8c3214811804e 0x15c62380a50f46 0xa1c6568811046e 0x221c37c8e05050a)) (q (w 0x43c68543e3804e 0x1e40368c470e66 0x7ec4d88579014a 0x1b6702828703fa) (w 0xfb42cc85971291 0x243c2928ac704fe 0x116c29d853f062a 0x199c25486d301a6))) (q (q (w 0x10b402980f5074e 0x287c5278195032e 0x1d0439a873b130e 0x2b4087851907ca) (w 0x23a4399843b17d2 0x1f4045808d1016 0x2e7c26387c300da 0xe41f184ab0996)) (q (w 0x24cc048894f036e 0x9c443884311a6 0x18940cd848b123e 0x11a4246871a80db) (w 0xee412081e28123 0x30441878109180a 0x22401c81fd1462 0x23dc013888711d2)))) (q (q (q (w 0xf8e3828cc4862b 0x1f945558ad118d9 0x66c0d381a1117a 0x9c443891f1266) (w 0xe0c356803888d3 0x12360da837f0092 0x349c4518bc312ad 0xc3c145829f054a)) (q (w 0x123445e81fd1bd6 0x24cc0138887123e 0xb9421e8d388a4b 0x19e44c5820d000e) (w 0x149443481b71476 0x258452786e70b4a 0x210c49881970d3a 0x22f42348ba9129e))) (q (q (w 0x9c443891f091a 0x1f418a420d9266 0x187440584ab041a 0x12b425984af0c26) (w 0x122c47b8491123e 0x170a106c259197e 0x1cd43b38517081e 0x2cc0814259887a)) (q (w 0x65c13a81950042 0x25844bb878d062b 0x1c9c340839704b2 0x24c408c84c10e46) (w 0x22f40d3820d11a6 0x202c01388870092 0x202a207c625123e 0xc8c54e44698f1a)))))) (q (q (q (q (q (w 0x262c6ce86ff091b 0x234c49886e704b2 0x221c02488bd1086 0x34ea12cc91f004e) (w 0x20ac3768da3087a 0x14432d83790e9a 0x9cc07980f50236 0x11a40cb8275032a)) (q (w 0x1f0c12c896112ee 0x234c4988625081e 0x12445e81a71086 0x247c4058027110e) (w 0x103e21d88e884b3 0x69c12c89551806 0x9c4438049117a 0x398212cc91f1016))) (q (q (w 0x10bc18a8753080a 0x287c1d388e90112 0x1b9c253896112ee 0x18c43e18379021a) (w 0x234c4988955097e 0x69c10688fd0956 0x9c4438049117a 0xe5a18ac91f1016)) (q (w 0x15cc393847912f6 0x26fc260863f0946 0x18942558119021a 0x18fc2b986c8872f) (w 0x24cc20184058c86 0x22421644798946 0x1ce2da80728967 0x24c41bc848d06ed)))) (q (q (q (w 0x12c4189448d9086 0x1bf4355853b0983 0x197431284a708f2 0x9644a783150956) (w 0x221c10688fd04de 0x11e649888d3004e 0x1bfc20184051979 0x65c4b086e7091a)) (q (w 0x234c498893308d2 0x202c02488bd034e 0x1f0c0138887123e 0x11e407886431752) (w 0x253c18a83970956 0x221c10688fd04b2 0x24cc49888d3004e 0x10cc277851684b3))) (q (q (w 0xd8c03a877c862b 0x128c17a8d2e872f 0xc8c41e44038622 0x30443b78310880b) (w 0x247c02480390626 0xf8a234c027110e 0xf8e47b81fd11fe 0xe423ccc451bd5)) (q (w 0x221c45e891f0092 0xbe4660448d804e 0x22f402480390a4b 0x2d4448f8027110e) (w 0x23dc26385790c7a 0x32f22cbc5bd091a 0x19e6321863f1a5e 0xe433c8c4b1bd5))))) (q (q (q (q (w 0x11a4087891f0092 0xdf2234c027110e 0xe423482f9188a 0x18fc2de891f0092) (w 0xf8c0138887117a 0x247c02480391266 0xf8e0138887117a 0x44460283371aa5)) (q (w 0x34cc47b8313061e 0x12340f982a30c4e 0x12401c83e30b2e 0x247c0138887117a) (w 0xe423c8a94866f 0x221c45e891f0092 0xcde19b83e3804e 0x18fc5cf844107b9))) (q (q (w 0x9fc12e8c4705f2 0x3b7c6f588f71266 0xaac1be8dad15ce 0x12401c8337129e) (w 0x221c45e83e3123e 0x250c0e0427f804e 0x7ec2398d5b07bb 0x11e61348cf888d3)) (q (w 0x9fc1428469188e 0xe0c57388f71dbe 0xf8c6d6837d1bd6 0xe419b894f0556) (w 0x9c44388bd0092 0x130c252427f923e 0xc443a18a2f0736 0xb6c3278474866f)))) (q (q (q (w 0x311c0fd8311066e 0x221c6f588f703e6 0x43c1ee4337804e 0x7ec6f588f7066e) (w 0xf7219bc027110e 0x1e7c013888703f6 0x221c6f588f7066e 0x27245924337804e)) (q (w 0x35840a2851507bb 0x149c0c587e5146a 0xbcc31f84ab173e 0x24cc18682f105ea) (w 0x69c4518027110e 0x31aa178c91f04fe 0x24cc5cf849b0a4e 0x149c6b082e085e7))) (q (q (w 0x255c1d2834b16b2 0x17e417c82fb0c16 0xbcc321863f0ae6 0x221c6f588f71266) (w 0x9fc0d388a3004e 0x35c74c42e1923e 0x62c3f28d61028a 0x182c4ab83a50a4e)) (q (w 0x18fc2b982f905f6 0x3c417084ab0c86 0x202c0d382f10622 0x15c03080651146) (w 0x1e7c0e0823d0482 0x23dc13f891f1266 0x9c44381fb1bd6 0x11c4ab40d7866e))))))) (q (q (q (q (q (q (w 0x12944af818b0fca 0x33c06282bd1016 0x228c0e08d5b0e86 0x97411b8b730b9a) (w 0x311c548823504be 0x7cc0fd833701ae 0x210c46989311266 0x221c6f588f7123e)) (q (w 0x43c39940d7804e 0x330c1898d4b04bf 0x37ac47b80d7050e 0x2c6a06bc027110e) (w 0x1572170c5110a86 0x145c17086bf10ba 0x258453a87150e6a 0x10ec25c86990d3a))) (q (q (w 0x10a429f8ac685c3 0x1d6c52987170ece 0x1bfc2ce83e90b12 0x65c0c98085178a) (w 0x12e425e843b05c2 0x210c469893111d2 0x253c4a0827f123e 0x255a170c2dd0446)) (q (w 0x1b34163832f0696 0x19bc0cb80850012 0x2b143a0814f130e 0xb84474843b12f2) (w 0x228c4a48c4705ba 0x88c11e8241046e 0x234c66181f3050a 0x1ccc04580451086)))) (q (q (q (w 0xdb45938111021e 0x4343e1891f04fe 0x221c6f588f71016 0x35c4a780f1004e) (w 0xbc6209844485c3 0xb6c179c2f5190d 0xb84188831301ae 0x4401388871bd6)) (q (w 0x35c11e828481af 0x2a5c47b40d78116 0x1d1c1658027110e 0xc4c0fd80d70382) (w 0x37ac47b82e10622 0x97a06bc027110e 0x21244ab425f8222 0x228c19bc43b05c3))) (q (q (w 0x155c2b48d27129e 0x32cc51581f504b6 0x7f41878c05006a 0x221c499825f11ee) (w 0x69c06b828b004e 0x23a448f827f1016 0x78c1208d5483eb 0x221c47b81fd0772)) (q (w 0x28aa1f1c00b004e 0xfa62b48ba9093a 0x78c4de8557066d 0x28c411e82411146) (w 0xa2c1f4894f0116 0x9fc40581a701ae 0x7d41f188e9123e 0x47a19bc027110e))))) (q (q (q (q (w 0x74c33286770162 0xc8c04282570ab6 0x65c2e185c505ca 0x1a2c527837706f2) (w 0x1d0439d86f1130e 0x10ec0d38ac512f2 0x362c17088a28163 0x64c0b9813f0fca)) (q (w 0x1bc44c38c4706ee 0x171456a8773053e 0x12ac3218557043a 0x234c498843b0162) (w 0x69c06b828b1086 0x23a448f827f1016 0xf8c08687c3008a 0x9c44380f103ea))) (q (q (w 0x253a058c3371282 0x2c606b80b1055a 0xc4a08fc2ad01ad 0x2c41888c1105e6) (w 0x47e08f8027110e 0x7cc08f829f188d 0x221c06b80b10626 0x30742bc40b1804e)) (q (w 0x47e079866681af 0x2c9c3e1832712e1 0x3044078810d1016 0x376c13f836d123e) (w 0xa2c518807d12aa 0x2c454a81fd0506 0x25c20fac027110e 0x3c4086880b164e)))) (q (q (q (w 0xdb448f8027110e 0x304454a42e184fe 0xbce01388870162 0x2f7a19bc1a71015) (w 0x330c31381e3055a 0xbcc12f823d0482 0x2a546ed81fd03ea 0x2c601388870162)) (q (w 0x37120faca4d032d 0x1e34434425f9972 0x452179c80b0162 0x247a1b6c00b0022) (w 0x14621f1c27f066e 0x173c21888e91b2a 0x3c40588869123e 0x6321f4c80b07c6))) (q (q (w 0xe940958423083e 0x3694474442389a2 0x108c1e9855303ca 0x11c43f28c9915be) (w 0x255c17c860b05f6 0xae46238dc51752 0x15a41f4828b0566 0x21a413f891f1266)) (q (w 0x23dc1f180f10162 0x202c47e820d1bb6 0x83434a88e887a7 0x21a407883e31016) (w 0xf4c4a7891f0162 0x12e412c43d391fa 0x2c4434891f097a 0x108e25c86a687d3)))))) (q (q (q (q (q (w 0x145c20384bf097a 0x108a234c42b0a32 0xbac5e94423897e 0x2d7c17081218242) (w 0x9fc42186ab064e 0x1a6c34480b110d2 0x10dc21984230dce 0x1c544b0873508d2)) (q (w 0x202c07881970d3a 0x14ec47483e305e6 0x122c443810d0f86 0x234c013891f07a6) (w 0x36cc4ab44719262 0x10cc211851508e2 0x14ec4748469086e 0x122c48f88d31262))) (q (q (w 0x221c1e9810d0f86 0x1cd434e8715004e 0x3c4179819712c2 0x255a211c80b07c6) (w 0x258439a851509f2 0x202c07882f3032e 0x7d2234c3e3123e 0x2f4c0e989c1049a)) (q (w 0xdd2238c31f0646 0x24c423882e10242 0x2c4434827f1086 0x221c1e9810d0f86) (w 0x1b9c34d8689004e 0x3c4179819712c2 0x23a2090c80b07c6 0x11a409086fd086e)))) (q (q (q (w 0x24c428c85150816 0x258439a891f11a6 0xf8c07882f3032e 0x36d432b41219016) (w 0x18fc33485f912ae 0x234c498831f06de 0x65c34c87931086 0x12ac1f180f105e6)) (q (w 0xa34148891f097a 0x1f0c09083e904fe 0x9c44383d3021a 0x2a5405888691016) (w 0x10cc47442e18846 0x10ac474440b923e 0x247c2058517080e 0x258439a869d0e2a))) (q (q (w 0xf8c07882f3032e 0xb841ba8d511016 0x1b9c09083e90522 0x1f0c179819712c2) (w 0x234c49883d3021a 0x247c01388871086 0x3c4058886904fe 0x3032090c80b07c6)) (q (w 0x2cc02880210416 0x65c0ca827504e6 0xb86172898713e6 0x24c41bc83770f1a) (w 0x21a413f884311a6 0x14643a086f10162 0xf1401d42f3923e 0xc7c1ba82eb024a))))) (q (q (q (q (w 0x19d45e686850206 0x8c029865b0012 0x10ac0ca80b30f76 0x23a40448e010966) (w 0x1a2c50f82f30522 0x1d0439a86f1130e 0x210c46989310a32 0x21a413f891f004e)) (q (w 0xd4c4ab40098162 0x2884217403b84fe 0x7c46da85450a2a 0x50c02982770dc2) (w 0x2243a4866500a2 0x261c70080b313e6 0x2c8a092c6af0cd2 0x15a41f684ed02fe))) (q (q (w 0x173c487846508ea 0x228c1a082d10c9e 0x9dc111832d0466 0x407f802111fa) (w 0x1adc23381250032 0xec5e98bcd0dfa 0x234c49883750686 0x48401388871086)) (q (w 0x10cc21b80890862 0xa44145891f0012 0x27cc09f827f051a 0x2c443489871c02) (w 0x36d45b3403b91d2 0x234c498895701ff 0x9da092c27f123e 0x3d433280510fda)))) (q (q (q (w 0x19cc36a81250652 0x234c4988bd30cd2 0x48401388871086 0x2c4434828d0522) (w 0x49613f836f0166 0x15d40a1c4c1094d 0x23dc0bfc9bf0996 0xc7c4aa87c31552)) (q (w 0x380401d81250642 0x9c44389f3130e 0x224218812104fe 0x23a421b80b110d2) (w 0xee145891f0012 0x311c3e180791329 0x9fc49982dd063e 0x9c1898886824b))) (q (q (w 0x1d40fb42eb8242 0x1d2470a88a30fca 0x2940928bcd0cd2 0x8140148019005e) (w 0x24c449982eb0962 0x9c443884311a6 0x21a41468291123e 0x2aa447b827f0162)) (q (w 0x129a092c5750516 0xbc0528077173e 0x24cc25882050052 0xa647b81210162) (w 0xdd40b987e505d6 0x2aa413f8575024a 0x49614585cf0516 0x4944aa8ceb12ad)))))))) (q (q (q (q (q (w 0x24c401d87410a2a 0x21a413f884311a6 0x23a421b84310162 0x159201dc91f0012) (w 0x19a43a883210c06 0x14ec4ab8db51b66 0x234c4988a9512aa 0xa442de891f1086)) (q (w 0x9fc0588869051a 0x5ce14585cc824b 0x1b413582690311 0x2aa447b8575188e) (w 0xb740b985cf0516 0x36d461a86690fca 0xa4442188d31262 0x9fc0588869051a))) (q (q (w 0xa2c48f851509d6 0x272428a812512ae 0xec37586ef0f12 0x23a421b8431027e) (w 0x335201dc91f0012 0x255c6da8669107a 0xa4189406d8b32 0x15d44ab8c350fca)) (q (w 0x247c0908027110e 0x1742014c28b1552 0x1454092802900da 0x1e4c3c486e70e6a) (w 0x65434c869b12c2 0xa2c148828d0076 0x9fc42188d31262 0x2c443480890862)))) (q (q (q (w 0x247c00488e9086e 0x8402886668053 0x65413a82730166 0x2244b089771c02) (w 0x13c45e18d448077 0x1b64ab827f123e 0x1b9c01d8db512ad 0x210c469893100da)) (q (w 0x23a421b80b110d2 0x26014891f0012 0x1d0437882e106f1 0xa40048515140a) (w 0x234c49888e90112 0x21a413f891f1086 0x50a004c80b0162 0x221c54a865d0242))) (q (q (w 0x83447e80b1004e 0x962014c0090956 0x2ea44aa84bb096e 0x12ac0588869123e) (w 0x243c2788c8880db 0x16c41d2894908a6 0x128c48f89330b6a 0x2e9c07f41258242)) (q (w 0x311c16e86691abe 0x210c46989311266 0x9fc48f8027110e 0x4942e640ff8242) (w 0x21a440588e90112 0x1b414584a70766 0xa425581210162 0x496004820d11fa))))) (q (q (q (q (w 0x50e0fc856d0441 0xa3414880ff12ad 0x12fc3e181430976 0x21a448f8aa912aa) (w 0x1b4145827f0162 0x9c44380290012 0xa409289568053 0xddc17087188053)) (q (w 0xe9c37384b306f2 0x234c49884a70ea6 0x12ac090827f1086 0x21a4044820d11fa) (w 0x145a036c80b0162 0x114c39a890f09e2 0x48448f84a30ea6 0x255c05888690112))) (q (q (w 0x23a401484311932 0x24255820d11fa 0x2aa2004c9331016 0x256a014cadf04ca) (w 0x18ba07fc2291786 0x166c4ab41259806 0x21a40db832b009a 0x3fc45187ed0162)) (q (w 0x19a41c986b70ec6 0x95c00e8d390cc6 0xddc2e182e50426 0x1bc44f98a4f06f2) (w 0x21b428c87410e76 0x9c44388431262 0x6dc090827f123e 0x2c44348009129e)))) (q (w 0x136109897c803b 0x253c48f840f0039 0x18ba00ec53b0012 0x9fc48f801d081e) (w 0x2c44348009129e 0x247c21d806c803b 0x21a4004894f036e 0x76474801d0162))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,33069976172687890742095584226902422332824149508110),(3,297137347494770285183347638311),(4,133057081131040),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1053922586415644778),(14,133056410042400),(18,127242025229758921382625287),(19,16241279031),(20,1121528813870252205),(24,118761685377159),(28,1425454),(29,8377647825138995449960361045000223),(35,2535548817783202240660741470543901),(36,106115153797167),(38,297137347494716231541116469282),(39,827043686533867342118183862342),(51,9150666050926625734753),(52,117660227706966),(57,72845898136035275971076235),(67,9039881987201338376343),(72,34458075608697675058839570),(88,16241778802),(93,117660227911766),(95,127242468005662085500534803),(97,8117414157133615882380),(107,8855486620552029077654),(108,703177750965524787600633831443),(110,133605495619799),(113,64383048328715367900954771),(119,75264561576132708438302900),(124,16644579511),(128,117570471175457090184601610),(142,264946674421302480245042307086),(143,1012654900665982928595003195398),(144,16241582194),(145,136905506881717),(146,36574175444396339576037408),(154,65289927079803932852248712),(156,7707909931336695836263705259753531),(160,1121528813870080169),(161,8892371075659052949657),(165,309517351981630540618521763869),(172,86446239585456102966550550),(173,106113610784798),(179,707150362641645626),(181,119859250954395),(182,68915892953972218776461451),(184,1085496168560468137),(186,309514329630138465305336471574),(187,75264524470952838343073969),(189,7674696811760306995336),(191,616566985831221806750810448022),(199,14564253847),(200,981886981669904411),(213,1080949679992610849),(219,1089933789570146351),(222,1035928531555983534),(223,194621209362531),(224,91819019944070),(225,64986515114354248252702858),(226,98416089710726),(227,71032767692543465094471831),(231,299613830707999702000601530415),(233,14905419600110310195234),(234,99515601338502),(241,16242262243),(244,2089335797133173826439968242941962),(247,10846928735012546469894),(248,10847144912192706764806),(250,14508844018487257410486286),(251,8412557571358731853959),(257,70126220951324129169359015),(258,1035923583082487942),(259,1035927981128999046),(260,47688366808428672603897123629693132814),(264,19647258425742143007178777),(269,532377693172809480414799446156),(271,10588994084000791724064),(274,2170465435547780508135207559380998),(278,17780452848009533727295386665674227718),(279,127005875159175),(280,10994736874783114616842),(281,10994736881380184383498),(284,1058442681200779430),(289,1053944579064430763),(290,1053937981860438154),(291,1053944578930204810),(297,212523165492200682788326650029407069528578917757329434),(303,9187564043223428407462),(307,264943046905883796468719206431),(312,11142698173774585741350),(319,16241279040),(333,277328793864097632646026559522),(347,118207567044691),(355,11289920813158069854226),(363,837769598330101906),(364,1089971177462849682),(365,1089973376486105234),(368,589385676195802809921743210661550512922638),(369,36272091640008663909163026),(371,100059920646177),(374,517249969341432039186687935647780430217282),(375,128150416794022560659816468),(376,131955422748872),(379,29319661219454985995280398),(394,12986944727088460570656),(398,972895730301067417),(402,132503030833198),(411,1089933788496535585),(438,117657945956491),(440,7362824205291480153206371719323709),(441,1661864000654606384),(448,309512515282083774287235506190),(458,5050916748228279694518374927654944),(459,8707705472689995358365),(464,15369740506),(465,126456320933946),(469,9187573055923462799541),(470,8486484108109022879815),(472,12027736550504451858438),(474,8412683683695116361863),(476,1040455773099180166),(487,37783211921949166198521888),(494,13024225557238151340058),(500,1089933787959525401),(501,14020088509750865256508),(503,127005875183751),(504,2974049),(506,20771479611373918284407259527203119136),(507,91277847339953085844078623),(508,12175328519691929477130),(513,9039994585989189656726),(514,1012672734756945604285812719641),(516,127005875372078),(518,117660630597718),(520,1117012562409168989),(545,981870486714064929),(548,2434178864865136788155144104992786),(549,12802603372845937917984),(552,12470512451469814947858),(560,995415378779332754),(565,15436529788),(567,95664692748331),(569,1085473625216540847),(570,73148498570861897797746822),(572,8892181920626211299471),(573,810742502202245148),(575,126458199769116),(577,981890278393331745),(578,103916131229862),(579,74054823978158554413744268),(580,73752592536779443454320793),(585,111225787599529900205940815),(586,29319845736439718850330655),(594,69521204589670402100715667),(600,1035937327380496551),(601,12322785372643577421855),(602,1026919682631073959),(614,1121521666105114777),(615,4685546137609459657245335354990652),(617,119859653066785),(621,68915892917942872001626246),(624,57491443542417847953778846112267059206),(626,1080994218401595534),(642,1026942225773822109),(645,97022716900882642953830431),(646,34156139369260889183739936),(647,1121523315238166681),(653,309504657079788838461712367642),(655,118211795427475),(657,15705358563),(658,134703127896239),(659,132505983885488),(661,279806791223248854758038175773),(663,86446682307337513307734038),(664,95662813470735),(684,15436030048),(687,18943669410329915909079727572120764447),(688,7674638254519522279564),(689,136905507012789),(691,13282196222757367775272),(700,1080992019110232232),(701,74962293200719305290121384),(702,1117024664621220008),(704,63145348290970494991996903881989120026),(710,1121529364297343156),(712,15906463915),(713,1040455771018895529),(719,279807093454708262015361998880),(720,856727051368718100774339076155),(721,127005874331694),(722,96722588789153246367678496),(724,277331515939597768003812868140),(725,307042076882487431396084695084),(726,27808651527886044909617183),(731,100949475383920686996774982),(732,131957302050988),(733,130307833176236),(741,1053944575707963435),(755,136354878406714),(765,12953395353),(768,282280554095039643588122443799),(770,16242098231),(774,1103498469489172659),(785,14352107383980324208694),(787,1089973376687399081),(793,128655746220065),(794,1020099166546597742856454406176),(813,14351864145614343323654),(814,136905372663977),(815,14499438098204019736582),(816,86446239720557494717898774),(817,14315123789751604543522),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,264946977058590268120166260767),(822,1292559484488826894),(823,3547451),(824,309519165923766794971811274812),(825,14499591230488700059682),(829,1035946125889290383),(830,14647165183078376472610),(831,1085496168560664777),(833,118477903405421912725274630),(835,3318039),(838,14206428078128464511811598),(839,3318043),(840,3416349),(841,153824247165813226898073070772647151149090),(842,279803768576604364068803043350),(843,3023135),(847,963869287847886934),(848,1950141653927059470),(849,309517351981630540618521722909),(850,14499591248083033849922),(852,14462787848422581518390),(855,3186983),(858,3350823),(860,3219755),(863,123314123386405014953541657),(865,3481903),(867,34155991687194967395319822),(869,282280554095039643588122443794),(872,16711983320),(873,15053083658781287170102),(875,3383611),(876,37781330205429361757511722),(877,1360184397399375886),(879,309519165923766777377276010522),(881,3350845),(882,80273610948675),(888,3547457),(889,3187015),(890,106115422879917),(891,3219811),(893,3219787),(894,14942313105852063088706),(895,15052993570294320398402),(896,14020088512500382638140),(898,1121515066753458342),(899,80273610948709),(900,9187564044322335940742),(901,80273610948638),(902,6775032974612055878588697816588302),(904,3023183),(906,3481935),(910,309520072839559989372977274906),(911,1035908187906162790),(914,4868357715826667050696222863384602),(916,309519165923766794971609792538),(917,2842911),(919,3514715),(924,1715904447336759322),(926,13577312604388663763017),(927,1080944184179867760),(929,14161469587),(930,702641815480746012),(931,118210050842771),(932,117570471193471488694116358),(933,3383655),(938,3121521),(939,2973999),(940,32342381650910976496189482),(943,1058448728514674830),(944,1878069771875745852),(946,1116972981198831736),(950,3481963),(951,9187568551774012203175),(954,3383667),(955,297140974714950986839901093940),(956,6774904233079173723743311811403790),(957,136347495440417),(959,940939013525403965817992208413),(960,1418702609883955260),(961,126455515504777),(962,1026919683100868776),(965,11806208973589243494429),(967,1080992561818869790),(969,3416445),(970,34156139261156903793066016),(971,240188176272882659873069162527),(974,8966153550553756868782),(975,118209782390931),(978,810742502202212376),(979,9187573052624927908041),(983,106114617548957),(985,111234457600773039487164461),(988,1080992561818869856),(997,1562766664964194318),(998,972870438983245974),(1001,38883813485617791311710777597212483598),(1012,10469998625),(1015,1121528813937098924),(1025,125906967076897),(1033,68915893012521213693763723),(1035,819735405792378934),(1037,16644579424),(1039,864771402066083904),(1041,1508723469435748366),(1043,80273610948686),(1044,9150422815860588953632),(1045,14315123807345938333762),(1047,981864992377716826),(1049,80273610948704),(1050,23879015370781403396653070),(1052,1085496168627699916),(1054,123617277192009961460531234),(1056,4612172457219889520669),(1058,9187573055923462799573),(1060,309519165813032273038830600224),(1062,98967590600828),(1064,86441553765684210439544854),(1067,2974031),(1068,453113559839192391425502478367),(1069,896306371543924372040243961903),(1070,123616834470152191827386402),(1071,282280554205729115229634494482),(1072,8043618171433854951451),(1073,1080983763846643793),(1074,851282596369686674),(1075,16643940448),(1077,1035946120788467735),(1078,34155991763778153507848224),(1097,136905439895721),(1145,1121529363692970134),(1146,1121528814138876109),(1147,16242229462),(1185,132502896590987),(1198,12322934001327489499206),(1199,125359158403281),(1200,3383583),(1201,2629919),(1202,1445673074652561430),(1203,1085468127255666827),(1204,1418702609883824188),(1205,1117024659184681049),(1206,10551947470165694996502),(1207,708176663915671775896394014742),(1208,19647110820264355939139598),(1209,837722313356206107),(1210,1026940026482163865),(1211,3383599),(1212,12986944725439260139551),(1214,297137347494716228791800496162),(1215,2028404386284037923462673126735878),(1216,19647258394225192691089440),(1217,614091710584585833374241325254),(1218,32644945066126123295170586),(1219,3547423),(1220,309519165923712734181814820878),(1221,11806425149669892284448),(1222,195612359634028520365793452054),(1223,8855301932278463569979),(1224,792347517355601883927392223264),(1225,8633913992795529773222),(1227,16644882646),(1228,10551947470165694996494),(1229,86441775180659589822799886),(1230,1117012018358452376),(1231,16644489303),(1232,16644751542),(1233,16644882614),(1234,11142315338119512449038),(1235,133605092679827),(1236,104576695564619044209549341),(1237,11806479192865622130736),(1238,129204428857483),(1239,34156139369260888915304480),(1241,9187564032779745624237),(1242,126458467917914),(1243,972895731307700371),(1244,109412398870107956041179215),(1245,309514328670813196232205615135),(1246,1044962122311065775),(1247,136904768675993),(1248,19647258394216945615552526),(1249,3121505),(1250,1040455771018879081),(1251,3121439),(1252,3514721),(1253,2892097),(1254,1445708812874547232),(1255,132504104542368),(1257,1364634672860545038),(1258,1292586425543950368),(1259,3121473),(1260,127005875159086),(1261,3383643),(1262,2892123),(1263,86446239315251122252668960),(1264,3416379),(1265,2580767),(1266,80273610948732),(1267,869296994744795292),(1268,11584825526706189361181),(1269,34154552733070276633559054),(1270,4746623645332425715597820526059534),(1271,16644489294),(1272,117660630564928),(1273,3547439),(1274,68915892971990466314748043),(1275,869290946961080477),(1276,14362787964),(1277,1040432131183337622),(1278,3514655),(1279,136905573982361),(1281,16644751456),(1282,29319845722916825407553568),(1283,136353804664890),(1284,16644751390),(1285,16643448862),(1286,240188176272918688670088126495),(1287,986407080079843475),(1288,12765561280206010277919),(1289,136355683762240),(1290,136352328237120),(1291,16644489312),(1292,133055269830720),(1293,132504104698031),(1294,19647258394225192422604814),(1295,3383631),(1297,29319698112943135964528654),(1298,3416411),(1299,1121524408642306150),(1300,2744607),(1301,1044962120432017583),(1303,136905372631213),(1304,1040432130981970062),(1305,85766269542459),(1307,614054529363309102598229131288),(1308,981870487116439579),(1309,14508844000472858901004302),(1311,1080992561818869838),(1312,9187568551774012211367),(1313,134702658117778),(1314,869295345141883022),(1315,3579078226246335963158),(1316,1035930179346415643),(1317,2040037),(1319,3481969),(1320,14631010397),(1321,3383659),(1322,11585037196439035699226),(1323,94905289007684416478355482),(1324,130307833036972),(1325,3579078221848289452046),(1327,11142315338119445266446),(1328,19647258394225192691040270),(1329,8633913992245169733770),(1330,14020088508102268911676),(1331,7121280980950436905129),(1332,127006546518191),(1333,9150639005139001606187),(1334,1711498158918238268),(1335,103915594293390),(1336,11585073225236054728730),(1337,12886179873),(1338,3416427),(1339,1121528813870399702),(1340,13577366650333239574576),(1341,7084252354570109820987),(1342,118211594215559),(1343,8412710711340798935190),(1344,100615380688935),(1345,7084387452663326171179),(1346,131947905556510),(1347,8966158069546815512711),(1348,106114751766688),(1349,1089990971020664967),(1350,1094495120471548054),(1351,118211594494102),(1352,1067478468093370536),(1353,16644882661),(1354,16644980966),(1356,10551929440923711389721),(1357,12802864578875546091543),(1359,1292566082363932698),(1360,73752592532275843088703636),(1361,12802549347244810297376),(1362,13356005721448725102666),(1363,109412682498185),(1364,1121528813870252208),(1365,106115489833113),(1366,66498926925102680015872140),(1368,1089998115900416169),(1369,326709956584929202385507594057951587049486),(1370,29319698112917294823981070),(1371,10551803340134145040406),(1372,12765709902292852490266),(1373,114856808354456192248676430),(1374,6936682921528952782988),(1375,1589814654229102662),(1376,29319698112943136233275424),(1378,29319698112917294823981078),(1379,13577312604388730871887),(1380,1044962120432017543),(1381,1085494518957400233),(1382,12987052816778052313120),(1383,5050919227134547062969875129811112),(1384,12953395360),(1385,1089990971155439762),(1386,34155991763780352463994912),(1387,11585118260681968443421),(1388,1035925232752582790),(1389,106113677393948),(1390,720660063086346375),(1391,1121528814205984976),(1392,309517654212968340240143351840),(1393,309517654397557380915957006361),(1394,1035946675981140168),(1396,528181378281776867204016186337521666637856),(1397,5050916748228279694518374927663136),(1398,105565598990369),(1400,109413689245831),(1401,13356163207),(1402,126457260597431),(1403,8412539555310954938488),(1404,1035928531555958952),(1405,1562802403186180128),(1406,136904701575337),(1407,1121523315976364201),(1408,37783212016548400826384464),(1410,1044962122311319752),(1411,1121530463808970968),(1412,72846340947973834312122568),(1414,94904624852840169098043423),(1415,1080992019110232231),(1416,12765561280205473407007),(1417,74961333870937287085834423),(1418,9187514494833447813320),(1419,35893516884061282401722255945075253262),(1420,73753441132045579616444594),(1422,1085469776858718266),(1423,8117414157133615824923),(1424,1121528813870399686),(1425,534855082268526168386226962446),(1426,15791237168294584082458),(1427,105563317608481),(1428,1040449725516660871),(1429,104878927046553096636031055),(1430,827016490425324027076103684110),(1431,13023964301730452537376),(1432,1121528813870096557),(1433,12885540897),(1434,972870438983245972),(1435,34156139369251542462447686),(1436,7121294487350735511648),(1438,792729753094414482),(1439,827009236169938983353821290570),(1440,13577366650333239771216),(1441,9187564043226314358984),(1442,1040455773166362759),(1443,16711876725),(1444,34155991687204313848217632),(1445,12765709898993713274909),(1446,544757697290793403921059741836),(1447,118211594018951),(1448,134706416525492),(1450,136905439903924),(1451,131957099700320),(1452,37783211944482009621430304),(1453,106115489964192),(1456,14020088509751939129436),(1457,118761684885575),(1458,842259452384034894),(1459,37783396411922745173442592),(1460,8929206035155875692742),(1461,1085494518957662409),(1462,1558361475721682970),(1463,1121523315976626377),(1466,127008761258150),(1468,1040455773166428295),(1469,1040450275608019079),(1470,29319845686869884500394006),(1471,127558852821063),(1472,9187347847351838892209),(1473,8929264583050610270409),(1474,1085496168560591049),(1475,75264561576132710451806408),(1476,133603213631654),(1477,972895730300936330),(1478,16174817437),(1479,14020646961053199835196),(1480,2150183021712667094620374800023562),(1481,819708464737247286),(1482,15827815375333176762400),(1483,37782916796570231252451357),(1484,309514329630138468605683433504),(1486,136905439453353),(1487,1121521666105204940),(1488,1040450275608289415),(1489,5050854819189338528897934677377056),(1490,1044962122311344342),(1492,136905372786904),(1493,136905372664009),(1494,11585037196439035723823),(1495,114857140314784724117102651),(1496,8486371572000851640494),(1497,7121294495048122335393),(1498,12953551005),(1499,100059182391311),(1500,11806479192865622130720),(1501,8597223188624259342486),(1502,842273747645841542),(1503,4464548965583463874585),(1505,11806479192865622065184),(1506,123615100291544634567647238),(1507,11806479192865420779552),(1508,11806479223652350337056),(1509,114859759342597481028821024),(1510,117269494144196338226946082),(1511,122407096840658888262115334),(1512,11806208973589042167833),(1513,122105197422654854925770786),(1514,8929251052458102587560),(1515,132506722107567),(1516,91280762078642418556985386),(1517,37783396411922745173434400),(1518,1085496714558021774),(1519,74962256293718160435437736),(1520,282280555164973319511150526504),(1521,1044962122311000233),(1522,1085496716772638891),(1523,29319845736440270149992480),(1525,100059182276633),(1526,8117409665079062012051),(1527,842269349062525062),(1528,7121294492848293650486),(1529,1049465169229701254),(1530,1080963972637270070),(1531,1040428282691272873),(1532,7121294495598012334134),(1533,1855536378965327904),(1534,136355549724784),(1535,10551947455322220896270),(1536,11142657661718971670542),(1538,98416425255046),(1539,599232499111764944048062873743),(1540,1035946125889290374),(1541,8486488680434569994374),(1543,70730278001252019729522835),(1544,127005875363990),(1545,788210208669253766),(1546,267427390608980068933149515790),(1547,981886983817895994),(1548,1876088),(1549,132504104689837),(1551,127008760782983),(1553,1121528813870399654),(1554,133605897986214),(1555,11585118260682304167978),(1556,15436529742),(1557,15436529760),(1558,131956831862896),(1559,15436791990),(1560,133056612319338),(1561,1080966175620202523),(1562,12987070831177165439005),(1563,160949132097932079029763121166),(1564,119861130215514),(1565,7674638253419138211976),(1566,12322934001327489499150),(1567,864753256096997423),(1568,14362140768),(1569,105557411618831),(1572,8412584591307564245127),(1574,707149264204226696),(1575,579413066993516285054074077322),(1576,837768498281513018),(1577,8412526042313250930856),(1578,98967590600734),(1579,106115489988761),(1580,56826413423925238221193362),(1581,864790096045736000),(1582,1085496168627437740),(1583,1094503917638443174),(1584,127008760971335),(1585,6862977020473640075402),(1586,8486497689285307326664),(1587,12987070831177367224352),(1588,9150566928848098377817),(1591,12322906976431257542726),(1592,12322906976431257542670),(1593,8966153565944704819334),(1594,968374537145409671),(1595,8412584596254762442891),(1596,56826413423925238221193367),(1597,106115422920864),(1598,102816149790859),(1599,264946977058585746925802479642),(1601,96768768532615),(1602,1085466478122491934),(1603,1121530463741853863),(1605,824256600223375531),(1606,12987016787981905813536),(1607,1053962164874338334),(1608,7969898751338826875028),(1609,1121528814205984944),(1611,12765628834750780792858),(1612,132506453704913),(1613,136351656599606),(1614,702614320642777113),(1615,599232500292505206097327055048),(1616,52174511276858908223245567086349860904),(1617,8043645193034236928064),(1618,14362140702),(1619,119853277749278),(1620,1121523315976298665),(1621,39216688545572550453213186462837874828),(1622,118761685573767),(1623,16644980918),(1624,1053910488633172043),(1625,824254950485975175),(1626,134704335896755),(1627,1035933474257379361),(1629,64986515114354246910296094),(1630,1049465171511795922),(1632,12953551023),(1633,96768768655499),(1635,869298643206905886),(1636,15435980830),(1637,15772074014),(1638,7084207325725359611937),(1639,104580717454782197068726298),(1640,309514329630138468605683433501),(1641,1121528814071316649),(1643,68916778568844335562039350),(1644,869294795721678902),(1645,7969808679346547925128),(1646,12987016787981637378080),(1647,279803768576604378913216659487),(1648,119311374590104),(1649,128106460790951),(1650,13577312602189237706800),(1651,66497856869826268782346380),(1652,106113676853276),(1654,13355929156955451023402),(1655,96218408640561),(1656,8965941876972485673080),(1657,1035927981128999055),(1658,16175112368),(1659,103916131229846),(1661,8486340029207381065789),(1662,309519165923789313519502458912),(1663,9187577558970112794791),(1664,38884381549102805915778324874065657998),(1665,9187577558970112794774),(1666,16242204843),(1667,9150666051479267508390),(1668,136904768463029),(1669,1121523862846480534),(1670,1053967119656853683),(1671,564555066033151200969620537478),(1672,8412584591307564245134),(1673,96218407903275),(1674,1040449725516537879),(1675,16242098272),(1676,12765628834200420999194),(1677,13355924648408021327914),(1678,86445058993852977741291542),(1679,68915893012529460567990440),(1680,9187564043226314383574),(1681,118209782366361),(1682,124806650757288),(1683,8412557571359201657000),(1685,8412526040113757872262),(1686,106115422871725),(1687,134706416476340),(1688,75264524655623515695136942),(1689,106115489980585),(1690,6899902007426614665270),(1691,1012654900665982928595003260938),(1694,1080980472493310064),(1695,8412584595156257628337),(1696,106115489988765),(1697,41376602678799061265625369024492331040),(1700,102816082665614),(1701,12282093703),(1702,16711819465),(1703,96218677297291),(1706,1040432130981970059),(1707,968374535332282392),(1708,132502896558222),(1709,118209782366355),(1710,127005875388591),(1711,8523422685585472848022),(1714,1121529364296925353),(1715,118209782268039),(1716,16643940382),(1717,16308322334),(1718,7651278878),(1720,1053941280395296874),(1721,1026919682631098536),(1722,98967590600782),(1724,981870484633411611),(1725,86446239585456102966550542),(1727,119853948862539),(1728,264946977058585753522872246294),(1731,98967590600800),(1732,264946673646399610962649014286),(1734,136354072518746),(1735,225322920576877649162462814222),(1736,1035926881885814886),(1737,128658296979562),(1739,279803768724178316658479456278),(1740,12322780866295170981919),(1741,6442835983),(1742,11806425149670160719904),(1743,11806208974138932191257),(1744,83022188437600),(1746,23878056036510077672480790),(1747,109412398870107956040917039),(1748,27808651491857247890653210),(1749,126458468417626),(1750,136905439977641),(1751,86441553765684210439553055),(1752,117660629778465),(1753,122408351372412926619615298),(1754,123315045737123898500644930),(1755,111234162421339913628229664),(1756,136355146809450),(1757,6936696433977169445003),(1758,1288112508703596570),(1759,1414224295198343194),(1761,2069018727022511956627962493747206),(1762,136905574195431),(1763,75264524655624065786445995),(1764,1418650926796947470),(1765,96768768655375),(1766,8117288054694580748427),(1769,106115489980573),(1771,86742825904327642453377050),(1773,16644980950),(1775,69293027771475730904177011535785713690),(1776,2434136767347830231678982132613144),(1779,18136064199188913963876366),(1780,136355548913776),(1781,127005875372207),(1782,96768164479022),(1783,1080962878159519856),(1786,9187527987483609186358),(1788,1103503417291497651),(1792,10551893420373096783894),(1793,8043649714780571410522),(1794,100617059377294),(1796,136128068075627420567365118791552516448262),(1797,15435980896),(1799,104576695564622343550132250),(1800,8855419025868774957083),(1803,309517351944682983435171766286),(1808,136351656935452),(1812,6863008500583537827867),(1813,8117490718327281238164),(1814,6678442016945168629896),(1815,100615112966278),(1816,126456320155706),(1817,37782510941182860168790047),(1819,1116958682648125499),(1820,42885316059195),(1822,195614173281016867888986054670),(1823,16644980814),(1824,53332555817038),(1825,136354073067610),(1826,106392187177829395190956064),(1827,37783396411922195417628704),(1830,52780920709179),(1831,9187451442787652133043),(1834,539769061058762446553242501160),(1835,1053962166686457949),(1837,136354878455872),(1843,1026919682966642856),(1844,12214755358),(1846,15436529779),(1847,6862891410292029530143),(1848,131956831314032),(1849,10551803340134145040398),(1850,133057014972528),(1851,128655075205226),(1852,8117553796212875042955),(1853,8892353066758370107560),(1855,16242229326),(1858,8855491099955487432747),(1859,16644489340),(1860,106115422855328),(1861,16174817433),(1863,102258474082319),(1866,128658296430698),(1867,4868231438084531699681922143084576),(1871,136351925583930),(1877,864774697848676383),(1878,83569393803297),(1879,136355549462640),(1880,126456052252696),(1881,981883686357368922),(1883,85772108308513),(1885,9150566947541339070491),(1886,9150422813660022513722),(1889,1116978477548707933),(1891,1080949679992873053),(1895,12953395357),(1898,126458468679770),(1899,15436791932),(1900,136354073329754),(1902,131957099700302),(1903,1089975026156232870),(1904,14020606488578863251516),(1906,708159734268174703672722456607),(1907,264946977058585738679398121486),(1909,1121528813870252225),(1912,12953428125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc41bc82e106ed 0x3fe4f98c0080db 0xc4a0b9c4030c81 0x129c0b983d5161e) (w 0x1d0428c420d8996 0x202c1f4808900da 0x9fc42188d31262 0x23a421d8869036e)) (q (w 0x8343e1894f123e 0x2400e88f7152a 0x9c44380b10242 0x2648f827f066e) (w 0x760c2895f0279 0x2aa013c09b0319 0x1dc058c1850262 0x6de4c381968243))) (q (q (w 0x288a110c3e10085 0x13c426e42598876 0x9fe045881e84d7 0x26a2170c7110859) (w 0x44440f42eb9656 0x7ec16881c085e7 0x10aa190c3130622 0x7f42aa43298e22)) (q (w 0x1cec5278492865b 0x18f425585570a2a 0xfc44dc43378c7e 0xe4e39584e286df) (w 0xf16009800f1a1d 0x93c19943d397ba 0x3044442424f84ae 0x327c22f43e1927e)))) (q (q (q (w 0xfa6411842a87c7 0xfc60ab83931331 0x100e0ac8d1d1129 0x2d22108c1a30421) (w 0xf442a6440b852a 0x1de4215440f960a 0x1f5c0d088f08847 0x31ea034c0690ff6)) (q (w 0x1a7a233c0690336 0x1a4744846715a2 0x2682034cdb10336 0x15b42e74467899a) (w 0x11c606f818488d3 0x201a246cc1713d9 0x1ffc40487fd0a56 0x13063e487f90fe6))) (q (q (w 0x144647c86211105 0x2ea2aec0891c79 0x2ee43b86050c92 0x15961428cf30505) (w 0xb622b6c4f11919 0x264445742d981a6 0x12b425786fe8b2f 0x10e421a86fe895b)) (q (w 0x10e650d8870886b 0x1a644f08a251bbd 0x251c45083511332 0x1e2a2e8c6450c92) (w 0x192473a419f833e 0x8f46a7460383fa 0x28c2190c3210c06 0x25941ba4605983e))))) (q (q (q (q (w 0x19d60d3891c8c5f 0x19de08781110e7d 0x19dc33cc61911f5 0xc86324894f0642) (w 0xc8411e8d551ce9 0x22ba190c6031712 0x110e44a85970886 0xe0a2cbceab1161)) (q (w 0x2b5a301c37f1702 0x7cc68f468193c6 0x2b5c0a28dc88d0b 0xe2c2c288ce8d13) (w 0x185c004468b870e 0x1a9e1ef85788d3f 0x1aae077863d03b2 0x170a356c34510b9))) (q (q (w 0x6bc64843298652 0x1b2675e8cdc8d6f 0x60a366c31b186d 0x27c01346d582be) (w 0x1b860da80aa804f 0x1bae4918c3d11d9 0x246237cc6471631 0xf7c72747118d3e)) (q (w 0xb4c5aa85790736 0xa843c245798592 0x1c6e559890c8e2f 0x201448c81a50f79) (w 0x1c9e69f83828e47 0x1edc3ff81a30b2d 0x66c3938597964e 0xddc4eb83ea8e4f)))) (q (q (q (w 0x1cce14a8a788e57 0x23da3a6c6190011 0x1d4e32681e30aaa 0x1d4a3b1c61911b1) (w 0xc345de8111006a 0x1e3c580475385a6 0x202440787c909ee 0x186445647798ffa)) (q (w 0x1e2634f88048efb 0x1e2e5cf84cd0229 0x18fc6978cbd11ed 0xb4c164858d16aa) (w 0x1e2c1cf8a2e8f1b 0x1e1400582d10f1a 0x1d4c5258b550aea 0x18323c6c2c905a6))) (q (q (w 0x15e2243cdf9090e 0xc345188281054a 0x22c3c68753047a 0x393a306c0390ea6) (w 0x1ac0c180eb0252 0xdfc3938a7302c6 0x1c9e52587530336 0x20244a38ee71219)) (q (w 0x246c77389028f47 0x1eee3d18ad50ffe 0x2244048ad50ffd 0xcdc4a247bb8f76) (w 0x1c4434f8c311cea 0x8742aa8578866f 0xb4c5aa878d061a 0x8ec13647c38592)))))) (q (q (q (q (q (w 0xcde19b8e7e84db 0x1f0c13687850ae2 0x1e2c0c78421083e 0xb442758df90c7e) (w 0x1c9c52587530016 0x78c3c682c916aa 0x1204076426d85a6 0x62c0c4863f025e)) (q (w 0x4be16482d1090e 0x1d4c136816300d6 0x2d4425088f68903 0x193c52883371a5e) (w 0x15c42bb83bb0902 0x1e3439387530016 0xcde16982c916aa 0x12067088b171471))) (q (q (w 0x121e3ff8a850ef1 0x365c6bf837d1171 0x1e8c41a828b052a 0x120604484810f76) (w 0x51c55d89c70325 0x120446d87d511da 0x193c2fc8a51090e 0x3c41d3818f0c7e)) (q (w 0x3a5a240c5550aae 0x120408a8d170e9a 0x45600581e316aa 0x4540b1806f025d) (w 0x9b419b87850af2 0xc3416482d105a6 0x1834525878d0ea6 0x2a14580406f8e4e)))) (q (q (q (w 0x1be326806e822b 0x1ba097cc3f11cd 0x329c3ff406f8672 0x38045148d9884db) (w 0xcde401891685a3 0x282178c3db05e1 0x357c3b743db8336 0xb4c3c28d650626)) (q (w 0x10b2164c06f0592 0xfb41f442d3891e 0x23740a587da8903 0x225c481891b1246) (w 0x22438d414b94a2 0x239c4a987e31012 0x192424a888c890f 0x1fd43a688b109e2))) (q (q (w 0x55c1048194891f 0x125614f80388413 0xf262e083c90099 0x4119859b0e66) (w 0x19f435886bb03e2 0x28ec1a9820b0ce6 0xa544c58d9d03ea 0x2584373869d149e)) (q (w 0x19243a641f5832e 0x15242b18d248aef 0x63c2a9460d83f2 0x18363068c248ce7) (w 0x21ba0face8f03e9 0x18fa33ec621061e 0x184c452874d0bde 0x1dcc03e81b68d77))))) (q (q (q (q (w 0xa2c12d85c11462 0x7d401c41b79bd6 0x18844378557036e 0x20643f9861d113a) (w 0x19cc12488990c26 0x22946e288a101e2 0x6de30e889d0c26 0x17043b98e8f00d9)) (q (w 0x6dc18941f5852a 0x3714450859b0d76 0x1884437867d0bde 0x148444f8613114a) (w 0x123c30e889d0e9a 0x227430988a50c1a 0x15dc310886f0c3a 0x1b43ae41b78e9a))) (q (q (w 0x1fcc4488e8f1372 0xa5444c888f1032 0x1d34290889f0a3a 0x96e01c861d113a) (w 0xa46e286071931 0x6dc0fe825b1142 0x21bc247874d0c1a 0x229430e889d0c42)) (q (w 0x6de2bb889b0c26 0x103c091802918a1 0x96e56585691a42 0x48a2f7c6091b89) (w 0x183616686091632 0x1b43a0856d112d 0x20643f988911d1e 0xe414a8899111e)))) (q (q (q (w 0x227412d88a1137a 0x184c452848b0c3a 0x19ce3a6862110de 0x223c40c81f50fe5) (w 0x307c63141f59132 0x19f60fe83b90016 0x7d42cd8645113d 0x15c4628867d0072)) (q (w 0x228430686730aae 0x227445281b704b6 0x1884245857710de 0x1354309861d0e9a) (w 0x112432b41b7891e 0x13dc06c8ad71696 0x122c195847f19f6 0x184c30e86190c42))) (q (q (w 0x1e4c51289e10d22 0x3660ab8a990d32 0x18744028e331231 0xefc1e185be83eb) (w 0x302430e88d884b7 0x30440fd8cb511c6 0x3e418983111a06 0x1f434487f8877f)) (q (w 0x3c415e830d0502 0x191c0ac87f88893 0x17e432a879b130e 0x28fc224830f19fe) (w 0x66c1a1825d0c8a 0xdf407788ed0faa 0xa743d783831bd6 0xefc07880f903ba))))))) (q (q (q (q (q (q (w 0x14946ba41599122 0x56407c81f319fe 0xdf42428bb2877f 0x5641df82a90706) (w 0x314c0f9899282b3 0x112665d87fa877f 0x187476a81f51289 0x254c27b85d083eb)) (q (w 0x20244868e110fc6 0x98c695447f8c8e 0x33c2247cad10706 0xdfc1c18edf04c6) (w 0x15de187862515a2 0x23722dfc681156d 0x5642e8c0390092 0xc3c1ef8b0e82b3))) (q (q (w 0xf7e16681230ac6 0x2be40198b311a55 0xac46ba46738622 0x273c1bf838302ee) (w 0x28442ee83ea82ef 0x28943c983310563 0x26640ab869913c2 0x3c45be45dd89e2)) (q (w 0x2f9423984310622 0x177403e828507a6 0x236c27887f902ae 0x33d4322864b11d2) (w 0x5dc0cd88ed11ba 0xaac07c837d0686 0x1f42188a5a82ef 0x9a453787d50b9a)))) (q (q (q (w 0x19443068c530f5e 0xdf446e8cf511b6 0x37ac44881770a46 0x5642e882ab01f2) (w 0x5dc3238e7e82ef 0x5642e882ab1bd6 0x15d43f741778ff2 0xaac07c817703ae)) (q (w 0x15e20acc1590ba2 0xdf45d8879d173a 0xc3c10c8b5482ef 0xd7419c835b1b0e) (w 0x39fa10cc64901f2 0x7ec0fe8d2b07be 0x34b4164830f03e6 0x56407c8a4b0ba2))) (q (q (w 0x15e62a58b0e8673 0x1be187806f0625 0x21a2e8c64902b1 0x3714590867f0256) (w 0x286c0de81e31752 0x34ac1ad837d0c9a 0x7dc18885d11b5a 0x180c0378c1b0592)) (q (w 0x3e419c81591496 0x5662ba85ce810f 0x3a120dec5371521 0xad41bd4339852a) (w 0x3460545cf836a 0x50e15c81428ba3 0xed233ec4f70d45 0x68c36643b58732))))) (q (q (q (q (w 0x15de30185768347 0x2e42066c0cd181d 0x34c252467f8376 0x4860d7812081a7) (w 0x2b3a252c2cd0df1 0xe741da46819b5a 0xed60ee858c873b 0x832252c6090949)) (q (w 0x13c4267420d821a 0xe0ab8002899f 0x1fba2c6c4ab19b9 0xa2c6e546a38ad2) (w 0x17b62f684a08d77 0x1b362c4875704ed 0x108c21683ad11dd 0x108e0788196875b))) (q (q (w 0x3e43128c1915ed 0xf561ea85788df3 0x32cc2aa859514c5 0xdf41ad86f88af3) (w 0x12a4620435b8dea 0x2be425885f1061a 0x24640ee81d71482 0x3e464380390092)) (q (w 0x2be4678876e8b2b 0x2eca2f8c0f90c4a 0x29041be83830c92 0x16542f881d9042a) (w 0x3684602459581f2 0x24642ca830f0626 0x15da2cac0390092 0x22434487db0366)))) (q (q (q (w 0xaf444b80f10ffe 0x21c187806f0626 0x17c6024892301f2 0x12a468b46898072) (w 0xc3416a88f307aa 0x3e43a180390092 0x1f6c1b2848e861b 0x30640cd819d06fe)) (q (w 0x246a0cec0f90c4a 0xd6c44b82290c8a 0x369468b868d0516 0x1edc3ff8089033a) (w 0xc446ad80f1020a 0x7e41008833061a 0x1242ca868903ca 0x15e20cec0870072))) (q (q (w 0x1bc6028d4b006a 0x3e40fe8d5d1822 0x290c3558704861b 0x30643228c831a22) (w 0x1bc0ce830d0c4a 0x352c18783130196 0x1a9c31e448f81f2 0x3bc31382f50e0a)) (q (w 0x1bc187819d061a 0x313c1be457981f2 0x30646a5848f1892 0x15e41ef806f0c4a) (w 0x38bc07c819d061a 0x32e18783130196 0x10ec39a8a1f0759 0x36448143ad991a)))))) (q (q (q (q (q (w 0x248c44b87b711e2 0x1304082810f075a 0x29441888e2f08fe 0x29043d785eb0c8e) (w 0xd6c17c819b077e 0x1f413e837d0706 0x7cc04386251832 0xc340658c8703f6)) (q (w 0x2e5a06cc0f9033a 0x29bc1be43ad8b36 0x3e41ef86f9053a 0x67418680cb03e6) (w 0x149452040d981b2 0x3e41868c8701b2 0x3ba06cc19d0196 0x36432686450a4a))) (q (q (w 0x67418680cb190e 0x12410c40cb81f2 0x36607c803902ee 0x3640f982a906b5) (w 0x27d206cc0f900de 0x321c0f980ef85f2 0x32c04586251832 0x5de07c82a906fa)) (q (w 0x1214140823706d5 0xdf41c181b302ee 0x36406582a90116 0x1ffc2df87da82ef) (w 0x15dc15e80f10366 0x225c07c830f0626 0x7640eb8a66833b 0x248c0ce820515b2)))) (q (q (q (w 0x3640bb80390092 0x3ba06cc0cb0016 0x321c56c827d042a 0x15dc00586251832) (w 0x3640cd837f0706 0x1a2206cc0cb01f2 0x39ca077c0d914d2 0x66c3ff80890cda)) (q (w 0x3c44c687fe82ef 0x1f6c0bb837f19ee 0x4400581f909b6 0x225c3128c190196) (w 0x3640fe80390092 0x3e404380ef03ca 0x794043817713ce 0x7e426d87db112e))) (q (q (w 0x306406580110016 0xe402480f90c4a 0x5de06c80ef03fa 0x192c48f877f1205) (w 0x278451287930c8a 0x66c0448e730d32 0x5dc14583830ffe 0x1f6c44b8923010e)) (q (w 0x4400581f909b6 0x3e43128c190196 0x3bc0fe80390092 0x176c171417781b2) (w 0x299432a81490a06 0x1e4c52b8bad1b4e 0x5261a889e114ea 0x1b0413b80890ffd))))) (q (q (q (q (w 0x1ee448d82290292 0x225c26d87db02ee 0x3e43128c1905fe 0x79406580110016) (w 0x248c48e808703f2 0x3bc0fe80390092 0x193c481414981b2 0x248c04380891c2e)) (q (w 0x193448d86030336 0x3bc0fe80390092 0x5260a480f901b2 0x1ffc0a484db0fb5) (w 0x7e40fe80390092 0x2c00880d901de 0x3e43128c190196 0x36941458c5c8197))) (q (q (w 0x21c13787090ffe 0x1bc0f2864d03ee 0xc4407886030336 0x30640658c1b0592) (w 0x286a06cc0f90c4a 0x189460c82ab0d0a 0x3be07c806f0196 0x3bc01c804901b1)) (q (w 0x1a0459886a281b3 0x3e41be80cb0c8a 0x3424669867281df 0x306418880330e12) (w 0x3e41be80cb0c4a 0x1ffc13388968293 0x21c0a482bd1236 0x1241be834304de)))) (q (q (q (w 0x9bc07780d903ca 0x1262f880cb0576 0x19141558deb0e21 0x21e02480390196) (w 0xbe431f84a50d3d 0x21c29189191436 0xe406582ab1bd6 0x29ba077c0f90092)) (q (w 0x3bc37c814988f2 0xe0c50d808719a6 0x32c02480390556 0x52450d408781f2) (w 0x12401c82ab0706 0x30d43a240ef8196 0x30d43eb414993ca 0x1cd40a48d5b1202))) (q (q (w 0x66c224819712c2 0x12401c82ab0706 0x352c03e80870196 0x23da0a4c31101e2) (w 0xe7c52c86450916 0x17340a4848b09a2 0x12ac095808b012a 0xbe418885730c7e)) (q (w 0x37ac1b584731a12 0xe415583831436 0x32c07c80d90092 0x2560658b8d01de) (w 0x15c5cf84410149 0x100c3c4414986da 0x294428a8741130e 0x52412386450c96)))))))) (q (q (q (q (q (q (q (w 0x3c4255812b0442 0xd9417c83110c7e 0x29140fd8d7308e6 0x3bc04a8287050a) (w 0x37ac50d86251832 0xe415583830336 0x3e406580d90092 0x32944024049810e)) (q (w 0x2560fa8e30810f 0x22c44558ca30fa5 0x32743db40cb915e 0x1f2c26f40d99d6e) (w 0x1ed407b887881df 0x4ae2788e8681f3 0x5bc0b580550319 0x244c2af88a680ab))) (q (q (w 0x526476880f129a 0x5ae3d583271149 0x5de5f1821d17ed 0x137a0cecd490071) (w 0x55c44841d99546 0x34620fac7f911b6 0x30ec0c541f782ae 0x35ec4308194842b)) (q (w 0x87602d816e8433 0x229c4a683ed07e1 0x99e476880f1226 0x1bac13eccb11225) (w 0x29ca164c8ed12a6 0x22fa186c19b0312 0x13c463f43118ef6 0x390c74389ef1b72)))) (q (q (q (w 0x1a6453a8d1a86b7 0x161442b842a86d7 0x65c18d821e86db 0x225407c87b5115e) (w 0xd2c108421f90f2 0x7d444888ab0f62 0x3dc0ba41f590ea 0x654704806c8637)) (q (w 0x261c330808901ea 0x20241ca880c86fb 0x35ac1a584cf177e 0x9b43f987f50f42) (w 0x1fe43fe87ff101e 0xd4c1be43df8b2e 0x13c46338b670e82 0x223c44c87ab1d7a))) (q (q (w 0x189444a88911032 0xfc60838c4c86fb 0x1f1a224c9750269 0x239a0d1c88b0346) (w 0x332a239c8090112 0xd5c45344798092 0x61a23fca330fa2 0x390446d405580aa)) (q (w 0x12161538716830f 0x123e0d780770311 0x17142e0843b1db9 0x13061a58ae0894b) (w 0x29c05281af154d 0x13362668642899f 0x134623e895f1611 0x103620680490175))))) (q (q (q (q (w 0x136e45d843b1155 0x562281c43b1141 0x9046a74159854e 0x146421b8db48a4b) (w 0x95433145738a2a 0xdd410786591796 0x92c33f425586ee 0x146198832f00a2)) (q (w 0x1b52129c3c704a5 0x1ce432c43c781be 0x15a42688ba88aef 0x15e60868bba89a3) (w 0x10922c2cd7910c1 0x38a443c459580be 0xdce1b985c28b7f 0x319a2edc2950b85))) (q (q (w 0x34142aa45eb8956 0x145c12985148be3 0x1b9c39a837706ea 0xd2434c89610d22) (w 0x180e32380dc84a7 0x2aa2336c00d18e5 0x27ea339cc930836 0x128a16ac2d50192)) (q (w 0x169233fc455098a 0x2240d146819396 0x68e40788ed1182 0xcca0b8c1711cf5) (w 0x113c6e1468592d2 0x137400f804b089a 0x276c6388429192e 0x138a00fc3ed143e)))) (q (q (q (w 0x19d4404404b82ae 0x2ee44b1896c889b 0x25604a840c8ceb 0x330a344c29510d9) (w 0x91c3f7800b17e6 0xaac669856504ba 0x12c425345659436 0x8d415082828963)) (q (w 0x17b45b5469183f6 0x1e9c41c83a507a2 0x2e7c4228b07074a 0x17b62b48cf50ce6) (w 0x12d625a8d251845 0x157410f8d891171 0x191c1ef81f50112 0x2417f85970346))) (q (q (w 0x68e01c832b0c36 0x14840d1856302e1 0x2ea42b484cb0516 0x2ec30d80090bda) (w 0x153a0b8c2ff0c42 0x17b42b481710406 0x188405d861b0012 0x2ec2f682ad05fe)) (q (w 0x186c00482ff0c42 0x68e15d8a1482e3 0x68a0fac64514d5 0xbfc74381f50db2) (w 0x5c4195861b0012 0xab401c828b0c2a 0x7d61a58dd68347 0xfb47438ab9142d)))))) (q (q (q (q (q (w 0xbfc72186151296 0xc246df82848407 0x19bc4cc896d00fa 0x19141018731130e) (w 0x55c0d1861b0012 0x5c440682ff1c86 0xc1428d42038c2a 0xd2c0fa896d0612)) (q (w 0x66c1c18310843f 0x5c40d182030c2a 0x66c1ad8a168407 0x186c00486450706) (w 0xe472181570346 0x5c417f8615101a 0xc440fa899a8347 0x20340ab82ff142e))) (q (q (w 0x3a1c0d18615117e 0x23ac10180390112 0x5c440682ff1c86 0x186c00486470c2a) (w 0x80e32380088347 0x684402435b8c36 0x48c6c843df8c3e 0x268c30d80090cba)) (q (w 0x146e0d1861f05fe 0x20122aec61f0e45 0x145439a89db1622 0x364c6d584f107da) (w 0x246447186450c8e 0x186c00489450956 0x15740d1861f05fe 0x268c31080bb0996)))) (q (q (q (w 0x146e28d81a305fe 0x32dc0d08ef10fbd 0x187c0d18919100a 0xc24297469f8a36) (w 0x1f7c524804703ea 0x20dc49288cd0656 0x1582297c61f100a 0x65403e82b300ea)) (q (w 0x22dc297880503ea 0x146c4a2869f1d16 0x146e0d1861f1232 0x146c0ab86471b55) (w 0x2417f861f100a 0x364a28dc1a30c36 0x201407b8d810c8a 0x3ac41ad8dab09e2))) (q (q (w 0x24644a2869f0a36 0x238c17f861b0012 0x2b9228dc61f0346 0x14be1cd84c308aa) (w 0x268c493851b1932 0x188405d861f0346 0x68e30d800905fe 0xd0c2e78ef11b21)) (q (w 0x32341f58723196e 0x28444ed87350f22 0x30b448c84f1100a 0x25144718dab0346) (w 0x18242fc861f06b6 0xbfc4d1861b0012 0x5d426687228a37 0x32f40788399100a))))) (q (q (q (q (w 0x146c22384a315ca 0xd6c4a28dab124e 0x10ec4d186210176 0xbfc0d18c2d1232) (w 0x2e52266c61f11c6 0x33ec32b879907be 0xcac2fc84cd0fbe 0x13c447181a3185a)) (q (w 0xd6c4a28dab1232 0x268c31f861f05fe 0xc6c40243df85fe 0xd6c6d584cb1d62) (w 0x238c0d18c2d0876 0x2ec4d183df1232 0xc6e30f82ff0c42 0x2ec4d184cb0ab9))) (q (q (w 0x11aa266c2ff0c42 0xbfc1ef84cd0636 0xb5c4328ce68637 0x5c1fa881e85af) (w 0x279439f87070dca 0xd941b3801487bf 0x17c457883b8899b 0x7ec6b3451b9a0a)) (q (w 0x15860fb89108abb 0x1b2c32380bd11d6 0xdd411382df041e 0x1b9c199833106ee) (w 0x1a644b089e1144a 0x22fc17f8955126a 0x17c64a58049101a 0x1cbc22384590ac1)))) (q (q (q (w 0xe42ae8b251812 0x252c40688eb0112 0x17c40ca819301e2 0x158654a880d0ba6) (w 0x17c60ab86471221 0x20342f88e370ac1 0x9da2b0c049117e 0x278436183351502)) (q (w 0x17c60ca86990d3a 0x34c17a806f05b5 0x2ea457c863f040a 0x2c60d780b081a7) (w 0x371a08fc11f0d7d 0x12450c42058ad2 0x352c2928c0485b7 0x28c46ae81fd0626))) (q (q (w 0xb2c17983128c8f 0x189c32382411cce 0x19340fe8049116a 0xb6c6f586451aba) (w 0x90602488530c8a 0x124429827b1bd5 0x7f40c7870484f7 0x214c12081e3065a)) (q (w 0xab468342cb8092 0xa1c73383130596 0x7f445a8ab104f6 0x124429824103c6) (w 0x1244298d5d067a 0x7f408783b884f7 0x9040f1860504fe 0x124429827b1462))))))) (q (q (q (q (q (q (w 0x9ee02488531822 0x35746f582cd0909 0x316c1668d5c84ff 0x124429829f054a) (w 0x1244298deb04f6 0xaf615e8d5c84f7 0xb2e27684ef1055 0x1eda16dcabf0a25)) (q (w 0x66c1bf42f39d5a 0x1e92242c2f30f5a 0x12141b383651d9e 0x1edc75b82f30f5a) (w 0x1216324800885e7 0x22289ccb50945 0xeac25a46058cda 0xaa41c143ab8052))) (q (q (w 0x55c1a583308c8f 0x8e615082388c93 0x22336c34b0bb9 0x116400446458c8a) (w 0xb36166800888b3 0x22304c6090011 0x148400445f78bee 0x78e2e981e28a43)) (q (w 0x11922f9c5f30011 0x115400444658ba6 0x117e2e9845e88ab 0x22231c5d308c5) (w 0x17d4004445d88ba 0x17a62f480088beb 0x22328c5d30ca1 0x174c50946078c0e)))) (q (q (q (w 0x1a8e2e98b688d3f 0x2e0a353c8450011 0x260c00446ab8ba6 0x1b562e98b868d97) (w 0x224a36cc5d3180d 0x174c6ed46e58ba6 0x1bd62e98bd48dd7 0x2a5237cc5d311ed)) (q (w 0x174c73f47078ba6 0x1c462e98e3e8e13 0x22313c5d30c4d 0x174c5454717934e) (w 0x11d62e984748e37 0x32ba391c5d31561 0x37400447278ba6 0x1ce6543800881bb))) (q (q (w 0x5ca1dac5d30769 0x174c10641738ba6 0xf8e2e983e2841b 0x34ba091c1230011) (w 0x317c00447438ba6 0x158e2b180088e8b 0x2d522f7c5ef0011 0x174c569474d8ba6)) (q (w 0x183630680088ea7 0x22301c6030011 0x174c06945618ac2 0x1d5e546800881a7) (w 0x2233fc67f0011 0x174c16c42d585aa 0x17b62f6800885b3 0x146a297c52f0011))))) (q (q (q (q (w 0x9fc004451b8ba6 0x261d5800884ff 0x8321d5c98f1141 0x132c289420d8a1e) (w 0x144e4ff8d23021a 0x248c5ab834b06e5 0xf0c63745d3923a 0x1cd42868a1f003e)) (q (w 0x220c44585170b36 0x21ec43a8879110a 0x185c30d8873102a 0x19062558640803f) (w 0x53427b83510b01 0xa9414f8012829b 0x146e0fe851a8b03 0x17842ea8781065d))) (q (q (w 0xcbc2ec86548bc3 0x1d74529866f0f22 0x25141a585e10b0e 0x12445b864f113a) (w 0x194a197c6171cda 0x246427884dd0bae 0x294c3978791128a 0x24241f685890eb6)) (q (w 0x88c3848617065e 0xcbe2c78e950b32 0x2964274839f08c5 0x44130858f0b76) (w 0x1c145ef446380c2 0xc4c24e81bd0b8e 0x26f41968723050e 0x90c02e81e303fa)))) (q (q (q (w 0x252a2c3c58f04c2 0x17860f18d310c1e 0x1276321849d1a15 0x183c4a585691642) (w 0x186447c470583c6 0x178456581bd0e0a 0x98432885b9047a 0x17862c7832f03c6)) (q (w 0x146e0fe81c30a35 0x39da072c0e50315 0x91c122833d0a36 0x163c19782610bc2) (w 0x118c2c38e768bc3 0x163c2f0864f048e 0x1786197859104c2 0x81661182790409))) (q (q (w 0x118c2c387058e4e 0x78c2c886510b72 0x163c1308243065e 0x161e698872688c7) (w 0x16e411e832f03c6 0x1646130858f08c6 0x2d0c069818f1a15 0x34e56585691642)) (q (w 0xfb440680890d99 0xe430787111222 0x6f4069830f03ca 0x16e41cc85911596) (w 0x193c19e823d14b2 0x88c2cc800b08c6 0xcbc2c781e304c2 0x146c38240d38bc2)))))) (q (q (q (q (q (w 0xcbc0f18245067a 0x163c06982470b72 0xb3464540d384c2 0x259c13f81bd0af6) (w 0x121412182470a6e 0x916130858f0b72 0x34c12282031c85 0xcbe22381f6859b)) (q (w 0x111c26e84f1142d 0x17e42558636867b 0x1cbc19e85f70942 0x1f3c2c482d70eb6) (w 0x3a1c4d0867d07da 0x185474f8db913de 0x338c2a48011090a 0x16642ab85c71986))) (q (q (w 0x16e42dd82430446 0x1214123805700c2 0x34c122858f04c2 0x285216bc787059a) (w 0xaac74f8e871356 0x1b9c16b8c5d0516 0x163c2dc84850486 0xb5e069824504c2)) (q (w 0xcf66dc8ced13dd 0x88c2cc82d714a6 0xb3406982450b1e 0xb3606982451346) (w 0x19541a1834b0871 0x18ac19e8a530f22 0x166430a8e9f1d0e 0x16e424282430446)))) (q (q (q (w 0xb3412282610b1e 0x80c1228e4301a6 0x91444442cd81a6 0x16e416688a50346) (w 0x34c24282610b1e 0x17bc291860c848b 0x37141038d58859b 0x1824123805d0016)) (q (w 0x90c0ac81bd059a 0x91452c841b090a 0x34c10182610b72 0x5bc0c4405d8b1e) (w 0xf242e140c38186 0x6f621f869281a7 0x21d2103c43b1581 0x90e44188850b6e))) (q (q (w 0x9163f081a1100d 0x21e2130c0850331 0x276c5a582d78c9e 0x30d45ac87350bae) (w 0x12ac44583570a02 0x1fc426580d90f9e 0x330206cc72710f6 0x21c473686e517f2)) (q (w 0x2ffa06cc72701b2 0xb5c01c87f1176e 0x222c61a8741130e 0x132c3d4887b0352) (w 0x1c9c06c87cf0956 0xcf60d087f081b3 0x1fc21abc3991339 0x2d6433785d915ae))))) (q (q (q (q (w 0xd4461a85010e82 0x1f3c25581a91116 0x36643d80d910de 0x3643d484cb1935) (w 0x6a630c80ba81b3 0x132c39340d981b2 0x106e09880a28793 0x205a1e4c3c90351)) (q (w 0x4fc0b181931a2a 0x2fb43a980770312 0x1d044c38e6d01b2 0x222c3938b9f18ce) (w 0x21ec255864f10f2 0x1dc5a6443990fe 0x21fc5cf80d90872 0x2ec0d287270986))) (q (q (w 0x10e643d87a90c32 0x21c45758d351109 0x13c41a1835f0cb2 0x1cdc3c987271cda) (w 0x193400f446398ce 0x134444288750876 0x1c9c26384630872 0x2ec44584f11cda)) (q (w 0xf243d481a50c32 0x12ac43f864f10f2 0x7e3f8887b01b2 0x1f407884470435) (w 0x21e44cc896d1422 0x132c5cf85070842 0x1cd4206898713b6 0x12ac28a86190e82)))) (q (q (q (w 0x21bc3f8887b01b2 0x21fc4af84eb003e 0x69c1bf88708437 0x336401f86e08793) (w 0x21c40c0836517e2 0x6940d383c90f52 0x1fc443d80d90436 0x606393887f12be)) (q (w 0x21ea10dc19b0705 0x119a19ec7cf067a 0x66c43f813d12ea 0x10e617388708843) (w 0x119e074846399b2 0x28c05480770842 0x10e2210c33d0336 0xcf40cd817d06f6))) (q (q (w 0x4f44ba8cd682fb 0x10740cd887f02fa 0xd9466c451b8136 0x257c01384390a47) (w 0xcf40cd887f027a 0x108428d80a108ce 0x21c2013c33d0336 0x9c04b82e70706)) (q (w 0x148c55e40978336 0x108619e819b0156 0x21c421080930435 0x25c40b80c905ce) (w 0x9c0cd8133005a 0x6140c086028127 0x44035805b022e 0x4f4099802d0126))))))))) (q (q (q (q (q (q (q (q (w 0x9e013833d0336 0x25c0cd817d0155 0x9c0748463004e 0x98c1b44027867a) (w 0xcf45f884388127 0x372013c027007e 0xf243f840978c1e 0x9e013819b10f6)) (q (w 0x4ce2cd83ed0651 0x9e0138beb0f51 0x3a7a0bec7610dd1 0x1d405541818346) (w 0x161c44242b38566 0x2e7c05d42e783c6 0xca643f86190e4e 0xca444288f505cd))) (q (q (w 0x9d2173ce6d0e4e 0x155c2a981e5176e 0x10ec427828b10da 0x9c66e874113e6) (w 0x21c45f88bb4867b 0x12ac2ab85710d12 0x2fc46a043c9804e 0x9d414a88710dca)) (q (w 0xcf45db855303ca 0x33743a089f3109e 0x2edc216433d804e 0x3641e4833d074e) (w 0x10ec3938e6d109e 0x21ec66e8735143e 0x21d4255802705ce 0xcf62ab8b4085cf)))) (q (q (q (w 0xf262ab84931be9 0xb5a210c2ad0ce5 0x155c2a683a70486 0x220c0f1859b135e) (w 0x221466e8735143e 0x1084326802710ea 0x12ac1ab888b1cda 0x6bc173832910f6)) (q (w 0x1084442424381b2 0x7a16bc8750876 0x59440b401f8486 0x934118424382c2) (w 0x325c2f18331066a 0x199435e8b931422 0x1cd4079866f13b6 0x10ec66e8ac50e82))) (q (q (w 0x2140408421110a 0x9c439881510ea 0x132c3d48e6d02ae 0x1fc400f886f0352) (w 0x12ac43d832904de 0x1cd4722423185ce 0x12ac118899912c2 0x21bc3f8887b004e)) (q (w 0x2f0c4384231803e 0x19cc445828b0556 0x9361738329004e 0x108653c864b1105) (w 0x3643728bf11ba5 0x166c5c7443985ce 0x1e4c39d8a4f0926 0x29b421244638e6e))))) (q (q (q (q (w 0x220c02883fb0bb2 0xa6403b846310fa 0x10e44388bd10696 0x1ea4137888b0842) (w 0x19bc06c85070996 0x1cdc3c9873b149e 0x1bc4126888510ea 0x6a416b85190e82)) (q (w 0x12ac013832905ce 0x8c443c8e6d10f6 0x221200fc01f10de 0x1264590854d067a) (w 0x78c5a2824309d2 0x364283864b1106 0xb5c28c873b149e 0x12ac013832905ce))) (q (q (w 0x7c209888b10f6 0x8c443c83291cda 0x254a00fc7270352 0x1462188a2717ae) (w 0x230206cc4111241 0x2eba118c47f14f6 0x185c6c8424d8f22 0xb5e0f081db03be)) (q (w 0xb5a173c2ad19e9 0x14cc30d887f137a 0x183c60c42d78a6a 0x1f7219ec4850653) (w 0xfb41148da9163e 0xe8449584f119a2 0xca41018645120e 0x213462d834b122e)))) (q (q (q (w 0x23840f081df03b6 0x10c4145809f0136 0x14dc29a85c919ea 0x77c19e889b06d2) (w 0x26e173803903c2 0x145204fc3290c89 0x29943cc89c90c82 0x80c48384f1066e)) (q (w 0x245c29a85391526 0x21341a5809b125e 0x77c0f081db18b6 0xb5c04f892b1136) (w 0x21fc30a8c1885cf 0x14d429982e7137a 0xe419b83f485cf 0x213404f892b05ce))) (q (q (w 0x316c46585291136 0x245c0ef81e103b6 0x5ca04fc09b125e 0x24ea173c10d0996) (w 0x337439d8a4f0e66 0x24ac19b86d10956 0x24dc470843b0c9a 0x27c48b84850c1e)) (q (w 0x77c0f081db18b6 0x26e01c809b125e 0x27c04d82d70909 0xe9c21d82da8137) (w 0x13c41f6892f0956 0x5c4368854d11c2 0x249c44d89071256 0x12141018645126e)))))) (q (q (q (q (q (w 0x14cc30d86150c3e 0x26c024887f0a6a 0x7840ef81db109a 0x3334419409b922e) (w 0x25b40ab8392813f 0x164031818482e3 0x6be0d78dcc80c7 0x76e118847f1119)) (q (w 0x229a0efc96f117d 0x29ca0f0c91302e2 0xe8a031c19b00c6 0x85c0b642318636) (w 0x6c41548cc30142 0x222a02bc09b00ae 0x21ec43c886f02ea 0x1520b6c7f1004e))) (q (q (w 0x28420c82b51026 0x16c0388ef10146 0x6c404d816302ca 0x1b8202dc09b12ea) (w 0xd941b38013056a 0x1c402d8183003a 0x45c094812d12ea 0x12400581130362)) (q (w 0xfc089401d8136 0x31da02dc0490016 0x119406e40718136 0x16c0388dba822f) (w 0x12400581130362 0x2c08981b1027a 0x4a02dc01d0092 0x16c0748ef10b9e)))) (q (q (q (w 0x26c024800b0226 0x16c568807080b7 0x12400581130362 0x1c40bc8b3480b7) (w 0x7402d8aab0362 0x76024800b0226 0x45a02dc575137d 0xe92038c39f0a0e)) (q (w 0x26c4ba41298136 0x5604d8014825b 0x3a009c09b0025 0x26c5cf400f8136) (w 0x5e604d895e827b 0x1b2a0d8c09b0a09 0x26c62942178136 0xb6e04d8d2685af))) (q (q (w 0x35ca194c09b14fd 0x26c37a43378136 0xe4e04d83d2867b 0xf121d0c09b1931) (w 0x26c73343a58136 0xefe04d83be878b 0x12d21e9c09b09a1 0x26c26643fb8136)) (q (w 0x9fe04d827e8823 0x1602004c09b0011 0x26c22444218136 0xdfc1518b388137) (w 0x5343ed89f70706 0x80c4818485112e 0x19bc4ed87930c36 0x246c3b987670ed2))))) (q (q (q (q (w 0x536491804910f6 0x361c2ab861b0ac5 0xa2c151829d0b82 0x21ec5ab814d0706) (w 0x53640d891d0092 0x5360a682ab0705 0x188430d85ed0175 0xaac024887b1856)) (q (w 0x186c242429d9036 0xaae024887b0547 0x240c6bf884115b5 0x246c49182030f72) (w 0x21ec15588970c36 0x53614e814d0092 0xdd214ec29f072d 0x2a9446b429f907a))) (q (q (w 0xe2c1c386c114ea 0x1c30784848557 0x65c2e0830b0a82 0x1d7452989870ece) (w 0x223c46b859b154a 0xe1c15589a504ea 0xe441c6838f0716 0xa8c0d1888e8557)) (q (w 0xe241c3804a8547 0xe241c3826a8097 0xc2e4ae88c884d7 0xc2a1bfc203118d) (w 0x2574461430b8e2a 0x235c135872d0e2a 0xa8c4688387070a 0xa8e464861b06fe)))) (q (q (q (w 0x23221bfc61d1199 0xe2c1c3875909e2 0x80c46388d70712 0x21541148645119e) (w 0x12144478645119e 0xe26151887304fe 0x23321bfc8c506fe 0x17ac5d7438f8c22)) (q (w 0x144c4478ead0723 0x1e441c788d5090a 0x9ac27889db0e6a 0x21cc02488a911ae) (w 0xe2410188c70546 0x1cb21bfc8c906fe 0xe1c1c2804b0616 0x12144478203118e))) (q (q (w 0x1fdc1bf88d11186 0xc2e1a489e88097 0xdfe02586171199 0x1c4c512826b11ad) (w 0x1fdc1c383851b32 0x230c32588c71192 0x69c14a82aa84d7 0x21cc02488a90fee)) (q (w 0x324a155c8c90546 0x308c2cc81e50db6 0x27cc53a88d10d16 0x1c6438982ab11aa) (w 0x230c6cc80890c1e 0xe1413588cf03c6 0xdfc3fb804b070e 0x162c68985c484d7))))))) (q (q (q (q (q (q (w 0x1c4c50f8a750ece 0x2344461895d0876 0xe1430788d51846 0x7f4464838b070e) (w 0x15fc0f189bd0aae 0x215415188730096 0x65a155c37f04d6 0x1bc44c383790d76)) (q (w 0x1f46ac88d08713 0x230c1c5c42f12ba 0x23241c383850e32 0x2154151887303fa) (w 0xe2a1c7c37f04d6 0x33921c2c387070a 0xde416e88d1009a 0xf146ac8377068e))) (q (q (w 0xa1c44786270516 0x208403e8a310ebe 0x22a43fb81a7071a 0x1bc415588cf0a76) (w 0x183c50f8767071e 0x21541bf81fd070a 0x21cc02488c904d6 0x3042025c04b0546)) (q (w 0x12c0cb828781e2 0x12445487f7034e 0x215415188731192 0xe3c4c3837f04d6) (w 0x5540ca404b9186 0x3cc69b426b8102 0x19340f142a38096 0x150c68d42ab890a)))) (q (q (q (w 0x1cb438a876d1b32 0x2ae4458437f87da 0x1fd40ab837f1182 0xdfe1f68229116e) (w 0x1d321c2c3a10b99 0x15c40fc87450ae2 0x13c426d8d4283f3 0x1664458820d0b2e)) (q (w 0x22ac2d888bb1182 0x8362d9813d0c8a 0x8341c3c64b115d 0xe1a0fcc1f918b6) (w 0x22c426d8b0109e2 0x18fc45d85570bf2 0x23042cc8ba90c86 0x1fd412d84b2841b))) (q (q (w 0x170c147829312fa 0x1cd439d8a1f149e 0x136c2cb89af0a32 0x22c42d788bb1156) (w 0x834255813d0996 0x166440e81f905ba 0x7e6120853b0c4a 0x8c1e180531b85)) (q (w 0x1a5412c8ab50166 0x12c21d808919be 0x8360d2892280a7 0x209c3858c130a61) (w 0x115c071425b80fa 0x142423b832881c7 0xe2e54f81928653 0x834407438d82ae))))) (q (q (q (q (w 0xe3e26587c0841b 0x1462150c2a11365 0x191a169c71905a6 0x143c4424397836a) (w 0x22ea1e2c61b1bd2 0x3b1c28a442f889a 0x11264b087350873 0x2f44199820f0459)) (q (w 0x1bc4337819f06ee 0x1d0421c419f8096 0x12445d83ab033e 0x2b407b80f5110a) (w 0x228409f892d107e 0x5843f181a102d2 0x11240c940ad9012 0x251c25184ab015a))) (q (q (w 0x68406880c9027e 0x192c40481610fc6 0xeac10840ad923a 0x11c48e419f9176) (w 0x2024496883f12a6 0x58445082c30fc6 0x846442804b02d2 0x1b744fe84731ce5)) (q (w 0x4fc3228e850666 0xeac3f188a11012 0x58445d81ab02d2 0xe3c25141ab8072) (w 0x18646f488fb015a 0x6ae0d580d10192 0x24fc116c6170405 0x2b41c787568587)))) (q (q (q (w 0x3243108eaf11f6 0x221430d8049110a 0x132c3ab40ad8092 0x1f043108eaf11f6) (w 0x27ec1088885033e 0x32409f80ad0356 0xb0c4048169019e 0x2242f840ad82c2)) (q (w 0x239c1f080391d0a 0x186447d86770c96 0x228400888850406 0x3282067c35b0a76) (w 0x19bc1bb8375041e 0xa2c53041698de2 0x23c0528e850112 0x1c8c1f082210072))) (q (q (w 0xd2c27484170826 0x254c0d8864b11ce 0x22ec26384cb027a 0x12422d8a0f0cee) (w 0x18646f4888511f6 0x33c61982030c36 0x2b4008800d1142 0x193c40482c30a76)) (q (w 0x1241e28596811f 0x186c30c888511f6 0x23e101808f0586 0x2b627889cd1771) (w 0x33e4e485eb0945 0x19920cfc04b0449 0x12c33341ab8096 0x88602586fc8423)))))) (q (q (q (q (q (w 0x1bfa112c04b1055 0x12c35242c38096 0xeae025865a871f 0xbb21e2c04b0cbd) (w 0x12c3bb42ed8096 0x104e0258bce87c3 0x7a221cc04b1789 0x12c2d441e98096)) (q (w 0x11360258db28893 0x36d20e7c04b039d 0x12c1fa44638096 0x11e025804687eb) (w 0x25fa080c04b0201 0x12c3a444678096 0x11fe02585aa88ef 0x1afa036c04b00d9))) (q (q (w 0x12c01d44b58096 0x13360258de08077 0x10d2256c04b0959 0x12c0de44358096) (w 0x13460258572837b 0xb2a129c04b04a5 0x12c08f42cb8096 0x47e32289468097)) (q (w 0x2fc2118c2ff0461 0x4400e45058092 0x60617f8180803b 0x159208bc11708c1) (w 0x186c43844618092 0x142673682028a0f 0x2512287c61d0819 0x38b4426451b8c2e)))) (q (q (q (w 0x1dc05082b5055e 0x1fa40d388c1007a 0x4a4407819b1246 0x1f1c33f89e5073a) (w 0x2b44208439d841a 0x1dc06e80df031a 0x248c3f481a71182 0x148e22e8a8f0252)) (q (w 0x19fc407819b073a 0xe76101820d0f8e 0x19fc407819b0a45 0x3a1a291c20d0f8e) (w 0x248c0d388c10092 0x148c4f280310996 0x8343e38203073a 0x183c4ac420d901e))) (q (q (w 0x1d0a291c20d073b 0x128c31f813705f6 0x6943e385230996 0x834407819b1246) (w 0x111c07b81e0841b 0x12a43e3880f041a 0x3a1c5bd83b70996 0x148e005888b08d6)) (q (w 0x17d40058b4f14c5 0x148a294cc7503f6 0xedc254845904fa 0x148e476852908d6) (w 0x148c016803314c5 0x99a016c6450016 0x20d2019c44708b2 0xca133c27d0322))))) (q (q (q (q (w 0x6b440780890c8a 0x132c01c89230f8e 0x121425384a9005a 0x23b402488c10222) (w 0x25145138ac88067 0x16f401989010c3a 0x7f412f403395e6 0x4c11b8942835b)) (q (w 0xb3438b8e2f12ce 0x187448082030066 0x2514308895908d6 0x32f465a8af88067) (w 0x97e32e86430c7e 0x287c13a85450859 0x11663b9876713e6 0x150429f89d304e9))) (q (q (w 0x256222cc4590b8a 0x1d42291c9450c22 0x217a294c5670442 0xe2125c20f0496) (w 0x93c32c4533975a 0x2a0c45c424f869e 0x203c0d388c08a6b 0x14362cd850c8a6f)) (q (w 0x14e627889d51331 0x337417283cb0099 0x1b9c39a837706f2 0x19cc09e8b068a83) (w 0x15a41da87ee8a93 0x159609e8ba8876b 0xab401c45718ce6 0x11a615c84688ae7)))) (q (q (q (w 0x12c37181cb06b1 0x3d427884ef096a 0xf9c37982248397 0x287c216842b0762) (w 0xa5c0e585170e6a 0x3d408d837906ea 0x261c1358999032e 0x296c25e84b90de2)) (q (w 0x11fc56341cb8876 0xf9e14c82970ace 0x17142e182570a81 0x1437383e706ee) (w 0x1d3c0ca83b112c2 0xe3c27884d90de6 0x31c418a8517044a 0x1d043b9842d0856))) (q (q (w 0x12f425c81cb0e32 0x11fc2e140058876 0x72e38c877318de 0xc7c08d896d06b1) (w 0x1bc44c3837706f2 0x1a5c0c9411b8396 0x8442b381510b8a 0x46c0e481cd0546)) (q (w 0x1bcc371874f0762 0x13bc16584b5071e 0x12f425c84f109e6 0x1404280810876) (w 0x145c4ee84e08237 0x36c05f869a8393 0x9ac1518192817f 0xa2c5e9840881b7)))))))) (q (q (q (q (q (q (w 0x73607981aa8397 0x95e59688630859 0xc5645781571119 0x2141acc3c50d05) (w 0xf9e135899912da 0x21ea23fc2950071 0x186c01344d98c36 0x4ea2b3c04909c3)) (q (w 0xc422bac10b007a 0x1606265857b8c1e 0x1fca2c3c4f10a6d 0x185418845899cde) (w 0x163e02487268b17 0x66c0d2815b1d6d 0x19140a641a585e6 0x124013861b05e7))) (q (q (w 0x31ec6c34591834a 0x9ca2d4c2af056a 0x8a43b989f31b36 0x155c48d8b570b82) (w 0xe448e85630c8a 0x16a430d881b112e 0xaec15a82af1b0e 0x9c0cd821b0516)) (q (w 0x6962c881a50092 0x213215ac19b15a1 0x9a1b3c36506ce 0x35c22c8c04906b6) (w 0x29c4322864708de 0x28442d687310cde 0x2b72237cc5102ae 0x2aac0d245a98216)))) (q (q (q (w 0x35c411486848b57 0x111c2fb86450bf2 0x55c278856708de 0x34946c385911d66) (w 0x1044432836718a2 0xd0c1af8365198e 0xaa415780390b56 0x9c0cd82b50436)) (q (w 0x6846c342b58092 0x2d6c1afc47b18aa 0xad40d2819b0b9e 0x155c2fc811486cb) (w 0x190c404878f0c7e 0x282c66581a30996 0xd743f485890a02 0xd940d28049004e))) (q (q (w 0x45615a87c90ffe 0x66c08a8ad118a9 0x916122891a822b 0x91436f820314a1) (w 0x19143f4891d0fb6 0x514179803906cf 0x45415a87db112e 0x1d5456342f38ace)) (q (w 0x17e43ea85570caa 0x388426589ff0c86 0x1914122859b0092 0x1f8c1a181a50fd2) (w 0xd9415a82f30342 0xd7a08ac567022a 0x69408a835d0bf6 0x86a08ac365056a))))) (q (q (q (q (w 0x60208ac1150576 0xaec1bd82f913fe 0x45402480270336 0x684710421b834a) (w 0x9c505881b048b 0xdec17c89ff0092 0x69408a82b50336 0x1244ff8e208577)) (q (w 0x68615a81a50342 0x684122861b0c11 0x45415a8049004e 0x51430d83668343) (w 0x9c0d087db112e 0xe415a821b0092 0x48a0d0c2bb0552 0x9c50584cb0c36))) (q (q (w 0x4540d081a50092 0x4560cd811518f6 0x2a6054841d0141 0x4542cb85810405) (w 0x165c085803d0276 0x165a09dc1150336 0x6860cd8575022a 0x16a20d2ccb71231)) (q (w 0xacc15c800f01d2 0x1dc0cd803d0156 0x4540d08a73025a 0x109413285b88437) (w 0x1c410d86450802 0x340058b4f0e36 0xf405180ab0276 0x29cc09680770336)))) (q (q (q (w 0x4542cb81a1022a 0x45401e859680e3 0x4ee30881a4807b 0x6842658311076e) (w 0x12a210dc1150b2e 0x91608a85970216 0x68426586110621 0x120a159c1150b2e)) (q (w 0x14741b68d7f07da 0x1f4017857d0aa2 0x24c1b480a903ae 0x61431980e90b36) (w 0x66c232816f0c8a 0xf64539803d0862 0x10bc599841d0996 0x2c10684c50742))) (q (q (w 0x1c40bc82b3034a 0x4b410d8245001a 0x4542cb810b0342 0xf63078202805f) (w 0x6842658311005e 0x9a017c1150b2e 0x69439c80a98c2a 0x68426583110c22)) (q (w 0x5be08a802f0b2e 0x5bc0d287531651 0x34017864f0c22 0x68426583110216) (w 0x1212017c1150b2e 0x6941db84a908ca 0x42c006864f0c22 0x68426284cb0622)))))) (q (q (q (q (q (w 0x30a085c1150b2e 0x1074017810b007a 0x5e4265812d0622 0x1c42cb8a730342) (w 0xbe08a819b0016 0xf622d816109d1 0x183c188851309c1 0x1c608a85970406)) (q (w 0x24a061c5371245 0x1ac0d7818901d2 0x7dc13684dc8217 0x31bc1f68713144a) (w 0x1074238846482df 0x27a0c4c39f0832 0xca44db80eb035e 0xbc0cd81890252))) (q (q (w 0x4542cb810d14e6 0x11145d4857a8343 0x6840688465073e 0x10c40b786330c8a) (w 0x2ccc03884d315da 0xf4401783bb074e 0x68624c8447022a 0x10bc2cd87011681)) (q (w 0x1d9c18880c30696 0x31bc3898a1f0f26 0x1c42698aed0862 0x13141d083a71666) (w 0x4340d084a30996 0x19120ebc1150b2e 0xc440eb86330c1e 0x4340d084a30996)))) (q (q (q (w 0x162a0d0c1150b2e 0x75e08a85970996 0x1912106c0eb035d 0x684013821b8c36) (w 0x6240688464848b 0xdcc14c84668313 0x2474180822704c2 0xccc48a87ff16ae)) (q (w 0xfb41a58ab90662 0x299440442b38346 0x114159815709ae 0x128c0788107013e) (w 0x261c3378a250f26 0x1c6438981a3088e 0x9143198c6f02de 0x10c4061834b03ae))) (q (q (w 0x1c42698aed0b2e 0xbc1d381151666 0x27620d0c1a1004e 0x19c41368157130a) (w 0x191431983ed0b36 0x454061844709a6 0x18440d281d7004e 0xc44061834b085e)) (q (w 0x62408a85970996 0xe84539819b0952 0x4542cb812d098a 0x62408680a88313) (w 0x6845998aed00e2 0x4542cb84cb0622 0x75e22a84a08313 0x68c01342458c36))))) (q (q (w 0xace08a8597063a 0x276210809d19b5 0xfb415ac6450c65 0x49c0c2813f09c6) (w 0x66c045809d0142 0x29cc0358b330b2e 0x9b43388d6c8573 0xc0432442bb9012)) (w 0xa544f086e71356 0xbce428869912c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4036862325767564787853464871448049601174822926),(2,89804983590398458986859733795285542989484440774975502),(3,297137347494770285183347638311),(4,75264524642104469267742834),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,1053922586415644778),(14,106113409409163),(15,119309226369078),(18,127242025229758921382625287),(19,12214255649),(20,1121528813870252205),(22,7932937717442126250098),(23,14429511713),(24,118761685377159),(25,8892384612296390836338),(28,1425454),(29,1022662088029581465168818470943),(30,8117553798961654112403),(35,309515236545769524621889232925),(36,1581239),(37,16617317561419300461217300369379508230),(38,297137347494716231541116469282),(39,827043686533867342118183862342),(40,9187266746819384492113),(41,153825078034754829045910159355506726273055),(42,544759510679549847462585991314),(43,58337127927033514234593419),(45,1121528812796190873),(46,1941675),(49,8117481728719608438817),(51,9150666050926625734753),(52,14362001441),(54,8782530966035846037480816169443342),(55,136901748514982),(56,120410953170977),(57,72845898136035275971076235),(67,15436791838),(71,131956093378672),(72,34458075608697675058839570),(73,864795044787683505),(74,1035947775425462304),(75,121510666363001),(77,64987289796530653948436616),(78,534853269876294763130238738571),(79,864771402066083873),(84,12214804513),(86,309514329630138468605683499040),(88,544759209185919669107931947148),(93,14362787926),(95,710602367484690443780088840211),(97,12885917729),(101,579421831926979286975669067790),(102,8634067138824306352275),(103,1062217541217968681809693335584),(105,61146921975065661993044060364001869858),(107,8855486620552029077654),(108,136354072559709),(109,8296213657101981575848109505986585),(110,121510666362994),(113,64987621918987124745617555),(114,66497856869814173953056908),(119,27808651527870649867649038),(124,8043600154838469697559),(127,15975704609030874193934),(128,14351814606019314769930),(133,4462605538000034559438568729813131),(138,14429986849),(139,995415378645115026),(141,735682425572544176020687286822174360813977407936511860761),(142,264946674421302480245042307086),(143,131949046661226),(144,544759209186050283942687490201),(145,136903694655602),(146,36574175444396339576037408),(148,14228750536),(149,1116992769656332379),(150,119311441690777),(151,1080969468920078383),(153,309519165923762285324668370958),(154,65289927079803932852248712),(156,7707909931336695836263705259753531),(157,126456723087393),(158,136903762043084),(160,1121528813870080169),(161,1085494516071604377),(164,4746623645331245223080485649244192),(165,8634058113479888076847),(166,128655813894240),(172,1121528812326477993),(173,106113610784798),(179,707150362641645626),(180,71946777714161043026866710741162213408),(181,9150422813657874776121),(182,8043618185728982695958),(183,539774199251777251756791611451),(184,27506087995559712257204246),(185,75264192533156596651573363),(186,309514329630138465305336471574),(187,1040455770481967273),(188,14832836817),(189,7674696811760306995336),(190,1445724207648178236),(191,616566985831221806750810448022),(192,136355616604215),(195,119853277749326),(196,8006855316821277941793),(199,14564253847),(200,981886981669904411),(206,102815948193838),(207,264949393471234821048244518918),(208,7933041313431117373473),(209,16173719607),(210,126456722931745),(212,14362787955),(213,1823976541990764550),(214,9187564043223428407471),(215,8117274542246364086411),(216,121510733349021),(219,7084112724291507142688),(222,2292159902540046377447467346436130),(223,194621209362531),(224,91819019944070),(225,64986515114354248252702858),(226,98416089710726),(227,71032767692543465094471831),(228,1282428977981034861928598644399261375155879942),(229,1000325373960628733631382560802),(230,122404993754203550075928582),(231,36573953939340721308172335),(233,14905419600110310195234),(234,99515601338502),(235,972895731307823218),(236,279803768724232379098615513114),(237,105565599793213),(239,708176663915698833779585720342),(240,539798076754199746246133145622),(241,15705333875),(244,255045873156951779398740230154),(247,10846928735012546469894),(248,10847144912192706764806),(250,86745039536134485736423450),(251,104576031409769848825667615),(252,616565777089941708046163435584),(257,1794162),(258,75264524655623515695079595),(259,34155733468823776722993184),(260,18943669410329915171187442776304508942),(262,8117526745474831425675),(264,1841990940500246534),(266,4462645152685717694410785045962888),(267,74962256311735308865028210),(268,86446239720617418101612558),(269,1925175),(270,981886983751221391),(271,309512515282083773737479692314),(272,1824012830304206920),(274,1747451636638908488),(278,1794151),(279,127005875159175),(280,15436562487),(281,10994736881380184383498),(284,1085496714558021798),(288,1058472918306521134),(289,8080493645739030790198),(290,972895731307823159),(291,1053944578930204810),(293,282280554205729115229970063378),(294,124528546871701757514752059),(295,114859537981668596111482906),(297,47688082829932397421023843468236267546),(298,64475265903537215234865257122017591328),(299,827016490425868965929550397454),(300,34155733468823776454246414),(301,80273610948623),(303,616566985831226327943429415086),(304,10551893411576601034759),(307,4746623645331245065436905028706318),(309,10551947481160811274251),(310,14630494238),(312,11142698173774585741350),(317,127005874454574),(318,1053962167894270027),(319,1085494516071653490),(323,127005875363863),(333,277328793864097632646026559522),(334,1062952328142102685),(335,8296297847301297351307029624668192),(336,9187564032779745616045),(337,15089589791725851959306),(341,1859771),(344,517286689366230118061172669833153459150879),(345,8892303539258303930401),(346,105560767545377),(347,118207567044691),(348,3858328403722083614555289960081040974065319969),(349,4868318084516667458025815183687710),(350,127005875363891),(353,1837523629186318408),(355,11289920813158069854226),(356,12323506033806040596494),(357,14315123814493904920648),(358,75264524655616365983866994),(360,23879015370789649801011222),(361,1069686582993754852333218693134),(362,8523220017003292156018),(363,810744701695393960),(364,950359589014364275),(365,842273747646120104),(368,1661872248266997774),(369,36272091640008663909163026),(371,9187523502030688821363),(373,309519165923793816569373777949),(374,63140865398124028221031242144504447048),(375,128150416794022560659816468),(376,131957033410763),(377,20771479571753488986098962514097463318),(379,29319661219454985995280398),(389,11584848044704326213661),(390,8117432186925086769185),(392,136352327729185),(394,8043645209524696244251),(397,15435522103),(398,972895730301067417),(400,1080966727188471920),(402,132503030833198),(406,1040455772025577647),(407,104579868404599722252656671),(411,98967590625448),(412,72544183090809514660061227),(414,819754099772031091),(427,136354006147224),(428,212942008510136900825406062598),(429,1794103),(437,10588913037351588585514),(439,106692315775975040398090319),(440,7362824205291480153206371719323709),(446,296757131589196120772567925162057333473311),(447,569510450458629531428922548271),(448,309512515282083774287235506190),(450,132506990575792),(451,129205501902912),(452,1072108970650359255324858507286),(453,18136064199188913963876374),(454,27505276271257128777539606),(455,1769969634775760968),(456,63145469824495911425985130354755199008),(457,8892389088408227872910),(458,5050916748228279694518374927654944),(459,12953444505),(462,16644014195),(464,16174973137),(465,126456320933946),(466,810744151738220686),(469,1751918947952836614),(470,309519165923789306921090285597),(472,12027736550504451858438),(474,1121528813869990003),(476,1040455773099180166),(479,70729023460508926341406892),(482,1769933346462318598),(483,56826413324833400894414988),(484,61149538703032508463458321038026858550),(487,37783211921949166198521888),(489,1121528813870358728),(490,131957033328807),(493,792711609139134497),(494,13024225557238151340058),(495,39881586432807836647900275015529390112),(496,36272091640008665385730100),(497,69521278381151396816289907),(499,389298149470488493894053819065873750753298),(500,24181431311140196295327758),(501,14020088509750865256508),(503,127005875183751),(504,968360241816297608),(506,2535581007247792759326507889188896),(507,91277847339953085844078623),(508,12175328519691929477130),(509,9187564043223227007144),(513,86446239720617418101612566),(514,1012672734756945604285812719641),(516,127005875372078),(517,34155991687204313848209440),(518,14362820694),(519,1044962122311319761),(521,14942272545964605792262),(525,65591900280288358920470668),(528,98967926202507),(529,1288112508703596558),(535,131954281152545),(538,15053052125886106181711),(540,15089702383366206349318),(545,96722109214379864847237176),(548,33853944816845430664527916),(549,12802603372845937917984),(550,14942425704640249831496),(552,12470512451469814947858),(554,118211795902578),(556,34155954793723862473629710),(558,118211661160562),(559,981902380739747955),(560,75264524655622963724763311),(561,15053106169082507141192),(562,981901281160478835),(564,132506654998697),(565,15436529788),(569,131948911910927),(570,69521278376613707965841523),(571,14351832620417824284678),(572,15772164126),(575,95665095450673),(576,264946674421302465400494309390),(578,1532018),(579,72544183234974734742839328),(580,73752592536779443454320793),(582,579421831705618354792619565070),(583,8117490733720444027033),(585,111225787599529900205940815),(586,11879686190),(590,9187523502031762809013),(594,111230030895605706849525808),(598,15052993577442018517068),(600,69521204589650608743833750),(601,12322785372643577421855),(602,15052993577442018426905),(608,37782916774043986778521632),(614,297135835857889432578000748568),(615,62871485216827957417459852),(616,1010265462141132823407404638240),(617,119859653066785),(620,12214755424),(621,1080969470195408960),(624,12214755361),(626,1080994218401595534),(641,8855274878243026100282),(642,869298643206905910),(643,105565331021888),(644,15436832950),(645,97022716900882642953830431),(646,309519165923820841466545692704),(647,14362820711),(648,128657223237738),(649,1121514517198987417),(653,15436054643),(655,118211795427475),(656,129208120270962),(657,16644882556),(658,129204361674891),(659,132505983885488),(660,297137347494842347175700660264),(661,279806791223248854758038175773),(663,1121522765482598514),(664,95662813470735),(665,11585338963452659982386),(666,8633941019883402027051),(668,309514329630138465305336471566),(672,4594116865210905763658227894359473756846702624),(676,9187577559523090161840),(684,15436030048),(686,118209782341767),(687,18943669410329915909079727572120764447),(688,5030617007165167375125153919229984),(689,136904768397426),(690,1121528813870309580),(694,106390084321065885076414496),(696,1121528813870309552),(697,16174686254),(699,37782916774041237999403034),(700,8597223188624259342489),(701,136352327688225),(704,8006855307473214922785),(706,981886983817388059),(707,864744461010952225),(710,12987485171139580911648),(711,16644579443),(713,1040455771018895529),(714,71334740861516985543000203),(715,12886147105),(719,279807093454708262015361998880),(720,856727051368718100774339076155),(721,127005874331694),(722,96722588789153246367678496),(726,27808651527886044909617183),(732,131957302050988),(735,8043618185727237677083),(741,1053944575707963435),(744,1035948325248360595),(745,594281944559565173618811273264),(749,13577312604387119996975),(750,2535585955985303143781221217329166),(755,136354878406714),(756,16443400306),(758,9187564043225575850098),(759,1121528813870030962),(761,15235178610),(768,282280554095039643588122443799),(770,1035946121862733938),(771,136905641074802),(785,14352107383980324208694),(787,837770147750289523),(791,19647258430245742634549270),(793,128655746220065),(794,1020099166546597742856454406176),(802,1925234),(803,12953444512),(804,94905288935630121780789279),(808,128657491705971),(814,136905372663977),(816,86446239720557494717898774),(817,14315123789751604543522),(820,15089887040847405711394),(821,264946977058590268120166260767),(822,2535585955985303166299219354181646),(823,3547451),(824,309519165923766794971811274812),(825,1121528813870227632),(826,309512515282083774287235506198),(827,8855405529915917942896),(828,131955757572208),(829,1035946125889290383),(831,968391028141899890),(832,106696226800973937059004448),(834,37783211921946417352228890),(835,3318039),(838,14206428078128464511811598),(839,3318043),(840,8892172917275381571719),(847,136352327688256),(848,1950141653927059470),(849,8043753311868605218931),(851,9187564043225643262066),(852,14462787848422581518390),(853,8523377665534265466995),(854,1012669107979486760398422941730),(855,3186983),(858,3350823),(859,7969898749689559433364),(860,3219755),(865,3481903),(867,34155991687194967395319822),(868,7140022254965532469084536254709792),(873,15053083658781287170102),(874,75264487744112722489966707),(875,3383611),(876,569508639874179046496250486899),(885,16644751475),(888,3547457),(891,3219811),(892,15436791923),(893,3219787),(899,16644882547),(900,15435980878),(901,80273610948638),(902,6775032974612055878588697816588302),(904,16643940430),(906,3481935),(909,981902925864427635),(910,309520072839559989372977274906),(911,1035908187906162790),(913,1040433780786274419),(914,4868357715826667050696222863384602),(915,16644489331),(916,309519165923766794971609792538),(917,309520072249192106574746091552),(919,3514715),(921,111225787599529898595065903),(926,13577312604388663763017),(927,1080944184179867760),(929,134704335847539),(931,118210050842771),(933,3383655),(934,136904768389235),(937,981904029939548275),(944,1878069771875745852),(945,14362239054),(946,1116972981198831736),(954,3383667),(958,117660630016064),(961,126455515504777),(967,1080992561818869790),(969,3416445),(970,34156139261156903793066016),(971,240188176272882659873069162527),(975,118209782390931),(985,111234457600773039487164461),(998,972870438983245974),(1035,819735405792378934),(1037,16644579424),(1044,9150422815860588953632),(1047,981864992377716826),(1049,80273610948704),(1050,23879015370781403396653070),(1054,123617277192009961460531234),(1060,309519165813032273038830600224),(1064,86441553765684210439544854),(1068,453113559839192391425502478367),(1069,896306371543924372040243961903),(1070,123616834470152191827386402),(1073,1080983763846643793),(1075,16643940448),(1077,1035946120788467735),(1185,132502896590987),(1198,12322934001327489499206),(1200,3383583),(1205,1117024659184681049),(1206,10551947470165694996502),(1208,19647110820264355939139598),(1209,837722313356206107),(1211,3383599),(1212,12986944725439260139551),(1214,297137347494716228791800496162),(1216,19647258394225192691089440),(1218,32644945066126123295170586),(1219,3547423),(1220,309519165923712734181814820878),(1221,11806425149669892284448),(1227,16644882646),(1228,10551947470165694996494),(1229,86441775180659589822799886),(1231,16644489303),(1232,16644751542),(1233,16644882614),(1234,11142315338119512449038),(1238,129204428857483),(1239,34156139369260888915304480),(1242,126458467917914),(1243,972895731307700371),(1244,109412398870107956041179215),(1245,309514328670813196232205615135),(1246,1044962122311065775),(1248,19647258394216945615552526),(1249,3121505),(1250,1040455771018879081),(1252,3514721),(1259,3121473),(1260,127005875159086),(1261,3383643),(1262,2892123),(1263,86446239315251122252668960),(1264,3416379),(1269,34154552733070276633559054),(1271,16644489294),(1272,117660630564928),(1273,3547439),(1276,14362787964),(1278,3514655),(1281,16644751456),(1282,29319845722916825407553568),(1283,136353804664890),(1284,16644751390),(1286,240188176272918688670088126495),(1287,986407080079843475),(1288,12765561280206010277919),(1290,136352328237120),(1291,16644489312),(1294,19647258394225192422604814),(1295,3383631),(1297,29319698112943135964528654),(1298,3416411),(1299,1121524408642306150),(1301,1044962120432017583),(1303,136905372631213),(1304,1040432130981970062),(1307,614054529363309102598229131288),(1309,14508844000472858901004302),(1311,1080992561818869838),(1315,3579078226246335963158),(1316,1035930179346415643),(1319,3481969),(1320,14631010397),(1321,3383659),(1322,11585037196439035699226),(1327,11142315338119445266446),(1328,19647258394225192691040270),(1329,8633913992245169733770),(1330,14020088508102268911676),(1333,9150639005139001606187),(1337,12886179873),(1338,3416427),(1339,1121528813870399702),(1342,118211594215559),(1346,131947905556510),(1348,106114751766688),(1357,12802864578875546091543),(1360,73752592532275843088703636),(1366,66498926925102680015872140),(1370,29319698112917294823981070),(1371,10551803340134145040406),(1372,12765709902292852490266),(1378,29319698112917294823981078),(1381,1085494518957400233),(1382,12987052816778052313120),(1386,34155991763780352463994912),(1391,1121528814205984976),(1393,309517654397557380915957006361),(1396,528181378281776867204016186337521666637856),(1398,105565598990369),(1402,126457260597431),(1405,1562802403186180128),(1406,136904701575337),(1407,1121523315976364201),(1414,94904624852840169098043423),(1417,74961333870937287085834423),(1418,9187514494833447813320),(1422,1085469776858718266),(1425,534855082268526168386226962446),(1426,15791237168294584082458),(1430,827016490425324027076103684110),(1431,13023964301730452537376),(1432,1121528813870096557),(1433,12885540897),(1435,34156139369251542462447686),(1438,792729753094414482),(1439,827009236169938983353821290570),(1440,13577366650333239771216),(1441,9187564043226314358984),(1442,1040455773166362759),(1443,16711876725),(1444,34155991687204313848217632),(1451,131957099700320),(1452,37783211944482009621430304),(1456,14020088509751939129436),(1457,118761684885575),(1458,842259452384034894),(1459,37783396411922745173442592),(1461,1085494518957662409),(1462,1558361475721682970),(1463,1121523315976626377),(1466,127008761258150),(1468,1040455773166428295),(1469,1040450275608019079),(1470,29319845686869884500394006),(1471,127558852821063),(1474,1085496168560591049),(1477,972895730300936330),(1484,309514329630138468605683433504),(1488,1040450275608289415),(1489,5050854819189338528897934677377056),(1490,1044962122311344342),(1492,136905372786904),(1493,136905372664009),(1494,11585037196439035723823),(1498,12953551005),(1499,100059182391311),(1500,11806479192865622130720),(1505,11806479192865622065184),(1507,11806479192865420779552),(1508,11806479223652350337056),(1509,114859759342597481028821024),(1510,117269494144196338226946082),(1513,122105197422654854925770786),(1516,91280762078642418556985386),(1517,37783396411922745173434400),(1519,74962256293718160435437736),(1520,282280555164973319511150526504),(1523,29319845736440270149992480),(1527,842269349062525062),(1530,1080963972637270070),(1533,1855536378965327904),(1534,136355549724784),(1540,1035946125889290374),(1544,127005875363990),(1546,267427390608980068933149515790),(1553,1121528813870399654),(1555,11585118260682304167978),(1556,15436529742),(1557,15436529760),(1559,15436791990),(1561,1080966175620202523),(1564,119861130215514),(1566,12322934001327489499150),(1569,105557411618831),(1576,837768498281513018),(1579,106115489988761),(1580,56826413423925238221193362),(1582,1085496168627437740),(1584,127008760971335),(1586,8486497689285307326664),(1587,12987070831177367224352),(1588,9150566928848098377817),(1591,12322906976431257542726),(1594,968374537145409671),(1596,56826413423925238221193367),(1598,102816149790859),(1602,1085466478122491934),(1606,12987016787981905813536),(1607,1053962164874338334),(1611,12765628834750780792858),(1616,52174511276858908223245567086349860904),(1619,119853277749278),(1620,1121523315976298665),(1621,39216688545572550453213186462837874828),(1622,118761685573767),(1633,96768768655499),(1636,15435980830),(1639,104580717454782197068726298),(1641,1121528814071316649),(1646,12987016787981637378080),(1648,119311374590104),(1652,106113676853276),(1655,96218408640561),(1662,309519165923789313519502458912),(1664,38884381549102805915778324874065657998),(1669,1121523862846480534),(1670,1053967119656853683),(1682,124806650757288),(1688,75264524655623515695136942),(1689,106115489980585),(1694,1080980472493310064),(1702,16711819465),(1707,968374535332282392),(1708,132502896558222),(1710,127005875388591),(1716,16643940382),(1718,7651278878),(1720,1053941280395296874),(1722,98967590600782),(1727,119853948862539),(1728,264946977058585753522872246294),(1734,136354072518746),(1735,225322920576877649162462814222),(1736,1035926881885814886),(1737,128658296979562),(1739,279803768724178316658479456278),(1740,12322780866295170981919),(1741,6442835983),(1743,11806208974138932191257),(1746,23878056036510077672480790),(1748,27808651491857247890653210),(1749,126458468417626),(1751,86441553765684210439553055),(1755,111234162421339913628229664),(1756,136355146809450),(1758,1288112508703596570),(1769,106115489980573),(1779,18136064199188913963876366),(1780,136355548913776),(1781,127005875372207),(1782,96768164479022),(1783,1080962878159519856),(1792,10551893420373096783894),(1793,8043649714780571410522),(1794,100617059377294),(1797,15435980896),(1799,104576695564622343550132250),(1803,309517351944682983435171766286),(1808,136351656935452),(1813,8117490718327281238164),(1817,37782510941182860168790047),(1820,42885316059195),(1825,136354073067610),(1827,37783396411922195417628704),(1830,52780920709179),(1834,539769061058762446553242501160),(1835,1053962166686457949),(1837,136354878455872),(1844,12214755358),(1846,15436529779),(1848,131956831314032),(1852,8117553796212875042955),(1858,8855491099955487432747),(1859,16644489340),(1863,102258474082319),(1866,128658296430698),(1871,136351925583930),(1879,136355549462640),(1881,981883686357368922),(1885,9150566947541339070491),(1889,1116978477548707933),(1891,1080949679992873053),(1895,12953395357),(1898,126458468679770),(1899,15436791932),(1900,136354073329754),(1902,131957099700302),(1904,14020606488578863251516),(1906,708159734268174703672722456607),(1907,264946977058585738679398121486),(1909,1121528813870252225),(1912,12953428125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac11382990cc5 0xafc16086330ba6 0x192419986450602 0x1cc44c3866f04c2) (w 0x247417980390572 0x69c0ab8831122a 0x45c061834b0576 0x1c426984310d46)) (q (w 0x165c18e80271666 0xbc04f82b3008a 0x111c25380f115da 0x68408a81890942) (w 0x62418e8027048a 0x45e08a85970342 0x62408b8107094d 0x45e08a85970342))) (q (q (w 0x10640c280d10945 0x4d435b80990252 0x26606f81070336 0x191431985870cd5) (w 0x10c41d3869f026b 0x22c459984d315da 0x132c08b87f500e2 0x34425481150b2e)) (q (w 0x4b40bc841d030a 0x66c08380df0132 0x26608a8a730b2e 0x4542cb84cb0d3d) (w 0x310c08e82b48313 0xf6c14584210072 0xc340748131043a 0x2bb42cb819b00aa)))) (q (q (q (w 0x29cc0358b3309a6 0x2854114827a823b 0x333c398866f0666 0x268a0d0c2170c66) (w 0x2c4c50a406780ce 0xd0c03381a1088e 0x2bb42188189023a 0x1fd403883151162)) (q (w 0x26404f81170742 0x132c0bc84c9005e 0x2952033c1150b2e 0x285438c827b0cde) (w 0x19141a1863318de 0x2ccc2698aed023a 0xeec34f87f5062a 0x132c0bc8067074e))) (q (q (w 0x1c42cb84310992 0xbc04c809f022e 0x4342834067822a 0x45403884650946) (w 0x165c21883a7026a 0x22c459984d315da 0x26408b87f500e2 0x18ca08ec067022a)) (q (w 0x1541a186450ce2 0x1f404e80a1024e 0x261c42881990072 0x30c2788a110e62) (w 0x2ccc2698aed0336 0x22ec3fa83151162 0x27c03581170742 0x165c539802f0132))))) (q (q (q (q (w 0x3c403880dd022a 0x19c2508447094e 0x19c08e86a3023a 0x185c0d2406780e2) (w 0x2ea434f4099822a 0x4542cb84c50132 0x4343038a148133 0x37422a867f0912)) (q (w 0xe7c26284450132 0x29cc08b80670736 0x19e03881150b2e 0xc4204cc1070c09) (w 0x42a04ec1150276 0x28605580a3043a 0x2ae25383bb07ae 0x42e23a810d09c1))) (q (q (w 0x31941cc80410136 0x132c539802f01ba 0x45e08a819b0b2e 0xf8a085c02f0215) (w 0x37c28f8c090d6e 0x29cc017810b020e 0x42e08a85970996 0x128c09480d11c55)) (q (w 0x34608380df0a3e 0x42e038810b0139 0x2ac086861f004d 0x42c04c809f00d6) (w 0x29cc038802f022e 0x19c2cb84cb034a 0x26604e81150336 0x4da04ec06b0141)))) (q (q (q (w 0x160406f81070336 0x286038811501ba 0x2a2055c4c90d6d 0x16644c2803905aa) (w 0x18cc20083ed084a 0x134c09f80110c8a 0x2bb4188860f1666 0x6140c684cb0686)) (q (w 0x4a4050807701a2 0x1c408a819b0156 0x26428f810700ce 0x28608a8a7301be) (w 0xc740b983d50625 0x186c01380a9821a 0x374355857b07a6 0x2ae08a809900e2))) (q (q (w 0x434068c57902e5 0x119407581368217 0x1c40cd810d0946 0x138408a80a114e6) (w 0x276093809c822f 0x15ca08ecaa103ad 0x16642728127930a 0x4dc08e8129084a)) (q (w 0x18cc00983ed05f2 0x191401f804104c6 0x8741a180a3014e 0x6140318055027e) (w 0x134c57680670336 0x27c0358b3300e2 0x454539802f0142 0x27202ac1170156)))))) (q (q (q (q (q (w 0x27c03880670336 0x154055802f0142 0x29a04ec11514e6 0x4c04982690b2a) (w 0x129c1d981290f9a 0x264033819b013a 0xbc050809f00d6 0x15407580e90156)) (q (w 0x32aa049c11514e6 0x104009812904ca 0x87405180a7007e 0x3a40758093061a) (w 0x27c03580ab00aa 0xbc08a819b14e6 0x106050806700e2 0xc340c6821d0835))) (q (q (w 0x19c04b8a730336 0x1ac265831100e2 0x29cc01780a1013e 0x305202ac1150082) (w 0x48431985990516 0x183c06e8645084a 0x22c10e8b330072 0x2bb4033807d00be)) (q (w 0x1324094807109a6 0x1ac2658311098a 0x29cc01780a1013e 0x16e2049c1150082) (w 0x10941f68599024e 0x6bc0318633027e 0x1ac26980dd0c8a 0x183c08a8b3314e6)))) (q (q (q (w 0x28c053813104c6 0x1ac02a83430126 0x2bb404f81290622 0x131426484cb14e6) (w 0x4540cd80a10082 0x165c0338071005e 0x1562428041822a 0x18e07483610305)) (q (w 0x43423285810945 0x60c0758c590c9e 0xf1c04f81630476 0x66c0ee807506c6) (w 0x29cc2cb8041005e 0x165a033c055022a 0x1c602a81150b02 0x1c4270810d0f99))) (q (q (w 0x58c031801300aa 0x10408a859714e6 0xfc202ac0670336 0x57c0318015007e) (w 0xbc0cd8055013e 0x45453985970082 0xb3c071405580ce 0x1adc01f8129002a)) (q (w 0x26c0af810701be 0x1ac03b809f025a 0x165c539806700aa 0x10401781150336) (w 0x10c0768214805f 0x1442008c00b0022 0xfe319802f0092 0x35c40da8a890705))))) (q (q (q (q (w 0x36e42658afd0246 0x220c30d8d930a22 0xc453140418092 0x2392018c00b195a) (w 0xd6c44140558876 0x1540ba40638092 0x68c403894701ee 0x186c242889f129a)) (q (w 0x220c01f80631216 0xfe02087bf0092 0xe2020c41317a5 0x1a4401c4055846a) (w 0x19e1a3837680c7 0x3562038cb2f18cd 0x11f4556409380fa 0x1d45178b310d4e))) (q (q (w 0x25e01f891a80eb 0x2f7a04cc9731205 0x23c39f409b8e46 0x6ec0dc8276813b) (w 0x3e00783b8813f 0x288a050c61d0349 0x9a051c491092e 0x3b9445740a78c42)) (q (w 0x9dc19c82748157 0x36bc07889d881bf 0x1f9c279825303be 0x211c4888921114a) (w 0x183c34f8727126a 0x2222071c58514e6 0x285c50a888b16ce 0x29cc52881db04fe)))) (q (q (q (w 0x94a075c0e30302 0x24a43f0891b09e6 0x161424680cb0006 0x27c34c8a7513c2) (w 0x29cc10c869d0d86 0xe01c853b0c8a 0x13fc11081cb06ed 0x13ec1a4830b05be)) (q (w 0x1f642218253159a 0x2254457891110f2 0x27c00189051206 0x278436186e70e6a) (w 0x86434c869d12c2 0x60407580390112 0xe071858514e6 0x24c065c66d12b1))) (q (q (w 0x22406540e383fa 0xc4445280e30072 0x1a7c39389111242 0x9fc2df40cb8c1e) (w 0x24c77340e38302 0x7f42788645113e 0x3ae44b8e9f114e 0x3a1c1a58e47142d)) (q (w 0x3ac13f8a151112 0x38e0c080cb01c6 0xfb4591848f0259 0xd0c0868645113e) (w 0x13c45b3837d01ba 0x16fc0c888a5140e 0x4fc04c831502ae 0x383c44f40eb8112))))))) (q (q (q (q (q (q (w 0x395c5ed4107912e 0x157c48d88b91296 0x28943228149020e 0x22407581950d32) (w 0x14ec0c080e30072 0xc42001c0cb0006 0xc01780690c26 0x8423b83328007)) (q (w 0x25dc36b866114be 0x39545e486e712c2 0x5a43a08acd044a 0x8a45308291051a) (w 0xe404486451216 0x2d9c27c84fd04fe 0x60472189130696 0x244444a8905105a))) (q (q (w 0xc48184d3115e 0x33bc3b240038196 0x3c4088810f1382 0x24e0fe8c110126) (w 0x1a644f082bd0c91 0x2d9a065c28712da 0x23ac46e88ed030e 0x224445588ed0696)) (q (w 0xe0018b330006 0x28c2071c60f1149 0xe72075cc11038e 0x10ec29c410f8196) (w 0x2243078de912b2 0x4540878038822b 0x363443380030e22 0x1baa087c72701c6)))) (q (q (q (w 0x1a7c0878115805e 0xc9c0388952821f 0x2434450896b0f82 0x45e0018951123a) (w 0x251c08ec55f13b1 0x185408b810d0c8a 0x239c29d8eaf17fa 0xc4a8890d1142)) (q (w 0xe243a04117821e 0x4340b586c90243 0xe40fe8c1101e2 0x225c503843b024a) (w 0x1712093c891114a 0x1b4a096c43b0a82 0xd14096885d095a 0x293c37385a5068e))) (q (q (w 0x2b1434e896109de 0xbfc29d896d16fa 0x472098c43b02ae 0x252a09ac2ff0a76) (w 0x4c407881350c8a 0x24d442388eb1242 0x4ee1458dea826f 0x10ec09285a30c69)) (q (w 0x16920a4c96d12c2 0x258437381491c9a 0x526093813712da 0x4d401c80cb1299) (w 0x5ae322843b024a 0x19140b5811d1235 0xbfc29d814901e2 0x169208ec127026e))))) (q (q (q (q (w 0x1b3a0a4c6e71c72 0x73c05a82c70356 0xe414a807f161a 0x3c432288e51822) (w 0x1b5c4cc896d0036 0x474412814912c2 0x47617f8127026e 0x285c093c0d916f9)) (q (w 0x337209bce9f02ae 0x1c5439a8c6f0782 0x11440fb872d13b6 0x40410882cb0e42) (w 0x1e5c1f484ed0102 0x3f407d894b07da 0x211c44481370c8a 0x285c21d899f126a))) (q (q (w 0x3ee74f815713de 0x18d431786ad0585 0x13b427786310976 0x25b45be8ac512c2) (w 0x2dc048410182ae 0x1cd40fb8cdd159a 0x24634c8961144a 0x25741a2871505dd)) (q (w 0xe9c05a80af10ba 0x129c5a483e70586 0x18a431884bf0976 0x3c430a84ab0c5a) (w 0x1e5c27784ed0202 0xcbc25440af8876 0x81c39a83a713b6 0x13bc04880af19ba)))) (q (q (q (w 0x191444183ed0f2e 0x21f440a810101e2 0x3a7c21d80fb0c2a 0x285c4f789a1133e) (w 0x48466e4091823a 0x24443da8c69064e 0x2bc0868c10815f 0x49401c828703fa)) (q (w 0x240c76c8e4310c6 0xc04888db1222 0x22e2001c117021e 0xbfc13d855f0c8a) (w 0x285444688af0a76 0xe001810f1156 0x2460d3802f1405 0xa057c0e9035d))) (q (q (w 0x184c03440918122 0xc04888bf005e 0x10cc27e85168007 0x3a625a84d08123) (w 0x3ee048831f0cd2 0xc7c0f88bd31439 0x12c26841018646 0x1bbc4e48091021f)) (q (w 0x6ac35881011772 0xd2c07a82a3078a 0x45e07d8a368203 0x4b208ec64b0005) (w 0x19e37380670ece 0x17640498a6b0d09 0x25643f38829028a 0x76c090c60f0dd6)))))) (q (q (q (q (q (w 0x496275811d01c6 0x1f9c21d83ad12b1 0x1c446f489211296 0x47409280e30c1e) (w 0xfdc4a541258e4e 0x2dac375412d91d6 0xe209bc11d03c6 0xecc1fa8149865a)) (q (w 0x24d4490894b12b2 0x78c30786eb1bd2 0x6c409b872701c6 0x15ec08e8003024a) (w 0x4847618920824b 0x47407181db0c1e 0xab404584ce8243 0x4de0358acb065a))) (q (q (w 0x380407d802106b1 0x27cc4c38bb9025a 0x15dc3cd814f0de2 0xa342e685990cb2) (w 0x224530828b0522 0x11409b803914d6 0x10c45078ba10eca 0xbfc28a85170956)) (q (w 0x24d430c87110dd6 0x183c4ac834b108e 0x37ac299402183c6 0x2f0c32b828b0bb2) (w 0x1cdc378866f0f26 0xd2c4a580210e82 0xc4a010c60f12b2 0x3ec5dc412d893e)))) (q (q (q (w 0x287c09bc6e70e6a 0x10c05284310856 0xf94094820d0f8a 0x39e41fe805f00b2) (w 0x166423893502ca 0x105c1ab84410161 0xf4507816107fe 0x4040cb40b18eca)) (q (w 0x2ad43a0814f130e 0x2bc3e284b512f2 0x2f4c334844d086e 0xe84039801305ba) (w 0x16422984e70252 0x2de4058804502ca 0x29841458291051a 0x24c01c8a6b0112))) (q (q (w 0x25641a5802109fa 0x1c4449a88471242 0xbfc29d860f0dd6 0x4e07181e31596) (w 0x86518806514c5 0x47409280130241 0x103c5c240138006 0x78c0098b6b0ad6)) (q (w 0x9ca009c727023a 0x22414a806712ee 0x2294490895114d6 0x183c01c884711d6) (w 0x4740f1853b0136 0x2ada009c7270026 0x1404608825301e2 0x4540094059828a))))) (q (q (q (q (w 0xb0c25b84d08027 0x1a7a032c091159a 0xe00182030026 0x1b2009c1f50325) (w 0x1ce01c8089052a 0x198a049c0fd032d 0x26e0ab8477120a 0x276c3c982b10c91)) (q (w 0xd2c37386e90dae 0x2c60018706815f 0xa6a071c17d06e9 0x73207ec20f063e) (w 0xc291411581ea 0xa540448458823b 0x114410887208243 0x5864fe8b24824b))) (q (q (w 0x92a0b5c0b10c89 0xccc5dc8bc3016a 0x25844f086e70c92 0x5e60ab834b0d32) (w 0x5f61a58e470ab1 0x26d2046c08d0071 0xc2f3417d82fa 0x6163b086988307)) (q (w 0xc0c1817d0ac1 0x265c058816b023a 0x47600189a30006 0x2c608e80b10405) (w 0x1cd426f82b718cd 0x13c434c8961144a 0x5ae1298194823b 0x2c600180b11cb5)))) (q (q (q (w 0xc058802f132d 0x2b7c2d785648007 0xe842618ba88163 0xc30c840d0162) (w 0x23b404482668163 0x2c6058865082fb 0xfea004c65d0011 0x15a401484690ac6)) (q (w 0x18f20c1c0030162 0x2c40c183a10c0e 0x1b2058c0030ad2 0x2fa04fc9f3013e) (w 0x36c42e844f058a 0xb2c161804b0756 0x2140e4811b09de 0x12f400284b90102))) (q (q (w 0x32c29885dc800b 0x10ec4a988a10696 0xd2c05785a4817f 0x239c44888ed030e) (w 0x2fe43180bf0237 0xd2c065850b0b49 0x23744818923123a 0x4ec2e24183912e)) (q (w 0x62614c83788277 0x4ec1e5804d12fa 0xd5440c853b0c4a 0x155c09d404d8b4a) (w 0x3ac03e82588277 0x26f451581e3074e 0x2f2c039804d0276 0x1cdc3788a4f0f26)))))))) (q (q (q (q (q (q (q (w 0x13c428b87410e76 0x206444a88a71142 0x32c298404d9132 0x24344a980738a72) (w 0x6361438ac481d7 0x12ac002810b0f8d 0x32c49c884b031a 0x55c245853b0c4a)) (q (w 0x25844258066800b 0xe414a8daf1732 0x1629d8625000a 0x10e41518085032d) (w 0x36f4608419182a6 0x42c3da84b50322 0x6662558905105a 0x12cc42483c308c5))) (q (q (w 0x66401c82950076 0x27244bc85170122 0x1b9c3778961143e 0x2414489834b0b4a) (w 0x1340758005105a 0x13608d88da800b 0x14075c6190819 0x160c180bf009a)) (q (w 0x21ba026c61b17e9 0x186c44540bf8c36 0x128c4ed8b6c8237 0x145c078801f0e6a) (w 0x13c40ba861b081a 0x26a0ccc1571c66 0x186c43c41a1862e 0x13405f811b0332)))) (q (q (q (w 0x2c4001800509b2 0x1362818890800b 0x32c01c855f023d 0xbfc29d88e712a6) (w 0xfd432288e4817f 0x237c47680cb0072 0x218c02680bf0876 0x2b544e280388237)) (q (w 0x227c42e8bd90a42 0x26e45e583550466 0x294c3c985a504d6 0x6fc37889f3130e) (w 0x1ae43a087350e6e 0x1aa436985170dee 0x224445084f1036e 0x189444c8819114e))) (q (q (w 0x47e17f853b0006 0x1f1c49c84bd0595 0x4340ba8ac516fa 0x25320ccc15701e2) (w 0x664322813500e6 0x122c17f853b0c46 0x32c23f8b9880e7 0x28c0c685308197)) (q (w 0x1cc098840d0922 0x32c47689391096 0x189408f80bf02ae 0x2d0402740738006) (w 0x1bec1c783c10796 0x89423b8192809f 0xb4c2578491010a 0x24427c804f0d52))))) (q (q (q (q (w 0x293c4e489790a2e 0x1bbc3788961143e 0xd2c2d286e70dda 0x241446d8913121a) (w 0x46c0398895105a 0x14ec31282ff0306 0x13e00180b1000a 0x109c182844b1571)) (q (w 0x254c0fa899b12da 0x2ee2039c1570876 0x19141828ee113ae 0xd2c0ab81f512da) (w 0x134039818711da 0x622039cbf510c6 0x1ecc12a40a38632 0x104c1d5875103a6))) (q (q (w 0x24a05fc1511796 0x19140834093810a 0x9ac0518093017e 0x261c4ed8a4f0f26) (w 0x1cd439d87370de2 0x21bc27885170e82 0x206445388911142 0x220a051c53b1132)) (q (w 0xd2c27887290c8a 0x55c4458875110a 0x2b41828174817f 0x7845b184288197) (w 0x12ac38a864504fa 0x55c4b68ac50d3a 0xe9c0b741078196 0x132c25184a7088e)))) (q (q (q (w 0x191407b894d0f8e 0x27e4065810701e2 0x2fc06588ed0196 0x28e03986250146) (w 0x2fe28b89c30271 0x36dc04280250ed5 0x133404d83c1079a 0x2ee46cf83170606)) (q (w 0x10e416140258696 0x258452780931b6e 0x25e401286e70dda 0x2ee404981a0804b) (w 0x943a086f1130e 0x2fc27e84f90026 0x166c3ca8299052e 0xc31286451216))) (q (q (w 0xd2c4868905105a 0x18ea009c48b112a 0x88c04582810a96 0x38c4dd882f0bf2) (w 0xc14184845d0516 0x128c25387950072 0x132c2cd83f516f6 0x3c432280f91216)) (q (w 0x21e448280030026 0x30e444a834b121a 0x1cc05188db1226 0x13c00180b1000a) (w 0x248c10f887a800b 0x1444b89030132 0x185c44e4005809e 0x26b43cf81d48027)))))) (q (q (q (q (q (w 0x189c2ae86510726 0x2f0c044828b0072 0x1034057807d0e12 0xd2c71984f10bba) (w 0xb5a012c0130a36 0x2ba2027c159145e 0x1e4c3738a3b0756 0x1a644b08545075e)) (q (w 0x5ea039c66105a2 0x302433d84a90056 0x3b403b84470316 0x12ac265813d17ce) (w 0x1cc07886051646 0x3b9c09f815502a2 0x13c01c8e8f091a 0xb3444f8b1d07da))) (q (q (w 0x206444c84310c8a 0x229c2788891113a 0xae04a852f01ba 0x1b40ca83af0081) (w 0x206444c8e8f0966 0x13a020c9871122 0xb341d0804f855a 0x10401c864500e7)) (q (w 0x1bc450f87931796 0x145c3a087350e6e 0x227404a852f0056 0xdaa015c8a709e2) (w 0x172c0be8daf0a86 0x23b44a680330072 0x24e3228041928a 0x3ea027c2cd009d)))) (q (q (q (w 0x1e4c39a8323049e 0x20ec49487bf13c2 0x3b9c34c89610a26 0xe40448daf0702) (w 0x19142788157009e 0xa846ba40a3881a 0x3c406740af82b2 0x16b41c686dd088e)) (q (w 0x2bc01c82290666 0xd2c0ab80a311ca 0x103432282cd09e2 0x2be07883dc8147) (w 0x28c21881750a2e 0x38cc278840d0a5e 0xac0ab80930696 0x960018005004a))) (q (q (w 0x14015c6171211 0x10c40274093804a 0x2c603980028147 0x3ec3da810d02fd) (w 0x43a065c905105a 0x54c0f683590872 0x19840ca8a5f016a 0x26ec373896112ee)) (q (w 0x1d0404880cb1772 0x2984148828d02d2 0x2c401c80890452 0x242417f848b0a5e) (w 0xd2c46d8905105a 0x191448588951226 0x9400180050126 0xeea012c005012a))))) (q (q (q (q (w 0x12c25384cd077a 0x323405781748127 0x13c473880958876 0x4c0ab851b0696) (w 0x21ac0fb40af8e12 0x2c64b089db12da 0x32e1f684f10f2d 0xac0128005015d)) (q (w 0x261c386402b800a 0x2be39a8a1f0e82 0x33e2068e331dad 0xdba06ec02b0c89) (w 0x13c428685170a7a 0x2284026889f114e 0x2cfa076c89d1122 0x78434e84470e2a))) (q (q (w 0x3c4049410792da 0x1cd466e84ab020e 0x212c49c848b0162 0x13bc0408085005a) (w 0x10ec3cb83e909da 0x55c4a6827d12a6 0x168454d8d80805b 0x13c404a8157128e)) (q (w 0x55c312802d0696 0x157c49e402d81da 0x1c5406f8b2d0a8a 0x36bc044869d0d86) (w 0x3b417f802d0072 0x192416f8600805b 0x261c3378bb912da 0x1e6c14c82970de2)))) (q (q (q (w 0xd2c51f8a650982 0x239c46f88ed030e 0x3b417f802d11ca 0x1406e80ed019e) (w 0xb601580250006 0x36dc5dc82e907c1 0x1e4c52786e70caa 0x2bc34c869d12c2)) (q (w 0x151a049c34b032e 0x1d9c0b4874b0b06 0x1cf40f78b370ee6 0x894359855b0752) (w 0xa6409084770356 0x53c0a98795052e 0x3d46db84cc812b 0x287c04980af0ece))) (q (q (w 0xebc12b82590956 0x1ed2049c48b010a 0x58439a810d01f6 0x20b40c9862f12c2) (w 0x2bd2058c34b120a 0x12c25384cd077a 0x27240408cdd0956 0x3c40b08b25032a)) (q (w 0xa5c04980950162 0x13f427c87950532 0x244c1a580bf0b36 0x225417f86250916) (w 0x241443188db121a 0x19144858909105a 0xac0168ed50006 0x1912012c005004a))))))) (q (q (q (q (q (q (w 0xae01280051c16 0x277c11481790719 0x248c1a580730072 0x245444b82ff0a5e) (w 0x143c48d890311ba 0x2f82016c9190006 0x278442c86490532 0xe2c0b88699044e)) (q (w 0xd2c17f896d0cea 0x7dc05b81248097 0x2664135872f010a 0x12c0788179164a) (w 0x248c1a5872909ea 0x122c48a883105fe 0x143c6bf890311ba 0x246c705802d123a))) (q (q (w 0x225c48c80990056 0x39b2012c005004a 0x222a015c025000a 0xac322402d9c66) (w 0x276c255824c8097 0xfb42788ab9141a 0x55c6c98c290082 0x32a020cdab0746)) (q (w 0x364c614846b17ea 0x36ac02083a30636 0x14001804b0056 0x140128c2b004a) (w 0x4f43a184a2800b 0x1d32012c6730a92 0x15a40f1854d093a 0x1060f18a770057)))) (q (q (q (w 0x12e101864b0006 0xb82039c64b0009 0x26f4196813b074e 0x1ccc03687728103) (w 0x22640408039052a 0x13ac274406d9032 0x155c09680610a1a 0xcb4518802114c6)) (q (w 0x3a3c01c81fd137a 0x78c453806d00fa 0x22844488073113e 0x3ac002804b009a) (w 0xaa025c0050406 0xc00280eb0c96 0x260414583b48057 0x1b60b587e280c3))) (q (q (w 0x76c34040819866 0x21627581b1191a 0x171449c809f0ee5 0x24e04482951092) (w 0x2704274807d0041 0x1f8c14581650362 0xd2c02c8cc301e2 0x24b4513873f0626)) (q (w 0x15bc29d808f107e 0x1a84251405983fa 0x96421684ab0e32 0x84680408f8876) (w 0x214047807d1462 0xcb41d3812d00b2 0x15bc0f181fd0aba 0x6c404040218006))))) (q (q (q (q (w 0x166496883f09d6 0x20fc6198ec700d9 0x19dc117406d925a 0x7740084081813a) (w 0x34f421285b904d2 0x29402f84e908a6 0x2c021806b02ca 0x10e09685548023)) (q (w 0x1a3402fc0f30201 0xbc4274804303ca 0x59428987c10022 0x1640368081008a) (w 0x3a141a58a610516 0xbfc41f892d144e 0x15bc0f18aff0a76 0x8401c80890006))) (q (q (w 0x14025802b00e6 0x4421d80928023 0x142ab80210072 0x46039802b0096) (w 0xa347008961026d 0x114530805f0522 0x254c04087c10696 0xbfc41f892d1d0a)) (q (w 0x12ca010c0890a76 0x14b404f871916fe 0x8421d82950126 0x26f401c82e70112) (w 0xc039801103c6 0x3ac015804b000a 0x13e42ff81bc8023 0x3b8432a8b41094a)))) (q (q (q (w 0x26f43c98a4f0aae 0x169401c86e90dda 0x23b41a583f50b36 0x237c32581e311ca) (w 0xac008882511ce 0x14101804b000a 0x1f7c524816a8023 0xe12010c925106e)) (q (w 0x1c7c4a182ad00ba 0x10e2298b148057 0x8601085010fbd 0x2eaa015c0430055) (w 0xac001404b898e 0x12c2e8855d0c2e 0xae00180050022 0x1b6418987830149))) (q (q (w 0x39e424d825e80b3 0x364420a811103aa 0x28bc1c28cd300b2 0x6c414583a100ee) (w 0x8a41a5802114c2 0x174430b8e95128a 0x12c02181290c96 0xc01580390112)) (q (w 0x1be400280110026 0x342c1d240218022 0x13a424d80d7046e 0xff436a8e05050a) (w 0x22c0b280430252 0x17fc18f80e28057 0x118c054885d0f7a 0xa2c01583bd098e)))))) (q (q (q (q (q (w 0x33f43ca87df09d6 0x25141a5859b075a 0x157438f864b1d2a 0x142e880130006) (w 0x10ec30b8837124a 0xae01080111ce2 0x32340a9840707f1 0x6544d28c3d0e1e)) (q (w 0x25dc50f803b0e82 0xa54033809f12c2 0x20dc01580390112 0x189430b8e71124a) (w 0x8400984d50006 0x4437c80050022 0x1410180110e12 0x26f432581e28023))) (q (q (w 0xa2c2b840138ad2 0x192c48d822914c2 0xd2c00980391b36 0x225c00180051246) (w 0x217421a40138022 0x17f42ff8b410b82 0x2d5c4de86550aae 0x20c4325891b03c6)) (q (w 0x1ba43c988dd122a 0xd2c2d286ed149e 0x247444b80051246 0x246a010c0110026) (w 0x366c14a89a50c96 0x1b9c4bb80210072 0x2474491834b0b4a 0x4444b80050026)))) (q (q (q (w 0x80c0088e0b01d6 0x7c5d44011800a 0x1424001861b0027 0x1952010c011000a) (w 0x124c3b48793168e 0x166c1a586430aae 0x222c442864b1106 0x1443a886f003e)) (q (w 0x186c00180110042 0xae10180048043 0x29445be40438042 0x360443140598b0a) (w 0xb5c7788a5100b2 0x1660a6803f0552 0x29440a58d97090d 0x37bc42d8eb280bb))) (q (q (w 0xb2402e8ef11ae2 0x1a6434e8a750e2a 0x16401c8e010112 0x191457e81a30246) (w 0x309c1a7809a80b3 0x79c1648335175a 0x1c540dc830703d6 0x1a6434e868d13c2)) (q (w 0x68c70080890452 0x1464633886280bb 0x374c7678e0280bf 0x142033c96d0806) (w 0x1cd428c8cdd00be 0xe40a6806712c2 0x68c29d809700ba 0x14602c84ab0c8a))))) (q (q (q (q (w 0x14541768645147d 0x1a644b087930e6a 0x5d4278843d087e 0x237447688e712da) (w 0x189402888db11be 0x17a431f40518346 0x337202cc0f10946 0x55c2788c9713ba)) (q (w 0x3e43db87c70f82 0x12402c84ab0996 0x3bc46ba4059812e 0x132c0918afd0faa) (w 0x209447687b1008e 0xc2402c88df11ba 0x68c028864501ee 0x1345d188a0808f))) (q (q (w 0x2bf462882af0bda 0x191c01c404d8246 0x1d040d989870cc2 0x12ac5238c670fa2) (w 0x22542788097009a 0x1463228897114e 0x25c3d584cb0099 0x13c4028864501ee)) (q (w 0x11c44b8895114e 0x11c310840c808f 0x206c21d8126808f 0x91c12e8c56809b) (w 0xe4154828500ae 0xfa4710807d0112 0x252c3e283ed0a56 0x10ec026864501ee)))) (q (q (q (w 0x3a7c7218eaf1d76 0x206c0c0861513de 0x22023c0470092 0x319c2188bf50956) (w 0x21e443d888b02da 0x21e44b689610e6a 0x3602004c04910de 0xfa026c0490256)) (q (w 0x21ec004804d0c8a 0x124437887510f2 0x36c1cb87a88013 0x222c2af811d0072) (w 0x122c32286d31106 0x16fc43a88790a76 0x1894024881510de 0xfc016840c807f))) (q (q (w 0x124437887910f6 0xb6023800901e2 0x88c10880b50669 0x19bc39a828500ca) (w 0x276c03e801b0552 0x2ae4773826b0e62 0xe444584f1023a 0x1914441855f07da)) (q (w 0x3c401688891342 0x21e443d853b0012 0x21bc43e85bf10ea 0x260248047102a) (w 0x764442401b8c36 0x7c4458ba909e2 0x21d443c84a3088e 0x2fd2016c049003e))))))))) (q (q (q (q (q (q (q (q (w 0xfe02484311dd6 0x103401680f102da 0x21ec2df858f0c32 0x2602480090036) (w 0xaa4661401b86b6 0x222a016c6430a96 0x192c32188830792 0xe42598a1f0ece)) (q (w 0xe9c22d8817005a 0x14ec5bd84a70946 0xb601f804910ea 0x7c00480f101d6) (w 0x6c024887b0b1e 0x1362828dd2808f 0x1460a2850116f9 0xf406684170315))) (q (q (w 0x6c400e88170182 0x1443e782430a0a 0x78c018888b16de 0x2bf401f886f0c96) (w 0x44a00ec049003e 0x1c0c08c83b10032 0x12841c784cd08b6 0x10ac1d383c1080e)) (q (w 0x146438a846d0966 0x3804057869d0a2e 0xb400e8039176e 0x21d4004853b0916) (w 0xfc312801f10fa 0x6c024887b0b1e 0x2410180eb008e 0x1a402480a68013)))) (q (q (q (w 0x1a2004c009005e 0x154a00cc02f0c42 0x124736401b874e 0x124284401d8012) (w 0xd0c5da402d8012 0x13c42cd87250aee 0xe404b82291116 0xb42df887910f6)) (q (w 0x241188049110a 0x34cc02687ce8063 0xc4445834306a2 0x33f4614403d8092) (w 0x5342788009007a 0x222c01688790062 0x8c40248885012e 0x124617402d8012))) (q (q (w 0xb6004802d005e 0xb400ec01d0c89 0xc60048230805b 0xf60178009185d) (w 0x2402484611345 0x14242df402d805a 0xfe01880090092 0x297c05e83f303d1)) (q (w 0x289436183351572 0x1a74128834d13c2 0x363c0778de70d32 0x222c2788bb71332) (w 0x21f401f850910f2 0xe411480311102 0x240248097005a 0x240248c2b003a))))) (q (q (q (q (w 0x74024803c803b 0x12400483a2803b 0x7442244009803a 0x56c3e4401d87c2) (w 0xc60048478805b 0x2a1440783ad0059 0x25c00487f31012 0xb600487ff0062)) (q (w 0xf600481a30fe5 0x2402487f1005a 0x202454283ac805b 0x243f9880f19d2) (w 0x1ffc0188097005a 0xe2016c03d0012 0x8fc01c403183e6 0xfe0fd8038807b))) (q (q (w 0xe2023c1ff0071 0xa9c01c404d8506 0x15e144803880a3 0xe202cc23d0071) (w 0xa9401c405d83fa 0x19e13c803880cb 0xe2035cc850071 0x31d401c406d967a)) (q (w 0x2064de803880e7 0x34c2042cbdf0071 0x32a401c408b84de 0x2565a280388127) (w 0xe204bc1c30071 0xefc01c40998642 0x2766ae80388137 0xe2052cc7d0071)))) (q (q (q (w 0x5dc01c40a78a4a 0x2c613784b08153 0xe205ac2390071 0x81401c40b797de) (w 0x2fe14e8038817b 0xe2019c0330071 0x28c01c40cb835a 0x33631380388147)) (q (w 0x1a201cc04f0071 0x64016404f805e 0x3e692800e805b 0x1fc2034cafb192d) (w 0x260048049005a 0x223444b80210fe5 0x1e441c8402d8012 0x33e36e86d71392))) (q (q (w 0x2bb206bc44905d9 0x2bb401640db8012 0x186402740dd8012 0x38e278839481bf) (w 0x225a00dc1e50035 0x3ae004888d0086 0x34e2cd835501a5 0x36e06d80eb0fe5)) (q (w 0x1a2075c0090085 0x80c457831509e2 0x186c3fa88ab09b6 0x22c4460821b1172) (w 0xbc4f840698012 0x1a600482ff00d2 0x3b60048043101d 0x9b2075c0eb00d1)))))) (q (q (q (q (q (w 0x3ce67e80ef8406 0xd2c0758d6d0ff2 0x36c034861b01da 0x36c021880881b7) (w 0x1ffa06dc0690012 0x186c00480db0056 0x2232034c01900d2 0x36e03480090346)) (q (w 0x68c44b80430fe5 0x6406d80690012 0x4f44db81288033 0x2429a40438096) (w 0x1a630b88b68097 0xb9406940db8012 0x3ae1ef883281a7 0x21c43f8802110f5))) (q (q (w 0x36a076c0190012 0x9b206dc0ed0482 0x272464680f78c96 0x185c40285a50dde) (w 0x20243ff880f0696 0x2401680110ff2 0x1fc206dc0db01da 0x6400488710056)) (q (w 0x36e06d86448057 0x230407cc539070d 0x1fd445884db1886 0x40606d80dd0012) (w 0x6e13a801b0859 0x203c5cc864b0ff9 0x20243ff843b052a 0x3b408080110ff2)))) (q (q (q (w 0x191406d800901ba 0x2413d806881b7 0xc5424088ae8203 0x612083c0091156) (w 0x19a40cb85ff069a 0x2bc048410f8546 0x26ba088c4ab096a 0x43c088405380a6)) (q (w 0x2e8407587ad008a 0x14c2558a0f0216 0x166c4c48293051e 0x1df445b81071182) (w 0x40462182f70c2e 0x22c445c84db0006 0x22cc45d87f51156 0xb40768009103a))) (q (q (w 0x102440240eb81b6 0xd2c3ca828b0c2e 0x10ec016880f0f1e 0x4440487ff0ff2) (w 0x3b400480db01d6 0x42e1fa880e8203 0x20243ff88070202 0xb407580111002)) (q (w 0xb606d800901da 0x13c4286853f0cd5 0x22dc4608203115e 0x22c445c84db04f6) (w 0x4444688bb1156 0xb401580db0012 0x203c1a580f281d7 0x1fe440487ff100e))))) (q (q (q (q (w 0x2407587f30fea 0x41a075c02d01b6 0x22e426d8c430406 0x36c00480111162) (w 0xae075802d0056 0x20243ff810b100d 0xac3f988010fea 0xae00480db01d6)) (q (w 0x2444680ab0fe9 0x22bc10488b8805b 0x2444687f51886 0xbc50440ab8032) (w 0x42401f831281b7 0x13c00480a0807f 0x29c68640eb8056 0x19408281c5001e))) (q (q (w 0x27401f83b9092a 0xbc02e840913b2 0x9c004859701d6 0xaa007c0190056) (w 0x196322803f81be 0xbc18785f30771 0x165c075803f07de 0xac0048019004e)) (q (w 0x216c10184d2813b 0x79413886c114ea 0x1943198229013a 0x30c0078b3315da) (w 0xac004842f007e 0x240018d68801f 0xd2c0778b668057 0x1fd43f9880d101e)))) (q (q (q (w 0xac00480030ffe 0xe004800301b6 0x21c445b85130a1d 0x80a015c0190012) (w 0x44002887b0042 0xac002c0190012 0x2c418940118006 0xe2010c4cb00b6)) (q (w 0x191429782030742 0x22dc30e8617081a 0xc00c800910e2 0x22da015c005001e) (w 0xe60028009045a 0x10cc21b84b901ad 0x1e4c39a8515049e 0xdfc278853913c2))) (q (q (w 0xc54457869912c2 0x185c4608039005a 0x2234312800f0b7a 0x310c45888ab1166) (w 0x1445b80110f5a 0x4600480030056 0x2b45cc824901f9 0x28c3fe806b0136)) (q (w 0x14bc10182cd0066 0x1fcc2de86170c8a 0x243fa88010fd6 0x3c28987a1100a) (w 0x4400180190fe2 0x82015c0110ffe 0x2012016c7a11aae 0x72019c011045a))))))) (q (q (q (q (q (q (w 0xf3c25e84b90866 0xd2c03880ad15c6 0x12e42d383e0803b 0x2814260872b097a) (w 0xe1201cc34b051a 0x2f0c32c828b0b32 0x1d0439b86f10f26 0xc8c18f803901f6)) (q (w 0x1fac2de857f003a 0xb8a00ec34b1002 0xd2c03883cf0972 0xc7c01c8ca0807f) (w 0x36a405c803f0646 0x201c6478229175a 0x1ff465380cf003a 0x14bc407834b0066))) (q (q (w 0x1fcc31287ff0c2e 0x1fe400487f51002 0x1fc4015802d100a 0x3c00180110032) (w 0x3492008c011010e 0x9ec438401d816a 0x78a015c0190012 0x32c02e80cd003a)) (q (w 0x15a400c80130102 0x10c407c4013801e 0x6443881f915be 0x3c004877d1182) (w 0xb604880e8803b 0x27f44e481950322 0x308c0f282770d8a 0x1eb400e81e30096)))) (q (q (q (w 0x310c460877d05ce 0x22cc45588711162 0x15a400c8009103a 0x4400980dd001e) (w 0xaa00ec0050006 0x1914055402b800a 0xac00282030a76 0x182002c011003a)) (q (w 0x78c1148c2303ca 0x76407834b100e 0x203c3ff80f70729 0x440078013003a) (w 0x243fa87f30006 0x38c3fe4013800a 0x4c40787ff0406 0x4400287f30fea))) (q (q (w 0x16001800f0012 0x50c1fd401181be 0x165c05085ef00ea 0x13c013801114e6) (w 0x2400180050336 0xcac001c00f0032 0x263278002800b 0xa007c2cf0005)) (q (w 0x1934001401186c2 0x6601e80028027 0xa00ec1630005 0x57c0014027867e) (w 0xce1a080028057 0xa01cc00502b9 0xcec001403d890a 0x12e02a8002807f))))) (q (q (q (q (w 0xa027c0590005 0x140b3405586c6 0x16663c8002800b 0xa02dcc590005) (w 0x674001406185b6 0x1ae3a3800280cb 0xa038cb650005 0x26400140758282)) (q (w 0x1be03780028103 0xa043c0a50005 0x2dc001406380c6 0x26e05f80028133) (w 0xf2001c2ab0005 0xc4037409d9cda 0x2e2c3a98a7c8063 0x3438d8ded006e))) (q (q (w 0x340288060801b 0x2e031800b00e6 0x3600e802b03a9 0x137201bc7070079) (w 0x1cd44dc89db0bbe 0x13c467e8c8d06e2 0x24244a288b707da 0x20430b87091d2a)) (q (w 0x27400980090092 0x1e4293842480a3 0x10c00a84410b6a 0x21c200871f0f3e) (w 0x1be430b800b0ae6 0x4c018800900a2 0x1be2005c09d006e 0x2c705402f805e)))) (q (q (q (w 0xf2005c03d005e 0x13c45fd402f8e4e 0x11c04680568063 0x10e2b9804c806f) (w 0xc04285930811 0xee2001c00b005e 0x1841898035012e 0x13c0f18acb0292)) (q (w 0xc02e80190096 0x174021800b005e 0xf4005802f0006 0x354305845e8007) (w 0xbf2017c00f05fa 0x129c2548639018e 0x338431f4035801e 0x39c07082fb0252))) (q (q (w 0x15342b78035005e 0x640f18093066e 0xc01f80090096 0x126406a402f8016) (w 0x18f432182fb174a 0xcdc007802f0a96 0xc00c81e30126 0x6a2017c04b0016)) (q (w 0x242a686390d46 0x78c04983370c16 0xc025800b0032 0x152c0c78642806b) (w 0xbc06082fd006a 0x24c19b803f001e 0xc025800b03c6 0x143443a400f8032)))))) (q (q (q (q (q (w 0x2214441888b10f6 0x1dc07284eb0c36 0x640f18093066e 0xbe025800b0006) (w 0x21e43e78e1710e9 0x186c73488831116 0x10e30d801e806b 0x21ea01ac0190069)) (q (w 0x115c4428875011e 0xbc094861b1cd2 0x155c1d3807d006a 0x2dd42aa8ded0772) (w 0x2401f800f0a9e 0x2c00c81e30132 0x21ec2788ad4801f 0x2214445887910ea))) (q (q (w 0x1c72017c28b0c36 0x13dc0a380358baa 0x21e43e7887505d6 0xba01fc8831116) (w 0x19c2a785570012 0x2c00c81e3001e 0x2c04a81a8801f 0x3a00cc01903c6)) (q (w 0x3e013801901be 0x6602d80550679 0x1ec0c5841f0135 0x15400184a3027a) (w 0x16416c80c50352 0x6400a80550066 0x2c00981e30152 0x1f40324015801e)))) (q (q (q (w 0x21e43e788751c2e 0x39a419e88831116 0x78c05480198c36 0x3c00580150026) (w 0x10c31f40158012 0xc008803305ea 0x2212008c00f002a 0x4430d8e69007e)) (q (w 0x20d2008c0090026 0x5c12d83ed18c2 0x1403881c10e16 0x4fc005802b003a) (w 0x4c0f180a90032 0x3c00880090016 0x13dc01a82ea800b 0x222c43c87cf10ea))) (q (q (w 0x186c73488851106 0x24002800d0026 0xdc06f8011027e 0x1601e800b001e) (w 0x9402c80c900d9 0x2cc41928d4d1686 0x2f403a83fb0052 0x2c009803d03c6)) (q (w 0x7742b98c5c801b 0x142b48013001a 0x1ba002c00b0006 0x2c001800500ba) (w 0x25dc50f801a8007 0x262c20586e70aae 0x67c13b4005852a 0x2fd4057856c8017))))) (q (q (q (q (w 0x21e430c80bb10f6 0x222c00f88850012 0x22c393400d90ea 0x2edc009800d03c6) (w 0x186c3f88e6d0006 0x84c1e58528801b 0x176c2e2846d0b3a 0x1dcc00285190a2e)) (q (w 0x248404f843b0e82 0x224307894b126a 0x22ba002c53b052a 0x12ac057856d0012) (w 0x22c426d859b00a6 0x124460881d1172 0x3e24580890a76 0x155c4e4858d02e5))) (q (q (w 0x28ec36386c501e2 0x10ec03781e504ea 0x27aa008c2950112 0x5614a8a1d01a6) (w 0x1dcc00a81e500dd 0x245448d8923013e 0x3c14a80111062 0x3e044853b0c4a)) (q (w 0x2421d813311dd 0x186447c88f11202 0x224007877d052a 0x13e4329400f8092) (w 0x5421e80070bfa 0x1e6c25285db1b6e 0x1e04f87410ee6 0x8442eb815109bd)))) (q (q (q (w 0x17c0c384b516c2 0xb9c3d8800911b6 0x12942ed8557087a 0x1cc43a087730f36) (w 0x3b74003808300fe 0x239417f88df11ba 0x23b402488ab025e 0x46312853b104a)) (q (w 0x61c2558b4716c1 0x27243c9800900be 0x262c06987710ed2 0x189400886f10b4a) (w 0x22ac47688250a76 0x23740018049025e 0x34007876311ca 0x1a007c0130006))) (q (q (w 0x24944a289190b36 0x22474a8617106e 0x1a4384829505fe 0x340248625001e) (w 0x1c42003c0130006 0x1c1c024869f000a 0x4c001800d000e 0x12ac06887c0800b)) (q (w 0x247449684d1096a 0x1c08687c0800f 0x24449684d1096a 0xfac4864007923a) (w 0x20f433480090bfe 0x24b43a0879b000e 0xa3448e8953107e 0xc02488bb0522)))))))) (q (q (q (q (w 0x95c0118412801f 0x1cd450f8009121a 0xd4c41e8bd3000e 0x261c1ba8197032a) (w 0x20fc496800f0de2 0xa4448e895311ce 0x3e00180491176 0xb9c086854b094d)) (q (w 0x4540cb40118996 0x3ec5e98741130e 0x11400887c1063e 0x1bc03582010e7e) (w 0xc1468291001e 0x254c473883f125a 0x3e48e80491176 0xc8c03780110f81))) (q (q (w 0x1b9c1bb8379107a 0x27c3a080070076 0x20fc4968003001e 0x12445d895311ce) (w 0x11cc33c8de91ce2 0x4c001800d000a 0x261c21180fe800b 0x167c004826c800f)) (q (w 0x1fe43ff880f0b36 0x1243fa8013100e 0xc0028809001a 0x340098040800b) (w 0x124034400f800a 0xa4407d829e8023 0xdda00ac02d051a 0x5400bc379080a)))) (q (q (q (w 0x25843738735005a 0x3c408681970f7a 0x6649288370112 0x5637387350029) (w 0xa8c0f8822b04ed 0x2a00dc0f50d6a 0xa445e686af03e2 0x2c18f8bc68017)) (q (w 0x6c01687410de2 0x380405980f50522 0x22400a8961032a 0x5a005c01512ee) (w 0x1d04016803b0dce 0x843de800b000e 0x24944a289190032 0x1be474a8617106e))) (q (w 0x1c2400982ff0112 0x34001800f0022 0x82c08b4005800a 0x2442008c2e506aa) (w 0xb441f680158012 0x134425584a7074e 0x1cd449a88470cd2 0x5e044819712c2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,46),(2,136896915439647),(3,130872971697813208642609166),(4,219),(5,93545879718851571368623392239188739727705545252266009),(6,12214755360),(7,136904700747808),(8,263420325755663203587176585871987430920409452231540768),(9,235),(10,16643981402),(11,1520396472342170943190155648748810918100655072610336628758),(24,15200680120022513418272),(28,10404368996933625331722),(30,114),(36,1581239),(108,136354072559709),(111,942113),(142,710642567847198789508945674266),(487,37783211921949166198521888),(835,3318039),(839,3318043),(847,136352327688256),(885,16644751475),(899,16644882547),(904,16643940430),(954,3383667),(969,3416445),(1200,3383583),(1208,19647110820264355939139598),(1248,19647258394216945615552526),(1273,3547439),(1295,3383631),(1425,534855082268526168386226962446),(1452,37783211944482009621430304),(1509,114859759342597481028821024),(1513,122105197422654854925770786),(1636,15435980830),(1716,16643940382),(1740,12322780866295170981919),(1746,23878056036510077672480790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522541 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x2f2c004c00901b1 0x1e4c4ac8921002e 0x65c4b086e70d32 0x5200bc0030112) (w 0x43400b4019823a 0xa34148800b0f8a 0x12434f853b05fe 0x25644908935108e)) (q (w 0x1bac009860f1296 0x5e001800d000a 0x36944e0801112e1 0x65c4b08735002e) (w 0x1a7c001808905fe 0x248449a88470092 0x34002860f12b2 0x13c428080388023))) (q (q (w 0x287c2558030802f 0x2241f68d991646 0x8c00b8015802a 0x1a1c34781030002) (w 0x14ec00580f117a6 0x252c49a884712b2 0x6059800305fe 0x9dc2f285831b31)) (q (w 0x129c0f28447074e 0x287c3ba83130946 0x1e4416f84ab13e6 0x195c1e78b590f36) (w 0x42ff83530012 0x256449080030112 0x652000c0f11296 0xc04480010032)))) (q (q (w 0x607889591242 0x12ac25383a70029 0x256449080090a2a 0x404480070e82) (w 0x4c4a5801101e2 0x183c30c86eb0d3e 0xc00680050092 0x400287108003)) (q (w 0x35a2000c0050e0e 0x46648001001e 0x3d01be 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h72 h79 h92 h95 h97 h103 h112 h125 h126
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3973 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,Z963,(R (R Z1904 u97 97) u103 103),Z2977⟩,⟨⟨Z315,Z4044,Z315,Z315⟩,(R Z1176 u95 95),(R u98 Z2158 98),Z3422⟩,⟨⟨Z531,(R Z4123 u126 126),Z531,Z531⟩,(R u59 Z1345 59),Z2345,Z3642⟩,⟨Z717,(R (R Z1656 u95 95) u128 128),Z2710,Z3855⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3989,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1021 u92 92),(R u98 Z1949 98),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u72 Z400 72),Z4061,(R u72 Z400 72),(R u72 Z400 72)⟩,Z1212,(R (R Z2217 u111 111) u123 123),Z3467⟩,⟨⟨Z588,(R Z4139 u112 112),Z588,Z588⟩,Z1407,Z2525,Z3706⟩,⟨Z781,(R u98 Z1740 98),Z2762,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4010,(R u72 Z185 72),(R u72 Z185 72)⟩,Z1065,(R u72 Z2053 72),(R (R Z3121 u92 92) u123 123)⟩,⟨⟨(R u65 Z434 65),(R Z4078 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1247,Z2247,Z3538⟩,⟨⟨Z619,Z4155,Z619,Z619⟩,(R Z1494 u95 95),(R u59 Z2603 59),Z3764⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),(R (R Z2881 u55 55) u64 64),Z3936⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4027,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),(R Z2112 u97 97),Z3321⟩,⟨⟨Z488,(R Z4107 u103 103),Z488,Z488⟩,(R u18 Z1293 18),(R (R Z2300 u47 47) u61 61),Z3602⟩,⟨Z651,Z1532,Z2665,Z3816⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),(R u59 Z2927 59),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3977 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),(R u34 Z1911 34),Z2995⟩,⟨⟨Z320,Z4048,Z320,Z320⟩,(R (R Z1181 u95 95) u119 119),Z2166,Z3434⟩,⟨⟨Z546,Z4127,Z546,Z546⟩,(R u59 Z1357 59),(R (R Z2376 u112 112) u126 126),Z3661⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3995,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R (R Z1979 u47 47) u55 55),(R u59 Z3074 59)⟩,⟨⟨(R u72 Z404 72),Z4065,(R u72 Z404 72),(R u72 Z404 72)⟩,(R u72 Z1216 72),(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨⟨Z595,Z4143,Z595,Z595⟩,Z1418,Z2541,Z3733⟩,⟨Z790,Z1752,Z2776,Z3923⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4014,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1076,Z2065,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u65 Z443 65),(R Z4085 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1262,Z2258,Z3546⟩,⟨⟨Z624,Z4159,Z624,Z624⟩,Z1503,Z2624,Z3774⟩,⟨(R u18 Z886 18),(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z4031,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,(R u82 Z1120 82),(R u34 Z2119 34),Z3328⟩,⟨⟨Z497,(R Z4111 u103 103),Z497,Z497⟩,(R u18 Z1303 18),(R Z2324 u111 111),Z3615⟩,⟨Z663,(R Z1548 u126 126),Z2678,Z3827⟩,⟨Z924,Z1855,(R u125 Z2944 125),(R Z3960 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3981,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),(R u34 Z1924 34),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u72 Z381 72),(R Z4053 u103 103),(R u72 Z381 72),(R u72 Z381 72)⟩,Z1187,(R u59 Z2180 59),Z3452⟩,⟨⟨Z558,Z4131,Z558,Z558⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2453,Z3680⟩,⟨Z735,(R u34 Z1716 34),Z2736,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3999 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1046,Z2011,(R u59 Z3081 59)⟩,⟨⟨(R u1 Z411 1),(R Z4070 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1223,Z2229,Z3500⟩,⟨⟨Z606,Z4147,Z606,Z606⟩,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3741⟩,⟨Z815,Z1770,Z2783,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4018,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),Z2088,(R (R u125 Z3175 125) u126 126)⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1273,(R Z2271 u112 112),Z3561⟩,⟨⟨Z631,Z4163,Z631,Z631⟩,Z1510,(R Z2644 u123 123),Z3799⟩,⟨(R u18 Z894 18),(R u98 Z1826 98),(R Z2911 u128 128),Z3945⟩⟩,⟨⟨⟨Z282,Z4035,Z282,Z282⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2132 34),Z3341⟩,⟨⟨Z512,(R Z4115 u112 112),Z512,Z512⟩,(R u82 Z1319 82),Z2332,Z3619⟩,⟨Z671,Z1620,Z2682,Z3831⟩,⟨Z941,Z1868,Z2948,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3985,Z88,Z88⟩,(R u82 Z1000 82),(R u98 Z1942 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u72 Z392 72),Z4057,(R u72 Z392 72),(R u72 Z392 72)⟩,Z1200,Z2198,Z3462⟩,⟨⟨Z565,(R Z4135 u112 112),Z565,Z565⟩,Z1399,(R (R Z2460 u47 47) u64 64),Z3688⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1735 98),Z2753,Z3878⟩⟩,⟨⟨⟨Z150,Z4006,Z150,Z150⟩,Z1053,Z2017,Z3111⟩,⟨⟨(R u1 Z423 1),Z4074,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u72 Z1227 72),Z2236,Z3519⟩,⟨⟨(R Z615 u92 92),(R Z4151 u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u125 Z1480 125),(R u98 (R u82 Z2587 82) 98),Z3760⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1794 u97 97) u103 103),(R Z2801 u126 126),Z3932⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4023,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1095 18),Z2102,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z460,(R Z4103 u103 103),Z460,Z460⟩,Z1285,Z2285,Z3591⟩,⟨⟨Z637,(R Z4167 u126 126),Z637,Z637⟩,Z1525,Z2652,Z3806⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R u59 Z2916 59),Z3951⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4040,(R u72 Z289 72),(R u72 Z289 72)⟩,Z1156,(R u98 Z2151 98),Z3359⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,(R u82 Z1332 82),Z2341,Z3635⟩,⟨Z703,(R (R Z1631 u31 31) u64 64),Z2696,Z3849⟩,⟨Z952,Z1877,Z2965,(R (R Z3969 u79 79) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3974 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z964,Z1905,Z2978⟩,⟨⟨Z317,Z4045,Z317,Z317⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3424⟩,⟨⟨Z536,(R Z4124 u112 112),Z536,Z536⟩,(R u59 Z1350 59),Z2348,Z3644⟩,⟨Z718,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2719,Z3856⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R u98 Z1950 98),(R u59 Z3042 59)⟩,⟨⟨(R u72 Z401 72),Z4062,(R u72 Z401 72),(R u72 Z401 72)⟩,Z1213,(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨⟨Z590,(R (R Z4140 u112 112) u126 126),Z590,Z590⟩,Z1411,(R Z2537 u97 97),Z3725⟩,⟨Z783,(R u98 Z1742 98),Z2767,Z3920⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4011,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1071,(R u72 Z2056 72),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4079 u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1248,Z2252,Z3540⟩,⟨⟨Z620,Z4156,Z620,Z620⟩,Z1500,(R u59 Z2608 59),Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),(R (R Z2883 u55 55) u64 64),Z3937⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4028,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),(R Z2114 u97 97),Z3323⟩,⟨⟨Z489,(R Z4108 u103 103),Z489,Z489⟩,(R u18 Z1297 18),(R (R Z2302 u47 47) u61 61),Z3604⟩,⟨Z652,Z1534,Z2666,Z3817⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),(R u59 Z2928 59),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3978 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R u34 Z1916 34),Z3007⟩,⟨⟨(R u72 Z329 72),(R Z4049 u126 126),(R u72 Z329 72),(R u72 Z329 72)⟩,Z1182,Z2170,Z3439⟩,⟨⟨Z547,Z4128,Z547,Z547⟩,(R u59 Z1361 59),(R (R Z2378 u112 112) u126 126),Z3663⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3996,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R (R Z1982 u47 47) u55 55),(R u59 Z3075 59)⟩,⟨⟨(R u72 Z405 72),(R Z4067 u103 103),(R u72 Z405 72),(R u72 Z405 72)⟩,Z1217,Z2223,Z3495⟩,⟨⟨Z598,Z4144,Z598,Z598⟩,Z1447,(R u34 (R u18 Z2551 18) 34),Z3735⟩,⟨Z793,Z1753,Z2778,Z3924⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4015 u126 126),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),Z2070,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u65 Z446 65),Z4088,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1264,Z2259,Z3553⟩,⟨⟨Z625,Z4160,Z625,Z625⟩,Z1504,Z2630,Z3784⟩,⟨(R u18 Z887 18),(R u34 Z1813 34),(R (R Z2907 u119 119) u128 128),Z3942⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4032,(R u72 Z275 72),(R u72 Z275 72)⟩,(R u82 Z1121 82),(R u34 Z2125 34),Z3335⟩,⟨⟨Z498,(R Z4112 u103 103),Z498,Z498⟩,(R u18 Z1305 18),Z2329,Z3616⟩,⟨(R Z667 u79 79),(R Z1551 u126 126),Z2679,Z3828⟩,⟨Z934,Z1860,(R u125 Z2945 125),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3982,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R u98 Z1932 98),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u72 Z382 72),Z4054,(R u72 Z382 72),(R u72 Z382 72)⟩,Z1189,(R u59 Z2184 59),Z3456⟩,⟨⟨(R Z559 u79 79),(R Z4132 u126 126),(R Z559 u79 79),(R Z559 u79 79)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3682⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1719 34),(R u125 Z2743 125),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4000 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1048,Z2013,Z3085⟩,⟨⟨(R u1 Z417 1),Z4071,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u72 Z1224 72),Z2230,Z3505⟩,⟨⟨(R Z612 u92 92),Z4148,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3756⟩,⟨(R u72 Z817 72),Z1780,Z2789,Z3929⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4019,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1088 18),Z2091,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4097,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1274,(R Z2275 u112 112),Z3568⟩,⟨⟨Z632,(R Z4164 u126 126),Z632,Z632⟩,Z1513,(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2912,Z3946⟩⟩,⟨⟨⟨Z283,Z4036,Z283,Z283⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2137 34),Z3343⟩,⟨⟨Z513,Z4116,Z513,Z513⟩,(R u82 Z1322 82),Z2333,Z3620⟩,⟨Z681,(R (R Z1628 u31 31) u64 64),Z2690,Z3832⟩,⟨Z948,Z1872,(R u125 Z2956 125),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3986,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1008 82),(R u98 Z1943 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u72 Z395 72),Z4058,(R u72 Z395 72),(R u72 Z395 72)⟩,(R Z1205 u8 8),Z2200,Z3463⟩,⟨⟨Z575,(R Z4136 u112 112),Z575,Z575⟩,Z1400,(R Z2461 u64 64),Z3697⟩,⟨Z777,(R u98 Z1736 98),Z2755,Z3879⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z4007,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,Z1057,Z2019,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4075,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u72 Z1228 72),Z2240,Z3521⟩,⟨⟨(R Z616 u92 92),(R Z4152 u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,(R u125 Z1482 125),Z2594,Z3761⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1795 u97 97) u103 103),(R Z2804 u126 126),Z3933⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4024,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),Z2103,Z3317⟩,⟨⟨Z462,(R Z4104 u103 103),Z462,Z462⟩,Z1286,Z2294,Z3594⟩,⟨Z638,Z1527,Z2653,Z3808⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2921,(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z293,(R Z4041 u112 112),Z293,Z293⟩,Z1158,(R u98 Z2152 98),Z3375⟩,⟨⟨Z524,Z4120,Z524,Z524⟩,(R u82 Z1334 82),Z2342,Z3637⟩,⟨Z711,(R (R Z1653 u92 92) u95 95),Z2697,Z3850⟩,⟨Z960,Z1886,Z2966,(R Z3970 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3975 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,Z966,(R u34 Z1906 34),Z2989⟩,⟨⟨Z318,Z4046,Z318,Z318⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),Z3427⟩,⟨⟨Z541,Z4125,Z541,Z541⟩,(R u59 Z1351 59),Z2362,Z3651⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3857⟩⟩,⟨⟨⟨Z113,(R Z3993 u103 103),Z113,Z113⟩,Z1027,Z1955,Z3071⟩,⟨⟨(R u72 Z402 72),Z4063,(R u72 Z402 72),(R u72 Z402 72)⟩,(R u72 Z1214 72),(R Z2220 u123 123),Z3489⟩,⟨⟨Z591,Z4141,Z591,Z591⟩,Z1412,(R Z2538 u97 97),Z3726⟩,⟨Z784,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2768,Z3921⟩⟩,⟨⟨⟨Z194,Z4012,Z194,Z194⟩,Z1072,(R (R Z2058 u103 103) u112 112),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u65 Z440 65),Z4081,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1254,Z2253,Z3542⟩,⟨⟨Z621,(R Z4157 u126 126),Z621,Z621⟩,Z1501,(R u59 Z2614 59),Z3767⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1803 34),(R (R Z2884 u55 55) u64 64),Z3938⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4029,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),(R Z2115 u97 97),Z3325⟩,⟨⟨Z491,(R Z4109 u103 103),Z491,Z491⟩,(R u18 Z1299 18),(R u125 Z2308 125),Z3613⟩,⟨Z653,Z1538,Z2670,Z3823⟩,⟨Z917,Z1852,(R Z2937 u61 61),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3979 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),(R u34 Z1918 34),(R Z3016 u126 126)⟩,⟨⟨(R u72 Z332 72),Z4050,(R u72 Z332 72),(R u72 Z332 72)⟩,Z1184,(R u59 Z2173 59),Z3445⟩,⟨⟨Z548,Z4129,Z548,Z548⟩,Z1381,(R (R Z2379 u112 112) u126 126),Z3665⟩,⟨Z723,(R u34 Z1714 34),(R u125 Z2731 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3997,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1043,(R (R Z1983 u47 47) u55 55),(R u59 Z3079 59)⟩,⟨⟨Z406,Z4068,Z406,Z406⟩,(R u72 Z1218 72),Z2224,Z3496⟩,⟨⟨Z600,Z4145,Z600,Z600⟩,Z1455,(R u34 (R u18 Z2557 18) 34),Z3738⟩,⟨Z796,Z1763,Z2779,Z3925⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4016 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),Z2076,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u65 Z447 65),Z4091,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1265,Z2265,Z3559⟩,⟨⟨Z628,(R Z4161 u126 126),Z628,Z628⟩,Z1507,(R (R Z2641 u119 119) u123 123),Z3793⟩,⟨(R u18 Z890 18),(R u34 Z1814 34),(R (R Z2909 u119 119) u128 128),Z3943⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z4033 u126 126),(R u72 Z277 72),(R u72 Z277 72)⟩,Z1126,(R u34 Z2128 34),Z3337⟩,⟨⟨(R Z509 u66 66),(R (R Z4113 u103 103) u126 126),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1306 18),Z2330,Z3617⟩,⟨(R Z668 u79 79),Z1606,Z2680,Z3829⟩,⟨Z936,Z1866,Z2946,(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),(R u98 Z1937 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u72 Z388 72),Z4055,(R u72 Z388 72),(R u72 Z388 72)⟩,Z1191,(R u59 Z2186 59),Z3458⟩,⟨⟨(R Z560 u79 79),(R Z4133 u112 112),(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3684⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1720 34),(R u125 Z2744 125),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1051,Z2014,Z3091⟩,⟨⟨(R u1 Z420 1),Z4072,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u72 Z1225 72),Z2233,Z3506⟩,⟨⟨Z613,Z4149,Z613,Z613⟩,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3758⟩,⟨(R u72 Z820 72),Z1781,Z2795,Z3930⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4020,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),Z2093,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,Z1277,Z2276,Z3582⟩,⟨⟨Z633,Z4165,Z633,Z633⟩,Z1515,(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),(R u59 Z2914 59),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4038 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),Z3351⟩,⟨⟨Z517,Z4117,Z517,Z517⟩,(R u82 Z1323 82),Z2335,Z3632⟩,⟨Z694,(R (R Z1629 u31 31) u64 64),Z2691,Z3833⟩,⟨Z950,Z1874,(R u125 Z2957 125),(R Z3966 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3987,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1009 82),(R u98 Z1944 98),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u72 Z398 72),Z4059,(R u72 Z398 72),(R u72 Z398 72)⟩,Z1210,Z2205,Z3464⟩,⟨⟨Z586,(R Z4137 u112 112),Z586,Z586⟩,Z1401,Z2488,Z3703⟩,⟨Z778,(R u98 Z1737 98),Z2756,Z3881⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4008,(R u72 Z172 72),(R u72 Z172 72)⟩,Z1063,Z2025,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4076,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,Z2241,Z3524⟩,⟨⟨(R Z617 u92 92),Z4153,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u125 Z1491 125),(R u59 Z2596 59),Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),Z1799,Z2859,Z3934⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4025 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),Z2106,Z3318⟩,⟨⟨(R Z484 u2 2),(R (R Z4105 u103 103) u112 112),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1288,(R (R Z2297 u47 47) u61 61),Z3595⟩,⟨Z643,Z1528,Z2654,Z3809⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2922,Z3954⟩⟩,⟨⟨⟨Z300,Z4042,Z300,Z300⟩,Z1161,(R u98 Z2154 98),Z3405⟩,⟨⟨Z529,Z4121,Z529,Z529⟩,(R Z1337 u92 92),Z2343,Z3639⟩,⟨Z714,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2699,Z3852⟩,⟨Z961,Z1887,Z2971,(R Z3971 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3976 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,Z967,(R u34 Z1910 34),Z2994⟩,⟨⟨Z319,Z4047,Z319,Z319⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3428⟩,⟨⟨Z542,Z4126,Z542,Z542⟩,(R u59 Z1356 59),Z2364,Z3654⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3994 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,Z1962,(R u59 Z3073 59)⟩,⟨⟨(R u72 Z403 72),(R Z4064 u126 126),(R u72 Z403 72),(R u72 Z403 72)⟩,Z1215,(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨⟨Z593,Z4142,Z593,Z593⟩,Z1413,(R Z2539 u97 97),Z3729⟩,⟨Z787,Z1746,Z2773,Z3922⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4013,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1074,Z2064,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u65 Z441 65),Z4083,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1259,Z2257,Z3543⟩,⟨⟨Z622,Z4158,Z622,Z622⟩,Z1502,(R Z2617 u55 55),Z3773⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),Z2898,(R Z3939 u126 126)⟩⟩,⟨⟨⟨Z244,Z4030,Z244,Z244⟩,(R u82 Z1119 82),Z2117,Z3327⟩,⟨⟨Z495,(R Z4110 u103 103),Z495,Z495⟩,(R u18 Z1302 18),(R u125 Z2319 125),Z3614⟩,⟨Z654,Z1540,Z2671,Z3826⟩,⟨Z922,Z1854,(R u125 Z2943 125),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3980 u79 79) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z981 18),(R u34 Z1922 34),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4051,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1186,(R u59 Z2178 59),Z3447⟩,⟨⟨Z554,Z4130,Z554,Z554⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2450,Z3670⟩,⟨Z726,(R u34 Z1715 34),(R u125 Z2735 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1044,(R (R Z1984 u47 47) u55 55),(R u59 Z3080 59)⟩,⟨⟨(R u1 Z408 1),Z4069,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u72 Z1222 72),Z2228,Z3498⟩,⟨⟨Z604,Z4146,Z604,Z604⟩,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3739⟩,⟨(R u72 Z814 72),Z1765,Z2782,Z3926⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4017,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),Z2083,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u65 Z449 65),Z4093,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1267,Z2269,Z3560⟩,⟨⟨Z630,Z4162,Z630,Z630⟩,Z1509,(R (R Z2642 u119 119) u123 123),Z3794⟩,⟨(R u18 Z891 18),Z1824,(R (R Z2910 u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨Z281,Z4034,Z281,Z281⟩,Z1129,(R u34 Z2131 34),Z3339⟩,⟨⟨(R Z510 u66 66),Z4114,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1311,Z2331,Z3618⟩,⟨(R Z670 u79 79),Z1617,Z2681,Z3830⟩,⟨Z938,Z1867,Z2947,(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3984,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z999 82),(R u98 Z1938 98),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u72 Z389 72),(R Z4056 u112 112),(R u72 Z389 72),(R u72 Z389 72)⟩,Z1197,(R u59 Z2190 59),Z3460⟩,⟨⟨(R Z564 u79 79),(R Z4134 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1395,(R (R Z2459 u47 47) u64 64),Z3686⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R Z2749 u119 119),Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4005,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1052,Z2016,(R Z3097 u64 64)⟩,⟨⟨(R u1 Z421 1),Z4073,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1226,Z2235,Z3517⟩,⟨⟨(R Z614 u92 92),Z4150,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1478,(R u98 (R u82 Z2586 82) 98),Z3759⟩,⟨(R (R Z826 u79 79) u112 112),Z1792,(R Z2800 u126 126),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4022 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),Z2094,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z459,(R Z4101 u126 126),Z459,Z459⟩,Z1282,Z2283,Z3589⟩,⟨⟨Z634,(R Z4166 u126 126),Z634,Z634⟩,Z1516,Z2647,Z3803⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R u59 Z2915 59),Z3950⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4039,(R u72 Z288 72),(R u72 Z288 72)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3357⟩,⟨⟨Z518,Z4118,Z518,Z518⟩,(R u82 Z1331 82),Z2339,Z3633⟩,⟨Z695,(R (R Z1630 u31 31) u64 64),Z2693,Z3848⟩,⟨Z951,Z1875,(R Z2962 u123 123),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3988,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),(R u98 Z1948 98),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R u72 Z399 72),Z4060,(R u72 Z399 72),(R u72 Z399 72)⟩,(R u72 Z1211 72),Z2211,Z3465⟩,⟨⟨Z587,(R Z4138 u112 112),Z587,Z587⟩,Z1406,Z2512,Z3704⟩,⟨Z780,(R u98 Z1739 98),Z2761,Z3918⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4009,(R u72 Z184 72),(R u72 Z184 72)⟩,Z1064,Z2028,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z429,Z4077,Z429,Z429⟩,Z1236,Z2242,Z3536⟩,⟨⟨Z618,Z4154,Z618,Z618⟩,(R u125 Z1493 125),(R u59 Z2602 59),Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1800 34),(R (R Z2880 u55 55) u64 64),Z3935⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4026,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1108 82),(R Z2111 u97 97),Z3319⟩,⟨⟨Z486,(R Z4106 u103 103),Z486,Z486⟩,(R u18 Z1290 18),(R (R Z2299 u47 47) u61 61),Z3596⟩,⟨Z650,Z1529,Z2664,Z3813⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),(R u59 Z2926 59),Z3955⟩⟩,⟨⟨⟨Z314,Z4043,Z314,Z314⟩,Z1167,(R u98 Z2157 98),Z3417⟩,⟨⟨Z530,Z4122,Z530,Z530⟩,Z1341,Z2344,Z3641⟩,⟨Z716,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2700,Z3854⟩,⟨Z962,(R (R Z1901 u97 97) u103 103),Z2972,(R (R Z3972 u79 79) u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
