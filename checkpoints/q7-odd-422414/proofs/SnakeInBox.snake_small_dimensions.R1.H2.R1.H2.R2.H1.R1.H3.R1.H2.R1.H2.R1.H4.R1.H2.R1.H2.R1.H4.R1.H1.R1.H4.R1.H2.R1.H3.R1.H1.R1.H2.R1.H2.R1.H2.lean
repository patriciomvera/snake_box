import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138548666662936) (lf 155655) (lf 155655)) (lf 1417379) (lf 14564270279) (lf 68727060930637)) (node (node (lf 113810124972175) (lf 15704899690) (lf 113810124972175) (lf 113810124972175)) (lf 96218744414351) (lf 123709085573321) (lf 1693419988130136120)) (node (node (lf 118207768879251) (lf 14362124374) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957911) (lf 1777753) (lf 3326245)) (node (lf 12684894365) (lf 139101174472885) (lf 193520556769312) (lf 3424615))) (node (node (node (lf 9597689991) (lf 10603487262) (lf 9597689991) (lf 9597689991)) (lf 127005875298439) (lf 129206509478091) (lf 62129722695761)) (node (node (lf 114909770817679) (lf 133053121708086) (lf 114909770817679) (lf 114909770817679)) (lf 132503030849681) (lf 1728595) (lf 942139)) (node (node (lf 84628054252200188107210760) (lf 133055940280416) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297269) (lf 119311441764505) (lf 3522871)) (node (lf 10671546511) (lf 1433759) (lf 57731273252903) (lf 3539313))) (node (node (node (lf 900803498022609030) (lf 136350046027806) (lf 900803498022609030) (lf 900803498022609030)) (lf 12416524425) (lf 15906480331) (lf 7852679267)) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (lf 133602945179827) (lf 981902380739747986) (lf 3195139)) (node (node (lf 32437673631771) (lf 133057014022256) (lf 32437673631771) (lf 32437673631771)) (lf 33539064487963) (lf 9150593986187708924056) (lf 3342663)) (node (lf 35736342732817) (lf 811075) (lf 62129454243881) (lf 83572547584016))) (node (node (node (lf 95118293082253) (lf 15704809578) (lf 95118293082253) (lf 95118293082253)) (lf 3288702989) (lf 114363102478478) (lf 68727597867061)) (node (node (lf 954862087519248530) (lf 15435874371) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622771) (lf 48934106587159) (lf 3424537)) (node (lf 102814874558603) (lf 35738222026781) (lf 16980336797) (lf 3490135)) (node (lf 123708011454621) (lf 113812943986823) (lf 1117024664621220008) (lf 85772107743256)))) (node (node (node (node (lf 1335431) (lf 102265050841116) (lf 1335431) (lf 1335431)) (lf 1482925) (lf 15638077641) (lf 132507057873101)) (node (node (lf 113811198697611) (lf 16912859260) (lf 113811198697611) (lf 113811198697611)) (lf 1450033) (lf 123709085573265) (lf 136905641107641)) (node (node (lf 118207768879239) (lf 138552827412566) (lf 118207768879239) (lf 118207768879239)) (lf 12282290327) (lf 53332287348809) (lf 3309863)) (node (lf 12684861581) (lf 139100905906333) (lf 123709555343520) (lf 3211625))) (node (node (node (lf 10134610055) (lf 102265185058846) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 120410416439435) (lf 1657386792527724592)) (node (node (lf 7674638247921714299016) (lf 12482797626) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 50033618214931) (lf 13946297028757492023354)) (node (node (lf 119309428007063) (lf 16107044965) (lf 119309428007063) (lf 119309428007063)) (lf 106115288703129) (lf 136903762043081) (lf 3375425)) (node (lf 18144022470673) (lf 1441187618913452064) (lf 1612345298024710182) (lf 3375481))) (node (node (node (lf 2885787659) (lf 12214255651) (lf 2885787659) (lf 2885787659)) (lf 129204361732267) (lf 1941709) (lf 7718199347)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (lf 133602945163411) (lf 7852433491) (lf 3293443)) (node (node (lf 32437539397643) (lf 138554706460786) (lf 32437539397643) (lf 32437539397643)) (lf 11584825526706189451290) (lf 14698569931) (lf 3359055)) (node (lf 53328528744465) (lf 1745097) (lf 136905372803303) (lf 100065222246416))) (node (node (node (lf 17043571204107) (lf 16912449571) (lf 17043571204107) (lf 17043571204107)) (lf 15906218155) (lf 53331750412365) (lf 136905641320629)) (node (node (lf 17044108140551) (lf 16643981379) (lf 17044108140551) (lf 17044108140551)) (lf 12685090997) (lf 1540279456911474710) (lf 3522845)) (node (lf 120407194820747) (lf 68723839311925) (lf 15101173917) (lf 3375457)) (node (lf 7084274890716363292816) (lf 127008023109831) (lf 130307900334283) (lf 102264782405656)))) (node (node (node (node (lf 89070240874630) (lf 117658213859356) (lf 89070240874630) (lf 89070240874630)) (lf 56628540137479) (lf 15638012041) (lf 130307900154029)) (node (node (lf 113811198828687) (lf 113261912113206) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446953) (lf 132505178579089) (lf 1121530463204868280)) (node (node (lf 118208171532423) (lf 128657491050586) (lf 118208171532423) (lf 118208171532423)) (lf 66524279136309) (lf 66526426882073) (lf 3277107)) (node (lf 1288047087694594070) (lf 1581239) (lf 128658297348258) (lf 3309933))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 1053955576194228362) (lf 132507057660081)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (lf 7084346957107568115856) (lf 133605092925651) (lf 1711436585663037500)) (node (node (lf 6789122479188201341064) (lf 128658296356966) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184553) (lf 123709622493337) (lf 3506497)) (node (lf 35736342749209) (lf 12953526449) (lf 127558852821190) (lf 3539321))) (node (node (node (lf 13624254603) (lf 12885426211) (lf 13624254603) (lf 13624254603)) (lf 129204361715851) (lf 44535523139655) (lf 134156727894226)) (node (node (lf 15944596496403) (lf 131954281152576) (lf 15944596496403) (lf 15944596496403)) (lf 4094074931) (lf 14564368595) (lf 3482023)) (node (lf 32437673615371) (lf 12550824107) (lf 15101288661) (lf 3539279)) (node (lf 123705863954585) (lf 56630151028807) (lf 136904835915945) (lf 113259361976336))) (node (node (node (lf 9961376916589078724614) (lf 12886327360) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 15906349229) (lf 62128917192783) (lf 139104933028053)) (node (node (lf 47832447000599) (lf 123159127523406) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 119311441748119) (lf 3473695)) (node (lf 6862900449933387776138) (lf 95509714816837451367415836) (lf 1008926177527169180) (lf 3490145)) (node (lf 417827) (lf 963883583378350214) (lf 129758144512202) (lf 117657945423896)))) (node (node (node (node (lf 2617368583) (lf 128653330300956) (lf 2617368583) (lf 2617368583)) (lf 127005875314855) (lf 43435877294091) (lf 1080994218401956012)) (node (node (lf 82209907429036952849072140) (lf 12214640694) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030849709) (lf 132506252353681) (lf 1024091)) (node (node (lf 7896026202252887867526) (lf 138553095848026) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279136281) (lf 53332287234073) (lf 3359031)) (node (lf 10805829783) (lf 1532079) (lf 860261) (lf 3441009))) (node (node (node (lf 84122371432583) (lf 126454441230366) (lf 84122371432583) (lf 84122371432583)) (lf 15637749927) (lf 7315497035) (lf 132506990543024)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 30240126951443) (lf 133605361377491) (lf 16980484285)) (node (node (lf 7969822190145161560200) (lf 138553901154406) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150449853405433594024) (lf 136904298930329) (lf 3227973)) (node (lf 53330676293663) (lf 869298094524989600) (lf 127008761233574) (lf 3342715))) (node (node (node (lf 11476885643) (lf 14362001443) (lf 11476885643) (lf 11476885643)) (lf 8633913990596238000266) (lf 1504246261309030414) (lf 2007157)) (node (node (lf 86321931657363) (lf 13825065027) (lf 86321931657363) (lf 86321931657363)) (lf 7852204085) (lf 1777877) (lf 3326217)) (node (lf 87421711769739) (lf 846779546229620890) (lf 16980336853) (lf 3342675)) (node (lf 106113677893785) (lf 56630687883271) (lf 132506789159081) (lf 131951059927056))) (node (node (node (lf 87420906365063) (lf 14631157850) (lf 87420906365063) (lf 87420906365063)) (lf 97318524510351) (lf 62128917192721) (lf 1135043461982617780)) (node (node (lf 47830836371463) (lf 136353267253326) (lf 47830836371463) (lf 47830836371463)) (lf 1396146674501730326) (lf 972895731106496662) (lf 3195173)) (node (lf 33537051025421) (lf 103916399599773) (lf 1135030265628426396) (lf 3228003)) (node (lf 1466531) (lf 5973352521) (lf 129207784521898) (lf 128653061865496))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 86871887822876) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482915) (lf 15638012103) (lf 68727060930605)) (node (node (lf 113811198713999) (lf 16107552880) (lf 113811198713999) (lf 113811198713999)) (lf 11745452175) (lf 132505178595529) (lf 1693419987324829752)) (node (node (lf 87421443301511) (lf 128657222615126) (lf 87421443301511) (lf 87421443301511)) (lf 12416639143) (lf 53332287348821) (lf 3162407)) (node (lf 103914386137229) (lf 106115557073053) (lf 193520556703776) (lf 3457383))) (node (node (node (lf 10134560903) (lf 10940039198) (lf 10134560903) (lf 10134560903)) (lf 6715398561535624495238) (lf 129207314784459) (lf 62129454063665)) (node (node (lf 114910844559501) (lf 136351656640566) (lf 114910844559501) (lf 114910844559501)) (lf 106114751766673) (lf 50033618231379) (lf 876635)) (node (node (lf 84122774184073) (lf 136354475212896) (lf 84122774184073) (lf 84122774184073)) (lf 106115288719513) (lf 123709622509769) (lf 3359035)) (node (lf 720663361889681550) (lf 864793395251757214) (lf 1612345848116297798) (lf 3309941))) (node (node (node (lf 900812294115631238) (lf 138549069316126) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637881001) (lf 1712333) (lf 7852679251)) (node (node (lf 14161191059) (lf 113262583201856) (lf 14161191059) (lf 14161191059)) (lf 133603213615283) (lf 1089990970819895442) (lf 3227907)) (node (node (lf 50029859676187) (lf 136355548954736) (lf 50029859676187) (lf 50029859676187)) (lf 4094124083) (lf 1794139) (lf 3162443)) (node (lf 53328528777233) (lf 696397) (lf 66527500755017) (lf 85771570872336))) (node (node (node (lf 112710479126669) (lf 16241279011) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 114363102445710) (lf 112434676543674628493180980)) (node (node (lf 1237015) (lf 15704342595) (lf 1237015) (lf 1237015)) (lf 12685058227) (lf 48934106488855) (lf 3522841)) (node (lf 120407060603019) (lf 68723839311931) (lf 16980386005) (lf 3539287)) (node (lf 123705863905425) (lf 127008023060679) (lf 1925227) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 105563585773596) (lf 1204363) (lf 1204363)) (lf 98967590600866) (lf 14027399305) (lf 132507057873069)) (node (node (lf 96217938911367) (lf 102266795671606) (lf 96217938911367) (lf 96217938911367)) (lf 35737416605713) (lf 132505178595473) (lf 136905574121688)) (node (node (lf 118209782161559) (lf 123159932829786) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 66526963769431) (lf 3326247)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 1859683) (lf 3342697))) (node (node (node (lf 11208351879) (lf 105563719991326) (lf 11208351879) (lf 11208351879)) (lf 3288670247) (lf 129206509461643) (lf 1657386792259289136)) (node (node (lf 7674638256168252850316) (lf 113262180548666) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607913) (lf 63227757748243) (lf 2072701)) (node (node (lf 119309428007061) (lf 16241279077) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184565) (lf 119311441666201) (lf 3408193)) (node (lf 35736342749213) (lf 1441187618913386528) (lf 128108608643271) (lf 3424633))) (node (node (node (lf 1812062219) (lf 12215148598) (lf 1812062219) (lf 1812062219)) (lf 129205167038635) (lf 1679501) (lf 134706483716307)) (node (node (lf 12013756563) (lf 12885729344) (lf 12013756563) (lf 12013756563)) (lf 133603213598867) (lf 7852466261) (lf 3326211)) (node (node (lf 50029725442059) (lf 138555109113976) (lf 50029725442059) (lf 50029725442059)) (lf 12685107379) (lf 14698569883) (lf 3440975)) (node (lf 53330676293657) (lf 1745101) (lf 132506789404873) (lf 102264245534736))) (node (node (node (lf 43432789811215) (lf 16912769148) (lf 43432789811215) (lf 43432789811215)) (lf 12685025453) (lf 62127843434573) (lf 139104664576213)) (node (node (lf 30238650343447) (lf 16912449603) (lf 30238650343447) (lf 30238650343447)) (lf 12416622741) (lf 1540279456911376406) (lf 3359007)) (node (lf 120409073901723) (lf 35738221912093) (lf 16980385949) (lf 3408225)) (node (lf 8265006124671624773784) (lf 118211393151111) (lf 130307900334251) (lf 105563317338136)))) (node (node (node (node (lf 1105927) (lf 119857237147676) (lf 1105927) (lf 1105927)) (lf 10846928731713944436742) (lf 8560262142083443769480) (lf 139104396091597)) (node (node (lf 6420178585566483398790) (lf 117659958689846) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446929) (lf 132506252353737) (lf 136904768684216)) (node (node (lf 118209782210711) (lf 131956025983066) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558569) (lf 66526963769429) (lf 3309875)) (node (lf 1288047087694594062) (lf 1581231) (lf 133056343859362) (lf 3342701))) (node (node (node (lf 13356032135) (lf 119857371365406) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 1053962173263995018) (lf 132506990739664)) (node (node (lf 1812111379) (lf 12483076154) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320616) (lf 118211795902611) (lf 16980549869)) (node (node (lf 7969714099905612644488) (lf 131956831289446) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184537) (lf 136903762026649) (lf 3522881)) (node (lf 53328528793625) (lf 12953526433) (lf 127558852821158) (lf 3187075))) (node (node (node (lf 10403045515) (lf 12886237248) (lf 10403045515) (lf 10403045515)) (lf 129205167022219) (lf 44535523106831) (lf 134156727894194)) (node (node (lf 29139004497941) (lf 133053792796736) (lf 29139004497941) (lf 29139004497941)) (lf 3557187605) (lf 1745107) (lf 3514795)) (node (lf 50031738740763) (lf 12550824091) (lf 15101288653) (lf 3162451)) (node (lf 123705863954577) (lf 56630687948871) (lf 128108608430249) (lf 117657408552976))) (node (node (node (lf 87420906365067) (lf 1425475) (lf 87420906365067) (lf 87420906365067)) (lf 15906218125) (lf 53331750412305) (lf 139104933028021)) (node (node (lf 30238650327059) (lf 128656685744206) (lf 30238650327059) (lf 30238650327059)) (lf 31339772698647) (lf 119311441649815) (lf 3490079)) (node (lf 8043492070650799079562) (lf 139101174472891) (lf 1135030266031145116) (lf 3514795)) (node (lf 811043) (lf 1035941177416278150) (lf 129758144512170) (lf 119856968712216)))) (node (node (node (node (lf 4764852231) (lf 133051376877596) (lf 4764852231) (lf 4764852231)) (lf 127004935774343) (lf 50033081278475) (lf 1135037413930401964)) (node (node (lf 82209907429036952849072136) (lf 126456051843126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030849705) (lf 8855446076609906966728) (lf 1024059)) (node (node (lf 7896026205551422750854) (lf 126458870415456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023605) (lf 66526963769369) (lf 3424567)) (node (lf 10805829775) (lf 1532063) (lf 893029) (lf 3457393))) (node (node (node (lf 110511187370119) (lf 128653464518686) (lf 110511187370119) (lf 110511187370119)) (lf 12416589993) (lf 5436448781) (lf 132506722107568)) (node (node (lf 5570256915) (lf 133053390143546) (lf 5570256915) (lf 5570256915)) (lf 32439284424723) (lf 120410953375891) (lf 139104597409980)) (node (node (lf 1269787) (lf 133056611369066) (lf 1269787) (lf 1269787)) (lf 9150449853405433594008) (lf 136903761928345) (lf 3260741)) (node (lf 18143888220177) (lf 581699) (lf 1908841) (lf 3391869))) (node (node (node (lf 13624369291) (lf 14630469667) (lf 13624369291) (lf 13624369291)) (lf 1417261) (lf 1504245711217672206) (lf 68727597867123)) (node (node (lf 99516071190675) (lf 14362001475) (lf 99516071190675) (lf 99516071190675)) (lf 4094074901) (lf 16443449557) (lf 3293455)) (node (lf 120407194837147) (lf 1548349) (lf 14698586269) (lf 3359063)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 136904835670185) (lf 133050571571216))) (node (node (node (lf 96216999387271) (lf 15033811040) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 123709085573325) (lf 2039929)) (node (node (lf 47832447049751) (lf 138552290541646) (lf 47832447049751) (lf 47832447049751)) (lf 1396146124410372118) (lf 118761685926038) (lf 3227941)) (node (lf 10478020867438799962132) (lf 139100906021037) (lf 1843297) (lf 3309923)) (node (lf 1859747) (lf 7047094345) (lf 1941613) (lf 131951596797976))))) (node (node (node (node (node (lf 1138823) (lf 11678220316) (lf 1138823) (lf 1138823)) (lf 1417385) (lf 13490512009) (lf 110016824868412175078228012)) (node (node (lf 96217938911371) (lf 16241770610) (lf 96217938911371) (lf 96217938911371)) (lf 11745419407) (lf 114912858284177) (lf 136905641238745)) (node (node (lf 100615985504407) (lf 133055269191766) (lf 100615985504407) (lf 100615985504407)) (lf 12416639127) (lf 66526426882133) (lf 3211559)) (node (lf 10537312397) (lf 139101174472877) (lf 1585320401054597152) (lf 3506535))) (node (node (node (lf 11208302727) (lf 11678236702) (lf 11208302727) (lf 11208302727)) (lf 8486322021408760414342) (lf 129206375243915) (lf 1657386792527921232)) (node (node (lf 6493974569610265067656) (lf 138550679928886) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607917) (lf 47834460741651) (lf 876603)) (node (node (lf 101715094462613) (lf 138553498501216) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297257) (lf 136904298930391) (lf 3277117)) (node (lf 1318945) (lf 1581121) (lf 1612345848116297766) (lf 3342709))) (node (node (node (lf 1138699) (lf 1425443) (lf 1138699) (lf 1138699)) (lf 8560118009301034123400) (lf 15906513101) (lf 7852679219)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 133602810945683) (lf 1744981) (lf 3260675)) (node (node (lf 32437539397651) (lf 138554572243056) (lf 32437539397651) (lf 32437539397651)) (lf 4094124059) (lf 6107586587) (lf 3244363)) (node (lf 53330676293661) (lf 11953940565911115726914) (lf 66528037642281) (lf 86871082516496))) (node (node (node (lf 918828892453707914) (lf 16241680498) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686315) (lf 113813011087502) (lf 139104933028083)) (node (node (lf 17044108140563) (lf 16107044931) (lf 17044108140563) (lf 17044108140563)) (lf 12148170901) (lf 47834326425623) (lf 3244315)) (node (lf 120409073885339) (lf 68723570860061) (lf 15101239453) (lf 3539291)) (node (lf 123708011454617) (lf 118210990497927) (lf 7315742819) (lf 11678187544)))) (node (node (node (node (lf 1335435) (lf 10469531676) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 15638143177) (lf 139104127639757)) (node (node (lf 113810124955783) (lf 105565330604086) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446957) (lf 132506252353741) (lf 136905574121656)) (node (node (lf 118208171532435) (lf 14630559834) (lf 118208171532435) (lf 118208171532435)) (lf 35737953558581) (lf 53332287348761) (lf 3309867)) (node (lf 1302559) (lf 9298023808194401697964) (lf 106994141370980030466244642) (lf 3178861))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 129207314768011) (lf 132507057856721)) (node (node (lf 7674638256168252850312) (lf 117660227125306) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 102158438020455122562727954) (lf 8389566573)) (node (node (lf 101715631349897) (lf 16643981413) (lf 101715631349897) (lf 101715631349897)) (lf 136901614280857) (lf 136903762043033) (lf 3440961)) (node (lf 53328528793629) (lf 1441187618644951072) (lf 128108608413863) (lf 3449251))) (node (node (node (lf 5033287691) (lf 12482723875) (lf 5033287691) (lf 5033287691)) (lf 129204227498123) (lf 15906480269) (lf 134706483716275)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 6863008549520194945170) (lf 5973385237) (lf 3350935)) (node (lf 50031738724379) (lf 12685107371) (lf 14698504347) (lf 3457359)) (node (lf 53330676293649) (lf 14228750536) (lf 132506789404841) (lf 105562780467216))) (node (node (node (lf 43432789794827) (lf 12215238710) (lf 43432789794827) (lf 43432789794827)) (lf 15906250925) (lf 53331750412361) (lf 139104664576181)) (node (node (lf 47830836387863) (lf 117661569302606) (lf 47830836387863) (lf 47830836387863)) (lf 16443187381) (lf 1540278906820018198) (lf 3408159)) (node (lf 120409073868947) (lf 68723839311917) (lf 16980287645) (lf 3440993)) (node (lf 319523) (lf 127007486173319) (lf 130307900137643) (lf 10201096216)))) (node (node (node (node (lf 1006706695) (lf 123155772080156) (lf 1006706695) (lf 1006706695)) (lf 10847144904496058220550) (lf 1663051) (lf 139104396091565)) (node (node (lf 7600770206283894702214) (lf 119858981978166) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 106114751783085) (lf 123709085524113) (lf 1024115)) (node (node (lf 118209782145159) (lf 133055537627226) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558553) (lf 53332287332377) (lf 3326259)) (node (lf 1288047087694561294) (lf 1581215) (lf 133056612294818) (lf 3285391))) (node (node (node (lf 9740205152083120300038) (lf 123155906297886) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879653543) (lf 1679437) (lf 132506990739632)) (node (node (lf 3422724115) (lf 126456320278586) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 133605361361107) (lf 139104664527037)) (node (node (lf 7969822186296669536392) (lf 133056342933606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 136904298930377) (lf 3547567)) (node (lf 35736342749201) (lf 12953460897) (lf 1044962122311188646) (lf 3219847))) (node (node (node (lf 11476787339) (lf 1335363) (lf 11476787339) (lf 11476787339)) (lf 6862972516324592599178) (lf 1504246261309063238) (lf 134156727763122)) (node (node (lf 46732801187861) (lf 136352327729216) (lf 46732801187861) (lf 46732801187861)) (lf 7852171315) (lf 16443416787) (lf 3547567)) (node (lf 85232590957988797898440714) (lf 12550758555) (lf 16980386011) (lf 3277139)) (node (lf 123708011454623) (lf 47834057990151) (lf 136905372803273) (lf 119856431841296))) (node (node (node (lf 96216999387275) (lf 13825851470) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510375) (lf 62127843434513) (lf 1117027414004367540)) (node (node (lf 47830836371475) (lf 131955220676686) (lf 47830836371475) (lf 47830836371475)) (lf 1396146674501828646) (lf 118211661586583) (lf 3522847)) (node (lf 1286173) (lf 103916399665309) (lf 1135030266031079580) (lf 3539297)) (node (lf 1368227) (lf 1035945575462789254) (lf 129758144315562) (lf 123155503644696)))) (node (node (node (node (lf 2617434119) (lf 136349911810076) (lf 2617434119) (lf 2617434119)) (lf 127005875364007) (lf 99740291233316286277107722) (lf 1135039063399170220)) (node (node (lf 114908697059465) (lf 128655075131446) (lf 114908697059465) (lf 114908697059465)) (lf 106114751783057) (lf 8265082710607389065360) (lf 942187)) (node (node (lf 84626873552489231146975240) (lf 128657893703776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524816023593) (lf 123709622509781) (lf 3473719)) (node (lf 10671579287) (lf 1499311) (lf 958565) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 131951999451166) (lf 92919001391241) (lf 92919001391241)) (lf 11879653513) (lf 14027432139) (lf 1085497268139327664)) (node (node (lf 5570453523) (lf 136351925076026) (lf 5570453523) (lf 5570453523)) (lf 63225878470707) (lf 133605092909203) (lf 3162371)) (node (node (lf 17044376608787) (lf 136355146301546) (lf 17044376608787) (lf 17044376608787)) (lf 9150449853405433495704) (lf 9150593986187843240136) (lf 3293509)) (node (lf 35736342732825) (lf 614467) (lf 66528037642343) (lf 3416479))) (node (node (node (lf 13624500363) (lf 14631067738) (lf 13624500363) (lf 13624500363)) (lf 3020251149) (lf 114912858300559) (lf 66528306159669)) (node (node (lf 99516339658901) (lf 14630469699) (lf 99516339658901) (lf 99516339658901)) (lf 7852236853) (lf 2007253) (lf 3522833)) (node (lf 102814874558611) (lf 35738222026805) (lf 16980336845) (lf 3424599)) (node (lf 106113677893777) (lf 118211393167559) (lf 1080992019110232232) (lf 136349106503696))) (node (node (node (lf 113809185431687) (lf 1425509) (lf 113809185431687) (lf 113809185431687)) (lf 97318524477583) (lf 132505178595533) (lf 1693419988130267224)) (node (node (lf 47832446984199) (lf 119861129461846) (lf 47832446984199) (lf 47832446984199)) (lf 12416639155) (lf 118761685827734) (lf 3260709)) (node (lf 10478020867438799962124) (lf 139100906021021) (lf 53332287299617) (lf 3342691)) (node (lf 434217) (lf 7047159881) (lf 68727060930667) (lf 133051108442136))))) (node (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 1482921) (lf 14564335817) (lf 139104396091627)) (node (node (lf 113810124955787) (lf 16644423800) (lf 113810124955787) (lf 113810124955787)) (lf 792729753094504590) (lf 132506252353743) (lf 136905641238713)) (node (node (lf 118208171548823) (lf 136353804124246) (lf 118208171548823) (lf 118208171548823)) (lf 12282388631) (lf 48934106603545) (lf 3227943)) (node (lf 12684861589) (lf 139100905971869) (lf 15101206689) (lf 3539303))) (node (node (node (lf 13355786375) (lf 100066161770526) (lf 13355786375) (lf 13355786375)) (lf 8486322024707295297670) (lf 129207314800843) (lf 1657386792527921200)) (node (node (lf 7674566190327676371080) (lf 105565599039546) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833297) (lf 63228026216531) (lf 745531)) (node (node (lf 101715631349911) (lf 15704342629) (lf 101715631349911) (lf 101715631349911)) (lf 136901614297241) (lf 123709622509721) (lf 3350935)) (node (lf 18144022470681) (lf 1441187618913452080) (lf 1612345848116068390) (lf 3252619))) (node (node (node (lf 1006739467) (lf 1425571) (lf 1006739467) (lf 1006739467)) (lf 10994736873683535806474) (lf 14027432077) (lf 64329148424243)) (node (node (lf 12013723795) (lf 119859653066816) (lf 12013723795) (lf 12013723795)) (lf 133603213631667) (lf 5973385299) (lf 3285391)) (node (node (lf 50029725442067) (lf 136355683172466) (lf 50029725442067) (lf 50029725442067)) (lf 3959840795) (lf 1558295504352788506) (lf 3342667)) (node (lf 35736342700049) (lf 1679561) (lf 108807456308923179341512744) (lf 11678122000))) (node (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (lf 12684992683) (lf 1712209) (lf 136905641320661)) (node (node (lf 47830433718291) (lf 16241279043) (lf 47830433718291) (lf 47830433718291)) (lf 16443154611) (lf 1540279456911474758) (lf 3391773)) (node (lf 120407194820755) (lf 35738221977629) (lf 16980385997) (lf 3318163)) (node (lf 123708011454609) (lf 127007083520135) (lf 7315742795) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 113260167282716) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 14564270217) (lf 139104127639725)) (node (node (lf 113811198697607) (lf 12214362166) (lf 113811198697607) (lf 113811198697607)) (lf 35737416572945) (lf 123709085556881) (lf 136905573990584)) (node (node (lf 118209782145171) (lf 126458467762266) (lf 118209782145171) (lf 118209782145171)) (lf 31339772813337) (lf 66526426882121) (lf 3162419)) (node (lf 17044242358287) (lf 1581243) (lf 133606435250403) (lf 3244397))) (node (node (node (lf 11208417415) (lf 113260301500446) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 981897982156300426) (lf 132507057856689)) (node (node (lf 7674638256168252833928) (lf 119859250413626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 120410953392339) (lf 8389566525)) (node (node (lf 119307817394313) (lf 16912449637) (lf 119307817394313) (lf 119307817394313)) (lf 106115288604825) (lf 136904298930389) (lf 3473729)) (node (lf 18144022437905) (lf 12953559217) (lf 127008828350631) (lf 3506553))) (node (node (node (lf 11476770955) (lf 12483584058) (lf 11476770955) (lf 11476770955)) (lf 129205167055019) (lf 1695823) (lf 133605898215603)) (node (node (lf 14161436819) (lf 128655746220096) (lf 14161436819) (lf 14161436819)) (lf 3825639475) (lf 7852433429) (lf 3449251)) (node (lf 32437673615379) (lf 103916399648939) (lf 120410617757850) (lf 3490127)) (node (lf 88521357631641) (lf 1630279) (lf 136904835915977) (lf 9664225296))) (node (node (node (lf 43432789794823) (lf 12483674170) (lf 43432789794823) (lf 43432789794823)) (lf 12684992653) (lf 62127843434569) (lf 134706483601589)) (node (node (lf 47830433718279) (lf 119860592590926) (lf 47830433718279) (lf 47830433718279)) (lf 16443220149) (lf 119311441748167) (lf 3440927)) (node (lf 120409073868939) (lf 68723839311901) (lf 16980222109) (lf 3473761)) (node (lf 352291) (lf 127008023044231) (lf 129207851638955) (lf 113259898847256)))) (node (node (node (node (lf 1543626759) (lf 126454307012636) (lf 1543626759) (lf 1543626759)) (lf 127005338443943) (lf 50033081294923) (lf 132507057627309)) (node (node (lf 7600842271574514024582) (lf 123157516910646) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 97318524526737) (lf 132505178546321) (lf 1024107)) (node (node (lf 6715326495144419672198) (lf 136354072559706) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023607) (lf 66526963769417) (lf 3424565)) (node (lf 1288046537603203086) (lf 1532087) (lf 827491) (lf 3375473))) (node (node (node (lf 9740205152083657170950) (lf 10604027934) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416524455) (lf 5436448843) (lf 1085497268139327664)) (node (node (lf 5570224147) (lf 128655343566906) (lf 5570224147) (lf 5570224147)) (lf 32439284441139) (lf 133604958691475) (lf 16980549821)) (node (node (lf 7969822190145161576584) (lf 136354877866086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7084382990303170461848) (lf 123709622395033) (lf 3178821)) (node (lf 53328528793617) (lf 106115557171361) (lf 127558852591782) (lf 3244411))) (node (node (node (lf 13624270987) (lf 13825761358) (lf 13624270987) (lf 13624270987)) (lf 8633859947400709554314) (lf 1504246261309063182) (lf 133605831098546)) (node (node (lf 10182981059645553156114) (lf 138551351017536) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3825639445) (lf 14295916693) (lf 3178761)) (node (lf 87421711769747) (lf 102816351084699) (lf 15101288605) (lf 3293523)) (node (lf 88521223381137) (lf 56630151012359) (lf 136905372803241) (lf 123154966773776))) (node (node (node (lf 113809185431691) (lf 14362722390) (lf 113809185431691) (lf 113809185431691)) (lf 11879702699) (lf 62128917192781) (lf 1135041812513849524)) (node (node (lf 30238650327047) (lf 133054732320846) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501828630) (lf 118761685926086) (lf 3178789)) (node (lf 33537051025429) (lf 139100906021045) (lf 1135026967093543068) (lf 3162467)) (node (lf 1400995) (lf 1646665) (lf 1062978719843958954) (lf 126454038577176)))) (node (node (node (node (lf 4764917767) (lf 138548935098396) (lf 4764917767) (lf 4764917767)) (lf 127005338427527) (lf 120410416455883) (lf 1974385)) (node (node (lf 97317584773263) (lf 131953610063926) (lf 97317584773263) (lf 97317584773263)) (lf 132504104607919) (lf 8855446076609772716176) (lf 942171)) (node (node (lf 84628054252200188107210772) (lf 131956428636256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023577) (lf 136903762043093) (lf 3506487)) (node (lf 10671579279) (lf 1499295) (lf 1892455) (lf 3506545))) (node (node (node (lf 110511187435657) (lf 133051511095326) (lf 110511187435657) (lf 110511187435657)) (lf 15637815465) (lf 1679563) (lf 1990771)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (lf 92487031319405306755432466) (lf 133605361344659) (lf 3187075)) (node (node (lf 17044376608779) (lf 138554169589866) (lf 17044376608779) (lf 17044376608779)) (lf 1531963) (lf 8265118743802991411352) (lf 3342661)) (node (lf 53328528777241) (lf 680003) (lf 62129454243913) (lf 3383707))) (node (node (node (lf 86321394720907) (lf 15033720928) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 114363102478534) (lf 68727597867093)) (node (node (lf 117108525703317) (lf 15033172035) (lf 117108525703317) (lf 117108525703317)) (lf 93091568025198314593337364) (lf 1761367) (lf 3293461)) (node (lf 120407060603027) (lf 35738222026797) (lf 14698520733) (lf 3473751)) (node (lf 123705863938193) (lf 127007486189767) (lf 1117020816129196200) (lf 138548129792016))) (node (node (node (lf 96217938927759) (lf 15436464230) (lf 96217938927759) (lf 96217938927759)) (lf 11745452199) (lf 114912858316945) (lf 1693419988130267192)) (node (node (lf 87421443301523) (lf 123159664394326) (lf 87421443301523) (lf 87421443301523)) (lf 101717107957927) (lf 118211594469526) (lf 3309861)) (node (lf 86322065875085) (lf 106115557138589) (lf 193520556769360) (lf 3359079)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 62129722712109) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18124a6c4b909ed 0xa4c438459b8b36 0x11524a8c7c7129f 0x7cc2d2495388e2) (w 0x101c1e6495583da 0x11941ff846092af 0x256e4a8862a92b3 0x1baa4aec7bf0efd)) (q (w 0x2586394895f8f7e 0x54c0c849638322 0x259e23f846092cb 0x1b5439949698106) (w 0x1cc24b5c3ad0e67 0x25b637983ad0da6 0x1cb44b7c7ad0f55 0x1e624b9c67f12e3))) (q (q (w 0x15024bac7ab0f5a 0x163c2d84977880e 0x25ee29583cc92f3 0x25f63d587ad0ed9) (w 0x6e42c2497f8b0a 0x260e2de867c9303 0x6544c2c95f0ed1 0x26263df87a8930f)) (q (w 0x1ea24c5c7bf0ed1 0x260c2d1898d92ba 0x1efc391498f8b7a 0x1cf43b386fe8e47) (w 0x1b443c1499183fe 0x26264c487189327 0x118a4cac2390bc1 0x10f44ab49978052)))) (q (q (q (w 0x1e5a4cdc4631333 0x12141e6499d8f7e 0x1b5437a499f88fe 0x1ce43d3878e8dab) (w 0x11924d0c3c50c0a 0xf3c23149a3879e 0x269e1e784e6934b 0x26a6412824f1051)) (q (w 0x22ba4d5c10909f9 0x64a4d6c6a30d4a 0x266c23249af82a6 0x256e2de895a9337) (w 0x26c60dc81b50fad 0x26ce0fc82cb0021 0xbd2387c7b30e1d 0xbb433c49b5862e))) (q (q (w 0xffc20384fc936f 0x18944ce877e9373 0xfcc23e83cc9377 0x3ac0ca49bd87fe) (w 0xb8416649bf8366 0x99c13486ba9383 0x23242aa88d69387 0x18ca4e3c8c7138b)) (q (w 0x199432a49c98c0e 0x273630385f09397 0x273e1d589610329 0x16224e8c3290415) (w 0x175434549d3890e 0xe541c9882493ab 0x27663b9877093af 0x27762c189db8e62))))) (q (q (q (q (w 0x1e743a649df8756 0x278624985888e9b 0x1c6a3a7c7730e9d 0x26142c146cf8d9e) (w 0x57c0b180108e37 0x22bc34c88be93c7 0x213c4f188ae93cb 0x217642e801093c7)) (q (w 0x278c0b2815d02c2 0x278e2b0892482bb 0x424f3c86b0021 0x217c008485390a6) (w 0x213e427801090bf 0x158c4f4c4810799 0x117a4f5c5890ace 0x154c4f449ed87d2))) (q (q (w 0x27be2b383cc93d3 0x27ae4f585370a62 0x27c62b385630799 0x25ea4e8c32f13a1) (w 0xc2c17c497b8a42 0x11ee23d83cc93e7 0x1a024fac7bf0e31 0x27d439449f792e2)) (q (w 0xbe4369871e93f3 0x1eb43ae49fb8de6 0x13ac4fec6ef0ebb 0x28063df875a93ff) (w 0x26743754a038f52 0x281636786ee8dd7 0x1d2a425c84b0021 0xc5c4834a078eba)))) (q (q (q (w 0xf32504c8c51126 0x142c4514a0b8aba 0x1da2506c8971126 0x1ef43dd4a0f9402) (w 0x232418b89228f77 0x1dc42c14a11912e 0x1b1c38846d38da6 0xf12363c6fd057e)) (q (w 0x21ac1054a138e6e 0x7fc366870090d7 0xf1416b89908d9b 0x1c06332868e85af) (w 0x21d24c8c9db0755 0x194a042c087010a 0x163c2f94a158cca 0x28663df8748942f))) (q (q (w 0x124c4f84a1b8ed2 0x287e332868a943b 0x1164510c74d0de1 0x28964c9875e9447) (w 0x209443a8a230329 0x117c02b8092944f 0x27fc0ca4a2988c6 0x22dc35389109457)) (q (w 0x28ac43b4911935a 0x1eb43a54a2b904a 0xd8c1b0881e945b 0x206c1b088ba945f) (w 0x20141b788889463 0x28d64b681949467 0x4251bc8470021 0x26f431d485790ae)))))) (q (q (q (q (q (w 0x148425984fa937b 0x8d411c863a8967 0x18d420485de9473 0x103431d4a3b8c72) (w 0x1b443cd4a3d880e 0x21dc2858886947f 0x120c2e584129483 0x99c13885f49487)) (q (w 0x2916222861c84e3 0x291e31289750d05 0xcee19e82070675 0x118c232843d0865) (w 0x29261f58462867b 0x292e10282090671 0x42526c2430825 0x1af2527c111021a))) (q (q (w 0xc37b8a518f66 0x16ec33f4a5383fe 0x295e28d868094ab 0xa52cc2890c71) (w 0xfd235ec6bf0d7a 0xc423146bf87fe 0x119435f846094b7 0x297626985788d7f)) (q (w 0x1ffe18a83170ffd 0x21b452fc31710e1 0x298e24183cc94c3 0x25fc52bc31914ad) (w 0x7ec2c94a658a36 0x299e21384648b27 0x29a602a80570bf1 0x17ca535c5bd0d05)))) (q (q (q (w 0x26743a44a6d8c0e 0x1e6c368872e933b 0x29be23c862a8da3 0x282a538c3171055) (w 0x27e417b4a0b8ab2 0x40427c4a738752 0xf745054a7592f6 0x29e6241846294ef)) (q (w 0x1d4a53dc5cb0c65 0x196434047538f66 0x1d0e3d9874294fb 0x28da4f4c55113d1) (w 0x153a048c08d0122 0xc6446a4a7f884e 0x2a0e1d088709503 0x13ec1ee851d0799))) (q (q (w 0x10041f94a8589fe 0x2a2627f84fb150f 0x2a2e29183dd09f9 0x1e02546c4b90a9d) (w 0xfa42324a8f8f5a 0x2a4e02984609523 0x202a54ac5530799 0xcc27f436586ca)) (q (w 0x13641e64a97805e 0x110c4dc84fb1533 0x2a761ee845e9537 0x177a54fc40109f5) (w 0x177e3198639047e 0x2a8628e85230799 0x13fa551c26b0715 0x14d41e64aa587d6))))) (q (q (q (q (w 0x22e0458870954f 0x19da554c4d30799 0x19de345869305da 0xcda555c5511529) (w 0x90c2ee4aad85c2 0x153a557c68b0d1e 0x120423d4ab1885a 0x12060b38a3688f7)) (q (w 0xbda559c48708bd 0x1e643154ab58d9e 0xc52887368f33 0xaec5294a51878a) (w 0xbbc33c42bb856e 0x134c27d46b78d6e 0x2ae624983cc956f 0x1f9255dc4430b11))) (q (q (w 0x160255ec86d062a 0xf2c2ba49919322 0x11e42c245738ae6 0x2afe3b9879e8aeb) (w 0x26aa560c4b909f5 0x137432849ab92f6 0x21e2562c4b51587 0x1a7434f88811562)) (q (w 0x2b1e213845e9563 0x1a2a564c50d0b01 0x1304565c5db0a52 0x1a3a566c4d3079a) (w 0x13fa567c68b0486 0x1b1c0ff4a9f953e 0x2b4616a86450d8f 0x1a9c4a084b91225)))) (q (q (q (w 0x112c0544ad38d42 0xd3435d4ad58886 0x2b5e4c28580869b 0x2b66546813b0322) (w 0x64256dc43f0a9d 0x16bc2c94add81da 0x105c20d8a508b5f 0x10241ff85b695bf)) (q (w 0x2b8e2c7865095c3 0x2b9617b8a050329 0xea2573c36f0751 0x196433e49f793ee) (w 0x286c2bf4ae98b76 0x2bb62e4863a95d7 0x2bbe2758a0f0b09 0x2bc625484a314a1))) (q (q (w 0x14c629b85310799 0x1a0c14485bb0c75 0x2a9a579c31f075a 0x123455c4aa78a5e) (w 0x2bd64c285849573 0x5040c84af78326 0x146c4bf868295f3 0xfa427f497f8b7a)) (q (w 0x16e02d8a9295f7 0x1dc2549c60d0be1 0x12e443c4abf957e 0x2bf634a8699110a) (w 0x115257fc2b50ca9 0x2c0e2c28b019436 0x1a0417b865915fd 0x281650282f695ff))))))) (q (q (q (q (q (q (w 0x181c4444b058322 0x2c26305820a960f 0x1a3c5678aaf05c2 0x2c1e58388829617) (w 0x2c360c8854509d1 0x1cd43df86f50eb6 0x1bd607d87750ed2 0x2c3e27489fd0329)) (q (w 0x1892588caf50321 0x27fc0c84b1388e2 0x2c1a58ac0fb13ff 0x1e142d186990b7a) (w 0x2c5e2e685b2960f 0x168a58cc1ad1009 0x1f9258dc77b0b1a 0x1a9c4374b1d8366))) (q (q (w 0x2c8637a8580963f 0x1892591c0a90f8d 0x1a644444b25957e 0xf12594c66b164f) (w 0x2c640c8473f8e7e 0x2c5a595c13b02ca 0x86e105861d0436 0x1f9258bc397163d)) (q (w 0xb1c58f4b2d8216 0x2aba598c655165f 0x2c261618acf1612 0x2c24599c9c10d1d) (w 0x147c32a84fb018e 0x26343414b098cce 0x21fc44185bd0b46 0x2cd64c58718931b)))) (q (q (q (w 0x21c259bc2f70b02 0x181c5934b3993ae 0xf3c59ec98d1677 0x119259fc31909fe) (w 0x13cc0088117010e 0x14843f28b3f018e 0x195443688470a02 0x13ce59486510b16)) (q (w 0x21c453081b9166d 0x2c7c1c78b3f90da 0x2cf25a0c2b5104a 0x2d0408387e50632) (w 0x38c27b83cf10da 0x19c0ca4b4189f6 0x1894233857d08c2 0x1dfc37987bf0f2e))) (q (q (w 0x16f458385a30ee6 0x15f643f85fb1106 0x11843b484670b05 0x2b9438c80670f7e) (w 0x21c453081b905ee 0xabc02146f390da 0x15cc0ec81390772 0xb3410382e505c6)) (q (w 0x182c37989d1071e 0x41c412857d0c0e 0x31c5a0851b0fca 0x13dc27d83cf01c6) (w 0x19442c5857b09e6 0x221c5948655056a 0x21e458b88471612 0x22240f289ea8087))))) (q (q (q (q (w 0x1c7417b869914c2 0x16f42d187830f3a 0x76643f886d1106 0x7940338a6115c9) (w 0x121c2c48461034a 0x21b4412811703b2 0x26ec2d141d981c6 0x220c279c5bd05cb)) (q (w 0x21c2308467090e 0x31c1e7801103b2 0x21ec5508a8509ee 0x19542c582b50086) (w 0x2c244438b290ca2 0xf2c2fd8847162e 0x2c82021c87910fe 0x2c7a0ecc8250366))) (q (q (w 0x1f940ec85738736 0x1a2a2bec5010a66 0x15f455786f38c5a 0x15f6436866710ee) (w 0x1c662978ab3155d 0x127c31682fd0d19 0x15f4164801100ee 0x199c32a871910f6)) (q (w 0x117c23283cb108e 0x1c7417b457d87ea 0x1e6c07d830b0f3a 0x27431288250262) (w 0x127c2de80810142 0x276233887f1106 0x286438836310dd 0x1c6641289d70736)))) (q (q (q (w 0x15ec2fd8b3b0139 0x21408d409d856a 0x21642380c70022 0x16124ddc9b3163d) (w 0x1dc3e381b70dea 0x1bd623388251376 0x10412283950675 0x18b4318809d0416)) (q (w 0x127c06082c50c16 0x1bd404380810022 0x211c4368227010a 0x15ec4438877089e) (w 0xf2c32a8b2f1482 0xfd422f84651652 0xe3c43740418afa 0xbdc0a98a61010b))) (q (q (w 0x19c41280fb032e 0xad443b857310da 0x1c745948655165e 0x18943cd879d0de2) (w 0x21ec55988830b7a 0x119c2be88870082 0x10c1fa846508be 0x10643c887f0bf6)) (q (w 0x10e2de8471148d 0x10c04ecb3b1105 0x1f942fd886d0632 0x21ec32a8887165e) (w 0x2a8426d85210a3e 0x21fc1e584f70a02 0x1f942998aae844f 0x2aba0ecc1d90afb)))))) (q (q (q (q (q (w 0x7660ec86f58a02 0x1e6e07881cb15dd 0x220c23883d30afa 0x1bd443f866710da) (w 0x7640c689d710e2 0x2cbc59d886d0cce 0x21ec2978b0a8afb 0x211c33386550afa)) (q (w 0x16f423882e48a5f 0x1bd63b987608afb 0x1d8607d84eb160e 0xf4c4ddc57d0139) (w 0x162c4dd49d18bf6 0x17ec1e98b290ca2 0x27ae12989b29377 0x26ee44389bb10ed))) (q (q (w 0x1d844eb8a611679 0x21b459486510b16 0x1d8643f887507a6 0x1d845988b2910f1) (w 0x89c43b852f110e 0x21e4020887507e6 0x291e0f185888ec3 0x189423384750f8e)) (q (w 0x168c3bf87bf0f2e 0x162c04e85010b7a 0x14443f28b290ca2 0x221c1e985fb0ec2) (w 0x21dc29789bb10f6 0x10443a83f3044e 0x21ba020c87f10f2 0x440b7809d8d36)))) (q (q (q (w 0x222432a88470196 0x1042a7855909ba 0x31c21580108083 0x89e27b84fb07e6) (w 0x21e2297c39b1049 0x26ee44487618d32 0x10602085e91585 0x16f44c189750c49)) (q (w 0x2b9a4bac87f1106 0x1c82542c7750e66 0xc427d47218e6a 0x119c22f4b0789ee) (w 0x1184016845e9613 0xfac01484649617 0xe440504b17954a 0x45427f40a1872e))) (q (q (w 0x15f418c83cf10da 0x21ec3f288870086 0x2a84290851f10ea 0xf2c5838b170a02) (w 0x21c43cd87e48087 0x76455783950a66 0x13cc44341d98c0e 0x1f423283cf03b2)) (q (w 0x17ec5858467093e 0x181c441887f0796 0x76444344f390f6 0x21d41e989d108e2) (w 0x220c43f886d09e6 0x1954597887b0c0e 0x19442c5804310ee 0x10430388830cd6))))) (q (q (q (q (w 0x2c7a0ecc5fb10fe 0x2abc52044f38696 0x27c443d81d90a02 0x19ac328858b0086) (w 0x17ec02086071106 0x21e43b0888910fe 0x17a459486508083 0x272020c8790082)) (q (w 0x2092021c88906a6 0x10c32a41d981f6 0x1042a7855909ba 0x220c23889748087) (w 0x10c2f48ac486a7 0x2afc2bf40418082 0x1c8417d40438c4a 0x1042c78ac292eb))) (q (q (w 0x2c1c1f984f68083 0x1f1c040882493a3 0x117c58583f49643 0x26164c281929653) (w 0x19fa597c39110e1 0x11241e64b3194c2 0x642020c0411677 0x78c3f24b3d81f6)) (q (w 0x1ddc3d987369683 0x11245544737878a 0x16f42d140418082 0x1db43ae84e89687) (w 0x2d1e17e868e968b 0x17442d982370d25 0x2d2e17e86529693 0x2d362e882190b65)))) (q (q (q (w 0xfc239cc7390789 0x16c45a7c5b30066 0x2d4e1f685b896a3 0x26562d889950b71) (w 0x1f925aac5c90d15 0x21b4530831903ca 0x17d41298b1e96af 0x2c7658e882496b3)) (q (w 0x211c0088a4f0202 0x6dc0e68b38949f 0x17d25aec7c716b7 0x13cc32a4b5f882a) (w 0x1a6444486650d76 0x2b9c4384b618082 0x17d41aa809c96c7 0x2b6c2118a0b1112))) (q (q (w 0xf340208b6110f2 0x2d9601c80a696c3 0x21ba5b3c4211651 0x154c43c4b698736) (w 0x2c6a5b6c69916d7 0x2bc436485bf0ece 0x106c25480170006 0x254c22c84e709d6)) (q (w 0x1efc3c287490eb6 0x15fc3b887690ee6 0x27220dc47107a6 0x162c2d145bf872e) (w 0x283e507857e95e3 0x82433c4b1b89d6 0x5b406582550caa 0x21e456d80590022)))))))) (q (q (q (q (q (q (q (w 0x108458b85f50d32 0x1aac1e68041108e 0x1cf639e83c496df 0x1bfc2d1876707a2) (w 0x8b432881ff0b16 0x18ac32c865f0cc2 0x1e143cf89830d06 0x180c3b887730f5e)) (q (w 0x11c42de80430afe 0x21d44e8850107a3 0x2114439887b16de 0xf3421a887f10fa) (w 0x19865b088871106 0x19e25b7c31f0fc9 0x2dc6328865705ce 0x19861e68b6d0cc1))) (q (q (w 0x21ec43a8a4107a1 0x108c22185531652 0x21cc330869910f2 0x10d443f887d108a) (w 0x2d844438883079a 0x19641c78b3087a3 0x2c7c4f58655072e 0x19863bf87bf0f52)) (q (w 0x11fc02a81070125 0x13fc22f84650a82 0x19842d183cf09ee 0x2c5c2fa85f10b16) (w 0x221c1e680410842 0x2cc63b4857e8cc3 0x2db6238877f0f7e 0x1eb43ccc2630f31)))) (q (q (q (w 0xd4c3c687ab0c0a 0x1ddc32c87b30cfa 0x21cc2c5858d0ca2 0x178c31f887d108a) (w 0x220c238887f0b7a 0x16f45b685a286a7 0x2d62302c88310fe 0x4240808011084a)) (q (w 0xd4c30283cf09fe 0x21d44e885010a82 0x104423887b0cc2 0x221c2de83cd086a) (w 0xf4443f888316c2 0xc7c0de83a88a83 0x22244f885408cc3 0x110c594454187a2))) (q (q (w 0xd4c30247ab8842 0x29043d5887507a6 0x21dc443843510fe 0xd4c4f8887a86a7) (w 0x222450588790a82 0xd4e5b083cd07a2 0x145c28982631341 0x1e5c59886250c56)) (q (w 0xf462de887d10e6 0x15fc2a0c97d0cf9 0xea2302c6bb0cb2 0x6b42c047ab94c2) (w 0x2cc624886389343 0x2d660d981cb1671 0x2c860dc81cd1641 0x146c27d81010fc9))))) (q (q (q (q (w 0x175c1054b618a02 0x110c17182710c66 0x199432a86bb087e 0x2dce22185de96db) (w 0x211c34c888916da 0x2db61a983cd0082 0x115c5baca1b0b05 0x128c56f4b7780d6)) (q (w 0x139c2e1801d0952 0x1d6c2d185a908aa 0x1dcc3df87850e92 0x15fc58d87710ed2) (w 0x99431c401d87a6 0xd5402c844304aa 0x108c2fa884715b6 0xf341a98b6d10f2))) (q (q (w 0xe5c43643538082 0x1f1a254c86f0947 0x6e40db8871055e 0x13ce27986ba8b87) (w 0x19540208b270cce 0x153a3a4c3530cce 0x44599875b82de 0x1a3c0638305044e)) (q (w 0x89e28f84fb160e 0x32c26c8b471665 0xc162fa854f06a2 0x1a6c07d852f10dd) (w 0x1e0c3ce871d05ee 0xc2c17e85a310da 0x1364345868f0b76 0x109c43a83d3056a)))) (q (q (q (w 0x211c1138877060a 0xd5c04e422790fe 0x222204ec5f50a9e 0x1d2443c8559044e) (w 0x19442c586550082 0x254a113c3530cce 0xe14438430595d6 0x1c7607d82f686af)) (q (w 0xd4a3a4c4dd06a5 0x13cc444477189b2 0x1d2432a80410d32 0xb94356898e89e7) (w 0x21fc44185bd08e2 0x119c57584548ee7 0x27420a87730bbe 0x21dc43f888707a6))) (q (q (w 0x2762a8887b1482 0x9541cf82090599 0xd4402c80cb02e2 0x109c2ad85f50a9e) (w 0x2742ac88888ee7 0x21e43b9887513a2 0x104423877109e6 0x162c32a822706a6)) (q (w 0x160204ec7490ca2 0x1742174227950a 0x220a1a9c5f30be2 0x2cb2279c87f1686) (w 0x1d264388a61063e 0x13cc4a98a2d0f01 0x262c3bf47719106 0x1dfe07d886c8ee7)))))) (q (q (q (q (q (w 0xc123c0c5bb0c69 0x109c43a83d308e2 0x254a182c54f082a 0x2b14217478387a6) (w 0x13da3cec3cb00ba 0x109c3b047bf87d2 0x19ac444879d108f 0x163c2f88651142e)) (q (w 0xf323cec09d0082 0x163c2f8879d087e 0x18ca04ec041013a 0x1ac0c9479d8b92) (w 0x1ac51181929317 0x28b64f889ba9447 0x88a2c8c1fb0b21 0x7ec2ca422383ea))) (q (q (w 0x9560fb82548b2b 0x95a12cc1f704b1 0x7d4112425783ee 0xb360fc82cc844b) (w 0x2424e0c1f91381 0x137435b4091810e 0x7be0f782468d6f 0x198a123c5990b8d)) (q (w 0xef420e45c78b3a 0xafe0f882be883b 0x12b2109c1ed0425 0x7b410a44ad877e) (w 0xf6e1dd83da842b 0x12ca0f9c1f30b19 0xf7c52144b38202 0x16762ce8ad08b1b)))) (q (q (q (w 0x86a331c50d0f35 0x142c00e421b8012 0x1b263648002803b 0xa365c6cb0005) (w 0x1b0c00146c18d82 0xe36280028d87 0x7fa362c6f703fd 0x1bec0ff46f78df2)) (q (w 0x1bee37e81fe8df3 0xb7a0ffc6ff03fd 0x1cec1e242df8e2e 0x1bf63db86a8878b) (w 0x1b9a354c7b90d51 0x1eb437046e78f7a 0xb7e3d682de8dc3 0x1b8a36ec7350db9))) (q (q (w 0x1cd437446e38e6a 0x1bfe3d987768dd3 0x1b02381c7b30e05 0x1ed437b46c18f6a) (w 0x1c5e3d387788def 0x1b0a383c7a70e0d 0x1e9c37c46c38f4e 0x1cd63d387388df3)) (q (w 0x1bea001c7950005 0x1e541e246fb8f2a 0x1b6e3b386da878b 0x1d5a36fc7670dbd) (w 0x1d9c36447398ece 0x1cee3b3873c8d93 0x1c2a36cc7270db1 0x1c9c38a470b8e4e))))) (q (q (q (q (w 0x1b2e39386ca8e2b 0x420fac1f50021 0x7ec00842038406 0x7de0fb801083f7) (w 0x420fcc1f90021 0x215400842018402 0x1cf641180108e4f 0x423abc8650021)) (q (w 0x24105401190c2 0x36006820a8013 0x7ca007c00f0415 0x16720f9c5970782) (w 0x28942d1420b83e2 0xf3425a8a2c8b3b 0x10fc2f84767813a 0x143c282873a8eef))) (q (q (w 0x118402a8a368ef3 0x1d9c2a98a2c8f2b 0xc0618089c08ecf 0x21e23cdc5910ca1) (w 0x1eb644087a78d46 0x1ece006800903f1 0x1d9c3dac6a31101 0x1ee61b083a88f6f)) (q (w 0x194a3dec09108c5 0x18e2411c4c1019e 0xc7c1d648558892 0x219630985de90c3) (w 0x21b2516c39f1049 0x3b40788825073e 0x28ae0358a2a9487 0x13a2542c6c90e25)))) (q (q (q (w 0x2ca2501c6811406 0x1a944374ad1883e 0x2bae511882495bf 0x2b0a596c1431679) (w 0x135432b4ac389a6 0x28840c944d58ca6 0x21b25a3c45b1667 0x64c4124b6d8722)) (q (w 0x2dee02b843296f3 0x1eb25bec46308be 0x9b430d47ad8aa2 0xf3230dc6330c76) (w 0xeaa3b3c7670f5a 0x26523d6c9511466 0x12c43df4b7f879e 0x2e0e365877c9703))) (q (q (w 0x1a0a4d3c4a1134d 0xa242dd83ad12e2 0x28da4b8c6390c66 0x2e16006800f0012) (w 0x2e1e15a84a10ca9 0x16ec5c4c20d0b6d 0x2cce59984569717 0x1dfa574cae90c65)) (q (w 0x29823bfc9d70722 0x2e3e1d68b8d872e 0x28da5c8c6971101 0x28da08ac10f022a) (w 0xe5c4374b9387de 0x1d9c3db8b6a972b 0x1ede1e784548ecf 0x15445b5c69f10f1))))))) (q (q (q (q (q (q (w 0xf345cbc767110a 0x280e0788a029733 0x21e45cdc69f1109 0xcac1988b84973b) (w 0x141fa8462973f 0x2ca421983f580ae 0x2e8e4b083a89743 0x2676312899d08a9)) (q (w 0x13da5d2c1911049 0x9a430e47b78f6e 0x13f25d4c5f9174f 0x3c42744bab81c6) (w 0x2ebe2fd8624975b 0x2c3a501c3191405 0x2c3e28880ed035e 0x91a5d8c60706a5))) (q (q (w 0x28da3c4c6f70f12 0x19c4d24bb380ae 0x1a7444049a589d6 0x2c1c0628a36976b) (w 0x191c3404bb789f6 0x1ac587464785ee 0x7940ea87e5104a 0x12a607d84a8961f)) (q (w 0x28da5dcc6951109 0x120253aca750212 0x1a54444448182d2 0xeb4368862a9777) (w 0x2efe1e985a2977b 0x21c44a888610fc9 0x77c0d281e103b6 0x218601684fe83c3)))) (q (q (q (w 0x20925e0c5bb0c65 0x26425e1c39b032e 0xe044388bc5838a 0x1734144826b170a) (w 0xd6c3198639100a 0x184c35d84430ade 0x2dce2c78b72978f 0x163c1298b931329)) (q (w 0x27425e8041142e 0x1043bb83529727 0x8ce11982469793 0xabc2dd8a610d05) (w 0x15b42b783cc848f 0x2f360a188051797 0x1f925e7cb590b01 0x72c1d44bd18396))) (q (q (w 0x18ac116867e97a7 0x32426145c58b8a 0x16c25eac4fd09ee 0x2f661f18bd78b96) (w 0x16c25edc10b0445 0xf8c27e4bdd87c6 0x2f662c78bd897bf 0x2f8620183ff0c65)) (q (w 0x2f8e31c84090c69 0x18ea5f2c2890759 0x163c5b84be7855e 0x13ac00b845a97d3) (w 0x1d241d643d587aa 0x17c25f5c4ff10e2 0x2dfc4a94bed8b1e 0x17c41a98415078e))))) (q (q (q (q (w 0x171a5bfc44f0b1e 0x19425f7c68305b2 0x19f25f8c66b0962 0x19b43294bef97de) (w 0x1b2a5fac2c117e7 0x116422a804d002e 0x2fa44d3897897ef 0xf1c1e485cb0c36)) (q (w 0x13ac05b84ac934f 0x71459c4bf989ce 0x2fdc3ac4b39835a 0x139c27580b7095a) (w 0x1042e5897897f7 0x2741fb83c497fb 0x139c5fc84a10eaa 0x2fe6442887310fa))) (q (q (w 0x2ffe1e684b50139 0x1a02600c3e7146d 0x21c2119c67d0466 0xf3c4bc4b6d96da) (w 0x30160af8a369807 0x301e30484230be1 0x116422a804d0839 0x4440848b1c9813)) (q (w 0x41c5d24a4f949e 0x2ce44024b1d81c6 0x108c5ff4ba58ac2 0x2ff42e58bed1817) (w 0x29c3e34c0d92f2 0x11cc0d2804f00aa 0xf9c2bf8581146e 0x1043b6840507fe)))) (q (q (q (w 0x139c5f685f90eba 0x163c25084bf0a92 0x28b4530404f879e 0x2a340b18578945b) (w 0x27242e58a0a981f 0x304e35986329823 0x30561d489db0b01 0x305e5f483c90139)) (q (w 0x172c54f83090b6d 0x103427b4c1987c6 0x306e04e83e312f2 0x10b41e383c9181d) (w 0x2f6a607c4b9013a 0x26ac27e85b7046a 0x15741f185cb17c6 0x13e25edc6071416))) (q (q (w 0x282c5f08a7594ea 0x17c4211842d0a92 0x2f6e3038bdb0b26 0x13dc60ec3e31415) (w 0x30860b18a8c983f 0x280417b864909d1 0x16143ba87690e42 0x3ec0dc897108ce)) (q (w 0x21c4530886d104a 0x181c1c783970736 0x1a8443786951112 0x2ac2611c69d1102) (w 0x2ac6350886f02de 0x26d2612c6a11729 0x1a0c32285bb1712 0x2e264368a610d02)))))) (q (q (q (q (q (w 0x1c841c78871184a 0x15fc3b6896f0eea 0x11c4350886f184b 0x3002613cc231106) (w 0x10542a78a0b02da 0x2ac461383cf12a6 0x22242bf87691432 0x11c4350886f0d2a)) (q (w 0x2092600cc231106 0x26064ec839b1302 0x2e244384c278f5e 0x21bc1c78887072e) (w 0x139a5c4c8850d42 0x2e241e78a0f941e 0x128461389810e3e 0x308c44184711802))) (q (q (w 0x21c444388771482 0x2214350886f071e 0x139c32189829303 0x1da43b68a0112de) (w 0x308c44184710afe 0x221c4c0887f07a6 0x190e4428a4110ee 0x220a4c0cbf70e8d)) (q (w 0x2e2623384711822 0x10413483c70c39 0x30062c78bed0bf2 0x25e2608c3e70b71) (w 0x8846084c278b76 0x30462c782c9146e 0x139c31283cf184d 0x1da43b78a01147e)))) (q (q (q (w 0x2fb45fe8c009853 0x21dc60b8549009e 0x100c2d94bfd9482 0x8141114c2b8b72) (w 0xd441668255000e 0x2fb450b842d1822 0x195c32882e70d66 0x30462c78a0b1856)) (q (w 0x16ec44184710085 0x2fb44bc8c0d0bf6 0x2ff46088549009e 0x13e3218a4110ee) (w 0x6b45fecad71679 0x30b609d816b104a 0xc4410a82bf05f5 0x132411986810b8a))) (q (q (w 0x1e2c3888709095a 0x1b2c00186c90eb2 0xf54275813d08a6 0x25bc0c8819509d2) (w 0x1c8450c8a01147e 0x1da43b7876d0daa 0x6b407d85810eea 0x10c4022839b104a)) (q (w 0x21b4616854f082a 0x113c4228873072e 0x150c5208877110e 0x21bc321859f0c7e) (w 0x282c1fb855d0d4a 0x1a5c4448561100a 0x1602001c04f1102 0x71407d8233968a))))) (q (q (q (q (w 0xe3c1cd8871104a 0xc250839710da 0x22244378561100a 0x13c44086970d4a) (w 0x168a001ca4110ee 0x2dc42c585e91782 0x1a5c440809d0792 0xd844c8404f9112)) (q (w 0xa244128871035a 0x181c5f1839f0722 0x139c26489828623 0x2864500896f17f6) (w 0x11c42bf87690eda 0x16fc44443d587a6 0x1a9418888808863 0x282c2b08805172a))) (q (q (w 0x119c58143118862 0x298441281b912e2 0x114e1c7839b10e2 0xf244438b710bd2) (w 0xc441e98415013a 0xc43f83d51106 0x21dc52085430c7e 0x153c4398845110e)) (q (w 0xf1c1e4857902ca 0x190c34b8881013a 0x222434d886f0af6 0x3ec15a8b3e8993) (w 0x17161b08bc48b7f 0x2e1433683810d75 0x171443882a50556 0x22043038be30512)))) (q (q (q (w 0x181c22947098d4a 0x21141ea888307a6 0x2092229c86f10e6 0xe3c1cd86570b7e) (w 0x1054229859110da 0x1c244378c2d0a9e 0x13245058561100a 0xf54441831110da)) (q (w 0x190c31f800310fe 0x221c43b8a410a86 0x2092188c873108a 0x5940b588051342) (w 0x20940dc858087ab 0x1db41c7839b10e2 0x222434d886f0eba 0x1d743b68581174a))) (q (q (w 0xf4c18884a109ce 0x290443b800310fe 0x119c0dc89708007 0x21c4530801d104a) (w 0x163c1c7887f0736 0x181c1cb83530b16 0x113c422887310fa 0x1acc328401d90f2)) (q (w 0x1e0a188c58f16fe 0xc4443f841b082e 0x11c42bf87691432 0x2741e3801d1106) (w 0x221c422887310fa 0x1a9c4378a4110ee 0x1a64444869f110a 0xc43c86a31102))))))))) (q (q (q (q (q (q (q (q (w 0x2fb421f8352803b 0x1ea412343118b1e 0x28044e486390f8e 0x283c273846708e6) (w 0xe5c188887f07a6 0x1a9c437844f0c0e 0x1a64444869f110a 0x91e43c86a31102)) (q (w 0x21fc18885fb1851 0x11c42bf8a0f07a6 0x7425082471106 0x290443b8887089e) (w 0x1a8c440869f110a 0x84a001c00310f2 0xfbc27e401d8e06 0x106e5f084f6848f))) (q (q (w 0x222438486070a02 0x221435288810d36 0xf0c5f744538d42 0x1b343c987a50b36) (w 0x1a0c131822d05b2 0x28fc4b7862b1306 0x15fc021876f0eda 0x1c6c0c844c98b7a)) (q (w 0x20940a081ad0b7f 0x13ec3f280e3020e 0x11c426485010a36 0x21fc40284531106) (w 0x12e46088a0b0ac2 0x1a9444288891102 0x211443e86a10d36 0x1d2459c897088a7)))) (q (q (q (w 0x103415784f910e2 0x119c23989c90f8e 0x190e3038be117c6 0x2722384c38f17d5) (w 0x1c22388c407081a 0x15fc3ba87331672 0x2f8c1448be10c86 0x222434e88810c0e)) (q (w 0x3092321c8850d2a 0x15242f885931712 0x221c229886f0c86 0x181c5f08561100a) (w 0x220434a88891416 0x146c00188850d3a 0x221c3888bdb0fca 0x282c34e88810006))) (q (q (w 0x190e44286951112 0x1c0c1b98a5f0425 0x8b41eb86c50c0a 0x13cc2d282630bf6) (w 0x197431586250d06 0x21fc4c185bd0c82 0x2224422887d184a 0x181644184710d2a)) (q (w 0x13cc43f86411305 0x25bc30283cf07c6 0x1dbc3b6895d147e 0x11c4302c57f0ed2) (w 0x2d8451b46419106 0x146c3f28a7507ca 0x190655886410a02 0x220c23886051109))))) (q (q (q (q (w 0x1c0e15a82f68c0b 0x1ae43ba83590e42 0x21b40e285f50b06 0x42c3a4887104a6) (w 0x13f41c78a3701c6 0xe3c43847099356 0x17da3c9c1c50f17 0x164c12985bd175e)) (q (w 0xf941f18a3710fe 0x160c3b78a3f0e12 0x140428d87e50f26 0x12ec2a4854b0c0a) (w 0x190c44184710c82 0x282c2ae8561100a 0x1a5434e88891102 0xc229886f110a))) (q (q (w 0x10343194605910e 0x17a45f084f7080e 0x2dc42bc8165151a 0x220404e83c70792) (w 0x12e42bd88890d2e 0x181c388841a8c83 0x21b418c82f68837 0x1c2615a82c70c87)) (q (w 0x1c843848c130ca9 0x1f945ac85810eea 0x14ac203840d01c6 0x2f823c9c4f709fe) (w 0xf8c2c886510d66 0x1e4a4d0c4b90836 0x282c4d084f70a02 0x190625c88870c82)))) (q (q (q (w 0x293c3f2831912fd 0xf3c27b84ff0a56 0x59454684150ee2 0x21fc5b885790b16) (w 0x306c60783c70792 0x1a5c4368881013a 0x15ec44388890862 0x10c644184710972)) (q (w 0x195432c8a650945 0x1dd40df87210e12 0x14ac071857f0fca 0x11c427b84ff0a02) (w 0x179c2f287708e13 0x211443e84c90086 0x220c43f85bd08e2 0x26742f288808bcf))) (q (q (w 0x2a3420a842d0ee2 0x179c5b08a3702de 0xf941f1887f0b7a 0x15844028709079e) (w 0x11c421886ab1416 0x18fc25c86411106 0x221c229886f0c0a 0x105c39b44318006)) (q (w 0x16f42be899d03e6 0x25cc1d4445388e2 0x166c54787988afb 0xb0c329460589e6) (w 0x183c5c2866d0c83 0xf8c4bc83530ba6 0x160a2e9c3c70b1e 0x27641c788710372)))))) (q (q (q (q (q (w 0x2dcc1e647098f3e 0x181c04e8bc90962 0x1e4e32586ba8ee3 0x106c2b8835306fa) (w 0x181c3b883c70792 0x6b44af8b1c8ee3 0x41c41283d10286 0x146c40284fd0fca)) (q (w 0x132421a856f0a02 0x2e4c258887f079a 0x221c422887d013a 0x220c44288811112) (w 0xd4c3848bae87a3 0x94c0b083590c9e 0x41c4d58825146e 0x13dc27e87e5097a))) (q (q (w 0x16f426485010a36 0x174c2b8887f06fa 0x21f41e883c70792 0x220c43c8887108a) (w 0x221444488810ee2 0x7cc30243d18af6 0x114c39d877b0f22 0x16f428b8513086a)) (q (w 0x12c443f85e7079a 0x21cc43e809d1726 0x1a9c4378699110e 0x1a7c44286a31102) (w 0xd4a302c88308e2 0x5841ac86bb0c9a 0x2d820b0c37d04a6 0x17ec0b08a37097a)))) (q (q (q (w 0x21fc2f3851308a6 0xfdc2e983e50ae2 0xf3c30283c70792 0x1dc4441847107a2) (w 0x221c227887310fa 0x2224353886f0af6 0x221435188810d32 0xc21888790d3e)) (q (w 0x4240808a368007 0xf463c9835282c3 0x10c6217800b0981 0x114e18c831f16d9) (w 0x30ac1f38a390445 0x21c22f3c58f181a 0x28cc33046058f5a 0x19863c5864f900a))) (q (q (w 0x201443881c10c09 0x1c261c786058f8e 0x21c4302864f1681 0x1e4e4bc887e8ee3) (w 0x19820f0c1e10ee1 0x3c427587630e66 0x155c28085370fca 0x21b43b384930b12)) (q (w 0x1d642564661872e 0x13b403786cb0a0a 0x65409f813d09d6 0x28042978b3d01f6) (w 0x2014573872912be 0x21b442288730aae 0xe5c4438b57034a 0x1dc6001887b10f2))))) (q (q (q (q (w 0x1f1c07d85111455 0x7940f388250fca 0x6943b8887103aa 0x179c43f83d30cc2) (w 0x221c249839710da 0x21bc34b888110ee 0x1d9c34c88790d36 0x21ec4448695110a)) (q (w 0x15245f445e78006 0x1ccc32746619802 0x14dc34187e50f62 0x1b444ad464f8a02) (w 0x1dc623384950c0a 0x162429b8b6f0c9d 0x198443f85bd0ee2 0x1d9c1e488870aae))) (q (q (w 0x1a6443c88711106 0x1a5444286971102 0x179c001887b1112 0x222434d886f071e) (w 0x11ac30086248c9f 0x2fe432f89828ee3 0x7cc3bd87710ef2 0x21fc1e985bd09e6)) (q (w 0x25744b78a3f0cc2 0x1ca4396872f1402 0x221c439887d03c2 0x220434c887910ee) (w 0x22143b383c90d2e 0xc43d88890d2a 0x198632785e71106 0x12841e98c1710fd)))) (q (q (q (w 0x1ac23a8b0f144e 0x20943f287c701da 0x19840ea81e503ce 0x179c441864f034a) (w 0x1a5434b88851102 0x21ec443844f10ee 0x2f520eac8890006 0x22222f3c3c907fe)) (q (w 0x2bf427b464f9772 0x16243b3852307fe 0x193c3b385231112 0x1986001887b03aa) (w 0x21bc3bcc16f176d 0x2574027869b151a 0x1d24573887f0e52 0x13ec40283cf07c6))) (q (q (w 0x221c25c855709ee 0x1d9c29188711112 0x161c0d281d50c9e 0x13e001887b0cc2) (w 0x1d261e385cb0c35 0x13e444804f0ec1 0x162c1e783e309e5 0x221c25c8b7109ee)) (q (w 0x1ca44ae87610792 0x1984027888303c2 0x221c32787670a46 0xc43d81d51112) (w 0x13c34d8084809f 0x1c444f0404f9112 0x13c2aa8b6a810b 0x756442800310f6))))))) (q (q (q (q (q (q (w 0x155443c80850f69 0xc43d81d50ece 0x1ccc5c741e1809e 0x256c4a881c10f42) (w 0x21fc1c787c710e2 0x102424a83ff12f2 0x1d9c2b5880508ce 0x3bc10946619106)) (q (w 0x169c385829101e2 0x25743be83ad09d6 0x1ea40f987331402 0xc7c341898d0f62) (w 0x220c43f85bd037a 0x25e443f83d30f16 0x100420688770fca 0x162428085230a6e))) (q (q (w 0x1a8c43788810cc2 0x201431f88870d4e 0x1d9c2aa88790ad6 0x13c001887b03aa) (w 0xb2c26040ef83c2 0x163c35986510ca6 0xdec5c241e18622 0x21fc613862a8cc3)) (q (w 0x1bc41e783d3147e 0x50c23a898b1446 0x78c4a888050f8e 0xc43d81e503b6) (w 0x1c2e07781a503aa 0x21e23ccc60712e1 0x21ec02785550ae6 0x2d5c1d645738006)))) (q (q (q (w 0x18e41cb87290512 0x220c4c5860712be 0x78c38588710f8e 0x161c0d2888703ca) (w 0x21bc351888101de 0x15cc41281430d4e 0x155443c856b100a 0x1c2e027800310f6)) (q (w 0x13ac1e981e110fd 0x3b456e86ef0eba 0x137c38587e50a22 0x1d9c1e48887089e) (w 0x220407781a503aa 0x50c353886f0d46 0x15ac4028573104a 0xc43d855510f2))) (q (q (w 0xdec15841e1809e 0x106c2ec83d10c72 0x1c2e1e386071392 0x1c2c441847512b5) (w 0x1f1c4c586f1147e 0x21fc0d281e503c6 0x1c2e22787670ba6 0x17641e883770cc1)) (q (w 0xf1c30389c90836 0x97c36687a48f5b 0x83c16884cb0b8e 0x19fc34183a9075a) (w 0x25bc39482f905ee 0x644377895f0d9e 0x294a4b9c31f01d6 0xa4407280e900da))))) (q (q (q (q (w 0x6440c9825f06ce 0x1ccc36a83a9075a 0x1e44131859a81d3 0x114439d862b0c4a) (w 0x162c2a384f3082e 0x132c32a86530942 0x1ec433f86830cb2 0x3a43b287870f42)) (q (w 0xc7c4b9886d058e 0x1aac422887310fa 0x1f940d283f70c7e 0x15ac40281430e16) (w 0x220c2de8573104a 0x21fc07785870f5a 0x22040f088770ba6 0x1a9c43787670d46))) (q (q (w 0xc43d855510f2 0x221c227804f03aa 0x21e4353886f0f16 0xc43d804f0aaa) (w 0x157c2ad83cc8007 0x13c2e78676809f 0x714074c8050ab6 0x2e9a077c9d710e2)) (q (w 0x7562f885f90892 0x284a088c111048d 0x27220f0cc090e86 0x119c23888830baa) (w 0x16c40198222882f 0x1a845b444518b66 0x11422a3c885104a 0x16cc5a486930606)))) (q (q (q (w 0xeb4185868c8ae7 0x12ac07a84ec8b0f 0x174e30485f08957 0xf32385c5d50799) (w 0x16c23b2c5290a3e 0x173c5ee47918b9e 0xf8c25d84f68f5b 0x108c21683cd146e)) (q (w 0x16c42008b5092e7 0x14ec29983cc931b 0x13642218956933b 0x3a60d680e892af) (w 0x1ede20a85490f6d 0x16da4d0c23b1709 0x91c1f785cf005e 0x91e2118973079a))) (q (q (w 0x1a4a4b9c60d0799 0xa944384a278666 0xa2411d83ad170a 0xea2515c30b17c6) (w 0xc843464a5f86c6 0x108c5494a658ce6 0x2a4e382821494eb 0x65417c86f700de)) (q (w 0x3ec148828d06ce 0x21c443683ad0752 0x211443e838f072e 0x1c8436a830b0b3e) (w 0x1dd43998a2b1106 0x20140d684170b06 0x28ae0018a0b0ac2 0x94c0178161022d)))))) (q (q (q (q (q (w 0x13f42db84bb072e 0x91c1f18c1f0bea 0xbb43598a2b10ee 0x282c2e786930d16) (w 0x91e001818d0ab2 0x21c43f2866310d9 0x198e5cf8335064a 0x19c03580a50f8d)) (q (w 0x175431288829457 0x198c5c24ab18b76 0x19cc35985f70496 0x10e4558868b0d26) (w 0x1bc36587471812 0x1164255841500da 0x211443983d308aa 0x280450c824710fe))) (q (q (w 0x160c3b78a3f0ed2 0x105c2b08805035a 0xc44088791416 0x1ac0328b228957) (w 0x654125825300ce 0x18ac07185f70512 0x2ac444184fd0bf6 0x175420184110812)) (q (w 0x26fa331c0030b76 0x1f940f5886d1456 0xcd4192823b0482 0x94c5c28b9f00ca) (w 0x19cc35985f70496 0x1edc331868b0d26 0x286451f84ab10ee 0x1dd43b4876f0daa)))) (q (q (q (w 0x105c40281ad0b06 0x164c505855d0ac2 0x63443d8879048e 0x2204350886f0a8e) (w 0x221434a88890d3a 0x3b457742478006 0xbec25144ab8366 0x192443f85b7041a)) (q (w 0x1c8450084e907a6 0x1dd43b480ed0956 0x14a42bf87e510ee 0x105c200853b081a) (w 0x220412385011416 0x1a8434e888910de 0xc43d85470d2a 0x19da123c879110a))) (q (q (w 0x1d1a251c3c90812 0x155444445478d96 0x21e412388850d2a 0x198e190868e848f) (w 0x175c31a823b0d25 0x19cc5c249bf8c0e 0x2c3e5e888709457 0x21b258ec3c9172d)) (q (w 0x2ce63f28b2381e2 0x183c5cc85db1709 0xcd459c4b3f8c1a 0x2ae44e44b39864a) (w 0x1b4e23386d29683 0x2d161c383891709 0x220a5b0cbcd1049 0x2da623384711392))))) (q (q (q (q (w 0x91e442869f048d 0x10044c684ef0139 0x13da5b5c9790b1e 0x2dbe04e8b6d8806) (w 0x1142331c6690cc5 0x12e45b74b739692 0x173c6058c0096df 0x2e2625f865696ff)) (q (w 0xc422b9c58f0ae5 0x18f25c7c5cf0082 0x101c3a4463d854e 0x2e4e55f85828e93) (w 0x20141c281c510e1 0x2d161748b45170a 0x282a5cac0eb0321 0x6b44124b97881a))) (q (q (w 0x2e9622183cc9733 0x2db625c8b6d1415 0x12e4294809d1721 0x91c34c88790006) (w 0x168c2c585f0974f 0xf4c273875f1326 0x12842118bed10fe 0x21e404e804117fe)) (q (w 0x16ec2068b911783 0x21dc12386990a02 0x5ac1824bc5974e 0x14ec3f284ab104a) (w 0x283a255c501013a 0x1a6c43784ab0942 0x21e4280887b08e2 0x2dac43f83d30d32)))) (q (q (q (w 0x113c1238003178a 0x1f92255cba710ee 0x274521c53b1486 0x140427384eb0942) (w 0x19a416186549793 0x2f46280857e979b 0x1f9433481cb0b0d 0xab429d8871170a)) (q (w 0x104305828917ce 0x11cc319863b0f8e 0x1ccc3b68bd108ce 0x220c5e487630eba) (w 0x2dac43f83d30956 0x91c43d8003089e 0x2e445e28ba710ee 0xe5c55e44ab9112))) (q (q (w 0xdcc43883a90b0f 0x1dd439986a710de 0xd6c40281bf0b02 0x1f9435d88790ade) (w 0x14a4296860d1416 0x1994280887b0eca 0x2e9e12384ab0006 0x1d7c2c589930b45)) (q (w 0xf4c06784e70ca6 0x21fc25084d10982 0x16ec2068b8f013a 0x21dc3328501089e) (w 0x1f941638b22978b 0x128404e86550a76 0x1a9c507886f1636 0x2da443f83d30a02)))))))) (q (q (q (q (q (q (q (w 0x21ec2278bc516d6 0x91c25580030cca 0x283e2a18ba710ee 0x2fec3a383c31811) (w 0x39c50c8a0117ee 0xf4c2bf8b1b0ed2 0x105c3f28b6b10fe 0x21e4505853b081a)) (q (w 0x178c5d38877141e 0x18fc227884510e6 0x12ac001850110f6 0x105e3da80e7848e) (w 0x14ba507c55d0ec9 0xb1c43682f701f6 0x282a591c30b056a 0x195425084e91486))) (q (q (w 0x1da43908a011646 0x21dc33285010eea 0xcb45c24a43941e 0x1f9430a82ad16d3) (w 0x1f1c5ac86330c76 0x119c23884731106 0x21bc521857f0b02 0x21ec5cb868d0d4a)) (q (w 0x91c25586650a02 0x21e407388810006 0x2e1c27440e7882e 0x1ca44fa8a0105ee) (w 0xcb458744178752 0x1e4a255cb85173e 0x26023c9c3cf07a6 0x2fe460484e7094a)))) (q (q (q (w 0x1da43008a191402 0x21cc2bf8b1b0086 0x290e2388881108a 0x640e681b900e1) (w 0x1dec2d385830db6 0x1e7c0f9895d13b2 0x18043b882e50f2e 0x1e0c22c804d03c2)) (q (w 0x1424238887310fa 0x1c61e98a430a06 0x1dc4172c73703e5 0x286454787970b46) (w 0x1c43c546db8e96 0x290c28485030db6 0x187c5bf887f07a6 0x222431f887310fa))) (q (q (w 0x21e45b788770b76 0x2da434740719102 0x17d432587e50496 0x10460384230a1a) (w 0x17545ff8bc1013a 0x2dbc43b85bb0bae 0x1c444146db90f2 0x21bc34b88810db6)) (q (w 0x254a038c8890d36 0x2f84441847116ea 0x2a3432b84150bd2 0x2edc4d983cf149e) (w 0x2c1c04e84f709f6 0x1b6e43d84b9181e 0xf0c25285470839 0x2fec273804d002e))))) (q (q (q (q (w 0x2864500895308b2 0x11c42bf8b1b0ed2 0x75c03080a4802f 0x25445c28a33007e) (w 0xa24199833510e2 0x196433486b10d26 0x28fc3dd86290d16 0x151e444876f0ed6)) (q (w 0x160a39bc1b90a5d 0x180439b8bff0a8e 0x11640f08067086a 0x140c284847110fa) (w 0x14343f28a2710e2 0x211431f8793002e 0x21bc36d887710e6 0x222434b88810d36))) (q (q (w 0x21ec593807110f2 0x151e001824701ce 0x1d343b787370b05 0x1f9451388710a8e) (w 0x21cc23880170a1a 0x21dc3c9863f108a 0x21e434d886f0db6 0x1c444486971102)) (q (w 0xc43d80e7164e 0x92c5af4017848e 0x28645c284550c16 0x15fc58d87691672) (w 0x18ec30589a08a8f 0x734575476b8c66 0xd643e3839b0276 0x18d4326826b054e)))) (q (q (q (w 0x2e14305824b0be6 0x1f94513833510e2 0x1dac23385470a1a 0x220c34586930cd2) (w 0x1b6c43b8793002e 0x21bc34b888110f2 0x2c9c03888890d36 0xc123887b01ce)) (q (w 0x1c61858692802f 0x199435d837d0ae1 0x18942558b928a8f 0xf242a385fb0c1e) (w 0x21bc5c78aaf078e 0x21e435186a71102 0x16ec3478acf10f6 0x1b6e30f86650d16))) (q (q (w 0xba41d483571709 0x1ccc35d835b168a 0x15fc02187750bf6 0x27741d443578616) (w 0x1e0e185835b168a 0x201431281c51725 0x1e0c35d85610bf6 0x14343f2833310e2)) (q (w 0x1b6c5b6887706ae 0x2b3c43d844f08e2 0x199434585bb0d1e 0xc00b824701ce) (w 0x1b6e30a86ba86af 0x1aec330c2e90cc1 0x1a9c440886f0c0e 0x282c43c47838d46)))))) (q (q (q (q (q (w 0x17543478acf0f06 0x91c07386650d16 0x1e9a00bc003002e 0x5c44140e79416) (w 0x208c328401786ae 0xf4c2d1858b06af 0x92c1708b848f07 0x10542c585f70ca6)) (q (w 0x28644ae84550b46 0x1e7c51f8bae8f3f 0x21c457387290e5e 0x14d4347830b071e) (w 0xc00b82470ece 0x162c2fb479f834a 0x257422a85a3082a 0x78c55e48239432))) (q (q (w 0xe3c438860515ce 0x20140d288890e52 0x1e8439986049343 0x19c558838f0152) (w 0x11642fd826d04e6 0xe5c4d08a191046 0x1e7c3348b850496 0x176c20885bb1112)) (q (w 0x2dbc43b83d30b12 0x155c40285cf10fe 0x91c3b385350812 0x2942125c0170006) (w 0x12c09e80190a0e 0x2b740ca84eb0b4e 0x3b44af8a0112ba 0x1ca42c38ae68c0b)))) (q (q (q (w 0x21c441287e50c0a 0x1f1c0f381d303c6 0x2014125846b08ea 0x21dc0d2855707a6) (w 0x22044378b6f0b12 0x1a6434b869b10f2 0x16ec2e7840910fe 0xfdc422887310fa)) (q (w 0x5c12387670a6a 0x1eb2125c8890006 0x1de454645878b1e 0x2b9c3948a190f6e) (w 0x16241c781a510e2 0x25342ab83ff100a 0xc2c3b385350972 0x35415c82de8ef3))) (q (q (w 0x6437c82130d96 0x7cc2d185a90b82 0x1d143a387170e0e 0x18043018c0903c2) (w 0x1cac39687bb0d62 0xe3c4388a3315ce 0x16240d28557100a 0x18fc422887310fa)) (q (w 0xc2c345865907ee 0x1344ae857310fe 0x1e4c50c845508b2 0x1a6c437877910ee) (w 0x14d4349869910f2 0x220400180170ece 0x91c12588890d2e 0x1f1c035852e81ab))))) (q (q (q (q (w 0x286422c80d5092a 0x21bc3bc88770f26 0x1a4c34c88790d36 0xc00b87670a6a) (w 0x92c44486971102 0xe3c5b140d5848e 0x16240d28557100a 0x155c38442138616)) (q (w 0x3543948213092a 0x1d9c29a824b0d26 0x1a6c4378003048e 0x5c444869910f2) (w 0x12c09e8b8281ab 0x6540c8801903e6 0xf3c07185a70b46 0x18fc25c894d09f6))) (q (q (w 0x21dc3c986048427 0x1eec35886210426 0x1ca4395895f12ba 0x1f944388a3315ce) (w 0x78c0f38805104a 0x1f1c0d2855703a6 0x119c23584750b12 0x22042b9887f01aa)) (q (w 0xc2c34c869710f2 0x92c34586930cb2 0xfdc422887310fa 0x5c12387670a6a) (w 0x186a06ac8890006 0x1a2c34986690ed6 0x3544418ab90baa 0x1d9c29a83c7163a)))) (q (q (q (w 0x3560018017048e 0x5cc27e8005022d 0xd641cd80cd0982 0x194c19686550bd6) (w 0x1aec59f866305c2 0x2c74353886f0cc2 0x15ac2018acf0d1e 0x1994345855510f2)) (q (w 0xc12387670a6a 0x21e43da80d5002e 0xe00b80d50aaa 0x117c2e485ab03a9) (w 0x2c6200bc4271652 0x67c5bc40d58abe 0x139c250854f0276 0x1dd43b486d51402))) (q (q (w 0xf32109c0670b02 0x21c429989d701aa 0x84c5ac8b210fca 0x117c23083cf0802) (w 0x21dc280800310ea 0x91e1f485b081ab 0x92e22f84011651 0xae6033809116f1)) (q (w 0xc43a842701a9 0x283c4ab8885176a 0x193c43d8b9b10f2 0x4ec2408b7881ab) (w 0x19c27384a10a9e 0x117c2308b0b079e 0x1206134825485bf 0x14be1f5899709f9))))))) (q (q (w 0x16a61e48671155d 0x170603e8077146d 0x1aea300c50d179d 0x12ac5a286038c1e) (w 0x188659088708c0b 0x20940db89870b05 0x19c2e081a10f8e 0x109c22f846508ce)) (w 0x193e071800310ea 0xfa425d84fd176a 0x21d444288770f7e 0x6638006)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425487),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(11,5111783785292774137715399851630792),(14,1751929944545746950),(32,1094505017351143598),(33,4169450606599229603920),(39,14698479773),(45,114363102093451),(56,136904768684089),(66,9335137998014946812064),(69,864778549227216960),(72,113810124980367),(78,1094503916161794222),(80,100616991907901),(106,1121529363156377774),(115,139101644111979),(116,41875732786448961823259060618733559839),(119,41875732786448961823259060618733559838),(136,1040450275608092807),(138,968374536876777610),(174,707150362641645626),(176,968369587665166474),(234,1135039063265132746),(236,783713202419982359),(240,454634856505781752285016908601761049657410),(247,1342130966025822218),(249,194621209395299),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(255,14905419600110310195234),(256,95117554827398),(257,99515601338502),(261,4316799350066922192914),(265,4442347883569136475414505514909728),(266,1324114368224616454),(269,623993417178057513059625566343),(273,819750800968704134),(274,1035927981128999046),(275,37782510927659966457446429),(281,3579064714901120614422),(291,1044962122311327951),(293,8486479672687237652682),(298,837765199746654346),(299,1053937981860438154),(300,1053944578930204810),(312,129206173802669),(348,86445833838199110853984282),(349,16616688732438838669006218255830958086),(351,11289920815357093109778),(358,837769598330101906),(363,16617053857906804222971012032785301525),(367,56830298131232406931857391167654780960),(370,282282369181081207639739269186),(384,837771247530205330),(386,39050514743872513937491266762292527191),(392,8966180598543021719758),(413,1116998273120780440),(414,8634058125027579117706),(422,1139544861982548139),(425,8707921672962785788108),(427,9003105606939157643476),(434,7084252354570109820987),(482,14794739153262386675778),(488,5132051339918259620950751416254652),(490,106393552642260450390319192),(493,12027736546106405347334),(506,69521130771167260804972683),(523,40546382714877364928629657437309501462),(525,9335137998014275797193),(526,12175328519691929477130),(536,65894353330339971014951115),(552,8560329705972183711912),(553,95665632256025),(573,123709286916303),(576,1067455377946534026),(593,9298280542512233455817),(596,783674167810842647),(597,75262458350038843097096225),(598,12470512453668838203410),(601,118211795427475),(612,168800160878696226035915099120209876353058),(618,133605831123122),(633,108207716328588271648784454),(663,972895730972352647),(664,123709622419609),(672,1589837196700745816),(675,5132066197314388150353245138157755),(697,75264598447103960252350638),(698,12987016787981636993041),(702,36574286156377732552261664),(707,9187573052624927908041),(710,8892371093803075444872),(712,15705358563),(713,16242229475),(714,16242262243),(717,13429788191944845393964),(718,1544791853705740358),(724,9335174029561080512725),(727,133056142303399),(735,3579028655864109285398),(736,932340790176391311),(737,8892127876326069903391),(738,3579064702804949336093),(739,13724936101522781667380),(745,1085496717980836042),(751,9150670557827942711496),(755,8929206035155875668169),(768,1585362732856303641),(769,1139544861915447469),(770,5132066197616582536104177335803937),(781,9298244509318241714380),(784,7637816833311318482977),(798,8892393620597372199057),(800,1099011914909311157),(801,93698466418669450288111638),(803,7626953570371634206016490371997718),(807,71032472468072142663204961),(816,9334903784443359903912),(817,73148535468854196210245718),(827,9298280542513307254996),(852,15053101673180065120314),(859,16645005501),(862,14351864145614343323654),(863,8486466158039661658246),(864,14499438098204019736582),(865,14647012050793696149510),(866,14315123789751604543522),(867,2312442300355490579888528234397714),(868,14942159955973048975366),(869,15089733908562725388294),(870,15089887040847405711394),(871,3449143),(872,3023169),(873,235859270705184),(874,3547423),(876,3350793),(877,1139544862318100653),(878,3547409),(879,3318037),(880,3449113),(881,3547417),(883,3416349),(884,3547421),(885,3023135),(889,9187577559523492823249),(890,3514711),(891,14499591230488700059682),(892,14647165183078376472610),(893,14794739135668052885538),(894,14610379815411035881530),(895,3187043),(896,1139547611231617208),(897,1396214294534086678),(901,1121528814004502732),(903,3186995),(904,1139543212648243401),(906,3350835),(908,95665900724254),(909,157786428801056),(910,11437373169657520209951),(912,3547447),(913,3383611),(915,80273610948675),(921,3547457),(922,14647165200672710262850),(923,842268794339991585),(924,3318099),(925,14942313105852063088706),(926,711649014735487006),(927,15052993570294320398402),(929,3187019),(932,9298244509318174679241),(934,3481935),(935,3514703),(937,3187027),(939,1089951383434608754),(941,986403780672577675),(942,3449175),(944,14631157885),(946,136903762043084),(947,133605763907758),(949,72846451646445526441164974),(952,13577366650333038239821),(953,2941281),(955,129758144512205),(959,106114549735447),(960,132506990280809),(961,59487902321023029766053903818063274063),(964,2271889873848535090615370251567138),(965,12550783040),(968,1121523315976511686),(970,62871780481830026556358790),(972,5132046387854874463429220926685216),(973,1099011915446534354),(974,1121528814205984976),(979,14631157867),(981,792339660297383413826080702496),(985,810746350761476242),(986,15704899675),(988,11806208973589243494429),(990,936862535235395730),(991,1040450275608510671),(1023,1116976274834137143),(1059,1058459725510066301),(1061,819735405792378934),(1063,837749804301860922),(1065,864771402066083904),(1066,132505111470256),(1067,927821796849270862),(1070,981864992377716826),(1071,1008886590141939808),(1072,968389378673074311),(1074,76473708761179823231574216),(1077,1135006073687965820),(1160,15705260218),(1190,1094495120471548102),(1191,864786793550454801),(1192,864786795631353905),(1193,12322934001327489499206),(1194,196819561537571),(1195,1777873),(1196,113813011112078),(1197,911181903773496907051444265040),(1198,3383655),(1199,3383583),(1200,2629919),(1201,1445673074652561430),(1202,10551947470165694996502),(1203,932357836364718222),(1204,932357836364963985),(1205,1950094376537817120),(1206,1292568830941724704),(1207,3449209),(1208,596758433233301074223644999712),(1209,1139541013624946888),(1210,1950088878576943126),(1211,9150593986187708997784),(1212,1094503917638443206),(1213,119311441690777),(1214,3088737),(1215,299615645461932312132019552281),(1216,6775144348107096136484854834585618),(1217,13872496542763753201752),(1218,1589788262728417294),(1219,1589788262728384526),(1220,3088695),(1221,10551893412126692425745),(1222,8560329705974532849870),(1223,36574286196931022469922886),(1224,3579064702805016444960),(1225,3481959),(1226,9150666051479267770566),(1228,119311240405195),(1229,977397681265098894),(1230,136903761952921),(1231,116562259992721),(1233,113813010628679),(1234,103370832354878964826816527),(1235,56829608601116984409045881011263176791),(1236,1058439931279917086),(1237,968386083359498375),(1238,14631256171),(1239,10551947470165694996494),(1240,1008885485730537503),(1241,1094477525801844870),(1242,11437526296992653131814),(1243,1135043461982617785),(1244,118211527385238),(1245,16913219758),(1246,72846340956976084891861126),(1247,9335174030111171870889),(1248,837771247731761298),(1249,139104596893867),(1250,986393879832690752),(1251,864759304619245632),(1252,1139543212648366288),(1253,1139547611231568050),(1254,1139543212648317130),(1255,19647258394216945615552526),(1256,8486475169637500305608),(1257,1085491219751624864),(1258,1121530463808848073),(1259,1581086),(1260,3514721),(1261,2892097),(1262,176478126473248),(1263,3579028674007997480992),(1264,1085491219751575712),(1265,1008926723591340128),(1266,138553096355898),(1267,1134987379708313724),(1268,123709756678351),(1269,8966176068551625236614),(1270,1040449725382910154),(1271,139103322144968),(1272,16980385992),(1273,1396217593001721878),(1274,3383607),(1275,36574286084320138514333728),(1276,2629943),(1277,1292563883072208918),(1278,2810143),(1279,26599578080260235488083990),(1280,3383639),(1281,36574286084332234618626073),(1282,1292563883072307222),(1283,2810191),(1284,9150548936445525671993),(1285,16980336840),(1286,9150593984536427307062),(1287,1139547609621012695),(1288,9150593972441799458873),(1289,14315123807345938333762),(1290,1139547611231699122),(1291,1094504467595583658),(1292,3383631),(1293,2892111),(1294,139104395993297),(1295,1139547611231748312),(1296,2744607),(1297,24181431293125797785845777),(1298,2941271),(1299,1121523865061171353),(1300,62871780463815627174445190),(1301,9335174032306101125288),(1302,864786794087391262),(1303,1134992872366907451),(1304,8929061886975671803965),(1306,19647110820264355939139598),(1307,95667310641286),(1308,132505111175335),(1309,9150670557827942449320),(1310,132505715417264),(1311,3481969),(1312,1117010367009792089),(1314,1135039063399211180),(1315,1013428677374058641),(1316,968388282986643591),(1317,1116998273120780461),(1318,65289669010057027776749704),(1319,7932883661052659376161),(1320,2028448957264014187361744988487686),(1321,2028404384168011861222355525255174),(1322,1693481561117065272),(1323,13872496542762679066649),(1324,132506990542897),(1325,936862532081139847),(1326,1135030265561317532),(1327,11806479192865622130720),(1328,864791195691196473),(1329,1085484072456282316),(1330,1139547610493149365),(1331,1058466322848465038),(1332,129207784038539),(1333,13872496541113814548536),(1334,1139543212648317098),(1335,13577312602189237452817),(1336,7084261359569871495198),(1337,19647258430258388293386262),(1338,1139539913509396685),(1339,1139531116678078663),(1340,1085481323140268174),(1341,1085497268072218825),(1342,1693488158186602552),(1343,1058466323049865370),(1344,9150449786876590481433),(1345,12886204480),(1346,11326598117525976858630),(1347,1035947225132884102),(1348,8486470663288824971398),(1349,1013428127551529110),(1350,1094495120404332698),(1351,3449191),(1352,1040449725315760270),(1353,1765467131706925062),(1354,123709756702920),(1355,118211594215559),(1356,14564294856),(1357,118211594559638),(1358,968388282987135177),(1359,118211594494102),(1360,123709622509772),(1361,7084401006900703273116),(1362,968389382498336903),(1363,136904298930380),(1364,14161641672),(1365,15101288648),(1366,7084382990303103352984),(1367,9187577558973267247304),(1368,111230362932543817203417168),(1369,1085491219147604166),(1370,1896046233139953686),(1371,118761685950614),(1372,132506252378321),(1373,123709555318944),(1375,3023201),(1376,1094495120471548054),(1377,16309305557),(1378,133605831172309),(1379,1058466322915647686),(1380,1585320400987095065),(1381,1121530462063894697),(1382,75264635264019367321739410),(1383,136905573990569),(1384,69521315265630145689002184),(1385,1080982122229792827),(1386,923334690366144648),(1387,157786428866592),(1388,4929167816411778635369229192519702),(1389,120410617782426),(1390,10551929440923711389721),(1391,12483674219),(1392,127007620407462),(1393,1099011915513651410),(1394,16926990841650492131688462),(1395,11806479192865420607517),(1396,113648067033868526630674520),(1398,1121528813870252208),(1399,29319698144468883111936022),(1400,1612413468148555846),(1401,7626978365443625745080110658355225),(1402,1292586425275514912),(1403,29319698112917294823981070),(1404,10551803340134145040406),(1405,1040449725517127830),(1406,118211661381757),(1407,7626953607247376734258221497638934),(1408,1589814654229102662),(1409,29319698112943136233275424),(1410,16926990841650492131721238),(1411,118761685926023),(1412,113813011087441),(1413,114363102478471),(1414,846837428425006340030243004438),(1416,29319698112917294823981078),(1417,13577312604388730871887),(1418,26599578080272879938953242),(1419,968389382498762887),(1420,783712103579263007),(1421,3579064714900986707990),(1422,15101239470),(1423,12483674203),(1424,7637735751472508313633),(1425,93700716980028431039578199),(1426,1589832798117363792),(1427,16912859227),(1428,8486466158589753508040),(1429,708167898059727413310809956374),(1430,86441553801710807428620317),(1431,12282347584),(1432,1085497266327126161),(1433,24181431311140196295327758),(1434,2892087),(1435,29319698004843549425926166),(1437,15906537672),(1438,10551929453568162258970),(1440,9335137998015416770772),(1441,13208413754460270772294),(1442,76471531793146757360918561),(1443,23879015370781403396653070),(1444,1121523315976634537),(1445,1099011914909294775),(1446,1121523315976364201),(1447,70126220951341723301773511),(1448,8560329705974331457736),(1449,1040455772629418119),(1450,1121530463808970968),(1451,8301854583969796792377),(1452,95664021446681),(1453,95664021446673),(1454,95667176087585),(1456,9334953316890622779419),(1458,62870046267194771252543623),(1459,71032878368518053767520456),(1463,73450914560762490050502830),(1464,9298276039463033012434),(1465,75264192600716640590938286),(1467,29319402960531605655117841),(1469,1053962173263995023),(1470,8634058125577939419334),(1472,8966158070098450620623),(1474,98967724851368),(1476,1094498968963268755),(1477,127006881423399),(1478,864793944470265913),(1480,15704899709),(1481,202866405539872),(1482,10551785325735635533849),(1484,783713203090890781),(1485,16241770587),(1486,16242131118),(1488,579425459663930110651060027592),(1489,1292568831210225696),(1490,14228791496),(1492,76171182140359338062610634),(1493,118761685827607),(1494,12617969311018801094681),(1496,76473450479738995181469900),(1497,914326391666892934),(1498,15704899699),(1500,16241770621),(1501,16912859251),(1502,34155991687204313848217632),(1503,13208337187768711700559),(1505,10552379878951438434318),(1507,626471413245769999232159981656),(1509,16980181149),(1510,1121529911972421813),(1513,11806353092076122865689),(1515,1085494518957547718),(1516,8966203116541158547657),(1519,1040450275608436886),(1520,132506990485703),(1521,132506990485680),(1522,1441249191900151840),(1523,1085495067505336465),(1524,76171477315286115515269330),(1526,1094504467595583690),(1527,931043344219167655751412547668),(1528,1139544311555875029),(1529,1139544311555596466),(1530,1139544311555612853),(1531,8296332496021207130562548075782162),(1532,56829263616899603087169029896732770374),(1533,3813882065134267505692918882532686877061300258),(1534,29319698144455136666443802),(1535,8966176086145489240238),(1536,76171292834334579537559726),(1537,1094503917638443079),(1538,8080457616942011859078),(1539,1085496717980950733),(1540,827043686533867342118183862342),(1543,623995230714351888642495332491),(1545,1139545412074275024),(1546,3579064702805016510496),(1547,76171477315286115515252910),(1548,8892371093253520957623),(1549,8966176092743297286318),(1550,1139537714016346311),(1552,8966104026352293486731),(1553,72844200643717842040717399),(1557,127008761258150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c34584dd0ced 0x109c22f83df1416 0x1a4c07d89f2802f 0x173c4368825041a) (w 0x282c1cb839b15c2 0x1a54350888910de 0x14345d646b1910a 0x13b403389a28e0f)) (q (w 0x3a607480ee8e13 0x5c3ba87210d61 0xc43a866309be 0x3545cd887910f6) (w 0x8dc181822281df 0x173c23286930056 0x160a181c3df15c2 0xc0c50580ef01d2))) (q (q (w 0x21d4213801708ce 0x21e433184df0006 0x2ed443d80d51736 0xd542a74017910a) (w 0x15451b82550976 0xf32074c52f08c2 0x128c37980ef89ba 0x1a2a181c445148a)) (q (w 0x282c35983558812 0x9a407483038606 0x2ed421385f10bf2 0x21e4001887510ee) (w 0x1acc33b40e9910a 0x117c1e484030d16 0x164c21385f11652 0x17c42fc82690606)))) (q (q (q (w 0x137c5da8593084e 0x21e400b859301d2 0x221400188751736 0x2ecc231401781aa) (w 0x3561f489ed0a5e 0x18a2074c1951049 0x32427e4303957e 0x3563df83e901aa)) (q (w 0x1b544378153032d 0x20943b1877f071e 0x2c8404084e710e2 0x117c23083cf00ce) (w 0x38c0d080e88947 0x293c27e40e980ce 0x198e02a84608343 0x193a33bc42b0bf2))) (q (q (w 0xfa43df84fd0976 0x117a25dc00310ea 0x193a358c42714ee 0xf744dc84f70192) (w 0x222435889571416 0x193e00188751772 0x2c62358c3df08bd 0x2c8443889d7009e)) (q (w 0x11841e783df0426 0x21dc001887508be 0x6540cf88248e2f 0x19c25084e50a9e) (w 0xc7c18e8036833f 0x1d041d6809b0db2 0x1dfc1ed8871129e 0x84c0cf84e9003e))))) (q (q (q (q (w 0x11943e3806716b6 0x282c1fb83df090a 0x1ccc36a86dd1402 0x119c2bf87750ed2) (w 0x21dc441859f0e2e 0x109c5208bb91112 0x5c443800310ea 0x2e64109401f90f6)) (q (w 0x11843e383cf0102 0x2014233847908be 0x17c42fd85610086 0x7c43f85930b7a) (w 0x21dc5208bb91112 0x221c43d88830c9e 0x21d45ce8427002e 0x25ec4bb401f8006))) (q (q (w 0x27b425d847d09b2 0xc43a842710f6 0x17c43038bba806f 0x221400b80370b26) (w 0xc43a8b9d084e 0x29046114037803e 0x21ec00f803710ee 0x5e4428017110e)) (q (w 0x146c27e81610fc9 0x10842e9401f8a02 0x19dc2978a36806f 0x5862518b5c8137) (w 0xac5908b2f0445 0x16e42d884630472 0x221400b8bb4833f 0x84e4be8580802f)))) (q (q (q (w 0x107c214897b0341 0x6865ac87e508be 0xf6e1c283811709 0x1b32251c3c90ae1) (w 0x65225dc28d0522 0x5bc51b44e581f6 0x2bf45468b1702da 0x1a6443c869b10de)) (q (w 0xc14325868a8ba7 0xf24204857902ca 0x754221895717fe 0x21fc441887b05be) (w 0xc43a84271802 0x192e39b878a860b 0x109c2e98877060a 0x1a6c34c886f10f2))) (q (q (w 0x1dd43b486d51402 0xc43a888910f6 0xf7404e4305802e 0x193e25b83cc8ba7) (w 0xf7c51b86d9813a 0x1b642e0471787da 0x1c5c4bc84630b9e 0x163c60086770842)) (q (w 0x3642e084628db3 0x6b409c8403100a 0x6944eb8333144e 0x1f943a0c03f0a76) (w 0x2d6454688711652 0x21e41ea8737084e 0x1b6434d869910de 0x15fc23384790f8e)))))) (q (q (q (q (q (w 0xc43a83050b02 0x2224441801710f6 0x35429687e4860b 0xc145c840d596b2) (w 0x2fb2182c8871112 0x2fc402083cd0842 0x1a2a36cc58f0b0e 0x1de63328a0f16de)) (q (w 0x1042948ab10d15 0x12f4566478b8bf6 0x17d45c286550842 0xd341bb837b0696) (w 0xd2e3bc86650d76 0x119c27e80e908c5 0x1043c5852907ba 0x21c441281b90696))) (q (q (w 0x1a9c437838f0736 0x21d4332877910f2 0x6e4586434b8006 0x21c4436882501f6) (w 0x21bc1c783970736 0x255c1aa434d8d4e 0x11821aac42705be 0x1f9424287410c42)) (q (w 0xd545ad8b590f8e 0xd3443c8a0b084e 0x280451f834b10ee 0x1dd43b4876f0daa) (w 0xd2e00188750cca 0xd563478acf0c09 0x21e4250842102c1 0x21dc505809d079a)))) (q (q (q (w 0xd54296853b0a66 0x15fc5ac84670fca 0xc43a834b0b02 0x3a44cd41618cca) (w 0xfa43df8afb0a3e 0x14b45c083cc8697 0x1f1c3f2847f090a 0xd565ad8b5901aa)) (q (w 0xd2c28fc4b90f4d 0x1dd436a887b06aa 0x164428f86508697 0x199400188750696) (w 0x221c18281611102 0x29a1a5c87b002e 0x12f435d85c104e6 0x19442558b450822))) (q (q (w 0x1a3c3458acf155e 0x3543e3852d0b22 0x2d6423384790fca 0xd2c2c0857f034a) (w 0x1994441800310ea 0x5c443830502c2 0x266c34740d590f6 0x19c32a85591646)) (q (w 0x13ac0ca84a1079e 0x21b441280fb09d2 0x21e443783970736 0x220433286a30d4a) (w 0x1dd439086d502c2 0xc43a87691402 0x1a94325886e8697 0x584440834b06ab))))) (q (q (q (q (w 0x12ae21f8a988697 0x21dc1a583550b01 0xc140b0888101aa 0x35600b887b110e) (w 0x10a44128b5915b1 0x42c08a81130fca 0x42e071800310ea 0x44e0d084670afd)) (q (w 0x21e45c884271801 0x22240018875164e 0x30142bc4115802e 0x153c1e383c9181e) (w 0x12e4213809d162e 0x1a6443c8b9102c3 0x5c444800310ea 0x117c1e78bf8860b))) (q (q (w 0x197c021846708ee 0x28044b789830d5a 0x109c2de87690eda 0x12fc2e0404390f2) (w 0x153c23087c70697 0x15fc1ea846708f2 0x109c34d886f0086 0x220c31f800310ea)) (q (w 0x1a645c8887910fe 0x222408a830510ee 0x10e06a801710f6 0x12f4204840d0135) (w 0x163c60d8979132a 0x298457f409b87d2 0x25bc352886f071e 0x21b43ba876d0e42)))) (q (q (q (w 0x4540898580822b 0x12e457d80e30216 0x26c44086a310f2 0x35433d887b07d2) (w 0x42e0018875002e 0x1da436a8a010699 0xf5643b81138eea 0x1c5c02084210be1)) (q (w 0x119c33b819f07be 0x163c1ea85810afe 0x67e3da800310ea 0xf7c4bc840908bd) (w 0x163c2138a7517fe 0x21b40ec811487ab 0x21d44d982c7011a 0x298434041158006))) (q (q (w 0x76632a83970cb2 0xe3c3b6896f022a 0x29ba28fc6a510de 0x1f1c4a885b70b76) (w 0x12fc51b85c10056 0xb7c23184290a3e 0x28fc50087750daa 0xe3c43887370ede)) (q (w 0x22043b486a510de 0xb7e001887507aa 0x29844da8b8b0d05 0x21c415a82c710da) (w 0x26440bc88048a3f 0x1f1c4a885610132 0x119403385c10572 0xeb204cc8710e6e))))))) (q (q (q (q (q (q (w 0x1214110895114c2 0x10a41e68a3715c2 0x12fc25a8099087a 0xb7c233851f03b2) (w 0x1c8436e86d50e66 0x1cdc3b6896f0eea 0x1a94437838f10e2 0xc43a83d51102)) (q (w 0x5e61ef8a0a8133 0x26600188750132 0x20940d685611009 0x5e423140818102) (w 0x119c23c87c70102 0x21e404c85810afe 0x21d40858877033e 0x354441887b0006))) (q (q (w 0x2e3204cc0170086 0x1a9c341886f071e 0x2c7a085c76d12de 0x42c0bcc5810c96) (w 0x42e441887f0b7a 0x109c1e78b090991 0x162c2c884f30bc6 0x25bc4c186590ca2)) (q (w 0x21f43b4876d12ba 0x21fc441863f108a 0x119c53b81a0833f 0x1aac0cf85810afe) (w 0x21d408588790972 0x44c0bc410b8006 0x72089c10b10ee 0x8b42d286c505e6)))) (q (q (q (w 0x189431585e50bfe 0x16f4422887d0992 0x118c2e087c6803b 0xf6400e846708f2) (w 0x13a427382d9079e 0x128425f89830d06 0x28044ae8a3f12de 0x1da43b7876d033e)) (q (w 0x16f431f800310ea 0x220200ec88310fe 0x21bc21381798d4a 0x1f1c040864b08c2) (w 0x16042bf846708f2 0x220c0018875003a 0x21e408588770d56 0x35402180990226))) (q (q (w 0x1c2200ec01710f6 0x1cdc2a781950942 0x209443880fb1656 0xe5c1cd838f10da) (w 0x266201845e8087 0x584213804310ed 0x1a64440886f10f2 0x1b5450086970d36)) (q (w 0xc43a87750ed2 0x10e43d80171112 0x28dc06ac42b08c1 0x14bc3e3810b8b82) (w 0x1942089c46708f2 0x174c27b41618cce 0x118c1f0810a833f 0x4ca0d0c5c1090a))))) (q (q (q (q (w 0x11fc5ff41d981fe 0x109c2e081a108c2 0x12fc0b6854e8443 0x11e45ad858285b3) (w 0x109c16c82210f8e 0x1a6c34c886f10f2 0x5c44480431106 0x2e44001887510f6)) (q (w 0x134c1ab40439112 0x163c36c83d515c6 0x19045c242218cca 0x21bc2a3860f0bd2) (w 0x117c21388790d4e 0x2abc1e384030812 0xc43a82210b52 0x10c332868b159e))) (q (q (w 0x221c00e8501002e 0x1a2c2e780e68443 0x10c332801d0a02 0x8844408887002e) (w 0x21e42a4845e81cf 0x100c20486510d46 0x22040738aaf0b22 0x10c332868b0442)) (q (w 0x5c0018875110e 0x1ed2073c01d0a02 0xfa44a688790136 0x21d4280867b1482) (w 0x10844b3409b8006 0x8860d085c1079a 0x1f1c4ad81cd1725 0x21bc1c788710442)))) (q (q (q (w 0x12f443c81130d4e 0x21d40cf84b10972 0x29dc4a641138006 0x44c16fc8810f4e) (w 0x290404d887f0086 0x7428080e70cf6 0x21ec00188751106 0x13bc22f401d802e)) (q (w 0x11f45c88421013a 0xc43a87650a52 0x26e268809c8087 0x25e401b83df079a) (w 0x1a5c44080e78b1e 0x5c00188750b92 0x117a089c889003a 0x11f453142f38842))) (q (q (w 0x109c26c824b07ab 0x1a5c34c888110f2 0x7400b80430226 0x10e444800310ea) (w 0x17d423e852f0f29 0x12f42588041079a 0x120c54e4113833e 0x222457e819e87b3)) (q (w 0xc43a80171722 0x15ca23fc0431112 0xf1c5b344858b92 0x1a4c334876a8993) (w 0x2ffc3b044f38d16 0x132427985d50a67 0x120c2994485890a 0xc43a848508fa)))))) (q (q (q (q (q (w 0x5c021847f1722 0x44a021c889003a 0x13cc51b85d50856 0xf540cf84bd0a5e) (w 0x221a23fc19f0962 0x264443840438086 0x1aec144835b075e 0x11f43098b590c72)) (q (w 0x140429687650fca 0x2b442c88356875f 0xf1c1e58bc70992 0x13ce3888a98890b) (w 0x21c42a3c96b0ee9 0xc2c1d88b590c02 0x14ec34682890fca 0x18ea2e9c5d5147a))) (q (q (w 0x121454c45e58476 0x255c33283af0a02 0x19941d788770ba6 0xb7a1d7c00310ea) (w 0xc43a82df88fe 0x174e269809c88ff 0xfd42e98a0b0865 0x19942428b29079a)) (q (w 0x10ce2c88ac287eb 0x2d5423e83cd0ba6 0x17fe332868b0baa 0x17545aa847f07e9) (w 0xebc2ff86650d16 0x1aea1fac00310ea 0x2e1430a863904d6 0x21dc28687e5065a)))) (q (q (q (w 0x2b3c2ff83f505be 0x10c33283af0d1e 0x7400b887b110e 0x16e2021c00310ea) (w 0x118a16fca370056 0xebe1f489ed16f6 0xfd61e684b10139 0x2a4a23fc0fb12c9)) (q (w 0x26d41d686c10456 0x21b4530804501fa 0x211443983971366 0x14f207ec871056a) (w 0x7400b84d9134e 0x10c33d830510ee 0x21ec2c087691402 0x211c43a45ff8a02))) (q (q (w 0x92c5c888890006 0x222400188750bfe 0x103429e45ff860a 0x39e60b80e709a2) (w 0x39c26c87490a79 0x26e04d853c81cf 0x2c844388be716b9 0x1806200840d08c6)) (q (w 0x26c26d84d10f35 0x17fc07386010a7a 0x5c43d800310ea 0xc14021867b003a) (w 0x147e1c7851e81cf 0x39c241809b1721 0x21d400e8017060a 0x2224021867b0006))))) (q (q (q (q (w 0x44c21083f48137 0x118c5d9845e81cf 0x39c24183dd0a5e 0x21d45c8819f097a) (w 0x118a073c8890006 0xf3438b84b705be 0x2742c780370cee 0x44e020809d8bbe)) (q (w 0x21d4089847d0a65 0xb32089c67b0006 0x44c5c8419f85c6 0x13c40241139112) (w 0x21bc23f8af910f2 0x21b41c789d70efe 0x29f432a42df8722 0xc161cb851f14c2))) (q (q (w 0x1eaa28fc6590ca9 0x21c44128719073e 0x1dfc4d281948a67 0x54c254453d93ae) (w 0x109c0c9819510f2 0x12a6231845f00ce 0xa2443680a10755 0xf8427589bd01f6)) (q (w 0xc43a83cf0806 0x12a45c840a18792 0x14f443885330142 0x21d42418889134e) (w 0x1dd436a87330006 0x19ec2c087691402 0x44c33d8a4110ee 0x211c22f40a181ce)))) (q (q (q (w 0x209406d81d881cf 0x182c2e182ad170a 0x39c2018be1137a 0x120c1e481a1000e) (w 0x1f9401f858d034a 0x36e5ad87c716b2 0x2dc4231834b16f9 0x36c30d85910806)) (q (w 0x1f1c3f2803f0b1a 0xf1c4448b5b16b2 0x44c05084830792 0x7400b887b0136) (w 0x10c33d800310ea 0x2445b082b88137 0x13fc25c84bd10f2 0x16043ba86d501d2))) (q (q (w 0x118c22f8057003e 0xf32050c00310ea 0x104309859117e2 0x21d405083e90bbe) (w 0x1f92020c67b0006 0x25ec07183070c86 0x164415a87bf15f6 0x12c45f887210caa)) (q (w 0xf341fa87750cd6 0x104233847d0b06 0x272020c00310ea 0x2ba4242409d8c0e) (w 0x290400188750c26 0x282c5be40a18cf6 0x17142b6880481b7 0x18ec07e828910de)))))))) (q (q (q (q (q (q (q (w 0x16442d5859f07da 0x128405b86510caa 0x36c1e784e709d6 0x27405083cd0cd6) (w 0xc43a853d10e2 0x1c8436a873310ee 0x25bc3b48a010eea 0x10452085810eda)) (q (w 0xc1456f40a18cf6 0x12d41a6887881b7 0x1b5443b82df01b6 0x1da450087750e42) (w 0x29042c0876d12de 0x174c440867b0082 0x21d4050847d079a 0x3f456f40db8006))) (q (q (w 0x13ac25080b70caa 0x36c1e783ed09ce 0x2204219859f05be 0x11f41e6866b0ba6) (w 0x1b543908a010142 0x16043ba87690e66 0x19ec02088771482 0x5e2020c00310ea)) (q (w 0x21bc3e3848b013a 0x19ec020864b16b6 0x2df2020c00310ea 0x13f454f84f30972) (w 0x16043ba86d501d2 0x118c22f8057003e 0x10424183c707ba 0x28b200fc00310ea)))) (q (q (q (w 0xc43a87990952 0xb1432a409d90e2 0xac5c28a370cda 0x18cc2db86151472) (w 0x45456f40a18b96 0x15c05085910cae 0x21d4241846308be 0x2b7a050c8810006)) (q (w 0x3ec43680b7872e 0x12fc2748091104a 0x22045be80a10942 0x14f41e38463013a) (w 0x1dd436a87691402 0x290402084830b02 0x21d400f88770cf6 0x2dc530409d8006))) (q (q (w 0x26f44408289075a 0xf7c20183e11392 0x280429e8871013a 0x1dd43b487330daa) (w 0x7c43b8a410b02 0x10424183c90cf6 0x2f8a00fc00310ea 0x2df4157809d8c0e)) (q (w 0x118c590808110e2 0x2202040c483078e 0x20420189c906aa 0x120c00f8b5b0f8e) (w 0x74021809b0082 0x5c43d800310ea 0x7621f8aa8802f 0x161200fc73b0f45))))) (q (q (q (q (w 0x1192020c625157e 0x109c5c8404387da 0x13f406487be8103 0x31457d409b87d2) (w 0x170452440a1819a 0x10344ca40b78216 0x15042c240db8b62 0x3a61ef879081cf)) (q (w 0x18aa07ec4450799 0x129c274410b957e 0x45632d89f68227 0x5e61ee84bd09ed) (w 0x1ef41ee852f1451 0x117a0d0c3dd02f2 0x2c7423d84010102 0x1d9c444800310ea))) (q (q (w 0x26ec00b8bbb110a 0x12843ae84ec8103 0x3ec272854f0dde 0x19c412805b10ee) (w 0x24451b83cf07ba 0x2c2c22f846110da 0x21bc213839705b2 0x69434b869b1102)) (q (w 0x11ec4dd80810b12 0x22240018875163a 0x5c5dd88850ece 0x12e41ee84f68103) (w 0x10043888b7c8123 0x1acc34541d9878e 0x14d42298886855f 0xae63b385370fca)))) (q (q (q (w 0x3c427485451785 0x1a9c437839710da 0x1ec43d486d51402 0x21fc2de82b90d06) (w 0x118c5be806712f2 0xc43a8b1d08f6 0x140444183c710f2 0x21dc4438401081a)) (q (w 0x14dc3f285350a46 0xae600b8b9d0ece 0x2de0bc80b70341 0x198422f85e90d75) (w 0x1a2c56783570806 0x68605b86650d1e 0x1b14058870f057d 0x254414883670442))) (q (q (w 0xbdc1d683a904be 0x1bbc4af86cf0e52 0x21c44128b2d01f6 0x211443e838f0736) (w 0x221c5ab886f163a 0x21bc1cb886d0342 0x21e405b88770d4e 0x220c5ce87670c7e)) (q (w 0x15ac4028589034a 0x21d458e847b0572 0x1ed404080170006 0x19341ac40b790f2) (w 0x21bc35d85f302e6 0x1a9c1358265000e 0xed40cd82b11452 0x2acc231809f0856)))))) (q (q (q (q (q (w 0x181c2ec84030c72 0x15ac2c488791682 0x2e743b380b703b2 0xc43a8b1d08f6) (w 0xd5a04fc081002e 0xf7c5f085910d66 0x2dc04f8b7d07ba 0x11ec5ce8767078e)) (q (w 0x2040018875163a 0x5c0408555002e 0x5e339868e8007 0xf341ed84490d75) (w 0x136420685d70d0a 0x27e4ab868a8103 0x2de2c4853513e1 0x18ca0d0c66d0d75))) (q (q (w 0x1a4a110c3cd0892 0xc0c2ba42b98662 0x163c4ca42d988f2 0xbc06481f485bf) (w 0xc1603f886c8607 0x17d2183c6a31139 0x133416b434b84a2 0x5ec11682610876)) (q (w 0x55c425422d82fa 0xb5e29384fc84c3 0x228a1a6c5fd1139 0x163c2fc4355863e) (w 0x9860ac8260876b 0x30521edc69b1115 0x1b2a1fac51b063e 0xf32219c14f02a2)))) (q (q (q (w 0x25a2229c5690aca 0x3442544858842 0x9ec2db44a7801e 0x129e00484a68953) (w 0x136e26d84d10ca1 0x136a299c3a110d9 0x224232453d8b1e 0x15d626884c08a83)) (q (w 0x16ba2c6c533104d 0x136454a45af8c7e 0x22341ca88268b87 0x7e00f8bee8ba7) (w 0x129a14ec29d10d9 0x8921bfc38306fe 0x163c5d445d98472 0x10341e645fd97da))) (q (q (w 0x163c29e898d0bff 0x212c4d98b888c03 0xb0c33486528c0b 0x31402d884a8c37) (w 0xca419784a68c43 0xafc34d85c68c83 0x190e16a87130f46 0x11ac22a84390c49)) (q (w 0x25743cb87850e9e 0xfac03e84628873 0x192e222867680fb 0x193627b830309f9) (w 0x197e10282991475 0x2e92330c0c703f1 0xb32356c54f09a6 0x1b0632b865105ce))))) (q (q (q (q (w 0x195a36cc4b90cad 0x1b7625c865105ce 0x12e436e82cd0cad 0x1c3e56d8a988e13) (w 0x16c42dc82390445 0x1c5e0e587f28e27 0x17c238cc3e30e25 0x1c3a240c5f90902)) (q (w 0x16e239bc4fb153e 0x1014099474187d2 0x11841ff86ac8e93 0xf8c1e646ad88ca) (w 0x1aec22485708ec3 0x127e221849e8ecf 0x266a3b5c2bd05e9 0x16da268c4d109de))) (q (q (w 0x100c27e477987d2 0xedc19b477f881a 0xede3478acf05d2 0x13fc27d802d150d) (w 0xac01685b88f17 0x13ec1f1870e8f23 0x2c08c470f89fe 0xf8453c4119800a)) (q (w 0x1e4e2e485b287c3 0x5ea3cac3df13e1 0x18ca068c14701a2 0x183c3d941478baa) (w 0x270417083510be6 0xd5a3ccc68f159e 0xd442fc85490eca 0x1e6e33286510ca6)))) (q (q (q (w 0x17fe4e085ff0d19 0x194406787990f36 0xb323ccc6650ca6 0x10fc17185f7069e) (w 0x1aea1a7c60d0d76 0xb843d9860f06f6 0x1e6e3478acf1382 0xd3c3cd84db0f31)) (q (w 0x19943298651019e 0x8ec31d861c869f 0x10343468337040a 0x17e44ce83cd1332) (w 0xd4430d838f0be6 0x1944067834f0bfe 0x17e22ffc4db0ca6 0x251230dc5f30882))) (q (q (w 0x23ea3ccc8b90d36 0x11d4511479b8d36 0x22ac3e588290f3f 0x1e9e34d88d68f47) (w 0x9fc31c85b90bb9 0xd5c12a84ef04ee 0x17c42118425087a 0x81c104868d0892)) (q (w 0x186c1a882cd1382 0x194406785ff078e 0x18aa1a8c4db0ca6 0x11c4020442588ea) (w 0x136e07d84e88083 0x232441581b70f99 0x17fe30585f289df 0xa315c0fb15c9))))))) (q (q (q (q (q (q (w 0x33c4e087ab8732 0xd4434786530ca2 0x1eb6238845686a3 0x1c323dac05d03a9) (w 0x243ab47b78d92 0x244274757801a 0x1cf23ddc00f001a 0x1ef60078009001a)) (q (w 0x24006800f10a5 0x1f9610986808f8f 0x8dc17082ff0671 0x208e61583f0900b) (w 0x2312422c58f0b71 0x16ca423c8cd07a6 0x134c260486f8b1e 0x19d626e867490f3))) (q (q (w 0x197a01dc03b0265 0x183c2f9465f8c2a 0x11e447a487b8492 0x146c3f9487d88e6) (w 0x2ae431d487f922e 0x72423c897e9103 0x13ec34486549107 0x221e30386348d13)) (q (w 0x1aea444c4bd1511 0x111c032494f8cca 0x18624a8c0a5015a 0x143458d46198892) (w 0xf1c1e4857692b7 0x186630c86ba8aef 0xb6628d81c905b1 0x259e24784950799)))) (q (q (q (w 0x1114204862d0935 0x25de13487bc92d7 0x110c4f88a0b0ae1 0x17fa4bec4dd1796) (w 0x8ec31a498d8492 0x265e2388582932b 0x266615382ad0f79 0x1aea4d0c03f0265)) (q (w 0x172431a497d92fa 0x2696350883e9347 0xf5224ec4430939 0x1a9c41949a78ab2) (w 0x19cc1bb86ba936b 0x20cc351883a9377 0x18ec2ea8a0b13af 0x27a4f9c9bb0c0e))) (q (q (w 0x151c2c0409f8c5a 0xcac3f1882b0396 0x1a34280899d0616 0x1a2a507c6730d16) (w 0x283c41a89f10a6a 0x27c4f982890c5e 0x27e33989bb0892 0x2b3c34986b31329)) (q (w 0x175c2f249958bae 0x1a324f9c9570bcb 0x26544ab89f31826 0x27c4cac7bd0bae) (w 0x20a433289a4813f 0x2b3a4f9cacf013e 0x19cc3454a238ce2 0x175450589b49453))))) (q (q (q (q (w 0x28ce30386ba945b 0x27cc3de8a2d1451 0x17124f9c09f1052 0x1aec1c0882b14b2) (w 0x136440183cd0c26 0x27c441a8bcb12ae 0x175c2ea86850f7a 0x27cc280809f1052)) (q (w 0x18ec1448a0e813f 0x255c3098aa7106a 0x27cc4ca89570c66 0x125c1e6409f813e) (w 0x27ce1248824932b 0xbf434787650ae9 0x11041a88653019e 0x2d2c1a84a0f8bd2))) (q (q (w 0x10044bc4a298b1e 0x2c2404a2d881a 0x28de10c8217059a 0x195c33489eb0f7a) (w 0x1cf2520c58f0ca2 0x20923dac0cf0f6a 0x29163de8a43842e 0x29043da86530cd2)) (q (w 0x1834308858f0c36 0x14f41e6842117da 0x19443da86529493 0x1a1452485b28f6b) (w 0x10845f6860d0f6a 0x163c29e83cd006e 0x16ca342c3df07da 0x19a43de85d11486)))) (q (q (q (w 0x163c32547b58b1e 0x1ef2325c42b17da 0x17f41a782c1169a 0x33c39e842b0c96) (w 0x1a143da865316aa 0x193a325c3ed0b1e 0x9345f6873d0842 0xf7c1f6864b04d2)) (q (w 0xf3425b873c8c97 0x192c2fc861b0856 0x192e1ef83ed0b1e 0x29043de85d10b65) (w 0x186c2108bed0c22 0x19443338669079a 0xf7c1f6858f0c96 0x192e34c88328c23))) (q (q (w 0x19dc39e464f897e 0x18344218b710c9e 0xf2c2108bed088a 0x944412464f8b1e) (w 0x16ca342c5f90cef 0x27ac3de85cd146e 0x2fb42fc85fd04d2 0x1a6442145cd8b1e)) (q (w 0xf3251bc8330f6b 0xf7c308864f1586 0x20ca308c58f07da 0x30ac1f886a70e1e) (w 0x163c3de8255042e 0x193e414805d0c22 0x100c1f8870f0621 0x193c102824908a2)))))) (q (q (q (q (q (w 0xb1416480cb018e 0x18442c78007019e 0xe7412a42c98bda 0x17b4188464f840a) (w 0x27cc3de4a438c22 0x19bc166864f13e7 0x108c1e684b50ca2 0xb2439e83e71486)) (q (w 0x26a2164c05d0b1e 0x1302164c2c9067e 0x1cf2327c3f1000e 0x193a521c3ef097a) (w 0x1cf2524c3cd0846 0xf1c1f38353097e 0x195c26a8a431492 0x163c2f6805d0592))) (q (q (w 0x10b439e42c98c22 0x10c62188a4f897e 0x2dc4173860f1489 0x30ac21886510cae) (w 0x18441e483e307ce 0x163c164861b0be6 0x31c38783f0948b 0x1782387c0070196)) (q (w 0x86c5a882050bfe 0x19ac387873d07de 0x10b425a86510cde 0xf3426a85f30c22) (w 0x163c164861b148a 0xfc45f887b48e1f 0x1c3c419842f000a 0xb2430d8a45079a)))) (q (q (q (w 0x1732164c6110b1e 0x12c45f886510cde 0x17362c783cb09aa 0x1a162c782c90d09) (w 0x290c2e6897316e1 0xb245f6858f07de 0x193c3068b708b9b 0x20a2327c58f079a)) (q (w 0x86c161870f8d36 0x17e45f682691086 0x1ed62c784d50796 0x1894237846b003d) (w 0x1d7c5008a3f0f52 0x4d43f1851109ce 0x194412184a109ae 0x181c335883d0bc2))) (q (q (w 0x131429e87b50d56 0x16ec01380310c9e 0x17344188b5107e2 0x18fc41b882d0d0a) (w 0x184441783cf0b1e 0xb245f685fb1082 0x19bc335821a803f 0x86e1e584b50ca2)) (q (w 0x1d14282850f0e69 0x28645008c0909ce 0x1f1423a86250f2e 0x2dc411f84a10152) (w 0x1114306883d0bc2 0xf3421a8c07089a 0x16ec3c880270436 0x20b44188b5107e2))))) (q (q (q (q (w 0x20bc1e785e3106e 0x9a42fd88410c22 0x163c16485f917da 0x173210dc01f0a86) (w 0x7c10d8a8d00b2 0x7e2c782c90bf2 0x12fc32886b316e1 0x1f8c2888a028437)) (q (w 0x128418180c3026a 0x209c24082cb0cae 0x1ef411b8219042e 0x17e45f682690cda) (w 0x120211fc6590b1e 0x280c413821d072e 0x30c09a87e30a22 0x2dc44db84a10606))) (q (q (w 0x86c1ab8659047e 0x30ac41886850e7a 0x10041f183e7080a 0xb245f6801f0792) (w 0x1ef200fc58f1082 0x2fb42fc82691692 0xf1c20083e70862 0x19a433386110b1e)) (q (w 0x17444bb421b803e 0x29245a8861b17da 0x163c521821b079a 0x7c33486670c22) (w 0x16cc0198a408437 0x2fb413487bd0ba2 0x192a11fc01f0b1e 0xf3430d823f0846)))) (q (q (q (w 0x163c00f86690cce 0xf9c4d9870e847f 0x163c10d8657047e 0xb041a8421b9086) (w 0x292211fc58f0ca6 0xe7434784810a7a 0x194c06782cd05fa 0xd42164c58f0ca2)) (q (w 0xf9c11f82c9058e 0x194c52180cf0e7a 0x18442c7821b0ca2 0x270c50b421b803e) (w 0xb045a687bd0c1e 0x163c332834f0ca6 0x10b45078650847f 0x86c12685f30bf2))) (q (q (w 0xb262c7801f047e 0xf34615821d1049 0x93430d82c90cce 0x86c1608b4d0f7a) (w 0xb262c7801f047e 0x173c181c39916e5 0x27ac30d83cd0802 0x163c3338669059a)) (q (w 0x8fc10d800b000a 0xb241a882c9003e 0x10c2164c01f0b1e 0x17e430d83cd07c6) (w 0x8fc10d80050c22 0xb2426a8657003e 0x8fc10d86770b1e 0x172c1e6401f803e))))))))) (q (q (q (q (q (q (q (q (w 0xf1c2fe421b8c12 0x19a4336821b0bc2 0x1ef4160865309aa 0x9441268bed0e26) (w 0x16e411c800500ba 0x8fe00f89790b1e 0xb0c39e821f04a9 0x9363288653019e)) (q (w 0x19b4421869b1351 0x163c2dc8209049a 0x8e44f9823f003e 0x7c4bc858f0b72) (w 0x87c52789b4847f 0x194c1618829104a 0x183c3de866d0ca2 0x7c4bc85b90472))) (q (q (w 0x163c11f85f30bf2 0x8741cc82cc849b 0x194c10ec8250412 0x8e42f083c90cf2) (w 0x82400f89790b72 0x17cc126861b0c3a 0x1352160c58f047e 0xb042e783cd043a)) (q (w 0x7c2dc89790c3a 0x163c11f861b0be6 0x2b0c10d421d849a 0x17cc00f8979043a) (w 0x135210ec58f047e 0x17fc10d87bd058a 0x7c4bc85b90472 0x8742c7823f0be6)))) (q (q (q (w 0xf2433382de849b 0x2dc42e783cc8583 0x19443de860f0582 0x16e411c80cf058a) (w 0x186c2f9801f12f2 0x93410e858f047e 0x1ef43078678843b 0x824336861c8583)) (q (w 0x13541e685cf0582 0x186c126821d0ca6 0x16e411c823f0be6 0x7e2c7801f12f2) (w 0x118210ec30909f9 0x1a6c421423f884e 0x14443f4424d9052 0x10242f042c1917a))) (q (q (w 0x1fbc28688ec8587 0x13dc20189d0858b 0xb7e28588d48593 0xc261e3853113c1) (w 0x2e5200fc01f107d 0x100c3494351834e 0x73441a43f189ee 0x192218c9b10f8a)) (q (w 0xaa4253446b80a2 0x2a842c4446f8546 0x141606e8138898b 0x277a287c39310d9) (w 0x62a2e6c361038a 0x141409982e9033a 0x148c2e1419d81ba 0x3fc081884a8b87))))) (q (q (q (q (w 0x17fe1c8850e8ba3 0x19022e0c0830b81 0x10c427743238646 0x41608285d089df) (w 0x190a2e8c00f0f65 0x120c0a346118c8a 0x179e20385e68c83 0xfc20ecc40703b1)) (q (w 0x73c0ce43f18a52 0x73e0e583f4833b 0xfd649281ad103d 0x190e26a86790ca5) (w 0x5c2322c02910c1 0x2202325c005000e 0x163c5a7464f8542 0x109c356466f92f2))) (q (q (w 0xcc2d685d88cef 0x23ec23987de8067 0x17413482588b5b 0x10f421745d98bda) (w 0x23ec1e989388cf3 0x17c402e82548d0b 0xbbc346470f8be6 0x1f5c23a88f08e6b)) (q (w 0x17cc30d861c8e8b 0x24d42de89468f23 0x1ed641185b88f67 0x5ca109c2130d05) (w 0x11340324173818a 0x19d633a86da889b 0x24006800f03f5 0x1bee37d87248f7b)))) (q (q (q (w 0x2662ee84090131 0x10a392c5bd0cfd 0x12e43284043811e 0x209625c8b069047) (w 0x218609f813d0d95 0x2a623adc42d0eb5 0x25ce27d84ff0802 0x2fea4bbc4150a9d)) (q (w 0x109c59449a987a6 0x26ce15e82f69363 0x26de19083250f79 0x277e02c805d1519) (w 0x3c00680090021 0x3c00481f693c3 0x34004885693d7 0x1ad431a4857801e))) (q (q (w 0x255c31d46b58d1a 0xaac2eb89f38d26 0x184c4be86389407 0x1a3a507c671079a) (w 0x27cc2ea8a0f0102 0x18bc34640818726 0x50440949f38d76 0x26be0c989af141f)) (q (w 0xe4c51589f30101 0x20604082a51406 0xe144f9c3931709 0x1a32501c0810702) (w 0x54c5074a2b8cca 0xaac2eb86b4941f 0x27ca040c0811406 0x204198832b0c2a)))))) (q (q (q (q (q (w 0xdce1b986ba8557 0x204198832b13e5 0x27ce5548b068d6b 0x20431a86870db5) (w 0xaac35a8385054a 0x1a8434e88b68103 0x3ec07587f08557 0x3c004885e8c6b)) (q (w 0x6fc3e04687801a 0x54c40146b58386 0x50c404414d829a 0x20a407688ac9407) (w 0x3b44494a418fd2 0x1f5a521c6350fce 0x1d5a522c1af0366 0x122c31d4757801e))) (q (q (w 0x1cde25c87369493 0x293e201840d1299 0x29661ff84071299 0x31c0fc84290591) (w 0x20944a686550b56 0xf3425584dd1586 0x2b6c39b8a8d149e 0x3ec17c45ab8972)) (q (w 0xc540d883a894c3 0xcb4190811694c7 0xaca537c00b000a 0xcd442b42b38476) (w 0xf4c22c4a77865a 0x29f63998bd294f3 0x171c543c4bb0f49 0x2a4e21685f89513)))) (q (q (q (w 0x62a54ac21f16a5 0x10a42304a9980be 0x54435e4a9d80ee 0x2ac602c81709553) (w 0x2ace30484210be9 0x2af630484230be9 0x1624566c56512cd 0x2b662b4853115a3)) (q (w 0x22b23e9c7d31022 0x1f4c47f4adf8d36 0x6940dc81b50356 0x10923e9c1b10fe2) (w 0x135426044258526 0x83417d4ae58cae 0x19a4195868e95d3 0x2bf64b3858895d7))) (q (q (w 0x2f2a57fc0f70d79 0x160a584c61517c6 0x196452a4b0d88f2 0x240e352890294ab) (w 0x1584587c6a711f9 0x2b7c48488ad162f 0x257c1a381909633 0x1bbc1a18ab49637)) (q (w 0x2c6c17b4ab58322 0x2c862aa8b0e963f 0x11c266843b14a1 0x160c2c080f301ee) (w 0x2be40c9817d02f6 0x1cc44af86e713b2 0x11e0a087290e56 0xc2c504853b0d1d))))) (q (q (q (q (w 0x282c1fb80470752 0x240446d88ff161e 0xd84418889310b2 0x23fa21dcb21118a) (w 0x216448088db008e 0x25bc33f83fd1642 0x28244fb83a90e5a 0x10ec32c8665120e)) (q (w 0x20c456f89091126 0x22b458c881106c2 0x257c1a84047918a 0x1ca453143fd8282) (w 0x20443f8836107fa 0x2c6402388c51062 0x2412023c893115a 0x10ee45683fd8d42))) (q (q (w 0x241217ac20d05e9 0x224c45682bd008e 0x3cc07b87b6808f 0x9740248af903de) (w 0x1b9c1a4817d0d4a 0x1ca4395895f0e46 0x157458740498282 0xff4332868f133a)) (q (w 0x23141d4830b1412 0x9762ea888082fb 0x2c5c408804902f9 0x20c4449885911b6) (w 0xd8458b88108093 0x29ca024c8c50092 0xc5458b881106c2 0x11c02487f11486)))) (q (q (q (w 0x2b7c4848893115a 0x20c43e98831118a 0x1182023c3a1118a 0x11a024c959093e) (w 0x28f459d40478726 0x53c554417d8c72 0x127e0798afe87fb 0x13362c48569154d)) (q (w 0xd3a023c04710ed 0x181c31c472b8b1e 0x1fc652188308f6f 0x1b120bec4d902f9) (w 0x12fc1664811893e 0xe7402348598ca2 0x164356489390ee 0x17d247fc5f914d2))) (q (q (w 0x1c2a480c26504da 0x185e31c863b0c2e 0x185c248c4911329 0xbb417486ba8e17) (w 0x28ac2068bca920f 0x103434749098e02 0x28262c78bf4932b 0x171a528c49714f5)) (q (w 0x171e33f86830996 0x2aa62e584970c75 0x21da56fca511795 0x201a418c8310742) (w 0x2a1415f4877862e 0x2bfe272888c950b 0xdd61ba8379094d 0x552060c0c10269))))))) (q (q (q (q (q (q (w 0x13b209ac6c30dca 0x2a120aac3bb077e 0xeb21bcc1f10172 0x281459e46e5851e) (w 0x1bec1b84a0581f6 0x1bee50084da86e3 0x21f43e884710fb1 0x21f634b88a48fb3)) (q (w 0x1a3426c840d0a7d 0xab431d453f8d1e 0x1ffc1aa87e6950b 0x1ffc54087ea86ab) (w 0x290c07887e28fff 0x344f54a8189be 0x19cc196868e93d7 0x2c5e56b8b2c961f))) (q (q (w 0xdde1bd83770d0d 0x1a1e15382ad0ba1 0x2c66479869d11ed 0x2c863ee83170f91) (w 0x2afe4cb8abf1625 0x42e238810b132d 0xea439f83670d99 0x82e05e820a9647)) (q (w 0x1a4a593c69b1231 0x3ec44a4b298b92 0xb9c2e848fd91fa 0x2cb60a9888a9657) (w 0x23da597c6710d1d 0x3740984b398d42 0x2c9e3538b26967f 0x2d163078389129d)))) (q (q (q (w 0x2d2e1dd83bd168d 0x227a5a6c72917c9 0x7343e14b4f932e 0x28044d44b53838a) (w 0x142c34149a99432 0x21dc40e4b57862e 0x224418b88f890ef 0x2d6e06f813896b3)) (q (w 0x2d761c483870f75 0x1a325afc1c5101d 0x6b44054b618cd2 0x2d9e35088a696c7) (w 0x24ea5b4c69b114d 0x24ee15588bb0d4a 0x23ce45586a511e5 0x22d445c87251179))) (q (q (w 0xe141c087bc8e4b 0x22f4352893c96d7 0x20ec3528828927b 0x2dbe351890e96db) (w 0x22da5b9c5d115c9 0x1a5c45f4b758d36 0xfd442146978d4a 0x222c352889c87eb)) (q (w 0x279659389e496f3 0x21aa4dac9b51051 0x25225bdc7bb0d36 0x22ea5bfc6a10d36) (w 0x2e0e5bf88bf0d2a 0x234258bc1ad162d 0x22ea3fdc7fb0396 0x1faa5c2c69f0d4e))))) (q (q (q (q (w 0x24525c3c1b90366 0x2e165c288af0d42 0x2e260dc81cb0fc5 0x2e2e3f986a70fd1) (w 0x2e3644a86a71115 0x2dce00787bd16e5 0x3c006800910b9 0x6cc0d687e0971f)) (q (w 0x1f8c0df88029723 0xf4c4994b919722 0x2e5628d88bc9727 0x1ad43f081c90f85) (w 0x2e565ca87e88d6b 0x2e5e0db81c90fc5 0x2e5c3e281b30f81 0x77415183b8972f))) (q (q (w 0x2dd634b8b7483bb 0x28525ccc4270901 0x181c3874b9b8ba2 0x44c4fe89648e1f) (w 0x1a5c5ba893e973b 0x22d43528930927f 0x7761c181dc973f 0x22b21c1c3e909f9)) (q (w 0xe1430149039206 0x22ac35388ee8c07 0x2b4e56988b8974b 0x20245d3c143115d) (w 0x2be44b288129753 0x1fa428688ac975b 0x2ece0b48736975f 0x2dd2139c2730899)))) (q (q (q (w 0xbc4540444d8d56 0xdf61be8b5c9503 0x97233ac2090ce9 0x75c56c425d8792) (w 0x7c60f882ba95b3 0x89a15dc2a70e15 0x11cc22b4227838a 0x2d7613489ea8e17)) (q (w 0x2dd645a83d31155 0x2ed63ed86a10f95 0x2ede3fe86a10fd1 0x2ee63fc86a50fd1) (w 0x2eee3e586a70fa9 0x207a5e0c0ed15f1 0x2be25e1c843034e 0x14c42c44bc5834e))) (q (q (w 0x2f2623a8a78978f 0x22c25e7c15511b5 0x22c2456c8ad0a16 0x1182109c8bd0426) (w 0x274213cc5f504f2 0x2f4625c85531542 0x123c4b38aa1156d 0x22d4353890e891f)) (q (w 0x1ef42e88652956f 0x1bac4c54bd58c06 0x26964d288288dd7 0x1eee3dd86a10ead) (w 0x2f6e45886a11241 0x2f764a086a11171 0x22f25f2c6a11179 0x1a9448e4beb915a)))))) (q (q (q (q (q (w 0x7da5fac8b117df 0xf3c5a14bf9818a 0x17062e0846297f7 0x20aa3c8c1f70f21) (w 0x1f325c4cb871712 0x72c3f441c98392 0x1a8c4634bff914e 0x2a660eb8a989803)) (q (w 0x30162a784a10465 0x22aa06ac07701a9 0x7243f54b399672 0x213c353885c8393) (w 0x2d8e5b1882a9817 0x62a549c2511525 0x1a9c4634c0d83ae 0xe740014c0f914e))) (q (q (w 0x7140dc88029823 0x20ba5b1cb631827 0x1cf260bc8c30372 0x303a60dc8530372) (w 0x1a9c4894c1f8372 0x1743314c239172 0x198e01e80a880bb 0xf3218ec31d0dc9)) (q (w 0x99c33a46e590ca 0x190a33ac70f14da 0x7dc10181f914da 0x11042ef420383f6) (w 0x190e5be845f078e 0x198e3ed86630ff9 0x2dd2423c8471185 0xa342c6850d36)))) (q (q (q (w 0x33432b48658742 0x72c3e040cd8196 0x307c4da4b75839a 0x1b943bf89c8983f) (w 0x202c0e187cc984b 0x122c54e41c396a6 0x43e0878736953b 0x4ca613c1b10fdd)) (q (w 0x7ec3a044d789ae 0x26e1f4809b0c9a 0xa614c4af08f5 0x2a043f84c2d8726) (w 0x9ec01282228fe3 0x18ec2db84131472 0x10fc1d74a818b96 0x17412a4c2f93da))) (q (q (w 0x49c38085769863 0x52435e412783b6 0x8043c84145828a 0x8061f284f88293) (w 0x8fa0a4c1fb0291 0x1d844a6419b8336 0x2b3c55686528aef 0x109445c47918d1e)) (q (w 0x13da619c7cb1156 0x1b441d34c3587fe 0x94e12981f68da3 0x4cc09b82eb01c1) (w 0x30de3ff888c81c3 0x30e6016802909f9 0x1f0e0da81ab0f85 0x2e5c3fa8a451069))))) (q (q (q (q (w 0x2e5e60b88f0948b 0x247648e81b9119d 0x231a60bc1b9118d 0x20ca61dc7d5039a) (w 0x247441d4c17982e 0x20cc0d588129077 0x1fac0d3882a923b 0x6c43f04c3d9016)) (q (w 0x1c5e38b88c68fc3 0x258a61fcc2d11ad 0x2d524b1ca6301d6 0x71c3eb4c418cd2) (w 0x262a5bacb750fea 0x225238dc4730e36 0xa9c5c74c43873a 0x110c42a4c45855a))) (q (q (w 0x110c22485de90ab 0x10fc4808854988f 0x312e24a85889893 0x2252180c0c70601) (w 0x30e45b24c4d9822 0x1f860d587e096cb 0x313e47784711225 0x26aa523c495148d)) (q (w 0x110c31949ab87ca 0x20540d5883498a3 0x195a629cb631192 0x315627d86c1018e) (w 0x64262bc33f1221 0xa8455449fb93f6 0x364080813298b3 0xf341cf871898b7)))) (q (q (q (w 0x4442248bf10742 0x171a088c3110b1e 0x2fc42b847198f4a 0x1e96188858f0892) (w 0x291c4af898b1775 0x258c1d48b8b0e52 0x283c626833f062e 0x204c1b088651066)) (q (w 0x231c48589f10ad6 0x2c9c35388ef122e 0x128e1e384a298bb 0x276461289971225) (w 0xea43f98731020e 0x22541b08317039e 0x23bc48b88c71026 0x15c4221839f0d4e))) (q (q (w 0x1e9425189d109a6 0x31742bd8b2718ae 0x19c01c8ad498bf 0x1b5427e89af07e6) (w 0x16fc3ba828901c6 0x11c44cb85bd0216 0x2eec3f986e51226 0xd84507871b039e)) (q (w 0x231c409890f1066 0x317c35388ef122e 0x274426985710886 0x2c9c19f87a50946) (w 0xfce62e857b18ae 0x61452582b3015d 0x25d444a471b826e 0x83410e877501c6)))))))) (q (q (q (q (q (q (q (w 0x30ac4cb82b509fa 0x2f2c489865307c6 0x1a9c30386b311de 0x87659383110b1e) (w 0x25d641784711079 0x31144e7806b1775 0x13f41ad838701c6 0x2745f083d10512)) (q (w 0x2b5647786070836 0xea418dc31b0d89 0x38c2df834507fa 0x2d0c1e783d709fa) (w 0x18942fd83530b16 0x257451f8291051a 0x1da43b7810b0e66 0x11c44cb85bd0eea))) (q (q (w 0x243c4198ad51226 0x216c4778917118e 0x2f2c35388dd121a 0x874593856f067e) (w 0x315c62e83f310ca 0xfce103838a843b 0x204c4b381c10fa9 0x242c2b1856b0b12)) (q (w 0x8740d286a7118e 0x21945b143fd964e 0x722312c3fd043a 0x8f4156813916ea) (w 0x61c1c487bd0476 0x106c04e83d1070e 0x6943038353079a 0x61e2b6856f0af6)))) (q (q (q (w 0x20142e8803f0a09 0x13bc5c489790472 0x16e430786b30ca6 0xc442c7811107c6) (w 0x4ca088c57b034a 0xe841cf89b90e36 0x30ec60b8107007e 0x61c5e586a70e2e)) (q (w 0x315c59383fd0c4a 0x27020c3c21d034a 0x199451441c99822 0xd845d18af8843b) (w 0x231c4098833047b 0x38c0d281990d4e 0x27c4204877f016e 0x1c0418586650d16))) (q (q (w 0xba4138838a855b 0xab42518767003a 0x134c3808665067e 0xff6353890a855b) (w 0x1dd439983450751 0x20cc23889970b7e 0x1a9c47788c71226 0x1416071830b07fa)) (q (w 0xc9c1a78b450f79 0x14141fe8b89065a 0x2f2c2ea877f10ca 0x87416482ad0ad6) (w 0x1a2c567870118ae 0x30b459381870cca 0x79e0f38c4a830f 0x181c1e8841b0799))))) (q (q (q (q (w 0xf4629189f0855b 0x231c44a831712e1 0xe7462986a7122e 0x11244ab85010742) (w 0x230a1fec4d90ae2 0x1e94623450596be 0xff400145238946 0xff6593818707a2)) (q (w 0xff42b784f31221 0xff60c38b27067e 0x1ccc1d483171885 0xd842c087750006) (w 0x231c4858813038a 0x2c9c1e886a7122e 0x2442312c1870a02 0xc7c4bf890f145a))) (q (q (w 0x25ec23887170fe6 0x231c48589131796 0x15bc35388ef122e 0xcfc1fe86250ad6) (w 0xeb218fc187164e 0x30b418f43fd86aa 0x189623887fa863f 0x1c5e2c0857f0a0a)) (q (w 0xa242b8844302f9 0x140440981bf1322 0x13643b3835b1216 0x1fcc2928b270cca) (w 0x231c0c3831f0a5a 0x2f4c18a8c4c8e37 0x1c6c38b87750e66 0x1fcc1ad8501118e)))) (q (q (q (w 0x1d9c353890b0a5a 0x1494593866509b2 0x5ea38bc187063e 0x302406983d7028a) (w 0x1e343c787430df2 0x2c4c08582630b36 0x1ba450c8a3f0b76 0x1dd43b4876f1456)) (q (w 0x11c44cb82290662 0x180c1c08913171e 0x243c0df87170102 0x23bc48587f31026) (w 0x1a9c46e890d10b6 0x15c43b3843506b6 0x149426c86ab0f4a 0xc7c2968b270cca))) (q (q (w 0x2f2c62b85e3030e 0x2c9c0c3831f0a52 0x1f8c0de8802828b 0x235a0c3cc3d0fc2) (w 0x2dda18fc81f0356 0x87c2dc438188e6 0x95c1ac43d787de 0xd660db838084af)) (q (w 0xe06001839913c9 0x16e626984d913a1 0x22ba301c4dd155d 0x27ea38bc8b70d46) (w 0x30ac27e820d01c6 0x1f2a38dc58f07c6 0xa8407189cf00d6 0x274612835b0512)))))) (q (q (q (q (q (w 0x20a44558ab9055a 0x1b3438c47438742 0xdac1b3896f041e 0x258c38cc6ef13f6) (w 0x6ac18b835101d6 0x1f2c3758c328edf 0x16f43b787e9148e 0x1c6c45a87431172)) (q (w 0xe8441481430356 0x22bc42686ab0c7e 0x22f418b88b31156 0x229c404888b0006) (w 0x2a44af8b4c8dd7 0x30e40a1835104e6 0x7a4414894f14de 0x6641db8337022e))) (q (q (w 0x12f40d281270fd2 0x104420482c9016e 0x2b2c345830b0efe 0x1bac33285870e02) (w 0x159c44588af114e 0x20241e889f10ac6 0x5141c087170ad6 0xc5453e4199985a)) (q (w 0x1d9c3f4877506b6 0x140426c852d0b02 0x7a64588809038a 0x144c28b87331645) (w 0x84c3ba828d0522 0x22e42de89970216 0x22ac42684350a46 0x71445e88a91166)))) (q (q (q (w 0x1e9445a88b11012 0x15c2109c1450702 0x128c3d282130b72 0xc5c48881990702) (w 0x51445e888b114e 0x22e42dd8abe8427 0x2f642fd811112f2 0x22ac1888a2d07c6)) (q (w 0x4461c081451796 0x2741d1829b06f9 0xb741b84273855a 0x1ccc4b783a90e4a) (w 0x1dd43b6828d0522 0x22e42de89970216 0x1aac41481b904e6 0xc5c45988ab109a))) (q (q (w 0x5d445e888b114e 0x2f2c2b68865116a 0x84c08883810ade 0x5140cc88b11222) (w 0x1b4c3db4111985a 0xe2c1d4826b0e62 0x181c4a7890706b6 0x7143808aaf0616)) (q (w 0x22c4251880903d2 0x22e20f4c8a70cca 0x17542fd8bff157e 0x1a2c483832d0b76) (w 0x1d9456587bd0e02 0x7a42b78bcb168a 0xd3c33288b11116 0x34c0bd41e98e56))))) (q (q (q (q (w 0x1e3c35e86f90296 0x98c2cd82110f1a 0x16ec08580410b4a 0x34411483311456) (w 0x2dac0df86e912ba 0x10d43ba876906b6 0x1d942bf87670fd2 0x2abc28084d90a5a)) (q (w 0x213435584a31012 0x199445488b3115e 0x22e423888b50b16 0x2f52068c8b10102) (w 0x2f2c56589090656 0xd3c39581e901a2 0x24442f181110cca 0x514455888b0332))) (q (q (w 0x1622068c7ab0702 0x28d2069c49503a6 0x21d2085c06b0526 0xe6443641118732) (w 0x200c0e087c4828b 0x5ee28288f08297 0x66644b81b9104d 0x7a63fc86a30fe5)) (q (w 0x2e6a109c3071129 0x304406842298f7a 0x52e3e1814a81a3 0xa24033820d050d) (w 0x1c841d6819505f2 0xae2131c7330daa 0xe4c44242738bae 0x209a15cc8d3055b)))) (q (q (q (w 0x139a183ca430fe2 0xa9430b43718b3a 0x19a411d8b7286fb 0x1754136868b0d26) (w 0xa1c0c25d028e 0x240431c43d18532 0x2ab432a44958c16 0x148e33384d30d1e)) (q (w 0x13b20e9c1d30fbd 0x2a9c1c0456f93fa 0x159c2aa8ab913e2 0x17544f843818ac6) (w 0x19941c085250d16 0x2244315882e8703 0x18b41a9452591da 0x25945014353891a))) (q (q (w 0xe44023448d8322 0x167603581948b37 0x20fa20fc41f13d9 0xe8444245a58742) (w 0x146439f4617907e 0xbb419b45158a2a 0x22841ce888485db 0x1b4e51087ac8a33)) (q (w 0x64a374c9dd0759 0x19c45aa46eb8282 0x1e741368aec8df3 0x47c059819084db) (w 0x6e430b40b381ca 0x1c6e4ab81388e2f 0x2ba15cc7170571 0x185a38bc13312ae))))))) (q (w 0x248456c881b0356 0xae615688d30572 0xae43ed81b50c2d 0x169215cc2ad11a6) (w 0x234c15c87fd0362 0x65215cc885055a 0x286c22c45a58daa 0x30bc4710b0a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,174),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(11,1139547609419415733),(14,14161633480),(15,1058472916629209118),(25,128106460790951),(27,1085496717980852429),(29,65289410570967669760229511),(32,34156139369260888915304480),(33,1040445326933483655),(35,117660227911766),(36,8855446075510126411918),(39,14698479773),(45,114363102093451),(46,114363102224523),(56,136904768684089),(62,968388282986668167),(64,139104932995265),(66,9335137998014946812064),(69,864778549227216960),(72,8966104026902922125513),(76,8855486620551492485288),(77,8523368657784717525126),(78,1139543212648112304),(79,9335174030106943537182),(80,1040449725315375251),(89,708186330525489717430808944659),(91,1139547610023592096),(96,65288783467237556555505800),(102,133605830647955),(104,133605294268622),(105,1013428676904345745),(106,1058460275534078091),(109,9150666051479267909830),(112,534854175943384603354314457224),(115,36574286156395326617550880),(116,1121523315976560841),(119,16443343048),(126,130306356682952),(130,716156463526002742),(133,279798327561762279809043578897),(135,8966104026351018393747),(136,13825957966),(137,12618090910408166268950),(138,309521584070535900715876286496),(140,963870386017198219),(147,5050921698178479737003526222717079),(154,1825580289944514897476308764278790),(162,12550848566),(163,1121528814205796553),(164,9298240006262598221958),(165,711654512695713825),(166,711654509138894875),(170,188022327369750),(174,707150362641645626),(176,1121529913046376658),(185,8043492070650799120522),(188,8966090515553747280019),(189,8265069192108703334433),(190,132505715474608),(195,864778000343957537),(204,8264961087019841667105),(205,8670956117324985540767),(206,65288672696703320975310984),(207,851282596369686674),(208,1139544312226742453),(225,864776900026572833),(228,102266997989522),(231,544988885588344857),(233,9298172411587129737232),(234,1135039063265132746),(236,9335137988668561154249),(238,869295894763380881),(240,454634856505781752285016908601761049657410),(243,1013428676904624273),(244,128657491427352),(247,1342130966025822218),(248,2028404386284037923462673126735878),(249,194621209395299),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(255,14905419600110310195234),(256,7969961829224621981831),(257,74962367019223544285446278),(261,4316911943906366947368),(265,128657491673142),(266,1324114368224616454),(269,8892398125847945208020),(270,9335174031210683621561),(272,1085495067773894856),(273,819750800968704134),(274,1035927981128999046),(275,4612122915974116999197),(276,9335174031206992150696),(278,25942769221037435847080815516898551768567796441114),(281,3579064714901120614422),(286,19647221536757595215470614),(287,1058466322915647630),(291,1044962122311327951),(293,8486479672687237652682),(294,138550948642846),(297,1058448728246075526),(298,837765199746654346),(299,579412764798963876194101182602),(300,1053944578930204810),(302,1121528813467541680),(304,6715331001493094449206),(305,8782716688776668839248514517295126),(310,1121528813870252205),(312,129206173802669),(313,1121528812863496361),(316,71335294263840300300902575),(334,869294795520090166),(341,15704998003),(342,16241926258),(343,1139547610829095128),(345,8855301948225745174700),(348,16241279009),(349,1121528812594897041),(351,11289920815357093109778),(352,9150422813659485626426),(353,1117024664621293736),(354,7896134288640320413774),(356,8597218685024632193230),(358,837769598330101906),(363,1013428126947156118),(364,36574175493945280184918033),(367,9150449805020680085568),(370,282282369181081207639739269186),(374,9039769388963176186008),(377,1058460275534569670),(378,1396207697464320050),(384,102266997989527),(385,75264192600716640590979254),(386,819742553087795254),(387,963870386419859479),(388,1085491218744606873),(392,8966180598543021719758),(397,960678044181140015910979174434),(398,11806461178465904492561),(399,9298023790048297885727),(401,869296444452053046),(413,1116998273120780440),(414,8634058125027579117706),(421,1062978718233125003),(422,8633895950355312517174),(423,9335174031210683580598),(424,10551785325185745502233),(425,596758131924656327539518218446),(426,1116992773347090489),(427,9003105606939157643476),(428,436892599530545169),(434,7084252354570109820987),(440,31435871780660690543067206),(441,1139544861982597307),(442,6973711533059362496566),(443,9335061411529963667552),(444,282270278373146871828672757766),(446,9187564032779745763501),(447,7121294492848293650486),(448,1139547611231822049),(449,1040450275608486038),(471,70730683825120790760251596),(474,1094503917571096746),(475,75264635255000071962632344),(482,14794739153262386675778),(488,16174686381),(490,132505379938511),(491,1040455773166362759),(492,1085485721589465289),(493,102266796220470),(496,1085481323139809415),(504,1121514518809747640),(505,7084401006900166336668),(506,9298167906338033598497),(510,96723215973969593341706272),(523,40546382714877364928629657437309501462),(525,9335137998014275797193),(526,12175328519691929477130),(527,8523382168583667310797),(530,13577312602188029632529),(536,1008893187613794337),(537,123615100291544634567647238),(540,13245271208861257801798),(541,133055269781590),(550,15704998013),(552,8560329705972183711912),(553,15101132957),(565,918845935957803149),(567,7121262966551994310710),(573,123709286916303),(575,86441553801713007995387935),(576,8670987639222433071242),(578,1058459725644292241),(582,86445058993852977741291542),(583,1013428127685329041),(584,132505379938449),(586,1085496716772851885),(590,1008921229322158224),(591,117570471175457090184601610),(593,123159933690012),(595,819754099772031030),(596,1044962120431968431),(597,14564286664),(598,12470512453668838203410),(601,118211795427475),(605,123616834470152191827386402),(610,1013428127618662560),(612,8671005660219488985293),(614,1121520016233332893),(616,977399330801049742),(618,133605831123122),(619,65289853522512868277403784),(621,12617969311018801094687),(626,10551929453568162258958),(631,1008911880251637793),(633,1139543212648243404),(642,7600923335265207566369),(647,12953501750),(650,123314123386405014953541657),(652,16241279030),(655,133604757094517),(657,616567589777613777750614933656),(658,4340945741489597362302450498011150),(663,972895730972352647),(664,123709622419609),(665,12215115830),(670,1094503917571219669),(671,9187577550176100221080),(672,932356186829086859),(675,1589806406348177440),(695,1292580927314640918),(697,75264598447103960252350638),(698,981904030141407378),(699,73450766923757856256327884),(702,36574286156377732552261664),(707,9187573052624927908041),(710,12214255646),(712,15705358563),(713,16242229475),(714,16242262243),(717,117660697706582),(718,10551893412126692392977),(722,1950076232918024206),(724,9335174029561080512725),(725,1094502817254269082),(726,9298086833846011830353),(727,124807925784691),(732,1035946126091075784),(735,3579028655864109285398),(736,936862535235289233),(737,123709756743895),(738,3579064702804949336093),(739,931043344219167655751412285492),(742,3579028674007930372125),(744,98968060395688),(745,100059853537310),(748,130305752514731),(751,9150670557827942711496),(754,1121528812326559913),(755,1089990971021205705),(766,76171292834334579537576138),(767,1581110),(768,73450914551754191149842636),(769,9187559539076260077768),(770,601707171482019217629267410998),(776,1819518576525467666),(779,34155733468823776454246414),(780,9335151511563211866284),(781,129207784546474),(784,62871780391747587306209334),(786,72542633411202530060918817),(789,26296202859679909463449614),(794,963853886832238615),(798,8892393620597372199057),(800,1121528814205788361),(801,614091105900292572028834799814),(802,118211594018951),(803,7626953570371634206016490371997718),(805,837756402579759239),(806,972895730300936330),(807,8892375602350840471697),(815,9335169526511208620205),(816,98416425255046),(817,4908858160339018662918310913572880),(823,73450914556265487358607560),(826,626472622208528154501192302766),(827,1058466322848104590),(828,981899631557959818),(834,9298194954326089850951),(835,1085466478256726161),(836,75264598357019869989716118),(843,16912957547),(852,15053101673180065120314),(854,986402131404865678),(856,1040445877025063113),(858,702645114417979425),(859,16645005501),(862,14351864145614343323654),(863,8486466158039661658246),(864,8966135548799832473746),(865,14647012050793696149510),(866,14315123789751604543522),(867,2312442300355490579888528234397714),(868,14942159955973048975366),(869,15089733908562725388294),(870,15089887040847405711394),(871,3449143),(872,1661864000654606384),(873,10588940058398791647246),(874,3547423),(876,1094498968963571890),(877,1139544862318100653),(878,1094498968963571893),(879,3318037),(880,3449113),(881,3547417),(882,76473708761179823500034248),(883,3416349),(884,3579028674007729045536),(885,10551803340134145040398),(889,9187577559523492823249),(890,3514711),(891,14499591230488700059682),(892,9335174030110903435477),(893,15237406969485557424159),(894,14610379815411035881530),(895,3187043),(896,1139547611231617208),(897,1396214294534086678),(899,12618009843415447429145),(900,73450582456316567458594962),(901,12322861933837510909966),(903,76473450479738993033724076),(904,1139543212648243401),(905,8523413684433464967302),(906,3350835),(907,435803256506617749804300730504),(908,118071179614531193319503968690908673177191760875039581545097805846),(909,7711567773113227837576),(910,11437373169657520209951),(912,3547447),(913,3383611),(914,931005871798895159290219675704),(915,80273610948675),(917,9335174031210683621558),(921,3547457),(922,1121523863249158325),(923,1094495120403939478),(924,3318099),(925,14942313105852063088706),(926,711649014735487006),(927,15052993570294320398402),(928,1040455773166624934),(930,8265069165717538734161),(932,65289410746611903719719060),(934,3481935),(935,3514703),(937,3187027),(939,1089970077414260850),(941,1058466323049701515),(942,3449175),(944,1040449725651321031),(946,136903762043084),(947,76473561110659443088392348),(949,11437499272096421175334),(952,13577366650333038239821),(953,2941281),(955,129758144512205),(956,1044962121573064870),(960,132506990280809),(961,59487902321023029766053903818063274063),(964,2271889873848535090615370251567138),(965,8486470663288824971407),(968,616567893005251421378190950552),(969,1121528813870399654),(970,1139537714418933959),(972,138554572750960),(973,138552290164795),(974,1121528814205984976),(975,34155069304946488477171729),(977,4178636939804741314811721683304474),(979,138551350526011),(981,187),(982,12322934001327489499150),(985,9150675058121249792105),(986,8523413693231168536710),(987,1139543212648169648),(988,11806208973589243494429),(989,1089973376486047912),(990,124806650757288),(991,1040450275608510671),(995,864790096045736000),(1001,963817603619627039),(1004,1080977169931051089),(1010,4464634536726706454560),(1023,1116998270905163831),(1032,16616688722534411402086030355577626634),(1041,1099011914909573335),(1042,1094495120471548039),(1048,14362001438),(1053,8634085138376321482785),(1058,1094503917571063974),(1059,8486466157489234174016),(1061,819735405792378934),(1063,837749804301860922),(1065,864771402066083904),(1066,16174915760),(1067,927840490828922958),(1068,604188189753721874775044161715),(1070,981864992377716826),(1071,1008886590141939808),(1072,123615100178952994481725446),(1074,159),(1077,1135006073687965820),(1079,1094503917638443174),(1083,9150404801458388541468),(1084,119861130453138),(1085,1139539913509036205),(1086,138550679789622),(1087,9150566928848098377817),(1088,1085495068646342832),(1089,36574175471427282584936465),(1091,1139543212648366256),(1092,73450730012249808406995078),(1097,14362820694),(1110,8265105217604838694970),(1145,128656686399566),(1150,8043744286519219970071),(1151,8670987648569691422859),(1152,129206173704365),(1153,128657223270486),(1155,139104060121269),(1156,1139547611231355037),(1160,15705260218),(1166,8043492070646436339745),(1181,16242262202),(1182,136355146842232),(1183,16913350842),(1190,1094495120471548102),(1191,1139547611231781052),(1192,435806883542358030672054009992),(1193,12322934001327489499206),(1194,196819561537571),(1195,1777873),(1196,113813011112078),(1197,3579060207452397182998),(1198,3383655),(1199,3383583),(1200,2629919),(1201,19647258425742143007178777),(1203,123709286916241),(1204,932357836364963985),(1205,1067481219825541326),(1206,1292568830941724704),(1207,3449209),(1209,118211594518678),(1210,8855364983771751915550),(1211,120410617364555),(1212,1094503917638443206),(1213,119311441690777),(1214,1139540462124204220),(1215,299615645461932312132019552281),(1216,6775144348107096136484854834585618),(1217,13872496542763753201752),(1218,1589788262728417294),(1219,1589788262728384526),(1220,3088695),(1221,10551893412126692425745),(1222,1085496717980590253),(1223,36574286196931022469922886),(1225,3481959),(1226,1121530463271854264),(1227,1585329197751590944),(1228,8892141388778314014750),(1229,977397681265098894),(1230,136903761952921),(1231,116562259992721),(1232,65289410570967669760229521),(1233,1121528814205984944),(1234,133053390503966),(1235,1139543211574436047),(1236,562165413741641321675455296180960576946210),(1237,968386083560824967),(1238,14631256171),(1239,86446239585456102966550542),(1240,71032878391039350506381512),(1241,11437499272096421175318),(1242,119859250970654),(1243,1121521114201645228),(1245,1139547610761617589),(1246,72846340956976084891861126),(1247,9335174030111171870889),(1249,139104596893867),(1250,986393879832690752),(1251,864759304619245632),(1252,1139543212648366288),(1253,1139547611231568050),(1254,1139543212648317130),(1256,8486475169637500305608),(1257,1085491219751624864),(1258,1121530463808848073),(1259,128657491476510),(1260,3514721),(1261,2892097),(1262,176478126473248),(1263,1094495120404078731),(1264,1053941280395296874),(1265,1008926723591340128),(1266,16913219770),(1267,1134987379708313724),(1268,123709756678351),(1269,98967590625448),(1270,1040449725382910154),(1271,139103322144968),(1272,16980385992),(1273,972895730703859847),(1274,3383607),(1275,36574286084320138514333728),(1276,2629943),(1277,16926990787607296603275286),(1279,26599578080260235488083990),(1280,3383639),(1282,26296202859679909463449626),(1283,2810191),(1284,9335147005214604058805),(1285,16980336840),(1286,9150593984536427307062),(1287,981870484633411611),(1288,9150593972441799458873),(1289,14315123807345938333762),(1290,1139547611231699122),(1291,1094504467595583658),(1292,3383631),(1293,2892111),(1294,139104395993297),(1295,1139547611231748312),(1297,1139547609419653289),(1298,2941271),(1299,1121523865061171353),(1300,9187577560622870356153),(1301,1139547611231748280),(1302,1094503917571219657),(1303,1134992872366907451),(1304,8929061886975671803965),(1305,1139544862318485692),(1307,138553096126494),(1308,132505111175335),(1309,9150670557827942449320),(1310,132505715417264),(1312,7896044219949998620695),(1314,1008893188151312417),(1315,1013428676904296593),(1316,1085495067438088337),(1317,1116998273120780461),(1318,65289669010057027776749704),(1319,1094502817254269129),(1320,1085497268072161425),(1321,2028404384168011861222355525255174),(1322,1693488165703065656),(1323,13872496542762679066649),(1324,1094495120404390089),(1325,936862532081139847),(1326,1135030265561317532),(1327,11806479192865622130720),(1328,11437373169657520111647),(1329,11806208974138932191257),(1330,1139547610493149365),(1331,1058466322848465038),(1332,129207784038539),(1333,13872496541113814548536),(1334,1139543212648317098),(1335,9187311814154826997899),(1336,7084261359569871495198),(1337,19647258430258388293386262),(1338,1139539913509396685),(1339,9187406391946964574286),(1340,12322888959833724805134),(1341,1085497268072218825),(1343,1058466323049865370),(1344,72846304000435343800713398),(1345,12886204480),(1346,1085495067505139857),(1347,112736502093620529255030818),(1348,20605407258874308076646580062158987298),(1349,1013428127551529110),(1350,1094495120404332698),(1351,3449191),(1352,1040449725315760270),(1353,1058470171944280203),(1354,1040455772629491847),(1355,118211594215559),(1356,56825306493165181198278795),(1357,118211594559638),(1358,1085487920612253835),(1359,118211594494102),(1360,123709622509772),(1361,7084401006900703273116),(1362,968389382498336903),(1363,136904298930380),(1364,1085494517279621265),(1365,15101288648),(1367,9187577558973267247304),(1368,6862958997828122402962),(1369,1085496716705767594),(1370,151046518514938761147261861910),(1371,126458468450406),(1372,132506252378321),(1373,123709555318944),(1374,1085496717511073962),(1375,4169450606599229530144),(1376,1094495120471548054),(1377,16309305557),(1378,133605831172309),(1379,1058466322915647686),(1380,1585320400987095065),(1382,123709085163665),(1383,136905573990569),(1384,1013428674152865937),(1385,1080982122230399088),(1387,157786428866592),(1388,123705595469969),(1389,120410617782426),(1390,10551929440923711389721),(1391,9335137998565104918673),(1392,127007620407462),(1393,1099011915513651410),(1394,8966135553199758000274),(1395,11806479192865420607517),(1396,1396207697397170198),(1397,1121529912375124149),(1398,1121528813870252208),(1399,29319698144468883111936022),(1400,1612413468148555846),(1401,7626978365443625745080110658355225),(1402,1292586425275514912),(1403,29319698112917294823981070),(1404,10551803340134145040406),(1405,1040449725517127830),(1406,1013428677642551441),(1407,708159737625585710627062800398),(1408,1589814654229102662),(1409,29319698112943136233275424),(1410,16926990841650492131721238),(1411,118761685926023),(1412,1139543208688459933),(1413,114363102478471),(1414,1585329197751205905),(1415,1139547609419391129),(1416,29319698112917294823981078),(1418,26599578080272879938953242),(1419,29319808829440772280672285),(1420,133056612122702),(1421,15237276345301798739990),(1422,15101239470),(1423,1022632166377712273343293677590),(1424,9150404794861318774800),(1426,1589832798117363792),(1428,1121528813870317752),(1429,134702188298408),(1430,6863008500583537827867),(1431,1139547609419653304),(1432,1085497266327126161),(1433,24181431311140196295327758),(1434,2892087),(1435,29319698004843549425926166),(1436,133054732910670),(1437,15906537672),(1438,10551929453568162258970),(1439,55617266144289887205113992),(1440,9335137998015416770772),(1441,13208413754460270772294),(1442,9335174031210683146397),(1443,23879015370781403396653070),(1444,1121523315976634537),(1445,2914887322415409610766),(1447,106394327382951211756339232),(1448,8560329705974331457736),(1449,702640713217089569),(1450,1121530463808970968),(1451,113643491624268673533354039),(1452,9150512902143969075257),(1453,65289853400915678606860424),(1454,130304208887976),(1456,1121529913448792245),(1457,864778000343506977),(1458,534855084408654759800486330503),(1459,105565599457344),(1460,105565599539264),(1462,128655343992862),(1463,126458467803238),(1464,9298276039463033012434),(1466,1008889889078911009),(1468,128655344189494),(1469,1135009372759752872),(1470,8634058125577939419334),(1471,16913416251),(1472,8966158070098450620623),(1473,16913416378),(1474,16242131130),(1475,864774697848676383),(1476,864778000075071521),(1477,119859250921496),(1478,119859251167286),(1480,711654513232846881),(1481,8855473044873370263623),(1482,9150422813660022513722),(1483,8265069192108837552161),(1484,71032730817082911062605962),(1486,284753715345052498618726211606),(1487,128658297012326),(1488,579425459663930110651060027592),(1489,1292568831210225696),(1490,119860593377358),(1491,8043618117555973234715),(1492,8043618171433854951451),(1493,118761685827607),(1494,86446239585456102966550550),(1495,7896044216647773003834),(1496,76473450479738995181469900),(1497,8966104026349407748235),(1498,133053390389264),(1499,133053390454808),(1500,128655343943704),(1501,119859250855952),(1502,34155991687204313848217632),(1503,13208337187768711700559),(1504,86441406101644783734988825),(1505,9297870667660967288857),(1506,10551803339584254976022),(1507,1013424279059169433),(1508,100949475365900790123339790),(1509,16980181149),(1510,1121529911972421813),(1511,188030850195478),(1512,73450730057292955868840136),(1515,1085494518957547718),(1516,8966203116541158547657),(1517,133055940870240),(1518,133057014612080),(1519,1040450275608436886),(1520,132506990485703),(1521,132506990485680),(1522,136351925076083),(1523,1085495067505336465),(1524,76171477315286115515269330),(1525,9150593984536695742522),(1526,1094504467595583690),(1527,128657893621819),(1528,1139544311555875029),(1529,1139544311555596466),(1530,128657894359136),(1531,8296332496021207130562548075782162),(1532,770200758566076550),(1533,13208765039629923311714),(1534,29319698144455136666443802),(1535,7084387477404552478753),(1536,119859653206080),(1537,1094503917638443079),(1538,542278793642921171429886263318),(1539,1085496717980950733),(1540,827043686533867342118183862342),(1541,981886983147176070),(1542,56825306493165181198278796),(1543,119859653853248),(1544,183),(1545,711654509541597217),(1546,3579064702805016510496),(1548,8892371093253520957623),(1549,58034269170230913495998497),(1550,1139537714016346311),(1551,8043645209531005018145),(1552,8966104026352293486731),(1553,131956026589296),(1555,7600743148397011410975),(1556,8302021239699354034383),(1557,127008761258150),(1558,193),(1559,8634116677871190278351),(1560,7674777882052298899627),(1562,972895731106586825),(1563,9150449851754151936057),(1564,118761685377159),(1567,16912449600),(1568,9187573055923462799541),(1572,132506923409581),(1575,8855419053355559501905),(1576,132506990739661),(1577,1008911880251736097),(1578,73450582442805770187129014),(1580,1085494517279613073),(1581,65289927079803932852248712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0e2038401158d 0x1faa3b7c113118d 0x281c22d477f835e 0x1e3e50588d68f1b) (w 0x11cc2c18a1b0e15 0x65e2b781968f4b 0x2ba3e1c1411409 0x10ba3eac26b04de)) (q (w 0x99c4f547e1887e 0x99e34782e9159e 0x27aa3cac79516f9 0x2e823f8c335065a) (w 0x2bb431d86130baa 0xaba3fcc7b70c72 0xabe50586410baa 0x30da320c0890005))) (q (q (w 0x3044446435586aa 0x20161e88be28ff7 0x1652338c6710de5 0x175c50f8b49137e) (w 0x268c14c88749067 0x19cc41988570c2a 0x3a41e6483f96aa 0x9b43ce87bd0c26)) (q (w 0x20cc339883f07aa 0x1d5a074cb550df2 0x19cc4f0869d8d3a 0x1a4c34586150bca) (w 0x179650f89c90c66 0x2784319ca150d39 0x185430387bd0ba2 0x4234ec5e50bae)))) (q (q (q (w 0x17444f58a6d0c66 0x1ef4007800d0012 0x18e41e885e50bae 0xf4431c40118d3a) (w 0x29bc0b982568c67 0xe643fc89730736 0x181c317876709a6 0xabc5e589f10c26)) (q (w 0x8242f285d51376 0x19cc34782e905c2 0x181c49d41738022 0x19cc347890702e6) (w 0x27c43b341738022 0x282c0b985231796 0x2c3c34782e90642 0x17542eb80110ce6))) (q (q (w 0xdec60740118bca 0x1a9c45841738f8e 0x160c1bb82579216 0x5cc1d4873113b2) (w 0x119c505835b09de 0x4424584870906 0xc2c59783d482e7 0x20520b9c01102e6)) (q (w 0xabe46488b10f72 0x120c4be867107a9 0x287c316894e86ef 0x17962418bca8a47) (w 0x5ce008817306ed 0x440b98a2307a9 0xdde24688ae82e7 0x123633982e90d1d))))) (q (q (q (q (w 0x26ea1bbcbad06ed 0x1b5433983770de6 0x184e23385830eea 0x18b60718a9b060d) (w 0x184c490869f1215 0x134c19683210c5a 0x148c2f28a0b0d1e 0x19cc04f83d5091a)) (q (w 0x13bc24181730412 0x46008848b090e 0x232204fc60712f9 0x420b9c6b516ea) (w 0x1754505401190ca 0x444455448d8d16 0x441ce88748a47 0x1b6c1bd82cc8bcb))) (q (q (w 0x194c5878a77019e 0x1c0433287910ca2 0x21d2067c0110bca 0x23dc35088ab049e) (w 0x2e92127c34f14da 0x241c24687bd06f6 0x26fc3808665129e 0x1794303824f0b26)) (q (w 0x2c62127c0e90022 0x441278591019e 0x44447940cf81d2 0x270c2a485f681d3) (w 0xb1c42b8ba50c1e 0x194c1a783210486 0x1c0450f86650ca2 0x23dc35085228223)))) (q (q (q (w 0x1c72127c0e90222 0x23b4448882f056a 0x293c1ce83a10caa 0x1ca45d2854913ea) (w 0x1ef41d3837b04e2 0x19944a7890706b6 0xeb2163c2430616 0x1ccc2aa856102f6)) (q (w 0x189c1cc87a1174a 0xc2c46182c70bf6 0x143460242c78b76 0x18d40d888ed11e2) (w 0x20bc52785550a96 0xe845d287ef0caa 0xe6453b82e11122 0x183c2f487bd136e))) (q (q (w 0xe9e12185930cca 0xe7432a82b50a49 0x1524527806700fe 0x2e942aa817b0152) (w 0xdec5a2826f04e2 0xe9c4a789070f7a 0xb1c14482930fa2 0x2abc208840910ea)) (q (w 0x287c332830b0486 0x3a412785930e02 0x1fe06788f51186 0x22aa074c58f0221) (w 0x3a447b86a10732 0x3a41cc88f281d3 0x258a03fc07f10ea 0xffc2d840e98362)))))) (q (q (q (q (q (w 0x2d64461411196a2 0x93e0d88adc8487 0x18e2163c1ab101d 0x1f4c41843a78916) (w 0x23141c7859a891b 0xc24229448d891a 0xeb431185848a47 0x25bc39487690d06)) (q (w 0x1cd2292c6ef12be 0x1eac023459b85d2 0x16c61958b60808f 0xbb634582ed0d25) (w 0x291a2f2c99d0e01 0x184e4f885f78a6e 0x1862313c4710b09 0x1e2230cc2090ce6))) (q (q (w 0x76c29142318462 0x148e21f845e83b7 0x2332316c195104d 0x142439f462f9686) (w 0x29ac44d45098a06 0x1ea457946359146 0x260460446718e52 0x26a427383c3094a)) (q (w 0x1a9c3528a191402 0x12961e985850ed2 0x5412f82db14a5 0xeb4059811f045e) (w 0x2aaa00ac1950242 0xa3c18d40b38926 0x4861d583a90516 0x118423184010955)))) (q (q (q (w 0xa2e0f985a2845f 0xea2147c1ab0f71 0x24744634015802a 0x22f418b88a685b7) (w 0x244c0a988b88637 0x279453f893e82a7 0x1a765c388c88927 0x1a7e10286151475)) (q (w 0x1ad64d989f914bd 0x17413485ed04b1 0x131c2564259850e 0x2e12379c4eb09da) (w 0x173237ccb830aaa 0xf7c40d8ac708ce 0x1be450585611242 0x24522e6c8bb170a))) (q (q (w 0xd8c4a485610d4e 0x7fa39ac8bb1462 0xcc12c478986ba 0x29241d3846108c6) (w 0x122c1ce82a10106 0x2742e584a88067 0x206a12cc60717c2 0x27450543a78ac2)) (q (w 0x221412c8a0a8917 0x24ec5c288bb16fe 0x24ec2458b8484b3 0x1c3a254c8bb16fe) (w 0x29b4254826504ee 0x22ec5bf82590b26 0x20440c842599276 0xd74189826580da))))) (q (q (q (q (w 0xeb422b834506be 0x1ccc36a8a190756 0x115e31487a10f2e 0x12a623885551241) (w 0x109c2fd88f708ae 0x17e42f988a1082a 0xa244428277073a 0xae449588e710c6)) (q (w 0xab44698865134a 0x24ec5c282591282 0x2dfa387c8bb16fe 0x2eaa254c8f70952) (w 0xf3c48282f90a52 0x11541e985a11416 0x27d450c89350f66 0xeb42dd87290b66))) (q (q (w 0x1eea2d0c2b9177a 0x282c00b86930bb6 0xc5c3fe8947133a 0x9fc2d0830b062a) (w 0x115c2fd85f30492 0x250449588e710c6 0x24ec5c28a7504b2 0x22141ce88a116fe)) (q (w 0x21944d282ad11a6 0x127a22bc8bb0572 0x9940c945a180da 0xd141af835d0626) (w 0x1ccc36a83ab075a 0x17c42fd86290f42 0x22842548457082a 0x239c4318885073a)))) (q (q (q (w 0x21944d282b91256 0x9644a082ad11a6 0x23dc45d893b170a 0x2a401f81ea84cb) (w 0x158450580650156 0xab443282830aaa 0x2e14549870f14ea 0x22ec5bf893b10f6)) (q (w 0x17842598b5080cb 0x5c0fa8225079a 0x4b4012803f0eae 0x2ac0548663025e) (w 0x1ff45998067050e 0x28c4235814101d2 0x23dc38782b91036 0x17e420a887b1526))) (q (q (w 0xe7445084a900ca 0x26945c28b7f14ea 0xa4c3ed88bb10ca 0x250413288851276) (w 0x158415688d304b2 0x9645d8b7f170a 0x50448280fb0b7d 0x248440d83ff09ee)) (q (w 0x255c2b08a0b0a92 0x269423382b90aaa 0x2dfc4328b85004a 0x1ecc59240659176) (w 0x25ac570868b0b06 0x255c50586b31242 0x17c413f85fb0aaa 0xbc41d180650bf2))))))) (q (q (q (q (q (q (w 0x250415682b910ca 0x2dfc49d8b8504b2 0x146401284671176 0x19621388fe804b) (w 0xa0c096c9591415 0x109c2fc80650902 0x2e1445d8b7f004a 0xa4c2e640259276)) (q (w 0x2dfc09680830fb6 0x250415688d31176 0x109c012859304b2 0x964428b851276) (w 0x1b241a4870d03dd 0x1b403780f303e2 0x257c39181930322 0xab439a88d281e7))) (q (q (w 0x7be0a083a6825f 0x160c0a080f30ed1 0x1584490881b08e2 0x239c431812f0aaa) (w 0x2e145bf86a51256 0xa44146839d1142 0x250401288f7110a 0x269415688d304b2)) (q (w 0x3ce45d82b910ca 0x7c630989971241 0x1f6a132ca9f1415 0x257c4ec898b03e2) (w 0x3a439487310ffa 0x6420f8c2b90756 0x7c2189c6d501c6 0x2284079812f03de)))) (q (q (q (w 0x9447b8885073a 0xab446982591282 0x21945bf89a5170a 0x75c4d040259176) (w 0x4be2b2849a81e7 0x26aa0ebc42712b1 0xe645c241ef878e 0x221c48941f18006)) (q (w 0xab6238897e84b3 0x9662dd85bd04b1 0xd2607d856f09c9 0x11b423482e50b45) (w 0xb963a6899308b2 0x5f21d3ca5d0a9d 0xa642e8445792ae 0x20d40d8869c8533))) (q (q (w 0x1422235cb890fea 0x1dbc462446d8d96 0x1f643a2891e8903 0x207c37588428937) (w 0x1a6c49c44a9917e 0x9240014519916a 0x15be608888a8493 0x16ce28680f109d5)) (q (w 0x118a2e6c0cb03ed 0x20ba21ec465087a 0xe6449d45e1984e 0x142c2c046638006) (w 0x1c36150863a8d3b 0x192638e864909b5 0xa008c7650021 0x23c001470f80f6))))) (q (q (q (q (w 0x229c35288ce8e47 0x142c5f78bea8e6b 0xaba3a2c67b1126 0x158462947579592) (w 0x1e462aa89108edf 0x21945b6479d927e 0x1ece1ca8b6c8f43 0x206237dc4a10df5)) (q (w 0x1eca3e8c8090d4a 0x1ece0e28735035a 0x1ecc3e9c5610fa1 0x1e745fa8911127e) (w 0x1f662aa8bf48f3b 0x202c41581a90f99 0x1eac3ce47db8296 0x194633286508f3b))) (q (q (w 0x2f02067c081019d 0xf242dc47f9834e 0x8c62cc82308b73 0x4ba093c539024d) (w 0x6d4085412f8792 0xd4e24383528217 0x1642097c3cb025d 0x12e436c84ff07de)) (q (w 0x2cf40c8804701c6 0xf2e3ce8c110cc6 0x24fa29cc52d1049 0x82c34045998f56) (w 0xca4004420b89d2 0x21f444e47fd865e 0x204660088ce901f 0x24442aa858117e9)))) (q (q (q (w 0x8ce28582329037 0x20c649386a51165 0x20ce47186a51151 0x1f6241fc50b0fc9) (w 0x16643ce84a10466 0x21945b680fb1222 0x1d12119cc1116f2 0x166426f89110aaa)) (q (w 0x7b41688a528e8b 0x8ac05d804b0036 0xbdc26d84eb04be 0xeb459e84e505f2) (w 0x1ccc36a87211402 0x27dc34087b10f52 0x8cc32a86590e8a 0x20c43ce8663062e))) (q (q (w 0x3ec61687351066 0x30445bc886516da 0x28043b4881a8037 0x282a0f6c0fb09d2) (w 0x7b42808a1f0b9e 0x199432a85910942 0x2db400d893d142a 0x30443318b791222)) (q (w 0x1eac43285990f3a 0x7b636981948037 0xde2119ca71104d 0x1c741b3804b0032) (w 0xea42728b3d14c2 0x97e39986d50e42 0x12e4369c7ab1221 0x1ea434086590caa)))))) (q (q (q (q (q (w 0x198c608801b008e 0x1f661cc89108e8b 0x11c2cf85910db2 0x206e3318c110036) (w 0x164449886d916dd 0x304400d80470cc6 0x12e460e84fe90af 0xc40d88570fb2)) (q (w 0x1d144af819101c6 0x6c02385990f3a 0x7ea3a2c6631822 0x38c39b816f02da) (w 0x147a1e5c3cb0322 0xd8448889f70972 0x6c023879d067e 0x7ea28fc6631822))) (q (q (w 0x30742c847d987de 0x11c2cc86d9129a 0x206e3318c110036 0x1b1c38280010429) (w 0x206c36940018dee 0x282a10ac7450a02 0xc5c109881b0a56 0x6c023859906aa)) (q (w 0x84e1d2867b1822 0x13fc0b783ef0e79 0x237bc4b90e6e 0x1c8417c82f70456) (w 0x1bda000c8371042 0x4071873702da 0x167c31f839b104e 0x13fc0b387d88003)))) (q (q (q (w 0x1bde25c8bb30e6e 0x8ac08f80b50d8d 0x41c17c82f71772 0x2db442686f701c6) (w 0xeb40008b791062 0xdac39986e30e42 0x1a044fb87b106ce 0x164428086590a3e)) (q (w 0x12e436c881b0caa 0x6c023879d0c7e 0x84c10a86631822 0x24441cd89d68003) (w 0x610982150002 0x85640c86a31025 0x1f4a115c39b1221 0x8ae2cc822b0736))) (q (q (w 0x201a28fc7d30b31 0x147c2b088030796 0x196434087b10daa 0x1b6440d86550a02) (w 0x11c2cc879d0972 0x84c3318c110036 0x636980010456 0x4488838f1021)) (q (w 0x25ec1aa87e48427 0x1e741c7855d138e 0x433d85990d56 0x196440d85010a86) (w 0x11c10984b90caa 0x84e3318c110036 0x1cd2115c3190fc9 0x60008213185a))))) (q (q (q (q (w 0x12e44e587ab1279 0x1664608801b008e 0x436982138cc6 0x256407e84608003) (w 0x23240bb83a881fb 0x1ccc371838f023e 0x1ec45fa88150fea 0x84c3ce86810fca)) (q (w 0x1cdc07185010ac2 0x2b6c4bd85990aaa 0x196440d80010276 0x11c36984b90caa) (w 0x5de3318c110036 0xe3c5bc83191771 0x272c4bd817706aa 0x12e440d821315b6))) (q (q (w 0x11c000813b0da6 0x198c60885990036 0x6e5078ba68003 0x5de492869b1161) (w 0x84e4ae86850b45 0x22521e5cbff1161 0x64a28fc7f301d6 0x195a2ccc9af1752)) (q (w 0x1b0233dc4bd0596 0x8cc42046a38162 0xc6e18d888a8467 0x227c46883171285) (w 0x1c1618b8a5e8def 0xab239ec2930dd1 0xdbc45f42ad8632 0xa6218cca2f1012)))) (q (q (q (w 0xf4c27342998536 0x1d164f48ac686df 0x1e762f88b5d0bf1 0x22823e9cb9311e9) (w 0x7c23ecc88b0d42 0x269240ccb830aba 0x280400186490742 0xc543ba87690e42)) (q (w 0x22e45db83cb0c4e 0x13cc4ce843b17b6 0x229c40c8765154e 0x1a842808b830cc6) (w 0x192660887d9004a 0x206e5c1856103e1 0xf32324cc2d0c91 0x2ce426c87431032))) (q (q (w 0x192633181f10c92 0x2afc15c86a117fd 0x100c5638b3917ba 0x28cc2fd8bdb0812) (w 0xcac2aa85bb1416 0x5c34582e9120e 0x192433181f1161e 0x7c200bcb830ce6)) (q (w 0xa15ccb831416 0x164c3dd832b90f6 0x198c15c85cf0bb6 0x256a15cc0171706) (w 0x9243dd467381e2 0x2f6a124c663002e 0x1dd45da8613132e 0x10ec07d82630216)))))))) (q (q (q (q (q (q (q (w 0x6ac5c185b70c9a 0x254c3098bda8c9b 0x98c0858751176a 0xf3c1f1843b01f6) (w 0xbb445381ab0c9a 0xc1d08393134a 0x192401286a11012 0x282c15c8bdd1036)) (q (w 0x109c59c842d082a 0x1eec30782490bea 0x7c43318b83002e 0x164c195410b8fb2) (w 0x2e0c00b87bb0216 0x234a00bc30b0cc6 0x5a085c8a70d42 0xae432486931822))) (q (q (w 0xa1c03387ac802f 0x265c00187691432 0x17d420a84271672 0x2e0c2aa8bdb0cc6) (w 0x11e439e424983e2 0x9440f5895085db 0x198c00183a10506 0x72c1768bb51036)) (q (w 0x7c42aa8bdb176e 0x72c1248b830216 0x2e0c0f8855517b6 0x1a2c359810b176e) (w 0xc2c15c8bdd0c92 0x8ec1988335046e 0x2e0c00b82050482 0x5e32482b90d26)))) (q (q (q (w 0x1dd439980710759 0xa245ed8b530b06 0x2f8c5a084670922 0x282c1e485d5028e) (w 0x5c04086070216 0x198c5c186491036 0xa2422b401783e2 0x2b243ba8733075a)) (q (w 0x2fd45dc89030396 0x13cc29d85290e6a 0x2041c08a1f0616 0x17541e380171456) (w 0x42e3058b7a80e3 0x97434981470476 0x17541e38aa70166 0x2ce038893f13ca))) (q (q (w 0x2dea0a3c3db1149 0xf2a120c23b07a2 0x932124cb750f4e 0xa0e001825d8742) (w 0x300c28c42b980d6 0x286415c8a7908b2 0x23ec15cc5830ed2 0x1f7c49f80170b5a)) (q (w 0x18ec120869285db 0x17541e4874307aa 0x26f2195c93f13ca 0x161c1f884f70482) (w 0x5c25c8765160e 0x27942ea83c9078e 0x2a145bd4381927e 0x17541e482bb092e))))) (q (q (q (q (w 0x22ac23982b88797 0x5c176869b0f96 0x42c5f142b9927e 0x26743498241066a) (w 0xe0444982b90492 0x24fc2ea83c70656 0x289a085c3cb02ee 0xec43494241933a)) (q (w 0xf243a183d50c76 0xdf43de42498baa 0x1d9452c8c5504e6 0x92415c80470972) (w 0xe441ca8241148a 0x2cc0bb83cb0216 0x27942ea83c9078e 0x2ce00b8071127e))) (q (q (w 0x1da42c0886508d5 0x1a1425084e71402 0xb840bb88930caa 0x14ec29a85290e86) (w 0x1a2c3468a290a02 0x24fc05986690b62 0x5c2ea807113ca 0x13644ab822080e3)) (q (w 0x15e42248c508167 0x1a2c555804f0cce 0x2ce4f280170166 0x19a41e68c4916f5) (w 0x175c49f80170cce 0x2b243f5410b8166 0x6943948769075a 0x15444981a30426)))) (q (q (q (w 0x2a744ef811900b2 0x9543f882b10746 0xec42c589b704ee 0x31246038abd0512) (w 0x14642eb85bb10aa 0x2cc55581770b92 0x1c44f28017127e 0xccc28240558616)) (q (w 0x160c2bf8455058a 0x18e414c80028233 0x1e143a7811908ce 0x84c20a85a30ed2) (w 0x11c53f83a70d0a 0x174427d80cb0c16 0xc0417082fd0392 0x12d40b086550b16))) (q (q (w 0x16ec3478055079a 0x172428c804f0bae 0x27940598aab02ee 0x1c400b893f0216) (w 0x1464342837080ab 0x16456d84a11126 0x9dc12a805d13be 0x24046038abd0b16)) (q (w 0x115c2558957079a 0x172402a850109b2 0x279449f80b30b76 0x30c202ac071002e) (w 0x12ac4ab8ab304f2 0x9ac30380810022 0x282c06884571466 0x244422780cf0cca)))))) (q (q (q (q (q (w 0x1540388a0b01a2 0x7244e54011802e 0x17d43f0801d0016 0x33c3808267089e) (w 0x763328a330c0e 0x195412a800b0ae9 0x2a8c2fa82e304ee 0x115c1358bcb0956)) (q (w 0x24443038a33003a 0x154332808100e2 0x1545058011002e 0x2824395401180e2) (w 0x76103859b0bba 0x745e58c2d0715 0x5c0088a0b1222 0x2abc2558270803b))) (q (q (w 0x4400e89c3142e 0x5c3328a0b1222 0x2b8c2d4401d8d72 0x743b384d909a6) (w 0x282c4888bcb13e2 0x7600b86650022 0x19444e582e10f79 0x168c51284ec80ab)) (q (w 0x2e9444983d301e2 0x162c2f4809901a2 0xcb41a78b8d1716 0x2adc2dd80110642) (w 0x154250801d0b9e 0x8a400b89110c1e 0x287c3808071959e 0x2444251860f154e)))) (q (q (q (w 0x741e380170cca 0x13b443283068133 0xf4c2d187850dea 0x205c0e28abe8167) (w 0x2cc49988cd1236 0xcb403f834f0b16 0x12841148aeb0642 0x100c02a8893158e)) (q (w 0x16ec52785cf0812 0x199450f8701159e 0x3c460240b3802e 0x5ec47888910fde) (w 0x1604312857e819f 0x1fd40de82ae8217 0x1da408588151192 0x4663b18a010e66))) (q (q (w 0x13a444d80f10fed 0x152c067811906de 0x1542508549019f 0x5c10385b114ca) (w 0x15618585550022 0x272c2a780cb0391 0x46425080ce8233 0xc94198834f0bd2)) (q (w 0x14fc18580550452 0x14a420687431126 0x2cc2808a2d0a76 0x5c33280110c1e) (w 0x2642aa85fb003a 0x1c1c17e8b7880ab 0x456487691402 0x33e25c89728167))))) (q (q (q (q (w 0x418080b31126 0x1f443d9801d078e 0x15404c855517ea 0x14fa059c017129e) (w 0x15543328a2b149e 0x16dc17a8b788233 0x1dd4200872105fa 0x224c2e78ac9143e)) (q (w 0x128432889730b22 0x46418583010166 0xad400e83c71772 0x2fd43e887b30002) (w 0x253c02a80990aaa 0x164432840b3802e 0x287c16685cf097e 0x2cc29d85e5064e))) (q (q (w 0x26402a80010c32 0x253c00e83c70022 0xcd41144055802e 0x287a04cc53b161e) (w 0x183c332890900e2 0x253c02a85611222 0x98c6074071802e 0xe841c989b508d6)) (q (w 0xf4c27587630006 0x117c5c68ba501e2 0xd5c2f485eb136e 0x101c20085291126) (w 0x2645c580710a02 0xc2c10e860f156e 0x15842b589091222 0x5c332894f00aa)))) (q (q (q (w 0x105a02ac01d0792 0x303c05780f116ea 0x6040c48b8b171a 0xcc411d838b0ac2) (w 0x5c3328229064a 0x1ae4483830b06b6 0x1fe41cf883480e3 0x27642c088b1102a)) (q (w 0x1404394873112be 0x26629488930a6a 0x211c23884a509d5 0x1d0c50088cd1186) (w 0x229c4288769043a 0x1d5c46888c10e6a 0x18fc04c83a9055e 0x14d4280830b002e))) (q (q (w 0x5ca04cc5291126 0x1fd2059c1a50faa 0x2cc04c87eb182a 0xe241c28571066e) (w 0x103c4498071040a 0x14ec20385350a52 0xf241e380110a02 0x241c185835b003a)) (q (w 0xcda038c0550d72 0x2b3c11483851822 0x15435c89070cca 0x168a04cc01700e2) (w 0x1fc42389970ee6 0x23341a78ac70b16 0x1aac46889c70e6a 0x150c00b8a1f0b76))))))) (q (q (q (q (q (q (w 0x1f4c03382e48167 0x2a449488e51266 0x2b1c03f849b08e2 0x164442c41198bc6) (w 0x4620b9c0170002 0x4662c085830a06 0x276408c8bbf1235 0x1ca4397873112ba)) (q (w 0x16ec31f80b30752 0x162c4498555143e 0x2b1c03f8017069e 0x23240e087d680ff) (w 0x6943ea81c3102a 0x264193817300fe 0xd6c0088555149e 0x100c20485cf0616))) (q (q (w 0x9ac1c48a1f0822 0x2b3c114838504de 0x1ae4483866500e2 0x1fe02a8017003a) (w 0xddc04cc0fb1125 0x74409389b505ae 0x128c00b83b7171a 0x1e0c44940b3834a)) (q (w 0x46600b80d1174a 0xe7c03385991369 0x2574059811908c6 0x6941d4872912be) (w 0x128c6078ab7016e 0x8a41c4838500fe 0x16ec2e784090806 0x241c0388a1f159e)))) (q (q (q (w 0xf2400b86650616 0x15435c835b003a 0x28ac206870080ab 0x7600b801d00aa) (w 0x156400869b0fd1 0x126c0ee810b1185 0x15ec564857f0396 0x254c44840718a1a)) (q (w 0x153c1cf8415113e 0x3b4250824d02b6 0x28042d984eb09ce 0x15e403887691432) (w 0xf1c008857b0a1a 0x102456386850792 0x293c4498403127e 0x19a45bd85cf13ca))) (q (q (w 0x1542ed8017132a 0x12843514071803a 0x5c31f84ed0de6 0x1fc21c8af080ff) (w 0x93203fc7390e76 0x1bcc06980bb167a 0x284c23a87530f96 0x10e436a874f03c2)) (q (w 0x7cc2d187870f0a 0x22e4455807f0ef6 0x1a5c00b863f1166 0x51c1fb89e50a86) (w 0x74c12640b389da 0x1d3c0f08bc508ea 0x1e1c3c284390daa 0x1fc3bd81f30b46))))) (q (q (q (q (w 0x24bc4a288fb103e 0x13ac28380b30d36 0x1a5c00b863f179e 0x6941fb89e50a86) (w 0x2ce449814701e2 0x75415a85490cad 0x1df4366830f05ee 0x162c2cb81f3041e)) (q (w 0x264c4aa85a30b4e 0x2cc3b1875f0e42 0x5c31f814701e2 0x224c34b893f0022) (w 0x304400e89e50aae 0x15403881770b12 0x1a1428c840d0b76 0x100c49f8409158e))) (q (q (w 0x173c4f28a4f1126 0x26543348b7b04b6 0x1c62ed801d002e 0x251447d84390789) (w 0x1c5415f869b125e 0x2f437987550eb2 0x1c8453082fb059e 0x13b427584c70f0e)) (q (w 0x2ce07d87850dea 0x7fc18682b705ed 0x251447d88d700fe 0x51c4f285430d36) (w 0x2ee27684eb098e 0x1f2c23885f702ed 0x229c3b8842503c2 0x2ec45f88b91156)))) (q (q (q (w 0xfdc4f285430d2e 0x2ee27684eb098e 0x2f6497869b1165 0x1c843a7820f0175) (w 0x1e1c3c280b30f2e 0x1dec0f985a30426 0x251447d807f80fe 0x1a5c00b863f10d2)) (q (w 0xfdc05e89e50a86 0x13b427584c70a32 0x2ce0a380fb0d0a 0x213445c807f1155) (w 0x13ac26380b30d36 0x5c31f84ed179e 0x2f44f285430d2e 0x3ec342851907ee))) (q (q (w 0x30203fc893028e 0x15243608657018e 0x264c2d1858b0f3a 0xc1c9807f0ebe) (w 0x1c46088865049a 0x26543348b7b04b6 0x146456388930d0a 0x100c20885db149e)) (q (w 0x16ec20685cf0812 0x24fc4f28011002e 0x11c44614071803a 0x14a44a6407f91a2) (w 0xf3c4bc86851126 0x2ce49f89e5002e 0x22aa05dc42d1841 0x1c434940c18f36)))))) (q (q (q (q (q (w 0x19cc238879881a7 0x14a402a81771126 0x44069853b0a6a 0x7406080710166) (w 0x3b41cf824c81a7 0x224c3b48a0109d6 0x14ec294810b00aa 0x5dc34983910a02)) (q (w 0x30403880b30022 0x2ce00e80d3028e 0x1a4a069caa70d25 0x1c406980b30e86) (w 0x7449f89e5078e 0xe7c55885f480e3 0x81c10282cd0c3a 0x1a4432a85dd0196))) (q (q (w 0xf341d384b509ba 0x109c0ea804f0b1e 0x2a345fc84fa8167 0x17d4585805d0972) (w 0x2cc22484430992 0x2ce21381d50b1e 0x9345c889850b01 0x4ec02d814902ce)) (q (w 0x2c2c033852d151a 0x14044ab822f0496 0x7542c7804f0166 0x27940088017084e) (w 0x740bb8071127e 0x3c626c86028167 0x224c25c852d09f5 0x3a407180fb00aa)))) (q (q (q (w 0x235c0a083190b7e 0xe4c0a3824d18a6 0x5c001839d0742 0x5dc3cc847113ca) (w 0x13c34d881f0182 0x2cc008807113ca 0x30b4453410b803a 0x1bc0ca411995ce)) (q (w 0x4fc09e849f0d92 0x16fc2d08192824f 0xc340ff86c5024e 0xa34001839d028e) (w 0xc641d583a90522 0x11c405e8c2d114e 0x1ccc40488a9109a 0x5dc4cb87750daa))) (q (q (w 0x2194093c24d0182 0xe5412641738f32 0x7140d688a702f7 0x42c027880902e6) (w 0x279400881770166 0x2aba059c071003a 0x12d426c84dd15c6 0x4449f80170af2)) (q (w 0x744f28aab009e 0x31406586888217 0x12e44ef8a8d0292 0x2fb44d88b0b0bea) (w 0x1ccc3dc8c3e8293 0xc2c34d89970eea 0x606199805482e7 0x5cc0e281bf11ae))))) (q (q (q (q (w 0x112422181490182 0x5dc059810b0846 0x5c0278aab103e 0x443cc893f13ca) (w 0x5ea085c01d0d36 0x52619980550366 0x52446b81b90505 0xc9c02a414982ee)) (q (w 0x127c364814701ca 0x64c2df806d00de 0xa440ff86c504ba 0xc1a2835d06be) (w 0x23ac05e83a9075a 0x11c4185869b10d2 0x265c3ba86d50e66 0x1a6c3cc8149187e))) (q (q (w 0x42c038801102ee 0x1f0a072c01d0182 0x6941268147056a 0x16241d0839d0cae) (w 0x4442b988930a92 0x15dc2e7858f0bfa 0xf1c49f8011002e 0x14d4038830b0792)) (q (w 0x3942ab881f0216 0x5ce34d801d13ca 0x6940d48afd0fbd 0x1a144a6889282f7) (w 0x3a20c4c9e5079e 0x17dc46b80550632 0x5ec3cf87df03ce 0x1e64432824d0282)))) (q (q (q (w 0x207c06083c90022 0x62434d89e50aae 0x42c072853502e6 0x51a072c017003a) (w 0x39600e80e51822 0x12a446b8961051d 0x6940cd83b3049a 0x155c23d881f0b12)) (q (w 0x1c418583c90d36 0x42c4ac80670e86 0x24fc07289e5084e 0x11dc2364173803a) (w 0x16040a7815101f2 0x27640c981950b06 0x5ee394873112be 0xc14980830fbd))) (q (q (w 0x2c6c3b44189875a 0x154183862b1592 0x235c1c88333028e 0x2f40c6817b0312) (w 0xc2c34d886911d6 0x279a0bdc89300ce 0x2340438493097e 0x5240bd824d02b6)) (q (w 0x2440b981770af2 0x394213874312b2 0x42c1e383c900e2 0x24fc4f280170d36) (w 0x21e008801d0f32 0x7544cf858f01e1 0x109c11f804912b2 0x24fc4f28011002e))))))))) (q (q (q (q (q (q (q (q (w 0x604453408d803a 0x3c60dc81b301cb 0x224c52089871591 0x5744bb81ec8217) (w 0x150c0488b070182 0x14a400b89e50972 0x42c25c897301c6 0x3c40088799002e)) (q (w 0x5dc0598865049a 0x2794043804f0abe 0x16fa085c01d00aa 0x1b403780b1026a) (w 0x30442780e308e2 0x24405d8973160e 0x24fc00b85290972 0x213400887990a86))) (q (q (w 0x219412680f11152 0x157c0ba81770166 0x744f28087009e 0x2b740258014826b) (w 0x1dd439986d50dc6 0x224c5208baf1592 0x2f402a810b026a 0x3c418588a9109a)) (q (w 0x30b44538177049a 0x21c00e80b310ca 0xa4405c86c6802b 0xea41d682f706d2) (w 0x8fa025c7330e42 0x265c2c188ab08ce 0x1b5402581908173 0x224c07d80b90eea)))) (q (q (q (w 0x5c31f8067026a 0x22fc42680bd127e 0x5dc12680f10616 0x21944f28c2d114e) (w 0x51c04380110f32 0xcd45bd825b064e 0x2cc00a832d003a 0x224c07180ce8097)) (q (w 0x1f2a05ec4e5032a 0x2e400188ab0106 0x257c3b48997161a 0xc9c0a3804b017a) (w 0x279400b855f002a 0x3c40088799127e 0x5dc0598865049a 0x46200ac01d010e))) (q (q (w 0xc2c45f804b8e52 0x2cc432824d01e2 0x54404801d02ee 0x108c54640b9810e) (w 0x4ec27280bd1126 0xc9c52040cf8326 0x33c085c737028e 0x64c0ca813b01c6)) (q (w 0x3c449f89e5002e 0x5dc0598865049a 0x2e44af801d010e 0x19c04681268173) (w 0x93407880150172 0x1e640bb80b310ca 0x4600e80870022 0xb4c36b80350239))))) (q (q (q (q (w 0x4f41bc86bd03fa 0x154075835105ee 0x1f2c1ce85f7028e 0x1ac036806f0006) (w 0x27d437081d70182 0x2b9c394872d12be 0x18fc0338c2d114e 0x213449f89e5002e)) (q (w 0x9341fb88bf1152 0x4ec071810a802b 0x5c0c98195017a 0x1c41858015049a) (w 0x2aac2a985571012 0x74043801113ca 0x544af804a802b 0xc2c2ab8809117e))) (q (q (w 0x27940088aab00e2 0x564328087003a 0x1f2c0e081bb01c9 0x1c400a81a515fa) (w 0x15445558aa71012 0x21c00885570aa6 0x1712008c01d13ca 0x1a6c40f40158512)) (q (w 0x1a9c48b40179012 0xd600888bd003b 0x34004800f1815 0x3e1fc822c801b) (w 0x2aaa025cacd0999 0x126409740718bee 0x21e2b484c512ce 0x21c2b484890989)))) (q (q (q (w 0x2363508828810f 0x2ce09b82eb0265 0x202205cc0750005 0x283c4578143029a) (w 0x3063328ace817b 0x1f22067c5110ce1 0x2252072c88d036a 0x30411440f1965a)) (q (w 0x42e36886288183 0x27b423180570135 0x1784461409b8a5e 0x160c00785808233) (w 0x1ca43b483ab0752 0xd84376895f0dce 0x47654680d0801f 0x332093c0071111))) (q (q (w 0x148427d412f8b1e 0x27b406841358962 0x3420a1c55d087e 0x30641114149875e) (w 0x9ec0a484b9152e 0x172c51e85b71472 0x50c1e684f307c6 0x1d0c1e6414392ae)) (q (w 0x424429414989b2 0x1eac453414d8202 0x211c3038a5082bb 0x113c3d6845b11a2) (w 0x2f3415d80c082e7 0x140403f88d50022 0x1da42c085830d3a 0x1e943e681731432)))))) (q (q (q (q (q (w 0x303a060c44f09be 0x23120b9c0030732 0x2bdc53c8501129a 0x5ee0c986f10e9a) (w 0x1f320c0c4b90c89 0x19c0bd84730e1e 0x230c466808b1056 0xac016884502e6)) (q (w 0x1e341b7417b8e46 0x6263a38509083a 0x1d741b7801105bd 0x6242348a790e96) (w 0xe5c453843302a2 0x23044658349111a 0x13842c0415190a2 0x286436a8769032a))) (q (q (w 0x153c20a845b0ea2 0x5ec09d81510942 0x20ac00985e300ce 0x233446285430116) (w 0x5cc0c088471186 0x1c8c015802d108a 0x1b541cb8afe8027 0x116c34d8751114e)) (q (w 0x19c2a78415138e 0x5460c088c50a86 0xe5c453869b138d 0x150c0bdc349111a) (w 0xe5c2ab864a8313 0x54409d8b15111a 0x20ac03381890942 0x6264648181118a)))) (q (q (q (w 0x284c2dd86ff0515 0x10dc1fc8aab0826 0x2a3c3a68a7908ce 0x4ec37786f1168e) (w 0x13842638151032a 0x178c31f80670942 0x20ac01088c11196 0x140446488cd118a)) (q (w 0x60442380130312 0x22c0b987231186 0x5ec015802d108a 0x19c39188470026) (w 0x23142a1808b1056 0xb442281730302 0x14dc07040138056 0x15442ab8aab030e))) (q (q (w 0x1c3c277402b834a 0x22c0b980130056 0x4e00380290042 0x86029815f10a5) (w 0x113c04b839916d1 0x29fc461802d8026 0x153c02b856111ae 0x8600980211506)) (q (w 0x19c1a480b909dd 0x137c41588470ff6 0x214c2ab86410b3e 0x4c01084a1097e) (w 0x10dc53c40219506 0x2d1c378841d0e9a 0x2aaa045c1410dd6 0x314c01580b9807e))))) (q (q (q (q (w 0x1b2c3a3808b0fb6 0x3b407a80f90fd6 0x23040a0819701c6 0x202c415854310a2) (w 0x314c03881868057 0xe5c44683490fb6 0x230c423802b114e 0x15c2a784a10c82)) (q (w 0x178c033800b008a 0x167c26f8a831056 0x2d8c060402b8042 0x235c4e385591416) (w 0x153c4618415005a 0xac42984bf14fe 0x2a0c2a1801300ce 0x1a7446a402b8042))) (q (q (w 0x1da434d8011138e 0x150c016c6eb12be 0x2e40994045914e 0x314c0c385530a62) (w 0x19c04a8045034a 0x2aaa022c80b1056 0x1d142a985310e92 0xb40d28c53030e)) (q (w 0x2fc06288a7008a 0xac029885302da 0x4c03380211016 0x86541882b0a86) (w 0x285c3e3860f0f4d 0xb2c1408217114e 0x195c3da809705ce 0x12fc0978a7f15c6)))) (q (q (q (w 0x23342c78a6910a6 0x2a0c00984df0042 0x31c09787368043 0x163c53486d910a6) (w 0xae01088c50026 0x1e2c34d87430f1d 0x5b406288a71582 0x12e4009805310a6)) (q (w 0xae0158021118a 0x271428d8b890fc9 0x196434d88d506aa 0x1fac32a88a70022) (w 0x5343308399021e 0x29fc02b809710a6 0x12e40158737151a 0x4c5418021118a))) (q (q (w 0x181c3bb8bb08027 0xae07288268043 0xb63e681db0efd 0x6c40da81db0f81) (w 0x10ac2a0402d805a 0x14f451683cc808b 0x25652c849c8117 0x25e03c81030345)) (q (w 0xf2433b804f0c95 0x2fe3ea838c8173 0x190a060c02914b5 0x280427340e587aa) (w 0x43e215834a81db 0x176215805d0be9 0x54606480c514fd 0x314c3098699063d))))))) (q (q (q (q (q (q (w 0x200c1d2814b030e 0x2ef20a5c3a505b6 0x1adc32a415f8526 0x1cc0d1416d833e) (w 0x28b4255417382b2 0xfa422f809b185e 0x255c5c0409b81a2 0x26e068809b07aa)) (q (w 0x125431c827904a9 0x11f455984210c12 0x62661a89d082f7 0x92043c1df010d) (w 0x1945cc40258732 0x5f60be89d2832b 0x13aa0cbc1850271 0x22120cdc3d30a16))) (q (q (w 0x27404f4025804a 0x9b42e48110813f 0x6ee23889dc8223 0x119204fc09f0f6d) (w 0x23e21383eb011e 0x21c20dfc1e5178d 0x19520e0c391073a 0x1520e1c4dd09a6)) (q (w 0x7163d58b8b0aaa 0x7262c78c070c01 0x920e8c8450049 0x1b6401241d3869e) (w 0x1f24035889083af 0x1f7403588f883bb 0x7962aa879483c3 0x5f20e2c0eb0389)))) (q (q (q (w 0x2f8c4be417d890e 0xc4401241e78c72 0x7fe0358bc883fb 0x792093c1270049) (w 0x184c3d341e58ace 0x81662981870fb6 0x6ac0a5421382ba 0x85e16388c28297)) (q (w 0x61c038814b0425 0x28da0a5cc530fb6 0x1f6c0a5861300e2 0x229a0a5cc53030e) (w 0x6c43e04205840a 0x6d43f142138f8a 0x23420e3c213038e 0x2d0c45a42138c5e))) (q (q (w 0x285c012421d9172 0x88e25c80248443 0x92114c66d0049 0x1954012422d8ca6) (w 0x9262c780248483 0x130a125c63f0b29 0x1994012425b8c7e 0x98e335802484bb)) (q (w 0x92133c4b10049 0x12dc012426d896a 0x9c625f802484df 0x92139c4bd0049) (w 0xb2c01242798cce 0xa06546802484f7 0x92141c63f0b25 0x2dc4012428b958a))))) (q (q (q (q (w 0xa3e5f48024851b 0x9214ccbf10049 0x25e401242af97b2 0xade56180248563) (w 0x9215cc4d50049 0x253401242bb97da 0xb1631f85e6857f 0x92163c3570049)) (q (w 0x244012417982f2 0xb2e38480248123 0x92167c6dd0049 0x181401242d38bfa) (w 0xb6e337802485af 0x9216fc8250049 0x253c01242e19046 0xb9e5f9802485cb))) (q (q (w 0x92175c6c10049 0x16ac01242ed93be 0xbee52c802485eb 0x9217ec7370049) (w 0x1cac012430195ca 0xc361da8024860f 0x2e0a187cae30049 0x2f4401243118c7e)) (q (w 0xc9631f8bda8643 0x92193c63f0ce9 0x33401242038406 0x3460688024819b) (w 0x92195cc410049 0x287c012432d8aee 0xcce31f86f88663 0x7c219ac86f0049)))) (q (q (q (w 0x18fc33141f18c7e 0xd2e29c8024866f 0x920b0c1610049 0x18fc3ec411d823a) (w 0xd5e31f881a869f 0x9205dc0bb0049 0x26c012436f8cf6 0x50e0a180248137)) (q (w 0x92097c12f0049 0x4c012408b8116 0x5b60b680248027 0x921b8cac10049) (w 0x2540124135826a 0x6060c08024812b 0x920e1c1c30049 0x68401241c98392))) (q (q (w 0x2e3418b8034804b 0x242c28589168343 0xde63d5834e86ef 0x222a1bec50f1119) (w 0x6e41be43818f56 0xe460cc837c8717 0x174a1bec1cb06f9 0x69e40381bd034e)) (q (w 0x68c053805f0209 0x14cc3098390873f 0xe9c0d387e6874f 0xeae2ab8b8c834f) (w 0x22340e588970736 0x69c1d387e7072a 0x6cc2b588968397 0x1f9c0d381cb104e)))))) (q (q (q (q (q (w 0x17fc01541a7874e 0x16320d3c533034e 0x201c2ff888d0356 0x65e29881968397) (w 0x4140cc829d1119 0x223214ec1a50262 0x5fc237839f0332 0x17c0cb829d01ba)) (q (w 0x69405380ad00c6 0x25c0cc41978396 0x3641dc884b111a 0x17c0d2818302fe) (w 0x28c0d2871b0396 0x14c45ad89668147 0x72c0d284470146 0x60e0d2871a8147))) (q (q (w 0xa760cc839b028d 0x60c06e846f111a 0x65c05180a515b2 0x28e0e581a7034a) (w 0x1e603980791095 0x2b6405180d90722 0xa442541838396 0x1c6a0cbc053018a)) (q (w 0x14c20c1c1a50306 0x72c08283910ad2 0x4e60d281310272 0x14c08d83790239) (w 0x2c039807700ae 0x69409880290272 0x1d443640538146 0x1de56c819880eb)))) (q (q (q (w 0x17c057846f111a 0x36403c80dd0306 0x69405181cb00a6 0x212c03d886c81bb) (w 0x28c02980d901ba 0x11bc38b40538396 0x4ac09481a50652 0x29c24882b280f7)) (q (w 0xba405f40a3814a 0xe6c0ab8c0d12ae 0x32c12040bf8256 0x69405f807681bb) (w 0x223402981cb034e 0x8ec17484a6817f 0x4a62b481ca823b 0x66403c8957014d))) (q (q (w 0x22340d280bf0252 0x2fc298829c817f 0x66205fc88d034e 0x2fc03185310a66) (w 0x1ea05fc1cb111a 0x72c05f832300c2 0x25c425407b80a6 0x41409980d902fe)) (q (w 0x72c02f807b034a 0x184191888d00ee 0x72a03bc0530396 0x9ac1c640978aca) (w 0x2941cd819d181a 0x664082807302b2 0x69c0d283a5012e 0x49403b807b0396))))) (q (q (q (q (w 0x65c0c5407380a6 0xcbc237837f014a 0x4940e581a50652 0x292c08e80ae812f) (w 0x3140258967181a 0x694082884b0332 0x223403981250396 0x1d40298077012e)) (q (w 0x9ac05140758052 0x40c13083a1181a 0x29405389670332 0x25c446807300ea) (w 0x14c0e581a5024a 0x24041a6407380ee 0x56c1b186790216 0xe6c0b981a31116))) (q (q (w 0x259c253889f0332 0x8ec233899f0922 0x229405280a70512 0x1dc029830b034e) (w 0x1cc09980df0166 0x1d60e5807b034a 0x259c19c823b015d 0x1d403c81990096)) (q (w 0x2cc03b8053074a 0x1cc09980d901be 0x12e0e5807b034a 0x12c446838f028d) (w 0xc140cc404b834e 0x72c56c850f111a 0x1ce56c81ca80a7 0xf3413584430155)))) (q (q (q (w 0x5b41778279094e 0x21e434a819f0482 0x41407f805f009e 0x66413081a3020e) (w 0x6941bf8375111a 0xfc0e581a7114a 0x14c025803d0072 0x2a64082403d80e6)) (q (w 0x69413081a30246 0x14c02580390396 0xe2c413403d807a 0xf60398897007a) (w 0x143c01e85330055 0x1a642ab88948057 0xf60e581a7114a 0x1f9c01e837d112d))) (q (q (w 0x77c568402b8056 0x22341aa8a5e807b 0xb14068403f8056 0x229434d83808097) (w 0x17e0a283aa80a7 0x1ce50586151009 0x18f203ac65f0005 0x1cc0f84077892e)) (q (w 0x1ee4328c5280f3 0x25e30a82a503cd 0x25c051c86509dd 0x2be59885708157) (w 0xa9c0578adf00e9 0x1aec13180730156 0x7a2055c0790c2a 0xc2410a8811037a)))))))) (q (q (q (q (q (w 0x2ac2b589ef010a 0x185435d8263012e 0x21603c81a500e6 0xe241c288650295) (w 0x287405b4085810a 0x20403d40ab834a 0x175403b407b810a 0x1ec05186151796)) (q (w 0x21405580850102 0x1ee5f08bd680ef 0x25a040c3d11611 0x2c5c4144085870a) (w 0x202445788b1115a 0x15f204bc2f1008e 0x221c2dd80a3862e 0x1cc01a8911181e))) (q (q (w 0xf4419f808500ee 0x28c1e887808157 0x1dc30a87ab117a 0x2ac042815d0156) (w 0xb941bd801080ef 0x1de03c861500ee 0xdec4e182211221 0x185436d826b0d3e)) (q (w 0x1e403b865900e6 0x196436d837b0022 0x29ec03a407780ee 0x1e417289f11572) (w 0x1dc1ad86bb09ba 0x110c31940758c2a 0x1aec26e80750ae2 0x1cc040807706b6)))) (q (q (q (w 0x1ba449140738c2a 0x1d84389407591aa 0x15543b74077800a 0x162c32c82e080f3) (w 0xf3c44d8b431306 0x5b2040c2bf065a 0x9041b986bb018e 0x260c02086590bf6)) (q (w 0x18d444883550b7a 0x22c0a4897b1136 0x25cc20d889f0102 0x282c2ac855d0446) (w 0x1db44b7876912ba 0x206451802b0b02 0x75c06680c705f9 0xe3c1aa40858596))) (q (q (w 0x2a8445188970fca 0xac280897b0eca 0x164404282e10cb2 0x2a2055c22315b6) (w 0x11cc44f87c90d0e 0x2c042c140af88e2 0x203a057c02b015e 0x14405788970aaa)) (q (w 0xf3c202889100ae 0xb7c15f80911096 0xf3420a82fb0156 0x88c145828115b6) (w 0x2140eb827b059e 0x212c3ad80518b22 0x2b6c3b282df065a 0x2140eb827b0446))))) (q (q (q (q (w 0x2a423781ea80af 0x2a9401381dd014e 0x64c071806709fe 0x257c413802b0322) (w 0x14042c0876902d6 0x110c22582df0696 0x5940b7857905ae 0xac14680570276)) (q (w 0x15ec04282cf0446 0xc4c4b940a9856e 0x1604055c55d0eea 0x14042e188970152) (w 0x5ac16b882705be 0x214111802b02de 0x16d404080508153 0xb7c54b80310a02))) (q (q (w 0x155444b82fd05ea 0x88c15b8057051a 0x1d6c03b805080af 0x2b6c02b884b0732) (w 0x2140eb827b0446 0x4ec0544051856e 0x282c029405180a2 0x201c5e2858c80af)) (q (w 0x1dd436a81470ac2 0x22442e188970c4e 0x14ac3f3802b0a02 0x15c1e3897301c6) (w 0x227c0a2888b0446 0x115c00a888c80af 0x14040ad8395100e 0x51a00ac5c3112e)))) (q (q (q (w 0x64407189730aba 0x88c09d8015104e 0x225c2c087750daa 0x222c280802b0b86) (w 0x2f9c01f88a4802b 0xd6440387c90ac2 0xff201fc02b15f2 0xe5422b888d0512)) (q (w 0x1d944bd803f104e 0xa0456d80e3082a 0x222c00a82f505fa 0x1b5439989570446) (w 0x170c44b85810eea 0x15c44885010056 0x4343164015828a 0x10a417e81fb01c6))) (q (q (w 0x1dd436a80510a9a 0xac2e188970b02 0x60403380150a02 0x7ec0b38826807f) (w 0xa0409d805b0326 0x8bc0338181007e 0x1dd436a895700a2 0xac2e188970b02)) (w 0xac0150a02 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(1,174),(4,98967590600839),(6,981886985429156008),(7,47688082829924539403196348378600677402),(8,2039994),(9,8670956108524597166144),(10,8080651303613637738550),(11,138550948626460),(13,8043618171432042995739),(14,136354072559675),(15,1058472916629209118),(16,9335137998015014060238),(18,1139540460714762354),(21,12214255649),(22,72846082531392026856136735),(25,1085481322133446801),(26,14631256184),(27,1085496717980852429),(29,65289410570967669760229511),(30,123709554925713),(32,34156139369260888915304480),(33,1040445326933483655),(34,1058459725174530187),(35,14362787926),(36,8855446075510126411918),(37,981902930294194377),(39,14698479773),(40,8338914727844826202166),(41,16912924726),(42,138550948593688),(45,114363102093451),(46,1062978718636040331),(47,123707273224246),(50,1058470171944542347),(56,123709756219537),(57,139104395567159),(58,614085966415537235827725041696),(60,1139531115134173217),(61,1085497268072366281),(62,968388282986668167),(63,8855365002463449587776),(66,8338914727845095194738),(67,123709487816849),(69,1058472920589369458),(70,102265185525790),(71,8670956121173276352647),(72,8080646800015688802418),(74,67707926540712351242518642),(75,4543799557759496850596632258363447),(76,963872578529910807),(77,1085494518420791410),(78,1139543212648112304),(79,1139543212648005808),(80,1040449725315375251),(81,36574286156377732552253472),(85,874062140374211393029618786330),(89,7969808679346279465096),(92,581898015011997952938223976583),(93,8670956121169920614514),(94,8043618172539943247899),(96,114363102060679),(103,1020135437826175645975857856537),(104,119861197521010),(105,1121523865665241272),(106,1058460275534078091),(109,9150666051479267909830),(110,1098993768202395762),(112,534854175943384603354314457224),(114,614091105900292572029103235270),(115,36574286156395326617550880),(116,2398346975798534291481),(118,1860035030454779974),(119,16443343048),(120,8043618185727237677083),(121,65289410557456870878118033),(126,1067469673812541582),(135,1062978718568669323),(136,75264524642109967228846253),(137,12618090910408166268950),(138,309521584070535900715876286496),(140,7600923336368410181665),(144,7870367244415686452791706793541649),(147,8486470661086043594866),(150,1139531116141166734),(151,1058472916428152946),(154,968391028141899890),(161,76473450461719648668385394),(163,138550948839478),(164,1058466323519627468),(165,105563720744993),(166,7932964726946336424000),(168,1058466322848080019),(169,8855419042361449373723),(170,188022327369750),(175,34155991687204313848086545),(176,1121520566325100658),(187,138553499009120),(188,7969961827575354515570),(189,8892389103253648261258),(190,1085491219147391136),(195,864778000343957537),(196,8486475169637500330190),(202,8670987648569691291822),(205,103367622153040725921095702),(208,981886985562497081),(221,1445717609303105568),(223,1013424279059439769),(224,1499200),(225,14295646322),(226,1013393482733314071),(227,711652313672458273),(228,596758131850837821648973447282),(231,544988885588344857),(232,1058472919313989746),(233,9335174026812032729202),(234,1135039063265132746),(235,1017933926738837618),(236,9335137988668561154249),(237,132506251927705),(240,9150512881256066441231),(242,9335106470618532020431),(246,279803768244540444497489870862),(247,118210990121095),(248,1785971),(249,194621209395299),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(254,8707921675711564857458),(255,100949475365900790123454481),(256,7969961829224621981831),(257,74962293205176722878677106),(258,7084387480707046834209),(261,511841506800300719987525046715560516452374),(265,886437612163876186140134916160),(267,7600923335263932129311),(269,8892398125847945208020),(270,886437612163849164542370693178),(272,1062978720179241074),(273,120410953375858),(274,1035927981128999046),(275,4612122915974116999197),(276,139104664068210),(277,36574286124865179208646681),(278,134155586650226),(279,119310971953294),(280,277330306866150144393750085666),(281,9150449851754554531870),(286,19647221536757595215470614),(287,1058466322915647630),(288,134154512908402),(289,9150512907648506642489),(291,1044962122311327951),(292,129208120270962),(293,15705333875),(294,138550948642846),(295,10551929459065653248025),(297,1058448728246075526),(298,837765199746654346),(299,123159933567072),(300,626468692313877894762253312090),(301,981901281160478835),(302,139104933027954),(303,589388002770738417019819339684221330645021),(305,139104664330354),(306,1139531116678103190),(307,118211795902578),(310,120410819158130),(311,117112149532786),(312,120410684416114),(313,118211661160562),(320,986406529451376754),(321,15436898419),(326,9298276030116244635762),(327,76171477279255118197964914),(332,1139534964968824946),(341,15704998003),(342,299615645461932311582196629529),(343,8892389116448459006066),(344,1058473471284658290),(347,15168348274),(348,124259109585010),(349,1062978720179503218),(351,986407080079966322),(352,9150422813659485626426),(353,1117024664621293736),(355,9003029041347177382002),(356,8597218685024632193230),(358,837769598330101906),(361,76171182131349938308202610),(364,36574175493945280184918033),(365,71032952232058840738758770),(367,986407080079450226),(368,1099002568590942322),(371,1139534962686836850),(373,8338874179505261527154),(374,986406527370879090),(377,1058460275534569670),(378,1049459124130234482),(381,986406529921523826),(382,986406526230118514),(384,8338910223695174844530),(385,75264192600716640590979254),(387,9335174026812368273522),(390,1058472919582457970),(391,1099007517198532722),(392,16912957555),(396,1135009371148263485),(397,9150449853955188408377),(398,11806461178465904492561),(399,9298023790048297885727),(400,69521536649080876564021362),(402,123157785501792),(403,626472622171607639805522198643),(405,9187564043225642999922),(408,1139547610493419634),(409,15101018227),(410,1058473471284396146),(411,1917043),(413,1116998273120780440),(414,8634058125027579117706),(420,26297162157928485549760526),(423,102266796138550),(424,10551785325185745502233),(425,72846451650959024357851345),(426,1116998272919207993),(427,12483534963),(434,7084252354570109820987),(439,1017931725836279922),(440,986407080079573106),(443,9150593986729276547159),(449,1040450275608486038),(471,70730683825120790760251596),(490,132505379938511),(491,1040455773166362759),(492,1085485721589465289),(496,1085481323139809415),(505,7084401006900166336668),(506,9298167906338033598497),(525,9335137998014275797193),(526,12175328519691929477130),(527,8523382168583667310797),(536,1008893187613794337),(537,123615100291544634567647238),(542,113813212414094),(550,15704998013),(552,8560329705972183711912),(553,15101132957),(565,1008911880251703329),(573,123709286916303),(575,86441553801713007995387935),(576,846816881224440323224990384150),(578,1058459725644292241),(581,1139543212648259760),(582,14362001441),(583,1013428127685329041),(584,132505379938449),(591,117570471175457090184601610),(593,123159933690012),(594,1271282688770091462077457424766480533688680471),(595,819754099772031030),(597,14564286664),(598,12470512453668838203410),(601,118211795427475),(605,123616834470152191827386402),(610,1013428127618662560),(616,977399330801049742),(619,65289853522512868277403784),(621,12617969311018801094687),(626,10551929453568162258958),(631,1008911880251637793),(633,1139543212648243404),(650,123314123386405014953541657),(655,8043600154838469697559),(657,114363102503110),(658,710614156725252678529719926816),(663,972895730972352647),(672,932356186829086859),(675,1589806406348177440),(695,12482723894),(712,15705358563),(718,10551893412126692392977),(722,1950076232918024206),(727,124807925784691),(732,126458267345102),(735,3579028655864109285398),(736,936862535235289233),(737,123709756743895),(739,931043344219167655751412285492),(742,806238351946498182),(748,130305752514731),(751,9150670557827942711496),(776,1819518576525467666),(777,139103321661585),(779,34155733468823776454246414),(781,129207784546474),(784,62871780391747587306209334),(787,12987016787981637378080),(789,26296202859679909463449614),(803,7626953570371634206016490371997718),(807,8892375602350840471697),(816,98416425255046),(827,1058466322848104590),(834,9298194954326089850951),(846,1585333595798167584),(852,15053101673180065120314),(854,986402131404865678),(856,1040445877025063113),(858,309519768837001462063827255318),(862,14351864145614343323654),(863,8486466158039661658246),(865,14647012050793696149510),(866,14315123789751604543522),(867,2312442300355490579888528234397714),(868,14942159955973048975366),(869,15089733908562725388294),(871,3449143),(873,1917146),(874,3547423),(879,3318037),(881,3547417),(882,76473708761179823500034248),(889,846853145309220564801958363154),(891,9150666030035837517881),(893,15237960912789815353375),(894,14610379815411035881530),(897,1396214294534086678),(898,96718677800160054364004384),(901,12322861933837510909966),(902,1085495067505189009),(903,9731956871),(904,1139543212648243401),(905,8523413684433464967302),(908,118071179614531193319503968690908673177191760875039581545097805846),(910,11437373169657520209951),(912,3547447),(914,931005871798895159290219675704),(915,80273610948675),(921,3547457),(922,128655746875456),(927,15052993570294320398402),(928,1040455773166624934),(929,1058466323519627465),(934,3481935),(935,3514703),(941,1058466323049701515),(942,3449175),(949,11437499272096421175334),(956,1044962121573064870),(964,1000285777286429109445917474850),(968,139103926231226),(969,1121528813870399654),(972,138554572750960),(976,15704997918),(977,4178636939804741314811721683304474),(979,138551350526011),(981,187),(987,1139543212648169648),(988,11806208973589243494429),(991,1040450275608510671),(993,215419400557778545337688121373),(1000,128655343976476),(1005,864778000343892001),(1010,4464634536726706454560),(1022,869296444452053127),(1023,1116998270905163831),(1031,138554170064950),(1049,15704997955),(1053,8634085138376321482785),(1055,4464634536726639345696),(1059,8486466157489234174016),(1061,819735405792378934),(1063,837749804301860922),(1065,864771402066083904),(1070,981864992377716826),(1071,1008886590141939808),(1072,123615100178952994481725446),(1074,159),(1077,1135006073687965820),(1083,9150404801458388541468),(1084,119861130453138),(1085,1139539913509036205),(1087,9150566928848098377817),(1088,1085495068646342832),(1089,36574175471427282584936465),(1091,1139543212648366256),(1097,14362820694),(1150,8043744286519219970071),(1152,129206173704365),(1160,15705260218),(1182,136355146842232),(1183,16913350842),(1193,12322934001327489499206),(1195,1777873),(1196,113813011112078),(1198,3383655),(1199,3383583),(1200,2629919),(1204,932357836364963985),(1206,1292568830941724704),(1207,3449209),(1209,118211594518678),(1210,8855364983771751915550),(1213,119311441690777),(1220,3088695),(1221,10551893412126692425745),(1222,1085496717980590253),(1223,36574286196931022469922886),(1225,3481959),(1227,1585329197751590944),(1228,8892141388778314014750),(1229,977397681265098894),(1231,116562259992721),(1235,1139543211574436047),(1238,14631256171),(1242,119859250970654),(1252,1139543212648366288),(1254,1139543212648317130),(1258,1121530463808848073),(1260,3514721),(1261,2892097),(1262,176478126473248),(1265,1008926723591340128),(1266,16913219770),(1267,1134987379708313724),(1268,123709756678351),(1269,98967590625448),(1270,1040449725382910154),(1272,16980385992),(1273,972895730703859847),(1274,3383607),(1277,16926990787607296603275286),(1279,26599578080260235488083990),(1280,3383639),(1282,26296202859679909463449626),(1285,16980336840),(1286,9150593984536427307062),(1288,9150593972441799458873),(1292,3383631),(1305,1139544862318485692),(1309,9150670557827942449320),(1314,1008893188151312417),(1318,65289669010057027776749704),(1320,1085497268072161425),(1322,1693488165703065656),(1323,13872496542762679066649),(1327,11806479192865622130720),(1328,11437373169657520111647),(1329,11806208974138932191257),(1331,1058466322848465038),(1337,19647258430258388293386262),(1343,1058466323049865370),(1344,72846304000435343800713398),(1347,112736502093620529255030818),(1348,20605407258874308076646580062158987298),(1349,1013428127551529110),(1352,1040449725315760270),(1353,1058470171944280203),(1354,1040455772629491847),(1357,118211594559638),(1359,118211594494102),(1364,1085494517279621265),(1365,15101288648),(1370,151046518514938761147261861910),(1371,126458468450406),(1372,132506252378321),(1373,123709555318944),(1379,1058466322915647686),(1385,1080982122230399088),(1387,157786428866592),(1388,123705595469969),(1389,120410617782426),(1396,1396207697397170198),(1398,1121528813870252208),(1399,29319698144468883111936022),(1402,1292586425275514912),(1403,29319698112917294823981070),(1404,10551803340134145040406),(1405,1040449725517127830),(1409,29319698112943136233275424),(1410,16926990841650492131721238),(1414,1585329197751205905),(1416,29319698112917294823981078),(1418,26599578080272879938953242),(1422,15101239470),(1423,1022632166377712273343293677590),(1424,9150404794861318774800),(1428,1121528813870317752),(1429,134702188298408),(1433,24181431311140196295327758),(1434,2892087),(1435,29319698004843549425926166),(1437,15906537672),(1438,10551929453568162258970),(1439,55617266144289887205113992),(1441,13208413754460270772294),(1445,2914887322415409610766),(1447,106394327382951211756339232),(1451,113643491624268673533354039),(1458,534855084408654759800486330503),(1459,105565599457344),(1468,128655344189494),(1470,8634058125577939419334),(1477,119859250921496),(1478,119859251167286),(1482,9150422813660022513722),(1483,8265069192108837552161),(1486,284753715345052498618726211606),(1487,128658297012326),(1489,1292568831210225696),(1490,119860593377358),(1501,119859250855952),(1502,34155991687204313848217632),(1505,9297870667660967288857),(1509,16980181149),(1511,188030850195478),(1519,1040450275608436886),(1520,132506990485703),(1522,136351925076083),(1525,9150593984536695742522),(1530,128657894359136),(1531,8296332496021207130562548075782162),(1533,13208765039629923311714),(1534,29319698144455136666443802),(1539,1085496717980950733),(1541,981886983147176070),(1543,119859653853248),(1544,183),(1545,711654509541597217),(1549,58034269170230913495998497),(1550,1139537714016346311),(1551,8043645209531005018145),(1553,131956026589296),(1556,8302021239699354034383),(1557,127008761258150),(1558,193),(1564,118761685377159),(1567,16912449600),(1575,8855419053355559501905),(1577,1008911880251736097),(1580,1085494517279613073),(1581,65289927079803932852248712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a423385bf104d 0x54409d884b0c42 0x2aac2c8889714fe 0x88c01580910f7e) (w 0xdc407182df00a2 0x2d3c44b403f802a 0x1a6c45285551392 0x201c57c895f0ed2)) (q (w 0x5a405d888b104e 0xac062884b0eb6 0x22441b880e305be 0x14412481890592) (w 0x15e1118015007e 0x1bc03686cb0a29 0x115422d858108d2 0x1bc44af874d0ed2))) (q (q (w 0x201c2b0814680ef 0x21b41cc888b15f2 0x223c424889900ee 0x224407183cf0056) (w 0x2c420a803f057e 0x43441381010fce 0xa04216805103f6 0x5416f837100ae)) (q (w 0x225c2aa8052807f 0x282c407403f807e 0xafc028859107c6 0x283200ac03f002a) (w 0x2124252803f8022 0x54023802b111e 0x146238857b1116 0x74c3b48a0d01d9)))) (q (q (q (w 0xf0c16984ad132e 0x1d1c3ac841d086a 0x11645fb8415009a 0xac447884912a6) (w 0x178c00a80470a86 0x924238861f0af6 0x1da401f8626809b 0x14444d804d1432)) (q (w 0xfe2bd80150056 0x4445948237094d 0x1a72026c32b0f26 0x14600a80470056) (w 0x181c2ac807b0799 0xb6a029c249180e 0x19f414685bb0792 0x1284187865900a6))) (q (q (w 0x1db4500896f09ce 0x228c50680510ed2 0x11c12481c9009a 0x1362bd844f002a) (w 0x282c12e871113a9 0x1f24150886c80a3 0x129423384730f6e 0x226c0a38051141a)) (q (w 0x15ec01f889f009a 0x222c015888f1092 0xfe00a804701ea 0x222c2aa869b1149) (w 0xc3a01fc03f112e 0x17ec32c82bb0a92 0x225c238804101ce 0x51c18388a30aaa))))) (q (q (q (q (w 0x16ec271802b113e 0x11c1e9889b0562 0xae01f83cf002a 0x2cac003898d0e25) (w 0x9b415c830f05d6 0xac60385cb079a 0x9240e882b10472 0xfc1e783d31136)) (q (w 0xea2015c015008e 0xd9446b403f862e 0x276c34e40418632 0x217a028c03f009b) (w 0x152423240579836 0x32408d80290062 0xc6445340319822 0xc443c40418082))) (q (q (w 0x267c2e040318192 0xc413384f50192 0xe64353884e80ef 0xc064808910ba) (w 0x213a03dc0310212 0x10ac42e86a70f56 0x324084807b08ca 0x2ada03dc03109ea)) (q (w 0x2e2c5dd8ad31106 0x17bc143828900ea 0xd416c8ad280eb 0x17ec1448b8b1776) (w 0x92040c5f3050e 0x9144f582e705c6 0x21ec04085d904ee 0xe4c1aa833b00ea)))) (q (q (q (w 0x14bc1ea84670662 0x291412b89e504ce 0xbc0e8802300ee 0x10f41e6840908ca) (w 0x14bc13384f50052 0xc1cc803109e2 0x324608807b022e 0x9602280028047)) (q (w 0x17e2011c1f10045 0xa401281f703f6 0x3240118a67084e 0x22a2011c03109ea) (w 0xcdc11140258732 0x8c36980230062 0xa433080008047 0x1d66148462805f))) (q (q (w 0xc427a802f067a 0xe64427402f8046 0x13140f186a70126 0x13d456382f310ba) (w 0xa460881170062 0x1de0648023005e 0x7ec03b845d0bf1 0xbc064802903ee)) (q (w 0x11ec0f8826680ef 0x1dc533802308c6 0xbe017803109ea 0x11404480750da5) (w 0x13d4011802f0006 0x342011c8650062 0x3ec11e402f84b6 0x3ec5e740318356)))))) (q (q (q (q (q (w 0x8c1c1404591b6 0xe6441940758f7e 0x1ee00185e300ef 0x1c72040c3a11059) (w 0xc54531824f0682 0x2cf41a083a88127 0x20340ed88df0372 0x24c3f680310e3a)) (q (w 0x1a9c46e40939182 0x25ec23e841f0153 0x2be401240af80ea 0x3ec0aa87630daa) (w 0x1a9c2ab88dc816f 0x2d2a05fc3991152 0x6a41cc88a90282 0x2aac46e40c780d6))) (q (q (w 0x31643db88eb0d32 0x31c3e784990542 0x1ec47180bf101a 0x196432d830e817f) (w 0x86c47580a3095e 0x18e43db88e90b76 0x1ec4718aed0c76 0x32607185be8147)) (q (w 0x124429084af09f6 0x3a43f680a308ce 0x6b41c988c106c2 0xe6445481410542) (w 0xe6445480a9101a 0x31c3e780bf11be 0x6b405b88db101a 0x28e05f88df101a)))) (q (q (q (w 0x22a205bc3931181 0x27a05fc3990d36 0xeb401f828906b6 0x2745e540c7862e) (w 0x9dc1ab8220813b 0x2fc4758607013a 0x28c03d88e30732 0xc5c59488e88147)) (q (w 0x1b5439080930616 0x3ec0aa87630e66 0x24e460807511b6 0xde12480370115) (w 0x238c19f809306ae 0x9405188d900f6 0x2c5405788da80f7 0xd8407485010fda))) (q (q (w 0xe6445481410126 0x230403d880d0356 0xe4c05188d90776 0x301c07782e080f7) (w 0x21ca049c249055e 0xe84439407b80f6 0x1ee03d882d0147 0x2be21383d9009d)) (q (w 0x19dc454847f11b9 0x644033813b0732 0x3ec1df83bb0692 0x1afc05c83d4819b) (w 0x1a9c46e8427047e 0x5f206cc3991152 0x6dc46088df053e 0x36404187cf036a))))) (q (q (q (q (w 0x1d8c36a80cd034a 0xe8441680fb179e 0x1f3a066c8db00f6 0x1ac23385bb0e1a) (w 0x264c22d84550b46 0x3ec5e7875f0e9a 0x236c1e083bd0776 0x23aa06cc07b11c2)) (q (w 0x2fc47540e78d36 0x36404040bf910e 0x252040c0cd11b2 0x27241508ab907aa) (w 0x23ac46e80bf0ab2 0xe64454869b0d4e 0x3362dd80bf8102 0x4ec064c0c91535))) (q (q (w 0x121c53f88df0862 0x366233882d0066 0x140446f81b91605 0x36446c81890642) (w 0xef41dd822305f6 0x119c1c988c1105a 0x22a206cc8a90152 0x3144b940ed8d4e)) (q (w 0x29fc02d817b02e2 0x23a202dc223015e 0x1ea434180af8022 0x168c164895d0a02) (w 0x2374111805b017e 0xe6406680d901da 0xf041dd80810742 0x94350807b11c2)))) (q (q (q (w 0x16e35088a8804b 0x21ca012c02510e5 0xc5c057407b8732 0x21cc03d8025016e) (w 0x237a012c87300ee 0x139c28580818aaa 0x2de46d83bf0776 0x2fe50587430121)) (q (w 0x22a40488a0b01cd 0x21cc1cc88a90152 0x2a603d88328123 0x90432c898f015d) (w 0x23841e083bb0196 0x1ec280802511ca 0x9cc53f82730122 0x1ec45486a711ba))) (q (q (w 0x23c39340af8152 0x5240578449021e 0x1ec45486a711ba 0x23e43980910152) (w 0x2d0c47483990021 0x20b4022875f1326 0xf041dd808f0146 0x9447288e110e6)) (q (w 0x16e03d805a808b 0x254c0404045808a 0x2d0c3c2874f00f7 0x1a6c47488dd11d6) (w 0xeec45480110d4e 0x239447083c1077a 0xe6402288d9004a 0xeec03d404590e6))))))) (q (q (q (q (q (q (w 0x9c453f407b877a 0x2a543938081825e 0x1d7c3a6807b11b2 0x23ac0428a93016e) (w 0x1a9c34d88e911ba 0x9241cc88a90022 0x21cc01288e505e2 0x21cc022805b00ee)) (q (w 0x9241cc8084804b 0x941ce888e808b 0x119c064402590e6 0x1d44ab89ec80b7) (w 0x1d428e899a80ef 0x92415b407b87d2 0x74410f8002811f 0xa1403d80d08123))) (q (q (w 0x244124871303a2 0xb0c137816080f7 0x10bc231847b06a6 0x1302051c23903ea) (w 0x28c00582eb011e 0x9fc142830d0c36 0x1c4c15881d10732 0x304403d80910492)) (q (w 0x34c307828e80f7 0x88410c82ff1656 0x92430d83cd1856 0x1acc181828e8123) (w 0xc04260809105d6 0xf8c21782c70016 0x8841e683df0806 0x92430d808b061a)))) (q (q (q (w 0x24612482b700f6 0xadc35980d1058d 0x7dc1288b1c8147 0xf34131830f04de) (w 0x92405183ed07be 0x28e03d860d0122 0x7f41ef84210799 0x28c2b182bb0153)) (q (w 0x2a403d40a380f6 0x2a612482b70576 0x952057c08f1676 0x114418083970016) (w 0xb1c11a82751656 0x100c1f182d31102 0x1ec12483c71856 0x2a413485ed0146))) (q (q (w 0x1ee057808f0122 0x642047c4910c71 0x25b40c940919746 0x1a0432e82308147) (w 0x109c14040a98d06 0x1f340d7882a815f 0x2c3205bc1c70fd6 0x1f7a062c1cd0a8e)) (q (w 0x6cc0d78925010e 0x8b2064c8431786 0x4124833514aa 0xbdc17c82b5041a) (w 0x24fa066c6cf12de 0xfbc0fc816f1416 0xbf454f84ff0196 0x32e36980010446))))) (q (q (q (q (w 0x34e1e6808b17bd 0x34c306843f0575 0x36606582490532 0x39e12483d70005) (w 0x34c076c26709f5 0x17340eb408b8116 0x94a069c2ed05fa 0x34c06c89e506de)) (q (w 0x924073808b0c36 0x34e28585848117 0x3662aa869d123d 0x36a073c99f01a9) (w 0x258427240db87d2 0x25a400140ef807e 0x40e01286c281ff 0x1cfa082c0250d91))) (q (q (w 0x9435e4107804a 0x43601284328217 0x127a087c02510c1 0x942524111804a) (w 0x46e012825e822f 0xd42007c025001d 0x224a012c1b915ae 0xe64019411d867e)) (q (w 0x6e0ba801a8067 0x21e205ec18d0179 0xb43ed402f805e 0x10a4096402d89de) (w 0x19415541238112 0x10a454883990506 0x18c414341258112 0x81c10482250c3a)))) (q (q (q (w 0x15e42fa81c3059a 0x21455584430b22 0x1640b18123024a 0x11844ac800b000a) (w 0x2242148a910732 0x22421486ad1822 0x5bc091893e824b 0x2404505861c8247)) (q (w 0x16bc22282870c62 0x48c03285f5061a 0x1afc230854112b2 0x1402c84290112) (w 0x10a404486ad024a 0x6e461f40058006 0x149c02783f480b3 0x20041118371153e))) (q (q (w 0x1ff459f40658192 0x29415482a310d6 0x1f7c46b803900c6 0x24941fa81b70372) (w 0x2aea044c843034a 0xf3404481238a4e 0x4d40d289e703de 0x8ba044c0c91002)) (q (w 0x13ec1e680d10886 0x4d40448273153e 0x22603280c91002 0x1f7c068843f01fd) (w 0xf342938925036e 0x210c1398a9f09f6 0x3fe0648801026a 0x24940db870f0fbd)))))) (q (q (q (q (q (w 0x3fc4f38c390a4e 0x32440080650112 0x48c40040659086 0x2492044c1a50192) (w 0x166044884300b2 0x30c1e683e513cd 0x12cc4f3408981be 0x3cc09983cd004e)) (q (w 0xfd427e84fb0112 0x9e02c897b034a 0x164013848f037d 0x6e401e8924804f) (w 0x210c01388d7063e 0x164064880112f6 0x316c12d84f8804f 0x114c2b2840b07fe))) (q (q (w 0x235c49281bf0aae 0x6a40da81b7103e 0x20044bd80270fbe 0x69403280590192) (w 0x1740bd40279086 0x191a01ec47d0c12 0x27642c04059862e 0x3ac0d98b3680bb)) (q (w 0x1760d9805c80cb 0x133c06b86df0c21 0xb540d9811f016a 0x1b8c3ba85808113) (w 0x1743d78a570112 0x146c0d980eb00ca 0x1961ef8a8080bb 0x22645381b91051)))) (q (q (q (w 0x2d642181b911ad 0x1fa2061c50b15e9 0x32645e8b950456 0x35e14b829509dd) (w 0x2ce08480390165 0x38607084d709f5 0xea079cc1d057d 0xa01dc52b0212)) (q (w 0x9cc06e40d781ae 0x2b422380a481bb 0x2b604580ca814b 0x29e031870f014d) (w 0xf3400483e51499 0x2d92030c06300c2 0x16242774063834a 0x219461681a500c6))) (q (q (w 0x32e2c4846a80c7 0x219461681a500c6 0x30b40d280ca80c7 0x61401d40cb90ca) (w 0x37c030403b88a6 0xe405981370266 0x32c084803b09de 0x219461681a500c6)) (q (w 0xec2c48c528077 0xee4328c2d034a 0x29a030c0891161 0x25ec62984ef0072) (w 0x219461681a50a4e 0x21c05b403b8076 0xec2358063830e 0x1f6a01dc865185a))))) (q (q (q (q (w 0x219461684ef08a6 0x61a044c03b0816 0x22401c846b010e 0x18a01cc865185a) (w 0x802031c865185a 0x11ec2ab8453005e 0x4cc01d800701be 0x69403185270212)) (q (w 0x42429380e10072 0xe400381a500c6 0x8ec06b8008800f 0xf3405280b3026e) (w 0x4cc06f8c3903de 0x314c23580390212 0x1c0d28c2d09de 0x307c12b400790ca))) (q (q (w 0xec4ab80068013 0x40403c8026800f 0x2e616846b0016 0x1f6a013c0b51249) (w 0x1d2017c18700e2 0x6ac41440398a02 0x8c27b403b9012 0xa011ca8b07ba)) (q (w 0x40409340338066 0x15ac2ab89e480c7 0x1c64328c2d0296 0xd5c350803b16cd) (w 0x20ec05d80568077 0x2434d86a50016 0xec0a5807100c2 0x1eac0038c2d10ca)))) (q (q (q (w 0x2e1ee83cc800f 0x7ec1ab80851815 0x267c02583cc80e3 0x134427f404b8886) (w 0x1c0c120407989fa 0x20fc3ba86590e42 0x144400e40878b02 0x2260898916803b)) (q (w 0x1db2052c5611029 0x1c8458f40a7819a 0x2d63d887a90167 0x1da205bc2490041) (w 0x13a2059c7750166 0x25bc367875d00b2 0x12043ae808900b3 0x31c48c40898eba))) (q (q (w 0x245c463872d0e0a 0x47407d8b9d0112 0x1a0c4c4876a8113 0xc5c01840cb8b76) (w 0xc644a8813122e 0x1da206bc76d0d39 0x142043c0870df6 0xe1c51940df86c6)) (q (w 0xa8404740e18452 0x3ec015889081ff 0x265c34e88f88203 0x11cc061859c8227) (w 0x244405b89e48187 0x41a05bc1f1089e 0x1ec48841078a26 0x47e0ed87f2823b)))))))) (q (q (q (q (q (q (q (w 0x38c07d808b1125 0x23e406388908117 0x12ac03b41239186 0x1e22092c0750e22) (w 0x414090831d06be 0xc5c50241058216 0x49e05b8ba48243 0x7c403a80371221)) (q (w 0x7640324129824e 0x1962b68bcb07aa 0x25c03d848703c9 0x4a4608888b00ca) (w 0x49c0f8818d117a 0x49e2918b7c812f 0x25e4f286a7012d 0xc2093c487024d))) (q (q (w 0x224c1bb8511023e 0x2dc47781250112 0x225448b88c7115e 0x32a044c0971822) (w 0x1d041238501041a 0xfec05440cb80ea 0x242c1bb8b5701a6 0x2a648b831710b6)) (q (w 0x121c0ed80cf0fe5 0xfc1d6835f0152 0x27d44ec87290f52 0x224c018871d0e3e) (w 0x167c044824b0196 0xc5c05b88ef0c3e 0x225415e88c7122e 0x22604b88af1822)))) (q (q (q (w 0x1ad408a803911f9 0x23bc044891906c6 0x225418b88af016e 0x25c46389171822) (w 0x224c03280308073 0x22bc05b88ef0136 0xe404b8c11118e 0x110413e86368063)) (q (w 0x119c1d789ed08c6 0x16ec00185850ef2 0xdc09386831216 0xde03a83e90a02) (w 0x49c3ac83cf0de5 0x64485810d00f6 0x2cf453080df029e 0xdc44988fd01de))) (q (q (w 0x27d4500896f13b2 0x1ca4396873112be 0xc448c83630e0a 0x304444a83170072) (w 0x23bc45788c7122e 0x6605b809710b6 0x4645cb81db042d 0xb405b8033031a)) (q (w 0x1b1200cc019031a 0x1d45f5402d8222 0x6461140318a02 0x3343b689968067) (w 0xc6c45889110116 0x1a9c0f888bd1116 0xce5d280331822 0x1bbc01f83450321))))) (q (q (q (q (w 0x244404580cd0e5a 0x22bc48b8895062e 0x4740f88c110066 0x36c03a403383e2) (w 0x3343b68580806f 0xc6c45880310116 0x304401988bd1116 0x244435381f100f6)) (q (w 0x1cb41a2803e8063 0xe629280cd0322 0x242c01b889306ee 0x22bc03d82490116) (w 0x244448b83171226 0xcc6088031112a 0x6660781f10032 0x7c40c6807b0011))) (q (q (w 0x31a00cc9110032 0x1f2c239831113ba 0x22ac45e888b1162 0x282a018c6a11822) (w 0x64188860714a2 0x1bc2d240318062 0x265c088810b0eea 0x41a019c13f027a)) (q (w 0x2ccc57b84190a2e 0xcc2df811100da 0xd9c14884bb0d8a 0x6ec01f83ad06d6) (w 0x222c18d83571012 0x213445980339822 0x22ac4588471117a 0xc635080311172)))) (q (q (q (w 0xc6c08080cd01ad 0x24c4498c111116 0x22c445e80310032 0x19605380d2806f) (w 0x222c18d88930116 0x11c4001839d008a 0x22f445880371172 0x252a01bc0310032)) (q (w 0xd1459e40458d36 0x1ee39686ef007e 0x51c044c317019a 0x224c6088101008a) (w 0xc400c80530126 0x158440e4097806e 0x11423885bf0282 0x2cc06c409b9286))) (q (q (w 0x214449889f0dee 0x201a053c0190492 0xd143998561007e 0x189c58887750282) (w 0x26c28580a708e2 0x6412480851126 0xc5c0598626814f 0x142c05381470f32)) (q (w 0x21444981010136 0x92400c80971822 0x224a04bc0370062 0x21404580cd00f6) (w 0x248c60888971422 0x92400c8037012e 0x13452f40378062 0x1346088242809b)))))) (q (q (q (q (q (w 0x14c04988fb1126 0x13647c88ab0032 0x22c449850b0071 0x30444488243010a) (w 0x23e4478804d11ea 0xc412480371156 0x3ec02c40318032 0x142c34e876d069e)) (q (w 0xde21380771126 0x1f0c35a89e31029 0xaf403b889301f6 0xdc45888971422) (w 0xc42138c1117ca 0x2040fb40378032 0x9241868195152a 0xc42138005006e))) (q (q (w 0xde5b380318032 0x6401b80530f4d 0x70201cc031114e 0x2ba40e8404d8062) (w 0x1dd41e783470e42 0x142c0698aef1622 0x2234042808b1126 0x1fc01b8249009a)) (q (w 0x235445380190072 0x214a01cc0311192 0x6543568043025e 0x1401b82490026) (w 0x640188039084e 0x155434a88be8063 0xde35080190062 0xe601f80cd0e59)))) (q (q (q (w 0xc6c01c85570081 0x10e00c88bd1116 0x1040a383170071 0x22402f4039808a) (w 0x155402180450072 0x92404288930202 0xc400c80371822 0x2aac4f486b0806f)) (q (w 0x640188037084e 0xe62aa87a6806f 0xdc45380190062 0x158434d80268063) (w 0xea01bcc53004f 0x15a01dc031031a 0xac41f380031526 0x152415d81d50436))) (q (q (w 0x156c2b0828f04e2 0x641248c53009e 0xee01d8031031a 0x63401d8557005d) (w 0x250a017c0310032 0xcda018c69d0226 0x119c060403b805e 0x116017893c8087)) (q (w 0xf8c17d81431501 0x13649f8a0b0ab2 0x1f2c1508aa91415 0x224c07d80c3127e) (w 0xbc455888b009a 0xec00c8c11008a 0x38c0a08b04809b 0x405687d1056a))))) (q (q (q (q (w 0x24fc00a83170ac2 0x14e07d8088809f 0x13e027889316f2 0xbc01d8045009a) (w 0x224a026cc110032 0x134001405785fa 0x3ca026c02f17ea 0x38c06640598a02)) (q (w 0x16431380ad0eda 0x19202cc31b1116 0x11c402c889301f6 0x22ac445831b1172) (w 0x3044022803b0032 0xec00c804f009a 0x24fc0178c11008a 0x1360178bf5005e))) (q (q (w 0x13e03086a51075 0x136017818d009a 0x198401483e11415 0x2a02014c005015a) (w 0x15641ef84831336 0x224c31580671416 0xc6c00082b50052 0x134608802f1116)) (q (w 0x224a02cc0190076 0x2de400080530052 0x134022802f00b2 0x24fc00c803b1822) (w 0x10c0fd4029805e 0x140409d80a11622 0x1a72021c0e300ea 0x16607d850b010e)))) (q (q (q (w 0x8342c08b3505f1 0x38c02182f50ef2 0x88c280831715f6 0x140428075002a) (w 0x30440178b788087 0x188c3d48b5680bf 0x1c741d680d313ea 0x33415a872d0eda)) (q (w 0xc5c02988b90002 0x10c449805f01f6 0x114608804d005e 0x2fd401480190076) (w 0x634017804f005e 0x6401787348033 0xbc49f802f0f22 0xa6350856e8033))) (q (q (w 0xa843e5806b0e15 0x31c3948a190916 0xa445588bd1162 0x17c420a8021064e) (w 0x1a8400c82830c0e 0x109c0f84021866e 0x8400c8283139a 0x11c40194021866e)) (q (w 0x21344598be51156 0x312014c0211172 0x20c3e580338526 0x304418d855901fa) (w 0xa40ca84270be2 0x840f882831172 0xcdc19286a10032 0x865b383330622))))))) (q (q (q (q (q (q (w 0x5404280c70b21 0xee2aa80a48053 0x1cc04e829b0019 0x3044445800d8746) (w 0x279448880e1031a 0x5e403840438042 0x12c03e80e70a56 0x15b448880d11796)) (q (w 0x1fa45dd804593ca 0x222c18d805d0066 0x54c00d80211822 0x6e01a80bd0086) (w 0x280460884db1115 0x224c5f5869d0ed2 0x151401a857b0036 0x15ac4f2401b915e))) (q (q (w 0x6c2b588b08067 0x3c200dc0bd13ca 0x6340708c11001a 0x3605e89e51222) (w 0x14040f98bfb09f9 0x25bc08686830efa 0x1cb407180f712ba 0x68401f8a730e52)) (q (w 0x244c2de8c1101e2 0xd44d68021001a 0xd141a38019156e 0x29ca006c6a710b6) (w 0x304407888fd0342 0x1a9c1a38345001a 0x1bc0f6400d8036 0x1bf445588b90206)))) (q (q (q (w 0x16442f180af0836 0x4fc09e8c11010a 0x38c20a88b11012 0xa042aa85611416) (w 0x4ec2a1822305fa 0x2bba00dc8bf109a 0x142c2388617031e 0x1642aa88b08087)) (q (w 0xc6c4458893117a 0x6445f801b1822 0x15a00dc00d0042 0x12e53980e301f6) (w 0x12a026c877100e 0x15844a58147062e 0xd1c1a28c11009a 0x4ec006801b0282))) (q (q (w 0x2c03c400d8042 0x1f2c4c588ab007a 0x1fa409a83a301fe 0x38c07580671126) (w 0x257c0c88193167a 0x63430380c70e52 0x6ec01f400b9116 0x224c5f58bfc8037)) (q (w 0x222c2bd80d10097 0x184c160404d9822 0x3ec1e989ff0f46 0x13445880d11126) (w 0x22d445f818d1156 0x13645c8c111116 0x1fa45ca802500b9 0x11e40af4025917a))))) (q (q (q (q (w 0x16c06a81fa809f 0xa6413384b313e6 0x244402285710946 0x2444242897b0af6) (w 0x16f40278bbb0006 0x15ec012804b008b 0xd42012c88b117a 0x1fa40e280e90e32)) (q (w 0x27c2025c84d1166 0x202402585270046 0x22c42de888b0066 0x2c45c804d004a) (w 0x304418d88bd1222 0x22fc010800d116a 0x2a1c1d640238032 0x25bc39482d10b8e))) (q (q (w 0x3ec377895f0122 0x8c4498b3d140a 0xc6c00588b90b7a 0x22d44888c111116) (w 0x22cc42688bd117e 0x2e00680210032 0xf5407283dd0dc9 0x177a011c5910532)) (q (w 0x3b41e640258806 0x1e401e83dd09e6 0x1a408240238046 0x181c01289c88067) (w 0xd745448c22804b 0xfc063867f0996 0x25bc39482590d06 0x28c377895f0512)))) (q (q (q (w 0xd44f289110326 0xf6353890d10b6 0x27c51d809d07e5 0x12e03986070542) (w 0xd7c148802d1609 0x6c5de834306ba 0x1a9c486885b189e 0xf4c58a402d8b7a)) (q (w 0x3445c58893003a 0x308c01682570c26 0x1b40018bbb0096 0x27944888ba500d6) (w 0x2e340d0803d006a 0x2c00c8ab71822 0x23f200ec021001a 0x257c0c880e30046))) (q (q (w 0x1a0a011c0c70e52 0x11428f887f016a 0x6845c686a713ca 0x242016c0350b7a) (w 0x2a2c4f84045956a 0x2adc4f2802d04ae 0x2e340d0804501c6 0x308c02288fd1822)) (q (w 0xf4033801d0046 0x1a9c6088b8d0342 0x24444f28035156e 0x3401080190016) (w 0x181c20d85de8017 0x8e20d8a0a803b 0x8a016c22304c9 0x3c40e40238446)))))) (q (q (q (q (q (w 0x15542b08a11001f 0x8c44980fb008a 0x84005800d0326 0x24f445e8867125a) (w 0xa011cc111146 0x156401181e101fe 0x113c005893d0c0e 0x66c2aa88968047)) (q (w 0x113c06381011136 0xa444986ef0eba 0x64010895f0e52 0x2fd407d819a806b) (w 0xd43c88b9f16f2 0x1d7439480291126 0x8400c86ef12be 0x7604a801c806b))) (q (q (w 0x224c02582230aaa 0x8400c81010056 0x21404c402b889e 0xac01ec59116f2) (w 0x8c01a81910006 0x2c00680210032 0x9456340239822 0x24f447c8025934e)) (q (w 0x9601281228057 0x45bc82b50241 0xac0148893004a 0x8fa012c0190042) (w 0xb44498101134e 0x19c01e802981c6 0x1ca44af81910326 0x8400c8023004a)))) (q (q (q (w 0x8e608800b001a 0x644012c0e304c9 0x248c05589968057 0xd62aa82231286) (w 0x11445889971171 0x15543b4802d01c6 0xaa016c015062e 0x88c01a802d12be)) (q (w 0x184c01889228057 0x1140ff87ff1642 0x24dc45e89431146 0x113c0118c110032) (w 0x257c3b486f10e9a 0x24ca016c00d0322 0xc6285819b0c4e 0x22c444b8a110089))) (q (q (w 0x1da401680310aaa 0x644377895f0eba 0x113c01588930202 0x2c608800d0032) (w 0x3a015c0230042 0x248c433892d0ac2 0x2fc4498b3d0aaa 0x3e45e88a311f2)) (q (w 0xc5c45580250089 0x561118015017e 0x22ac12181010089 0x12ea012c0211122) (w 0x1c9401f83ad05ba 0x222c18d88b90d52 0x1bbc4b788b3109a 0x225a016c95f0e52))))) (q (q (q (q (w 0x257c3b485550d3a 0xc5c02240318322 0x640c8802d0062 0xb62f185430042) (w 0x1afc3e480b9133d 0x64c0338033047e 0x1a743ba87330daa 0x22644248555112e)) (q (w 0x3e407d80f51116 0x224c0128427005a 0x64015800f002a 0x840058c11001a) (w 0x224a007c023031a 0x21415a8317140a 0x164449e800116f2 0x1dd439987b88003))) (q (q (w 0x24942af8581002e 0xdc4280852712f6 0x3ec07588931002 0x229418b804501c6) (w 0x400788bf1296 0x64006800b1822 0x1aac4f240018042 0x18c038400b8002)) (q (w 0x1abc0e7400d8212 0x15e400680550192 0x222c45e86ab1162 0x87432787ca801b) (w 0x257c4ae80030b3a 0xafc01f83cf0e52 0x342ab85c30082 0x10b405788ab0b72)))) (q (q (q (w 0x2b6c2c5859101c6 0x21417e82f50502 0x435580190446 0x222c45e80210016) (w 0x142006c13b1822 0x22c45f587e50d5e 0x1d62007c893117a 0x1a1410886f3021e)) (q (w 0x1d8c4fa867714c2 0x4f408d872900ce 0x104404803f01de 0x3ec007844d0aae) (w 0x1aac09d800d1126 0x8400585430002 0x6445a88bd109a 0x36608831b1116))) (q (q (w 0x2c428082df0405 0x2ec36386810e4a 0xdb4357820f12de 0x2c14377804106d2) (w 0x1aac0c8809113f6 0x22f442688b30002 0x3418d888b116a 0x304401080850b22)) (q (w 0x202200ac0190016 0x25ec45882270abe 0xdc43f485010a4e 0x8400a80e301d6) (w 0xc6c445800b0002 0x76c160400b9822 0x25bc3ae820b0e4a 0x1041b686af041e))))))))) (q (q (q (q (q (w 0x281404889fb0dde 0x224c00780fb167a 0x222c18d800d0016 0x435588bd116a) (w 0x434d80191822 0x2e111801c8003 0x202a006c001181d 0x3e45381410ac2)) (q (w 0x224c00580ff0745 0x644377875d0336 0x15640078c110052 0x63434d88d70c0e) (w 0x6446688d5114e 0x232400680210026 0x10a007c0011186 0x564618893108e))) (q (q (w 0x22340a682ad00a9 0x304417e80bb0ac2 0x4ec0a0880b002a 0x5646188cd114e) (w 0x13fc2c583cf0425 0x6441ce80e3010a 0x1da436a895d0006 0x5411189970eea)) (q (w 0x230c4688021001a 0x5e00088d50032 0x7628581171621 0x5400e80171125) (w 0x230c00788d100fe 0x235445388510042 0x23240068019119a 0x374429400f8002)))) (q (q (q (w 0x1405c84dd0d7e 0x160098677084e 0x141ea899f0091 0x4c0c68427047e) (w 0x640008021001e 0xe44534005801a 0x1cd4002800d0002 0x63400440018002)) (q (w 0x2b645c540058002 0x6340a580051776 0x1600081b1036a 0x6e40d5803b02ed) (w 0x52c2ab8001000a 0x160028001031a 0x9c4534009981e 0x4002818d040a))) (q (q (w 0x155c004400d8012 0x6340008005040a 0x2f845634001801a 0x164d38a0b0c0e) (w 0x1232001c04b0005 0xdc34e4007800e 0x11c5ab87af13b2 0x20d441482f1017e)) (q (w 0x20e42de8c2d1056 0x210441e808d136a 0x15fa004cc2d0002 0x16f434187af13b2) (w 0xd842b08802801b 0x3428580070036 0x244178975136a 0x210441a8829107a))))) (q (q (q (w 0x4119882b1072 0x232003c2f1185a 0x26d2004cc2d0002 0x26640474005800a) (w 0x20d460984ef01c2 0x11a006c6071056 0x20d4001800b0d3a 0x34063873113b2)) (q (w 0x1c00480050ab2 0x4420882b05e2 0x30b400089b5185a 0x21946168001049a) (w 0x9342aa89b48007 0x219461680010006 0x219441440038022 0xc3508c2d005e))) (q (w 0xbc432801e800b 0x440028003185a 0x30b400087a08007 0x209a001c0110006) (w 0x30b400080031822 0x3d5801110ca 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h61 h95 h97 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3939,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z902 82),(R u98 Z1827 98),Z2767⟩,⟨⟨Z335,(R Z4029 u23 23),Z335,Z335⟩,Z1167,Z2042,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z542,Z4116,Z542,Z542⟩,Z1370,Z2223,Z3496⟩,⟨(R u110 Z713 110),Z1539,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3787⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3961,(R u65 Z115 65),(R u65 Z115 65)⟩,Z963,Z1881,Z2871⟩,⟨⟨Z388,Z4047,Z388,Z388⟩,Z1218,Z2064,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z590,Z4138,Z590,Z590⟩,Z1424,Z2253,Z3579⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1599 95) 127),Z2604,Z3832⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3979,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1010 82),(R u98 Z1937 98),(R u61 Z2917 61)⟩,⟨⟨(R u65 Z440 65),Z4065,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1265,(R Z2112 u97 97),Z3319⟩,⟨⟨Z621,Z4162,Z621,Z621⟩,Z1453,Z2275,Z3651⟩,⟨Z791,(R u34 (R u1 Z1669 1) 34),Z2654,Z3895⟩⟩,⟨⟨⟨Z287,Z4008,Z287,Z287⟩,(R u18 Z1088 18),(R (R Z2008 u111 111) u119 119),Z2978⟩,⟨⟨(R Z510 u66 66),Z4091,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1316 82),Z2174,Z3434⟩,⟨Z652,Z1503,(R u110 Z2365 110),Z3722⟩,⟨Z819,Z1779,(R Z2699 u114 114),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z910 82),(R u98 Z1837 98),Z2782⟩,⟨⟨Z342,(R Z4033 u23 23),Z342,Z342⟩,Z1182,Z2046,Z3113⟩,⟨⟨Z547,Z4123,Z547,Z547⟩,(R u95 Z1384 95),Z2228,Z3505⟩,⟨(R u110 Z717 110),Z1546,(R (R Z2486 u111 111) u128 128),Z3794⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3965,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,Z1893,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z402,Z4051,Z402,Z402⟩,Z1225,Z2077,(R u61 Z3149 61)⟩,⟨⟨Z601,Z4145,Z601,Z601⟩,Z1432,Z2257,Z3614⟩,⟨Z779,(R (R Z1629 u31 31) u64 64),(R (R Z2620 u55 55) u59 59),Z3858⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3983,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1053,(R u110 (R u98 Z1948 98) 110),(R u61 Z2931 61)⟩,⟨⟨(R u65 Z447 65),Z4070,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1277,(R u34 Z2125 34),Z3325⟩,⟨⟨Z626,Z4166,Z626,Z626⟩,(R Z1468 u31 31),(R u110 Z2307 110),Z3680⟩,⟨Z795,(R u98 Z1736 98),Z2678,Z3901⟩⟩,⟨⟨⟨Z302,Z4015,Z302,Z302⟩,(R u82 Z1109 82),Z2013,Z2995⟩,⟨⟨Z517,Z4099,Z517,Z517⟩,(R u82 Z1325 82),(R (R Z2193 u47 47) u59 59),Z3458⟩,⟨Z659,Z1513,(R u110 Z2370 110),Z3758⟩,⟨Z824,Z1789,Z2732,Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3950,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z937,(R u98 Z1841 98),Z2789⟩,⟨⟨Z346,Z4038,Z346,Z346⟩,Z1200,Z2053,(R Z3121 u123 123)⟩,⟨⟨Z556,Z4128,Z556,Z556⟩,Z1398,Z2233,Z3559⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1586 95) 127),(R (R Z2537 u97 97) u114 114),Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3970,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R Z1901 u97 97),Z2901⟩,⟨⟨Z406,Z4056,Z406,Z406⟩,Z1229,Z2093,(R (R Z3203 u46 46) u64 64)⟩,⟨⟨Z612,Z4153,Z612,Z612⟩,Z1438,Z2262,Z3618⟩,⟨Z783,(R u95 Z1637 95),(R (R Z2641 u119 119) u123 123),Z3864⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3987,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1065,Z1959,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z460,Z4075,Z460,Z460⟩,(R u18 Z1293 18),(R u98 Z2145 98),Z3335⟩,⟨Z632,(R u95 Z1484 95),(R u110 Z2356 110),Z3688⟩,⟨Z810,Z1752,Z2682,Z3906⟩⟩,⟨⟨⟨(R Z321 u23 23),(R Z4019 u23 23),(R Z321 u23 23),(R Z321 u23 23)⟩,(R u82 Z1120 82),Z2019,Z3003⟩,⟨⟨Z522,Z4105,Z522,Z522⟩,Z1341,Z2200,Z3464⟩,⟨Z665,Z1525,(R u110 Z2377 110),Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1794 u97 97),(R (R Z2747 u119 119) u125 125),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3956,(R u1 Z100 1),(R u1 Z100 1)⟩,Z952,Z1856,(R Z2802 u114 114)⟩,⟨⟨Z377,Z4042,Z377,Z377⟩,Z1212,Z2057,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z562,Z4132,Z562,Z562⟩,Z1404,Z2241,Z3572⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1594 95) 127),(R u34 (R u18 Z2557 18) 34),Z3828⟩⟩,⟨⟨⟨Z172,Z3975,Z172,Z172⟩,(R u82 Z1000 82),(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1238,Z2102,(R u110 Z3223 110)⟩,⟨⟨Z617,Z4157,Z617,Z617⟩,Z1442,Z2268,Z3635⟩,⟨Z787,(R Z1658 u128 128),(R (R Z2646 u119 119) u123 123),Z3872⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3995,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1074,(R (R Z1983 u47 47) u55 55),Z2965⟩,⟨⟨Z486,Z4079,Z486,Z486⟩,(R u18 Z1303 18),(R u110 (R u98 Z2154 98) 110),Z3359⟩,⟨Z646,(R Z1498 u125 125),(R u110 Z2361 110),Z3706⟩,⟨Z815,Z1766,Z2692,Z3914⟩⟩,⟨⟨⟨Z331,(R Z4024 u23 23),Z331,Z331⟩,Z1158,Z2031,(R Z3017 u114 114)⟩,⟨⟨Z530,Z4112,Z530,Z530⟩,(R (R Z1366 u31 31) u59 59),(R Z2218 u111 111),Z3489⟩,⟨Z679,Z1534,(R u110 Z2381 110),Z3769⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3940,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z903 82),(R u98 Z1828 98),Z2768⟩,⟨⟨Z336,(R Z4030 u23 23),Z336,Z336⟩,(R u95 Z1169 95),Z2043,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z543,Z4119,Z543,Z543⟩,(R u95 Z1372 95),Z2224,Z3498⟩,⟨Z714,Z1540,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3789⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3962,(R u65 Z116 65),(R u65 Z116 65)⟩,Z964,Z1886,Z2878⟩,⟨⟨Z395,Z4048,Z395,Z395⟩,Z1222,Z2065,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z593,Z4139,Z593,Z593⟩,Z1426,Z2254,Z3589⟩,⟨(R Z772 u111 111),(R u95 Z1600 95),(R (R Z2615 u55 55) u59 59),Z3848⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3980,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1011 82),(R u110 (R u98 Z1942 98) 110),(R u61 Z2918 61)⟩,⟨⟨(R u65 Z441 65),Z4067,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1268,(R Z2115 u97 97),Z3321⟩,⟨⟨Z622,Z4163,Z622,Z622⟩,(R u61 Z1454 61),Z2276,Z3661⟩,⟨Z792,(R u34 Z1723 34),Z2655,Z3896⟩⟩,⟨⟨⟨Z288,Z4011,Z288,Z288⟩,(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),Z2990⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,(R u82 Z1319 82),Z2179,Z3439⟩,⟨Z653,Z1504,(R u110 Z2367 110),Z3724⟩,⟨Z821,Z1780,Z2700,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3946,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1838 98),Z2783⟩,⟨⟨Z343,Z4034,Z343,Z343⟩,Z1196,Z2047,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z548,Z4124,Z548,Z548⟩,Z1394,Z2229,Z3506⟩,⟨Z718,Z1547,Z2488,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3966,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z971 18),Z1894,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z403,Z4053,Z403,Z403⟩,Z1226,Z2080,Z3177⟩,⟨⟨Z607,Z4147,Z607,Z607⟩,Z1433,Z2258,Z3615⟩,⟨Z780,(R (R Z1630 u31 31) u64 64),Z2623,Z3860⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3984,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1058,(R u110 (R u98 Z1949 98) 110),Z2946⟩,⟨⟨(R u65 Z449 65),Z4071,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1280,(R u34 Z2131 34),Z3327⟩,⟨⟨Z627,Z4167,Z627,Z627⟩,(R u95 Z1474 95),(R u110 Z2309 110),Z3683⟩,⟨Z796,(R u98 Z1739 98),Z2679,Z3902⟩⟩,⟨⟨⟨Z309,Z4016,Z309,Z309⟩,(R u82 Z1113 82),Z2014,Z2997⟩,⟨⟨Z518,Z4101,Z518,Z518⟩,(R u82 Z1328 82),(R (R Z2195 u47 47) u59 59),Z3460⟩,⟨Z660,Z1514,(R u110 Z2371 110),Z3759⟩,⟨Z826,Z1790,Z2733,Z3925⟩⟩⟩,⟨⟨⟨⟨Z88,Z3951,Z88,Z88⟩,(R Z938 u23 23),Z1850,Z2793⟩,⟨⟨Z347,Z4039,Z347,Z347⟩,Z1202,Z2054,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z557,Z4129,Z557,Z557⟩,Z1399,Z2235,Z3560⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1588 95) 127),(R (R Z2538 u97 97) u114 114),Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R Z1903 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4057,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1230,Z2094,(R u110 Z3220 110)⟩,⟨⟨Z613,Z4154,Z613,Z613⟩,Z1439,Z2265,Z3619⟩,⟨Z784,(R u95 Z1638 95),(R (R Z2642 u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3988,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1069,Z1965,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z471,Z4076,Z471,Z471⟩,(R u18 Z1296 18),(R u110 (R u98 Z2148 98) 110),Z3337⟩,⟨Z634,(R u95 Z1485 95),(R u110 Z2357 110),Z3697⟩,⟨Z812,Z1763,Z2683,Z3907⟩⟩,⟨⟨⟨Z328,(R Z4020 u23 23),Z328,Z328⟩,(R u82 Z1121 82),Z2020,Z3004⟩,⟨⟨Z524,Z4109,Z524,Z524⟩,Z1349,Z2205,Z3465⟩,⟨Z666,Z1530,(R u110 Z2378 110),Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1795 u97 97),(R (R Z2748 u119 119) u125 125),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3958,(R u1 Z101 1),(R u1 Z101 1)⟩,Z953,Z1867,(R Z2804 u114 114)⟩,⟨⟨Z378,Z4044,Z378,Z378⟩,Z1215,Z2058,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z564,Z4135,Z564,Z564⟩,Z1407,Z2242,Z3575⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1595 95) 127),(R u34 (R u18 Z2560 18) 34),Z3829⟩⟩,⟨⟨⟨Z176,Z3976,Z176,Z176⟩,(R u82 Z1007 82),(R u34 Z1918 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4062,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1247,Z2103,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z618,Z4159,Z618,Z618⟩,Z1443,Z2269,Z3637⟩,⟨Z788,(R u34 (R u1 Z1663 1) 34),Z2647,Z3874⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3997,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1076,(R (R Z1984 u47 47) u55 55),Z2966⟩,⟨⟨Z488,Z4081,Z488,Z488⟩,(R u18 Z1305 18),(R u98 Z2157 98),Z3388⟩,⟨Z648,Z1500,(R u110 Z2362 110),Z3716⟩,⟨Z816,Z1769,Z2693,Z3915⟩⟩,⟨⟨⟨Z332,(R Z4025 u23 23),Z332,Z332⟩,(R u95 Z1160 95),Z2039,Z3071⟩,⟨⟨Z531,Z4113,Z531,Z531⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3491⟩,⟨(R Z694 u46 46),Z1535,Z2435,Z3773⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),Z2753,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3943 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z906 82),(R u98 Z1829 98),Z2778⟩,⟨⟨Z340,(R Z4031 u23 23),Z340,Z340⟩,(R u95 Z1172 95),Z2044,Z3111⟩,⟨⟨Z544,Z4121,Z544,Z544⟩,(R u95 Z1373 95),Z2226,Z3500⟩,⟨(R u110 Z715 110),Z1541,(R (R Z2460 u47 47) u64 64),Z3791⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3963 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,Z967,Z1888,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z400,Z4049,Z400,Z400⟩,Z1223,Z2068,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z594,Z4140,Z594,Z594⟩,Z1429,Z2255,Z3602⟩,⟨Z777,Z1606,(R (R Z2616 u55 55) u59 59),Z3849⟩⟩,⟨⟨⟨Z194,(R Z3981 u23 23),Z194,Z194⟩,Z1021,(R u98 Z1943 98),(R u61 Z2919 61)⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1271,Z2117,Z3323⟩,⟨⟨Z624,Z4164,Z624,Z624⟩,(R u61 Z1457 61),(R u61 Z2295 61),Z3665⟩,⟨Z793,(R u34 (R Z1729 u2 2) 34),Z2665,Z3897⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4012,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1103 82),(R (R Z2010 u111 111) u119 119),Z2992⟩,⟨⟨Z513,Z4095,Z513,Z513⟩,(R u82 Z1322 82),Z2185,Z3445⟩,⟨Z654,Z1510,(R u110 Z2368 110),Z3741⟩,⟨Z822,Z1781,(R u61 Z2705 61),(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3947,(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,(R u98 Z1839 98),Z2787⟩,⟨⟨Z344,Z4035,Z344,Z344⟩,Z1197,Z2051,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z551,Z4125,Z551,Z551⟩,Z1395,Z2230,Z3524⟩,⟨Z724,Z1548,Z2513,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3967,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),Z1898,Z2897⟩,⟨⟨Z404,Z4054,Z404,Z404⟩,Z1227,Z2089,(R u61 Z3182 61)⟩,⟨⟨Z608,Z4149,Z608,Z608⟩,Z1436,Z2259,Z3616⟩,⟨Z781,(R (R Z1631 u31 31) u64 64),Z2630,Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3985,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1059,(R u98 Z1950 98),Z2947⟩,⟨⟨(R u65 Z450 65),Z4073,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1282,(R u34 Z2132 34),Z3328⟩,⟨Z628,(R u95 Z1475 95),(R u110 Z2311 110),Z3684⟩,⟨Z797,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2680,Z3903⟩⟩,⟨⟨⟨Z315,(R Z4017 u23 23),Z315,Z315⟩,(R u82 Z1115 82),Z2016,Z2998⟩,⟨⟨Z519,Z4103,Z519,Z519⟩,(R u82 Z1329 82),(R (R Z2196 u47 47) u59 59),Z3462⟩,⟨Z663,Z1515,(R u110 Z2374 110),Z3760⟩,⟨(R u18 (R u1 Z833 1) 18),Z1791,Z2736,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3952,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z940 u23 23),Z1852,Z2794⟩,⟨⟨Z348,Z4040,Z348,Z348⟩,Z1210,Z2055,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z558,Z4130,Z558,Z558⟩,Z1400,Z2236,Z3561⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1589 95) 127),(R (R Z2539 u97 97) u114 114),Z3823⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3972,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z997 82),Z1905,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4059,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1235,Z2096,Z3221⟩,⟨⟨Z615,Z4155,Z615,Z615⟩,Z1440,Z2266,Z3620⟩,⟨Z785,(R u95 Z1640 95),(R Z2644 u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3991,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1070,(R (R Z1979 u47 47) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z478,Z4077,Z478,Z478⟩,(R u18 Z1297 18),(R u98 Z2151 98),Z3339⟩,⟨Z643,(R u95 Z1487 95),(R u110 Z2358 110),Z3703⟩,⟨Z813,Z1764,Z2690,Z3908⟩⟩,⟨⟨⟨Z329,(R Z4022 u23 23),Z329,Z329⟩,Z1156,Z2021,(R Z3015 u114 114)⟩,⟨⟨Z525,Z4110,Z525,Z525⟩,(R (R Z1363 u31 31) u59 59),Z2211,Z3467⟩,⟨Z671,Z1532,(R u110 Z2379 110),Z3764⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1796 u97 97),(R (R Z2750 u119 119) u125 125),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3959,(R u1 Z102 1),(R u1 Z102 1)⟩,Z961,Z1877,(R Z2805 u114 114)⟩,⟨⟨Z386,Z4045,Z386,Z386⟩,Z1216,Z2059,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z586,Z4136,Z586,Z586⟩,Z1412,Z2250,Z3577⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1597 95) 127),(R u34 (R u18 Z2561 18) 34),Z3830⟩⟩,⟨⟨⟨Z184,Z3977,Z184,Z184⟩,(R u82 Z1008 82),(R u98 Z1932 98),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z426 1),Z4063,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1248,Z2106,Z3317⟩,⟨⟨Z619,Z4160,Z619,Z619⟩,Z1445,Z2270,Z3639⟩,⟨Z789,(R u34 (R u1 Z1666 1) 34),Z2652,Z3875⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3998,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1082 18),Z1988,Z2969⟩,⟨⟨Z497,Z4083,Z497,Z497⟩,(R u18 Z1306 18),(R u110 (R u98 Z2160 98) 110),Z3399⟩,⟨Z650,Z1501,(R u110 Z2363 110),Z3719⟩,⟨Z817,Z1777,(R Z2696 u114 114),Z3916⟩⟩,⟨⟨⟨Z333,(R Z4026 u23 23),Z333,Z333⟩,Z1161,Z2040,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z532,Z4114,Z532,Z532⟩,(R u95 Z1368 95),(R (R Z2221 u111 111) u123 123),Z3493⟩,⟨(R Z695 u46 46),Z1536,Z2453,Z3774⟩,⟨(R u18 Z891 18),(R u34 Z1813 34),Z2755,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z907 82),(R u98 Z1836 98),Z2781⟩,⟨⟨Z341,(R Z4032 u23 23),Z341,Z341⟩,(R Z1178 u119 119),Z2045,Z3112⟩,⟨⟨Z545,Z4122,Z545,Z545⟩,(R u95 Z1379 95),Z2227,Z3501⟩,⟨(R u110 Z716 110),Z1545,(R u110 Z2476 110),Z3792⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3964,(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,Z1892,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z401,Z4050,Z401,Z401⟩,Z1224,Z2076,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z597,Z4143,Z597,Z597⟩,Z1430,Z2256,Z3613⟩,⟨Z778,(R (R Z1628 u31 31) u64 64),(R (R Z2619 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3982 u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1046 u23 23),(R u98 Z1944 98),Z2922⟩,⟨⟨(R u65 Z446 65),Z4069,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1274,(R u34 Z2119 34),Z3324⟩,⟨⟨Z625,Z4165,Z625,Z625⟩,(R u61 Z1466 61),(R (R Z2298 u46 46) u47 47),Z3670⟩,⟨Z794,(R u98 Z1735 98),Z2670,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z300,Z4013,Z300,Z300⟩,(R u82 Z1107 82),Z2011,Z2994⟩,⟨⟨Z516,Z4097,Z516,Z516⟩,(R u82 Z1323 82),(R (R Z2191 u47 47) u59 59),Z3452⟩,⟨Z657,Z1512,(R u110 Z2369 110),Z3756⟩,⟨Z823,Z1782,(R u61 Z2708 61),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R u98 Z1840 98),Z2788⟩,⟨⟨Z345,Z4036,Z345,Z345⟩,Z1199,Z2052,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z554,Z4127,Z554,Z554⟩,Z1397,Z2231,Z3553⟩,⟨Z735,(R u127 (R u95 Z1583 95) 127),Z2525,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3969,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z982 18),(R Z1900 u97 97),Z2898⟩,⟨⟨Z405,Z4055,Z405,Z405⟩,Z1228,Z2091,(R u61 Z3184 61)⟩,⟨⟨Z609,Z4151,Z609,Z609⟩,Z1437,Z2261,Z3617⟩,⟨Z782,(R u95 Z1634 95),Z2636,Z3863⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3986,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1064,Z1958,Z2958⟩,⟨⟨(R u65 Z452 65),Z4074,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1290 18),(R u34 Z2137 34),Z3333⟩,⟨Z630,Z1478,(R (R Z2328 u111 111) u125 125),Z3686⟩,⟨Z804,Z1746,Z2681,Z3904⟩⟩,⟨⟨⟨Z318,(R Z4018 u23 23),Z318,Z318⟩,(R u82 Z1119 82),Z2017,Z3001⟩,⟨⟨Z521,Z4104,Z521,Z521⟩,(R u82 Z1332 82),Z2198,Z3463⟩,⟨Z664,Z1516,(R u110 Z2375 110),Z3761⟩,⟨(R u18 (R u1 Z836 1) 18),Z1792,Z2745,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3955,(R u1 Z99 1),(R u1 Z99 1)⟩,Z950,Z1854,Z2795⟩,⟨⟨Z352,Z4041,Z352,Z352⟩,Z1211,Z2056,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z559,Z4131,Z559,Z559⟩,Z1401,Z2240,Z3566⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1592 95) 127),(R u34 (R u18 Z2551 18) 34),Z3826⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3973,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z998 82),(R u34 Z1906 34),(R Z2908 u119 119)⟩,⟨⟨(R u1 Z421 1),Z4060,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1236,Z2100,(R u110 Z3222 110)⟩,⟨⟨Z616,Z4156,Z616,Z616⟩,Z1441,Z2267,Z3632⟩,⟨Z786,Z1644,(R (R Z2645 u119 119) u123 123),Z3869⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3994,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1072,(R (R Z1982 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z484 u2 2),Z4078,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1302 18),(R u98 Z2152 98),Z3351⟩,⟨Z645,Z1490,(R u110 Z2359 110),Z3704⟩,⟨Z814,Z1765,Z2691,Z3909⟩⟩,⟨⟨⟨Z330,(R Z4023 u23 23),Z330,Z330⟩,(R u95 Z1157 95),Z2025,(R Z3016 u114 114)⟩,⟨⟨Z529,Z4111,Z529,Z529⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3488⟩,⟨Z677,Z1533,(R u110 Z2380 110),Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,(R Z2751 u125 125),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3960,(R u1 Z103 1),(R u1 Z103 1)⟩,Z962,Z1880,Z2859⟩,⟨⟨Z387,Z4046,Z387,Z387⟩,Z1217,Z2063,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z588,Z4137,Z588,Z588⟩,Z1413,Z2252,Z3578⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1598 95) 127),Z2594,Z3831⟩⟩,⟨⟨⟨Z185,Z3978,Z185,Z185⟩,(R u82 Z1009 82),(R u110 (R u98 Z1936 98) 110),Z2912⟩,⟨⟨(R u65 Z437 65),Z4064,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1260,Z2109,Z3318⟩,⟨⟨Z620,Z4161,Z620,Z620⟩,Z1447,Z2271,Z3641⟩,⟨Z790,(R u34 (R u1 Z1668 1) 34),Z2653,Z3881⟩⟩,⟨⟨⟨Z275,Z4000,Z275,Z275⟩,(R u18 Z1087 18),(R (R Z2005 u111 111) u119 119),Z2977⟩,⟨⟨Z498,Z4085,Z498,Z498⟩,Z1311,Z2170,Z3418⟩,⟨Z651,Z1502,(R u110 Z2364 110),Z3721⟩,⟨Z818,Z1778,(R Z2697 u114 114),Z3917⟩⟩,⟨⟨⟨Z334,(R Z4028 u23 23),Z334,Z334⟩,(R u95 Z1166 95),Z2041,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z539,Z4115,Z539,Z539⟩,Z1369,(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨Z702,Z1538,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2757,Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
