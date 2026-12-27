import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362632278) (lf 90119) (lf 90119)) (lf 417827) (lf 5973286983) (lf 134706483585203)) (node (node (lf 112710479093899) (lf 136352327729216) (lf 112710479093899) (lf 112710479093899)) (lf 4094009387) (lf 114912656949392) (lf 3195139)) (node (lf 29138736029715) (lf 133602810945683) (lf 136903761928345) (lf 3293509)) (node (lf 32437673615371) (lf 35738222026781) (lf 127558852821158) (lf 126453501706256))) (node (node (node (lf 2617368583) (lf 102266258800686) (lf 2617368583) (lf 2617368583)) (lf 1482925) (lf 15638143177) (lf 139104933028021)) (node (node (lf 96216999387275) (lf 16241279054) (lf 96216999387275) (lf 96216999387275)) (lf 1433647) (lf 1089988771796639890) (lf 3211543)) (node (lf 47830836387863) (lf 12685090997) (lf 120960977551514) (lf 3359067)) (node (lf 85837127663781805736280076) (lf 106115557073053) (lf 136905372803273) (lf 15369175064))) (node (node (node (lf 9740205152083120300038) (lf 639030) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1384489) (lf 7315497035) (lf 712759)) (node (node (lf 114910844559503) (lf 131956025983066) (lf 114910844559503) (lf 114910844559503)) (lf 62126769446959) (lf 16443416725) (lf 3260709)) (node (lf 84626873552489231146975240) (lf 35737953558569) (lf 139103053766813) (lf 3342697)) (node (lf 17044242358287) (lf 1441187618913386528) (lf 68727060930637) (lf 126454307012636))) (node (node (node (lf 5033385995) (lf 12483035194) (lf 5033385995) (lf 5033385995)) (lf 15637881001) (lf 44535523139599) (lf 1121530463204868280)) (node (node (lf 1812127763) (lf 16242221170) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 118211594469526) (lf 3359035)) (node (lf 7969714099905612644488) (lf 1116998273120764072) (lf 1089997568963535010) (lf 3391869)) (node (lf 53330676293663) (lf 1876173) (lf 1657386792527921200) (lf 827422)))) (node (node (node (node (lf 1138823) (lf 1335392) (lf 1138823) (lf 1138823)) (lf 1859747) (lf 5436416009) (lf 1099011914909499570)) (node (node (lf 918828891648401546) (lf 14630469699) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315365933) (lf 63228026200147) (lf 3449251)) (node (lf 86321931657363) (lf 1089973376418857106) (lf 1794139) (lf 3342663)) (node (lf 120407060603027) (lf 68723839311917) (lf 1908841) (lf 138548129792016))) (node (node (node (lf 4765048839) (lf 117659421818926) (lf 4765048839) (lf 4765048839)) (lf 1368103) (lf 1663051) (lf 9150688575524852891828)) (node (node (lf 95667176464518) (lf 14362083414) (lf 95667176464518) (lf 95667176464518)) (lf 1360112928808026126) (lf 6241853525) (lf 3391773)) (node (lf 30238650327047) (lf 16443220149) (lf 53332555817037) (lf 3539291)) (node (lf 121506572230797) (lf 139100905906333) (lf 8855486620552901755048) (lf 136349643374616))) (node (node (node (lf 110511187370119) (lf 827446) (lf 110511187370119) (lf 110511187370119)) (lf 3825606697) (lf 6241755149) (lf 8121131065)) (node (node (lf 114910844559497) (lf 827488) (lf 114910844559497) (lf 114910844559497)) (lf 35737416572945) (lf 5973401671) (lf 3244331)) (node (lf 101715094462613) (lf 35737953542169) (lf 995415378645057692) (lf 3285391)) (node (lf 1288047087694561294) (lf 12953526449) (lf 16980517101) (lf 138548935098396))) (node (node (node (lf 13624254603) (lf 131953878499386) (lf 13624254603) (lf 13624254603)) (lf 32438747504683) (lf 1504245711217672206) (lf 1711436585662906428)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 132504104607889) (lf 66526426882073) (lf 3326269)) (node (lf 7969822190145161560200) (lf 1414163272302936090) (lf 1876195) (lf 3383707)) (node (lf 53330676293661) (lf 56630151028807) (lf 132507057856689) (lf 16241279006)))) (node (node (node (node (lf 1335435) (lf 16107044899) (lf 1335435) (lf 1335435)) (lf 434221) (lf 99135754527527676485877768) (lf 112434528969722038816768052)) (node (node (lf 17043571204103) (lf 16241279043) (lf 17043571204103) (lf 17043571204103)) (lf 15906218155) (lf 133605092925651) (lf 3211529)) (node (lf 117108525703317) (lf 3825639445) (lf 1558296054712582170) (lf 3359055)) (node (lf 120409073868939) (lf 139101174472891) (lf 66528037642281) (lf 95667712540696))) (node (node (node (lf 13355786375) (lf 126455514972206) (lf 13355786375) (lf 13355786375)) (lf 88859811120682653817520134) (lf 14698520779) (lf 991335)) (node (node (lf 44532435656719) (lf 131955757547606) (lf 44532435656719) (lf 44532435656719)) (lf 11745452199) (lf 14564368595) (lf 3408159)) (node (lf 118207768879251) (lf 3825655847) (lf 68725987057749) (lf 3408225)) (node (lf 121508719730837) (lf 1581243) (lf 15906660523) (lf 10469425180))) (node (node (node (lf 900812294115631238) (lf 16241279030) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653543) (lf 13758980237) (lf 136905641238713)) (node (node (lf 7674638247921714299016) (lf 16241279072) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524526737) (lf 119311441748167) (lf 3408175)) (node (lf 119307280507017) (lf 106115288703129) (lf 53332555735073) (lf 3506545)) (node (lf 18144022470673) (lf 581699) (lf 16980484269) (lf 442398))) (node (node (node (lf 11476885643) (lf 12885540928) (lf 11476885643) (lf 11476885643)) (lf 12550774955) (lf 62127843434569) (lf 139104664395965)) (node (node (lf 12013723795) (lf 133057014022256) (lf 12013723795) (lf 12013723795)) (lf 8855301943827363070096) (lf 66526963769369) (lf 3440961)) (node (lf 32437673631771) (lf 12685107355) (lf 1892455) (lf 10939924496)) (node (lf 53330676293649) (lf 127008023060679) (lf 132506990543024) (lf 442403)))) (node (node (node (node (lf 1006706695) (lf 16643981347) (lf 1006706695) (lf 1006706695)) (lf 1482915) (lf 13490512009) (lf 139104664576213)) (node (node (lf 43432789794827) (lf 786510) (lf 43432789794827) (lf 43432789794827)) (lf 12684992653) (lf 120410953375891) (lf 3490065)) (node (lf 1237015) (lf 12416622771) (lf 121510733373595) (lf 3539279)) (node (lf 1286173) (lf 139100906021037) (lf 132506789404841) (lf 10201186328))) (node (node (node (lf 11208417415) (lf 138550143057966) (lf 11208417415) (lf 11208417415)) (lf 783718705347707014) (lf 119860459298954) (lf 942167)) (node (node (lf 97316511015053) (lf 14630518874) (lf 97316511015053) (lf 97316511015053)) (lf 62125695688749) (lf 16443449557) (lf 3522847)) (node (lf 1253401) (lf 3691307031) (lf 139103053766869) (lf 3539297)) (node (lf 8117414157133615939732) (lf 1581121) (lf 15839346858) (lf 117658213859356))) (node (node (node (lf 1812062219) (lf 12482797626) (lf 1812062219) (lf 1812062219)) (lf 12416589993) (lf 15906611405) (lf 136905574121656)) (node (node (lf 1204243) (lf 15436914790) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 118761685926086) (lf 3162419)) (node (lf 119307280490633) (lf 136902151184553) (lf 1585320401323032608) (lf 3449251)) (node (lf 35736342749209) (lf 1679561) (lf 132507057627309) (lf 639006))) (node (node (node (lf 1155085) (lf 15369502784) (lf 1155085) (lf 1155085)) (lf 12550758539) (lf 62128917192721) (lf 139104597278908)) (node (node (lf 14161436819) (lf 138554706460786) (lf 14161436819) (lf 14161436819)) (lf 63225878470707) (lf 136903762043081) (lf 3547567)) (node (lf 32437539397643) (lf 846779546229620890) (lf 128108608643271) (lf 105562780467216)) (node (lf 106113677861009) (lf 117661167575174) (lf 7852679251) (lf 12885426211))))) (node (node (node (node (node (lf 286727) (lf 14630469667) (lf 286727) (lf 286727)) (lf 1368227) (lf 7047028807) (lf 134156727894226)) (node (node (lf 95118293082253) (lf 138551351017536) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 131955422757008) (lf 3293443)) (node (lf 29139004497941) (lf 133603213598867) (lf 1117012018962530504) (lf 3342661)) (node (lf 50029859659787) (lf 68723839311931) (lf 1044962122311188646) (lf 131951059927056))) (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (lf 1876141) (lf 14564270217) (lf 136905641074869)) (node (node (lf 96216999387271) (lf 16643981390) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899417126) (lf 1089990970819895442) (lf 3424537)) (node (lf 47832447000599) (lf 12416622741) (lf 120410617757850) (lf 3391835)) (node (lf 121506840682651) (lf 139101174472877) (lf 136905372803241) (lf 126454038577176))) (node (node (node (lf 9740205152083657170950) (lf 14362001462) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288670247) (lf 7315529805) (lf 2039929)) (node (node (lf 97316510998665) (lf 133055537627226) (lf 97316510998665) (lf 97316510998665)) (lf 62125695688721) (lf 9003002018649834406036) (lf 3309861)) (node (lf 84628054252200188107210772) (lf 35737953558553) (lf 139103053717661) (lf 3178861)) (node (lf 10551681742394114621454) (lf 1441187618644951072) (lf 68727060930605) (lf 131951865233436))) (node (node (node (lf 5033517067) (lf 12483076154) (lf 5033517067) (lf 5033517067)) (lf 15637749897) (lf 1504246261309063238) (lf 2072701)) (node (node (lf 3422773267) (lf 16644874360) (lf 3422773267) (lf 3422773267)) (lf 106114751733905) (lf 1777753) (lf 3391803)) (node (lf 7969822190145161576596) (lf 1531963) (lf 860261) (lf 3416479)) (node (lf 35736342732825) (lf 1876181) (lf 1657386792527724592) (lf 1875998)))) (node (node (node (node (lf 1204359) (lf 1876131) (lf 1204359) (lf 1204359)) (lf 368675) (lf 7047159881) (lf 133605831098546)) (node (node (lf 918828892453707914) (lf 786499) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686315) (lf 63228026183699) (lf 3482023)) (node (lf 117108257235091) (lf 1482805) (lf 51133398212635) (lf 3375433)) (node (lf 102814874558603) (lf 68723839311901) (lf 66528037642343) (lf 85772107743256))) (node (node (node (lf 9597689991) (lf 119858445107246) (lf 9597689991) (lf 9597689991)) (lf 30239724216359) (lf 50033081294923) (lf 9298262528114529304756)) (node (node (lf 95667109314694) (lf 14362124374) (lf 95667109314694) (lf 95667109314694)) (lf 11879702699) (lf 7852466261) (lf 3490077)) (node (lf 47830836371463) (lf 16443154581) (lf 68725987057755) (lf 3244381)) (node (lf 121508719763613) (lf 7084401006900703232156) (lf 9150634525732254580904) (lf 138548666662936))) (node (node (node (lf 92919001391241) (lf 1876022) (lf 92919001391241) (lf 92919001391241)) (lf 3288670217) (lf 14027432139) (lf 8120901689)) (node (node (lf 114910844690577) (lf 1876064) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446953) (lf 5973401623) (lf 3309867)) (node (lf 119307280507029) (lf 35737953443865) (lf 1135028616763703452) (lf 3375473)) (node (lf 1288046537603203086) (lf 12953460897) (lf 16175177933) (lf 286750))) (node (node (node (lf 10403045515) (lf 133053390143546) (lf 10403045515) (lf 10403045515)) (lf 10994466657705893576714) (lf 1712209) (lf 1711436585126035516)) (node (node (lf 12013707411) (lf 133056342933606) (lf 12013707411) (lf 12013707411)) (lf 7084346957107568115856) (lf 53332287332377) (lf 3350935)) (node (lf 1269787) (lf 1414162721943142426) (lf 1908965) (lf 83572547584016)) (node (lf 35736342700049) (lf 56630687948871) (lf 132507057660081) (lf 16643981342)))) (node (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (lf 10773348927599370633250) (lf 14027399367) (lf 139104933028083)) (node (node (lf 25840603766799) (lf 16643981379) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 118211795902611) (lf 3326217)) (node (lf 117110136348821) (lf 7852204085) (lf 1558295504352788506) (lf 3408207)) (node (lf 981886983818403986) (lf 103916399665309) (lf 108807751456828358694338600) (lf 10200989720))) (node (node (node (lf 10134610055) (lf 131953073193006) (lf 10134610055) (lf 10134610055)) (lf 127005338443943) (lf 120410282221707) (lf 991319)) (node (node (lf 82209907429036952849072140) (lf 133055269191766) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 792729753094504590) (lf 14832804051) (lf 3440927)) (node (lf 118207768879239) (lf 3825655831) (lf 68725987057741) (lf 3473761)) (node (lf 121508719730829) (lf 1581231) (lf 15906463915) (lf 102265050841116))) (node (node (node (lf 900812294652502150) (lf 16643981366) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524455) (lf 14832771277) (lf 136905641107641)) (node (node (lf 7674638256168252850316) (lf 16643981408) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849709) (lf 119311441748119) (lf 3457327)) (node (lf 119309428007063) (lf 136902151184565) (lf 1585320401323098192) (lf 3539313)) (node (lf 35736342749213) (lf 614467) (lf 15906480301) (lf 12482723870))) (node (node (node (lf 13624369291) (lf 117660629778496) (lf 13624369291) (lf 13624369291)) (lf 11611234443) (lf 62128917192783) (lf 139104127525053)) (node (node (lf 14161207443) (lf 136355548954736) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 103972048106303450790821912) (lf 3473729)) (node (lf 50029859676187) (lf 103916399648939) (lf 7047274567) (lf 95667175669776)) (node (lf 88521223381137) (lf 118210990497927) (lf 132506722107568) (lf 1335350)))) (node (node (node (node (lf 1543577607) (lf 16644333688) (lf 1543577607) (lf 1543577607)) (lf 1417385) (lf 14564335817) (lf 139104664576181)) (node (node (lf 25840603750407) (lf 827470) (lf 25840603750407) (lf 25840603750407)) (lf 15906349229) (lf 133605092909203) (lf 3522833)) (node (lf 17044108140563) (lf 12685058227) (lf 120960977617098) (lf 3162451)) (node (lf 33537051025429) (lf 139100906021021) (lf 136904835915977) (lf 117657945423896))) (node (node (node (lf 13355901063) (lf 12482723894) (lf 13355901063) (lf 13355901063)) (lf 1035923583082487970) (lf 1679437) (lf 942135)) (node (node (lf 114908697059469) (lf 14630559834) (lf 114908697059469) (lf 114908697059469)) (lf 35737416622121) (lf 14564368533) (lf 3178789)) (node (lf 48932092846103) (lf 11437233557518980268054) (lf 121510733455517) (lf 3178857)) (node (lf 8117414157133615939724) (lf 11806208974138999439392) (lf 129757540335786) (lf 119857237147676))) (node (node (node (lf 2885804043) (lf 12482887738) (lf 2885804043) (lf 2885804043)) (lf 11879653513) (lf 14832738445) (lf 136905573990584)) (node (node (lf 1543675923) (lf 16107044965) (lf 1543675923) (lf 1543675923)) (lf 132503030849681) (lf 972895731106496662) (lf 3359031)) (node (lf 119309428007061) (lf 136902151184537) (lf 1585320401054597152) (lf 3187075)) (node (lf 53328528793625) (lf 1745097) (lf 9298240007367613317292) (lf 14362001438))) (node (node (node (lf 9887797121271134789642) (lf 126456722931776) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 6862972516324592599178) (lf 132505178579089) (lf 139104060407996)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225878437907) (lf 119311441666201) (lf 3178821)) (node (lf 50031738724379) (lf 1548349) (lf 128108608643239) (lf 9664315408)) (node (lf 105563922071704) (lf 126457260597382) (lf 7852679219) (lf 12886237248))))) (node (node (node (node (node (lf 548871) (lf 14631067738) (lf 548871) (lf 548871)) (lf 1400995) (lf 5973352521) (lf 134156727894194)) (node (node (lf 112710479126669) (lf 639043) (lf 112710479126669) (lf 112710479126669)) (lf 3288702989) (lf 131955422724240) (lf 3326211)) (node (lf 46731190542357) (lf 837768498751226002) (lf 977398781112287384) (lf 3162439)) (node (lf 50031738740763) (lf 68723570860061) (lf 127558852591782) (lf 133050571571216))) (node (node (node (lf 2617434119) (lf 11677491246) (lf 2617434119) (lf 2617434119)) (lf 1876149) (lf 15638012041) (lf 139104664330421)) (node (node (lf 79174434898054) (lf 16912449614) (lf 79174434898054) (lf 79174434898054)) (lf 1360113478899417102) (lf 1744981) (lf 3522841)) (node (lf 30238650327059) (lf 16443187381) (lf 1810525) (lf 3473755)) (node (lf 103914386186389) (lf 139101174472861) (lf 136904835670185) (lf 131951596797976))) (node (node (node (lf 84122371432583) (lf 14630469686) (lf 84122371432583) (lf 84122371432583)) (lf 3825541159) (lf 5436448781) (lf 8121131113)) (node (node (lf 114908697043081) (lf 136354072559706) (lf 114908697043081) (lf 114908697043081)) (lf 35737416605713) (lf 1761367) (lf 3326245)) (node (lf 84628054252200188107210760) (lf 66524816023607) (lf 139103053652125) (lf 3244397)) (node (lf 1288047087694594070) (lf 12953559225) (lf 13429734148748914294828) (lf 133051376877596))) (node (node (node (lf 10403029131) (lf 15369453626) (lf 10403029131) (lf 10403029131)) (lf 8560118009301034123400) (lf 1504246261309063182) (lf 1711436585663037532)) (node (node (lf 82814444134824463330082835) (lf 16912449637) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607913) (lf 66526963769431) (lf 3506491)) (node (lf 7969822186296669536392) (lf 1414163272303001642) (lf 893029) (lf 3506557)) (node (lf 53328528777241) (lf 125358554317000) (lf 1657386792259289136) (lf 15435874334)))) (node (node (node (node (lf 1335431) (lf 15435874339) (lf 1335431) (lf 1335431)) (lf 434211) (lf 5973286921) (lf 2007157)) (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 12684992683) (lf 102158438002440724053245970) (lf 3514795)) (node (lf 99516339626131) (lf 3825639475) (lf 1558296054712647754) (lf 3162443)) (node (lf 120407060603019) (lf 95509714816837451367415836) (lf 62129454243913) (lf 10200793112))) (node (node (node (lf 10134560903) (lf 11677728814) (lf 10134560903) (lf 10134560903)) (lf 30239724199943) (lf 50033081278475) (lf 9298276040562678857908)) (node (node (lf 1187857) (lf 15369683030) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 5973385237) (lf 3522845)) (node (lf 47832447049751) (lf 9002857885867424759956) (lf 53332555816989) (lf 3318163)) (node (lf 103914386137229) (lf 9298023808194401697964) (lf 9150666052578913616040) (lf 10469228572))) (node (node (node (lf 110511187435657) (lf 15435874358) (lf 110511187435657) (lf 110511187435657)) (lf 3825541129) (lf 14832738507) (lf 66527500640313)) (node (node (lf 6493974569610265067656) (lf 15435874400) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 5839151127) (lf 3326251)) (node (lf 101715631349911) (lf 66524816023577) (lf 1135028616763637916) (lf 3457393)) (node (lf 1318945) (lf 106115557171377) (lf 16175177901) (lf 1335326))) (node (node (node (lf 11476787339) (lf 136351925076026) (lf 11476787339) (lf 11476787339)) (lf 96218878664843) (lf 53331750412365) (lf 139104664527069)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 8855301943827497320616) (lf 66526963769417) (lf 3375425)) (node (lf 17044376608787) (lf 12685107379) (lf 1941733) (lf 85771570872336)) (node (lf 53328528744465) (lf 56630151012359) (lf 132506990739664) (lf 16912449566)))) (node (node (node (node (lf 89070240874630) (lf 16241279011) (lf 89070240874630) (lf 89070240874630)) (lf 1384611) (lf 14564270279) (lf 136905641320661)) (node (node (lf 43432789811215) (lf 14362001486) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 133605361361107) (lf 3195149)) (node (lf 954862087250813074) (lf 4094074901) (lf 121510733439179) (lf 3457359)) (node (lf 981886983818403978) (lf 139100906021045) (lf 136905372803303) (lf 102264782405656))) (node (node (node (lf 11208351879) (lf 133052584837166) (lf 11208351879) (lf 11208351879)) (lf 127004935774343) (lf 13758980235) (lf 991287)) (node (node (lf 82209907429036952849072136) (lf 136353804124246) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 16443416787) (lf 3473695)) (node (lf 83573018345606) (lf 3691405351) (lf 68725987057693) (lf 3490145)) (node (lf 6936696433977169445004) (lf 1532079) (lf 15839543498) (lf 105563585773596))) (node (node (node (lf 1006739467) (lf 16912449590) (lf 1006739467) (lf 1006739467)) (lf 11342766217) (lf 15906513101) (lf 136904835801273)) (node (node (lf 7674638256168252850312) (lf 16912449632) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 119311441649815) (lf 3506479)) (node (lf 101715631349909) (lf 136901614280857) (lf 12986944727638820388896) (lf 3309941)) (node (lf 53328528793629) (lf 680003) (lf 139104396091597) (lf 12885426206))) (node (node (node (lf 13624500363) (lf 119859653066816) (lf 13624500363) (lf 13624500363)) (lf 12550791339) (lf 53331750412305) (lf 139104597410012)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (lf 32439284441139) (lf 136903762043093) (lf 3506497)) (node (lf 32437539397651) (lf 12550824107) (lf 7047274535) (lf 9664118800)) (node (lf 106113677893785) (lf 127007083520135) (lf 1085497268139327664) (lf 12482723875)))) (node (node (node (node (lf 4764803079) (lf 16912769148) (lf 4764803079) (lf 4764803079)) (lf 1482921) (lf 15638077641) (lf 134706483601589)) (node (node (lf 43432789794823) (lf 15435874382) (lf 43432789794823) (lf 43432789794823)) (lf 15906218125) (lf 133605361344659) (lf 3424531)) (node (lf 17044108140551) (lf 12148170901) (lf 990912328639266970) (lf 3211609)) (node (lf 51131384569877) (lf 106115557138589) (lf 136904835915945) (lf 119856968712216))) (node (node (node (lf 13356032135) (lf 12885426230) (lf 13356032135) (lf 13356032135)) (lf 1035920284480454790) (lf 5436448843) (lf 843863)) (node (node (lf 97316511015049) (lf 15369715802) (lf 97316511015049) (lf 97316511015049)) (lf 62125695688745) (lf 16443482325) (lf 3195173)) (node (lf 31337759285257) (lf 1515577) (lf 139103053766861) (lf 3211625)) (node (lf 8117414155484147122316) (lf 1441187618913452080) (lf 15168258218) (lf 10469769244))) (node (node (node (lf 5033287691) (lf 117660227125306) (lf 5033287691) (lf 5033287691)) (lf 15637815465) (lf 15906480269) (lf 1121530463204868280)) (node (node (lf 1812111379) (lf 16108003440) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 118761685926038) (lf 3424567)) (node (lf 119309428007049) (lf 136901614182553) (lf 12986944727638820388896) (lf 3219847)) (node (lf 35736342749201) (lf 1876169) (lf 1974385) (lf 14630469662))) (node (node (node (lf 86321394720907) (lf 131954281152576) (lf 86321394720907) (lf 86321394720907)) (lf 1417261) (lf 132505178546321) (lf 3162371)) (node (lf 1220629) (lf 92487031301390908245950482) (lf 136903762043033) (lf 3195205)) (node (lf 32437673615379) (lf 35738222026805) (lf 128108608413863) (lf 117657408552976)) (node (lf 319523) (lf 1646665) (lf 7718199347) (lf 1335374))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 786467) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466531) (lf 7047094345) (lf 134156727763122)) (node (node (lf 112711552966797) (lf 14362001475) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 1728595) (lf 3350935)) (node (lf 10182981059645284720658) (lf 8929061900174174208146) (lf 1117012018828214424) (lf 3211591)) (node (lf 102814874558611) (lf 68723839311925) (lf 127008761233574) (lf 136349106503696))) (node (node (node (lf 4764917767) (lf 11677581358) (lf 4764917767) (lf 4764917767)) (lf 1026919682631073954) (lf 8560262142083443769480) (lf 9298276040563618513108)) (node (node (lf 95667176464522) (lf 119861129461846) (lf 95667176464522) (lf 95667176464522)) (lf 1360113478899384334) (lf 5973385299) (lf 3375389)) (node (lf 47830836371475) (lf 12685058197) (lf 53332555817045) (lf 3490139)) (node (lf 103914386186381) (lf 139100905971869) (lf 9150666052579048063176) (lf 133051108442136))) (node (node (node (lf 92919001325703) (lf 786486) (lf 92919001325703) (lf 92919001325703)) (lf 7046766631) (lf 7315628109) (lf 8121131097)) (node (node (lf 114910844559501) (lf 138553095848026) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446957) (lf 5973401683) (lf 3162407)) (node (lf 84122774184073) (lf 66524279136281) (lf 1135028616763703500) (lf 3309933)) (node (lf 1288047087694594062) (lf 12953559217) (lf 13429788191944442740780) (lf 136349911810076))) (node (node (node (lf 11476770955) (lf 126456320278586) (lf 11476770955) (lf 11476770955)) (lf 1400875) (lf 1504246261309030414) (lf 1711436585663037500)) (node (node (lf 10134659219) (lf 16913309820) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 53332287348761) (lf 3522875)) (node (lf 7969822190145161576584) (lf 1414163272303001626) (lf 958565) (lf 3539325)) (node (lf 53328528777233) (lf 1630279) (lf 132507057856721) (lf 16107044894)))) (node (node (node (node (lf 1204363) (lf 15436374118) (lf 1204363) (lf 1204363)) (lf 368681) (lf 7047028745) (lf 68727329415221)) (node (node (lf 17043571204107) (lf 16107044931) (lf 17043571204107) (lf 17043571204107)) (lf 11611234445) (lf 120410953392339) (lf 3547567)) (node (lf 99516339658901) (lf 4094107701) (lf 1558296054712647706) (lf 3244363)) (node (lf 120409073885339) (lf 106115557187741) (lf 66528037642313) (lf 10939990040))) (node (node (node (lf 11208302727) (lf 15369355310) (lf 11208302727) (lf 11208302727)) (lf 56628540203047) (lf 12175256454401242972170) (lf 991347)) (node (node (lf 26940249612303) (lf 126458199326806) (lf 26940249612303) (lf 26940249612303)) (lf 97318524477583) (lf 7852433429) (lf 3359007)) (node (lf 84023517546404981246148614) (lf 3825655859) (lf 68725718605853) (lf 3375457)) (node (lf 121506572181645) (lf 9298010295745849426076) (lf 15906660555) (lf 10940022812))) (node (node (node (lf 110512261243017) (lf 16107044918) (lf 110512261243017) (lf 110512261243017)) (lf 7046897705) (lf 15906480331) (lf 136905641238745)) (node (node (lf 7674566190327676371080) (lf 16107044960) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783085) (lf 5839052823) (lf 3359023)) (node (lf 101715094462601) (lf 94300641405253634983526424) (lf 1135028616360984732) (lf 3482023)) (node (lf 18144022470681) (lf 869298094524989600) (lf 16980484301) (lf 11677319198))) (node (node (node (lf 13624270987) (lf 138550948364346) (lf 13624270987) (lf 13624270987)) (lf 11745468587) (lf 53331750412361) (lf 139104664527037)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 53332287234073) (lf 3408193)) (node (lf 17044376608779) (lf 12685107371) (lf 2007269) (lf 9663922192)) (node (lf 53330676293657) (lf 98531217821732469624815622) (lf 132506990739632) (lf 11678277678)))) (node (node (node (node (lf 1105927) (lf 16241680498) (lf 1105927) (lf 1105927)) (lf 1417379) (lf 15638012103) (lf 136905641320629)) (node (node (lf 43433863553039) (lf 14630469710) (lf 43433863553039) (lf 43433863553039)) (lf 15906250925) (lf 133605361377491) (lf 3457297)) (node (lf 954862087519248530) (lf 7852236853) (lf 121510733439131) (lf 3490127)) (node (lf 981886983751221386) (lf 103916399599773) (lf 132506789404873) (lf 105563317338136))) (node (node (node (lf 13355835527) (lf 136351119769646) (lf 13355835527) (lf 13355835527)) (lf 127005338427527) (lf 14698504331) (lf 942183)) (node (node (lf 79724190736521) (lf 138552827412566) (lf 79724190736521) (lf 79724190736521)) (lf 35737416622125) (lf 14832836821) (lf 3490079)) (node (lf 117657878806662) (lf 3691405335) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 8117288054694580748428) (lf 12886425774) (lf 15839543466) (lf 10469621788))) (node (node (node (lf 5033271307) (lf 105565599039546) (lf 5033271307) (lf 5033271307)) (lf 15637749927) (lf 14027432077) (lf 136905574121688)) (node (node (lf 7674638256168252833928) (lf 15435874405) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 118211661586583) (lf 3522863)) (node (lf 101715094446217) (lf 106115288604825) (lf 1585320401323098144) (lf 3252619)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 139104396091565) (lf 548894))) (node (node (node (lf 7453250302387237781643) (lf 12885688384) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11745452171) (lf 62127843434513) (lf 139104597409980)) (node (node (lf 14161240211) (lf 136355683172466) (lf 14161240211) (lf 14161240211)) (lf 63225878454323) (lf 119311441764505) (lf 3522881)) (node (lf 50029725442067) (lf 12550758555) (lf 6912794663) (lf 102264245534736)) (node (lf 106113677893777) (lf 127008023044231) (lf 1990771) (lf 12483584058)))) (node (node (node (node (lf 1543626759) (lf 11677384750) (lf 1543626759) (lf 1543626759)) (lf 1876137) (lf 14027399305) (lf 139104933028053)) (node (node (lf 43433863667727) (lf 16107044942) (lf 43433863667727) (lf 43433863667727)) (lf 8707709976289488486540) (lf 981902380739747986) (lf 3277077)) (node (lf 30238650343447) (lf 16443154611) (lf 120960977617050) (lf 3293529)) (node (lf 85837127663781805736280084) (lf 139101174472885) (lf 128108608430249) (lf 10201333784))) (node (node (node (lf 7305658333200028598407) (lf 548918) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1035923583015338118) (lf 6241755211) (lf 843831)) (node (node (lf 114909770817679) (lf 126458467762266) (lf 114909770817679) (lf 114909770817679)) (lf 35737416622097) (lf 14832803989) (lf 3227941)) (node (lf 48932092846101) (lf 35737953558581) (lf 121510733389981) (lf 3309929)) (node (lf 8117414157133615890572) (lf 1441187618913452064) (lf 1941613) (lf 15369207836))) (node (node (node (lf 2885902347) (lf 119859250413626) (lf 2885902347) (lf 2885902347)) (lf 12416524425) (lf 8707854109071898132620) (lf 136904768684216)) (node (node (lf 5570207763) (lf 16241279077) (lf 5570207763) (lf 5570207763)) (lf 132504104607917) (lf 118761685827734) (lf 3211577)) (node (lf 6789122479188201341064) (lf 864792845361676440) (lf 16309346531) (lf 3375485)) (node (lf 53328528793617) (lf 1745101) (lf 1657386792527921232) (lf 786462))) (node (node (node (lf 95118293049483) (lf 133053792796736) (lf 95118293049483) (lf 95118293049483)) (lf 3288703019) (lf 131955422757064) (lf 3187075)) (node (lf 15944596496403) (lf 133603213615283) (lf 136903762026649) (lf 3227973)) (node (lf 50029859659795) (lf 35738222026797) (lf 127558852821190) (lf 9664462864)) (node (lf 352291) (lf 5436416071) (lf 134706483716307) (lf 14362001443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208a47ec5650b8d 0x1de2411c2c3059a 0x208e41187730582 0xf9247fc47308c5) (w 0x24c15249018836 0x24163b486ae9207 0x24260e289078dda 0xf02485c7690dd9)) (q (w 0x6140e2490d920e 0x1bde34786f6921f 0x1a3437a49118786 0x2182489c6b70786) (w 0x157c2bf4915830a 0x246627d83e4922f 0x156a48dc7690d9d 0x2414397491d83c2))) (q (q (w 0x1b82490c1c9123f 0x242c36746e18ed2 0x248e12b85ac8d9f 0x1d2a492c44b1201) (w 0x1a3c35c49278ed2 0x1d12494c1c70d73 0xf5c2e386ff0eae 0x1a6639b86988b8f)) (q (w 0xf0a495c5ff0b69 0x14b43e1492d8582 0x1d3c35a492f9182 0x4cc26f49318da6) (w 0x24d60c281c69267 0x18cc414493783c2 0x19044294939906e 0x18d4421493b8c66)))) (q (q (q (w 0x24fe49d893d916a 0x250631886351099 0x2504429863f11d9 0x7840ee877e91db) (w 0x156c32685e49283 0x1bb4397874b0786 0x81c18180148c9b 0x1aec3ad86d89287)) (q (w 0xef217ec21305fa 0xc9431643bd8706 0x251601780528db3 0x251e209841b09bd) (w 0x25260ed811f0391 0x1bb24a5c3190609 0x17242f6494d8dc2 0x254627e865e929f))) (q (q (w 0x7224a9c6130c0d 0x1cc24aac3c1120e 0x15644abc7610ec6 0x256e400801492b3) (w 0x25763ea83a50fd9 0x1bd44afc7370e69 0xf044b1c55912c3 0x1c563a7871492cb)) (q (w 0x1b5438bc7370e2d 0x1a2634486dc92cf 0x70c36ec91f0ab1 0x1d843b186ee8387) (w 0x25ae3b4872092d3 0x1a34372496d8e5e 0x25c63b186e292df 0x25bc39349738d62))))) (q (q (q (q (w 0x2016402801492df 0x524bac81d0029 0x202400a47fb8ff6 0x1fde3fb80149013) (w 0x84c34f87490d81 0x1a1c3814107820e 0x246234fc6c507ae 0x125c26c46c189ee)) (q (w 0x24664b083c08e93 0xa9c369c68b0da5 0x3c0c949778de6 0x202c00a4193832a) (w 0x1da436d419587ca 0x202e17983668db7 0x25e62b6856f0ce9 0x1d4a357c9270d5d))) (q (q (w 0x21024bdc5e50d1e 0x4da4bec8a30c6a 0x190441e497f81de 0x1f6a4c1c8731303) (w 0x524c2c7d10c82 0x1a3c36b47f38fe6 0x210c1a288b4930f 0x190442a498990e6)) (q (w 0x263629e83e49317 0x1ada4c7c7630ec1 0x13f432d468d8d1a 0x1f544b287de8d6f) (w 0x21dc1a288d292cb 0x18cc4694991908e 0x200411349939152 0x1bec1eb4801915a)))) (q (q (q (w 0x15b42b78676932b 0x239c40e8226932f 0x1f6c31987ea903b 0x266631a87ea91cf) (w 0x1a1c362499b8fa2 0x3cc28f46878426 0x2676309865a8d8b 0x16e24cfc91b0e5d)) (q (w 0x18bc43f427584ea 0x18d444049a19102 0x18d446949a3907a 0x184c30249a5908e) (w 0x26a62af85b6934f 0x1c424bbc9770781 0x26ae39787698ed2 0x1d8c39149ad88ce))) (q (q (w 0x26c62af860a935f 0x1ad24d9c6130cad 0x26de23389b58e2a 0x26e64588595115d) (w 0x45a4ddc5d50be1 0x26f619384bf0362 0x1f224dfc9b70391 0x21aa4e0c3830702)) (q (w 0x7224e1c7c50702 0x1fbc00a49c59226 0x1ff63fe8014938f 0x180a4e4c53f036d) (w 0x7224e5c5690ade 0x6f24e6c2a71262 0x13724e7c5450752 0x1f02249c4f70926)))))) (q (q (q (q (q (w 0x274643387e502e2 0x274e2b5856f0cb1 0x275620d84210be5 0x16e24ebc68b0e99) (w 0x139441b49d980e6 0x14bc45c49db9052 0x16e2297c7bd11aa 0x176a4eec28d0536)) (q (w 0xf0a4efc56d08aa 0x1b406649e1857e 0x96417549e380ce 0x8ee129823a93cb) (w 0x109a4f3c969077d 0x25341b349e984c2 0x19f24f6c3bf13d7 0x1c35d89ef8eb6))) (q (q (w 0x1b3c1e049f18426 0x19f400346cf854a 0x13c42ae467d8cfe 0x1b8c3b186d08abb) (w 0xd0c1a287a88cff 0x27ce4a683688dc7 0x19aa347c68f0dcd 0x15a42b046e78b7e)) (q (w 0x1cc2de45618412 0x16fc33349f580e2 0x1b403785bc93ef 0x27ee2e485b693f3) (w 0x1bca388c9270e21 0x19d2345c74d0d16 0x14e44c6474d8b92 0x136a4c6c51b124f)))) (q (q (q (w 0x19d226dc6c10262 0xd9a4fec67b0652 0x16fc33d49ff85f2 0x165c2f64a0186f6) (w 0x1bec3ad871a9407 0x1c363ad870c8e37 0x1e0a502c61f0cf1 0xb04503c833057e)) (q (w 0x208c5034a098542 0xd1e1a38880940f 0x1ed2505c4970a45 0xf42704a0d870a) (w 0x12dc1f24a0f8072 0x114c4a384dd1423 0x285625c83e49427 0xf9250bc41507c9))) (q (q (w 0xc943154a198966 0xeaa50dc6570cbe 0x9842d44a1d8636 0x1b5a50fc6570cb6) (w 0x1e3c00a46d792f6 0x1c4f786fa8f1f 0xe840da46fb87ae 0x85400a497b80fe)) (q (w 0x195c2b78a1a842b 0x28862c4865893df 0x19ea34fc69f0425 0x10541fc4a2386f6) (w 0x289e48c8556944b 0x152e2a583df0a99 0x1d422a6c4790ab5 0x125c26e4a298e6e))))) (q (q (q (q (w 0x14f421885209457 0x24ce3608932945b 0x147c517c4bd0c05 0x13e432b4a31892a) (w 0x98432d4a338b4a 0x105426e4a358cae 0x24c3ba4a3789c2 0x116c0684a39903e)) (q (w 0x247c2ab4a3b88a6 0x148c226851e947b 0x29063b186b0947f 0x7741b38973038d) (w 0x10b437d4a438706 0x157c301442d8856 0x291e4b98368948b 0x17ba524c38b077d))) (q (q (w 0x10640294a4b85ca 0x16542f94a4d8062 0x294651c81c8949f 0x1c8a529c4cb0aad) (w 0x144448787239482 0x247c2ad4a41830a 0x11d452bc1c714ab 0x5c40e24a59812a)) (q (w 0xf94247843894b7 0x34c015805294bb 0x14ac288402b81ae 0x29864b6855694bf) (w 0x173c2da4a638a1e 0x28a6514873494cb 0x156c533c9ab08c5 0xc642e6822694d3)))) (q (q (q (w 0x29ae32d8a35143e 0x181a536ca550389 0x29ae30a84f514d6 0x207a537c4730bbd) (w 0x29145354a718c7e 0x18f44144a458c2a 0x20da539c83114d7 0x1cc42ab4a758c62)) (q (w 0x29e631a881e94ef 0x20bc3f78a4514d5 0x1c0c1eb4a459062 0x29ae022815e8e07) (w 0x29164188a4514e9 0x250a4b4c9690cd5 0x3c13d4a7584f2 0xfec26c4a7b860a))) (q (q (w 0x29fe48f81c494fb 0x2a063e7818514bd 0x292639c86f71491 0x2a0e26c803b09b9) (w 0xd9a524ca490aad 0x28a42a94a85870a 0x1c442ef4a878bbe 0x2a2623988ff0e23)) (q (w 0x185453cca79106d 0x2916522855f0c06 0x1dca53eca8314f9 0x2bc0e682b501a6) (w 0x29c441840af811a 0x29c623985e28ee7 0x160401e8a7514f5 0x89c316859d0afe))))))) (q (q (q (q (q (q (w 0x180c30585bd063e 0x173c2e987730abe 0x1fbc52283e5089e 0x252c32e4a45905e) (w 0x199413c860d0c0a 0xfdc2688765002a 0x162439a857f0e6e 0x209c2398a870aa6)) (q (w 0x173c2de88390a56 0x125c1f2882b089e 0x20bc3f784910936 0x1dcc2af8a450b7e) (w 0x2a2e320881e94f7 0x29ee4198a7b1052 0x16742c082530cbd 0x196c1ba894a951b))) (q (q (w 0x2a3411386170c0a 0x174c2de882f0fde 0x124424d83e5089e 0x157c522882f1052) (w 0x29ec54584e30ee6 0x2a2e13d85bc94f7 0xf5a53dca7b1059 0x191433246ff8dfe)) (q (w 0x154c39a87370eca 0x20dc4138473150e 0x58a322c8390a56 0x1cc426b8559039a) (w 0x1d842d687630afe 0x18b41958665043a 0x8e239ac60d0db2 0x16b42bf858107ee)))) (q (q (q (w 0x1fbc1ba83048ec3 0x1cd43028761043a 0x126c3c8882708e6 0x191427189db09e2) (w 0x173c2de88390a56 0x20bc3f783e5089e 0x1dcc2af8a450b7e 0x191653d88371066)) (q (w 0x1cd62c0803d07f1 0x124449c47618afe 0x191653d8a450c8a 0x1e462bf89230b0d) (w 0x191441584971271 0x19164168a7b148a 0x2a2a41bc5950cad 0x8e42c349238872))) (q (q (w 0xbfc491800907f2 0x157c3b08599044e 0x125424884b50c0a 0x19142e685cb07ca) (w 0x157c522882f0fde 0x184c33a46458ee6 0x99c21485b89247 0x20840c2836a93b7)) (q (w 0x29ee0c28510948b 0x146a380c70107ad 0xc7c3164a878862 0x1562545c6030c16) (w 0x254547c4651356 0x10a4548c47503be 0x1c6e38d83d69527 0x1c9a4d6c9ad0ab5))))) (q (q (q (q (w 0x6442914a958e6e 0x1c864858720952f 0xbcc13383751489 0x444261490b8f9e) (w 0x16d403a8438948b 0x19d441c4a998b6e 0x16d254dc5250a56 0xa3413d4a9d8852)) (q (w 0x3c400a4a9f86e6 0x1fbc49c84dd1506 0x180c25c861500ea 0x1c9c54049398c16) (w 0x242c41086e50e6e 0x24e44d4472786ea 0x1dcc322855f0b6a 0x19ec39388389043))) (q (q (w 0xf94218844d1056 0x10a4417882d1042 0x182c2da8075153e 0x19143b989a90abe) (w 0x16542f647278fde 0x208604a81c68fdf 0xf0a485c3e708cd 0x26dc0e349398686)) (q (w 0x9544a249b7812a 0xc1e1038306928b 0x8fa11cc2030471 0x15bc313423f8406) (w 0x18a62b786288c4f 0x9ea315c56f0c55 0x80c11e427b840a 0xc261038308847b)))) (q (q (q (w 0x1b62182c2070609 0x15bc31646d98ade 0x169e2b585a68c5b 0x16b22d4c56b0b51) (w 0x15b42ed45ad8ad6 0x16ae2b585aa8bb7 0x281a4a5c2071295 0x80c11d4a078772)) (q (w 0x9ae0ff826a8477 0x10ba1f7c3d107dd 0x158c2c9442f87a6 0x18462b386108b27) (w 0x12322e2c5650b89 0x7f4118448d87aa 0x124e09884928463 0xbf24e7c087139d))) (q (q (w 0xf4c21642018402 0x10b6341800685fb 0x1a341c685000d 0x1a7407240078d02) (w 0x1a0635d821281cb 0x84a342c6bd0425 0x1b0c109469d8d7e 0xf5e37e83d68427)) (q (w 0x1aa2208c70b0821 0x1d6435146a98ec6 0x3963ac80e48d47 0x1aaa34bc74f0d2d) (w 0x1be434d46ab8e6e 0x1a9637c86a48d37 0x1c12356c6f90d59 0x1d6c36346bb8eb6)))))) (q (q (q (q (q (w 0x1a563ae86948d7b 0x1a12003c75d000d 0x1d741eb46858eba 0x1a763ab869c87af) (w 0x1c7a35fc7570dfd 0x1cb421646c38e5a 0x1b1e3968700885b 0x1b32349c6eb0d25)) (q (w 0x1bac37446cd8dd6 0x1a0e37586828dd3 0x52101c2030029 0x82400a42198432) (w 0x81610280148413 0x52103c2070029 0x1f3400a4217842e 0x1be640780148dd7))) (q (q (w 0x5237ec8170029 0x1ebc00a46ff9026 0x1c1640d80148e03 0x89a00ac7710029) (w 0x44113400d801a 0x4e00982268023 0x2962113c07113b1 0xfdc24f470b83be)) (q (w 0xd9a38fc0f9040e 0x5ec542472d92e2 0x4400682068e6f 0x1d5e1c083be8e9f) (w 0x1ac23acc4590be1 0x12cc517472d8e5a 0x181425a860a8eb7 0x1d8e4da81c68ebb)))) (q (q (q (w 0x20da3b8c3890d0d 0x1a2c1e047af8c2a 0x275c2f147cd8706 0x204e4b483c0901f) (w 0x271a40bc0f9093d 0x206e0088013001a 0xbcc4b4c4870c0d 0x1d8e3b18464938f)) (q (w 0x17cc2df82b51025 0x1382409c5950bda 0x263c33449d987ee 0xbf624582fc945f) (w 0xefa52cc7230a1d 0xa442ed4a81920e 0x137a54fc5bd150b 0x172454c4aa18232))) (q (q (w 0x171436387469547 0x1a7a552c2890b8b 0x1cda553c5c30b82 0x187c33a47378d1e) (w 0x2aae306865a9553 0x2ab61e1868b0bc9 0x18a2557c3290cf5 0x3a408a4ab18652)) (q (w 0x1382559c1bf0376 0x2ac433d4ab5806e 0x11342da4ab18cea 0x206e417881a956f) (w 0x123255cc1e9144d 0x8c1f7448d8e36 0x150c2a283e48047 0x16d4214850c8e37))))) (q (q (q (q (w 0x2aee393855f090e 0xefa55ec26302cd 0x3cc2514abf83de 0x15fa560c4df09b2) (w 0x143a561c3f10b2e 0xfc42bf4ac5890e 0x2b261f884de958f 0x2b0a565c3d91531)) (q (w 0x104c2f64acd8abe 0x10742f74acf882e 0x8c2314ad18be2 0xba42f9402388ca) (w 0x2b562af8a8a95a7 0x180a56bc55f0b69 0x161256cc6190922 0x12543934adb87e2))) (q (q (w 0x14da56ec82f07ca 0x16d229bc6bf0e56 0x42395c5cb0862 0x1742174adf873a) (w 0x33a570c46708c6 0x41f74ae388a2 0x2b9617483ce8003 0x2b72573c6870e81)) (q (w 0xfc426c4add8862 0x255e4ab855695d3 0x25842ab4aeb8cd2 0x1362577c3bf15db) (w 0x1c9c1f889170842 0x2bce146827a95e3 0x191414883d90bb5 0x2bd62af8ad70b7a)))) (q (q (q (w 0x2bde2c384170b01 0x2ae21b8c3710cf5 0xca43164ab98702 0x2b5c2268a9895f3) (w 0xfdc26f4afb8abe 0x2b3e56784d895fb 0x253a57fc6dd0389 0x1724567841b0842)) (q (w 0x2c0621b8a0a959f 0x2c0e29080f70941 0x2c1621c800f093d 0x2c1e1ed84131581) (w 0x2c261ed83f11581 0x59c0b480e7022d 0x296652c81c4822f 0xefa585c3db1435))) (q (q (w 0x14ec1f24b0d867a 0x11645424b0f8a7e 0x1962542c5b50b7a 0xefc334833d0c1a) (w 0x1ce439886f7131e 0x204e409846b0ab2 0x1b2634e86c904d5 0x8e2409c5951025)) (q (w 0x175433a4b11807a 0x1604588857e9627 0xfc427c84de9623 0x2c5e5468b10962b) (w 0xf9258cc43107c9 0x13d41f24b1b8b42 0x18ec40f4b1d89f2 0x166c5634b1f906a)))))))) (q (q (q (q (q (q (q (w 0x15fc20a8760958f 0x140427f83e49643 0x20dc25e8a1a9647 0x114c4804b258b2a) (w 0x2c0c28d4901896e 0x17444ee867a9607 0x2ca61ad865e964f 0x164a595c383077d)) (q (w 0x62428f4b2d8e7e 0x2cc61c183c0965f 0x2992599c595162d 0xe5433c4a658862) (w 0x173c1b84b358c42 0x107450d4371945a 0xca43154b3787b6 0x17441d4867a9673))) (q (q (w 0x17bc12c865e9677 0xbaa59ec5c90b46 0x1f342f242eb8516 0xbf624482fc8f9b) (w 0x154a59fc383144d 0x20cc4d784730e62 0x1dcc32285951576 0x1084271852b1683)) (q (w 0x18f456b88309687 0x20ac24b84311052 0x191425883e51686 0x2d0e41784210e4e) (w 0x105459084d10e4d 0x2d163b989170abe 0x2d0e58f8a791686 0x11942f280af0ab1)))) (q (q (q (w 0x112c38a89d70e62 0x2a6439289af08a2 0x191455d84730852 0x16542cd883315ea) (w 0x20e429585090abe 0x105c26c40af8b12 0x2bc3b947278e4e 0x19a2057ca79163e)) (q (w 0x157c58b483393ce 0x18fc55dc83113cf 0x2c7c53c80af103e 0x1c9a057c8391686) (w 0x2b7457a4727892e 0x18f441885950b36 0x1dca418c7271052 0x182a56ec49715e2))) (q (q (w 0x18f455d4af1893a 0x20ac4188add1052 0x29e441c8b43015e 0x2d02057cb1f105a) (w 0x138c21086451536 0x248a418c613168a 0x1dcc2cd864515f6 0x20b428488310cae)) (q (w 0x249c49147738c26 0x29ca322c82f0c8a 0x105421084f9122e 0x1c9c2cd8a72905b) (w 0x20ac322882d0cae 0x2c7c05786130ee6 0xe0c40940af94f2 0x1c9e51485588c8b))))) (q (q (q (q (w 0x146a3b9c11f0389 0x248a415c459089e 0x464270482d8a7a 0x20c60c681b6905f) (w 0x20ae24b882b1639 0x20b241cc45307c9 0x332415cb1d1056 0xe6c2a4482d8106)) (q (w 0x29ce30989230cee 0x29e61f285d51245 0x205e30188170c09 0x16a254dc55f158d) (w 0x172c1f24abb84ba 0x2bd6148827a95bb 0x196a121c2430d3d 0x174433b469f8c46))) (q (q (w 0x249c55483e4963f 0x2d0651485e29553 0x2c3c2904b438ab2 0x2d1e0c281ca968b) (w 0x2d261f285cf1561 0x1a1a5a5c3db0a91 0x7225a6c2c70596 0x11ac4a74b4f825a)) (q (w 0xc36186820096a3 0x184636387550c21 0x18423aac44d1421 0x180a18bc3170956) (w 0x2d562488b538c2a 0xc5e33583170cc9 0x279a5abca3d1269 0x244439c49e78b2a)))) (q (q (q (w 0x2d6612c85f29223 0x292a5adc31b0609 0x113450c4a4b8b32 0x2d76514855a9433) (w 0x12745974b5f8bbe 0x2d8625884a2965f 0x2ac61ef85d51561 0x2d8e2ce835d0cbd)) (q (w 0x17925b2c2510471 0x11e42a68b679452 0x2dae4b7836896d3 0x195a057c0af104d) (w 0x19e2413c6751202 0x11642f64b6d8c36 0xd6432f4b6f87ca 0x19d432785ec96e3))) (q (q (w 0x12e43154b738baa 0x15325bbc65916eb 0x18125a0c4791682 0x11440444b798abe) (w 0x2df60bd850e96f7 0x80a3c8c55f0f21 0x2cfa5bfc03901e6 0x37c0834b3f8a56)) (q (w 0xa1409f84ad0622 0x6840cf850f0492 0x1ab44b583bf0782 0xe0439c872f0dee) (w 0x4fe0f087d0820f 0x289a524c5351491 0x214a5c0c38b0a6a 0x242c26f434d869a)))))) (q (q (q (q (q (w 0x258c598490b8ed2 0x157c2de4b838a56 0x2e1e1c2866a970b 0x163e2c78591154d) (w 0x16460be81810d05 0xe1c1df83130cd1 0xe0c4f98b308627 0x5fc0c1842c93e7)) (q (w 0x2ae62968ab8954f 0x2e261be8349077d 0x26ea502c5431409 0x443f949bb88f6) (w 0x2d925c5c84b0026 0x298a157c035055e 0x345c54b658a5a 0x12e425886029717))) (q (q (w 0x2e3e48f8934971b 0x2e325c8c1850e15 0xc6c33c4b938abe 0x148407b851a972b) (w 0x155c4b6850c972f 0x26ae4d584649733 0x211a5c5c84b1715 0x6e25cdc7d103b6)) (q (w 0x96c5264b9d830e 0x2e2a526c0cf01a6 0x2e725cfc3a1073a 0x3a40df410d821a) (w 0x109401540e98376 0x19ea5cec0d704c6 0x21025d0c293052e 0x157c54f4ba388e6)))) (q (q (q (w 0x10841f24a9f95ae 0x1fcc4a18af0974b 0xbfc30b860495e3 0xd441ab8b8a974f) (w 0x2eae0b981c69753 0xd0c4c884fd0f3d 0x2eb60f387ac9323 0x147a5d7c37b06d1)) (q (w 0x2dfc26f4bb1924e 0x1b5c1534b7f89b2 0x2ece22584808daf 0x2ed61f284b70a3d) (w 0x81a5dbcb6109bd 0x12cc41c4bb981e2 0xc1241cc5230a42 0x182c3018bbb863e))) (q (q (w 0x137420a83fa977b 0x125c3054bbf89c2 0x180c18f860a9783 0xa044f84bc3892e) (w 0x2f0c182860a978b 0x28fc5da4bc7892e 0x161c12b8238976b 0x26444234bc98afe)) (q (w 0x19fe33f83649323 0x2bd62de8af50b69 0x2ed626e8a371769 0x15225e5c3f107c9) (w 0x2f3633c867708b2 0x24e25e7c9d311c5 0x105c26f49398582 0xdc2c34bd18842))))) (q (q (q (q (w 0x16542c04bd3806a 0x2b764ea8adc97ab 0x3fe0bb80ff033d 0x1d3a0bbc5a10bd9) (w 0x15ac1ba85b70ba2 0x28d432b894b0632 0x2c7440b4bd78cb6 0x16f433c856d0a2a)) (q (w 0x18141ba836d0b6e 0x19625ecc6130c06 0xc144a58225174a 0x3e45eb8bd9174b) (w 0x2f5e30986050c06 0xc6c2dd83730609 0x173c33a8677089a 0x17441cc867686e7))) (q (q (w 0x252c18c856b0e9e 0x16ee32d8a350cae 0xdcc2dd8b8d17ad 0x184c302860301f2) (w 0x9642f985da86e7 0x108432c835f0436 0x15b459183e5124a 0x2e9c1d885b70b7a)) (q (w 0x3e41b98ba506ea 0x16ee5c686050c06 0x2e962db844f0b79 0x21f447a80951485) (w 0x227c3c188690fce 0x26dc3e687ec97af 0x27ca5ecc477059a 0x27ce3bd88a5059a)))) (q (q (q (w 0x1ddc3e98477136d 0xfdc2824bdb90b6 0x81413d82370b0e 0x3e41ba83050442) (w 0x2f2426883f897bb 0x1dd25efc00904ee 0x27cc5ec877d0c82 0x7345eb8bdb1306)) (q (w 0x99c1798bdd02be 0xec1f3831d1296 0xaac01880d107ee 0x1c7c290816b17a6) (w 0x9ec10282370b0e 0x3e41ba83050442 0x16a45ef827b0766 0x1154227845d0b96))) (q (q (w 0x88410e83d908b2 0x3e45d28375060a 0x161c2d4471f8b12 0x134415582b10be2) (w 0x10d4225881704f6 0x196438f85b50862 0xc144a5821d0442 0x16ec1ec8ba506ea)) (q (w 0x181430180f906e6 0x18f44744375971a 0x27c3b745bb9162 0x24c3bd471f812e) (w 0x20f24f9c71f0fb2 0x22725ebc87b0c7e 0x23325ecc8410c7e 0x1dea5edc8470c7e))))))) (q (q (q (q (q (q (w 0x2f762f2847908e6 0x23a25efc4770bc9 0x2d7a5f0c84f0c7e 0x26ac2ad4b5f88e6) (w 0x21406b49ab88e6 0x1f540ef877897c7 0x18fc421477990ee 0x21325f3c63d17cb)) (q (w 0x2f9e5f388af0c82 0x155a5f4c9d70bc1 0x47c4e24beb8a6a 0x2fbe2e685b697db) (w 0x2fc64228641114d 0x10e400483f91791 0xf945aa8495076a 0x16f45d28bef143e))) (q (q (w 0xc643a7894b04e2 0x195c2b58a350cb6 0x181430180f906ea 0xfae1f58a888873) (w 0x1f9c3f287d90fbe 0x25043bc4a898fb6 0x27125f9c1cd01ae 0x29c503803f0232)) (q (w 0x22c201fc33d13e6 0x275c2f0884f169e 0xf0c37686f3120a 0x2fd416085ba97eb) (w 0xcf401f80d1011a 0xfe5f9823b015e 0x21c443983eb10ed 0x2a2401f887d10f6)))) (q (q (q (w 0x10dc1da83b1040e 0x180c07c894b102e 0xfe2df84290c0a 0x21f443b882317b9) (w 0x8ec50389c48477 0x2fcc0e486b513ae 0x1f4431f87e48477 0x2bc4f9823b07d7)) (q (w 0xd7c08c814d01ae 0xcf41da83b117a2 0xfc20e84250b12 0x166c20b8425083a) (w 0xa7414b843907b6 0x2fbc2c485bd0b6e 0xc643a7894b04e2 0x195c2b58a350cb6))) (q (q (w 0x181430180f906ea 0x23bc31f8854807f 0xdd623984648477 0x178423982c110e1) (w 0x7a43d644398bbe 0x21c404f87d48b77 0x4400687f6902f 0x1f8c00847f790ca)) (q (w 0x2f763f1800c9513 0x2a265ee8a890dd5 0x1fda485c90b0e5d 0x4c54447f78026) (w 0xa5c2db4a898fc6 0x18143ae86d897bb 0x2fbe27181608db3 0xd86129831906c1))))) (q (q (q (q (w 0x16025f9c55f0b0d 0x12cc24f4bf58abe 0x126024816097ef 0x2fe613785d10b6d) (w 0x2fee23a8479113d 0x2ff6295852d0f91 0x17ba393c7270bc9 0x14d44634bff8b92)) (q (w 0x19da463cbfd0f76 0x115c0454bfd8c26 0x1b9a600c0cd01aa 0x18344b446e7931e) (w 0x14be463852e92d3 0x231e26e8a830269 0x1fa2601c1f10fbd 0x1f6c47386391246))) (q (q (w 0x10742f3847e91cf 0xea454445e788aa 0x1fb43d6867b0c42 0x2a22602c52b0a5a) (w 0x249c2a44c078522 0x302625e871b08a6 0x10dc605c18d0a41 0x120c1ec8484981b)) (q (w 0x12161ef84808907 0x1faa607c4730ab1 0x18dc31887e917fa 0xb841738a889823) (w 0x305602681609827 0x9445444c1783f2 0x30662f685f30bae 0x306e1298251079d)))) (q (q (q (w 0x2a242eb82df15a1 0x1eb43ea895d1836 0x198c0e681e703e2 0x190c48b862892bb) (w 0xf6c2cb8c190826 0x184c31c87e88c53 0x18a63ed86290fd6 0xfbc18786bb0d01)) (q (w 0xf0c1e0824d003a 0x1c5c37680b508ce 0xa9c36a891b0d32 0x131423587d913e6) (w 0xff42cb86291832 0x1dbc11487e10f96 0x7402146298ae2 0x2d42ad8467081a))) (q (q (w 0x2abc3a6401d88ea 0x16842fa40438b92 0x18c460887eb0526 0x17d62eb8a030fca) (w 0x1fac3f48613104d 0x280e3f186310c6e 0x1f3c33b86290fa9 0xad4169829305be)) (q (w 0x1f942c28ad112ba 0x104c23e876f1406 0x9f411085f5083a 0x302433d45f58bae) (w 0x17f410046298cee 0x92418880df065e 0x298c1df819f06ce 0x41c37b86ad0d1e)))))) (q (q (q (q (q (w 0x5ec2ac89650e72 0x7a43f087cb0a5a 0xf9206fc7d50fbe 0x125c30c851b0896) (w 0x8062ca85ee820f 0x18bc31b87eb0fca 0x37e06f87dc8623 0x11ac33888e7020e)) (q (w 0x41e3f1862906f6 0x41c33a892701bd 0x1f4c3d683110fd2 0xe641d482930746) (w 0x1f8c235862906f6 0x17c206fc5d704fa 0x41e06f85d70526 0xc462f8828b0b71))) (q (q (w 0x19ec25e83e5089a 0x1f8c06f81070cee 0x17d43ef40df8bae 0xe5433b40df81be) (w 0x17d62e481078c42 0x2cf43e5c901129d 0x1f2a473c5a30fc6 0x2d442ad47cb8fc6)) (q (w 0x17ba4aec6f512be 0x1eb40f483c1056a 0x259633d837b0736 0x25941cd85bb12b9) (w 0x239c27185c90cf6 0xec43ea45bb8b46 0x2a2459e87df0b76 0x172433b45bb8bea)))) (q (q (q (w 0x188433083210beb 0x1014273848c8cc3 0x155c17c8445020a 0x3fc0d0819f0ab2) (w 0x1aa44af836716fa 0x1bbc37a86e112d6 0xe040bd83bf0dda 0x249c38d87dd0f5a)) (q (w 0x1f7c0f7874d0a4a 0xd543ea878d0fa2 0x1f5c3f1833d06a6 0x196c2d086210fc2) (w 0x2cf454486210cc2 0x1d3207fc5bb0fa6 0xad42f8448d8c9e 0x19dc1cf87d51572))) (q (q (w 0x1f743d683e50baa 0x249c38d8901096e 0x193c54487df091a 0x1f4c3f185a30b42) (w 0x123607f84e30b76 0x16ee24687cb01fd 0x1f7c0f889190ab5 0x138c3f1862906f6)) (q (w 0x1dbc3ea841b08d6 0xad460982e50bd6 0x3fc5448bff129e 0x18843a640ff891a) (w 0xf9207fc5bb01fe 0x63c28f448d88fa 0x19861d386788b77 0x195413084210b59))))) (q (q (q (q (w 0x1f86601876e8f97 0x239e2108415122d 0x8cc182800f15e9 0x182c30b8a751512) (w 0x160248cc55f0c06 0x16b4588495d8b3a 0x127a4b2c21b04de 0x1baa1fcc3f90016)) (q (w 0xfe2501c3f70936 0x1baa1fcc3e50862 0x2abe582849d086e 0xa8c4f982b501a1) (w 0x11d43ef4ab98552 0x3443b7871f08ce 0xa445468a888e3f 0xfd45578ad70b7a))) (q (q (w 0x18542af83d9082a 0x301a1fac99b0c2e 0x1d845d28ad70b3a 0x280c1fa83e507f2) (w 0x185c30a855f0fc6 0xf448c43f59336 0xa44544859d0b02 0xfe64cd855f15ae)) (q (w 0xf41198a7504f5 0x157c544859d0b02 0x1cdc38c403d9336 0x1f7c0de88ff0f5a) (w 0xf9c37580f501d6 0xc1239bc2f30fb2 0x9c43e987370016 0x1fbc3f3803d051a)))) (q (q (q (w 0x113422784510fba 0xfe421484310896 0x18543f183e5174a 0x157c305899b0c2e) (w 0xf41f88984807b 0xc1201ec7ed07ea 0xf401f43f581f2 0xdca01ec99b0abe)) (q (w 0xed458b43f98abe 0x2e941f284150b36 0x185430b830514ea 0x3c004855f0fc6) (w 0xfc4cd83f9007a 0x2ae239bc99b0abe 0x94412a871f12ce 0x19c54489df0f9e))) (q (q (w 0x1f64133829104ee 0xfc4557471f8452 0x1f8c2de8ba507ca 0x266c1fc803d0012) (w 0x157c39b875d0c16 0x27e41f3871e9233 0x16742c0807515ae 0xf448c82731512)) (q (w 0x1cdc302861707f2 0x2a3238fc55f1336 0x1c7c2e583e513aa 0x2a242ce858104a2) (w 0x246403a827315ae 0x1cdc302875d0c2e 0x1f8c4cd83f9007a 0x165c1f2403d8abe))))))))) (q (q (q (q (q (q (q (q (w 0xf6454f42738b96 0x9ce30d82730b5a 0x157c00482771791 0x8dc375471f807a) (w 0x180c302827b01f2 0x9ea39bc617174e 0x3e417f86eb046e 0x9ca48cc6030c0a)) (q (w 0x2a2439b89190c3a 0x95c3f182910b66 0xf448b855f0b0e 0x1cdc4cd42738e3e) (w 0xf42af85870442 0x2c5e445b38e3e 0x9bc25a849f0c3b 0x245c12b85b31512))) (q (q (w 0x1cde2af803d0b0e 0x143455c89870e51 0x1bac6028bd3005e 0x1f7439b849b0fbe) (w 0xf9450c844b0862 0x18143ae862d0b36 0x8a43f1848707ea 0x2b5c214871f04ce)) (q (w 0x9bc3e7828f04e6 0x16cc544866304e2 0x245c2af858704ae 0x187418243f5807a) (w 0x9cc56585ac8c3b 0x18141fa87ed0c26 0x9bc30e860b093a 0x95c2d98a8904e2)))) (q (q (q (w 0xf448b855f0b0e 0x1d2c5ef87d884e7 0x1dbc16182a31236 0x10943758bd301a2) (w 0x1f9c2d68273083a 0xfd43f6861301be 0x1f3c30e86050c16 0xa2c147826f04e2)) (q (w 0x99c38f85b31512 0x161c12b82290b12 0x37e01e89170abe 0x166c1f28b551309) (w 0x37c5d2803d122e 0xf64cd87e30abe 0x1e7a06fc073032d 0x234a139c4e509d2))) (q (q (w 0x9ce13987a909ce 0xa3e45484f10f35 0xc7c30080f9060d 0x9cc14788b481f3) (w 0x136420b8a7c84e7 0x121c54a8b7c851f 0xe841ce8a88860f 0x13962c785e287eb)) (q (w 0x13a617282df1511 0x137430180f11775 0x163e3ae8b8d0922 0x16ce1ac83531511) (w 0x1f94300c03d0fd1 0x196425c8adc8c3b 0x73c3b9471f8cbe 0x136420b865e8e6f))))) (q (q (q (q (w 0xf5c00282308ee7 0x164c39d873d0d7a 0x142002c563048e 0x25043f0473b8832) (w 0x30c36081688f9f 0x2c8c49d47e1810a 0x1f840b489199086 0x1f86042884b0186)) (q (w 0x57c067803312fd 0x214249dc5030846 0x18f431c884d15f6 0x43c0df8b0f08b2) (w 0xb7417180851716 0x25061e383cb1096 0x2c3c2aa8b8f1089 0x1ad22aac84b0a4a))) (q (q (w 0x1e40e380b30d2e 0x15540dc81bf02d6 0x11d4420498583be 0x140427189851337) (w 0x266c2aa4985908e 0x140427183b11076 0x15563e8884703be 0x266e17282df1715)) (q (w 0x2cc0b580790375 0x1ce435c869b038e 0x266c42784790a9a 0x77c4c2810f0aaa) (w 0xad44a08a390eea 0x1f441e383b30796 0x140427183b11076 0x13f4421884b1646)))) (q (q (q (w 0x27c4204555908e 0x19ea4c2c81f1283 0x14d442a8a038b9e 0x241439785570a4a) (w 0x7540b884e3038e 0x15543d8894114eb 0xf1c4258b23108e 0x20ec3e883b3103e)) (q (w 0xecc4c245558762 0x29d442349858fa2 0xec441d87d1078e 0x2d5c4224a75930a) (w 0x2a7e4258525161e 0x172c557cba3109d 0x211255cc4310b72 0x156c2ab8ab90a56))) (q (q (w 0xa941338a0310aa 0x1ad448286d30e5e 0x11440dd4ab989c6 0x24d40b588450a42) (w 0x76c54f8ab9038e 0x261453a87b1108e 0xf1c1e582b507b2 0x20ec3e883b3103e)) (q (w 0x15543c984e30762 0x16a44d4885094eb 0x22417486390bb6 0x6fc12e8065052a) (w 0x281425d86590372 0xf241e583e50972 0x212c58e8843078e 0x18f44264a0584ce)))))) (q (q (q (q (q (w 0x108420a85850c7b 0x8a436982a5140a 0xad40e489cd0d6a 0x210c09083b3103e) (w 0x29d442381db163a 0x1f442aa87931096 0x1f441d9881f1282 0x261451e81c8940b)) (q (w 0x28f627187d10a4a 0x215254fc63d1085 0x138c327867917d6 0x161425c8a169573) (w 0x8a454f8ab90cb2 0x28f41d9881f139a 0x20ec52d89050e5e 0x48442381db0762))) (q (q (w 0x1f444258b1d1086 0x28f450287b11282 0x210c423812103b6 0xad44258a75163a) (w 0xecc40f83c70792 0x15562aa87930fa2 0x17940b889290ea5 0x6fc0ef84790f62)) (q (w 0xb7414a8a390eea 0x12f431184c11716 0x6ec3d84929856a 0x71c0b58171140b) (w 0xa542f287530d72 0x1dd417781df08f2 0x285e42782b51472 0x214253acba30bc9)))) (q (q (q (w 0x2e2c30b8a9f8c6e 0x14943934ab9909a 0x285c0ef872788f2 0x2ae4565c2dd0eea) (w 0x213c49483e50b36 0xecc1e382b51096 0x196c1d8883b0fa2 0xf2432f825d0b12)) (q (w 0x24a61e58555108e 0x266c2d0862307c9 0x197c32d884b1252 0x2132494c3c90aaa) (w 0x266c2ca8617153e 0x1ec458781b8953f 0x24d40b58171108a 0x261455cc84b038e))) (q (q (w 0xcac49483d9078e 0xf242aa865b0796 0x2b763e883b11076 0x29d635a89d714e9) (w 0x21040b5809f0395 0x2140b181b50232 0x7540ed87b10f26 0xcac1778a7515ba)) (q (w 0x16241e382b50442 0x2a7c427825d1252 0x196c32f83cb108e 0x207c3e883c90aaa) (w 0x2b2c5c549298766 0x211c54f884f1252 0x196c32f858904ba 0xf241e582b50aaa))))) (q (q (q (q (w 0x20ec3e883b3078e 0x1c9c50b45558762 0xad45c582dd0eea 0x1c0a393c99b109e) (w 0x1644224840d0952 0x2d42a68559004a 0xa9c52881c70166 0x261c35c869b12be)) (q (w 0x11e42f287530ea2 0x1c9c1718a390eea 0xad442487f1107e 0x103640f899b109e) (w 0x5ac0b885251409 0x2cc0e3855900f2 0x112634c868d12be 0x26a42a6c62f10a1))) (q (q (w 0xa942f182670b7e 0x11e422486d50ea2 0x112640f8a390eea 0x1a6616e82e31715) (w 0x1034224858b1099 0x1a644cd884f056a 0x20ec1e383cb108e 0x1f442aa88530762)) (q (w 0x77c423440d8766 0x1dd43e8840d0893 0xb4028440d8d32 0x5a40b180c90e4f) (w 0x213c27285e48ea3 0x275c55c8a3905d2 0x157439c87330d72 0x21243f8883f03b6)))) (q (q (q (w 0x1d443c944e5856a 0xf6c25284bf09ca 0x212c480846b0a4a 0x13960878168894b) (w 0x46409089471085 0x1d444a081c88ea3 0x76c2ae87390d72 0x153c20f84e50f26)) (q (w 0xf2442a84a507ca 0x20ec1d9881f078e 0xc2c10e88530762 0x14941e587d1081a) (w 0x24042358555108e 0x1ec2252c4531096 0x6140b888450a82 0x1d440b387928abb))) (q (q (w 0x1ec23a8c41f0232 0x76c0ea879309ca 0x11ac20f875115fe 0x213c0ea8b42883f) (w 0x1c6c2df85eb0f62 0x12942ae841f0c52 0xad4425846b1202 0xec441d83c70792)) (q (w 0x14941e587d1081a 0x25040e3441f908e 0x1dd2252c7390d72 0x303c23a884f05d2) (w 0x207c25288410ab2 0x211c29287d10766 0xbcc306832c894b 0x67c1b3866901fa))))))) (q (q (q (q (q (q (w 0xe143548971131e 0x28f408c8bb48abb 0x21441f88749092e 0x2c3c31788ed127e) (w 0x6140b888450f62 0x20ec42584a502d6 0x211c3e888530762 0x13ec49d44a58aaa)) (q (w 0x43c1ed804d09ca 0x214422c8ad68bd7 0x1d5431783e511da 0x1d46429884b096e) (w 0x16f4428855f11d9 0x37c0cb80710c5e 0x2c3c3a8816301de 0x43c3f081b50bd6))) (q (q (w 0x7543ba87930f62 0x107c25281df03b6 0xf1c1e4884b108e 0x10342aa88530762) (w 0x1c9a20fc3cb0fa2 0x13940df81630fc2 0x2102252c21d021e 0x211c3e887750e16)) (q (w 0x157c58845eb82d6 0x16b431788ed10a2 0x13c42f582e9043a 0x155442988470f26) (w 0x103425283b3081a 0xf2c20f83c9078e 0x21145c888408e4f 0x114404285210eea)))) (q (q (q (w 0x6e40dd811307ca 0x12943c984f10e4e 0x20ec1e383c91096 0x1f4420688530762) (w 0x15541e5841f108e 0x12ec08785068227 0xc245c988ec894b 0x141c25c832d01ea)) (q (w 0x6e40df85eb0fc2 0xf2408984e3094a 0x107c20683b1078e 0x71a089c5550796) (w 0x14d42ae86b1130a 0xf24195867910aa 0x20ec0b8840d078e 0x211c3e881d50762))) (q (q (w 0x58c3c944a5883e 0x155c08c84e309e2 0x15743588731038a 0x12ee0ea81710a6a) (w 0x19e430d86251691 0x1ec425284bb10aa 0xf1c1e4884b0226 0x103442983b11076)) (q (w 0xf2c20f88470fa2 0x186c2a641138aaa 0xf2425d88550cf2 0x214c1d8883b078e) (w 0x107c42387d1081a 0x295a25dc5550796 0x76c420809f08e6 0x1f84427879309e2))))) (q (q (q (q (w 0x5ac032808905d2 0x12ec3d881b9037e 0xecc40f83c70792 0x1f44206822110a6) (w 0x15541e5841f108e 0x156a1e4c11307b2 0x1cbc42784bb88e6 0x71c3ba890505d2)) (q (w 0x207c420809f0e16 0x155442984f10766 0x1ec4087879303b6 0x211c1e4840d094a) (w 0x27c4d5454d8fa2 0xba442788410abb 0x148421480690112 0x5ac0c281bb108a))) (q (q (w 0x1e4c27881db0a9a 0xf2425287b1021e 0xf1c423811307b2 0xec441d83b3103e) (w 0x1034110855510a6 0x22620f83cb0fa2 0x2852089c4490fa1 0x2404314867908aa)) (q (w 0x10940b443c78836 0x2dea1e4c5ab0842 0x1f3c3bc43cb80d2 0x4361c9810c881b) (w 0x2c1a20fc0130e9d 0xee44c844498836 0x13c627c8772894b 0x18422a6c9cb1515)))) (q (q (q (w 0x7a45c045558ace 0x29c00480a88b57 0x2a629e8370814f 0xdc646a81d50f91) (w 0x18122f5c8650fed 0x2ad2308c75d0c5a 0x157c39a46258066 0x257c2ab4727922e)) (q (w 0x1d3e2b68a988e6b 0x17ba3a8c56907c2 0x16b23b9c56b0ada 0x9ea3bcc58115ee) (w 0x1f262db85b500ea 0x2b5c03a828b04f5 0xf3433b47cf9352 0x1fde57385928fc3))) (q (q (w 0x24a63bf84771131 0x24ee2db8ba50bb5 0x3400880130e09 0x4c104498591c6) (w 0x26462b4800d0022 0x18aa4cdc0130405 0x11dc450462b896a 0x25442049ab8f0a)) (q (w 0x28562df8274940b 0x2a0a50bc4970c05 0x5b43414a3d892e 0x4743414a5182de) (w 0x2a2e0c7852094eb 0x284254bc437152d 0x2a7e26e84e1082a 0x2ad620e841b0cbd)))))) (q (q (q (q (q (w 0x19a255ccbdd1275 0x1f924b4c50f12d2 0x2dd432f4acb8c62 0x2b761ac859d0cb2) (w 0x2b9e03880751415 0x1e8400880130f1d 0x72257ac7a1001a 0x3410244cf899e)) (q (w 0x168c5ff4b058026 0xf1c2f94b0785ca 0xf1e3218bcf0cbe 0xf942ea86290be1) (w 0xf1c2d085f50c3e 0x1eea1e3c643179e 0x71c49a8b4382e2 0x2d462ca8b109693))) (q (q (w 0x345abc20513f5 0x2dd64c880130022 0x2c1c2fa856f0c42 0x2d5a1e3c3c705be) (w 0x2f3c5ba45f59322 0xf1c1cf83a30c86 0x184c32c43c7960e 0x2d0e0c28b42960f)) (q (w 0xf1c1a983590be9 0xd8c13d89fa8beb 0xf1c1a983591322 0xe4433b4b578542) (w 0x15bc5ab886516eb 0xd641a985f5001a 0x2ffa2fac5c9078e 0x442b7856b0fc2)))) (q (q (q (w 0xd4c1ac85c90bea 0xf345ff45f5878e 0xd642fa80130ad6 0x15bc33b83c706a6) (w 0xd4c2e485f50026 0x206a1e6c3c706b2 0xd641a983cd0766 0x19445ff43cd878e)) (q (w 0x1f8631f88ea8beb 0x206e096811f0f35 0xb7c1e385f50ced 0xf1e2e483cd0746) (w 0x44009800d1011 0x79c0f2876a879b 0x5ec0c287ac83cf 0x1e4c09088428beb))) (q (q (w 0x76c3bf481b9036 0x24c449a486583ae 0x232c1e648eb854a 0x232e4cf82a4879b) (w 0x44009800d0df1 0x8bc4e6499f91b2 0x2dee04988ea96af 0x1d225c0c4971769)) (q (w 0x1d2220bc4170842 0xa3a5c7c4130836 0x1d543ad87490af2 0x28fc505841707ca) (w 0x24825c8c4970a3e 0x11a25d1cc0f013e 0x5c439b4bb5813e 0x2f3e5dc84dc9777))))) (q (q (q (q (w 0xf025eec1d30fbd 0x7641df4c038582 0x91c2c94c058686 0x16745b842478aea) (w 0x241aa8134980f 0x27c4e64c09801e 0x30462df89a8939b 0x189a5a3c09f168d)) (q (w 0x2142a346278972 0x2712609c1b9036a 0x22ca60cc2bf0126 0x195a60dc63b0c82) (w 0x21f260ec56f0ad6 0xbb2411ca091046 0x3c18242ed84b2 0x307e07884dc9413))) (q (q (w 0x11ac05880d30ef9 0x24c0e340b1839a 0x11cc44a4c21830a 0x22a40f087da9847) (w 0xe1e1c38770984b 0x1dc629985310e05 0xa8a613c4370b79 0x84118467f8cfe)) (q (w 0x2252010c2a3054a 0x2340584231813e 0x1a0435e80208163 0x1af608c81c48043) (w 0x22ba614c4e31239 0x30ae31f8c1b0abe 0x1ee22e3c4470b8d 0x14ac29a88a7165e)))) (q (q (q (w 0x14ac2ac4c2d8a4a 0x1a0c38483ee985f 0x30ce1288b109863 0x20cc3b2864b0e69) (w 0x191c57747358cd2 0x1812323c7350c92 0x19f2324c8431856 0x165432c41818302)) (q (w 0x2bbe60d88428e6b 0x157c4aec23312b9 0x30d431f88ae986b 0x192449f86171002) (w 0x210c60d826f1086 0xb5c16988008c93 0x118c0588468986f 0x1da41f3833d077e))) (q (q (w 0x225448b865f0dee 0x1d9c3af829d052e 0x199c40088e70b36 0x185c2df842907ca) (w 0x16f43ae8c350c1a 0x22bc01f8ba50b6e 0x22b449f863f1856 0x2bbc43983831086)) (q (w 0x11d461488368163 0xb6c333877d0c1a 0x16543f785f30b7e 0x16fc61b8200853b) (w 0x20dc30686170cce 0xa74235891d09c6 0x217432480b0853b 0x19260f088a88163)))))))) (q (q (q (q (q (q (q (w 0x127a5efc2cd17bd 0x1552614c60b0eba 0xbd421e84a7080a 0x143c33485590aae) (w 0x263c397836714be 0x1ac44828971135e 0x26bc4b442f58a56 0x1cbc6074969931e)) (q (w 0x10142578554986b 0x15640cf86690886 0x30de29a85570cd6 0x9aa058c3b30161) (w 0x72a366c7030d9a 0x196a61cc36912e6 0x30ba61dc61706a6 0xb409b4c2f88f2))) (q (q (w 0xc7418c816309ca 0xb144f84c3d8602 0xf040928341067e 0x1a3437681c5077e) (w 0x1b943708091011e 0x23e1c183671486 0x198c14e8c2b1571 0x24fc44a863f115e)) (q (w 0x263c42188a90123 0xf0437a895f0dde 0xd9413381cd056a 0xad41e086ed0dc2) (w 0x21cc1c180b105e6 0xa760e6885d0fb6 0x147c4a580f90e69 0x21743228525185a)))) (q (q (q (w 0x3e46168bbc858b 0x257c615803f0ab2 0xb3423c83c10dea 0x18fc45782c51162) (w 0x5ac0c288a7127e 0x7cc454877d011e 0x210c3ff88ab110e 0x21741c180b105e6)) (q (w 0x99c15940f9839a 0xd940468229058b 0x1b6c37081c90676 0xd0c60286ed120a) (w 0x1b6e421879b1036 0x30dc4544a438706 0x1d7c1df8345067e 0x1b84355895f0dda))) (q (q (w 0x1ee40b883670dca 0x73414e8a4301f2 0x2c41798843110e 0x17dc3ed88730706) (w 0x24442140f990ba 0x1bd44af86ef131e 0x1bb4370836504ce 0xbcc1c182b50782)) (q (w 0x246454885d0162 0xd942f182671821 0x1bb437986e113ae 0xa7623983830782) (w 0xefa608c09d0cf9 0x30fe48786ed0666 0x6141b382f50dc2 0x30f217ac6350706))))) (q (q (q (q (w 0x30b422a83051646 0x165432282010be6 0x2252322c85d115a 0x18fc45782cd053a) (w 0x217442180b105e6 0x5840268b0e853b 0xc1407880eb165e 0xc12616c8ad187a)) (q (w 0x2cbc0dd81b7064e 0x14045918b0f010a 0x22b414e877d185a 0x17dc17a88a7127e) (w 0x210c05882f30fb6 0x33214ec88710ba 0x28c0228b23010a 0xc144ad877d187a))) (q (q (w 0x5ac07a818d011e 0x1ffc45688ab110e 0x2c4179884310ba 0x1914458408f8fb6) (w 0xbd4453808f053a 0x221c49f863f115e 0x17dc05882f31086 0x1f6c42e80f90122)) (q (w 0x1a3461f408f90e6 0x6141b386e50dc2 0x30da07cc7db114e 0x257c376875f0626) (w 0xd9c37286e10d56 0x18d43dc81710a6a 0xbcc4218887011e 0x1f6c43983830162)))) (q (q (q (w 0x1924454885d0bee 0x290a047c7db10e6 0x23c3cd81d90122 0x21cc05882f310ba) (w 0x23e4218c1b0fb6 0x36c00f84050df5 0x19a42228055095e 0x71c0e285570ab2)) (q (w 0x257c3af81a1033e 0x1b9437086ab0d1a 0xe140b8853506ce 0x6142958afe803f) (w 0x23e1d9808e8123 0x2c61d383a91001 0x2c1c06dc6351169 0x22dc058825d04b2))) (q (q (w 0xbd6491893e853b 0x177c2c58b79115d 0xefc37989d71846 0x12be43988b51312) (w 0x28d42c5c5cf1645 0x22d608481368c8b 0x19e44adc613127d 0x24fa5bcc8b71487)) (q (w 0x184c06d4c2397fa 0x150414e867901b7 0x1bb4482890f114e 0xad41a188b70786) (w 0x241439b429d9086 0xe040b883bb0dda 0x1f6c15a829d0f72 0x2afa14ec8430686)))))) (q (q (q (q (q (w 0xd0c4548bbb120e 0x1bb460243bb8702 0x16bc3024907920a 0x13406a4c2d8cea) (w 0x61429088a6986f 0xcdc1b34c3d82d6 0x16bc61e81c50dc2 0xdec1df86ed120a)) (q (w 0x210c4ad86050cea 0x248a61fc7db10e6 0x2624309865b0b16 0x162e4568c3f067a) (w 0x127c0798bef14c5 0x181c4548185090e 0x6ac0d888a7009e 0x15042a1871b0ce2))) (q (q (w 0x22b4058858b0a4a 0xcdc48741ab8fb6 0x181a2c5c7290d72 0x162c287848712b6) (w 0x229c0c2884301f2 0x22ba07cc8730fb6 0x24fc31f86570b36 0x181c2438a6309c6)) (q (w 0x19b4611458b9086 0x229c45481850b16 0x290c29285410e36 0x1f6c42e88ad0356) (w 0x30b20d5c08f116e 0x24140e28c3d01b6 0xdec52140db8dda 0x1e6c40d80db180a)))) (q (q (q (w 0x23c3ed88b71086 0x254c13940db90ba 0x1cbc2878557090e 0x243c3588905135e) (w 0x150445388a9030a 0x6ac40d80db0a4a 0x22dc3ed887310ba 0x14b45be40db811e)) (q (w 0x138c5af88948357 0x12bc583865b0b12 0xeac190874d1162 0x22a433a85bf0536) (w 0x1ee443983811486 0x9ce42e808f116e 0x290c139866f05e9 0x9ce06d808f116e))) (q (q (w 0x15425684450df5 0x15642ab81250252 0x296c0e381a1033e 0x1bd448286a912be) (w 0xbd60b886ed0dde 0xcf44c485010cb5 0x249c1fe82f5077e 0x22ac44388a901f2)) (q (w 0x1f6c42187ff115a 0x256c29288730702 0x1ee404788b704e6 0x1e6a07cc85d01b6) (w 0x36c3dc80f90776 0x1f6c439884310ba 0x16da07ccaef01b7 0x5c41b34273851a))))) (q (q (q (q (w 0x19e432280b085eb 0x2bbc49f86131246 0x2c604788b7115a 0x248c33c829b1439) (w 0x2c4577893d0c26 0x2c604780f9116e 0xbcc17c80db1165 0x306a06dc84310ba)) (q (w 0x1e6c3ed881b053a 0x3e63ed86db1086 0x21cc07c837b16f1 0x217404780db0162) (w 0x3e611b82b28163 0x2c642180b11835 0xa76253843d0df5 0x1564092812900ba))) (q (q (w 0x24d453d850f0aae 0x1a3454a895f121e 0x22a40c283670dca 0x150438d88a707fa) (w 0x1ffc45688ab110e 0x27aa17cc5250fb6 0x15433e43bb82e2 0x296c0e381250252)) (q (w 0x684142868102e2 0xd9c37286ab0d1a 0xf041df8341067e 0x210c3ff88ab110e) (w 0xeec0b8852510e6 0x1f6c42182f90f72 0x4a402d829c80ab 0x143c2ab8559024a)))) (q (q (q (w 0x7140e3836b14f6 0x2414370896b12be 0x6860c286ed0dea 0x1741b5896f14f5) (w 0x494094867d00b6 0x16e0c281c5038e 0x143c2ab848909e5 0x1ac448289af0e5e)) (q (w 0x1b0c4ce88b300b6 0xd0428086810426 0x221c19e8989068a 0x4e442187ff1156) (w 0x176439818507fa 0x22c40f9847d186d 0x1a0416482cb0efa 0x221c0e3805b011a))) (q (q (w 0xad40c287ff1156 0x129c21e86cc80b7 0x143c2ab855900c6 0x26bc397836b14f6) (w 0x16c358890512e2 0x6140d0805d0786 0x1c6c45383fd1152 0xe041be87b90a82)) (q (w 0x22ac443805506fe 0xa8442187ff115a 0x15629287db10e6 0x155c1bf84a70485) (w 0xf0c21e850f0676 0x1a243978c051712 0x24140d08aff135e 0x243c52086b10d66))))))) (q (q (q (q (q (q (w 0x229c1fe88a9030a 0x22ac44385410e36 0xd0c29287ff115a 0x5c43968bba80b7) (w 0x206c02d87b90702 0x36c05880550f36 0x23c45b884310ba 0x1f6c32487db10e6)) (q (w 0x184c33c405590e6 0xefc197836680b7 0x6000842e80bb 0x1dc202ac3b300a9) (w 0x24740a285910812 0x25240e284e30136 0x1e6c40d88371026 0x884192835505da))) (q (q (w 0x24143ff88ab110e 0x257c37886a30dda 0x78415a8b310dea 0xe0c19e863f115e) (w 0x18e421882910e6 0xa5c14589a915dd 0x18fc45780631002 0x18e3ed884304b2)) (q (w 0x16fc047c46b0fdd 0x18342718667123a 0x22c44dc87350cbe 0xcd41b2409b915e) (w 0x2ae413380b18546 0x18fc04d85dd1856 0x1b844c7895f00c6 0x1bb437786f51236)))) (q (q (q (w 0x20a442182b51662 0x1f6c0f088b70706 0x194458b406390e6 0x22bc615803f0ca6) (w 0x26e421863f15de 0x22c44dc871f0401 0x1b3a06dc8af115a 0x26a41338895013e)) (q (w 0xfc30686670b7e 0x1bbc60d898f1856 0x22bc06d82c11662 0x24fc031809b0c7e) (w 0x20a442188a903c2 0x1f6c45b88730706 0x2c2031c05510ba 0x19fa04dc91b0dc2))) (q (q (w 0x1bb41de832f0662 0xf9204dc3830136 0x2c62f889d508b2 0x154421484651129) (w 0xcdc2df81c915ae 0x1c5c1b286670cd2 0x1b544b8898f0d1a 0x36e31f88af0da2)) (q (w 0x20c58781f70375 0x229c3dc877d0742 0x6140b882c31002 0x30e44dc859d02d6) (w 0x8a419c8af70b02 0x22b406d82a50552 0x8c431f88af1856 0x30ac01f860d0c2e))))) (q (q (q (q (w 0x22dc02a882910ba 0x1df206dc84300c6 0x194416183cf03ee 0xad411485811372) (w 0x49645782a50552 0x200412e8b21180d 0x7d41e787cf052e 0x1a344a4879b06b6)) (q (w 0x20a442181250daa 0x185c457806300aa 0x20a46158231007e 0x18e421863f00aa) (w 0x1ee2092c17d0301 0x36c1bd838500c6 0x2c5a031c85d116e 0x2e941f2859b11ce))) (q (q (w 0x30ac457803f0c2a 0x22b403182670c7e 0x15645480551086 0x306a031c1250d01) (w 0x1f6c421893f00aa 0x36e295866880ab 0x306c02a83f9115d 0x1565f2893f1086)) (q (w 0x178c2f084070b25 0x17c2092c2830512 0x206c3ed417d8b92 0x2c625b80b08303) (w 0x25a20d0c9310549 0x614405852b030a 0xf5c38e84f28463 0xa2c14b85b88487)))) (q (q (q (w 0x17cc2ec8b1a850b 0x11ec246429d8be2 0x171217cc29d0593 0x110c25585550422) (w 0x10144c7866b0cd2 0xf045c18b3f0dde 0xc32108c52b0706 0x38e1b4836501c6)) (q (w 0x267458384211575 0x16c210871a861b 0x17ca19ac99d160e 0x24d219dc59708fa) (w 0x1c7c2f743bb813e 0x23ec29588c4880b 0x10be490855a8813 0x161221ec0951145))) (q (q (w 0x133453f444587ce 0x296223eca630aae 0x11f623e84c70996 0x1ae43b484cf08cd) (w 0x26fa244c7390e5e 0x12242ad84cb0992 0x9c42e985b88913 0x21342ca884e891b)) (q (w 0x109621280508957 0x2fec3bd84730f05 0x12be2ce8584895b 0x1412263c6410c79) (w 0x196c32c84b70842 0x13264a087d08843 0xd36371834d0f25 0xd1e37183470f2d)))))) (q (w 0x1e32222c2290889 0x48e262881b0246 0x484267c09f0391 0x13ce0088b048243) (w 0x140631083550cb5 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6694002336941594509299493257150535),(2,297137347494770285183347638311),(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(14,3925385817382702699704222881551757502893400078),(15,20771215915279992755492794126762762269),(16,411078048925814595148352666896638757109794),(17,827042477460455760500823244872),(21,515043509127709532471063355532),(30,16309346334),(31,136905574211810),(33,139104395952309),(36,65289410570967669760229511),(42,14362820694),(45,1139547611231649980),(46,792376528217830102324822147098),(49,16616688732437931716369072554770653190),(68,12953460790),(71,1121528814205984849),(72,309514329630138465305336471574),(77,37781330205429361757511722),(83,11678122127),(84,139102919434427),(87,1425454),(88,8892357585753643548848),(109,14020088509750865256508),(111,981896331680506002),(113,52174511276858908223245567086349860904),(114,127242468005662085500534803),(116,8117414157133615882380),(124,8523188491806907154567),(127,1139547611097038878),(131,1139547610761617589),(134,8117409665079062012051),(137,3624149009),(139,534854176828936409132123234440),(144,86441406191725022686732313),(145,83568722632727),(146,911232676665532739478851264552),(159,53330676465697),(187,1121528814205796553),(190,139104395854000),(192,117657945423895),(201,119859250954395),(202,7822338331537795268742),(208,1292559484488859662),(213,12765583798204147130397),(225,240188175866838093827227697166),(243,684626314707345437),(256,1121528814205984944),(257,91819019944070),(258,94018043199622),(259,98416089710726),(260,124804368777350),(264,1393959929388056814236432653625227009948254240),(265,14905419600110310195234),(266,92918531571846),(267,95117554827398),(268,99515601338502),(275,15838961803),(280,8458542304514273450104985848602655),(284,95668787273862),(285,16913318012),(286,126455112851590),(287,126455515504774),(289,2434136767347830231678982132613144),(291,1621361843598065703),(309,1342097980676988938),(313,129757540229293),(314,129755929600175),(317,837765199746654346),(322,13557440685),(327,1049465171511795922),(334,75264524628591471362441389),(343,11879637135),(354,792729752825872427),(356,1085492868750647441),(373,7084346957107501006992),(374,8855301948225745174700),(378,11584825526706189361181),(380,75264524628591469214933137),(382,2332724719933924086383570313297926),(386,102266662445202),(387,15828256725347812728861),(388,133053390676114),(390,76473745663680668939780273),(392,1085497266528665773),(393,114859759342597481028821024),(395,517249969341432039186687935647780430217282),(410,76473745663674069051441309),(413,1085494517279621265),(419,1116998270905163831),(422,136349642924089),(432,1116998273120755879),(440,1134992876326101023),(441,139104933011682),(442,12322934001327489499150),(451,123617277192009961460531234),(477,86441553765684210439553055),(478,11806479192865622130736),(483,139104932995265),(484,614088687900872197106937569428),(485,111611974123661),(486,98967590600800),(491,14499591248083033849922),(501,1884190),(503,12027736550504451858438),(506,869298643206905886),(508,139104933011687),(514,9187564043776204144816),(516,9298276025712023183453),(518,12886081569),(520,124523196739434889154707464),(523,1094502817254269129),(527,1026919683100868776),(528,9187577548526832779416),(530,1049431081818857606),(534,14942159955973048975366),(535,29319698112917294823948302),(540,111228259463236327041671215),(542,1116958680366063631),(546,127558851551271),(548,1089990971021205705),(574,29319845736439717038383130),(577,16107839632),(578,117112015749264),(580,29319661219454985995280398),(582,112713499369645),(585,118211795427475),(594,977399323082367033),(597,1121524407836917814),(598,131951059804241),(599,1121523314097201318),(605,12987016787981637378080),(611,1884247),(612,3624263695),(615,10551893420373096783894),(621,68916704763853643288092819),(626,65288783476248604570755208),(628,1085473625149415454),(632,1121514518809747640),(633,1026919682631098536),(640,1139547609419391129),(663,138553096110173),(667,2515266406971510306941989988876316),(677,138553297944732),(678,9298276039463033012434),(682,297140974714950986839901093940),(686,279803768576604378913216659487),(688,16242229475),(711,1094498968695120058),(713,13282196222757367775272),(723,1117024664621465800),(724,1080992019110232232),(725,4612122915974116933661),(726,1117024664621220008),(729,1121502422503882782),(733,990912328639144093),(739,307042076661126502511570075692),(749,1135039063399170220),(755,15906709713),(757,837768498281513018),(762,85768014356507),(768,15503081502),(776,9298276039463032750258),(782,7651246110),(786,118211594018951),(787,1135043461982863577),(788,9335115476167445512380),(789,1135041812513841332),(790,1135043461982617780),(803,37783396411922745173442592),(806,1020099166546597742856454406176),(816,1139544860908757149),(830,14351864145614343323654),(832,14315123789751604543522),(833,15089733908562725388294),(834,14499591230488700059682),(835,15089887040847405711394),(837,3023169),(839,3547451),(841,3350793),(842,3219725),(843,3481873),(844,869293696008462390),(845,3547409),(846,14647165183078376472610),(847,1121515068766748853),(849,3449113),(850,3547417),(854,3547421),(855,3023135),(859,1121530462063755417),(860,3547423),(861,3187015),(862,1288112508703596570),(863,14647165200672710262850),(864,1026940026482163865),(866,990912324880752787),(867,14942313105852063088706),(868,247603725590029681966163705866),(871,19647258394225192691040270),(873,3481903),(875,34155991687194967395319822),(876,9298276039463032791218),(878,1292586425543950368),(880,3383611),(881,1116976274834137143),(883,1878131345130750012),(884,3350845),(885,80273610948638),(891,3547457),(892,1035908187906162790),(894,1089951383434608754),(895,1080944184179867760),(896,702641815480746012),(897,15052993570294320398402),(898,1116972981198831736),(901,3579064710499651502097),(902,3187019),(904,1508768004824694864),(906,3481935),(909,1139536064882999453),(912,2842945),(913,2842911),(915,1094502268303753416),(917,132506319544525),(922,1121530463808970936),(923,10551785325185745502233),(925,896308694488260742),(932,1094495120471548102),(935,125909249769676),(936,1876186),(938,1026942225639629000),(939,11806208973589243494429),(940,1085489020191482032),(941,133605831188693),(942,133605831123122),(944,1044962122311319752),(945,24181431311140196295327758),(948,3383631),(952,123315045737123898500644930),(953,16175112368),(956,9150666051479267508390),(967,684627416971264024),(968,74962367014717751138255046),(983,9187573055923462799573),(996,1062973769357050028),(997,131957033476281),(998,309519165813032273038830600224),(1008,133056342933559),(1015,1121528814205984976),(1017,80273610948662),(1019,2434149150677748454006948261855266),(1021,864771402066083904),(1022,80273610948686),(1024,963869287847886934),(1026,981864992377716826),(1028,80273610948704),(1029,1414228693312036890),(1031,1914091971287842864),(1033,5050916748228279694518374927663136),(1035,105557411618831),(1037,117657944973335),(1038,1135006073687965820),(1040,10551893412126692425745),(1041,8855301942176215605295),(1043,76473745668182069678473425),(1045,76473745663674071132086487),(1046,53199119357155448965939336),(1047,118211594469399),(1048,66499000473371151367766155),(1049,37783211921949166198521888),(1051,1121530463808970968),(1052,8412701700842472407194),(1074,79167052046361),(1114,7895913612811959443590),(1123,972895731106119826),(1125,1589797059895312398),(1139,133606166700233),(1141,225322920576877649162462814222),(1142,2031846),(1150,1639378441399271468),(1151,12322934001327489499206),(1152,125359158403281),(1153,11142049619144025038865),(1154,3383583),(1155,10588723865274101784601),(1156,1445673074652561430),(1157,106695673542787255820214286),(1158,1292568831210160160),(1159,10551947470165694996502),(1160,1589806406348177440),(1161,1292568830941724704),(1162,837722313356206107),(1163,133606233923782),(1164,8412692696392130568246),(1165,3383599),(1166,12986944725439260139551),(1167,2892063),(1169,1139547611231781084),(1170,1026940026280878283),(1171,1139536064883155144),(1172,79172421288017),(1173,1103515515207966922),(1174,11806425149669892284448),(1175,8855419025868775497821),(1177,8412683683694915035271),(1178,10551947470165694996494),(1179,86441775180659589822799886),(1180,96718234826095207838384153),(1181,1135039062660710570),(1183,2031830),(1185,1094477525801844870),(1186,109962371203209),(1187,118211527385238),(1188,10551974489564368805902),(1189,102266997989522),(1190,2629947),(1191,139104396050640),(1192,1121523864993988761),(1194,19647258394216945615552526),(1195,1715924790516842528),(1196,1715924790516776992),(1198,1121523315976298665),(1199,3514721),(1200,2892097),(1201,1445708812874547232),(1202,74962256293718161576272043),(1203,2744623),(1204,1032515441575152628765896966170),(1205,3383643),(1206,2892123),(1208,3416379),(1209,2580767),(1210,1134987379708313724),(1211,19647258394225192422604814),(1212,16980418780),(1213,58337054090517623562469515),(1214,2031694),(1215,117658147283078),(1216,12885614656),(1217,14362869824),(1218,1116991675178483832),(1219,3547439),(1221,16912449623),(1222,9335079442422691348680),(1223,3416445),(1224,124806650757288),(1225,16644751456),(1226,14315123807345938333762),(1227,16980418748),(1228,16643448862),(1229,68915413320611904489603206),(1230,1139547611231617208),(1231,1035926881885814886),(1232,136355683762240),(1233,16644571200),(1234,2031712),(1235,1139547611231699122),(1236,133606502359210),(1237,1089950282312196177),(1238,29319698112943135964528654),(1239,3416411),(1240,133606166642866),(1241,1139547611231748312),(1242,2744607),(1243,24181431293125797785845777),(1245,1139543210634641553),(1246,121508719665298),(1248,1134992872366907451),(1249,8929061886975671803965),(1250,19647110820264355939139598),(1251,134156726722611),(1252,66196252509633430609363084),(1253,16309330130),(1254,23878056036510077672480790),(1255,9334975834338937225364),(1256,1035930179346415643),(1257,16711983288),(1258,132505715417264),(1259,3481969),(1260,1040449725516660871),(1261,15838306347),(1262,13557538989),(1263,1135039063399211180),(1264,11806208971939372072977),(1265,6494024117452704669832),(1266,7084382987553988771984),(1267,9187573055923462799534),(1268,65289669010057027776749704),(1270,19647258443769736931311642),(1271,9298280542513307254996),(1272,2028404384168011861222355525255174),(1273,9664061455),(1274,15167873163),(1275,1711498158918238268),(1276,15167774859),(1277,139104396001450),(1278,139104060407989),(1279,11585073225236054728730),(1280,139102985756733),(1281,139102986543292),(1282,29688894464015),(1283,1080959577744744497),(1284,102266662445195),(1285,1094495120404332698),(1286,7084252354570109820987),(1287,118211594215559),(1288,1026942225639637192),(1289,8412710711340798976150),(1290,111063225196653),(1291,1099011914909573335),(1292,1026942225236975816),(1293,76171514204269013838266580),(1295,75264635363109006095352008),(1296,136905573728361),(1297,139104060407869),(1298,119311374540934),(1299,29319845722916825407553568),(1300,3023201),(1301,1094495120471548054),(1302,139102919434394),(1303,1878069771875614780),(1304,1094498968963555482),(1305,1121530462063894697),(1306,136905573990569),(1307,118211594494102),(1308,783705503623798799),(1309,8154384215269987958920),(1310,1094495120471548039),(1311,120410617782426),(1312,27808651491856696322809878),(1314,73752592536779443454320793),(1315,1292566082363932698),(1316,37782510927659966457446429),(1317,1085497268072095913),(1318,62871485144761566481203340),(1319,1121528813870252208),(1320,123615100178952994481725446),(1321,12986944727638752886807),(1322,1292586425275514912),(1323,29319698112917294823981070),(1325,10551803340134145040406),(1326,68916704768357243251392650),(1327,12765709902292852490266),(1328,1562802403186245664),(1329,29319845736440270149648410),(1330,139103389311181),(1331,1589814654229102662),(1332,29319698112943136233275424),(1333,55616491349509745386070151),(1334,29319698112917294823981078),(1335,13577312604388730871887),(1336,13577312604388260962352),(1337,626472924476854018960980017339),(1338,1012654900665982928595003260938),(1339,1873550777474809888),(1340,626472924476876542457211945160),(1341,12765561280205473407007),(1342,1035946675981140168),(1343,1589788262728417302),(1344,1292568831210225696),(1345,118761685926023),(1346,1135039062661112010),(1347,120960977617101),(1348,98967590600734),(1349,990912328102273181),(1350,1121523315976634537),(1351,29319845686895725909377038),(1352,3579082724901046706193),(1353,7489814993672769626129),(1355,120410617634955),(1356,129757540466892),(1357,1121529913381937353),(1358,15839543371),(1359,8412710711340798935190),(1360,118761685827607),(1361,1139543212044271820),(1362,277331515718236839119298248765),(1363,122407096840658888262115334),(1364,76473745632148873740386504),(1365,136903694680181),(1366,34155991687204313848217632),(1367,131947905556534),(1368,9335169527061703000269),(1369,544757697290793403921059741836),(1370,136903225057464),(1371,129757540491469),(1372,1135039062660751530),(1374,70427898814747242860322966),(1375,11806353092076122865689),(1376,8929206035155875692742),(1377,1085494518957662409),(1378,1558361475721682970),(1379,1121523315976626377),(1380,1040450275608436886),(1381,15436029982),(1382,1094507216106086601),(1383,1139543211306008777),(1384,132506990485680),(1385,1085495067505336465),(1386,76171477315283916290687186),(1387,133606502359242),(1388,1139544311555875029),(1389,1044962121573015718),(1390,76171514204268461733347497),(1391,68915893012521213693763723),(1392,100957481194278136622710854),(1393,62871706699349633019265160),(1394,8892199941622528737425),(1395,1094495120404078731),(1396,1040450275608510665),(1397,37783211944482009621430304),(1398,1445708812874612768),(1400,73450582456301171074187318),(1401,851282595832750218),(1402,810742502202212376),(1403,127008761258150),(1404,1135043461982617789),(1405,1094504467327066330),(1406,1040450275608019079),(1407,29319845686869884500394006),(1408,1094495120403939467),(1409,8929215044004330766538),(1411,1139547611231748280),(1412,8929264583050610270409),(1413,76171514204269013838266569),(1414,1441253589946695712),(1415,1026942225773822109),(1416,1044962122310992040),(1417,1139544862318362829),(1418,1121523315238314134),(1420,1026941125792456904),(1422,1121521666105204940),(1423,139104597016749),(1424,1044962122311344342),(1425,1121521666105114777),(1426,623997044361412295409798979800),(1427,139102986518701),(1428,1121523865061171353),(1429,11806479192865622130720),(1430,14905509701243808317480),(1431,1094495670428213395),(1432,11806479192865622065184),(1433,9187564043226314375342),(1434,1139547609687875765),(1435,76171514204266814009647305),(1436,1135041812513849533),(1437,139102986281117),(1438,1139547611097399465),(1439,309514329630174497402702397472),(1440,34156139337730741036646417),(1441,981870484633411611),(1442,8412701696994047139994),(1443,86441553765684210439544854),(1444,86446239585456102966550542),(1445,995415378108162204),(1446,123616834470152191827386402),(1447,10551929453568162258958),(1448,9187564043226314031272),(1449,1121529913046376658),(1450,1121529913046393045),(1451,255032272593907155633241767950),(1452,1085495067505270953),(1453,103916332540050),(1454,1661881594719895584),(1455,34156139369260888915304480),(1456,1089990971155439762),(1457,1121523315305160857),(1458,29319808829438021958082586),(1459,1589832797848731696),(1460,34155991763778151360233489),(1461,1562782060006162458),(1462,1139544311153000629),(1463,72846340947973834312122568),(1464,1121523865061171369),(1465,76473745654662473696542925),(1466,1139544861982597307),(1467,76171514204269013099806900),(1469,225322920576877649162462814225),(1470,12765561280206010277917),(1471,972895730300936330),(1472,8966144560948835467414),(1473,309514329630138468605683433504),(1474,133606166577322),(1475,14020088505352482938909),(1476,11806208973589042167833),(1477,98967590600758),(1478,133605831155925),(1479,1094495120404390089),(1480,8966167083895043580058),(1481,133606166700245),(1482,1139544860908757171),(1483,120960977551507),(1484,29319845736440270149992480),(1485,3624149017),(1486,70427603630808318149271692),(1487,869298643206905910),(1488,139102986313901),(1489,279803768724178316658479456278),(1490,15168282794),(1491,1121529913046163637),(1492,869296444452053046),(1493,10551947455322220896270),(1494,702614870398582801),(1495,1414234190802927642),(1496,9335079442422691332250),(1497,114912589840528),(1498,12322780866295170981919),(1499,73148055835491134084399250),(1500,98416425255046),(1502,1094498968359354514),(1503,1035946125889290374),(1504,1094498968963571890),(1505,1094498968963571893),(1506,16616688737389691836617105506075492358),(1507,8966135553749580988562),(1508,1040455772025503878),(1509,8523422700980582056135),(1510,9335151499467107565724),(1511,7969961829223145488518),(1512,128107534688406),(1513,127008760782983),(1514,1121528813870399654),(1515,15436611648),(1516,1884238),(1517,1884256),(1518,52780920479773),(1519,13577312602188029632529),(1520,16108011632),(1521,62871706577752443885592712),(1523,1884374),(1524,1914091971288039472),(1525,12987070831177165439005),(1526,160949132097932079029763121166),(1528,14631485530),(1529,133606166544550),(1530,133606233923750),(1531,995415378779332754),(1532,139103388950701),(1534,1139547611231781052),(1535,139104396050608),(1536,435806883542358030672054009992),(1537,11806425149670160719904),(1538,11806208974138932191257),(1539,1121523315305357481),(1540,1121498024188764299),(1541,990912328102027403),(1542,120960977182859),(1543,12987016787981905813536),(1544,963141229284086599958348816394),(1545,5111707026057354508643886771110033),(1546,65289410570967669760229521),(1547,65289410719586457463455889),(1548,19647110815760756311769105),(1549,16242098231),(1550,16711983320),(1551,972895731106341011),(1552,86441553675605619815735313),(1554,117653516066849),(1555,124259512172683),(1556,8966135553199758000274),(1559,106390084321065885076029457),(1560,2069018727022511956627962493747206),(1561,8560329705971848167591),(1562,15200626076827052007456),(1565,1121529912375124149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154617082e7083d 0x16e22c5c2c114e1 0x28a46074591886e 0x2d9c60745978b16) (w 0xce415345c588e6 0x24b22e9c6ed1236 0x1e0231ecc0f12c2 0x1872322c7750c7e)) (q (w 0x1f4430ec63f0c76 0x231431a88448c93 0x23ec31a88548ca3 0x19c629285588ca7) (w 0x11f233fc6b91755 0x1b7c1a7447d830a 0x25c41c18230869f 0x1a3631f88668d13))) (q (q (w 0x1aa63d886350f8d 0x197a00ec6910039 0x93434046918b2a 0x110c552424d8cfa) (w 0x6ea221c6650cd2 0xe1c3b846ab8106 0x1b3629a87c48d87 0x1b46004800b032d)) (q (w 0x6da36ac1851075 0x3a406f46db810a 0x43c0af40df88be 0x1bee295847c8dbf) (w 0x1c5e19883331399 0xf0c2e9c5d31389 0x4ba38fc7170e3b 0x14ac323412f8d42)))) (q (q (q (w 0x7fc0fe82a88d43 0x25c4376805c8e5b 0x2ff202ec6b1120a 0x33a3a6c5d10752) (w 0x37c0dd477b80fa 0x1e0e31888cc81bf 0x143a3dccc0f109d 0x196a17ec51105fa)) (q (w 0x1ffe1aa87cf8c2e 0x22da414c961181d 0x4c380485d9316 0x1faa380c011001a) (w 0x4c37f48a79596 0x1eda455c011001a 0xa640db47b783d2 0x18fc43d4299875a))) (q (q (w 0x22ce30b8658915f 0x220445bc63110f5 0x24c60ea87b49243 0x13ca49ec5d50fdd) (w 0x254e12e89418516 0x44009863b0df9 0x1f424adcb8b001a 0x25be3f489618c76)) (q (w 0x262631d86371099 0x1f864c487e110a1 0x26124c5c171038d 0xd5c5d489b98c6a) (w 0x1b745d549bf86a2 0x77c3b649eb8a5a 0xe7c4c24a1d83aa 0x8e43bc4a298746))))) (q (q (q (q (w 0x296620f8c289487 0x1dba1b8c3710fd9 0x296a50eca1d175a 0x1b9c2f84a7183aa) (w 0x2a561338bae8dcf 0x21b24dfc35b137d 0x2e2a552c83b0c6a 0x19044004abb8c76)) (q (w 0x7460e887bc9003 0x2bbe2c482290b09 0x21f2582c4370429 0x1e5a58bc7a503de) (w 0x1e3258dc1e103b6 0x23ca5b3c1e103de 0x1e8a5bcc84f0c6a 0x29625d5c7930c7e))) (q (q (w 0x201252cc0131322 0x2eb60098011001a 0x2ebe0ed81d50f15 0x2ebc3c681e50f59) (w 0x22ae46e88aa975f 0x2376462818510d9 0x1db245ec8bd1759 0x79e0f3878b03da)) (q (w 0x7b60ef81ed0f19 0x7b43b781db0ed5 0x228c318889c83db 0x7dc16e83ce8edb) (w 0xe841ce88bc8f17 0x269e20f89a6975b 0x2e8a5ddc5c90f91 0x18c446c4be58a56)))) (q (q (q (w 0x1e2e1d0878a97df 0x2fee433863110d9 0x141a611c4530a8d 0xe8456f4c2987be) (w 0x228423a878495bf 0x27c239842e9857 0x30b635c84ce885f 0x266a61bc2790b79)) (q (w 0x2c7a4cdc011001a 0x17d41b34b1f8746 0xec26a8a249873 0x2896239879889ab) (w 0x30f60fa8adf079d 0x5ce3d9817310bd 0x119a61fc0ab01a5 0x261c3b482a70aee))) (q (q (w 0x2da22bbc7530e96 0x1efc3804b698586 0xe3c0fa83ce8e03 0x1e9427388b08f7f) (w 0x22fc31888c49883 0x208e15088229887 0x2b722b5c56b1721 0xf7459b4add843a)) (q (w 0x1fde2b187f6966f 0x30622e3c5650b8d 0x75400f4b9183ba 0x4961078124803f) (w 0xbe214ec2230539 0x1dcc20242f98446 0x106e20d8b36880b 0xbe2058c7730161)))))) (q (q (q (q (q (w 0x7a452442f985c2 0x27ae0ea89ea9493 0x121259bc47508c9 0xdc5db448587b6) (w 0xa442794bb78c4a 0x2d960bd8b648523 0x1f7a60cc39d0799 0x74650e877f03a2)) (q (w 0x2a8250ec1cf0f79 0x125c28f4aa187ce 0xd9c4e38b7c988b 0x23a25bec6e112d6) (w 0x125c28d48e98c62 0x31261c282f4988f 0x1532574cae907c9 0x107c3024c4b8eb6))) (q (q (w 0x2c7c33b89910ada 0x313e1338364989b 0x1f02628c52d1189 0x2c02629c7e514b6) (w 0x81449d4b01831a 0x2c6c5b387d49277 0x2b2e0f08aca98ab 0x255e295895701b5)) (q (w 0x179262bc47310e1 0x2b2c45b4b5d96ba 0x4240f9815e916f 0x24c649887d49597) (w 0x309a62cc09f113d 0x12443034c2784ee 0x31760f981b498b7 0x24c40f481e10f59)))) (q (q (q (w 0x24c60f086ea8f5b 0x317e43881e10fb1 0x1f92630c5410a3d 0x1fea631c87b03c2) (w 0xc740de47fb9262 0x25ac5628bbe863b 0x303c57f872f0232 0x7843f5493188e6)) (q (w 0x31960f980d2977f 0x1842323c3830c8d 0x81410c820713f6 0xa345dd4c678412) (w 0xc7c5ca4bbb93f6 0x21ec32388ee863f 0xeaa323cbfb0c62 0x3dc3054b958642))) (q (q (w 0x12dc53e4bfb81ea 0x7c40f7876a98d3 0x31ae3ad85468ed7 0x1f8e3f181e110f1) (w 0x316a43cc00b176d 0x135c29146198c32 0x316e21b851a976f 0x6024ecc11913b1)) (q (w 0x5e433e41238246 0x85c49d417582ea 0x80c10a87788303 0x60610481808407) (w 0x33c06a82950115 0x1de65e587488117 0x89410f835f13a5 0x274e2ca8b209277))))) (q (q (q (q (w 0x1654311835f0cbd 0x13625e5c837151a 0x3b408a4c6d8826 0x213c3e6883a822b) (w 0xd1c41e4c6f90aa 0x21ec5ab883c868f 0x137a5abc7d5102e 0x143a638c0370066)) (q (w 0x243c3918c73830a 0x308e2428c2298eb 0x7b43cf88650fbd 0x219662f889883db) (w 0x1f763ee81e110e9 0x317e5d581ef17ad 0x2422222c445054d 0x1d3a484cc05023e))) (q (q (w 0x202c4b4474f8ad2 0xf641ed854698ef 0x31ee30b883698f3 0x1dac3cf81eb0efd) (w 0x1dae3ee88b883d7 0x2bec2af845918d5 0xad437387308fbb 0x1dbc23a8b830ab2)) (q (w 0x1b9e1c187df0fb2 0x12f4347880b0c0d 0x19ac2a387670966 0x1d9e29285bf08b2) (w 0x1bb437786e118ed 0x1d9c2f882b51662 0x149461186e7030a 0x24141dd46e18706)))) (q (q (q (w 0xb6c59880af0dda 0x12cc53e46e7856a 0x17c4229876f8a8e 0x1db663c876d0dce) (w 0x226444d88850421 0x8462ee82b50dce 0x1b9e1b3894d1655 0x181c32d82f3067a)) (q (w 0x114c2a384b3097a 0x1db432182110be2 0x1b8432481850ece 0x8461c187dd0bee) (w 0x84432481e117b5 0x1b7441042118fba 0x26bc63946e188ea 0xeec53e86b1090e))) (q (q (w 0x1f745eb4767815e 0x18fc42242118422 0x1f663ee876d917e 0x114c3ac42118422) (w 0x31ca3b7c76f0eb3 0x1f3a405c18516d6 0x13a616f84e90b66 0x1dba2d9c7dd114d)) (q (w 0x84463c85b309d2 0x1f7447644e98fba 0x113414287588b67 0x1f3e3ee8bda8edf) (w 0x1d9a44dc3b3015d 0x24aa3b3c5250766 0xd6c2a3865b08b2 0x29f45d584b31432))))))) (q (q (q (q (q (q (w 0x1f3c5ec876703b6 0x31e427485b3183a 0x1d62108c7dd0422 0x8443ec44e985d2) (w 0x1d9e3ee823a8423 0x272c57442118422 0x24ae3988c0e8fb3 0x1e024a6c49b0609)) (q (w 0x272e0e681f70dc2 0x2a12574c0f11295 0x151c2268a7d0bfe 0x8443ee8c79097a) (w 0x287e60e8a1e96d7 0x31e43ee85b316d6 0x99c2dc42118422 0x8c64b8823096d7))) (q (q (w 0x47c5d14b838d62 0xd4c4a64c2383b6 0x253632d86030c0a 0x272c370863f0ee9) (w 0x7dc0e6818517b6 0x1a240f08a769397 0x1a2644088d30fd6 0x191a53bc27b0b71)) (q (w 0x1a243c188b706c6 0x84462184e30a4a 0xcbc07146478fba 0x9241438b6b06ca) (w 0x1a3c4c78b2b0cd6 0x1ce439885670dee 0xe0c2ab8a2715d6 0x764484884681c7)))) (q (q (q (w 0x1f7c3cf8383030a 0x159e27e88b910ee 0x138c226845901c5 0x159c62a8bd70a4a) (w 0x17dc3ee864709fa 0x38e10884b70a8e 0x23022b3c6950e79 0x23aa323c89708e6)) (q (w 0x2bc133861d13e6 0x7b42dc82b50112 0x114c27480b10766 0x1dd2274c44d08b2) (w 0x46408f84e1149a 0x24c404884870c4a 0x11cc0ed870b14c6 0x2f845d581851396))) (q (q (w 0x116c22984e90c92 0x149427184fd17b2 0x1f7447687cf0eda 0x84425b854b0a8e) (w 0xeec3ef40e381c6 0x298453d42119172 0x38c3b344e983c2 0x18761f9893281c7)) (q (w 0x1eb443b8bdd0f79 0x2ef4078860a8d13 0xb6c19d469589ba 0x1e0e47488f28ecf) (w 0x1f3e084813102c1 0x121c26f811918e9 0xf9401e87d907e2 0x157c2b6845915b2))))) (q (q (q (q (w 0xf6071852515f6 0x157c22c8ad90a91 0xf645a547d995f6 0x38c3ec88ec916f) (w 0xf601e865091d3 0x23b2475cbef11c5 0x26943d6803d807a 0x1f8e3f1871a8f5b)) (q (w 0xd8420f804d09c9 0x103462a891704ae 0x161c2e8866d0c0a 0x73457d855f07e2) (w 0x784453425787ba 0x1eb43f182571242 0xf6071803d134a 0x286419089dd0755))) (q (q (w 0x184c1b188b7179a 0x95e259899d183a 0x21dc46789291559 0x46463a864886c3) (w 0x1d344c8466d8eda 0x2f6c62a835506e6 0x95c38d8bd10cda 0x14941fc828f090e)) (q (w 0x195c51a8c1d133a 0xf6071803d0c26 0x95e496868b0871 0x2f2221cc96b1869) (w 0xfc457b84df0072 0x15bc626466d8abe 0x23b23a6c225043e 0xe943a683e50cda)))) (q (q (q (w 0xecc47485450a86 0x26423a6c0e3007a 0x28d44a68353163e 0xf43a68613133a) (w 0x21c201ec0e306c6 0x239c476474d8f6e 0x23aa3d6c4b70a0e 0x1eb4360856d15f6)) (q (w 0x38c4748545007a 0x1d342398b168f5b 0x143a3a6c5570aa6 0x1a3c2fa8c39138e) (w 0x17d6397896b0e72 0xad42a484530161 0x138c3dd81e5144e 0x2f341bd88b90a4a))) (q (q (w 0x1e740718613096e 0x21d401e87ad09fa 0x181c18386e48f6f 0xf34133831b06d2) (w 0x253c2d185b913ba 0xc1e0bd837b0c26 0x11c41f4858d0821 0xefc5a6813d0e06)) (q (w 0x41418388cf0782 0x1bb4353819f0206 0x21dc0bd81e316fa 0x22643cf87bd119a) (w 0x138c464888b100e 0x4161bd84fd0c26 0x181c243880b01fd 0x27744c882670636)))))) (q (q (q (q (q (w 0x253c2d185b50b72 0x1d3207fc37b0c26 0x138c08280ff0bea 0x3fe1bd84fd0c26) (w 0x26bc61c89c718e5 0x73c10886b112e2 0x1ef444c80af0fbe 0x416309879f0766)) (q (w 0x4145d785f50aad 0x13f430984e301fe 0xd0c42240ff86f6 0x1d3439c86f7157e) (w 0xdec27188750f6e 0x3fc45c84fd0f3a 0x10ec2298459089a 0x184c25b8bcd0a92))) (q (q (w 0x1eb429280e30fb2 0x5d40cf4105807a 0x1a74570810307da 0x23f43a187450e1a) (w 0x162453785c5050e 0x2c1c356876913ae 0xd6439c872f0e66 0x22f42398c0f0482)) (q (w 0xf1c58f839f1182 0x1eec45f81e5020a 0x200c44b88b90f3a 0xdec07f88891176) (w 0x10ec2298459089a 0x14943ec8549179a 0x38c30984b70cc6 0x3fe01e87ad09fa)))) (q (q (q (w 0x3fc2a2874f0e35 0x38c01e87ad09f2 0x1e941a1884e807b 0x3fe60f88c681c7) (w 0x215c43081e10fa5 0x4160c382088207 0x4f643b84a506c1 0x161a0bac233095d)) (q (w 0x24e20cfc3f7046e 0x21043cc81ef15da 0x73e44c8871113e 0x2fb2082c18b0209) (w 0x1f7c3cf82c1013e 0x21dc42388cf094a 0x7be08f84ce83c7 0x84642787e70f4a))) (q (q (w 0xc3c14483310041 0x18f42cb8c030ac6 0x860fe82c10b8a 0x1f7c3cf81d903c5) (w 0x257c60741e390ee 0xcc61ab87be860f 0xfa622c844d04e9 0x151a1f6c4b318d1)) (q (w 0x20ea1f0c3e107c6 0xf4208c8670c7e 0x27c32444718fba 0xf0c376891b054a) (w 0xc8c5ec8c13039a 0xa92252cbd7067a 0x1ce43248987013e 0x2f645ed8b670aae))))) (q (q (q (q (w 0x129432d84e309fa 0xbac279861717ae 0x168c133836f06ee 0x17b424685b9056a) (w 0x114c1f085250eb2 0xfa4057844d08b2 0x17fc50f42eb8a8e 0x27c465437794fa)) (q (w 0x2f8432485570582 0x138c27e81e318aa 0x99c5eb8bd906ee 0x2bc29285b50b72) (w 0x11642d9854b05d6 0x151c23883e9089a 0x78e63c87dd07da 0x78e0f183b108e1))) (q (q (w 0x242a175c8e70cd9 0x11cc5d18c0f0232 0xf8601e8aa486ef 0x1a32238c3531899) (w 0xf441d83e107f2 0xb344e2403d83c6 0x1f640f143e1812a 0x23b2257c8ed094b)) (q (w 0x265c38d83b505d6 0x78c257803d0736 0x12be5df88d285d7 0xc3209fc13f108d) (w 0x26444d3430d84b2 0x21dc0f5813c8a8f 0x289c2e2887c827b 0x73c411813d03ce)))) (q (q (q (w 0x7ac4bb413d89c6 0x211c43b88cd045e 0x168c2f641cf9046 0x16245ce813c83cf) (w 0x1ed433f87d4827b 0x1d34513873910ea 0x35c41189f3039e 0xc3409e8b0704be)) (q (w 0x13f434481fb03ce 0x116c4c88a3509c6 0x19cc1ca839908a6 0xfb45e6854906f6) (w 0x14941da80af116e 0xdcc2528613007a 0x11c209ec1e305d6 0x116458e899d146a))) (q (q (w 0x4f41c88b75132e 0x78c1758613007a 0x73e0c581b4827b 0x12b412b81c30fcd) (w 0x208c4f98b5706c2 0x2f445ce8119081a 0xde40b581a30352 0xbfc1aa82ed015e)) (q (w 0x17442d88991076a 0x28cc2df852506e6 0x179c2c48335067a 0x2c7432b85a10b36) (w 0x265c38d86130a8a 0xcd451984710736 0xe6c53989970e36 0x184c09e85450a86)))))))) (q (q (q (q (q (q (q (w 0xf60f1803d05d6 0x4f631a863b11ed 0x21440d1c62f10a5 0x168c5b841a9827a) (w 0x78e1a9869e8387 0x168c1ac8b770385 0x29e20e1c3c7043a 0x48c3e841e792f2)) (q (w 0xb7c14e41239036 0x8be2e6831083d7 0x95e3e0838510cd 0x72214ec0950391) (w 0x308c44d42eb8126 0x23444b787a71142 0x247c4a442ff83f2 0xc460198878861b))) (q (q (w 0xd8616085d31259 0xd821bcc1e111a1 0xd8604f82c10e2e 0x179419c8c2d0ea5) (w 0x26ac16183ed8dae 0x11c6450809f0f0a 0xfb2252c47311a1 0x14d41bb43ed813e)) (q (w 0xe8c46887c511f2 0xf3c194895b0f16 0x7e425283ed056a 0x2284470809f08e2) (w 0x2ca42c4865b180e 0x13f41ad869111e2 0xdde09e87e11836 0xa940e5826900c5)))) (q (q (q (w 0x1d4c18589870d72 0x256c19c822b045a 0xad416e86d70bca 0x205444888df11c2) (w 0x1f12031c8a1013e 0x256c3c588d103aa 0x21ac03183cf0652 0x162432d88e10762)) (q (w 0xddc0e684a51652 0x1a444788c0712de 0x4f427e87e106b6 0x2342115cc1b1142) (w 0xddc115878503be 0x3042115c89b12de 0x724340816f02da 0x5b6199833f038a))) (q (q (w 0x296c19b833313d9 0x1f144e1817100ba 0x1ae414e416f90d6 0x2f7c55687530666) (w 0x7cc3c289ab059a 0x16241da896f02de 0x1f84348865f11e2 0x4f460d84fd1142)) (q (w 0x8b60e6822b10fe 0x273c37b8b2b11f1 0x123c23383e50e32 0x137c26e83e707e2) (w 0x1f8447089351186 0x4f460d84fd1142 0x21aa134c22b10fe 0x5ac1348339876a))))) (q (q (q (q (w 0x9a645080951042 0x100421f84a90485 0x119c232891d0ab2 0x1ad448287150e5e) (w 0x30ac4b7809504d2 0x237c0f988d10f0a 0x228432086351122 0x734115887f0272)) (q (w 0xcfe1da816e84d3 0xdde3f4822b10fe 0x5340aa895b04d2 0x2384116833d06aa) (w 0x13f43f08b63039a 0x1c720a6c13d1836 0x256c2e68201056a 0x20dc3488325067a))) (q (q (w 0x25bc04f836111e2 0x23845b1814d106a 0x306c27e88a10fc2 0x734115887f027a) (w 0x5565508466829b 0xd0429a86dd02d9 0x1cbc342801c82db 0x24141c486970e2a)) (q (w 0xb3414e89550d6a 0xc94315401d812a 0xce2116c8370d22 0x9a639c86f71656) (w 0x1bf41f284331815 0x1f144618499091e 0x156429285350a56 0xfc4470833d04d2)))) (q (q (q (w 0x23c41b080af08e6 0x1f8460d84fd045a 0x25bc115887f027a 0x18ac32d86631142) (w 0x198c26e84df15fa 0x4f43f08c1b09fa 0x58c195865a84d3 0x306c27e826906aa)) (q (w 0x23c2134c14d027a 0x4f440983bf1052 0x20c21d1c8a10fc2 0x14ac3e288c300fe) (w 0x73a2a1c5250a6a 0xe0c3e2886b00fe 0x150c1d1837b0716 0xd541ae814912b6))) (q (q (w 0x21fc09e88e1067a 0x4c437e814d0456 0x73e60d82690266 0x722a1c3830671) (w 0x1f41d187850682 0x237c0dc81b50a4a 0x4640a68139102a 0x23c41b080af0a86)) (q (w 0x22844b787e10d22 0x4cc09886fd039e 0x13f4115887f04d2 0x6da00ec13d1836) (w 0x144587854980fa 0x74194865d0b36 0xed443580911186 0x4c437e811911c2)))))) (q (q (q (q (q (w 0x2bc23982690266 0x1f8434888f106c2 0x22844b7822b10fe 0x1394087830b043a) (w 0x306c27e81cf029a 0x14ac461401d827a 0x740b5818d15fe 0x4c437e811912de)) (q (w 0x23c423982690266 0x306c27e81cf0d22 0x76450813d0fc2 0x1ccc2e182c7101d) (w 0x14d41d18c0f02da 0x11cc40a889111be 0x2aac334416d9142 0x150c6078731131e))) (q (q (w 0x1a444788361015e 0x73c450896f0fc2 0x306c27e822b10fe 0xb544ad43a3827a) (w 0x6dc0a380cd05a2 0x25522a5c07d0142 0x152c3c28095059a 0x149429588c3031a)) (q (w 0x5b43e2801d0746 0x23c41b080af0a86 0x4cc37e81cf0d22 0x238413481190262) (w 0x306c27e88a10fc2 0x534115887f027a 0x8e200ec8d112de 0x2c2430e8541067e)))) (q (q (q (w 0x23e45b1822b10fe 0x166c2c284fd003a 0x1f841f8896f027a 0x5361ec8c1b11c2) (w 0x23e40a6871b06ed 0x23a0b6c8e1003a 0x27c47889eb0b92 0x5b441a896f06c2)) (q (w 0x249c38d88c30f8a 0x22843f088e1029a 0x23e4468822b10fe 0x5ba047c13d003a) (w 0xca44ad83a90732 0x21fc470867b0cea 0x1f845b1808f0456 0x4f427e801d11f2))) (q (q (w 0x14044ad85d11836 0x1f8400e88f916c6 0x238409e8c1b09fa 0xde44b7401d8fd2) (w 0x76115887f003a 0x187c27786c311f1 0xf942ac891d106e 0x301422a846b163a)) (q (w 0x1cbc19d82010be6 0x165415a82bb0dda 0x23c44e28785120a 0xd8404f8b91099e) (w 0x205444888df11c2 0x22843f08c1b027a 0x1e9c0ec8343023e 0x231a047c8d1003a))))) (q (q (q (q (w 0xeb405f80bb01d2 0x8cc1da82b302de 0x12d41af85cd0b62 0x12f45e5861f0c46) (w 0x2c741f288370d22 0xb6c10085f308aa 0x4f447085950ece 0x1e9c0ec83b91836)) (q (w 0x25bc04780af003a 0x6f43e240bb8fc2 0x50c1bd80fd0336 0x1ce437b86a5180a) (w 0x29b42ad845702d6 0x23842718b1d1202 0xd0c08f8c1b027a 0x2fe00e87a703b2))) (q (q (w 0x1a0c02081010281 0x13bc3818693169a 0x247404c809d09d6 0x2414351895f1292) (w 0x47c37686f10dea 0xb2c23981d90686 0x13ac277870281fb 0xc5406e89f0829b)) (q (w 0x25240a18099013a 0x156c39c86b90d4a 0xce20b6c11f14da 0x66e5a6816f86fa) (w 0x3f4602816d029a 0x224446f82c70596 0x1e9c0ec8343102a 0x11cc04780af003a)))) (q (q (q (w 0x6f621d88a111a2 0x1a0c331817f0a6d 0x13bc0a68a1b14a2 0x303c48e84e309d6) (w 0x1624482895f038a 0x26404e86ed0dea 0x6f44e283c3155a 0x237c47083df0876)) (q (w 0x47c09e88151122 0x743d381d90686 0x6f645088d108e6 0xd7c36382411659) (w 0xc9422384eb09de 0x195c2f18c0f123a 0x16244eb895f0cbe 0xf0c55686f30dea))) (q (q (w 0x73e23981d90772 0x3f40a6819b1809 0x73c04780af102a 0x306c47081bd163a) (w 0x743d3834311a2 0x18fc09e86351142 0x29ba07ec8df1122 0x1da44eb80230882)) (q (w 0x66e239872f0e66 0x10fc22387110045 0x1d042c9819b181e 0x3012011c4730e12) (w 0x2d3404780af02de 0x19040ec82cb0046 0x238458e81cf102a 0xd0c46888f11836))))))) (q (q (q (q (q (q (w 0x18d4450801d0f4e 0x237c448863f027a 0x10406e814082df 0x71404c809d0d06) (w 0x1bc448286a31292 0x8c349816f0dda 0x190440a84ef01fa 0x73c16581d9023e)) (q (w 0x306c47081bd163a 0x743d3834311a2 0x18fc09e86351142 0x8e47888df1122) (w 0x5b439c86f71809 0xb1c16580230ab6 0x11cc0de8b1d039e 0x238405680bb11e2))) (q (q (w 0x18fc40a889111be 0x228431a8c1b027a 0x743d381d90686 0xd7a011c96f11a2) (w 0x1a440ba8041864a 0x119c05f83e7106e 0xad42ca87150be6 0xa744e288f10d6a)) (q (w 0x1e14615809507c2 0x234404780af0046 0x4f41dc834303b2 0x25bc08f88a10fc2) (w 0x146a011c01d0f4e 0x14ac27188c3045a 0x15642ad84290a4a 0x4f44508475166e)))) (q (q (q (w 0x1cbc46888f90fc2 0x72435a89050e2a 0x47c450809503ae 0x256a047c01d0f4e) (w 0xf9458e81e30b9a 0x2b4c19d820108f6 0x70c047878505d2 0x4f44708595078e)) (q (w 0x11fc047c7e11836 0x2ee4b7802310fe 0x2fe43f809f1135 0xf5c38787070001) (w 0x14c429584ef0d7e 0x119c2328c0f0ab6 0x1ad448287150e5e 0xbfa000c1db0392))) (q (q (w 0x207ec1f70d9a 0x2ec21d88d1017e 0x224446f846b0836 0x47c45086410c7e) (w 0x23c478801d0f4e 0x8c43f813d12de 0x2e74585400191f2 0xecc43f402b8056)) (q (w 0x234429a8c228177 0xf3a0a0c0830f8a 0xd4c0f1865b1672 0x2384015814112b6) (w 0x23c400e87a71142 0x1f8409e8c07011e 0x76c430402b91f2 0x16241f680630762))))) (q (q (q (q (w 0xb744ad83530cbe 0x1e9c470802b056a 0x1f8409e8c07003a 0x228404788f1094a) (w 0xac05d80ae8057 0x2342015c87f0f0a 0x23e4000802b01fa 0x8c43f808f11e2)) (q (w 0x29ba000c78512de 0xaf415c859311fa 0xfbc014889b139a 0xf5c39f87470e0e) (w 0x10fc27584ef0d8e 0x119c2328c0f0ab6 0x24144eb87150e5e 0x23444a481db0d6a))) (q (q (w 0x433184a5017e 0x18d431f889111be 0x1e9c08f88a10c82 0x21fc04788f1003a) (w 0x226a000c96f0046 0x156c39c86b9099e 0x138c46881db08e6 0x1e9c08f88a10002)) (q (w 0x21fc04788f1003a 0x2ea000c96f0046 0x2bbc4e640298046 0xa441a82c308e2) (w 0x1ad438a846707ce 0x25423b81d70392 0x23c4788001015a 0x22843f0802310fe)))) (q (q (q (w 0x743d3896f023e 0x764b384668003 0x119a011c1550391 0x14a42ac4029813e) (w 0x4428402b88da 0x23e08d868280c7 0x93205dc1a10391 0x9145e2401b8036)) (q (w 0xa94070805f004a 0x261c0e481c7054e 0x1a0a05fc30f0d72 0xa94070802500be) (w 0x246c26781c7054e 0x293a012c09f120a 0x80207ec7ef052e 0x93c3fb413d8b9a))) (q (q (w 0xf0c05f83c08283 0x3740e240bf8dee 0x5a206ec11b0286 0x35a0b6c1b71202) (w 0x6fa0b7c1611202 0x11542dc419b818e 0x6dc0ac80d68343 0x6f610e85ac82b3)) (q (w 0x300a0e1c4731359 0x145454241cf8716 0x78e161890283af 0x144a115c3210cf1) (w 0xaac10042458e46 0xd1a126c5610b72 0xa3c32b424f869a 0x21da155c83704d3)))))) (q (q (q (q (q (w 0x22d215ccc5503b2 0x9940b481670072 0xb9c1ae804b12a2 0x249c33c42bd8b46) (w 0xce62e4862885ff 0xcfe2da844b1531 0x27ec3b7828d0cf5 0x76448443478bae)) (q (w 0xde61608aac86ef 0xe8e3b084130afd 0x309443983b100a9 0xfb6295855687c3) (w 0x17ca20dcb23127d 0x4240db44418b32 0x11c64738726888f 0x156a252c5790cad))) (q (q (w 0x13fc271879b061a 0x11ac16488a90f5e 0xad415f8a4f0efa 0x22c438f88ad07c2) (w 0x2bc44a809f06c2 0xec41da87db10e6 0x24fc5f383e100aa 0x1c7a186c8431836)) (q (w 0xd4c4594515813e 0x150e5908a8c8a6f 0x10632b80410cbd 0x26722a5c035047d) (w 0x14ac60745879646 0x11e623c85588b1b 0x127a288c52d0a21 0x127e259851701ee)))) (q (q (q (w 0x27c2288c17b0a21 0x92c00c8283062a 0x5141e180dd0286 0x74c3ab40198392) (w 0xe541cc88aa81bb 0x6600c83be828b 0x74e460818510d1 0xa8a125cb1b10ed)) (q (w 0xdf45a642838582 0xc562188b448547 0x19ea28bc68b0b15 0x112c571427384e6) (w 0x165e07786c48b17 0x305228bc5171805 0x9744a745b383e6 0x2fc39c417d82fa))) (q (q (w 0x167e2cf84268b8b 0x57c0b184231421 0x32e065819a8847 0x35a0cdc1dd05d5) (w 0x243441042eb83f2 0x240405845d3859a 0x23340ed87a28163 0xae43ef45e78fca)) (q (w 0x18a15ccc550f3e 0x112c0d045f58c72 0x12d625a84a28343 0x2ed22ffc4350b71) (w 0x152231ec4cf136a 0x734344840d0316 0x12b449488ce8cbb 0x734066840c895b))))) (q (q (q (q (w 0x19ce2af8bfa8cdb 0x1ae41da819b015d 0x17120cdcc2f0e72 0x2bc51c8559057e) (w 0x213c07e83b508d6 0x1fc441f80ad0336 0xd7a056c52b1092 0x18543d7873509fe)) (q (w 0x66e10d822105f2 0xed40578ba31081 0x2b43ba819b109e 0x18cc42987d10bea) (w 0x14ac4c084c517ce 0x2fa056c641108e 0xc4c34080af0576 0x1bdc4c7867d076a))) (q (q (w 0x1ce439880610382 0x13345298b9914c6 0x2b409384cb0256 0x9f44c088470a56) (w 0x21243f8883f0fa2 0x11dc23340ad8c82 0x4ae2038140824f 0x13145f3855f0be9)) (q (w 0x16742388a8c8337 0x14240cd8ba714b2 0x2f9c31988530bea 0x2b4320884b098a) (w 0x1412056c6411076 0x1cd434884b913aa 0xffc20185de8337 0x9f607a82048383)))) (q (q (q (w 0x2bda1ffc5a30809 0x187c17f4237846e 0x123c5d842ff87b6 0x15b4148440587b6) (w 0x101e63086888523 0x11c61718357079d 0x180a000c63b0001 0x7e423844cb8c26)) (q (w 0x133629e8ab088e3 0x187217fc3e305fd 0x1dcc05844ff87b2 0xf8e1f184048163) (w 0x1b82202c9970c51 0x7fc364450583be 0xaf60f982bc8adb 0x13fa010c0210505))) (q (q (w 0x13f451e43dd87ba 0xd5c1a8800c89ff 0xe641ca89908b8b 0xe662ec85f0872b) (w 0x181a1cfc39f16d9 0x28743cf45d995d2 0xc7c20f45f5975e 0x143c39181c6863f)) (q (w 0xe0c5c18936883f 0x176e2ed8a988c3b 0xcfc2f889530bd9 0x6fa314cba50b96) (w 0x64e0cb819300ca 0x14214cc2990371 0x5960b2816303f2 0x2d220fcc4390a1d))))))))) (q (q (q (q (q (q (q (q (w 0x9ea21ccb43148e 0x27d40cb450f9412 0x126c181860a8ceb 0x19fe03581968cf3) (w 0x1a2e0e681bb0d11 0x23ca257c4af1101 0xd16427887d068a 0x18b2346c6291545)) (q (w 0xa6c491462d8972 0x47c048469380b6 0x13a629684e88d2f 0x23b234ec1311595) (w 0x1b043e7469f92a2 0x1ab662c87e68d4f 0x19142088c21015d 0x1afe39a82e905b2))) (q (q (w 0x21ba07dc13101f5 0x1b0e4e087b30716 0x16f20c9c1930371 0x2c72148c5b50522) (w 0x1c458185b90b9e 0x10dc28d85210962 0x19ec57985b88a43 0x14f429084310b9e)) (q (w 0x16f65918b288a43 0x12de25b890116dd 0x21f20ebc1d70c05 0x11cc43446c598ae) (w 0x157c54682908d8f 0x1b3630b803e8d93 0x2ee407782090c15 0x2a0c21b84dd0a3e)))) (q (q (q (w 0xa4236bcc47092e 0x11bc3b842918d9a 0x1a02370c5570ab6 0x9243358313050e) (w 0x23b2143c3c1077e 0x1b5c340c431163a 0x28f2372c8d9188e 0x3c410388ed163a)) (q (w 0x282c5c08a3f086e 0x181c179836702d6 0x1b9429286690c1a 0x263c4b888d9092e) (w 0x17c13f856c8dcb 0x1f7a02fc36706ca 0x114416427f975e 0x165425b8b248de3))) (q (q (w 0x59c1918160896f 0x1bf612c80128647 0x28d20b9cb4302e5 0xf9c01447098c26) (w 0x1c3e037845e8e1b 0x21122e9c1dd0ba5 0x1c242a346d58daa 0x8ae192822a8e23)) (q (w 0x9ca38eca0b0079 0x115452742738ba2 0xc842a3471f8402 0x16c4ce8709183a) (w 0x124427b84dc8e47 0x239c5bf8af68e83 0x2f3a3a1c55f07e2 0x1d16248875d171a))))) (q (q (q (q (w 0x1892314c72b0c51 0x1a4c3914747892e 0x172455b8aa28e47 0x8041288b508e9b) (w 0x161c210425197aa 0x9644cf44218c26 0x109613184248b0f 0x1d3e5c988e707c9)) (q (w 0x12045d984530a35 0x144a3abcb8f092e 0x24c05f4759830a 0x784467475d857e) (w 0x13041f247618fce 0x6ea260cab50cb6 0xa7e043829f08b2 0x2ef23b7c2c116b9))) (q (q (w 0xa9a3b8cbc909ae 0x91e16185e5048e 0x2c743d78a9b07c9 0x2fd23b9c7730e3e) (w 0x1df62ca89e7055a 0x1e164cd899117a9 0x18ec3cdc55f00c5 0x1e8e61985808f3f)) (q (w 0x18c3b985950f3e 0x1e9e320830d0c76 0x157c2bf84d10c11 0x1e1430b87350632) (w 0xb5c16982d91276 0x1dcc3be84fd0f4e 0x18c320830d0b2a 0x2b6c1f243198c76)))) (q (q (q (w 0x186c4fe8b130bd2 0xab418f89850c32 0xab65d088e305ae 0xedc172839f1309) (w 0x269218fcba1055a 0x163c1f2439f83be 0x2b0c4718267174a 0x2dec5e186508bd3)) (q (w 0xb7c3c38985073e 0x26c4d182e905ca 0xc3418f86530bd2 0xd8c31d80630c82) (w 0xad431a83190fd6 0x312a04dc0af0f3e 0x26c01e8497124e 0xc64471863b00c6))) (q (q (w 0xc343cf8ac30c6a 0xe0c329409b8c82 0xf441082ad00ba 0x77432881851146) (w 0x1e1c4c288811786 0xb6c16b82d305b2 0x1904186879f0136 0xc643f5863b00c6)) (q (w 0xe0c02e409b8c6a 0xcdc19986e683bb 0x22041c181dd121e 0x1fac32881850766) (w 0xab618c86530c6a 0xc7e31a83b3095d 0x1e1c1bd805d1041 0x22042ea89bb0cf6)))))) (q (q (q (q (q (w 0xab456c83b307ca 0x238c31d8063063e 0x19041868ac30136 0xc643f58651030a) (w 0x292c514405d8c6a 0xedc1f285d50cf6 0xab656188e315b2 0xc7e57c8b5b0c09)) (q (w 0x107c1cfc4091349 0x17a63288635039a 0x17a41e7894b0db1 0x1534243849b063e) (w 0x18c320830d0b1e 0x61404d83630c76 0x1fac057809f0ca2 0xc7e18c86351146))) (q (q (w 0x269425781dd126d 0x18d444087eb030a 0x27c1568653063e 0xc34451805d015e) (w 0xd8c31d80630c82 0x18d418c87eb0ca2 0x2f1c5fd851e80bb 0x1904186805d092e)) (q (w 0x1e7c1b1863b00c6 0x17404d80b080bb 0x1a542bc85f28163 0x26c1b180b10e92) (w 0xc3402e803d092e 0x2c631d80630c82 0x464354817115fd 0x2e3c5098b0f134a)))) (q (q (q (w 0x14943f580b108d6 0x238c02e803d092e 0x190418686350632 0x2c3a058c63b00c6) (w 0x77c3e387870676 0xf405889a503aa 0x1fac471809b00ba 0x190418686350632)) (q (w 0x1f9202ec63b00c6 0x1bf204dc63f03aa 0x5dc2f986f9052e 0x195c1928a3d1602) (w 0x2c3c2d084f109f2 0x2332058c49711b2 0x153a156c63f0136 0x29f41ec83db159e))) (q (q (w 0x1cc218cc0b1092e 0x155c18fc2570dca 0x138c41588cd11de 0x2c43e082ad0632) (w 0x23b431f88d906c6 0x1904186852500ba 0x29f2058c63b00c6 0x125c0588901171e)) (q (w 0x18ec0318641061a 0x2c602e863f11b2 0xf2156c5d90cb5 0x18c320830d0162) (w 0xab426e40b18c76 0x161a156c4910c2a 0xaac32f85f30c2e 0x2d6432f42ab851e))))) (q (q (q (q (w 0x13bc2aa43198b46 0x1bd44af855709d6 0x317c55f843b1066 0xd541c183e51756) (w 0x196c43d85a1067a 0xc2c30b8c3b0cae 0x1db42958319133e 0x18d415584970922)) (q (w 0xc34466888d11b2 0x18c39188ef0c82 0x18fc47680b10c76 0x18fc2f342ab80ba) (w 0x1ae435f87e48617 0xfb459f873910f6 0x23bc27188cd06c6 0x18ec03184f503ce))) (q (q (w 0x190418684f90162 0xad402e863f11da 0xcec543876c8677 0x17c42f686550c9e) (w 0x2c7427e830b0b96 0x2c4320830d11b2 0xcee31f805d11da 0x138c53181850fc9)) (q (w 0x125c3b6852b090e 0x13d40f388ef0676 0xaac27c863b00c6 0x2c4320830d119a) (w 0x179c31f805d11da 0x190418682ab09fa 0x79e31f805d11da 0xd6c3e0878b0f01)))) (q (q (q (w 0x179c63181d503be 0x17447688cd0fca 0x7aa155c1e70c7e 0x18c594828f0922) (w 0xc3447684fd0c76 0xcdc62941eb8c82 0x1f044e8801f03ba 0x203446b888d06c6)) (q (w 0x319200fc63f0fca 0x1e0404682e10106 0x22740ee8821038e 0x7ac43d801f0fca) (w 0x79c34988ef0556 0x2c4466863b00c6 0x7e02e863f11da 0x5ac0c28c450ed9))) (q (q (w 0xc3431f87e5003e 0x17431d80630c82 0xcec36b401f8162 0x18c320830d092e) (w 0x8ba0f5c0b10c76 0x1f9408f8a410852 0x2eac0f5876d0a56 0x1a4c47782ab003e)) (q (w 0x18ec03188cd03ce 0x18fc02e80b111da 0x13d42488a7c803f 0x1c8c11d41e787b6) (w 0x1c2c28284e30a56 0x233444e80b1030a 0x23b40f382c90c8a 0x1904186863b00c6))))))) (q (q (q (q (q (q (w 0x17431f88d9003e 0x7ae6368a7c8163 0x17431f80b10fc9 0x2c43ab876c8163) (w 0x236400f81e70592 0xc3431f805d11da 0x7e31d80630c82 0x149429f831f0aa5)) (q (w 0x20ac21888ef188e 0x11cc46c84e3163a 0x7c5f0863f113a 0x18ec031836311da) (w 0x299a02ec641061a 0x179c38e8c0f0852 0x2c0437c81310312 0x14941ec89b30a9e))) (q (q (w 0x1b5c53e828f07ce 0x1745158749147a 0x7c5f0889d08e6 0x1904186849711da) (w 0x18fc466863b00c6 0x190418688ed03ce 0x267a02ec63b00c6 0xdec1ad84710f16)) (q (w 0x303c06d85e718c6 0x25ac3c0872f0ebe 0x1f940c28c730a0a 0x7c5f088cd0a56) (w 0x1c8c477889d0eda 0x1904186805d007a 0x18c30b860d0c7e 0x318a058c8ed0c76)))) (q (q (q (w 0x1f9404885e70b7a 0x29f4147811907b2 0x2364058848709ba 0xf439188ef0eda) (w 0x18c320830d00ba 0x233423988ed0c76 0x18fc44e801f17c2 0x1d9404d83068163)) (q (w 0x2c43e082570cd2 0x7c5f083630c1a 0x1db4466852b113a 0x17401e872311de) (w 0x18ec0318641061a 0x179a04dc63f11da 0x26c631865b06b6 0x2c631f88ed119a))) (q (q (w 0xa3c2438c730fc9 0x303c397896b0cae 0x2334295809b0162 0x7c5f0872311de) (w 0xf431f889d0eda 0x18ec03188ed00ba 0x1f9204dc641061a 0x1db427e8bab0d2e)) (q (w 0x7c5f0847300ba 0x23b404d88cd113a 0x2c631f8641061a 0xc3447684fd0615) (w 0x173c491422f8c82 0x2c7411780b10476 0x1904186803d0136 0x2364476863b00c6))))) (q (q (q (q (w 0xc7202ec05d0c7e 0x136204dc30516b6 0xe8400940b1894a 0x15e434a422f873a) (w 0x3c4270425789b2 0xaae30186070af2 0x136412b85790cf1 0x56212bc2ab0c9e)) (q (w 0x1494547415983e6 0xaae291851f0852 0x10a439786710a35 0x5ac0e38763120a) (w 0x60c00d42ab8556 0x2d4189838901c2 0x27841e081c9038e 0x1bdc35c869b131e))) (q (q (w 0x14ac2ac87390e62 0xe8a00dc093057e 0x532049c0fd0b2a 0x55414e408f811e) (w 0x2fcc0314095812a 0x149c294899482ab 0x2c7415683e4853b 0xc2e1b98062860f)) (q (w 0x63409a8b810001 0x1e4c3d08009001e 0x14ec58e8778863b 0xb42c5431f8a7e) (w 0x1d1c1fb8b1d09c2 0x146c597878f118e 0x424b87a1063e 0x2eac3c986350f52)))) (q (q (q (w 0xb65e080628003 0x218fc74f0dad 0x1e342fa81ed063a 0x18d43d44001839a) (w 0x8c61188062863b 0x1e1a19bca050ee9 0x77c469433b887a 0x18a1b9c7eb0f0e)) (q (w 0x157c3e443898c16 0xec43e443db8762 0x73457281ec887b 0x13c601e8922894b) (w 0x141607e8c7b0f09 0xd9a125c3b30495 0x18a28dc1850706 0x157c36645239352))) (q (q (w 0x125e24b80628a77 0x18a180c30100c5 0x181403145558c2e 0x161e30180628abf) (w 0x18a2dec60700c5 0x250c03145d98c12 0x128e2fb84a28bcf 0x18a2f4c61300c5)) (q (w 0x125403144918922 0x12862fb84a0892b 0x18a24ec49d00c5 0x17dc184449b8936) (w 0x17b630a80628613 0x2682181c30300c5 0x282c03146038bee 0x15862fb85608c0b)))))) (q (q (q (q (q (w 0x18a303c5f713dd 0x153403146099462 0x182e49180628a9b 0x2b02309cad500c5) (w 0x2b6403146158bee 0x186e56680628c2f 0x18a32ac91700c5 0x2d5403146698eb6)) (q (w 0x1a4e2fb8b248ce3 0x18a34bca9b00c5 0x2b5c03146bf93ce 0x1b962fb8b088db3) (w 0x18a373c74900c5 0x17dc22446f99056 0x1bf63c880628893 0x18a385cb8d00c5))) (q (q (w 0x2f1c03147359726 0x1d5e5e180628e93 0x18a01fc03f00c5 0x2bc4031475b974e) (w 0x184630880628ec7 0x18a393c72700c5 0x285c0314765947a 0x1e065fe80628efb)) (q (w 0x2b722c7c58f00c5 0x2ef4031478f8bee 0x1e7e57380628f23 0x18a2b5c56b00c5) (w 0x2e0403147a1971e 0x105e20b80628f4f 0x18a02dc05b00c5 0x25a40314335866a)))) (q (q (q (w 0xfe61fc80628f53 0x256a3d6cb8500c5 0x186403147af8bee 0x13362fb84cc8c33) (w 0x18a188c5f70621 0x2fec03147b398ce 0x6a62fb81a88f6b 0x18a01ec03d00c5)) (q (w 0x311c03146958d2a 0x1de63bc80628f6f 0x8b2126c5f70499 0x132c031422d8bee) (w 0x1eee4d980628997 0x18aa3decc3b00c5 0x2fd4031462b8bee 0x14de29b80628f83))) (q (q (w 0x2d82313c5f70c4d 0x13fc03147c58bee 0x12d62fb84b489ff 0x18a3eccb5300c5) (w 0x1c4403145478a8e 0x1b5e36b80628e23 0x18a38ec71d00c5 0x1b3403146c98d92)) (q (w 0x1c2638480628d9b 0x18a3edcb0100c5 0x75c03146798cf2 0x14862fb852083af) (w 0x18a30ec61d00c5 0x1d0c03142918522 0x108621080628e87 0x18a25bc5f7096d))))) (q (q (q (q (w 0x1d3c03145f78ce6 0x1d3e3b880628ce7 0x18a391c72300c5 0x1d1403142ad855a) (w 0x1dc651580628e8b 0x18a3a0c74100c5 0x79c03147738ee6 0x95e12b806283cf)) (q (w 0x18a3a3c74700c5 0xc1c03147dd9362 0xc7e18f8062860f 0x18a1edc3db00c5) (w 0x141403144f189e2 0x1f7e3ff80628a0b 0x234a031c53b00c5 0xb44008453b98a2))) (q (q (w 0x11cc42347e185aa 0x3a40cb81ba8fc7 0x178c09585e0832f 0x1f962398a688257) (w 0xdaa3f4c63b1075 0x5ec0d585fd16d6 0x113422c853d108a 0x17ec62785b88357)) (q (w 0x6ac42a838515d6 0x1ce4397868f12d6 0x113442381e50aae 0x13f458e879308b2) (w 0x138c292883b0352 0x20f20d5c7b11096 0x2bc0e787f78762 0x1fbc42783e9039f)))) (q (q (q (w 0x116448088551312 0x1ce437b884b163a 0x13f43c981e50aae 0x211c27185250f62) (w 0x90401087f68fff 0x16e405787af04ce 0x213c42083e9091a 0x41c4c486370fde)) (q (w 0x1ce437b89870ffe 0x113442381e50aae 0x13f458e879308b2 0x212c48084e30a4a) (w 0x2622010c1a90f62 0x9061c585351026 0xe2e1fb82350b09 0x2a642580a91639))) (q (q (w 0x300c15a871f109d 0xdec1c8883d144e 0x280c2ab87390dee 0x2a4422852d1312) (w 0xed4057802109c6 0x211c0f2884b163a 0x863d884fd0f26 0x90438f80891079)) (q (w 0x26244258b1d109e 0x211c0f2802110aa 0x73c3d884fd0f26 0x21545f587390dee) (w 0x1e4c42381e50042 0xed43d884e309fa 0x2a60d580218352 0x10c442284e90fa1)))))))) (q (q (q (q (q (q (q (w 0x19ec1d58b270852 0x20ec27180a913fa 0x211c2e783b90042 0x6a2054c8550f62) (w 0x15b20d5c84b163a 0xd9c16082c702f2 0x17ec427868f06ca 0x92412087390c1e)) (q (w 0x16ac0d48beb15d6 0x21240f485351492 0x20ec3d8838109c6 0x211c0d580a90042) (w 0x5e61ec8c288153 0x25ac1b589db0a21 0x155c39c872f0d1e 0x5ec5b2852d0bfa))) (q (q (w 0x5ec290884482f7 0x20ec27185cf0766 0x794054883d0042 0x6a458e87b1108e) (w 0x31243e840a99096 0x1ce4575868f0bf6 0x21541c28beb0a6a 0x1ec427181e50152)) (q (w 0x8642380211076 0x1e4c054c4fd0351 0x18e418640218042 0xf3a010c02102f7) (w 0x2c740d141ab8112 0x6e422880ed0942 0x840c7884b0376 0x114458e40ed8962)))) (q (q (q (w 0xe4c08a81b70346 0x2a2c2dd84b101da 0x3b6010818f1096 0x3b458784f90351) (w 0x3b6010884b02f6 0x212c36084fb0629 0x5ec0768021031e 0x2a6054817a81db)) (q (w 0x19ec59a845d1565 0xe6c58e84f50a8a 0xc34010884b0352 0xed405741158c72) (w 0x21243ba875d0347 0xec441e883f0fe2 0x7144ec87f2839f 0x2140dd816b0316))) (q (q (w 0x8408687c5039e 0xfb439c86b91312 0x211442a81a9163a 0x212c42384e301da) (w 0x9d4503883c821b 0x12b419b878f0166 0x21c3f787751716 0x114422e8457010a)) (q (w 0x840868ab300f2 0xfb439c869b1312 0x6a427a884b163a 0x76c271811510aa) (w 0x21143c98639061a 0x2ba03cc84701da 0x213c2148c03142a 0x20f42fc88131732))))) (q (q (q (q (w 0xdec1c789570cd6 0x1bdc0d489890a56 0xfb4398898f0e72 0x8a45ce8584821b) (w 0xaa41f382b50eea 0x27c01482a503c6 0x9d42dc80af04ce 0x12dc427884108e6)) (q (w 0x240422c844d08b6 0x2c7427c810d00f2 0x26240d489870ed2 0x21541f687390e5e) (w 0x76c31c830d022a 0x3b442280a90f26 0x211c01084e31096 0x293427040798fa2))) (q (q (w 0x23419b8119090e 0x211449a890f18e6 0x13f458e853f08b6 0x1cbc02a86b912d6) (w 0x138c2ab86390e72 0x20ec3e888470042 0x212c480852500f2 0x20f41ad81aa80f3)) (q (w 0x2a60ed81e10f26 0x2e7c34c804b05d5 0x20f43ba81b3073a 0x7840ef80a90f26) (w 0x211c010807903b6 0x6a442589010fa2 0x5ec36c84c680f3 0xc3417584550896)))) (q (q (q (w 0x212c59184fd010a 0xd6c1e78b9f0096 0x1fcc4f185b881db 0xf9422a844b0066) (w 0x6b408882eb019a 0x59c0b485a501ce 0x2e7c02580ed0cbe 0xf3c3e881d50f62)) (q (w 0x39e0e6884b06b6 0x3b609084e714a9 0x211a086cb9b0f25 0x213208ac7d103aa) (w 0x4543d841218c62 0x44e0898774822b 0x6ce1ef84bf0845 0x212c0b486c10835))) (q (q (w 0x4fc41e41cf839a 0x43c0f2c69903c7 0x35404281cf03d3 0x73e08a81cd019e) (w 0x7340d683cf03c5 0x1b0448c4241822a 0x734425824102d2 0x1a62063c0c708ae)) (q (w 0x32c0f18249873a 0x73442581691202 0x31c06681e9022a 0x32e08a81cd039e) (w 0x10740d486fd0b4d 0x212c01a803704ca 0x20f41e78115173e 0x23b201ac1cd027e)))))) (q (q (q (q (q (w 0x1b4037862f0f5a 0x39c42980350fe6 0x424164813f107a 0x211c06580c10222) (w 0x1fca01ac84b022a 0xde03580ef0066 0x31c01a816d02be 0x32c08a81cd1096)) (q (w 0x35c1248c5c806b 0x24fa060c115039a 0x20f406080b901ce 0x1a740778847027e) (w 0xcc01a81150fe6 0x2e606581cd02be 0x4dc0db80790e39 0x3c03e806f00d6))) (q (q (w 0x5a40af80330172 0xce0658115039a 0xd40e6824101ad 0xcc08781e50066) (w 0x5bc0df4033822a 0xd441ab8699173e 0x54c08a81cd1096 0xb24176403582b6)) (q (w 0xd203cc0cd019e 0x4540f18ba90106 0x2ea40f140358066 0x2e601981150106) (w 0x6d2060c2930759 0x1a645cf80cd006e 0x4540e6835106ae 0xcc05c81e30292)))) (q (q (q (w 0xd6c638893e806f 0x20f434c80cd0066 0xdc05c8323027e 0xc32063c035039a) (w 0xa7c1f289470c66 0x31c3f9806d00d6 0x214c5cf80d7019a 0xd6c1ab8ba90d32)) (q (w 0x444084813f107a 0x2e401b81610646 0x7344258033006a 0x1b414f4033822a) (w 0x44408483e50fe6 0x4540e6884b036a 0xde5cf81e2806b 0x78a01ac115006a))) (q (q (w 0x2e2c0878c5d073a 0x24fa01ac115006a 0x2e7c1e7815d09ba 0x1fcc41e80ef01ee) (w 0x73401a806b027e 0x12c022804d022a 0xd601980b7017a 0x211c01a80e703c5)) (q (w 0x45201ac033017a 0xde019804b006e 0x6d44bf862f0079 0x53c0a383cf0186) (w 0x214c09f883d008a 0x73442387d10152 0x212c08a8b0f006e 0x6a205bc033009a))))) (q (q (q (q (w 0xdc42387d10152 0x3d44a540b9839a 0x12f433485bd020a 0xb74069845307ca) (w 0x4540e6884b1752 0x5940d98502817b 0x6d4425849f017a 0x2e401e81cd022a)) (q (w 0x2a401a804b008a 0xdc0e688470fa2 0x454587813f107a 0x2dc019804d1096) (w 0x20c5d48422806b 0x7344258035010a 0x2dc09f883d022a 0x55c34c83ce806b))) (q (q (w 0x2a608a81cd021e 0x20c0618ba9079d 0x20f40548035037e 0x7340198037027e) (w 0x16f2019c113022a 0xcc086403585e6 0x20f412780188067 0x20f41278b2a806f)) (q (w 0x6a401e40a98066 0x1da404a40b7927e 0x263c3334095920a 0x7c55240b98dde) (w 0x31e32083e0817b 0x32e1a883570021 0x5640481df0029 0x300c1608be90de5)))) (q (q (q (w 0x212c3bc812081cf 0x43633988ec820b 0x212c29c853d020a 0x3c43d3410590a6) (w 0x3c63a4802d0f6a 0x213c3ba855101a1 0x44e425847308ea 0x141c20b858311d9)) (q (w 0xe4373870b0996 0x147c0c887630266 0x125c270884b01e2 0x215453f8bea822b) (w 0x1ec40b587d1022a 0x46401985bb0a3e 0x211c271849709c2 0x45642580f10dce))) (q (q (w 0x2c743b28a970fe5 0xb41818497147e 0x7ea090c84b01e2 0xcdc06780d10d32) (w 0x46404684e10062 0x1f4401981c5038e 0x138c2ab872f120a 0x114c22d876509fe)) (q (w 0x63c0c8854f0ec6 0xcc2a6812102d6 0x212c0788757092e 0x1af2068c6690a4a) (w 0x14f439c8a9f0d72 0x138c42380d10aae 0x6443b187d10eca 0x212c07884970066))))))) (w 0xd18a4a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,986406526094942232),(2,297137347494770285183347638311),(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,5387097863744825597983),(12,239478555724302879372056982676053456799775627191435274),(13,1393932703973667667987760962823637930990624785),(14,1364634672860545038),(15,16173719607),(16,119307481538614),(17,6775032974612055878588697816588302),(18,8377647825138995449960361045000223),(20,12322785372643577421855),(21,12986944727088460570656),(22,1017933926738837618),(25,442401),(26,134154512384051),(27,16071133827032183476488901576485815666232908848242718949949450),(30,121510666362994),(31,136905574072434),(32,9187523502581048737944),(33,139104395952309),(36,65289410570967669760229511),(42,14362820694),(45,1139547609687883890),(46,15435522103),(47,6368924221690545833409223779008552),(49,136904701288562),(60,310372747068464913259505458817844649230472),(68,12953460790),(69,515044717463179285298995609736),(71,136129065463146919049809389030130734678022),(72,309514329630138465305336471574),(73,9187564043226314358957),(74,1022603762376443580140264611857),(77,66497783073830679860101260),(83,11678122127),(84,96723216019005593642033206),(86,7084112724291507142688),(87,1425454),(88,75264635322574959376261330),(91,16644808922),(92,1445724207648178236),(93,14508844018487257410486286),(94,136355616604215),(95,71946493676246668789299004826024402958),(96,9298023808194401697969),(99,14361747489),(101,8412584594056007590027),(104,559615698989167855940776935450),(109,14020088509750865256508),(110,11806208973589243486237),(111,39216688545572550453213186462837874828),(113,1080947480969355321),(114,127242468005662085500534803),(115,34156139369243294849949728),(116,8117414157133615882380),(118,240186664709775253519741476889),(120,8412733231538294440050),(124,8523188491806907154567),(125,64987511238522682488291475),(126,1121528813870252205),(127,972895731106341016),(129,105565598990369),(130,76473708671101783839227958),(131,1139547610761617589),(134,1117018066477744242),(137,34563579167361926092638635341856235574),(138,68312426362025509756223542),(139,534854176828936409132123234440),(144,75263971185738509072613430),(145,14362542103),(146,111234457600773039487164461),(147,12322933991431280402446),(149,61146921975065661993044060364001869858),(151,118477903405421912725274630),(158,1121528813869990061),(160,297137347494716231541116469282),(162,9335133469124001595504),(166,123314123386405014953541657),(170,127006881923186),(172,4462667441651053929332178511077516),(183,37887480728195765903539943364824760456),(185,981886983817388059),(186,1121523314097250473),(187,1121528814205796553),(188,136354006147224),(189,1753203),(190,139104395853993),(192,1135039057291722886),(201,544759510679549847462585991314),(202,7822338331537795268742),(203,544759510679549847462585925770),(205,75264524642103368145567896),(207,1040455773166362759),(208,14027432106),(209,1531950),(212,2031731),(213,869298094524858422),(222,1117024664621220021),(224,1657386792527667271),(225,34155733468823776454246414),(232,10470162465),(233,8855419042361449373723),(235,76171329727817778483388530),(238,86745039536134485736423450),(243,1121522765482598514),(245,1035946675981140177),(246,10201727009),(247,86441110935733452277014553),(252,279803768724232379098615513114),(256,1121528814205984944),(257,74962256293718157952106630),(258,94018043199622),(259,98416089710726),(260,124804368777350),(264,86447051224210087889723424),(265,14905419600110310195234),(266,92918531571846),(267,95117554827398),(268,99515601338502),(275,15838961803),(277,139102986379445),(278,76171514199764863649734771),(279,8412584596254762442899),(280,1032479775902164654429017956383),(283,1040455772226838663),(284,95668787273862),(285,16913318012),(286,126455112851590),(287,126455515504774),(289,2434136767347830231678982132613144),(290,1292583126337929242),(291,61151790221315500427210358911792193550),(293,788213501968785439),(294,75264524664628514315952243),(296,9187564045975429071022),(299,75264229494198740293148786),(308,9187577553474769576146),(309,1342097980676988938),(313,139103389319341),(317,837765199746654346),(318,806238351946498182),(319,85772107784222),(321,11142342363015744405542),(322,13557440685),(323,64475265903537215234865257122017591328),(327,1049465171511795922),(328,1121520565586559090),(332,5111711971772808855189187672096916),(334,117269494288334069109948482),(337,1012669107979486760398422941730),(341,542281209391555010140188172302),(342,9187451444438664429682),(343,11879637135),(348,12886147105),(350,75264524574524632911257745),(354,792729752825872427),(356,1085492868750647441),(373,62871263855890825760309384),(378,11584825526706189361181),(380,1121528812594897041),(382,57491443542417847953778846112267059206),(383,1139547609620979900),(384,99517816004722),(386,102266662445202),(387,75264044954694361174982770),(388,102266595065971),(389,139104932872306),(390,1753174),(392,981902925864427635),(393,114859759342597481028821024),(395,517249969341432039186687935647780430217282),(396,1121528812863619241),(398,136349642842136),(399,69823878788954775369646194),(401,7969808679346279465096),(408,7121285482350571135129),(410,76473745596098084139671666),(411,79168461332495),(412,9335137994165582364860),(413,1116971880478400527),(415,129757540466897),(418,1117024661869035577),(419,1139543212044165293),(422,136349642924089),(423,118479157797546218477649944),(432,34155069282441135797829663),(440,138548935098401),(441,136349106503713),(442,12322934001327489499150),(443,2398346975798534291481),(444,34155991687204313848209440),(451,123617277192009961460531234),(452,124258908258418),(453,1044962121572753543),(458,1139535512979595432),(460,1085481873164337325),(463,1135043460169924701),(465,1044962122311319761),(477,86441553765684210439553055),(478,11806479192865622130736),(483,139104932995265),(484,614088687900872197106937569428),(485,111611974123661),(486,98967590600800),(491,14499591248083033849922),(493,8707903640419381379186),(494,118210990121095),(496,14362001441),(497,1139531116678127770),(501,1884190),(502,12987070831177367224352),(503,12027736550504451858438),(506,869298643206905886),(508,139104932913266),(511,1121528810715873449),(514,1139540462124204220),(515,9335038905077034336289),(516,9298276025712023183453),(518,12886081569),(520,15436562490),(527,27808651527870649867649038),(528,626472923923384140555722621042),(530,128102769434758),(534,14942159955973048975366),(535,279803768576604364068803043350),(540,539789007449265794708884676622),(542,1062973769826812076),(544,1085494517749383337),(545,63140865388219903148654454255768895554),(546,91282459710525253729247246),(547,66496823744058005826723980),(548,981902930294153331),(568,869298093518168209),(572,12987016787981905428497),(574,29319845736439718850330655),(577,16107839632),(578,14295900304),(580,29319661219454985995280398),(584,118211795902578),(585,118211795427475),(586,120410819158130),(587,120410953375858),(589,118211661160562),(590,120410684416114),(593,981901281160478835),(594,8892199941622528671777),(597,1121524407836917814),(598,16107307089),(599,136352327729185),(602,1103501769634365555),(603,623997044324473769616368795763),(605,12987016787981637378080),(608,75264044959200709849841813),(612,3624263695),(614,9335169526510470668403),(615,10551893420373096783894),(618,14564253847),(621,68916704763853643288092819),(626,65288783476248604570755208),(632,9335174027361251942514),(633,1026919682631098536),(639,9187464955233519591538),(640,1139547609419391129),(642,616566985868173859837609050226),(647,6862999541770848927915),(650,23878683261842879380979743),(651,279807093454649707523289243680),(653,94905288935630121780789279),(657,129757875617906),(663,138553096110173),(667,1121523863517569138),(669,1117012562409136157),(673,9187523510829668024489),(675,76473745596093685287944306),(676,66496823744058005491163275),(677,126455515504783),(678,9298276030116244635762),(682,136905640812658),(686,279803768576604378913216659487),(687,134155586650226),(688,15436898419),(691,2957581),(693,1049459124130234482),(699,111527207249060129654824974),(707,134155586912370),(709,7564079388915934544008),(710,106390084321065885076414496),(711,1017931727581429874),(712,129757070311563),(713,13282196222757367775272),(715,120960977133715),(719,69823436013043914066174088),(723,1117024664621465800),(724,1080992019110232232),(726,1117024664621220008),(729,65289410557456870878118033),(734,134154512908402),(738,8412584594056007590023),(739,37480722217142522764345388),(745,34155069282443883503108113),(748,1099002567986659442),(749,9298240001319628275884),(755,842271545871089778),(756,139104933027954),(757,837768498281513018),(758,136905641074802),(762,85772107784223),(763,127003996086386),(767,129756130787467),(768,15503081502),(769,136352327688256),(770,986406529451376754),(771,9298280537014675341427),(772,1017933926604423282),(773,1139547610761887858),(776,9298276030114096889970),(777,76171477261239070421041266),(778,8043753311868605218931),(779,1139534964968824946),(780,1139528917520367730),(781,1085494518219350130),(782,309519467786282299260091490318),(786,118211594018951),(787,1135043461982658675),(788,1085492869690138804),(789,1135041810433212531),(790,1135043461982658740),(798,23879015370789649801011222),(802,15436218384),(803,1080983763846643793),(804,30),(806,1020099166546597742856454406176),(808,16644784218),(809,16913465468),(810,127558852591730),(814,8117432186374928293921),(816,1139544860908757149),(820,124259646742642),(822,7084342435913606955041),(824,1121520566459342962),(825,1040456872812445810),(826,1017933375036678290),(828,1017931725836279922),(830,14351864145614343323654),(831,981886983751221391),(832,8486529215032521842891),(833,15089733908562725388294),(834,14499591230488700059682),(835,15089887040847405711394),(836,12886179873),(837,8117432186925086769185),(838,9335137994166723362996),(839,3547451),(840,1121528813870317752),(841,623997044324473769616368926835),(842,8338901217047823728754),(843,1121523315238314098),(845,3547409),(846,64986551913254707258335368),(847,1044961571817062553),(848,37783396411922195417628704),(849,3449113),(850,3547417),(851,564565645203929936007949082760),(852,16644276252),(853,66497856833787026402918545),(854,131948911910927),(855,3023135),(859,1121530462063755417),(860,3547423),(861,3187015),(863,9187564043225642942578),(864,1026940026482163865),(865,1135009371148263485),(866,1080969470195408960),(867,8855274878243026100282),(868,9187518998982092554354),(870,136904365744242),(871,19647258394225192691040270),(872,119859250946183),(873,3481903),(874,981886976972283931),(875,990912329042026610),(876,129757875880050),(877,66498483964537087903039633),(878,1292586425543950368),(879,55617266144289887205113992),(880,8276094665860160089353458796740640),(881,1116976274834137143),(882,8523377665534265466995),(883,986407080079966322),(884,3350845),(885,80273610948638),(888,435807185773817442327222927495),(891,3547457),(892,76473745596115128784969842),(893,37782510941182860168790047),(894,74962256293719261088104562),(895,1080944184179867760),(896,810742502202245148),(897,15052993570294320398402),(898,1116972981198831736),(900,1139547609419292786),(901,124259378307186),(902,12323321301549594304543),(903,71334740861516985543000203),(904,76473745596113477034147954),(906,3481935),(907,23878388113937700028153887),(909,1139536064882999453),(910,995413728706117746),(911,1121528813870227632),(912,2842945),(913,1139547609688113266),(915,1044962121505898610),(917,132506319544525),(918,166029410197518),(922,127008157376626),(923,10551785325185745502233),(925,896308694488260742),(928,968391028141899890),(929,1040449724912582770),(930,8338896712343852466290),(931,986406525491798130),(934,1139543212044296410),(935,4685796232327918636607165634232434),(936,1876186),(938,1026942225639629000),(939,1017933926738862194),(940,12765556771658043711519),(941,1121520564580032626),(944,131948912058401),(945,68312389324379838768627766),(946,986407080079450226),(947,1085494517279613073),(948,3383631),(949,119859653066785),(950,15436824666),(951,279805884528870633537433624608),(952,986407080079573106),(953,9187564043225575850098),(956,571997215002210520882378014834),(957,62870046285209169762017416),(958,1099002568590942322),(960,1139547610761625714),(961,136355549855856),(962,75264524642111064458494120),(965,869295894763380881),(967,9298280536463375671411),(968,1017928976990093426),(973,15504007282),(975,986406527370879090),(976,986406529921523826),(977,1044962122311016622),(979,8412701704137785655410),(980,1032495794575179479632694444058),(982,127007150391410),(985,9150670508343744839794),(987,990912328974811250),(988,106394327000142494650777632),(989,1139547610493419634),(990,1121515067424546930),(991,7121285486749087408281),(992,127558852329586),(996,1062973769357050028),(997,131957033476281),(998,309519165813032273038830600224),(999,65289927079803932852248712),(1004,1121520566325100658),(1005,986406526431354994),(1006,127007687327858),(1007,1121515066619011186),(1008,8412526042863006523531),(1009,62127843434550),(1010,34155733468823776722993184),(1012,12483190842),(1015,1121528814205984976),(1017,80273610948662),(1021,7084207325725359611937),(1022,80273610948686),(1024,963869287847886903),(1026,981864992377716826),(1028,80273610948704),(1035,105557411618831),(1038,1135006073687965820),(1043,76473745668182069678473425),(1046,53199119357155448965939336),(1047,118211594469399),(1051,1121530463808970968),(1052,8412701700842472407194),(1070,16913186940),(1074,12885540897),(1111,126456722620471),(1118,981883686357368922),(1123,972895731106119826),(1134,9150566947541339070491),(1142,2031846),(1151,12322934001327489499206),(1152,125359158403281),(1154,3383583),(1155,10588723865274101784601),(1159,10551947470165694996502),(1160,1589806406348177440),(1161,1292568830941724704),(1162,837722313356206107),(1165,3383599),(1166,12986944725439260139551),(1170,1026940026280878283),(1171,1139536064883155144),(1173,15348200029416728420384),(1174,11806425149669892284448),(1175,8855419025868775497821),(1178,10551947470165694996494),(1179,86441775180659589822799886),(1182,9335174030110903369933),(1183,2031830),(1184,1026919682966642856),(1186,109962371203209),(1187,118211527385238),(1188,10551974489564368805902),(1189,102266997989522),(1191,139104396050640),(1192,1121523864993988761),(1194,19647258394216945615552526),(1196,1715924790516776992),(1198,1121523315976298665),(1199,3514721),(1200,942110),(1201,1445708812874547232),(1202,74962256293718161576272043),(1205,3383643),(1206,2892123),(1208,3416379),(1209,2580767),(1210,1134987379708313724),(1211,19647258394225192422604814),(1213,58337054090517623562469515),(1214,2031694),(1217,14362869824),(1219,3547439),(1220,1884275),(1221,10551803340134145040398),(1222,9335079442422691348680),(1223,3416445),(1224,124806650757288),(1225,16644751456),(1226,14315123807345938333762),(1228,16643448862),(1229,1026919682631073959),(1231,1035926881885814886),(1233,16644571200),(1234,2031712),(1239,3416411),(1242,2744607),(1243,24181431293125797785845777),(1244,1116991675178483767),(1245,1139543210634641553),(1246,121508719665298),(1247,106115288629401),(1250,19647110820264355939139598),(1252,66196252509633430609363084),(1254,23878056036510077672480790),(1257,9187564043226314383574),(1259,3481969),(1263,1135039063399211180),(1265,6494024117452704669832),(1266,7084382987553988771984),(1268,65289669010057027776749704),(1269,3579078221848289452046),(1273,9664061455),(1274,15167873163),(1275,1711498158918238268),(1276,15167774859),(1278,139104060407989),(1279,11585073225236054728730),(1280,139102985756733),(1281,139102986543292),(1283,1080959577744744497),(1286,7084252354570109820987),(1287,118211594215559),(1296,136905573728361),(1297,139104060407869),(1298,684609272277508120),(1302,139102919434394),(1303,1878069771875614780),(1307,118211594494102),(1309,8154384215269987958920),(1311,120410617782426),(1313,74962256293718159831400582),(1314,73752592536779443454320793),(1315,1292566082363932698),(1316,4612122915974116999197),(1318,62871485144761566481203340),(1319,1121528813870252208),(1323,29319698112917294823981070),(1325,10551803340134145040406),(1326,68916704768357243251392650),(1327,12765709902292852490266),(1330,139103389311181),(1332,29319698112943136233275424),(1333,55616491349509745386070151),(1334,29319698112917294823981078),(1335,13577312604388730871887),(1336,10551974491763392094230),(1338,1012654900665982928595003260938),(1339,8707773032181896937610),(1342,1035946675981140168),(1344,1292568831210225696),(1345,118761685926023),(1346,1135039062661112010),(1347,120960977617101),(1348,98967590600734),(1349,990912328102273181),(1350,1121523315976634537),(1352,3579082724901046706193),(1353,7489814993672769626129),(1354,1414234198319259674),(1355,120410617634955),(1356,129757540466892),(1358,15839543371),(1359,8412710711340798935190),(1362,16644522042),(1363,122407096840658888262115334),(1364,76473745632148873740386504),(1367,131947905556534),(1369,544757697290793403921059741836),(1372,1135039062660751530),(1373,98967590600819),(1374,70427898814747242860322966),(1378,1558361475721682970),(1379,1121523315976626377),(1380,1040450275608436886),(1384,132506990485680),(1385,1085495067505336465),(1391,8412584596254762442891),(1397,37783211944482009621430304),(1402,810742502202212376),(1404,1135043461982617789),(1406,1040450275608019079),(1407,29319845686869884500394006),(1410,986399930166952070),(1414,1441253589946695712),(1415,1026942225773822109),(1416,1044962122310992040),(1417,1139544862318362829),(1418,1121523315238314134),(1420,1026941125792456904),(1422,1121521666105204940),(1425,1121521666105114777),(1427,139102986518701),(1428,1121523865061171353),(1429,11806479192865622130720),(1432,11806479192865622065184),(1433,9187564043226314375342),(1435,12322861933837510909966),(1437,139102986281117),(1438,1139547611097399465),(1440,34156139337730741036646417),(1442,8412701696994047139994),(1443,86441553765684210439544854),(1446,123616834470152191827386402),(1447,10551929453568162258958),(1448,9187564043226314031272),(1453,103916332540050),(1455,34156139369260888915304480),(1457,1121523315305160857),(1460,34155991763778151293124625),(1465,76473745654662473696542925),(1468,16644964464),(1471,972895730300936330),(1475,14020088505352482938909),(1476,11806208973589042167833),(1477,98967590600758),(1482,7084401006901038776476),(1483,120960977551507),(1484,29319845736440270149992480),(1487,869298643206905910),(1488,139102986313901),(1490,15168282794),(1493,15436283928),(1494,8043649714780571410522),(1495,85772108308513),(1497,114912589840528),(1498,12322780866295170981919),(1499,8080642289268698595479),(1500,98416425255046),(1501,9335137993064728445102),(1508,1040455772025503878),(1510,9335151499467107565724),(1513,127008760782983),(1515,15436611648),(1516,1884238),(1517,1884256),(1519,13577312602188029632529),(1520,16108011632),(1521,62871706577752443885592712),(1522,2535581004225146087821917471105046),(1523,1884374),(1528,14631485530),(1531,995415378779332754),(1532,139103388950701),(1535,139104396050608),(1536,435806883542358030672054009992),(1539,1121523315305357481),(1540,1121498024188764299),(1542,120960977182859),(1543,12987016787981905813536),(1547,65289410719586457463455889),(1548,7121294487350735511648),(1555,124259512213643),(1560,2069018727022511956627962493747206),(1563,124258371461259),(1566,564558995374124356240726499467),(1567,515036255498968831357015376006),(1568,8855401009271242760281),(1581,120960977617035),(1582,56825306493165181198278796),(1585,1035933474257379361),(1591,5111761487557965824537955056091168),(1592,118761685377159),(1593,12765561280206010277919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a409081050a99 0x5ac0684105892e 0x44c53440d1820a 0xf94420884708a2) (w 0xc4271870b124a 0x1d8c3a3876507e6 0x454214819107ce 0x3c406887b70a3e)) (q (w 0x212c019802d0eae 0xfdc34040d1892e 0x1edc24b884b09c2 0x55434041058eca) (w 0x1d9450787b71096 0xee24b81050076 0x16f420a84b91631 0x3bc07a84e10ee2))) (q (q (w 0x147c039803b0fe6 0xee24b884b0f6e 0x2bac1b3860d0069 0x2154019883b070a) (w 0x13241da881e806b 0xcc1f381c3020b 0x1f4457f882f1082 0x1ec438e816b006a)) (q (w 0x125c58789270eaa 0x1ce434784730a4a 0x212c01d88470976 0x44e01984e31082) (w 0x13e442583d90219 0x1ec2086c84f0226 0x2a7c29f853d006a 0x5ac3e881c50232)))) (q (q (q (w 0x1ce434786b9092e 0xcc42588470aae 0xd601d852509c6 0x150456980a910a9) (w 0x296c54887b10eea 0x1b043e885250066 0x28fc08c8429163a 0xd42b587a70c0a)) (q (w 0x1bdc48084971076 0x211c2ab87390d72 0x149427180331096 0xd608688410076) (w 0x1643ba8ad3006d 0x1e4c0e28a910392 0x1e9c58e86c10232 0x10a428c844d0ad6))) (q (q (w 0x240441f87f11092 0x1ce435286b90dee 0xcc42588470aae 0x210401d852509c6) (w 0x71a01bc10d0fa2 0xdc38e816b020a 0x1ce435c80350fa2 0x138c01988470aae)) (q (w 0x211a01ac03b0a4a 0x2e1c42a894f0f72 0x1ac4482898f0e5e 0x1ec42dc8a5b0b7e) (w 0x1f6c3cf883b0fa2 0x146407787f3152e 0x1d9401d85250066 0xa3c42087710232))))) (q (q (q (q (w 0xd4068879b03d6 0x1a0c0a64037892e 0x155c236809d0132 0x1c54397846308d2) (w 0x110a054c6b5120a 0x15642ab8c0f09d6 0x213a082c72f0ebe 0x1da447f88ed02ee)) (q (w 0x1ec42a08855020a 0x207c1da883b14b6 0x1fc442480a9099e 0xec2928033107e) (w 0x21040f5811907ce 0x1b9c3cd83fb07fa 0x1e4c06c85af0852 0x34410487d10262))) (q (q (w 0x10dc5dc85bd0c1a 0x1d943b880370c0a 0xd64238497006a 0x18e40d48b1d0619) (w 0x2dcc26640379096 0x303459d8a768077 0x842a284310b9e 0x2622054c855006e)) (q (w 0x11cc42785d50fde 0x21042358037108e 0x2582068c8550352 0x1ce435c88410776) (w 0x2a442280d10ab6 0x211c01984e31076 0xe6c50140a9903e 0x215401085450152)))) (q (q (q (w 0x111423340a9806e 0x1cbc04b89870ed2 0x11ec2ad87750e72 0x210415a87ef08d6) (w 0x213c255871f0b96 0xdc423803309c6 0x262431b81a9103e 0x2e7c0fb81aa81a3)) (q (w 0x1f2c2ce876f107a 0x177401984e30b12 0xaa413381a0820b 0x207c26485850452) (w 0xcc25d8739130e 0xf9c2648466821b 0x842418105021a 0x6a44c4881f006e))) (q (q (w 0x1cbc3b484730bba 0xcc06888470976 0x25142c2410d89c6 0x35a089ca4d019e) (w 0xf9c2c282af128a 0x44e089808d0386 0x1f4426482c1017d 0x41408981f7107a)) (q (w 0x20fc3f88849010a 0x12ec39c847307b2 0x91a082c4e30066 0x170c02b807b0ace) (w 0x2cc05a8b37081e 0x2da41618b41012e 0x275c08681050eea 0x1ccc4c3869b0ed2)))))) (q (q (q (q (q (w 0x11cc25d87390e5e 0x840cc803309c6 0x207c01b843b108e 0xc3427e86430152) (w 0x262406881a90c72 0xb6c38f40579082 0x25e1da805680f7 0x11d4427807b0ee9)) (q (w 0xd9a054c84108e6 0x1f942fe81c11402 0x25ac39c868f0a26 0x12ec39989d70e5e) (w 0x19ec54a85b88167 0x215405984290b9e 0x2124292852b053a 0x1ce4347883b107e))) (q (q (w 0x9aa059c0330976 0x17f41b3836b0502 0x10b436580b318e6 0x46c347896b0cfa) (w 0x12ec53687390e5e 0x26403d884f08e6 0x1fc44208337013a 0x26240c28033107e)) (q (w 0x20ec0bd84fd0f26 0xdc15087d1012e 0x1ee02b84e3108e 0xfb442a893d155d) (w 0x295c482846b0e5e 0x6144c4807b126a 0xdc423803309c6 0x1ee04b883b0fa2)))) (q (q (q (w 0xad416c8b311079 0xcc01d871f10aa 0x15c01b80210a7e 0x2cc41d9883c8077) (w 0xecc02b40b38066 0x17ec4fb845e816b 0x214424805f0862 0xe0c16582cd0eea)) (q (w 0x2cc05a883d1712 0x13f43c982a110aa 0x263c34780210a7e 0x1bdc01d884f0e62) (w 0x5ec054855b0e72 0x138c019803700ae 0x1ec4228989108e 0x117a01dc0971076))) (q (q (w 0x10c42e78a03034e 0x8429f803b145a 0xee03d8845006e 0x13441d481751715) (w 0x212c4fe898d080a 0x23413380f880bf 0x295c1b487f3056a 0x5ac0c68b310706)) (q (w 0xecc41c8b97107a 0x1ce434786f71096 0x17c42a80330ab6 0x2a401d84550896) (w 0xf6442384e31312 0x25c41d87d100ae 0x211401b80210a7e 0x860d4817b00f6))))) (q (q (q (q (w 0x1e1201bc04702bd 0xb4c3488837064a 0x2834441403b85ae 0x200442540478d86) (w 0x87c2b482250efa 0x212a02bc2230ade 0x15e3a880570c76 0x202202fc3b30879)) (q (w 0x614122407b8ff6 0x1cc0db4097921e 0x7cc2a4406980d2 0x11c36188568153) (w 0x2ce0fa81b6808f 0x1a2200ac0150dd5 0x104205ac1cd00d2 0x24442a40d180ba))) (q (q (w 0xcc42388451076 0x2be42de40f98fa2 0xf40c983a516b6 0x7d40c5818d0352) (w 0x2da082c4f709fa 0x7d44e480b309fa 0x41402b86c10102 0x4d409b84d30296)) (q (w 0x18ec07c41058012 0x440b4804b095a 0xe941d0803d0196 0x6d4059839d071e) (w 0x15c0fa80811392 0x1a543cd8a7c821b 0xf9407c863b0922 0x41408c8137021a)))) (q (q (q (w 0x44e02b8009026a 0x44c2478b0f18b5 0x1efc1e783a5095a 0x13c025825b07ca) (w 0x4dc082810d03ea 0x2409a814f0232 0x15c56f404f80ae 0x44e251803c821b)) (q (w 0x1fc03e83b305dd 0x13c61e810d036a 0x2409a81f5029e 0x25ec065404f80ae) (w 0x4d40fa804f02d2 0x13e02b81050012 0x10dc01e86e51311 0x6ec03b844d07ca))) (q (q (w 0x1fc145878b014e 0x15c0fa83cf059e 0x4860048b04822b 0x109a09fc1af1819) (w 0x6ec5878483176e 0x11c40a38121027e 0xf3c087801104ba 0x48602b81f50292)) (q (w 0x23b209fcb290351 0x120c1f2842707e2 0xf40dd8b290102 0x11c412e8121027e) (w 0x4dc1e781150022 0x51c0a4810503ea 0x4d40278111021e 0x1a7a040c0570012))))))) (q (q (q (q (q (q (w 0x1694476411584ba 0x2411f811504ca 0xfc42cf4115821a 0x456241810d022a) (w 0x117c2d8863b0c21 0x29c603843500ee 0x34425680f90906 0x4541f28c0d01f2)) (q (w 0x4341d28119095a 0x6b41d98057071e 0x4140a3810f0222 0x2409a8149026e) (w 0xe3c5ad804f0362 0x277c2dc40a78102 0x278c06682eb00de 0x4340d680a705c6))) (q (q (w 0x51c04083a50742 0x2409a81f5009e 0x18ec3e080d0809f 0x98c12a84ad01f2) (w 0x69406581690096 0x7d41d283a1021a 0x20602b818b031a 0x6ac31d87ad01a1)) (q (w 0x2dc0c940a783ea 0x6340fa814906b6 0x41402780810316 0x29c08c8009026a) (w 0x1cc0c580710102 0x4d408c8105009e 0x165429b404f8012 0x18ec06880bd0022)))) (q (q (q (w 0xf3c1d881ab05be 0x1ce02b810d03ea 0x2f40df80350079 0x32c0d483b100fe) (w 0x434039814906b6 0x1842039c05703ea 0x23b40d4807f8f36 0x168c4a84081843a)) (q (w 0xf3c1d28081014f 0xd5c17283b1060a 0x13c0fa8073043a 0x13e0048137026a) (w 0x1fcc1ad86350e09 0x85a039c04f0266 0x2c7446340818266 0x15c314410580ae))) (q (q (w 0x48616f8398822b 0x249209bc05707c9 0x15c360413f80ae 0x53e02b89268297) (w 0x29720a9c05709b5 0x15c309416580ae 0x4e02b801282db 0x32008c0570021)) (q (w 0x15c349400d80ae 0x64602b8aa882ef 0x1be20ccc0571639 0x15c48041a780ae) (w 0x6be02b8b0e8357 0x2c8a0d8c057104d 0x15c37e41b380ae 0x73e02b871a8383))))) (q (q (q (q (w 0x26320f1c0571071 0x15c54f41e580ae 0x7ae02b87a683d3 0x13ca0f9c0570669) (w 0x15c5a241f580ae 0x87e02b877883ef 0x5ba111c0570591 0x15c19c416f80ae)) (q (w 0x8a602b8940844b 0x1712120c0571335 0x15c2a3424580ae 0x92602b8710848f) (w 0x1082127c0570d19 0x15c25b425580ae 0x9ae02b867284bb 0x8ba13ac0570f09))) (q (q (w 0x15c260422f80ae 0xa3e02b831e8517 0x141214fc057060d 0x15c3f042a580ae) (w 0x1e602b80788553 0x32a157c0570d4d 0x15c07840cb80ae 0xee02b803a81e3)) (q (w 0x15e0d781890371 0xb0e1da801f10b1 0x1d62164c641110d 0xa3a167c3d507a6) (w 0x1cac3be8137097a 0x1dca147c79b0c36 0x224c44385950f46 0x18ec31a86410f36)))) (q (q (q (w 0x18fc44642c38586 0x2212161c2c305a7 0x8d40aa42d791fe 0x9c410281f507ee) (w 0x19e409b8ba504f2 0x221c3ad86970ce2 0x1e6c31a86411126 0x3c211ac63b05a6)) (q (w 0xb3c44482d38f36 0xf445da8713135e 0x18ec3eb885907a6 0xb24412823501a2) (w 0x1c5416b4235910a 0x21643eb82cf0e4a 0x223c1e983d1076a 0x3c2161c2350586))) (q (q (w 0x2224164c79b076a 0x1904443863b0586 0x222c11a863f111a 0xb0e24a87d8846b) (w 0x17a43918b130331 0xe0417a42cf807a 0x10c40b2851e85af 0x8d611a883e82cb)) (q (w 0xc143cd821d1621 0x2640c181c685b3 0x8d408d8a748307 0xb7e11185f08237) (w 0x9c20180611861 0x10bc0e18a5701c2 0x8d4239809f0aba 0x18654081c4804f)))))) (q (q (q (q (q (w 0x2352070c913038d 0x10c409b41c383b6 0x76448381ee85cb 0x7be247813683b3) (w 0x1ff2045c1fb0115 0x126c10241fb813e 0xbb652381c485d7 0x7c60f8891108f1)) (q (w 0x9aa0e1c1c30fd9 0xbce3cd877114ca 0xbd609b826b1591 0xbae26e8afd05d5) (w 0x19445cc852b0ca5 0x4841ed4303934a 0x162c20641218b96 0x10a40908303039a))) (q (q (w 0x7042e586d9067e 0x193c01f41218f36 0x19ec1b78bba8607 0xc0c0e081210b92) (w 0xbc24384970226 0x19540aa84e1174a 0x1d0c271873504d6 0x2bf41fb8bd3033e)) (q (w 0xbe3cd80090016 0x25943e4823303e9 0x2592090c57d129e 0x25f2119c3d9068e) (w 0x7344d28b790fca 0x1664131826102be 0x4843e0823303ea 0x138418080eb07ce)))) (q (q (q (w 0x138c24d86790712 0x13c4175820502f2 0x1b64214844b086a 0xbd41ec8ba50b9e) (w 0xbc3cd861705e6 0x126c3a2816c81d7 0xb62090c79b001e 0x290a0b6c305037a)) (q (w 0x9dc0b68611043a 0x124417a83d9174a 0x4840c0879b0f22 0x124426e416d805e) (w 0x5b20bcc26b05ea 0x172c0c0844f186e 0xbc09081790f36 0x48410280750db2))) (q (q (w 0x1e6c0bc8ba5005e 0x10e420f885e80eb 0x205c07386ac82db 0x1a24023817302da) (w 0x162404d86010a5e 0x1ef42aa8b110abe 0x134424386c9043a 0x16fc2e58bc90f22)) (q (w 0x9e438e85b5015e 0x27d4033843504ee 0x2e94133802f001e 0x3ac03a879b02f2) (w 0x8e410d850e808f 0xe243e083010562 0x81424d867904ae 0x2e940178075008e))))) (q (q (q (q (w 0x11e075879b02f2 0x1e7c0f5827d0059 0xbc0bc8ba5008e 0x190442740478f36) (w 0x288453740679162 0x10a03ac5bf0cde 0x18342af40438e9a 0x39e31c80548137)) (q (w 0x3ae52784850c0d 0xe22021c043049d 0x11c3cd865509ae 0xe41fb815482db) (w 0xfb447a402f805e 0xdec3978b7900b6 0x1e9410881d9120a 0xe63f381e1109e))) (q (q (w 0x138c01c84fd16f1 0x2bc46788c110fa 0x1d8443e4039807a 0x5e62ce838a82ab) (w 0x22c20dec63b109d 0x213c320863b05a6 0x12743ee41d997c2 0x3c00581bd0bce)) (q (w 0x7a20ecc1d917c2 0x25cc16b42058262 0x258c595421194e2 0x4c426e421b8a56) (w 0x8e624d80fa8467 0x2652127c2350d05 0x8d43814257846a 0x98e11a83d684c3)))) (q (q (q (w 0x1a13ec2350cf9 0x8d418b4007846a 0xb5e11a8aa68563 0x2fa16cc2350b8d) (w 0x8d40a640bf846a 0x9611a8024829b 0x90a00cc2350031 0x8d43704243846a)) (q (w 0x6e11a801a85d7 0x23a14ec2350539 0x16745f0408f846a 0x1bdc1df833d0cb2) (w 0x24bc43e85570e72 0xdec1cd81450722 0xf403341458bd2 0x23d40a2805b0a12))) (q (q (w 0x1e6c5f041458a12 0xbce21486d8846b 0xbd62df82790a45 0x1992180c429186d) (w 0x121c2c3860d05ea 0xbc37f83011732 0x14ac11a867917c2 0x5141f68731131e)) (q (w 0x8d41c4406780ce 0x4d402340ff81fe 0xbc6208be10936 0x7120a2cc4117c2) (w 0x1a9400c894900b2 0x1b8c39c86f70d72 0x41442787a50aae 0x28fc08c81330a4a)))))))) (q (q (q (q (q (q (q (w 0x204446d81eb0a3e 0x1d9427181d9092e 0x6742ab401983c2 0x2414351872f0286) (w 0x47c1bb87370d66 0x79202cc1e10686 0xd1452488f50862 0x1e941ee84ff0296)) (q (w 0x5ac0c787c300b2 0x233c1d8887d0032 0x125c427876509c6 0x2a5c37f40198fce) (w 0x660ec84970032 0x16626f804707f5 0x137c02c83f117c1 0x1640178be080b3))) (q (q (w 0x19c023878280b3 0x64460805909c6 0x1661d88155119e 0x227c00c83b10071) (w 0xbcc2864039876a 0x90c15884a70b7e 0x1cbc015855908de 0x1ac448289af131e)) (q (w 0x236c09c87e7099e 0x4162958119098a 0x23d4082814501fd 0x227c321803d0e46) (w 0x2f84467815500ce 0xed4057803916f2 0x6446083b100b2 0xe6007804e8033)))) (q (q (q (w 0x2fda027c5f504fd 0x76c07640598226 0x3b631d883c80cf 0x3fe4c480f117cd) (w 0xdc2082c4970a3d 0x1ac31289750312 0x162a089c49703d6 0x1edc4ba8143808a)) (q (w 0x77c0d781890f12 0x28dc0a588d506e2 0x125c08981eb0ee2 0x70c3d587ed039a) (w 0x207412286de8227 0x21406682e305ba 0x7843c48883008a 0x73446a837103be))) (q (q (w 0x25d41ee81370fda 0x5160e187ab0e82 0x2cc57c80f50b79 0x21401e8109037e) (w 0x77c0f087891106 0x4dc27e88d506e2 0x2ce24d8a3709ba 0x1d043f681cd028a)) (q (w 0x51608981c30f56 0x1d043f681cd0165 0x194a059c1c30f56 0x2cc4ba8c7109fa) (w 0x70c3d58113028a 0x2cc31788fa8167 0x58c195862a8227 0x13f41ad84dd0cb6))))) (q (q (q (q (w 0x76c44187ab0226 0x1fb40e688d503c2 0xbc11d40b38166 0x15cc00e82a68227) (w 0x762bb85e50aea 0x3ae2ca803b01d5 0x220a0a2c79b0f21 0x6fa0aac7ed03c2)) (q (w 0x9d20cec0830752 0x70e41b82bd0c46 0x24d20ecc4730555 0x16420f2c52b0dba) (w 0x13f457e41eb84ee 0x8d61ee81330b5a 0x12ec187840b0281 0x1bb439783c10786))) (q (q (w 0xa9e4ac866484ff 0x1102155c63b1081 0x8341c642b185ce 0x14a40a6808f0dd2) (w 0x95a106c11d0a56 0x11941f7842b0d76 0x1564397876908ce 0xf0c1df82c7041a)) (q (w 0x24d40e4811d0276 0x13ac37b86b90306 0x47623989eb09de 0xb1c2c982d914dd) (w 0xa2413f420d8596 0x8341e085e50bc6 0xfbc48280030dda 0x142c35d873d038e)))) (q (q (q (w 0x156412b82630a56 0x1d4c23384650056 0x13ac08e87190e72 0x178a001c47309de) (w 0xe32015c75305b2 0xf0c1a4813b121e 0xac37b86b90782 0x179435781c48057)) (q (w 0x46c127859302fe 0x1cf4015820b041e 0x14a40a682630dd2 0x13bc275852b0a5a) (w 0xc04e809908e6 0x15644b682fc8057 0x40407286b2823b 0x60c08d81c481cb))) (q (q (w 0x16fc29582a68203 0x2cf4100846b10aa 0x10430682590632 0x213c25588370d22) (w 0x21d40c288568237 0x1e003812e8417 0x211a097c5cb026d 0x18ec019420d8c76)) (q (w 0x4cc0228322841f 0x13f431784ae849f 0xa2631a84ae84af 0x1922153c4f50559) (w 0x1d9461f41db83b6 0x6bc0cc87a10fb6 0xa9c559803d0a7e 0xb8c1ac83ce855b)))))) (q (q (q (q (q (w 0x13e403185a8857b 0x14dc3de84a505b3 0x83c10e8353073a 0x28942a942e7975e) (w 0x1cc40688c0709c6 0xbcc1ff87a485e7 0x1e543d5852b0462 0xaf41d8837b074a)) (q (w 0xb9c57a82e306b2 0x7b43ce8033039a 0x45d7820f0f1a 0xb74156400183b6) (w 0x92c1d883a10106 0x73410780010442 0x1e345d781ed0772 0x76c019831d03b6))) (q (q (w 0xf3404182ac8003 0xec41a983c50c76 0x1e2c60c41db934a 0x7340ed824b879e) (w 0x76e01980010766 0x2ee20b6c59d02d9 0xbc023816d0072 0x44d28bdb0f1e)) (q (w 0x76c0e683cf074a 0x5b41ac89a482db 0x14da0b6c00103b6 0x18ec4d287bd05b2) (w 0xb8c16e83cd03b7 0x4019816d05d2 0x5b63cd8b108003 0x60f68001009d)))) (q (q (q (w 0x13e09980390429 0xc4410a89e30bfd 0x35c22a844b03c6 0x13ec0a58085019a) (w 0x8c439841ed8096 0x23ec462886d0aa6 0x18d446987eb0812 0x11ac22581e303da)) (q (w 0x138c27e84fb0296 0x59c4de81ad02b2 0x1a74027815f034a 0xd5c198837b074a) (w 0x417184710096 0x6520acc1cd0066 0x32c1228085128e 0x52441680cd01aa))) (q (q (w 0xf3c0c9811102ae 0x4240ce80128293 0x6ec03e80aa832b 0x5240ad8c710cfe) (w 0xf3c1a881950326 0x2072055c3a50766 0xf3c0dd83510106 0xe741d0881c832b)) (q (w 0x1ac09880b2833b 0x3a40a441ad8cfe 0xd4440e81ad0106 0x2ac0ce83cf032a) (w 0x6560e6800102b2 0x65c074806b0291 0x22f4035c0830376 0x6b65d683cf06a2))))) (q (q (q (q (w 0xd441e683a100d5 0x6540d6852b0496 0x14940ac81cd0002 0x6fc0ad8c7080d7) (w 0x26fc0cac083042e 0x6b60c68189079e 0x78e4c8820f01e1 0x85a0f6c00106a2)) (q (w 0x6340d681ed0de2 0x1ac29281590312 0x6b600081cd079e 0xcc0d6863b0209) (w 0x3c20d6c06b0a4a 0xe741d089910c76 0xcc03581ad03db 0x7b4019406b82b2))) (q (q (w 0x26fc1e741ad82b2 0x7b600081cd035a 0xf7441681af0329 0x35a0cac217008a) (w 0x6d40d78157128e 0x65401c818d0376 0xf3c00081ed0106 0x305a0abc1cd035a)) (q (w 0x4c4084805709f6 0x73400081ad02ae 0x3dc0ae84dc82af 0x20c0cb8c5d02de) (w 0x3c09881090026 0x1374259805882df 0x6ac5f141958326 0x64c0ca814b02ba)))) (q (q (q (w 0x19fc355899082bb 0x16405581490c22 0x4440ad84dd0946 0x5bc4a5835b02ba) (w 0x5bc03983cf06a2 0x73400083cf06a2 0x72a039c15702b2 0xecc35880af03f6)) (q (w 0x3408c863b0f52 0x36a055c5eb030a 0x1a3c3af89ff0136 0x2644639872912d6) (w 0x176204dc5eb030a 0x137427e862d041e 0xf34055809b090e 0x2eb45ad819d1322))) (q (q (w 0xe841fa810d045e 0x1cc1bd83a5073a 0x4019806b02ae 0x29aa035c3b102b2) (w 0x189c01e40738266 0x6d42a280f5065a 0x13f40a5805701d2 0x1a740b1804d0186)) (q (w 0xcb202bc10f0262 0x73c01e83090c4e 0x6fc27e84fb031a 0xe403e8163036a) (w 0x43c03980570432 0x8a455c405786a2 0x91c4dc40739322 0xec402b820f00e6))))))) (q (q (q (q (q (q (w 0x5640e680330002 0x15e03582dd05d2 0x83c04d84870711 0xf340f188bd0a56) (w 0x8bc5ad819d1322 0xe3c1d2839d07ea 0x1ac16e805706f6 0xf3202bc03302b2)) (q (w 0x1ae3808a8903aa 0xf3c1ad81d51349 0x15c238806b05ba 0x1aa2039c001039a) (w 0x73416e83cf06b6 0x15c000847100d6 0xf3c1ad899900e6 0x734238806b05ba))) (q (q (w 0x1ce02b80010066 0x2d6a04dc4fd0e11 0x45c0b486190216 0x8fc0048c008157) (w 0x262d382650a96 0x242e7879b00bd 0x2ac04d84fb0296 0xcc29180d08013)) (q (w 0x2202fc28d0536 0xb8c02583570766 0x73402f806b075e 0x83c03980570002) (w 0x15e453e40098762 0x13dc248858f09b2 0x17bc56885f10446 0xba410780730536)))) (q (q (q (w 0x17e00080090762 0xd5c4dd814b0155 0x17c03583af0096 0x83c00482e90762) (w 0x15c00081cd00e6 0x17cc3cd83c88013 0x157c2de84910446 0x7543e3405f8d6e)) (q (w 0x17c31788d30fd6 0xca4193831b0d6e 0x15c0e682e9079e 0x40048351043a) (w 0x1ae0ea86a880bf 0xd440ea86b70d51 0x1ce02b80010012 0x1cc035863b0aa9))) (q (q (w 0x76c00480570066 0x17c004821d0066 0x13f431d87de80af 0x17e00080331332) (w 0x17a035c4fd0a01 0x2182004c00900ae 0xbbc1d88033003e 0xe741e78221043a)) (q (w 0x240e881cd06a2 0x7c3bb40578002 0x7c3e9405f83be 0xec402b803300be) (w 0xf3c110821d05de 0xd4400481d1073a 0x15e1d981cd0002 0x4cc12280370019))))) (q (q (q (q (w 0x4c401c8014806f 0x17e00481d10002 0x52c0b0803109bd 0x1ce0998037010e) (w 0xd5c0af825b079d 0xabc39d81528137 0x3dc04d8013010e 0x194039805f002a)) (q (w 0x40e681b9037e 0x19602b800903a2 0x1ce1e5845d0b71 0x3dc07a862f0b79) (w 0x18b41b98073036e 0xd5c0b184fd0296 0xecc007822f04f6 0xdc02f838f074a))) (q (q (w 0x240e880650742 0x1ce0e6800100ae 0x13f4043c63506e5 0x54065809b82c6) (w 0xdc02f803300e6 0x240e880650742 0x1960e6800100ae 0x12627d81330091)) (q (w 0x584039c41909bd 0x6bc27d804900be 0x240e88001039a 0x13ec039404980ca) (w 0x1441ab809a80cb 0x401981cd00ca 0x21a028c05f0012 0x1440af806586b6)))) (q (q (q (w 0x401981cd00be 0xec436840518012 0xe840248295036a 0x7440e68057006e) (w 0x12600080510012 0xe840248065079d 0xcc0e68051006e 0x15c00481d10002)) (q (w 0x340088014806f 0x12631a8032802b 0x2ca41ad804f1579 0xc4212404f89fa) (w 0x202018c16709be 0x13c00a80310072 0x73427e835b1652 0x401b810900ae))) (q (q (w 0x7da000c00903a2 0x404340158866 0x332000c0090066 0x52a004c0d508ae) (w 0x1edc15c840d0286 0x1d1c3b28001039a 0x6bc27d82b88063 0x434487650062)) (q (w 0xc600082b904ae 0x4dc00683f313d1 0x33a006c0850106 0x444006803798e2) (w 0xc4127816102ce 0x1a242068133008a 0xc600081cd0572 0x10340e68045006d)))))) (q (q (q (q (q (w 0xde00082b90002 0x3201cc0010571 0x93c0b381610222 0xe4099840d008a) (w 0x1a2400081cd006e 0x318c466400d8002 0xcc31f8047006f 0x33c09980310622)) (q (w 0x52c04281cd008a 0x34000840d0d12 0x1032006c0010572 0x11415c40318002) (w 0x16e2018c0010062 0x96411484550b16 0x4dc004824f02ce 0x5840888c7107ba))) (q (q (w 0x1a2415c80310266 0x734000840d001a 0x13f431884ae8013 0xe61fb80370063) (w 0x22022c631006d 0xe600082b90072 0x415c813309c1 0xae40188008809f)) (q (w 0x128c02340318002 0x2c018803709ee 0x4cc0048039009e 0x1eda005c0010572) (w 0x12bc0d5800b0c5e 0x2427b813f09fa 0x26000800d0572 0x2e24c81890a39)))) (q (q (q (w 0x240058c0d00f5 0x1c72005c0010d12 0x2403d818d041e 0x3600580010d12) (w 0x4240d7814b0b65 0x2c29f800d0262 0x420686890572 0x62420380b28017)) (q (w 0xae400781310932 0x2352006c0010d12 0x10dc03d400f82aa 0x2c0008009001a) (w 0x6ec08780c0801b 0xaba018c07d0152 0xe629f81af009a 0xe40dc831b0531))) (q (q (w 0x1ec084849901f6 0xae400481cd086e 0x198c000840d0d12 0x6340c4807a8073) (w 0x1a24005800d0072 0xa2005c0090002 0x111c251400d936a 0xe61ef845308ae)) (q (w 0x13e1d483a70021 0xa22028c62f008d 0x15e00082b909fa 0x4dc23f85cd0385) (w 0x444054405f88aa 0x19b2032c22304ba 0x2a4018806d028e 0x19423f84530342))))) (q (q (q (q (w 0x1f415c81cd044e 0x1ec0a2840d0d12 0x12bc02f813109ae 0xfec01980570092) (w 0x1a2420684130012 0x128a018c0010572 0x11fc1ef803901ee 0xc426e8047045a)) (q (w 0xae40e68049095e 0x104c00483fb0d12 0x4005803300ae 0x12bc27e87228063) (w 0x415c86350c76 0xcc01881cf0073 0xc600086890826 0x13f402bc049095d))) (q (q (w 0x136202fc0010572 0xca032c63b0922 0x3024272401f803e 0x8f2039c2a90192) (w 0x115403882b30a46 0x1340a3847f036e 0x28403980cd0096 0x1a2403e82b9039a)) (q (w 0xcbc28d4081881a 0xb044b886ed077a 0x20e5a386b1120a 0x2ba038c0710f59) (w 0x78446780830102 0xe4257800f0c02 0x185402c863501a2 0xcc432800b0ed6)))) (q (q (q (w 0x40c004807b003e 0x17c26c84df0232 0xcc03280310002 0x137a00fc03100be) (w 0xc402f801f0262 0x137200fc0010572 0x4dc22981b701ee 0x7343e785b3018a)) (q (w 0x17da018c1090262 0x7c00483fb0c06 0x6ac0db84fd09f6 0x4240e6814b08ae) (w 0x138400086890572 0x6ac22b81b701ee 0x4c408480310296 0x103434482b9039a))) (q (q (w 0x13f430140318002 0x23b202cc0010572 0x7c11180590382 0xae427e84fb081a) (w 0x180c36c40598002 0x52c22a805907f6 0xae427d84fd027e 0x1660008009003e)) (q (w 0x1b6402fc00101d9 0xfec09b844b08aa 0x196004801f0826 0x4dc03484550db1) (w 0x1cc066804d028e 0x2d1c0e580af011a 0x14ac63987290d72 0x7344d18039001e))))))))) (q (q (q (q (q (q (q (q (w 0x21dc432876b0206 0x1f400f87d50416 0x1a24004803100f6 0x415c8033081a) (w 0x137c08c800b007a 0x19402c84d9090e 0x4019810300ba 0x2c02c80650c2a)) (q (w 0x29142f689a2801f 0x13dc02f803d0922 0xae4344801f001e 0xf2007c00b0002) (w 0x3dc36d401f841e 0x42424984dd026e 0x18fc01940318262 0x16e201cc001006e))) (q (q (w 0x6d41908013051a 0x13740b1804b01ee 0x42409881cd0f9e 0x1164226803d04ae) (w 0x2c0008137010a 0x13ec2d940138926 0x12bc31785f680b3 0x21401881b709fa)) (q (w 0x73402c81370026 0xe424981310002 0x1a24000840d0212 0x2c00f40138002) (w 0x6dc05a8070803f 0x1ec03e8039039a 0x103434480090026 0xc6107801f0002)))) (q (q (q (w 0x33c037806d0f59 0xe400781cd028e 0x24009807b00fa 0x1a24018820f081a) (w 0x9640b340598002 0x34a02fc04b01ae 0x44060829b0e1e 0xfc409b805f009e)) (q (w 0x3c0e6805909be 0x4c03d807d0072 0x43c00f840d0012 0x434480310222) (w 0x4dc14b80de809f 0x34c025804d0022 0x13c345867f019e 0x7c018810f0222))) (q (q (w 0x1a24206807b00fa 0x2c0048001039a 0x1eb2005c013001e 0xe4037806d0c5e) (w 0x4c03d84fd095e 0x7e000800b0012 0x7c067815100a1 0x103403d84af00fa)) (q (w 0x4c00584fd0d12 0x3c0048001039a 0x2e00082b90072 0x1343d0806f0ef5) (w 0x28fc10281af00f6 0x63c24b81050c0a 0x1a2415c8009039a 0x3e0058001081a))))) (q (q (q (q (w 0x62c03e803d0375 0x8e2009c00b039a 0x1ec2f381870212 0x1a2415c800b0012) (w 0x1fc02240098002 0x33c03c828b095e 0xda00fc40d039a 0x1bc018c7ad0c7e)) (q (w 0xcc03e814b003e 0x12c1cd803d0cba 0x4c1cb83930022 0xed420682b9001e) (w 0x2413c80010d12 0x10d401840118016 0x2401982790022 0x4c1b680010016))) (q (q (w 0x1a24004840d001e 0x1972008c00b0002 0xae40088111007a 0x1a24004800b001e) (w 0x182a000c20f0002 0xc9441b40098b9e 0x166c0a7400b8d22 0xf02007c7230f76)) (q (w 0x1e6c021401186fe 0x7e48a88b88027 0x11f2018c63b1089 0x211c41d87b10a5a) (w 0xde02a864117e2 0x269201cc119008d 0x214c32983830d42 0x6a40098aa51346)))) (q (q (q (w 0x1163288057017a 0x4b4025c04700a9 0x100c0a0404d8232 0xdfc1be89d717be) (w 0x26dc2e986b501c2 0x1e1c49a82cd08ee 0x13e40c81850676 0x1792022c04516f1)) (q (w 0x1da028c47304fe 0x10a403e827713f2 0x126c04b87050cea 0x1e6c0178695090e) (w 0x29b429684e30d52 0x61449f89a515fe 0xd84057804d154a 0x11cc2b88853009e))) (q (q (w 0x13e552897d134a 0x193403082a304c1 0x149c294864b09da 0x243c57f8a6d120a) (w 0x21243f88039030a 0x2a94239804f0c6a 0x19444d2897d127e 0xe64d180450352)) (q (w 0xe40f080011325 0x1140248880808b 0x14cc2ac40398072 0x534175404588da) (w 0x1141a486870093 0x30340b281f6809f 0x443a5805080af 0x3c449f40118dda)))))) (q (q (q (q (q (w 0xe60d4879b0072 0x182424a85f70289 0x540f740598f36 0xb200ac18d0a3e) (w 0x72202fc2070412 0xa0c40840658252 0xb340f8406983fa 0x16fc05c83be80db)) (q (w 0x1ce01c88ec80e3 0x66407589e50d21 0x3f452787ef0b96 0x2bc4f986ce80ef) (w 0x684126837b04ce 0x120415a8bb3044a 0x10c4a78bff0892 0x8430340438b92))) (q (q (w 0x1540218077090a 0x1cc2ca863b0c72 0x6c430f82228087 0x2a03bc5c9129e) (w 0xac42e582750332 0x3e2005c0fd0fde 0x13d411684dd0232 0x154005846b0446)) (q (w 0x165403b863b0c72 0x2792005c04300e6 0x274c52786910076 0x10e2ca83a30126) (w 0x2a6454685cd0481 0x1e6c3e0811504d6 0xa9203cc59500c6 0x2c03c407b8632)))) (q (q (q (w 0x187c09b400b80e6 0xa1433b844d00fb 0xbc45d08293052e 0x71a03fc59b0b3a) (w 0x18ec48286d5066e 0x197c19e83c30dda 0x1fe03982b500fe 0x7a408c8aff0419)) (q (w 0x19dc5e685cf0966 0x14940e78173172a 0x2041158aba8103 0x8d403780a48103) (w 0xd7c2bd82b30b72 0x8845fc826f0ba2 0x166c00584ad0102 0x382037c0730b3a))) (q (q (w 0x281c4f9837903a6 0x196c19e806f015e 0x1624005807f095a 0x9cc0fa406f80e6) (w 0x15e42da85b7089a 0x187c09b86150b9e 0x16742cd806f0c42 0x211a037c0e700e6)) (q (w 0x18ec427877500da 0x49a036c33d0a4a 0x1dd442083370ed2 0xefc31d86ed109e) (w 0xdec0368a0280ff 0x4dc1f3833d00fe 0x197c00586e50c2a 0x1cc03786570c3e))))) (q (q (q (q (w 0x1cb405f406d81ce 0x18ec010406f930e 0x174a036c06d00ff 0x1dfc46a88cf0706) (w 0x2064308899003e 0xcdc42281e51075 0x20431d808390aa 0x1b600584ad00da)) (q (w 0x834040c63b155d 0x73c59d40858016 0x24e31d86d4810f 0x2d3424582fb01c9) (w 0x984047827d0202 0x4740158529053a 0xc2758099013a 0x21c3d8400389de))) (q (q (w 0x2cec3d8402b93d6 0x21e57f85250a5a 0x15f43f9826d0565 0x46400384df01b2) (w 0x23404c809d010e 0x8d455d82d10056 0x1fc4001879300d6 0x13142b886430c76)) (q (w 0x18ec424406b8b3a 0x15e454e8512811f 0x25ac26e84df090e 0x2d7c39781190b7e) (w 0x1624035891d14da 0x1fa40498031011e 0x36425a406b8dca 0x131408c800709ba)))) (q (q (q (w 0xac04c809d010e 0x18840208abb0272 0x18ec3f888450cae 0x28ec51183be800f) (w 0x295c39c808d0dee 0x1e4c00185cf123a 0x1c1ae82d504be 0x190c31d88450fe2)) (q (w 0x197c19e84c50ae2 0x1b9432b861f026e 0x1ac3f48093011e 0x1cc0368085037a) (w 0x8341db82ab0016 0xf0a001c0e700fe 0x18ec42a40078596 0x13744b58ac480d7))) (q (q (w 0x156408c80210e5e 0x14ac048863b00aa 0x1ac01881850df6 0xc10680810fd2) (w 0x1b1c42d40038016 0x1c8c00481988063 0x297c3908b2a8013 0x24dc48784610666)) (q (w 0x61423988f503ba 0x774026890e80d7 0x1ac452818500db 0xc655786470062) (w 0xa1a003c341000d 0x9f439f8213024a 0x1ae0bf831305ae 0x2bfa032c09d00c9))))))) (q (q (q (q (q (q (w 0x1c032806b009a 0x1ae44eb898f0306 0x1ce439987310dee 0x21a441d852b0ab2) (w 0x218c3fa886f10b6 0x1bec02540078ae2 0x12e07c88550232 0x19610d83330121)) (q (w 0x126c5d2827712e9 0x1a5c3388695026e 0xd8405781130f36 0x1940c28a6d09c6) (w 0x2294032885d009a 0x1c025806511ea 0x1e1fc80310c86 0x20145dc849b0711))) (q (q (w 0x19c409b8ba504ee 0x1e6c34b8047005e 0x23040398361015e 0x1c44b8bf1108a) (w 0x1e039800b0006 0x7c46a806d108d 0xfe400388611172 0xa7a001c0730006)) (q (w 0x17c42f985cb0b42 0x1ce435c8022800f 0x72005c72f0ed2 0x88c003401f8582) (w 0xc600189888047 0x1872011c2db0045 0x1db402e823b066e 0x2f9c0f382cf0046)))) (q (q (q (w 0x1cc00183b70822 0x8c449540238062 0x2f8411d83830a56 0x2f9c01e800917b2) (w 0xc4011876d0822 0xc5ed800300e6 0x97427c81768047 0x239403787528063)) (q (w 0x27c16087cd0bca 0x17a40d382688097 0x165403b405d892e 0x8042eb8b8a80cb) (w 0x1a4401d804106aa 0x18ec2ca8021167a 0x1c41004041876e 0xec1c1833d0c1a))) (q (q (w 0x8442a8691106e 0x1cc02083b70c76 0x158407f403b8fd2 0xee011803b0083) (w 0x4616680950021 0x174432d81a51729 0xbfc1f1848f0986 0x53c09b81910c3e)) (q (w 0x8240bc8aba80d7 0x7ac4fe8b97164e 0x53c03585cf0862 0x7aa036c63b0042) (w 0x18845bf82410ba2 0xfc432b858502ea 0x841db806d0b36 0x2b1c035406d8c76))))) (q (q (q (q (w 0x5341a7406b94ca 0x29b417b8b4d0d0a 0xb2c0b8821100c2 0x84036806a80c3) (w 0x1982035c0730c76 0x1ac011406d8c42 0x1ae011804101ce 0x12f42cb8c5b0411)) (q (w 0x123c05884dd1506 0x1de2cd813680e3 0xbb2038c0710c0e 0x8240b580a3058a) (w 0x1ec40d7801503ee 0xb1c08c80f300c2 0x31bc26f84d9056a 0x181c2c4857b0af2))) (q (q (w 0xf641ef843b0862 0x1fc4424864300e2 0x21541c1884f0042 0x2abc00887751076) (w 0x21043f88021109e 0x5632185711076 0x303c20585310009 0x2c01389770b82)) (q (w 0x27c02582c10a2e 0x22a002c383098a 0x28fc02981af08fe 0x23407781310a3e) (w 0x60424c81d909ba 0x2b1c4ae819f184e 0x1dd400280af002a 0x21544278aaf0022)))) (q (q (q (w 0x210441d87f10042 0x1ac01d80230c86 0x39c31d80730ae2 0x8a002c0230082) (w 0x1c9a008c00505a6 0x10a00ac5950ece 0x141db80150f36 0x37200ac01100e6)) (q (w 0x14f412a87b1067a 0x2c3403a40278a82 0x9c02d860b06f6 0x1ce439986f713ae) (w 0x3e00784e30976 0x303c3068a2f0e61 0x147a013c52503ae 0xa4201dc7910bee))) (q (q (w 0x60411b81370862 0x164013803b093a 0x21541c1884f184e 0x213c007895d1076) (w 0x122426480af1076 0x1e6c4208aaf00aa 0x4402a80150c82 0x3e03980050046)) (q (w 0x2f22008c03517cd 0x1e6c34a83b309ae 0x15fa00ac047005e 0x11c3cd830309aa) (w 0x190402a4015802a 0x162432a4015802a 0xa42df83e70bbe 0xecc1d280af0cf6)))))) (q (q (q (q (q (w 0x14ec4eb87150d52 0x71457f86b5073e 0x237402689a508e6 0x18d44be80b716f2) (w 0x1ea00ac015017a 0xfb42358aaf09c6 0x2114423885501f2 0x243c482872f07f2)) (q (w 0x1d3a013c83b108a 0xbc02381210766 0x1c345e4403b8f36 0x4c1d98aaf015e) (w 0x24fc017879b0076 0x243c35a8715004e 0x20ec4208845108e 0x21541d281f2804f))) (q (q (w 0xdc09186fb06b6 0x2114423804700aa 0x5401381191076 0xdc023893e806f) (w 0x5600a80270232 0x7e442740278c76 0x8442a822d0a56 0x341dd4037890e)) (q (w 0xf1c55783b3015e 0x137426f83e7006e 0x360108841108a 0x11d42ca8ad30ee9) (w 0xde420846b155e 0x27c015806d1715 0x14b43d883b3015e 0xdc07c8aff0a4a)))) (q (q (q (w 0x154372800d0232 0x840d48c070c72 0x211442086d51076 0x3600a8027108e) (w 0x3432082d300a9 0x15c3d840158c76 0x14940e3898b02d6 0x2c38c85590d72)) (q (w 0xecc05784c90052 0x210458a84df07ce 0x4640738027806e 0x6a4010883b001a) (w 0x4d2015c015108e 0x1c1c09c83ef002e 0x136413182430932 0x11941f38401087e))) (q (q (w 0x156c38a84a90052 0x133c00586b50ab2 0x9c1d980af0992 0x21040068571098a) (w 0x190c010883b1092 0x5442381a9006e 0x24fa005c0e70056 0x3400a800b006a)) (q (w 0x2bc2648488802f 0x15400b80370766 0x211c420800b006a 0xca005c00d002a) (w 0x3600083e10c82 0x4063400b8016 0x5e0058988802b 0x8ea013c00b01a1))))) (q (q (q (q (w 0x132401e81e50012 0xd44768845155e 0x9c423801717ce 0x5e00583b3015e) (w 0x2c00b800117cd 0x11ac1118082802f 0x2241e382a7000e 0x9c4c4803511da)) (q (w 0x2c5f3800b002e 0x2f9a003c00b17b6 0x600380010016 0x1042003c5a1025d) (w 0x8ca000c0010016 0x4324400b8932 0x5e10482028003 0x2cca013c2a10d7d))) (q (q (w 0xa845e4402b8542 0xee1508b50806f 0x1e8a020c2a104a1 0xb2405740438542) (w 0x14e150816c8097 0x1562cd807d0cb5 0x26004805d0079 0x88c16f80070be5)) (q (w 0x34401c8998800f 0x15432f40398002 0x1904186403d8366 0x15e2ce854280ab) (w 0x1c202cc2c10bc1 0xd5413a405b8332 0x1760d9869116c6 0x17427e83df0c0d)))) (q (q (q (w 0x16fc095405d8b2a 0x215c007886080c3 0x12c4c1406b8002 0x220c362809110ea) (w 0x12c02a406d90ee 0x1b400180d10c76 0x13401c83f90002 0x34431d860100d6)) (q (w 0x260c07888748007 0x21dc44186c50122 0xd8444c404b8002 0xc025800f119e) (w 0x4300804d00d6 0x18ec3cd803907f2 0x1ea001c01501a2 0x17b413581370826))) (q (q (w 0x18c01f8655022a 0x18ec3cd80030b2a 0x2a001c0d10072 0x6640cd400b89fa) (w 0x175459e8253007a 0x1604020803b0086 0x1442340158b2a 0xc000883d0fa2)) (q (w 0x8c0078010800b 0x441e87d1108e 0xca000c0050006 0x122000c0010006) (w 0xd8c0004003808a 0x3e1d88000800b 0x2008c1a30001 0x9e4000402384e2)))))))) (q (q (q (q (q (w 0xe62f380008067 0x201dc1070001 0x2a2c000403d952e 0x10e61b80008083) (w 0x2002c0050159 0x19e40004045872a 0x600c80008093 0xc3442e800517e1)) (q (w 0x661ae80a6800b 0x12e0ff80690ff1 0x24141408051108d 0x15c426789550176) (w 0xb0405f87530c86 0x13600888490fe2 0x137c1f387e30051 0x1c64010804d0232))) (q (q (w 0x3c41e82c1017e 0x5ec00888490fe2 0x149454940299082 0x1dd4423867b0b72) (w 0x2cf401d80450452 0x172400a820100ca 0x21042648029109e 0x18ec3e880210022)) (q (w 0x1ec200ac1a91312 0x14d421485250082 0x1ce438c8375181e 0xb040378855108e) (w 0x211a014c83d1092 0x1ce401488450b1a 0x212441e82c100de 0x2104427800f10aa)))) (q (q (q (w 0x2a1c02d40298022 0xc34018802b045a 0x8400886390352 0x4f417084848057) (w 0x46c02e860701fa 0x6a4007830d0b2a 0x842b888470c72 0xa401588450bba)) (q (w 0x1f444c480110992 0xefa00ac0150c76 0xadc15d804f070e 0x1bb439780218006) (w 0x159402c88da8053 0x83c00a402b8ac6 0xfe40048be6802b 0xfc401b4009802a))) (q (q (w 0xc600a80110f36 0x1e6c02380490269 0x2400a88ed0077 0x10401788ec8083) (w 0x2449f80150012 0xee017803a8013 0x21c43cb86c500cd 0x1904264404190ee)) (q (w 0x48c18682c1138a 0x27144828028809b 0x204447a884f169e 0x233c44f87a511b6) (w 0x48c186804d0d5a 0x275c0308522809b 0x7f41338281061e 0x273405d89550d6a))))) (q (q (q (q (w 0x15c400a809f099e 0x2102027c0110582 0x38a028c7990686 0x1040268051009e) (w 0xc3430080090022 0xae400a803b0246 0x1044e980268083 0xec3cd80110c86)) (q (w 0x5401d893f002a 0xa442cd82e4804f 0xa01dc05700a6 0x2f6c5d58025804a) (w 0x1bb41608bd90476 0xfac49686f512be 0x246c4eb804b0056 0x2f5c49686ed0de6))) (q (q (w 0xae400880270012 0x72015c0150002 0x1c5c5ed884d155e 0x5400082c1013e) (w 0x1f4200ec0510022 0x74020c78d0686 0xae4013802b17ae 0x1e4c0108854803b)) (q (w 0xa2010c849108e 0x8ec5ed8bab11ae 0x1cbc39680210c7e 0x1ad448286d30dda) (w 0x8604f89c5099e 0xad415f80070ee9 0x1ce401240078022 0x1c1e1806f0dda)))) (q (q (w 0x79c08f87f11092 0x23b411d8bdb1756 0x4400a809f0042 0x2552010c64917b2) (w 0x155c001813b070e 0x1db4037852b0e72 0x1fc44248035000e 0x2f6c5d583430696)) (q (w 0x54008809f0476 0x1440f38041069a 0x5400e8021069a 0x240138bd70572) (w 0x1c02717ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131955824672880),(1,1573016),(2,1135026967227662368),(5,1121516718168154259),(6,33),(7,193),(8,46),(9,1139543212379816050),(10,115),(11,9150666051473898553478),(12,1121528812796190873),(13,170157800778035604002375252347094693044241),(15,34155954793723863614480398),(17,1417387),(22,1017933926738837618),(23,127008022519922),(24,127008023060614),(25,1400971),(27,1040455772025176111),(28,98415552807026),(29,616563963369116849031686799407),(30,14698561675),(31,136905574072434),(33,15168258187),(34,139103456174248),(35,127008022642802),(36,124259243548786),(41,1044962118418186287),(43,1121523315976618153),(47,8080642258478279213170),(59,1121524415823773900),(60,1121528813870334066),(155,14228750536),(190,139104395853993),(192,1135039057291722886),(213,14832836817),(243,1121522765482598514),(250,98967590625448),(271,69823546729544850863652978),(273,132505379938449),(285,16913318012),(292,9335174016363585175666),(327,1085494518487900274),(328,1121520565586559090),(353,1121520566727778418),(380,1121528812594897041),(389,139104932872306),(396,1121528812863619241),(432,34155069282441135797829663),(501,1884190),(508,139104932913266),(587,120410953375858),(612,3624263695),(639,9187464955233519591538),(650,23878683261842879380979743),(749,9298240001319628275884),(758,136905641074802),(768,15503081502),(773,1139547610761887858),(779,1139534964968824946),(798,23879015370789649801011222),(802,15436218384),(804,30),(808,16644784218),(809,16913465468),(843,1121523315238314098),(870,136904365744242),(875,990912329042026610),(900,1139547609419292786),(915,1044962121505898610),(950,15436824666),(960,1139547610761625714),(973,15504007282),(985,9150670508343744839794),(1007,1121515066619011186),(1111,126456722620471),(1142,2031846),(1183,2031830),(1214,2031694),(1231,1035926881885814886),(1234,2031712),(1346,1135039062661112010),(1367,131947905556534),(1457,1121523315305160857),(1468,16644964464),(1477,98967590600758),(1490,15168282794),(1515,15436611648),(1516,1884238),(1517,1884256),(1522,2535581004225146087821917471105046),(1523,1884374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x7d41ec859d0e4d 0x1e6c36680230bb6 0xe0078002800f 0xa3c10f844d1509) (w 0xb0c00184fd0dae 0xb0c01d80150f36 0x543cd801107f2 0xbc01e80388013)) (q (w 0x543cd8497005a 0x1e02004c009127e 0x1c2412480450ba2 0x7600180150fbe) (w 0x125c005803d00bd 0x2e00a800309fe 0xbe411183191715 0x240058be68043))) (q (q (w 0x2c00488ec8017 0x60421a82908013 0xbc0248b63026e 0x1e6c00184fd0d2e) (w 0x1dc029400b802a 0x440038057174a 0x1e6c01f85ed0016 0x1e004801507f2)) (q (w 0xc2c00e84fd17cd 0x2e0038003002a 0x44457836117b1 0x7a011c0150002) (w 0x2104264884d155e 0x45ed8023107a 0x141f58011002a 0x600580070012)))) (q (q (q (w 0x5c09b80331749 0xbc02486170062 0x18f2002c0150f36 0x2f9432940078852) (w 0x11c002811912fa 0x24fc4d28b790ca2 0x2400a80110c02 0x600088ed0002)) (q (w 0x7402281ab02f9 0x5418587810c16 0x5400940058b92 0x4004800511da) (w 0x2e00a8078800b 0xafc4cf82f90c89 0x6400885150c7e 0xc5f384fd0fbe))) (q (q (w 0x11d400d4013802a 0x1fc442480210c8a 0x13f40f387df0026 0x2f6c3b6823b17b2) (w 0x540088bd717ce 0x400580050006 0x2400583eb0012 0x1c02140038002)) (q (w 0x46401b87b307ce 0x25f4023802f0092 0xc0008011127e 0xc47680150f36) (w 0x7800d0c92 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h79 h91 h95 h97 h103 h112 h117 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3996,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),Z2948⟩,⟨⟨Z282,Z4077,Z282,Z282⟩,(R u18 Z1081 18),(R (R Z2059 u103 103) u112 112),Z3319⟩,⟨Z462,Z1271,Z2269,Z3639⟩,⟨Z632,Z1503,(R (R Z2642 u119 119) u123 123),Z3912⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4018,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z910 82),(R u98 Z1839 98),Z3004⟩,⟨⟨Z329,(R Z4111 u103 103),Z329,Z329⟩,Z1129,(R Z2114 u97 97),Z3424⟩,⟨Z519,(R u82 Z1325 82),(R (R Z2326 u111 111) u125 125),Z3733⟩,⟨Z695,Z1540,Z2690,Z3933⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z4038 u91 91) u103 103),(R Z164 u2 2),(R Z164 u2 2)⟩,Z970,(R u34 Z1911 34),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z389,Z4129,Z389,Z389⟩,Z1191,(R u98 Z2163 98),Z3493⟩,⟨Z586,Z1399,Z2365,Z3800⟩,⟨Z735,(R (R Z1630 u31 31) u64 64),Z2767,Z3955⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4056 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1011 82),Z1962,(R Z3123 u128 128)⟩,⟨⟨(R u1 Z417 1),Z4148,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1224,(R (R Z2222 u111 111) u123 123),Z3589⟩,⟨Z613,(R Z1442 u91 91),(R Z2538 u97 97),Z3874⟩,⟨Z787,(R u98 Z1740 98),(R (R Z2881 u55 55) u64 64),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4000 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1812 34),(R Z2962 u123 123)⟩,⟨⟨(R Z296 u66 66),Z4083,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1094 18),Z2070,Z3333⟩,⟨Z486,(R Z1287 u91 91),Z2276,Z3651⟩,⟨Z651,Z1515,Z2647,Z3917⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4023,(R u1 Z104 1),(R u1 Z104 1)⟩,Z917,Z1852,Z3015⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4115 u112 112),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),Z3452⟩,⟨Z529,(R u82 Z1332 82),Z2331,Z3741⟩,⟨Z706,Z1546,Z2696,Z3938⟩⟩,⟨⟨⟨Z176,(R Z4042 u91 91),Z176,Z176⟩,(R u18 Z981 18),(R u34 Z1923 34),(R u59 Z3075 59)⟩,⟨⟨Z398,(R Z4133 u112 112),Z398,Z398⟩,Z1199,(R u59 Z2178 59),Z3521⟩,⟨Z594,Z1406,(R Z2377 u112 112),Z3823⟩,⟨(R (R Z749 u31 31) u47 47),(R u95 Z1637 95),(R u117 Z2781 117),Z3960⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4061,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1025,(R (R Z1984 u47 47) u55 55),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1228,Z2233,Z3604⟩,⟨Z617,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3881⟩,⟨Z793,Z1752,Z2898,(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4009,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z894 18),Z1824,Z2989⟩,⟨⟨Z305,Z4097,Z305,Z305⟩,(R u82 Z1109 82),Z2093,Z3352⟩,⟨Z498,(R u18 Z1302 18),(R (R Z2300 u47 47) u61 61),Z3680⟩,⟨Z664,Z1530,Z2665,Z3922⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,Z941,(R u117 Z1886 117),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z362,Z4120,Z362,Z362⟩,(R u95 Z1166 95),(R u98 Z2145 98),Z3462⟩,⟨Z542,(R u59 Z1350 59),Z2341,Z3759⟩,⟨Z716,(R u127 (R u95 Z1583 95) 127),(R u117 Z2733 117),(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4047 u91 91),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z997 82),(R u98 Z1938 98),Z3112⟩,⟨⟨Z402,(R Z4138 u112 112),Z402,Z402⟩,Z1211,Z2198,Z3538⟩,⟨Z600,Z1432,Z2450,Z3831⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),(R u117 Z2788 117),(R (R Z3964 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4067 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u117 Z1058 117),Z2017,Z3222⟩,⟨⟨(R u65 Z446 65),Z4162,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1234,Z2242,Z3616⟩,⟨Z621,(R u95 Z1476 95),Z2594,Z3899⟩,⟨Z797,Z1780,(R (R Z2909 u119 119) u128 128),(R Z3983 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4013,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z903 82),(R u98 Z1829 98),Z2997⟩,⟨⟨Z315,(R (R Z4105 u103 103) u112 112),Z315,Z315⟩,(R u82 Z1119 82),Z2103,Z3397⟩,⟨Z512,(R u82 Z1316 82),Z2311,Z3688⟩,⟨Z671,Z1535,Z2680,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4033,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z964 u91 91),(R (R Z1900 u97 97) u103 103),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z382,(R Z4124 u112 112),Z382,Z382⟩,Z1186,(R u98 Z2157 98),Z3467⟩,⟨Z565,(R u59 Z1361 59),Z2361,Z3764⟩,⟨Z720,Z1606,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3950⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4051,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1007 82),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,Z1217,(R (R Z2217 u111 111) u123 123),Z3553⟩,⟨Z606,Z1438,(R (R Z2459 u47 47) u64 64),Z3861⟩,⟨Z783,(R u98 Z1735 98),Z2795,(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z247,Z4072,Z247,Z247⟩,(R u117 Z1069 117),Z2031,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4166,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1248,Z2257,Z3620⟩,⟨Z626,(R Z1498 u125 125),Z2623,Z3903⟩,⟨Z820,(R (R Z1794 u97 97) u103 103),(R u59 Z2915 59),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3997,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z287,Z4078,Z287,Z287⟩,(R u18 Z1087 18),(R (R Z2061 u103 103) u112 112),Z3325⟩,⟨Z471,Z1280,(R Z2270 u112 112),Z3641⟩,⟨Z633,Z1504,(R Z2644 u123 123),Z3914⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4019,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z912 82),(R u98 Z1840 98),Z3007⟩,⟨⟨Z332,(R Z4112 u103 103),Z332,Z332⟩,(R (R Z1151 u31 31) u55 55),(R Z2115 u97 97),Z3434⟩,⟨Z522,(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3735⟩,⟨Z701,Z1541,Z2691,Z3934⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4039 u91 91),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z971 18),(R u34 Z1917 34),Z3071⟩,⟨⟨Z391,Z4130,Z391,Z391⟩,Z1192,Z2166,Z3495⟩,⟨Z588,Z1400,Z2374,Z3810⟩,⟨(R Z746 u47 47),(R (R Z1631 u31 31) u64 64),Z2768,Z3957⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4057,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1012 82),(R (R Z1979 u47 47) u55 55),Z3177⟩,⟨⟨(R u1 Z423 1),Z4150,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1225,Z2223,Z3591⟩,⟨Z614,Z1447,(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨Z789,(R u98 Z1742 98),(R (R Z2883 u55 55) u64 64),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z886 18),(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z298 u66 66),(R Z4085 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1103 82),Z2083,Z3335⟩,⟨Z489,Z1288,Z2285,Z3652⟩,⟨Z652,Z1516,Z2652,Z3918⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4024,(R u65 Z115 65),(R u65 Z115 65)⟩,Z922,Z1854,Z3016⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4116,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u95 Z1157 95),(R u34 Z2131 34),Z3456⟩,⟨Z530,(R u82 Z1334 82),Z2332,Z3745⟩,⟨Z713,Z1547,Z2697,Z3939⟩⟩,⟨⟨⟨Z184,(R Z4043 u91 91),Z184,Z184⟩,(R u18 Z982 18),(R u98 Z1932 98),(R u59 Z3081 59)⟩,⟨⟨Z399,(R Z4134 u112 112),Z399,Z399⟩,Z1200,(R u59 Z2180 59),Z3524⟩,⟨Z595,Z1411,(R Z2378 u112 112),Z3826⟩,⟨(R (R Z750 u31 31) u47 47),(R u95 Z1640 95),(R u117 Z2782 117),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4062,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1046 u53 53),Z2011,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1229,Z2236,Z3613⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3895⟩,⟨Z794,Z1763,Z2901,(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2992⟩,⟨⟨Z308,Z4099,Z308,Z308⟩,(R u82 Z1113 82),Z2094,Z3359⟩,⟨Z504,(R u18 Z1303 18),(R (R Z2302 u47 47) u61 61),Z3682⟩,⟨(R Z667 u79 79),Z1532,Z2671,(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4030,(R u65 Z125 65),(R u65 Z125 65)⟩,Z950,Z1887,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z377,Z4121,Z377,Z377⟩,(R Z1178 u119 119),(R u98 Z2148 98),Z3463⟩,⟨Z547,(R u59 Z1351 59),Z2343,Z3761⟩,⟨Z717,(R u127 (R u95 Z1588 95) 127),(R u117 Z2736 117),Z3945⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4048 u91 91),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z998 82),(R u98 Z1942 98),Z3113⟩,⟨⟨Z403,(R Z4139 u112 112),Z403,Z403⟩,Z1212,Z2200,Z3540⟩,⟨Z601,Z1433,(R (R Z2456 u47 47) u64 64),Z3832⟩,⟨Z780,(R u34 (R u1 Z1666 1) 34),(R u117 Z2789 117),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4068,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u117 Z1059 117),Z2019,Z3223⟩,⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,Z2247,Z3617⟩,⟨Z622,Z1478,(R u59 Z2602 59),Z3900⟩,⟨Z814,Z1781,(R (R Z2910 u119 119) u128 128),(R Z3984 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4014,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z906 82),(R u98 Z1836 98),Z2998⟩,⟨⟨Z317,(R Z4106 u103 103),Z317,Z317⟩,(R u82 Z1120 82),Z2106,Z3399⟩,⟨Z513,(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3697⟩,⟨Z677,Z1536,Z2681,Z3929⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4034 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z965 u91 91),Z1905,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z383,Z4125,Z383,Z383⟩,Z1187,(R u98 Z2158 98),Z3488⟩,⟨Z575,(R Z1362 u31 31),Z2362,Z3793⟩,⟨Z721,(R Z1627 u31 31),(R (R u117 Z2751 117) u125 125),Z3951⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4053 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1008 82),(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4145,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1218,(R Z2218 u111 111),Z3572⟩,⟨Z607,Z1439,(R (R Z2460 u47 47) u64 64),Z3866⟩,⟨Z784,(R u98 Z1736 98),Z2805,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4073,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1070,Z2053,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,Z1254,Z2258,Z3632⟩,⟨Z628,Z1500,Z2624,(R Z3906 u103 103)⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1795 u97 97) u103 103),(R u59 Z2916 59),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3998,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z288,(R Z4079 u103 103),Z288,Z288⟩,(R u18 Z1088 18),(R (R Z2062 u103 103) u112 112),Z3327⟩,⟨Z472,(R Z1282 u91 91),(R Z2271 u112 112),Z3642⟩,⟨Z634,Z1510,(R (R Z2645 u119 119) u123 123),Z3915⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4020,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z914 82),(R u98 Z1841 98),Z3010⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4113 u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R (R Z1153 u31 31) u55 55),Z2117,Z3439⟩,⟨Z524,(R u82 Z1329 82),Z2329,Z3738⟩,⟨Z703,Z1542,Z2693,Z3936⟩⟩,⟨⟨⟨Z172,(R Z4040 u91 91),Z172,Z172⟩,(R u18 Z972 18),(R u34 Z1918 34),(R u59 Z3073 59)⟩,⟨⟨Z392,Z4131,Z392,Z392⟩,Z1196,Z2170,Z3496⟩,⟨Z590,Z1401,Z2375,Z3813⟩,⟨(R (R Z747 u31 31) u47 47),(R u95 Z1633 95),(R Z2776 u53 53),Z3958⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4058,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1021,(R (R Z1982 u47 47) u55 55),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z429,Z4151,Z429,Z429⟩,Z1226,Z2229,Z3595⟩,⟨Z615,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3878⟩,⟨Z790,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2884 u55 55) u64 64),(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z887 18),(R u34 Z1814 34),Z2965⟩,⟨⟨Z300,Z4091,Z300,Z300⟩,(R u82 Z1107 82),Z2088,Z3337⟩,⟨Z491,(R u18 Z1290 18),(R (R Z2297 u47 47) u61 61),Z3661⟩,⟨Z653,Z1525,Z2653,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4025 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,Z934,Z1867,Z3017⟩,⟨⟨Z353,Z4117,Z353,Z353⟩,(R u95 Z1160 95),(R u34 Z2132 34),Z3458⟩,⟨Z531,Z1337,Z2333,Z3756⟩,⟨Z714,Z1548,Z2699,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z185,(R Z4044 u91 91),Z185,Z185⟩,(R u18 Z984 18),(R u98 Z1936 98),Z3091⟩,⟨⟨Z400,(R Z4135 u112 112),Z400,Z400⟩,Z1202,(R u59 Z2186 59),Z3525⟩,⟨Z597,Z1413,(R Z2379 u112 112),Z3829⟩,⟨Z777,Z1643,(R u117 Z2783 117),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4063,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1052,Z2013,Z3220⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1230,Z2240,Z3614⟩,⟨Z619,(R u95 Z1474 95),(R u98 (R u82 Z2586 82) 98),Z3896⟩,⟨Z795,Z1765,(R (R Z2906 u119 119) u128 128),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4011,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z901 82),(R u98 Z1827 98),Z2994⟩,⟨⟨Z309,(R Z4103 u103 103),Z309,Z309⟩,(R u82 Z1114 82),Z2096,Z3373⟩,⟨(R Z509 u66 66),(R u18 Z1305 18),Z2307,Z3684⟩,⟨(R Z668 u79 79),Z1533,Z2678,Z3924⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4031,(R u65 Z126 65),(R u65 Z126 65)⟩,Z953,(R u117 Z1888 117),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z378,Z4122,Z378,Z378⟩,Z1182,(R u98 Z2151 98),Z3464⟩,⟨(R (R Z559 u79 79) u91 91),(R u59 Z1356 59),Z2345,Z3762⟩,⟨Z718,(R u127 (R u95 Z1594 95) 127),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3946⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4049 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z999 82),(R u98 Z1943 98),Z3117⟩,⟨⟨Z404,(R Z4140 u112 112),Z404,Z404⟩,Z1214,Z2205,Z3542⟩,⟨Z603,Z1436,(R Z2457 u47 47),Z3848⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),Z2793,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4069,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u117 Z1064 117),Z2020,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4164,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1236,Z2252,Z3618⟩,⟨Z624,(R u95 Z1484 95),(R u59 Z2603 59),(R Z3901 u91 91)⟩,⟨Z815,Z1782,(R Z2911 u128 128),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4016,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z907 82),(R u98 Z1837 98),Z3001⟩,⟨⟨Z318,(R Z4108 u103 103),Z318,Z318⟩,(R u82 Z1121 82),Z2109,Z3405⟩,⟨Z517,(R u82 Z1322 82),(R Z2324 u111 111),Z3726⟩,⟨Z690,Z1538,Z2682,Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4035 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z967 u91 91),(R u34 Z1906 34),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z385,Z4126,Z385,Z385⟩,Z1189,(R u98 Z2160 98),Z3489⟩,⟨Z579,Z1394,Z2363,Z3794⟩,⟨Z722,(R (R Z1628 u31 31) u64 64),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4054,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R Z3121 u123 123)⟩,⟨⟨(R u1 Z411 1),Z4146,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1222,(R (R Z2219 u111 111) u123 123),Z3575⟩,⟨Z611,Z1440,(R Z2461 u64 64),Z3868⟩,⟨Z785,(R u98 Z1737 98),Z2859,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z275,Z4075,Z275,Z275⟩,Z1076,Z2056,Z3317⟩,⟨Z459,Z1259,Z2259,Z3633⟩,⟨Z630,Z1501,Z2630,Z3907⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R u59 Z2928 59),(R Z3994 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3999 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z293,Z4081,Z293,Z293⟩,(R u18 Z1089 18),Z2064,Z3328⟩,⟨(R Z483 u2 2),Z1286,(R Z2275 u112 112),Z3644⟩,⟨Z650,Z1513,(R (R Z2646 u119 119) u123 123),Z3916⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4022 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R Z916 u66 66) 82),Z1850,Z3012⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4114,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2119 34),Z3451⟩,⟨Z525,(R u82 Z1331 82),Z2330,Z3739⟩,⟨Z705,Z1545,Z2694,Z3937⟩⟩,⟨⟨⟨Z175,(R (R Z4041 u91 91) u112 112),Z175,Z175⟩,(R u18 Z974 18),(R u34 Z1922 34),(R u59 Z3074 59)⟩,⟨⟨Z395,Z4132,Z395,Z395⟩,Z1197,(R u59 Z2173 59),Z3498⟩,⟨Z593,Z1404,(R Z2376 u112 112),Z3816⟩,⟨(R (R Z748 u31 31) u47 47),(R u95 Z1634 95),(R Z2778 u53 53),Z3959⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4059,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1023,(R (R Z1983 u47 47) u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4152,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1227,Z2230,Z3596⟩,⟨Z616,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3879⟩,⟨Z792,Z1746,Z2897,(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z890 18),(R u34 Z1815 34),Z2972⟩,⟨⟨Z302,Z4095,Z302,Z302⟩,(R u82 Z1108 82),Z2091,Z3339⟩,⟨Z497,(R u18 Z1299 18),(R (R Z2299 u47 47) u61 61),Z3665⟩,⟨Z654,Z1529,Z2664,Z3921⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,Z935,(R Z1877 u53 53),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z361,Z4118,Z361,Z361⟩,Z1161,(R u34 Z2137 34),Z3460⟩,⟨Z536,(R u59 Z1345 59),Z2339,Z3758⟩,⟨Z715,Z1551,(R u117 Z2732 117),Z3942⟩⟩,⟨⟨⟨Z187,(R Z4046 u91 91),Z187,Z187⟩,(R u18 Z985 18),(R u98 Z1937 98),Z3111⟩,⟨⟨Z401,(R Z4137 u112 112),Z401,Z401⟩,Z1210,(R u59 Z2190 59),Z3536⟩,⟨Z599,Z1418,(R Z2381 u112 112),Z3830⟩,⟨Z778,(R Z1658 u128 128),(R u117 Z2787 117),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4064,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u117 Z1053 117),Z2016,Z3221⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1231,Z2241,Z3615⟩,⟨Z620,(R u95 Z1475 95),(R u98 (R u82 Z2587 82) 98),(R Z3897 u79 79)⟩,⟨Z796,Z1770,(R (R Z2907 u119 119) u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨Z88,Z4012,Z88,Z88⟩,(R u82 Z902 82),(R u98 Z1828 98),Z2995⟩,⟨⟨Z310,(R Z4104 u103 103),Z310,Z310⟩,(R u82 Z1115 82),Z2102,Z3395⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),Z2309,Z3686⟩,⟨(R Z670 u79 79),Z1534,Z2679,Z3925⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,Z962,(R u117 Z1898 117),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z380,Z4123,Z380,Z380⟩,Z1184,(R u98 Z2154 98),Z3465⟩,⟨(R (R Z564 u79 79) u91 91),(R u59 Z1357 59),Z2354,Z3763⟩,⟨Z719,(R u95 (R (R Z1600 u79 79) u91 91) 95),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4050,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1000 82),(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z405,Z4141,Z405,Z405⟩,Z1215,Z2211,Z3543⟩,⟨Z605,Z1437,(R (R Z2458 u47 47) u64 64),Z3854⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),Z2794,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z244,(R Z4070 u112 112),Z244,Z244⟩,(R u117 Z1065 117),Z2021,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1242,Z2253,Z3619⟩,⟨Z625,(R u95 Z1487 95),(R u59 Z2614 59),Z3902⟩,⟨Z817,Z1792,Z2912,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4017 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z909 82),(R u98 Z1838 98),Z3003⟩,⟨⟨Z320,(R Z4110 u103 103),Z320,Z320⟩,Z1126,(R Z2112 u97 97),Z3417⟩,⟨Z518,(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3730⟩,⟨Z694,Z1539,Z2683,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4036 u91 91),Z139,Z139⟩,(R Z969 u91 91),(R u34 Z1910 34),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z388,Z4127,Z388,Z388⟩,Z1190,(R u98 Z2161 98),Z3491⟩,⟨Z581,Z1395,Z2364,Z3799⟩,⟨Z723,(R (R Z1629 u31 31) u64 64),Z2753,Z3954⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4055,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1010 82),Z1955,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z415 1),Z4147,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1223,(R (R Z2221 u111 111) u123 123),Z3582⟩,⟨Z612,(R Z1441 u91 91),(R u117 Z2525 117),Z3873⟩,⟨Z786,(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z281,Z4076,Z281,Z281⟩,(R u18 Z1077 18),(R (R Z2058 u103 103) u112 112),Z3318⟩,⟨Z460,Z1268,Z2265,Z3635⟩,⟨Z631,Z1502,(R (R Z2641 u119 119) u123 123),(R Z3909 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2946,Z3995⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
