import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2573594 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131955757547606) (lf 90119) (lf 90119)) (lf 11879686315) (lf 936862535504150670) (lf 1693419988130136120)) (node (lf 113809185431691) (lf 133602945163411) (lf 9003002018649834406036) (lf 3244303)) (node (lf 963870386017198214) (lf 103916399648939) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 106113677893777) (lf 118211393151111) (lf 129758144512202) (lf 128653330300956))) (node (node (node (lf 13355835527) (lf 128658296356966) (lf 13355835527) (lf 13355835527)) (lf 1360112928808026126) (lf 123709085573325) (lf 942171)) (node (lf 97316510998665) (lf 12416622741) (lf 1777753) (lf 3457327)) (node (lf 7969822190145161576596) (lf 106115557187765) (lf 8265136760400524181660) (lf 3309941)) (node (lf 96218610196615) (lf 13490512009) (lf 1080994218401956012) (lf 2031736))) (node (node (lf 900812294652502150) (lf 62126769446957) (lf 8855446076609906933904) (lf 16980549821)) (node (lf 14161191059) (lf 828762948696850582) (lf 119311441764505) (lf 3547567)) (node (lf 1286173) (lf 9298023808193998979228) (lf 1892455) (lf 95667175669776)) (node (lf 7046897705) (lf 120410416439435) (lf 7852679267) (lf 136351656640566))) (node (node (lf 9887797121271134789642) (lf 132503030800529) (lf 1089990970819895442) (lf 1974465)) (node (lf 30238247673875) (lf 106115288719529) (lf 120410684874907) (lf 3539279)) (node (lf 8117414155484147122316) (lf 1679561) (lf 66527500755017) (lf 105563317338136)) (node (lf 102815948431499) (lf 13758980237) (lf 66528306159669) (lf 126456722931776)))) (node (node (node (node (lf 1204359) (lf 126458467762266) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 1712209) (lf 136905641238745)) (node (lf 113811198697611) (lf 1089973376486105234) (lf 1540279456911474710) (lf 3424537)) (node (lf 84628054252200188107210772) (lf 103366643826858) (lf 123709890977949) (lf 3359079)) (node (lf 1008911880453062800) (lf 1035941177416278150) (lf 1941613) (lf 1425454))) (node (node (node (lf 7305658333200028598407) (lf 138553901154406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 792729753094504590) (lf 132505178595529) (lf 745531)) (node (lf 6493974569610265067656) (lf 16443154581) (lf 66526963769431) (lf 3309875)) (node (lf 102814874558611) (lf 103916399665309) (lf 1585320401323098144) (lf 3424633)) (node (lf 127004935774343) (lf 15638143177) (lf 1657386792527724592) (lf 126455514972206))) (node (node (lf 5033517067) (lf 106114751783085) (lf 12470512453668838203410) (lf 139104664527069)) (node (lf 12013756563) (lf 35737953558581) (lf 136903762043081) (lf 3293509)) (node (lf 121506572230805) (lf 1441187618913452064) (lf 1612345848116068390) (lf 113259361976336)) (node (lf 15637749927) (lf 1053955576194228362) (lf 7718330419) (lf 119859250413626))) (node (node (lf 95118293082253) (lf 8855301943827497287824) (lf 7852433491) (lf 3227907)) (node (lf 47832446984199) (lf 136901614297241) (lf 120960977551514) (lf 3342675)) (node (lf 35736342732825) (lf 1630279) (lf 132506789404873) (lf 123155503644696)) (node (lf 129205167055019) (lf 15906611405) (lf 139104933028083) (lf 136352327729216)))) (node (node (node (node (lf 4764852231) (lf 136354072559706) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 62127843434569) (lf 16711884985)) (node (lf 927837190414786698) (lf 7852204085) (lf 119311441748119) (lf 3309861)) (node (lf 101715094462601) (lf 102816283967642) (lf 121510733389981) (lf 3539303)) (node (lf 1482925) (lf 7047028807) (lf 139104396091627) (lf 1687630))) (node (node (node (lf 110510650499207) (lf 138554169589866) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 132505178595473) (lf 8389566525)) (node (lf 7674638256168252850312) (lf 1396146674501828630) (lf 66526963769429) (lf 3506487)) (node (lf 120409073885339) (lf 139100906021021) (lf 15101272273) (lf 3539321)) (node (lf 127005875298439) (lf 1663051) (lf 16175177937) (lf 105565330604086))) (node (node (lf 13624254603) (lf 97318524493969) (lf 133605361361107) (lf 2072825)) (node (lf 86321931657363) (lf 66524816023607) (lf 136903761928345) (lf 3342663)) (node (lf 103914386137229) (lf 12953559217) (lf 127558852821190) (lf 128652524994576)) (node (lf 12416524425) (lf 6241755211) (lf 133605898215603) (lf 131953878499386))) (node (node (lf 918828891648401546) (lf 102816619602099) (lf 14832804051) (lf 3350935)) (node (lf 100615582834823) (lf 136902151184537) (lf 68725987057755) (lf 3490135)) (node (lf 53330676293661) (lf 12027736550504451858438) (lf 128108608430249) (lf 133051108442136)) (node (lf 1053937981860438154) (lf 1695823) (lf 139104664576181) (lf 126457662455886)))) (node (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 26941189316623) (lf 62128917192781) (lf 1024107)) (node (lf 82209907429036952849072140) (lf 12685058227) (lf 972895731106496662) (lf 3309867)) (node (lf 119309428007061) (lf 68723839311925) (lf 139103322218653) (lf 3457393)) (node (lf 56628540203047) (lf 5973286921) (lf 139104127639725) (lf 1884262))) (node (node (node (lf 92919001391241) (lf 136355683172466) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688745) (lf 132505178546321) (lf 68727329366077)) (node (lf 5570224147) (lf 100617327796375) (lf 53332287234073) (lf 3440961)) (node (lf 981870491076804746) (lf 139101174472861) (lf 133606435250403) (lf 3383707)) (node (lf 1035927981531652230) (lf 113813212455051) (lf 16175145137) (lf 123157516910646))) (node (node (lf 11476885643) (lf 132503030849681) (lf 133605092909203) (lf 2040049)) (node (lf 117108525703317) (lf 66524816023577) (lf 9150593986187708924056) (lf 3359055)) (node (lf 6936696433977169445004) (lf 12953460897) (lf 1908841) (lf 138548129792016)) (node (lf 1400875) (lf 6241755149) (lf 1099011914909499570) (lf 113262583201856))) (node (node (lf 43433863536651) (lf 133603213615283) (lf 16443449557) (lf 3547567)) (node (lf 118209782145159) (lf 9150449853405433495704) (lf 53332555767837) (lf 3375457)) (node (lf 53330676293649) (lf 127008023060679) (lf 1925227) (lf 113260167282716)) (node (lf 7315234859) (lf 114912858300559) (lf 1135043461982617780) (lf 136353267253326))))) (node (node (node (node (node (lf 155655) (lf 133055269191766) (lf 155655) (lf 155655)) (lf 12684992683) (lf 114363102478478) (lf 1693419987324829752)) (node (lf 96216999387271) (lf 133603213598867) (lf 1761367) (lf 3490065)) (node (lf 963870385950048390) (lf 103916399648923) (lf 123709890978005) (lf 3539297)) (node (lf 123705863938193) (lf 127007486173319) (lf 129758144512170) (lf 131951865233436))) (node (node (node (lf 11208417415) (lf 131956831289446) (lf 11208417415) (lf 11208417415)) (lf 97318524510351) (lf 132505178595533) (lf 942139)) (node (lf 114910844559501) (lf 16443187381) (lf 53332287348821) (lf 3506479)) (node (lf 7969822186296669536392) (lf 106115557187757) (lf 9298167940976408625308) (lf 3342709)) (node (lf 127005338443943) (lf 14564335817) (lf 1135039063399170220) (lf 2064508))) (node (node (lf 2885787659) (lf 35737416572945) (lf 8855446076609772716176) (lf 16980484317)) (node (lf 10403111059) (lf 101167352037526) (lf 123709622509769) (lf 3178821)) (node (lf 51131384569869) (lf 1581121) (lf 57731273252903) (lf 100065222246416)) (node (lf 11879653543) (lf 129206509461643) (lf 7852679251) (lf 105565599039546))) (node (node (lf 86321394720907) (lf 8855301943827497320616) (lf 1089990970954113170) (lf 1843393)) (node (lf 30238247673863) (lf 136902151184567) (lf 120960977617098) (lf 3211601)) (node (lf 8117414157133615890572) (lf 1745097) (lf 66528037642313) (lf 113259898847256)) (node (lf 129205167038635) (lf 14832771277) (lf 68727597867061) (lf 128655746220096)))) (node (node (node (node (lf 1204363) (lf 128657491050586) (lf 1204363) (lf 1204363)) (lf 11879686285) (lf 53331750412365) (lf 136905641238713)) (node (lf 113811198697607) (lf 1089973376620322962) (lf 1540279456911376406) (lf 3178789)) (node (lf 84122774184073) (lf 103366643826842) (lf 139103053766869) (lf 3424615)) (node (lf 160532187676712) (lf 1035945575462789254) (lf 68727060930637) (lf 1490998))) (node (node (node (lf 9740205152083657170950) (lf 131957099724906) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96768768688270) (lf 114912858284177) (lf 2072701)) (node (lf 7674566190327676371080) (lf 9002857885867424759956) (lf 53332287348761) (lf 3359031)) (node (lf 120407060603027) (lf 139100906021045) (lf 1585320401323032608) (lf 3449251)) (node (lf 100617059360903) (lf 14564270217) (lf 1657386792259289136) (lf 131953073193006))) (node (node (lf 9597722763) (lf 97318524526737) (lf 120410953392339) (lf 139104664395965)) (node (lf 14161240211) (lf 66524279136309) (lf 119311441666201) (lf 3342661)) (node (lf 121506572230797) (lf 1441187618913386528) (lf 1612345298024710182) (lf 119856431841296)) (node (lf 12416589993) (lf 1053962173263995018) (lf 134706483716307) (lf 123157785346106))) (node (node (lf 112710479126669) (lf 8855301943827363070096) (lf 7852466261) (lf 3285391)) (node (lf 10256632912558071889926) (lf 106115288703129) (lf 990912328639266970) (lf 3359063)) (node (lf 53328528777241) (lf 47834058006599) (lf 132506789404841) (lf 126454038577176)) (node (lf 129204361715851) (lf 14832738445) (lf 136905641320661) (lf 138551351017536)))) (node (node (node (node (lf 4764917767) (lf 138553095848026) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 62128917192783) (lf 136904835801273)) (node (lf 927837190414786694) (lf 7852236853) (lf 119311441649815) (lf 3326245)) (node (lf 119307817394325) (lf 1548349) (lf 139103053766813) (lf 3244397)) (node (lf 12081004712) (lf 5973352521) (lf 132507057873101) (lf 1753174))) (node (node (node (lf 92919001325703) (lf 133057014022256) (lf 92919001325703) (lf 92919001325703)) (lf 35737416622125) (lf 123709085556881) (lf 8389501021)) (node (lf 7674638256168252833928) (lf 1396146674501730326) (lf 53332287332377) (lf 3522871)) (node (lf 120409073868947) (lf 106115557138589) (lf 1013430876934635680) (lf 3187075)) (node (lf 819750800968704134) (lf 12175328519691929477130) (lf 16175177905) (lf 113261912113206))) (node (node (lf 10403045515) (lf 132503030849705) (lf 133604958691475) (lf 2072817)) (node (lf 99516071190675) (lf 66524279136297) (lf 9150593986187843240136) (lf 3162443)) (node (lf 121506572181645) (lf 12953559201) (lf 127558852821158) (lf 131951059927056)) (node (lf 15637881001) (lf 6241787981) (lf 134156727894226) (lf 133053390143546))) (node (node (lf 918828892453707914) (lf 100617462112403) (lf 16443416787) (lf 3449251)) (node (lf 118207768879239) (lf 136901614182553) (lf 53332555816989) (lf 3539287)) (node (lf 35736342700049) (lf 118211393167559) (lf 1117024664621465800) (lf 136349643374616)) (node (lf 1053944578930204810) (lf 1504246261309063238) (lf 134706483601589) (lf 128656685744206)))) (node (node (node (node (lf 13355786375) (lf 133055940280416) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417126) (lf 62128917192777) (lf 1024091)) (node (lf 82209907429036952849072136) (lf 12148170901) (lf 118761685926038) (lf 3326251)) (node (lf 119309428007049) (lf 35738221912093) (lf 139103053717661) (lf 3482023)) (node (lf 56628003266567) (lf 14027399367) (lf 130307900154029) (lf 1917034))) (node (node (node (lf 110511187435657) (lf 138554706460786) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622097) (lf 8855446076609906966728) (lf 14020088509751603462204)) (node (lf 10134659219) (lf 828762948696850582) (lf 66526963769369) (lf 3473729)) (node (lf 981886983818403986) (lf 139100905906333) (lf 15705358563) (lf 83572547584016)) (node (lf 3288670247) (lf 129207314784459) (lf 16174948529) (lf 126456051843126))) (node (node (lf 13624369291) (lf 106114751766673) (lf 133605361344659) (lf 2040033)) (node (lf 954862087250813074) (lf 106115288719541) (lf 1794139) (lf 3440975)) (node (lf 8117288054694580748428) (lf 869298094524989600) (lf 66528037642343) (lf 1245208)) (node (lf 10994736881380184383498) (lf 14027432139) (lf 133605831098546) (lf 117660629778496))) (node (node (lf 43433863536647) (lf 133602810945683) (lf 14564368533) (lf 3383707)) (node (lf 819738705199775878) (lf 9150449853405299277976) (lf 68725987057741) (lf 3440993)) (node (lf 88521223381137) (lf 118210990497927) (lf 130307900334251) (lf 119857237147676)) (node (lf 4094042157) (lf 114912858267791) (lf 2039929) (lf 138552290541646))))) (node (node (node (node (node (lf 141838208024582) (lf 136353804124246) (lf 141838208024582) (lf 141838208024582)) (lf 11611234445) (lf 114363102445710) (lf 13872496542763149099064)) (node (lf 113809185431687) (lf 837769598330101906) (lf 1540279456911474758) (lf 3522833)) (node (lf 1253401) (lf 103916399583387) (lf 123709890977997) (lf 3309923)) (node (lf 106113677861009) (lf 127008023044231) (lf 129758144315562) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 133056342933606) (lf 13355901063) (lf 13355901063)) (lf 792729753094504590) (lf 114912858316945) (lf 876635)) (node (lf 114910844559497) (lf 12685058197) (lf 66526426882133) (lf 3522863)) (node (lf 7969822190145161576584) (lf 106115557187741) (lf 1843297) (lf 3252619)) (node (lf 100616656707719) (lf 15638077641) (lf 1657386792527921232) (lf 105564793733166))) (node (node (lf 2885804043) (lf 62126769446953) (lf 1728595) (lf 16980484285)) (node (lf 12013723795) (lf 100617260679318) (lf 136904298930391) (lf 3195205)) (node (lf 121506840682651) (lf 35738222010417) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 12416524455) (lf 129207314768011) (lf 7852679219) (lf 113262180548666))) (node (node (lf 95118293049483) (lf 8855234388183685070992) (lf 1744981) (lf 1135043461647171776)) (node (lf 47832447000599) (lf 101717107875993) (lf 990912328639266970) (lf 3162451)) (node (lf 1318945) (lf 1745101) (lf 66528037642281) (lf 117657945423896)) (node (lf 129204227498123) (lf 15906513101) (lf 13724918087124272185396) (lf 131954281152576)))) (node (node (node (node (lf 9799024774) (lf 131956025983066) (lf 9799024774) (lf 9799024774)) (lf 15906250925) (lf 62127843434573) (lf 16712016089)) (node (lf 783705509597364358) (lf 1482805) (lf 1540278906820018198) (lf 3195173)) (node (lf 101715094462613) (lf 103366643761306) (lf 121510733455517) (lf 3457383)) (node (lf 1417385) (lf 1035945575865442438) (lf 68727060930605) (lf 1523770))) (node (node (node (lf 84122371432583) (lf 133056611369066) (lf 84122371432583) (lf 84122371432583)) (lf 96768768655502) (lf 132506252353743) (lf 8389566573)) (node (lf 7674638247921714299016) (lf 1499191) (lf 66526426882121) (lf 3424567)) (node (lf 102814874558603) (lf 103916399599773) (lf 1585320401054597152) (lf 3473785)) (node (lf 127005875364007) (lf 15638012041) (lf 16175177961) (lf 136351119769646))) (node (node (lf 10403029131) (lf 132503030849709) (lf 133605092925651) (lf 139104127525053)) (node (lf 14161436819) (lf 35737953558569) (lf 136903762043033) (lf 3162439)) (node (lf 103914654638221) (lf 1441187618644951072) (lf 128108608413863) (lf 123154966773776)) (node (lf 11879653513) (lf 1053962173398212746) (lf 134706483716275) (lf 126456320278586))) (node (node (lf 112711552868493) (lf 1466419) (lf 7852499029) (lf 3293443)) (node (lf 100615582834835) (lf 136901614280857) (lf 120410617757850) (lf 3424599)) (node (lf 35736342732817) (lf 56630687948871) (lf 136904835915977) (lf 128653061865496)) (node (lf 129205167022219) (lf 15906480269) (lf 136905641320629) (lf 119860592590926)))) (node (node (node (node (lf 9597689991) (lf 126458870415456) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488486540) (lf 53331750412305) (lf 1121530463204868280)) (node (lf 927837190347636870) (lf 7852171285) (lf 118211661586583) (lf 3211559)) (node (lf 101715094446217) (lf 35738222026781) (lf 123709890928797) (lf 3375473)) (node (lf 1368103) (lf 7047094345) (lf 132507057873069) (lf 1785946))) (node (node (node (lf 110511187370119) (lf 136355548954736) (lf 110511187370119) (lf 110511187370119)) (lf 62125695688749) (lf 132505178579089) (lf 8389500989)) (node (lf 1204243) (lf 1396146124410372118) (lf 66526426865689) (lf 3350935)) (node (lf 120409073868939) (lf 106115557073053) (lf 1859683) (lf 3219847)) (node (lf 1035923583082487942) (lf 120410416455883) (lf 132507057660081) (lf 117659958689846))) (node (node (lf 11476787339) (lf 106114751783057) (lf 133605361377491) (lf 2072801)) (node (lf 117108257235091) (lf 66524279136281) (lf 9150593986187843240088) (lf 3244363)) (node (lf 121508719730837) (lf 106115288670369) (lf 127558852591782) (lf 133050571571216)) (node (lf 15637749897) (lf 7315529805) (lf 134156727894194) (lf 136351925076026))) (node (node (lf 1171471) (lf 133602945179827) (lf 14295916693) (lf 3482023)) (node (lf 118209782161559) (lf 9150449853405433594024) (lf 68725718605853) (lf 3244381)) (node (lf 53328528744465) (lf 127007486189767) (lf 1117020816129196200) (lf 1277980)) (node (lf 1417261) (lf 1504246261309063182) (lf 1135043461982863572) (lf 131955220676686)))) (node (node (node (node (lf 10134610055) (lf 136354475212896) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417102) (lf 62128917192721) (lf 1024059)) (node (lf 97316511015049) (lf 16443154611) (lf 118761685827734) (lf 3359023)) (node (lf 6789122479188201341064) (lf 68723839311917) (lf 139103053652125) (lf 3506545)) (node (lf 10847144907794660253702) (lf 14564270279) (lf 1135039063399416012) (lf 1966192))) (node (node (node (lf 110512261243017) (lf 138555109113976) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446959) (lf 8855378520966094717072) (lf 16980549869)) (node (lf 10403094675) (lf 101167352135846) (lf 123709622509781) (lf 3506497)) (node (lf 981886983818403978) (lf 9298023808194401697964) (lf 16242229475) (lf 85771570872336)) (node (lf 3825541159) (lf 120410282221707) (lf 1085497268139327664) (lf 128655075131446))) (node (node (lf 13624500363) (lf 132503030833297) (lf 981902380739747986) (lf 2040001)) (node (lf 954862087519248530) (lf 101717107974297) (lf 121510733439179) (lf 3457359)) (node (lf 8117414157133615939732) (lf 696397) (lf 62129454243913) (lf 100065759117336)) (node (lf 102816082665643) (lf 14832738507) (lf 2007157) (lf 119859653066816))) (node (node (lf 9961593089371192508422) (lf 102816619585683) (lf 16443482325) (lf 3227913)) (node (lf 963853893275631750) (lf 1531963) (lf 53332555702301) (lf 3473761)) (node (lf 106113677893785) (lf 127007083520135) (lf 130307900137643) (lf 123155772080156)) (node (lf 7315267629) (lf 114363102478534) (lf 1693419988130267224) (lf 123159664394326))))) (node (node (node (node (node (lf 1138823) (lf 123159932829786) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 113813011087502) (lf 16712114361)) (node (lf 113811198713999) (lf 1089971177462849682) (lf 12617969311018801217558) (lf 3277079)) (node (lf 48932092846089) (lf 102816351084699) (lf 139103322218715) (lf 3342691)) (node (lf 123705863905425) (lf 963883583378350214) (lf 129207784521898) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 136354877866086) (lf 13356032135) (lf 13356032135)) (lf 96768768688294) (lf 123709085573321) (lf 876603)) (node (lf 114910844690577) (lf 16443220149) (lf 53332287348809) (lf 3277107)) (node (lf 7969822190145161560200) (lf 139101174472891) (lf 1585320401323098192) (lf 3375481)) (node (lf 127005875314855) (lf 14027399305) (lf 1657386792527921200) (lf 123156980039726))) (node (node (lf 5033287691) (lf 62126769446929) (lf 47834460741651) (lf 16980353213)) (node (lf 14161207443) (lf 1515577) (lf 123709622509721) (lf 3227973)) (node (lf 103914386186389) (lf 1441187618913452080) (lf 1612345848116297766) (lf 105562780467216)) (node (lf 11342766217) (lf 981897982156300426) (lf 7718330451) (lf 117660227125306))) (node (node (lf 112710479093899) (lf 8855301943827497320592) (lf 6241820755) (lf 3162371)) (node (lf 47832446984211) (lf 136901614297257) (lf 120960977617050) (lf 3293523)) (node (lf 18143888220177) (lf 14228750536) (lf 136905372803303) (lf 119856968712216)) (node (lf 102816082649227) (lf 14027432077) (lf 13724936101522781667380) (lf 133053792796736)))) (node (node (node (node (lf 1543626759) (lf 133055537627226) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 53331750412361) (lf 16712016057)) (node (lf 927820697673220230) (lf 7852171315) (lf 119311441748167) (lf 3260709)) (node (lf 119307280507029) (lf 846779546229620890) (lf 139103053766861) (lf 3506535)) (node (lf 1482921) (lf 1646665) (lf 13429788191944845393964) (lf 1572928))) (node (node (node (lf 92918464454791) (lf 136355146301546) (lf 92918464454791) (lf 92918464454791)) (lf 96218677297294) (lf 123709085573265) (lf 8389566557)) (node (lf 7674638256168252850316) (lf 1396146674501828646) (lf 66526426882073) (lf 3473719)) (node (lf 120407060603019) (lf 139100906021037) (lf 15101305041) (lf 3506553)) (node (lf 127005338427527) (lf 8560262142083443769480) (lf 132507057856689) (lf 102266795671606))) (node (node (lf 11476770955) (lf 106114751783081) (lf 118211795902611) (lf 1139544861982818492)) (node (lf 7748434236364146507923) (lf 35737953558553) (lf 136903762026649) (lf 3260743)) (node (lf 121508719763613) (lf 12953559225) (lf 127008828350631) (lf 126453501706256)) (node (lf 15637815465) (lf 1679437) (lf 134706483585203) (lf 128655343566906))) (node (node (lf 112711552966797) (lf 11289920815357093109778) (lf 14564368595) (lf 3326211)) (node (lf 118207768879251) (lf 106115288604825) (lf 1810525) (lf 3473751)) (node (lf 53328528777233) (lf 12027736546106405347334) (lf 136904835915945) (lf 131951596797976)) (node (lf 837765199746654346) (lf 8707854109071898132620) (lf 139104664576213) (lf 123159127523406)))) (node (node (node (node (lf 10134560903) (lf 128657893703776) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 62127843434513) (lf 1024115)) (node (lf 1187857) (lf 12416622771) (lf 118761685926086) (lf 3162411)) (node (lf 119307280490633) (lf 35738221977629) (lf 123709890863261) (lf 3441009)) (node (lf 56628003282983) (lf 7047159881) (lf 139104127639757) (lf 1835104))) (node (node (node (lf 110512261111943) (lf 138554572243056) (lf 110512261111943) (lf 110512261111943)) (lf 35737416622121) (lf 123709085524113) (lf 8389369917)) (node (lf 3422740499) (lf 101717107859607) (lf 66526963769417) (lf 3375425)) (node (lf 837755303000948874) (lf 139101174472877) (lf 194621209395299) (lf 3375485)) (node (lf 1035927981128999046) (lf 129206509478091) (lf 16175145169) (lf 119858981978166))) (node (node (lf 13624270987) (lf 132504104607919) (lf 120410953375891) (lf 2072769)) (node (lf 99516339658901) (lf 35737953542169) (lf 9150593986187843141784) (lf 3342667)) (node (lf 121508719730829) (lf 12953526449) (lf 127008761233574) (lf 136349106503696)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 134156727763122) (lf 138550948364346))) (node (node (lf 43433863553039) (lf 102816485367955) (lf 14832836821) (lf 3514795)) (node (lf 118209782145171) (lf 9150449853405433594008) (lf 68725987057749) (lf 3318163)) (node (lf 53330676293657) (lf 113812943986823) (lf 1117024664621220008) (lf 102265050841116)) (node (lf 4094009387) (lf 1504246261309030414) (lf 1117027414004367540) (lf 133054732320846)))) (node (node (node (node (lf 11208351879) (lf 138553498501216) (lf 11208351879) (lf 11208351879)) (lf 1360113478899384334) (lf 101553901283135817486237712) (lf 942187)) (node (lf 114910844559503) (lf 12685090997) (lf 118211594469526) (lf 3440943)) (node (lf 7969714099905612644488) (lf 68723839311901) (lf 9298167940976811344076) (lf 3539313)) (node (lf 100617059377319) (lf 15638012103) (lf 1135039063399415980) (lf 1982578))) (node (node (lf 900812294115631238) (lf 62125695688721) (lf 8855446076609906966672) (lf 16980549853)) (node (lf 12013707411) (lf 101167352135830) (lf 136903762043093) (lf 3522881)) (node (lf 981886983751221386) (lf 9298010295745849426076) (lf 16242262243) (lf 1179664)) (node (lf 7046832169) (lf 129207314800843) (lf 1990771) (lf 131953610063926))) (node (node (lf 7453250302387237781643) (lf 106114751733905) (lf 1089988771796639890) (lf 1974497)) (node (lf 1237015) (lf 136901614297269) (lf 121510733439131) (lf 3490127)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 62129454243881) (lf 102264782405656)) (node (lf 129204361732267) (lf 15906480331) (lf 66528306159701) (lf 123158187999296))) (node (node (lf 96216999387275) (lf 133603213631667) (lf 14832803989) (lf 3244301)) (node (lf 963870386017198226) (lf 4094124075) (lf 68725987057693) (lf 3490145)) (node (lf 123705863938201) (lf 127008023109831) (lf 129207851638955) (lf 126454307012636)) (node (lf 7315365933) (lf 936862535504150670) (lf 1693419988130267192) (lf 128657222615126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9241fc455092d 0x1d1a3d2c23f048e 0x1d063d28741047a 0x126a3d2c41307e5) (w 0x3d4420c2bf0b9e 0x12a43b787bf1002 0xb1c16c82d10942 0x20d43f285ff0bfa)) (q (w 0x177432b86530ca2 0x210e1d183669003 0x21162038405076e 0x211e203839b0805) (w 0x1164424c0f30019 0xd9c1b98497093a 0x16aa425c3c3076e 0x1514411884d8e82))) (q (q (w 0x1e62427c7190e1a 0x1c5433d87090a8a 0x2062428c7410b56 0x19d439688511002) (w 0x194c32b8655109e 0x213e39c87089003 0x1a7a428c55b0f31 0x152c10d870b0e56)) (q (w 0x209c3e087ad0332 0x20043ce874110a2 0x7ac2018409084a 0x3d4077800d00aa) (w 0xda432b86530ca2 0x16140ec838106fe 0x16042e5849b0a6a 0x17bc1b98367076e)))) (q (q (q (w 0x2072400c4a10c7a 0x1daa428c8150ab6 0x21562ad88538976 0x1e8242bc7390d6d) (w 0x1dba42ac85110aa 0x216641a88190976 0x15143b5485590aa 0x205242dc7a10976)) (q (w 0x19ec384885b0a8a 0x21643a085ab0e2a 0x217602a808c90b7 0x2174201840910b5) (w 0x194c32886550cae 0x217e061830a90b7 0x154036800d03de 0x216c212840307de))) (q (q (w 0x14d4329865110aa 0x19541db85850b02 0x2156212840280db 0x1c342ff86750e59) (w 0x1ee42a282d110b7 0x1afa430c815103a 0x12ec3ad46bf8cf2 0x2184432c7a110c7)) (q (w 0x209c429881490cf 0x219c2ad87a090a7 0x7ac00680f710a6 0x126c400885900da) (w 0x160429a85cb0b9a 0xe041b383b70b0a 0x17741b4837f06e6 0x18f432a86530ca2))))) (q (q (q (q (w 0x12842f786410c7e 0x2006395872880db 0x219e2ff88538d72 0x21a6394872b0e2d) (w 0x91c2ff886b8b56 0x1ee43a6885105a2 0x10242158865103a 0x3e400e8557080a)) (q (w 0x341b388590046 0x16041e183b71096 0x125c24e84590b96 0x19442ee84a100da) (w 0x17bc31e86550ca6 0x21661d184d880db 0x16041fe85cb092e 0x17bc31e86550ca2))) (q (q (w 0x21be29c855090db 0x74438c4590019 0xea42028497093a 0x19543cb4873874a) (w 0xedc02a858490eb 0x3bc0798367001a 0x125c24f84cb108a 0x21e6265836690ef)) (q (w 0x172c2c083b71096 0x212e2f7863d10ee 0x1ea243bc7390d39 0x1ca410e86050ab6) (w 0x1ae433d86730d3a 0x5dc16c834d0d6e 0x1e743a087a10eb6 0x211403a808b010a)))) (q (q (q (w 0x1cac37d47a98bba 0x14b443ec72910f7 0x16aa440c60110ff 0x1e6439f855b048e) (w 0xb6430248838e2e 0x18163cc875b0ab6 0x1812442c55b0bf9 0x1e8444186730e52)) (q (w 0xebc204842b0f3a 0x343d4849d002e 0x194c32885dd08b2 0x154443a806d0cae) (w 0x17bc1db836710e6 0x764425886d0786 0x32302c63d0b06 0x211406287a9803a))) (q (q (w 0x181424b849f0bb6 0x212c43683c30bde 0x21c11e87888c0b 0x19cc38b88830b56) (w 0x21162ad88850e52 0x1e54439c6290f19 0x221e39c87269107 0x15fc444c3091105)) (q (w 0x21b41df86050b9a 0x1c9a302c6411096 0x22142a2884b909e 0x10743a7486d8ab6) (w 0x107439f488b9046 0x1bdc348488d8f3a 0x223e1af818b0d92 0x224630088530699)))))) (q (q (q (q (q (w 0x152c449c6750e19 0x1eac30081990e5a 0x21b43df886d05a2 0x64c0ef81b48e5b) (w 0x225616282bf038a 0x1e843ce886d0f31 0xda432986510bba 0x18f42c0853506fe)) (q (w 0x18141b98367076e 0x32036c5ef00da 0x77c00f81b30502 0x7241d28193080a) (w 0x18161ba85570aa2 0xd3434ec8570d39 0x1aaa42bc23d0442 0x1b43c94887910e))) (q (q (w 0x225e1df84e280db 0x15da42dc85b0a8d 0x7242bb4899874a 0x1b6036879a9137) (w 0x3244ec01d0809 0x210a44fc01d00ae 0x228e20288a187b6 0xd9a452c7390e29)) (q (w 0x22a621288a78856 0x3b4455c281057d 0xee61dc8366915b 0xe2a457c3610aed) (w 0x14e4458c407108e 0xf0c2c2858100aa 0xb4444048b3800e 0x1d3c3dd88b582f2)))) (q (q (q (w 0x1efc45a87528e9f 0x21b6254874f10da 0x218640c885110c1 0xb14430886d0f41) (w 0x14d42e68409084a 0xd9c1db85810806 0xddc01380250042 0x19442ee83690706)) (q (w 0x342f786550ca6 0x109631e84831166 0x229a430c6510f41 0x2142038405076e) (w 0x1b1c392871290db 0x1a0a2c7c35f0b1e 0x8ba341c71d0e02 0x229e0d5871383d2))) (q (q (w 0x221245ac1990435 0x91c20e886b90d6 0x9fc15f48b78ab6 0x1f443b787bf01e2) (w 0x18a416382d905a2 0x1bec33987290c02 0xb4416187be9173 0x1eac11d8891058e)) (q (w 0xff444f808b003e 0x22e42964891880a 0x177445b88910812 0x22460bc84a90ca6) (w 0xafc13f86290f99 0xb1c16c876b01e2 0x1bec33987290c02 0x2244445874f0a5a))))) (q (q (q (q (w 0x5e425486530bba 0x138c2e585808e9f 0x18fc31e83bf0ed7 0x203445b88089117) (w 0x227e04588a69123 0x1774254874f1121 0x1094436888b0ca6 0x18f424188b3001a)) (q (w 0x21dc38a474f8bde 0x19543a787969123 0x229e13f83088e9f 0x21b4430874f0e7d) (w 0x120c459800d084a 0x17bc3cd863d00da 0x72430285768e9f 0x15442ab85830bb6))) (q (q (w 0x109422e874f0a72 0x17c42f786530ca2 0x120c3cd88b31116 0x3aa212c63d00da) (w 0xdbc367866b0d0e 0x12a424284890026 0x1a1e11e834c81d7 0x1e0a367c8190f4e)) (q (w 0x1b3a3a7c80d09e6 0x19cc37586b901d6 0x17fc39387290cf6 0x20d442b87ac81d7) (w 0x41408f816501d6 0xab415f82c705f6 0x10140ef80750366 0x111406380c10326)))) (q (q (q (w 0xe941d683a9032a 0x155c2ed85590392 0xe3c1ba86050aa2 0x14e42c083b706ce) (w 0x19441f885dd0a82 0x17bc32b86550ca6 0x18f424188b30be2 0x2d60ec80b50012)) (q (w 0x21143ce40eb8f32 0x194c20383fd0812 0xe3c1b4872c871f 0x176c44a85350afe) (w 0x7a418580cb0186 0x190432985dd0506 0x1e521c7c0090be2 0xe3c44146058c52))) (q (q (w 0x2d444588610952 0x2d632a879701d6 0x3ae3c481e90f19 0x22221c7c0df057d) (w 0x109405a85830b9a 0x222c31e806d0c82 0x1b632b878f0f36 0x1f2205ac0f30939)) (q (w 0x101a212c6250c4e 0x14c274467b9146 0xaf2367c3c1080e 0x1ca60d3855503a6) (w 0x1552396c55b1099 0xa0c00647ad835e 0x21362178404908b 0x17e242bc2d1055d))))))) (q (q (q (q (q (q (w 0x15942d348618546 0x6402042398472 0xe6c1d1849c8acb 0x1c26452870890db) (w 0x21a630188690b4d 0x222611580570b09 0x1612445c2970509 0xce40af48958b22)) (q (w 0x22ce23788a09147 0x160245bc5e90bad 0xbac0c948b98b22 0x22f6198830a9177) (w 0x1bfa45fc2e50239 0x230e35e88c18e02 0x1c6c36e48c58a56 0x1b7e38086de8dbb))) (q (q (w 0x19cc356471b8d46 0x4ac097800c8ce7 0x4a4096800c8d5b 0x1f2430d87d6918f) (w 0x232e21383669193 0x232a466c37f07f9 0xbbc45d48cb8a0a 0x143c1da84e89177)) (q (w 0x21e62608878919f 0xf14468c45b0019 0x87c33a86a091a7 0x2c09d46a18d76) (w 0x10841b3413b827a 0x108639c86aa827b 0x1ada355c8530c01 0x235e15988d58842)))) (q (q (q (w 0x1bb233bc6770d61 0x1ce437548d98e56 0x1c7a46dc7270dd7 0x1a9246ec5ab0cf2) (w 0x237e10f86798cf2 0xd9a470c1ad0589 0x12a43d048e38a1e 0x239e37586f891cb)) (q (w 0x1ee43ef82d11039 0x23ae124819291d3 0x1a3c137866b0d4d 0x1a3e361835e8cd7) (w 0x1a4a353c2ef0325 0xc32338c18b0ce2 0x93c4754693826a 0xc2c02c830891d7))) (q (q (w 0x87c43b86f891db 0x23c6461834a91df 0x126a479c1e70019 0x7a411348f588ae) (w 0x23e60f4858491ef 0x175247dc3c10019 0x16400648fd8bd2 0x240629c858291ff)) (q (w 0x1be439cc7390db1 0x241629c85da9207 0x241e0d1856b0aa9 0xa9423f815501b9) (w 0xff402b808c9213 0x18a4405490b880a 0x1b6a486c4250f9e 0xf04271490f8e56))))) (q (q (q (q (w 0x244e0d685549223 0x1e3248ac1ad045d 0x185c30e879f04fe 0xc543bf49178f46) (w 0x156c2a449198f9a 0x11fc0a480dc9237 0xa6c06e4149817a 0x247e288815a923b)) (q (w 0x248604481e70455 0x248e260844f0935 0x2496076827d057d 0x14fa493c6750e31) (w 0x201a494c05b0b0a 0x13d63be881f09ea 0x1df610182110b09 0x110a495c3e50b45))) (q (q (w 0x1012496c36306ca 0x63c17b492f8706 0x8ec1a642f785f2 0xc34064828685f3) (w 0x22442d349318612 0x13c02a80a89267 0x24de2258498926b 0x24e60c6819105e9)) (q (w 0x21449dc0810019 0x24fe2258366927b 0xeba4a0c381080d 0x1c9c301494383a6) (w 0xa5c14f830a928b 0x25261008192928f 0x7c24a5c1cb0325 0x253618583110406)))) (q (q (q (w 0xc2a333c7330ccd 0x11ec06e494f8626 0x25461d5803e88f7 0x254e10e869d0695) (w 0x180a4aac0250809 0x7ca443c2b3110e 0x255e117822d0402 0x1dca4acc4710a45)) (q (w 0x1e224adc2cf05a2 0x10a41b3495d845e 0x2586061800c92bf 0x1aba4b1c1990a95) (w 0x16c2c349658cea 0xefc203496780b2 0x15402b858692d3 0x107411f85aa92d7))) (q (q (w 0x25be2ad860292db 0x1b624b8c5910b05 0x19d435d46d9914a 0x1c661a686758e32) (w 0x238a452c2d10f1d 0x25ce27188e38a16 0x25d6099845709d9 0xd244bbc8d50561)) (q (w 0x21e4077849892f3 0x25ee09984e68933 0x25f610182090455 0x17da4bfc1c30455) (w 0x25943864981853a 0x259614c82848e1b 0x8722dac5b50b41 0x1ccc37249839122)))))) (q (q (q (q (q (w 0x1b4e39986d28dcb 0x75a465c5031195 0x1d4a4c2c3a1073e 0x8f43d5c7ab0476) (w 0x1d043d54987842e 0x262637587148f57 0x12724c5c2d50fd1 0x13b24c6c4c306e6)) (q (w 0x1cac385498f88aa 0x24ce499821e9323 0xd9a4c9c37f080d 0x9c24f49958a0a) (w 0x11dc1b349978046 0xf8c436849b1333 0x26761b983fc9337 0x12724cfc19104d5))) (q (q (w 0x130c1b348b39166 0xe0424f49a1897a 0x26960c682fa9347 0x99a4cac5031329) (w 0xaca133c269031a 0x4f2134c5490e1a 0x260c2d4413d884e 0x1a9646e86a4884f)) (q (w 0xafc386c1c50369 0x1b0a4c1c2c511bb 0x199e1af80050cce 0x192c361c2a70bf1) (w 0x19419a8158934f 0x26ae29a85d49353 0xc424d6c27f0589 0x23c429449af84fe)))) (q (q (q (w 0x26c620e852c91e3 0x64a4d9c7010e39 0x115424d49b5838a 0x143c1dd84e8936f) (w 0x2d643c80b49373 0x139c4ddc47d0ba5 0xefc1fe49bd88a2 0x127c1ce849a937f)) (q (w 0x19ae335818a9383 0x2b24e1c28f0b8a 0x324e2c3e307d6 0x17e24e3c0f701f2) (w 0xf7427349c988f2 0x9fc2ed49cb89da 0xe941cd8554939b 0x138c02d83c8939f))) (q (q (w 0xc7c1a449d189ce 0xa742e785f693a7 0x1aae355834893ab 0x275e00d83a10081) (w 0x122c4ecc8e70a59 0x12ec43f860293b7 0x112c1e3487f8ab6 0x5402049dd86ce)) (q (w 0x127a020c0b3015e 0x1b42eb49df86fe 0x25fe4bf822e93c3 0x278e33186550681) (w 0x2796202801f1215 0x279e02d80530805 0x1bfa4f4c5970b01 0x9fc2ea46ff9366))))) (q (q (q (q (w 0x64c2cc85f89367 0x14b448183f293d7 0x19de33b86f093db 0x1bb6376887b0a51) (w 0x26ba43dc4130b49 0x15ac2a949ef83da 0x14b24f9c1a713e3 0x70c0da49f5881e)) (q (w 0x27e610381ee93ef 0xb0a4fdc2c70d55 0xd7a4fec1a505ca 0xb408e46cb8d96) (w 0x168c0d489f093ff 0x81c2c349f18326 0x1c043784a018b46 0x1c060f688448de3))) (q (q (w 0x274a501c3c30019 0x1aca4e9c7030d7e 0x9424d46b38d82 0x841fe4a05892e) (w 0x742034a078806 0x149a504c9a30702 0x1692505c5a50dfe 0x283620987a50db2)) (q (w 0x283e5028389092d 0x28461fe8a070715 0x6d2509c4130b51 0xaf415f8a158046) (w 0xafc0c78a14942f 0xa442f34a15857a 0x286617381928523 0x179c36486f70e41)))) (q (q (q (w 0x156c2a24a1b86be 0x28760e582c28a8b 0x287e37d88d90911 0x154a510c0c7057d) (w 0x1b1c1af4a23834e 0x154c01383868d8f 0x226c2ab4a258aa2 0x7c202489b8aa2)) (q (w 0x28a601680aa944f 0x28ae1dd850509c5 0x28b624588e70a4d 0x138a364c6c906bd) (w 0xa742fc4a2f8776 0x163a518c5d30bb6 0x21f42fe41fd83fa 0x218450a85f88b1f))) (q (q (w 0x28ce09a84ec942b 0x14a2240c0d90901 0x1741e349d393a6 0xd2251ac5830b02) (w 0x1c2a51bc60310a6 0x140c44b470b921e 0x243e192830a8a07 0x3251cc36d0f49)) (q (w 0xdfc24b4a3b818a 0x28fe167834c947b 0x1592520c05b078d 0x2fc48e4565838e) (w 0x1eae1a187aa923b 0x248a4d3c47d134d 0x3c44fe492381de 0x19b6336800493fb)))))))) (q (q (q (q (q (q (q (w 0x12337c66f0009 0x1a2c0c540058cd2 0x1a2e346818a8cd3 0xd7a0c5c6910315) (w 0x1cac344435f8d8a 0x1a1636086848d13 0x1a5a346c7330d99 0x1cd434546918e66)) (q (w 0xd7e39a835e8d17 0x1233ec7250cf9 0x1c9436340058e4a 0x1b0637b86e68d2f) (w 0x1b22336c6f70cd9 0x1ad434d46c58dee 0x19be35a866e8d37 0x16d235ac47313a9))) (q (q (w 0x16449445b587ca 0x1b262f681928d8f 0x1172366c1b10509 0x1b9e066800d070a) (w 0x7c237bc0190369 0x31c4c1472580b2 0x19d42d4472b8012 0xb0a39ac34b0e67)) (q (w 0x236c2444929832a 0x11c44dd48db8c02 0x175423985da9377 0xff402b83ca93ab) (w 0xc743384a43880a 0x2916066845c863b 0x1c1a523c1d30aed 0x214c3014a498cde)))) (q (q (q (w 0x9b44d54853869a 0x29360d8800c9497 0xd22527c3850019 0x39446d4a518d7e) (w 0x294e2c4858091b7 0x160252ac2070b45 0x7c0064a579402 0x236e16a88da94b3)) (q (w 0x258252dc3bf09d1 0x3252ec49b140a 0xccc0c94a5f81e2 0x298e14f819294c3) (w 0x16aa52bc3bf14ad 0x1caa33ac34d0cea 0x2f406d472b819a 0x127a532c16302be))) (q (q (w 0x5c44784a678042 0x29ae473848494d3 0xd9a008c01106e1 0x1202536c51b0a3a) (w 0x64a537c5ef089a 0xd22538c26104ba 0x31c2304a7382ee 0x1c1253ac49d092e)) (q (w 0x441f946c18d82 0x14e42c0401187ea 0xa46148860294ef 0x29e62f7844d0ba5) (w 0x1272148c2910bf9 0x17c42ea45fd81ea 0x11c007866e94f7 0x112253ec3f707e6))))) (q (q (q (q (w 0x29fe242848b0172 0x2e42248a7d0dd1 0xf2205cc4850916 0x1bd42804a8187be) (w 0xeec2c045018d2e 0x3cc24f46f58b26 0x11c1d94a83870a 0x2aa542c3f707e6)) (q (w 0xf5c0fe4a8787c2 0x7f62ad85a50b56 0xd241ebc8c30a51 0x2a2e097898e9513) (w 0x2a3609a83c509d1 0x154a547c91d0245 0xc32548c557073e 0x287c2944a93864e))) (q (q (w 0x2a56098830a943f 0x28d2534c31514d1 0x2a5e29c8a7707ba 0xa1a54cc3850939) (w 0x2a6e188830d0532 0xc322e2c5c50561 0x2a7e0f68a9d825a 0x3cc550c0ef0019)) (q (w 0x2a9606880ce9547 0x2a9e27480cb08bd 0x2aa61e3800b08b9 0x161c2c081e30b45) (w 0xc8c0f1830c9557 0xd8c1bc8a74955b 0x2abe13f82bc94eb 0x49409380bb01b9)))) (q (q (q (w 0x2ac619781928177 0x2ace288850d06cd 0x16042c383e914a9 0x2ad6369868e94ab) (w 0xdec24e4ab7950a 0x2aee36c85a89573 0x154c2a880270365 0xb0c14b8288957b)) (q (w 0x164c2c04abf858a 0x132425f83669583 0x132607c8a98897f 0x2b0e27b84a30a4d) (w 0x2b1626884cf06cd 0x210e23b83e31085 0x252a563c155024d 0x2a9c2714ac98412))) (q (q (w 0x2b2e1798192954f 0x139a566c59706cd 0xeec4f44acf8256 0x2b46099800c93d3) (w 0x294a569c66f0dad 0x9f41624a538762 0x2b5e01c812495ab 0x9c40c942f385e6)) (q (w 0x176a56dc1a715b3 0xc4c5284add88b6 0xfa41ef84e295bf 0x298619a8a6095c3) (w 0xc2a571c3e306cd 0x2b4c1d94ae584fe 0x11c007835d088e 0x1e941fb80b9090a)))))) (q (q (q (q (q (w 0x28b437c87390dd6 0x2a2007c4130a4e 0x29142ea404780d2 0x9fc50b4a458ba6) (w 0x2b9e1bf855095a7 0xd9a574c46f112d 0x227424e4aeb876e 0x11cc44b489d8702)) (q (w 0xa9c1854aed88fa 0x2b2e1768aca95df 0xdba578cab309d1 0x4e24484850026) (w 0xf0c2c380550805 0x2ba623b8ae886df 0x33a560c3b71581 0x21f429440d581aa))) (q (q (w 0x2bce1b1852090fb 0x90612082450ce1 0x4cc57ac1350019 0x2be6229836695ef) (w 0x266257dc01f0365 0x4d44f74afd87ba 0x100a580c00d15ff 0x3dc24d4b038786)) (q (w 0x4cc2764b0588b2 0xedc42a4b0788b6 0x2c261db83fc90ab 0x26724afc42312bd) (w 0x17742eb4b0b8852 0x2c3e1418310961b 0x14b2588c6c50e41 0x2c562d28b138dfe)))) (q (q (q (w 0x2b3a58bc4a90a59 0xe0c2aa4acf88b6 0x11bc2304b198362 0x12740638a3c9637) (w 0xea444d4b1d86fe 0x163c2964b1f8aa2 0x2c861f283668b1f 0x26c4591c6ff0b55)) (q (w 0x21141854b25883a 0x2ca61b98496964f 0xc840c94b2b88aa 0x97c12d8192965b) (w 0x21ae2ad886a965f 0x2cc61d481cf0aed 0x226a599c3e100e1 0x31c0064b358a72))) (q (q (w 0x14ea59cc023166f 0x2cee0f4822d035e 0x1ef259ec3810939 0x16cc1154b3f8c4a) (w 0x131c24e4b418b0a 0xefc22d84ec9687 0x274e27f89d2968b 0xc425a3c2d90f81)) (q (w 0x14e42c34b4983d2 0x1274237867a9697 0x100a5a6c9a30702 0xb645444b4f8112) (w 0xca40c94a898976 0x14541b34b51865a 0x8dc0c54b538a2e 0xa641884b558466))))) (q (q (q (q (w 0x4c41864b57861a 0x11e423785d296b3 0x2d76041822c96b7 0x2d6a5afc1e90619) (w 0x2242034b618a72 0x2d96237845c96c7 0x2d9e4bf81b7045d 0x138a5b4c027045d)) (q (w 0x154a5b5c4e90196 0x13bc2944b6d8346 0x2516375894496df 0xc225b8c3db0795) (w 0xf7c1e34b7384f2 0x135a5bac5870b06 0xa4226ac4d506c6 0xa0c18542919622))) (q (q (w 0x2bc0e689d689af 0x156c4294b118156 0x212c2a44853847a 0x2f40b1484b8c06) (w 0x200444240bd82be 0x282c37d862d110b 0x28025bbc55b0a4e 0x1752500ca770a72)) (q (w 0x89a5bcc2790bda 0xc8c5964b7b8346 0xc340648308965b 0x574107807096fb) (w 0xdd41b3407182b6 0x255c3c4420f919e 0x2e06329879c96ff 0x1dd25c1c34b0f1d)))) (q (q (q (w 0x2141ff416f82de 0x2142024b858702 0x238c2734b878702 0xd9c23b84e69713) (w 0x224045800c9717 0x2e3e21483fc971b 0x151a5c8c3e506dd 0x258424d47098e12)) (q (w 0x2e5631f85d69727 0x2e5e24b8b390939 0xd02352c6a5043d 0x235c1a64b998532) (w 0x2c6e58d849c91af 0x13b4274847115c5 0x174c14e828495c7 0x2dc42024b9b8bb6))) (q (q (w 0x22ce459840496e3 0x127c24d839d0711 0x2e7e22a85da973b 0x11542e9829d0bb5) (w 0x2e8414285da9743 0x79c54d4ba188aa 0x2e2e4e58b8a9747 0x235a5d2c1ad0585)) (q (w 0x7240d948d7859e 0x2a25d3c5510aae 0x11bc24e4ba986ae 0xa1a5d5c3811346) (w 0x2eb618683110642 0x16025d7c3e90b45 0x155a4fcc58713f2 0xe6c5714bb186fe))))))) (q (q (q (q (q (q (w 0xd9a5d9c4070806 0xdfc5d34bb586f2 0x2ee61df8586976f 0x63c0e28289057d) (w 0x16125ddcabf036a 0x1a443344bbd8b12 0x1a4611e88d68cd3 0x277a51fc23d147d)) (q (w 0x22ce1bf89931166 0x127234ec69d0435 0xaba5dfc3a9073e 0x168a5e0c6b70842) (w 0x842ab4bc38422 0xde45c54bc5803e 0x254a5c5c49f0936 0x2efc2b94bc78626))) (q (q (w 0x2f2e28984e89793 0x2ef25e6c0250aad 0x11c42744bcf83b2 0x117a5e8ca3308be) (w 0x66440a4bd388e2 0x2f5e06385d697ab 0x2f661b384511711 0xe2a5edc1950435)) (q (w 0x17743554bdd873a 0x160c1ef858697bf 0x2f8603b873e87bf 0x8f43c74be38f22) (w 0x2c562098b1497cb 0x2ca5eacbd50f71 0x14142744be780d6 0x13c43d14be98776)))) (q (q (q (w 0x16542c14beb8f2a 0x2fbe20983f497db 0x1e3c5f8c1710ee9 0x161c2708a4097e7) (w 0xc32520c30707be 0x2fd61ef85831786 0x19442ea85d31482 0x162455d87a49483)) (q (w 0x104c2c385830762 0x89c0298a589577 0xc345be8bf78456 0x64c5fdc1dd17f3) (w 0x12a424d879297fb 0x11c42304bff8942 0x7740c94c0189be 0x30162ea879e9807))) (q (q (w 0x301e2ea89d510c1 0x155a43ec87d0c01 0xdb43ed4c098a72 0xa7c18447db8fc2) (w 0x72c0e282269817 0x303e1978930981b 0x47a608c47108b9 0x16642c14c13806a)) (q (w 0xc3260bc1df182b 0x302a60cc1dd12fa 0x7141124c0b852e 0x10743fa4c1b8396) (w 0x13cc3c34c1d882a 0x12ec3b3478789e2 0x107443f4c1f9022 0x11645ce4c2182ea))))) (q (q (q (q (w 0x13b44e583c89847 0x30960d582c48793 0x1e1c3bd84ff1025 0x2c41f380728ef7) (w 0x15c4c747878152 0x2dd60f48b74984f 0x64a614c1e90b0d 0x1dec27a4c2b981a)) (q (w 0x135c06585d689eb 0x30be26f8c10985b 0x30c624d8a0501f5 0x2d72619c1af0459) (w 0x340c98b5d8342 0x3261ac1dd03ce 0x8ac61bc08300fe 0x20c1124c35986a))) (q (q (w 0xd9a112c2510342 0x8b2219c433086e 0x64a21bc01d0046 0x9340c94c39840e) (w 0x2fea61ec2531877 0x2fb25fdc211041a 0x4bc2744c3f83be 0x1742c04c41878a)) (q (w 0xd842204c438b06 0x104c295443f887e 0x2c1c519800c8883 0x311e2ad85a6988b) (w 0xec08f4c49847a 0x2d62626c1851897 0x18843ca4c4f8662 0xd9a629c79f18a3)))) (q (q (q (w 0x174c3cf4c5593aa 0x316633c86f298af 0xd9a2ecc5d90f3d 0x4c427344398872) (w 0x74c1d4857698b7 0x195c3c746138c26 0xa1400589f898bb 0x64c62fc1a70346)) (q (w 0x174c2ed85ed0e02 0x5945e34c618a72 0x2cc06584d7047a 0x23400689f90f12) (w 0x70c0d181c700ea 0xfb4201836f0f1e 0x29dc32e855307ca 0x2b041db856f0f3a))) (q (q (w 0x17ac2f683670326 0x14e45c84ac18a72 0x28025c8c3c314ee 0x341e18b910ca2) (w 0x2b042ea8659019a 0x7641ba83830a72 0x341db8af89583 0x2b0410381e514ee)) (q (w 0x32560c3750706 0xf7c1e1836708a6 0xe0c29c8ac10b0e 0x15bc2a94ac186ea) (w 0x29dc2cd8c610326 0x17b41b383df076e 0x14e456085d30bd6 0x1e52560c3750706)))))) (q (q (q (q (q (w 0x2e4622d8af98c36 0x28c45c8836f0019 0x29dc1f285970f46 0x2e4629c8365076e) (w 0xf0c2c3870110e5 0x11442298795001a 0x154a229c53913aa 0x1c040c9856b18be)) (q (w 0x29dc2c38a01040e 0x19843c748738a72 0x317e30d87a2978f 0x6340ef85771579) (w 0x319662f879498c7 0x114c2e988970bde 0x2b045c883671376 0x114e29c838306ea))) (q (q (w 0xe1c3148b8b0f29 0x64c0f781a31522 0x1e3402e84530a72 0x194c1b28a309377) (w 0xe1c6318b8b078e 0x6340ef8abd073e 0xa0406480c51376 0x14e400480cd04f6)) (q (w 0xb0a4ddc05d08a6 0x194c2bb8ac183a6 0x28c452285f1050a 0x9c1e383650dce) (w 0xdf41c28a25004a 0x114c02e89bb001a 0x245c1424b918a72 0x11442e985f30bde)))) (q (q (q (w 0xdf45c883bb06ce 0x17429c89bb001a 0xeec4de83669377 0x12a44f64b918a72) (w 0x1e3c3cb8179083a 0x2b432b86550e7e 0xf6c1f086e71462 0x1e745c883c706ca)) (q (w 0x1e4c512856b039e 0xdf45e2801b0326 0x211418381e3070a 0xda429c89bb04f2) (w 0xec43d084530f22 0x2422e456b80ba 0xe1443846e7870e 0xd9c1dd86e690e3))) (q (q (w 0xdf44688a349377 0x275443889bb06c2 0x15f402e856b0bb6 0x322b5c4530a72) (w 0x234c55448d1878a 0x2e4638d821e9553 0x1e5c3c7823d1575 0x174c31e8a309577)) (q (w 0xd8c1bc837d1552 0x15ac1ef858308a6 0x2e2c1c3463d8a72 0x2e2e00480c9018a) (w 0x28940c68bed0aed 0x2e2c006838513e2 0x11442e985f30bde 0x27542c18453078a))))) (q (q (q (q (w 0x15ac1ef863d06ce 0x29e462f4b8b8a72 0x1e541e38007070e 0xf7c31e83671716) (w 0x15ae22985390ad6 0x29e42e985f310e5 0x14e41b289d5089a 0x175460388408c7b)) (q (w 0x63c2bb8abd04ea 0x69c56085529083 0x17e40c985d5050a 0x28c424a848f1082) (w 0x18f41b385930b2e 0x2c0f581ed070e 0x29dc1038453000e 0x210629c856b0b0e))) (q (q (w 0x21c431e8acd1461 0x15ac53b8539070a 0x1b9c2cb8a308c7b 0x7ba373c53906ce) (w 0x27c42d78279045a 0x161c53b82071402 0x14e44ea8365178a 0x1044206829090e7)) (q (w 0x1bac49387270b4a 0x1d6c25784850dde 0x74c22284750246 0x17bc3ce85770ba6) (w 0x2d84439862b0b22 0x6c01286e708ca 0x28941c385590a9a 0x16fc420863d0f26)))) (q (q (q (w 0x114c3c883690a72 0x15ac53b85890f42 0x17cc2f789f08523 0x10361b284510ba6) (w 0x1b5425284ad0d2d 0x1ce43758a85090a 0x1cfc20b85a50e2a 0x28c40e78445015a)) (q (w 0xf942cb879d0aee 0xd9c1e786f507da 0x15645e2801b081a 0x15e43c98a25070e) (w 0x1e84229879106d2 0x161c53b82070b12 0xa4426d85390ad6 0x263c02c863c881b))) (q (q (w 0x15ac2c38291081a 0x8c405642918a72 0x1036110821b17c6 0x10543ce865f0f2d) (w 0x1cfc5f083f7082e 0x18743d14411815a 0x9d42ea85f108cb 0x10440e18193157a)) (q (w 0x1e3420686a30dbe 0x7ac0f6804f0f12 0x81c3c8836912d6 0x15ac2c381d914ee) (w 0x114c1d0839f0736 0x14e41488a91032a 0x32432484ea894b 0x116c2e985db1462))))))))) (q (q (q (q (q (q (q (q (w 0x1d6c25788da895b 0x111459c80c10246 0x1e2c4fc82830bb6 0x64c0e281a70346) (w 0x161c53b82070be2 0x1e2a275c5dd0a72 0x1d6c25788db057e 0x33459c80c10246)) (q (w 0x13ac5188861088a 0x342568a450bba 0xe845488793094a 0xd8c1ce837906fa) (w 0x1e842b58a770522 0x196450042918a72 0x114c1b0837d1552 0x30e2252c2910bd6))) (q (q (w 0x28941ef8a770ade 0x21c425283671376 0x17b42f584530a72 0x9c63044a58522) (w 0x81c0c9856f0aa6 0x12b6148853914ee 0xf7c25683bb15f1 0xa442f685eb06ce)) (q (w 0x18743c644ad8a72 0x12b41be884509d7 0x1e8c29c84a50bb6 0x14e45bc84ea894b) (w 0x153630782c2895b 0xa122b5c365078d 0x174c2ea80cd0a9a 0x290231ec539144a)))) (q (q (q (w 0x12b40c9863d03c6 0x94512856f0ace 0x334006837d004e 0x12942e985d510e2) (w 0xa4422985390f46 0x196c32e8aba86fb 0x1e441b4822b0f12 0x1e742c1820d12d6)) (q (w 0x19441be81e517da 0x129622985390522 0x168c1ef870109d5 0x14e425286591886) (w 0x19441be80070f46 0x1c6c20644a58522 0x1e240e181c70822 0x7ac02781931256))) (q (q (w 0x6543c881d9040e 0xd9c1bc8aa8881b 0x1c229858707be 0x176c148865106fa) (w 0x104629c84a513aa 0x25ac22983690819 0x15bc2a9805d14ee 0xdf420881e50326)) (q (w 0x12942ea85ed0ca2 0xa4432c85390522 0x164c2b483668523 0x15dc1b08a0086fb) (w 0x17b4206c5f106fa 0x64c13a85d513aa 0x7ac0f28a77174e 0x155c0e4800700ba))))) (q (q (q (q (w 0x796148886f0a72 0x7bc06681af0019 0x17b45bc85d30baa 0x340d781ee8823) (w 0x174c2ea80cd04f2 0x114c2f9840c88a7 0x81c2be81930822 0x21bc29c85570392)) (q (w 0x2be2206c1e50522 0x29dc0f7830b09c2 0x28c43d182a7081a 0x114c14e85f10be6) (w 0x155c0f281910822 0x3aa14ec5390522 0x1e8c14e82170c3a 0x155c0c884530be2))) (q (q (w 0xa760f282910a72 0x2430582bf174d 0x11cc2e7845d0bf2 0x72414e819303be) (w 0xa442ab8b3910de 0x32208c1e50a72 0x11ce06684538d9a 0xd9c1dd8b970821)) (q (w 0x27542fc856d0c12 0x29dc0f284730baa 0x64c31581e3081a 0x14e42ab81c9053a) (w 0x2e9a208c29110de 0x155c22980090502 0xd840368a3488a7 0x17a420685790aee)))) (q (q (q (w 0x116c2ea84110f46 0x7940ef84530bb6 0x72414e819303c6 0xa4443785390aae) (w 0x16ac20e8874881b 0x8fc10d88770e2a 0x345e280ad0e7e 0x15dc20683a5075a)) (q (w 0x1e8c2f486530f3a 0x114c2ea85db0822 0x8140ef81e30f12 0x79414e81930402) (w 0x7240ca855903b2 0xa4443785390aae 0x12d439185e683cb 0x180c2ff82350ce2))) (q (q (w 0x249c39385a70472 0xb5415786af0842 0x2e9c01181230eb6 0x1e2c2ab8195042e) (w 0x6bc4698604846b 0xa6c3c682350f12 0x9b413a8279052e 0xa342f885d30baa)) (q (w 0x15dc58f8193075a 0x16442cc87a10f3a 0x15642df862b0ca2 0xa4443785570392) (w 0x7942c185890b0e 0x2fec14242358a72 0x24ca11cc191035a 0x2b439f8be3047e)))))) (q (q (q (q (q (w 0x1564229896b0786 0xa442ab819510de 0x7942c185890b0e 0x19a2146c7890a72) (w 0x1140ed82cb05a6 0x1acc10d821f055e 0x8fc2d3871f0cf2 0x2e9c5e280ad0e7e)) (q (w 0xa3417e827f0f16 0x175413682390f12 0xd8c1d283ad0bf2 0x15642bc87a10aee) (w 0x21bc2ab81c9032a 0x6443ce85890522 0x168c109820d03ea 0x7942c1823507be))) (q (q (w 0x114457c42398a72 0x15b41b385eb0ba6 0x7941ef829110de 0x8d43d182390a72) (w 0x160c148886f0b5a 0x275211ac53903ca 0x2fb41be819304f6 0xa4443785570392)) (q (w 0x8d429c81e50b06 0xd8c2f58b348473 0x28c42b68366851b 0x174c0c98599051a) (w 0x155c0e480cd04f6 0xf7c2c1829110de 0x8e411a853903ca 0x6442f885a2846b)))) (q (q (q (w 0x27541b3856d13d6 0xf7c11c82350baa 0x155c0e481e50b06 0x79629c829110de) (w 0x1e3211ac3bf0805 0xf84200423988ca 0x13c13dc14d00e6 0x21c5b380ad0162)) (q (w 0x2c2146c1c70342 0x1c00f80ad04f6 0x9ee0e3828d0372 0x53403983e10805) (w 0x8ac05680b1009e 0x9ec01381b9010e 0xc8c1864073838e 0x1f04257875c829b))) (q (q (w 0x12a4257876884f7 0x1dcc255881c851b 0x12ec3b2428d851a 0xd9421e42918ffa) (w 0xa44402429786c6 0x3dc0064291851a 0xb2e2ad879c853b 0x64a169c055044d)) (q (w 0x12ec3cb437d833e 0x1d6c32e86630f42 0x3d43c943e18f1e 0x3bc22b8bfe8803) (w 0x492206c4a90f26 0x2222208c03301e6 0xb4c116443d83d6 0x114e0f2879e85a7))))) (q (q (q (q (w 0x11ce0e781c90459 0x279c02c85bb0455 0xc340f38a3a894b 0x139c27a44ad8616) (w 0x18cc2d444b589de 0x1ce437c87150a4e 0x15a631985268acf 0xecc0ed869b0dad)) (q (w 0x87430d861d0092 0x16342b487030cf2 0xeca2b4c5a90b16 0x149c02484fb156a) (w 0x230410e861b1586 0x15a438f871d0cf2 0x159c1fa83f706d6 0xe8401f40498826))) (q (q (w 0x1cfc0bc879686d7 0x15a606b81268acf 0x30022b6c20d0b69 0x144599456f8196) (w 0x159e2b3878e8b17 0x29ba2c6c0f91849 0x1c04945ad8982 0x2408040918122)) (q (w 0x146c2d6409381fe 0x4061418c2c81ff 0x2a2228dc00b1745 0x81c2d045ad82ee) (w 0x27542fc85d4840f 0x17a600e8a668b6b 0x4de0038009026d 0x1d622f6c3bf1765)))) (q (q (q (w 0x1de22f9c7fb082a 0x1522304c73d082a 0xdb4414460b86da 0xa6415f463d8ff6) (w 0x230429687968c93 0x1b3602c8bf68d2f 0x1b562a98a910aed 0x1e8a373c6630f2d)) (q (w 0x174429e47018cae 0x1d3420b87ee8e37 0x1d96044800c8eb3 0x168a3fdc9ab0a8d) (w 0x22c21efc58307be 0x13b23fec0070786 0x2fe2402c53f0ba2 0x30c09c482983d2))) (q (q (w 0x21c60ef82269083 0xafa439c053011d 0x9fc603488981ea 0x236e28b89a091a7) (w 0x1ed2341c6830135 0x156c2ff427b84f6 0x24ce13c879e8f6b 0x174a4d5c1af0a79)) (q (w 0x115450245d388aa 0x27ae09884e89377 0x1e7a4f8c9e70621 0xf145194a018bae) (w 0x28d65d78584944b 0x8aa520c1350f29 0xcb456c4a6784b2 0x8ba537c311061a))))))) (q (q (q (q (q (q (w 0x229c3cf4a778106 0x2aa606183109513 0xafa55ac0250585 0x2aee13f8aaf0046) (w 0x8c0d28ad9057d 0x2b0612086ca957b 0x1272561c6510f45 0xe744cc4acd8942)) (q (w 0x1dd2599c49b093e 0x163414e4b61918e 0x2de61c28554853b 0x2e2e00f801d0585) (w 0x25f6188805312f9 0xc225d1c1ab045d 0xcac558497d92fa 0x2f86197837c9563))) (q (q (w 0x1d6a600c96b0e25 0x8342c14c0781ea 0x8fc39f4c2587be 0x3413e830a985b) (w 0x318607b82be9873 0x100a631c1ad0579 0xb0a633c05500ba 0x1e6a56dc2bf15b6)) (q (w 0x31a63d181ed0c32 0x186c2bf8b070f29 0x7c430b879f0b6a 0x1e8c32e8c69001a) (w 0x64c0cf81a5064e 0x317a634c3230642 0x185c3cf4c6b864e 0x4d4635879498db)))) (q (q (q (w 0xb8415f80c3001a 0xc8c1908193034a 0xb8415e8c690622 0x31a619183210326) (w 0x31b2635cb7b0f11 0xc9c3d18c6904fe 0x31be1278b7a98d3 0x1e42638c13317ed)) (q (w 0xdb405c4c7386da 0x31d61df8a108173 0x26fc39f80731309 0x1e54204841d18ea) (w 0x186430d8b770f36 0x120c3cc879d0f46 0x281c62240738952 0x1e5420483bf08aa))) (q (q (w 0x186430d8b770f36 0x31124c2c6170f3e 0x1e6c3ca83bf08aa 0xf8420886190c36) (w 0x1cc3c989850942 0xc8c19081930686 0xd441a787990f3a 0x1e8430b879f06a6)) (q (w 0xc943ba84ff0cba 0x32039c3270f46 0x1e4c2088455144a 0x12841f084a9081a) (w 0x1e6c30d8b770f2a 0x1cc3c884130c32 0xd4c3d086170f3e 0xd0c3cc834f0cba))))) (q (q (q (q (w 0x31a419183210326 0xc9c3d1879709fe 0x19843ce83250eea 0xd4e0f2879a80e7) (w 0xf8630b86190f3e 0x1ce19387a300e6 0xb5425780e5110d 0x10466058c2a881b)) (q (w 0xc2a4c2c2df1431 0x2bbc4d94a198656 0x16402e898e95df 0x31160ee8b7c9857) (w 0x31a63f881990f65 0x3263ac43506cd 0x187c3e74c7785a6 0x6641344c798c46))) (q (q (w 0x1f040cc882684d3 0x272c59984e698f7 0xea441f4c7d88aa 0xe8c41f439f873e) (w 0x8ec1a54c7f8736 0x161432184e29903 0x320e22a8c2b078a 0x14c2c2864309d1)) (q (w 0xc42642c3c500aa 0x4d40f685870e36 0x1c64624471b9466 0x17042a34719847a) (w 0x177452545c18bfe 0x26442ff88570a8e 0x29ea525c8010ce6 0x7744a54c8784f2)))) (q (q (q (w 0x30560f18c149913 0x116c188857f1399 0x26ca645c133160e 0x229a646c8d30c0e) (w 0x265c3894c8f83c6 0xd2a648c4550bd2 0x16cc6124c93847a 0x2af416145b38b06)) (q (w 0xa045eb82be992b 0x2f5e51d8bd6992f 0x17d21f6c3ed0b45 0x1ac28f4c9988f2) (w 0x1f9264dc15d02b2 0x98a3a0c9870e82 0x9fc2eb49878396 0xb3c4bb8a3e993b))) (q (q (w 0x3286062849a993f 0xdb41fb4ca3819a 0x26960c889a4994b 0x329e109820d015d) (w 0x1b12654c1a10459 0xb645394cab89ee 0xc6618c831c94e7 0x76a18ec2410e45)) (q (w 0x9440c94cad808a 0x13dc3654caf8496 0xf142c344f789f6 0x86c656821e9963) (w 0x27d625b89f4995b 0xb0a655c4fb1955 0x31da659c1b101e2 0x31de5d281ad086e)))))) (q (q (q (q (q (w 0x32d609482770615 0x31dc5d280c50579 0x154c23986d4974b 0x25f60f3897c88e7) (w 0xc2a63bc1290019 0x4c452d4cb78252 0x17fc31c85a694b7 0x32e617281928c73)) (q (w 0x7b43494cbb85ba 0x32f622d897a8d27 0x1c6a65fc1eb0455 0x22c4ab471b878a) (w 0x22c0d5822c9983 0x33161e08b389987 0x64a663c3bf140d 0xf042014bed97da))) (q (q (w 0xedc2c24cc98102 0x332e1dd8584876f 0x275422e45938b26 0xcd43534ccd8bb6) (w 0x2b0620c8ac08d4f 0x200a667c41310fd 0x12dc2934cd18c46 0x25ac02c8bb299a7)) (q (w 0x77c2c24cd58b0e 0x804106858499af 0x10d621a843899b3 0x3221cc1ad1749) (w 0x74c5114ba581da 0x180c23585e69447 0x1a0403e446b8bfe 0xa7c15e4005800a)))) (q (q (q (w 0xa0456e407d8532 0x186430d880a8d03 0x336e30b880e95bb 0x1fe254ec1e71539) (w 0x14a429584a9082a 0xc441018340882b 0x185c2f24cdd8616 0x1b1439183d50c76)) (q (w 0xb341648b550ce2 0x22c11643d58466 0x18ee0458c328bcb 0xd325aacbf70f11) (w 0x25fa121c2cd0486 0x166c2c24c338112 0x336e30d8cda8b37 0x337e30c86171059))) (q (q (w 0x48a670c36d12c5 0x7a453b4ce38072 0x3396045822e94ef 0x105429484a90ead) (w 0x1e143048b16882b 0x20f42f98b168c13 0x105620a860909fe 0x30743a484130ea5)) (q (w 0x204c310883a8be7 0x186440b460999b6 0x3076125822a8ea7 0x2d1c3ae4cdb83ba) (w 0x262c3b04b4792b6 0x3943ad495b92b6 0x9440cf822c9317 0xede2cb83b699cf))))) (q (q (q (q (w 0x33a631086251059 0x64a675caeb0b01 0x3c45d24ced85ba 0x33c6312881699df) (w 0x33ce3f9861f0fed 0x33d63f686250fe5 0x1d0e3ab82d10e85 0x15f602e857d1501)) (q (w 0x1102509c23d1425 0x110237fca130dfe 0x1a1a540c4131646 0x200a591c4411186) (w 0x13e43654cf78c2e 0x2e446524cf989fa 0x18744094b918332 0x19f633e867e99f7))) (q (q (w 0x65433fc2c70585 0x1aaa67ec21f069a 0x203a67fc6370c5e 0x202e674880b0c3e) (w 0x33a600380090271 0x34060c98ad91431 0x340e0038009027d 0x1fda682c06b02b5)) (q (w 0x3640ad4d078c46 0x35c08e4d098a1a 0x34360e382c29a17 0x2b5a67dc62919f5) (w 0x9d44444ad785ca 0x35c0904d0f85ba 0x2dbe4608b6e9a23 0x2aa65bc27d196d)))) (q (q (q (w 0x168c2c24d1380c6 0x165410a4d158efa 0x47268bc06903c6 0x187c3cf4d198072) (w 0x34761f580aa9a37 0x14ea68fc27f0f3d 0x6643cc4a4d949a 0x334e2078cd29a43)) (q (w 0x348e39c86eb0171 0x20c2305c1990c15 0x204e56e88130c4a 0x2b7616884a90c05) (w 0x349623b847f023d 0x349e41586251019 0x2032694c2790615 0x1fe241bc8370c36))) (q (q (w 0x1212695c7b305a2 0x1c543758d2308ce 0x104c2ad800f0b56 0x1bda007c36d0952) (w 0x27543cf46f7838e 0x343668681249a5b 0x33ae1b3859719d5 0x32963c88ca50f31)) (q (w 0x31e43e986271059 0x200c30f87fe905b 0x200e30f88308fff 0x34be3cd86270f19) (w 0x34c63ea8627105d 0x34ce3cd86250f29 0x87c616cc2d0f39 0x18643eb4d358cf2)))))))) (q (q (q (q (q (q (q (w 0x1ef269bc79b0c4e 0x1e8a3dec7af0c4e 0x34ee3cd8d398c32 0x2a3e07a8a8f1111) (w 0x1e7a0b7c16f0e7d 0x33ec4644d3d8c46 0x33ee209879c9193 0x20ea353c2eb0d4d)) (q (w 0x1f4a69fc6230c3a 0x1f5e69f87d70c2e 0x109e0ec8589084d 0x1e4c3cc800f0f41) (w 0x1f4a007c7910f3a 0x203a3e9c6210c52 0x1f263e987c90c46 0x1d7a3e9c1770eb5))) (q (q (w 0x1eba407c7670c52 0x1dd269fc7b70c52 0x208a6a0c75b02d6 0x12ec3fc4d4386da) (w 0x346c3cd4d458ec6 0x156c10c85489a37 0x1e64652800f06da 0x1ce4427879f03ca)) (q (w 0x1be469786270c46 0x1e443ce84130a5a 0x3e3c987a10f1a 0x1e1210cc3690aa9) (w 0x1d6a652c83d09fe 0x1e0a0bac73f02ea 0x14ea0b5c76f02d6 0x96c1ad4d4793de)))) (q (q (q (w 0x189c3e84d498302 0x744d64d4b9056 0x337c401883a9a9b 0x13b42e88a549007) (w 0x189c410483b89d2 0x9c5ce4cdf8f9a 0x28c26a7c2c3093e 0x2bb44304d5196b6)) (q (w 0x8541aa81629aa7 0x352210ac33500ca 0x2c7c24e4355866a 0x277c1bf85d11a93) (w 0xcd403281609aab 0x2d3210ac21500b2 0xd9426c4d57810a 0x139609784e49ab3))) (q (q (w 0x10126a4c37f1a91 0x33144664d5b9132 0x226c44c8a3d14ea 0x1b541bf8ae7163e) (w 0x2afc0138bba9133 0x6041ad489b8e56 0x24ac2c24a75864a 0x2eee1bf849c963f)) (q (w 0x1fb2662c1ed0b0d 0x13626aec7c50c52 0x357e24d849f073a 0x5726b0c37f0cf5) (w 0x11543cf41818302 0x359632b82389ac7 0xc2415f80c311fd 0x9fc55d80730616))))) (q (q (q (q (w 0x1e8c2928d6518da 0x359e30b87a291ff 0x234a6b4c3e10f45 0x185c3cf8c8f0a76) (w 0xb840c983231ad2 0x1e8c47f82db05c6 0x99216dc6571aca 0x29841ad42e1841a)) (q (w 0x156c4b642e382fa 0x25b601381b491ff 0x2c926b5c6610f39 0x23fc3d04d6d847e) (w 0x784096814c91ff 0x69c0e785529adf 0xeec52a8aa69ae3 0x5f41ad4aa786ca))) (q (q (w 0x187c3cd4d73864a 0x16741f28ca69aeb 0x84c1f6459d8b3e 0xfb610b87408427) (w 0x217a2cfc3291969 0x9c45774741818a 0x2bbe1418c8a90bf 0x345a5ebc00917ad)) (q (w 0xa7c3244c8b84ba 0xf5616883d48c93 0x322a252c0890949 0x5c44e94c8b865a) (w 0x2a9e37a8aa693a7 0x2c6e2f480211635 0x329e3a584f30e79 0x8fc592c55b1649)))) (q (q (q (w 0x1f443e687d50e8a 0x345e10081f0996b 0x26fa6bbc4af0eb5 0x31cc3cc4d7986d2) (w 0x1f341b687c498e7 0x1d5431187449af7 0x1dc4311875e8eab 0x1db4313875e9afb)) (q (w 0x1d14314874a8ebf 0x2d661928b588e97 0xf7a16dc2db0dcd 0x93c3c44d7f8422) (w 0x23de0cf88f69b03 0x1b526c1c27d0019 0x12a43e54d85835a 0x36143c447c78f8e))) (q (q (w 0x10e621c87889b0b 0x1e5a442c4a91109 0x23ac3c44d8782de 0x1a5e34b872e9b13) (w 0x362e41c86171079 0x115451589a1141d 0x35240e488989b1b 0x138a44ccae71762)) (q (w 0x18a44044ae788aa 0x59c39f4d498f9a 0x1f120b3c75b0eea 0x339c0c94d079a0e) (w 0x34f669e878c99cf 0x363e3e586231035 0x1e843cb8b250e7d 0x20cc31187d0964b)))))) (q (q (q (q (q (w 0x20e431187d49067 0x12a466887c69073 0x276a668cd8f1072 0x1f146c8c36d0826) (w 0x364440b4d938f96 0x36466c986270fe6 0x1e823e3c7c70fa9 0x189c40b4d779aee)) (q (w 0x64a6cac7cb1b27 0x9f46304d9783ae 0x3f406184ac9b33 0xf0c58f8b02895b) (w 0x366e567800c963f 0x318221ec5890879 0x2fdc6134d9d8502 0x32fa613cc2b0456))) (q (q (w 0x3dc47a4cbf80fe 0x367e16c885291eb 0x6d26d0c7d30f1d 0x2f9410d41c7838e) (w 0x368e42f85b497cb 0x369613f89ef0a76 0x369e13f88dd1359 0x36a613e80f71305)) (q (w 0x3b4492870d15a9 0x1dd40968da49b57 0x36b63c78171001a 0x18be318862f11e1) (w 0x1ff26d7c3bf16d5 0x4bc5784db18102 0x149416d86649b67 0x237646e8ad49b6b)))) (q (q (q (w 0x26cc666864b09d1 0xc2c188853b00ba 0xcbc6804db793de 0x32dc0064db9861a) (w 0x2aba65bc331153a 0x14c0c9819f1836 0x229c188832b065e 0x2f5a60dc27f03ce)) (q (w 0x36da256c4ad0c82 0x24240914db784fe 0xf0446784e910f2 0x338e1728ce28247) (w 0x34066dc81e11a01 0x36da6dcc2db0f1d 0xb643ad4db78016 0x36f63cc8dbb90a6))) (q (q (w 0x1e226dfc5890c9d 0x218e4318db91b7a 0x314a6dec2db1b42 0x36d46de80f51b6e) (w 0x104c1b689ec9b83 0xf141e087ff19e6 0x37046e1cbd10762 0x36f407a8db70016)) (q (w 0x202a6dbc7991b6a 0x310a6e0c30d03da 0x1aec4938c490b12 0x3704189834b1016) (w 0x18844044c43847a 0x14f43c48c43104a 0x370e0058dc29887 0x86c2748b6f0d45))))) (q (q (q (q (w 0x21e25b7c1d900ba 0x112c2748a8f077a 0x48c4788d4f09de 0x2dbc1868c4f0626) (w 0x370c1618195038e 0x1e2411e8853058e 0x36dc6d38c430016 0x48e6da8db91b7a)) (q (w 0x2082494c92916dd 0x23c430f84ef151a 0xb94494830d0626 0x310c09188251a02) (w 0x8f46da8db71b4e 0x48e6de87891b72 0x48c494cdab0019 0x104c3c841239b7a))) (q (q (w 0x1ff435e88c10a5a 0x3334189853b0696 0x3d4629827f114e 0x314a5b7c00b047a) (w 0x1645b78da7026a 0x36e43c4813500a6 0x36f449481231b7a 0x1fdc31087ec8247)) (q (w 0x16ac204841306de 0x202c35d855b124e 0x3704189834b0f32 0x8f42008da70a7a) (w 0x12a46de87891b72 0xf4547436f8246 0x144c68088e305ca 0x2f4451984e90896)))) (q (q (q (w 0x1ffa3f6c00b00ba 0x24a60058bd1078a 0xb946868ce30311 0x112c48e8d01151f) (w 0xc4462789290936 0xdbc2008da70fda 0x36f46da852505b6 0xdbe09184a90942)) (q (w 0x1adc15d887717b5 0x7640c9834b05ca 0xc4450c8313065e 0x2e94006827d1872) (w 0x36e411e8db506de 0x1c621b7cdbd0f12 0x2a3c2c481b50cfe 0x15bc35a84750c9e))) (q (q (w 0x260c24d830308c2 0x10046d387990f26 0xb6c005812d026a 0x1e4a200c7890a4a) (w 0xdbc200800d1b52 0x36d409184a10952 0x346a091cdbd1b72 0xc2c61c81ed04fe)) (q (w 0x36d43ba8331061a 0xdbe6dc812302e2 0xdba200c12d0ee9 0x36e4091817116c2) (w 0x1a741a541238f3a 0x3c6d88d2e86df 0x1cf2007c525164a 0x13a4277851314d2))))))) (q (q (q (q (q (q (w 0x15be3a287490782 0x13a422284ef143d 0x14946c8467f89da 0xf141e08cdf0952) (w 0x1e4c25488830cfe 0x48c06f886301ea 0x1ad658985aa8d3b 0x1d2c38cc0811605)) (q (w 0x1cf64868409083a 0x1e4a3a2c1231105 0xda44c7852914d6 0xffc416844509de) (w 0x20438c84ed09d2 0x29a43bc474b8782 0xf1427484ef0a26 0x1d2c3e286270fe6))) (q (q (w 0x1ad420484130ade 0x15be2ad823d1ada 0x126c24e84551135 0x128425487930e97) (w 0x1e3c3cc87890ade 0x36d416d869d0e8a 0xf14697456f8246 0x5c43ba851309d2)) (q (w 0xb6c2b788830f1e 0x4722b7c1231b6a 0x1d7a34ec0d102f6 0x343b18d7d168a) (w 0x20b41df89f88e8b 0x2c23f6c8ab0a7a 0x7244fb83af0226 0xe34067803b036a)))) (q (q (q (w 0xa0422d8bd90582 0x1fcc3fb89b918fa 0x1f143a486270c46 0x2e9400687ed012a) (w 0x102420988830e8a 0x35b435a82c705b2 0x1e242ad823d10a6 0x1f24582800c8227)) (q (w 0x72447a800c8393 0x44c25084a90f26 0x15bc0918db50f32 0x144c56741139b72) (w 0x1dd40e4c8831a7a 0x36e40898171001a 0x44e0918db50ade 0x102420989e70fe1))) (q (q (w 0x36ec07a800e871b 0x1d42007c4db047a 0x32d43a48627046a 0x27dc0e380ac846b) (w 0x138c2e882c0838f 0x1fcc3fb84ef0b0e 0x1de4313862314d2 0x8d40e384030f8a)) (q (w 0xb1c2048413001e 0x156c4298d6d0d6a 0x164026805b047a 0x1e3c0298883025e) (w 0x44c16d87890246 0x301c3a5400f8f32 0x128425484bb0f26 0x3e0918883001e))))) (q (q (q (q (w 0x3406480c31305 0x1dd2007c00f0226 0x1dd20e3c883025e 0x71c441800d0256) (w 0x44c3c7800f02e2 0x3e3ce812305b6 0x44e16c8ccf1ab9 0x67c600861f0fc5)) (q (w 0x9fc29e81930fce 0x3402091c1e70622 0xb4a11acc01033e 0xc34189834b0462) (w 0x15c11742d383ce 0x230422084ef09d2 0x30cc67982d30d7a 0x8d44058d01033e))) (q (q (w 0xcbc13f853d0246 0x79c18683110656 0xc74235412385b6 0x17fc1a4834d0526) (w 0x2afc16185bf058e 0x8d62ad891b032a 0x13a40f586430b09 0x1f743f18293878a)) (q (w 0xb4e3e186290c4e 0xc76209873d1ab9 0x16ac2d282310879 0x14b437e8927087b) (w 0x24346a4855b063a 0xa4e1498d2e88d7 0x15be6be8c830ebd 0x8d2235c29308d5)))) (q (q (q (w 0x1c5c35f884f1002 0xda421e871f0e2a 0x203c2ad80f5093a 0x2c4868d49063a) (w 0xc760f58cb0846b 0x2ffc22a853d105a 0x1e4c11a856f01ea 0x11ac25084a90976)) (q (w 0x18ac16d812305a6 0x175a091c00f1b6a 0x14f42c34235889a 0x16c09a8c1b1016) (w 0x1c242d342d380b2 0x16142c385890a6a 0x8bc11881951a5e 0x16c005855b17ee))) (q (q (w 0x48c169805900a6 0x1cd221ecdb5001e 0x2fdc2c489190462 0x35241c68585025e) (w 0xb4c21e87e119be 0x2c091805b00b2 0x48e0078db505b6 0xc42169c17b02b1)) (q (w 0x10f60f4838d84fa 0x2734063837d15a9 0x1f8c30f87e686fb 0x1db430f877088d7) (w 0x31c4bd84ef0b5a 0xb1c51b456f81da 0x12a413e856f0576 0x1ffc0c9819f08d6)))))) (q (q (q (q (q (w 0xc4c197837d1016 0x10f461c8a190a76 0x18a43ee446b84fa 0x2784089456f8f86) (w 0x109407680c7101e 0x1fea089c7c90502 0x1c9c6ae884f00da 0xb1c425860306da)) (q (w 0x44c16282bf032a 0x1f2421282810ade 0x139a089c4a90ab6 0xa042b7c45b172a) (w 0x14ec340882c8b4f 0x1ce451c8d068d03 0xefc27785290df2 0xa0427684e70762))) (q (q (w 0x10745054709819a 0x13bc04385890eaa 0xefc5b588b10b02 0x294c4f6473d8a7a) (w 0x341c209836d162a 0x15bc39ec53d0e7a 0x12a408986810e12 0x44e2ad846b0f26)) (q (w 0x30e456a8a1917c1 0x2e72235c0f704fa 0x1094140845913c2 0x2e72212c0f70f92) (w 0x115c34084ed077e 0x109607b846b084a 0xcbc30f837d1049 0x30e450c853b1042)))) (q (q (q (w 0x20921bec27d087a 0x1f346a486230b4e 0x34212811306fa 0x48c0078db505b6) (w 0x67c60682ba8227 0x2df4195832f0326 0x2df21bec80b03d2 0x327429d81e90c82)) (q (w 0x324099837d139a 0x216a1bec0cb0186 0x17740ca82c70a6a 0x175c16282bf0bb6) (w 0x1f2439e8792884b 0x190c2c0446b905a 0x11ac5ce83bf112e 0x109429e87c9105a))) (q (q (w 0x27ea235cbff0ab6 0x24642eb82bf0bba 0x3524311812b104a 0x2ffc23587e10f9a) (w 0x32406180cb06fa 0xb6c0918113001a 0x2fca089c00f1b6a 0x144c2734123996e)) (q (w 0x11ae1988c3886fb 0x4722b7c12d17e5 0x2fca2d3c12112a2 0x156c212468198ee) (w 0x220a212c7c91a92 0x722091c1230526 0x2fcc091800d08d6 0x5042b781c68247))))) (q (q (q (q (w 0x32c09584248283 0x1a0400680c90186 0x44c5f981230282 0x3e0078db505b6) (w 0x44e3e886291019 0x3e3d0800f0f39 0xbea091c29b02c1 0x33c0cf82a10232)) (q (w 0x11646ce8b05058a 0x1fda0a0c0f70502 0x1fc533416186da 0x72613e88dc838f) (w 0x32149cda90019 0x194c6d14425887a 0x9fc18881e90a76 0x5860b08824887b))) (q (q (w 0x3c30d86530f45 0x1c26329800e8adf 0x89a0a0c1410019 0x1d9a39ec253033e) (w 0x1d1616382d9115a 0x23223a4c6530c11 0x307c5ef474b8ca6 0x346d5874517ae)) (q (w 0xc4c21e8da71b4a 0x220c329827f0616 0xb6c2b787dd0e92 0x2c5e84745801e) (w 0x1d2661c830d00ba 0x32c23afcc190325 0x13b23bcc42503d2 0x12a43c988f511a2)))) (q (q (q (w 0x33451047c58942 0x1f466d2800c8f9b 0x32723edc7db0fb1 0x1f44185845b134e) (w 0x1cac00647ed84fe 0x200c3eb84e7151a 0x185c2d687708fe7 0x3b424587a30fb6)) (q (w 0x5541a0477181be 0xc4410180cf0c92 0x33dc3d147db84fa 0x1be437587710fef) (w 0x1f6c07682910a52 0xa4c00683bf0626 0x200c51284ed1872 0x1d143f984ef0fae))) (q (q (w 0x5823b8c2db0a4a 0xda45c7863d0c2e 0x1fdc25486ed090a 0x148c0f68af10526) (w 0x111426e84710b0e 0x14943f984ef0ee2 0x3c40186f50fae 0x200c3bc853d0e8a)) (q (w 0x194c29e87450fae 0x116c3e84161801e 0x1c2429d8d371462 0x14ec0b08745137a) (w 0x1f443f68cbc8527 0x175c23e8a148a47 0x13b41e2800d0502 0x1d140b0829309ce)))))))))) (q (q (q (w 0x1bd64af83fc8ddb 0x18f631e861d1af5 0x1bac24283690dea 0x13a427785290df2) (w 0x343c983c50952 0x111422d845508a2 0x11f4430838e8e13 0x18f437585d70916)) (q (w 0x343c986f90502 0xf141df85290282 0x13b43e286ed09de 0xb6c291870909ce) (w 0xa4c0b08745001e 0x18220a0c00f0ca6 0x14f40a0896715a2 0x22c20b0c7d71006))) (q (q (w 0x582149c05b00a6 0x176a0b0c00f0ca6 0x1e521c7c0c90196 0x2bd40a045238ade) (w 0x194c69b456f8a46 0x14ec1c7800f0ade 0x2b4a2b7c14102c2 0x1df41a0818f1816)) (w 0x16c02c812d11da 0x182613f8653001a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2877773149089082458118),(7,9150666050926625734753),(8,827042477460455760500823244872),(9,846849518089030855946956030024),(32,515043509127709532471063355532),(35,53199119357155448965939336),(36,20771479608897131179524977966769889294),(54,1139545412208287850),(56,544755278406032920444406988938),(57,123158255870139),(62,103916131229862),(72,113261375783055),(73,117659959230615),(90,968386083359498375),(92,56831271426894235342291427456484769871),(93,534854176828936409132123234440),(94,8117414157133615882380),(106,64383048328715367900954771),(117,129204092354606),(127,9335146994218279608473),(128,1099011912359174291),(137,131956026589296),(145,66497856869826268782346380),(155,102265051635847),(157,119859250954395),(158,123709286916303),(160,614087779472378416523222196256),(164,121508115734677),(166,869297544030929050),(176,614091407983961807728637911072),(179,85772108693537),(181,8855139800492855271457),(183,85771571437601),(186,83572548182049),(192,66498041368780108440174737),(197,222104838832168),(227,1085463728873414795),(228,69520134534379144305860742),(242,16309379303),(254,61147003124512628533347499552801423432),(259,1080994218401956011),(263,76473081472792229632860314),(265,138554573168781),(266,584374196584054767858239045771),(268,127558852329543),(274,788223404620783751),(282,1099011914171326642),(284,2064570),(288,1842034374364004401),(289,11806208971389213605905),(307,1080969475564880016),(308,31435871654542306642878486),(317,9150548930945954291766),(326,1117015863091470423),(328,1117015867252736089),(329,8486466158036507517062),(331,1080981022584717456),(334,7932924208295196156042),(357,131949516365927),(361,56825306493165181198278796),(365,1581239),(368,8855504605810728960144),(369,7121271971551621914777),(377,75263602025646816876478609),(379,1116998273120780440),(380,11806208971939372072977),(396,1842040971433844776),(398,1058470171944280203),(425,16309346410),(426,869295894763380881),(431,216059672625224),(437,896308694488260742),(439,19647258394225192691089440),(446,1139531116342124698),(454,842273747041992851),(455,133605830647955),(463,1094502817254269129),(475,1139539912234213546),(476,954876934080757899),(484,8634062630277010899082),(490,4237311744192104740624806865147942091033550895),(491,1445708812874612768),(495,9298240006267967209642),(496,1892477),(502,1080969473349263407),(512,102814740209692),(518,4464580488031405129753),(520,842274846889312426),(522,7140032177226189398194071995605024),(528,3383607),(530,71031291808897980798419078),(531,71635164107590728847581198),(537,123709286916241),(538,132505379938449),(539,96768768532615),(540,1040432681274703918),(542,614091710621456779331247661210),(543,1080987069898670224),(544,12987016787981905813536),(553,15772475506),(562,2064443),(565,76471457997153916479946886),(569,74962256293718159898493070),(573,977380085656101010),(576,73752592536779443454320793),(588,7933045819780329840787),(594,1085481321395085451),(598,42041764522126512389750714998868492422),(602,9298167934925336166493),(607,136903762043084),(612,1040450275608289415),(618,1117015867454570648),(619,1094478076094660755),(626,8117553796212875042955),(629,1523837),(634,1135030266030686301),(635,1837537373954220104),(640,37480131907821365445066780),(641,8670983144970466771151),(653,8929066404873044705419),(657,9150621008333282263137),(674,13208413754460270772294),(678,1121524412602171542),(690,109962371203209),(691,123158188392481),(692,65288783476248604570755208),(693,981901830581215370),(694,130307833077937),(695,614088990132322578470288498720),(702,130305953980587),(709,111611974123661),(710,968374537145409671),(711,36574286156395326617550880),(713,1085496717511073962),(717,1058458625931321514),(718,76171182140358783877128334),(719,102816485187731),(723,455612715245090992391564951686),(726,4464548965583463874585),(729,1135036313881682090),(730,9298276039463032750258),(736,931039112868091513011654033446),(738,11437508310082001494038),(745,1099011914909573335),(748,1099002567986659442),(754,932341891634348167),(756,118211594018951),(758,1058466322848104590),(761,1080977169931051089),(766,972895730301067417),(770,1785915),(772,330794508407460974388624418205594777960582),(773,108202698242195238399959087),(777,131957033476281),(791,37783248837967956473675808),(796,7627097172625338603273428251639856),(797,1040445325188653191),(804,103916131229846),(819,3099395317538511470598),(820,164380478373928),(821,34456525915544702910005266),(822,222652312666118),(823,224851335921670),(824,224853617901608),(825,3449143),(826,34155991687204313848217632),(827,2810167),(828,3547439),(829,977397681265098894),(830,2203913),(831,542278793642921171429886263318),(832,58035339121919585296326689),(833,111526358554691710335696904),(834,3547409),(835,11806425149669892284448),(836,3449113),(837,216057524879400),(838,3187015),(839,213310893555784),(840,279794095952418218034696757270),(841,1058466321573306507),(843,1697980210727223328),(845,3350827),(846,55616380669045303061651592),(848,1445681871819423758),(850,34155991687194967395319822),(851,869298644347756697),(853,36574286084320138514333728),(854,120407060603014),(857,3547447),(858,34155991763778153507848224),(863,3547457),(864,2908499),(865,1135043461982617789),(866,222656742391880),(867,1090000867430719627),(868,1121531013698519208),(869,224306009833544),(870,792729752087707787),(871,990912328437907595),(873,3187019),(874,9150666051479267508390),(876,3023183),(878,3481935),(879,3514703),(882,3187027),(883,1581152),(885,3383639),(888,3514711),(890,1085484072322023622),(891,126455515504777),(895,279807093454708262015361998880),(896,1581180),(901,2941263),(902,1035929630799093894),(905,1058448728514674830),(908,1058460275534078091),(909,1058472370967634059),(914,1053937981860438171),(916,1040440377856114857),(917,1035943925054292115),(918,911181903773496907051444265040),(921,1445717610041311280),(922,34156139261156903793066016),(924,3383631),(926,1085468127255675049),(928,103366643605651),(929,9150404794861318774800),(932,599229175598801197092744413318),(933,16175022266),(935,8855419025868775497821),(937,128657893859424),(938,133053390389264),(940,8265069165717538734161),(943,6899893027718841974926),(946,932341339932188806),(949,74055672631994579234283722),(957,1135026963334570077),(958,129206173802669),(963,435806883542358030672054009992),(978,12322934001327489499206),(980,83022926962826),(981,1080959577744744497),(982,1044962120431952007),(986,13872496542763753201720),(990,128655344189494),(995,9150593984536695742522),(996,16242131130),(998,116010826260627),(1001,83569393803297),(1003,16913416378),(1022,8671005660219421343883),(1024,3449209),(1025,16913416426),(1026,8634098664021563957402),(1033,16913350874),(1044,1058449279075877039),(1049,133057014612080),(1051,138554573013104),(1052,136355683713144),(1053,623995230898868868974619549850),(1055,1094495120471548102),(1056,981870491076845706),(1057,14832836817),(1058,1094477525801844870),(1059,113813011112078),(1060,968358042658816138),(1061,36573843430029008950460454),(1062,1013423728900579470),(1063,3383655),(1064,9150621011627119288416),(1065,299615645461891771489036132384),(1066,1058459725644046478),(1067,11437526296992653131814),(1068,9150593986187708997784),(1070,783720353071489158),(1071,8966135536155247419546),(1072,1135043461982617785),(1074,136349643186265),(1075,1445722008624889912),(1076,36574175493949131160223792),(1077,36574286196931021798768688),(1078,118211527385238),(1079,1094503917638443206),(1080,1058442681200779430),(1081,927826745054322822),(1082,2072672),(1083,3383599),(1084,119311441690777),(1085,13577312604388730871887),(1086,36574286124867380446691360),(1087,299615645461932312132019552281),(1088,36574286124865180886564896),(1089,1786042),(1090,127243907148985244444270679),(1091,36573843362457421347078166),(1092,968375087236792473),(1093,837771247731761298),(1094,131951059804241),(1095,3099395317540793450536),(1096,3023151),(1097,3481959),(1098,1139543212648120490),(1099,1058466873409683663),(1100,74962330121229603585056975),(1102,972895730972352647),(1103,8670902062582974505095),(1104,119311240405195),(1105,76472675527300427052957836),(1106,105561236906039),(1107,1094478076094898346),(1108,116562259992721),(1110,1094475876802961555),(1111,1117024664621260968),(1112,8486466158039661658246),(1113,1040449725315334286),(1114,11142297321521979711530),(1115,1139547611231568050),(1116,1139543212648317130),(1117,106115288629401),(1118,1139513522008596634),(1119,55314591967526261657600136),(1120,3514721),(1121,2892097),(1122,1445708812874547232),(1123,102814874558598),(1124,16913219770),(1125,1013431426891784399),(1126,1040449725382910154),(1127,1139531116141191322),(1129,76171477315281164759933111),(1130,2629943),(1131,19647073926779507122053142),(1132,3449175),(1133,1013431426757615773),(1135,1950085030084919310),(1136,1040432131183337622),(1137,139103053766856),(1138,136345952133207),(1139,2892119),(1140,9150593972441799458873),(1141,106114953126063),(1142,103366643826827),(1143,1589797059895279630),(1144,29319845722916825407553568),(1145,842269349062525062),(1147,8670811988390934077609),(1148,1062978718233223343),(1149,986402131471908998),(1150,1139547611231699122),(1151,111230325498569833262211089),(1152,1094504467595583658),(1153,2892111),(1154,1094503917571162290),(1155,1085494517078286505),(1156,121508719665298),(1157,7674777888649368436870),(1158,15705260218),(1159,869297544366366874),(1160,990912328639307915),(1161,1044962120432017583),(1162,1040432130981970062),(1163,16912933043),(1165,13208413754460270542886),(1167,66196252509633430609363084),(1168,932347939015483531),(1169,118211795427475),(1170,842274297670213779),(1171,3481969),(1173,1135039063399211180),(1174,1080987070167130256),(1175,1040445877024571527),(1176,8929070911221921120426),(1177,102816485367922),(1178,6494024117452704669832),(1179,8080646800016091431062),(1180,1116998273120780461),(1181,932325396946477190),(1182,113809252556943),(1183,986406530055766216),(1184,968387732895285383),(1185,65289669010057027776749704),(1186,1544801199621603384),(1187,102816753819802),(1188,98967926169768),(1189,101716906614956),(1190,8633918497494601515146),(1191,102816283836477),(1193,19647258394225192691040270),(1194,936862532081139847),(1195,8633913992245169733770),(1196,9298167940976341516444),(1197,1116998270905163831),(1198,93469629595694),(1199,132505379938511),(1200,85222285721734),(1201,13208332681418425950255),(1202,851282596369686674),(1204,1058466322848465038),(1205,129207784038539),(1206,1035937327380496551),(1207,13872496541113814548536),(1208,1139543212648317098),(1209,1139531116342493384),(1210,986406529451647123),(1211,1445686270402904086),(1212,19647258430258388293386262),(1213,990912328639144083),(1214,842270998598623371),(1215,96218677321870),(1216,1117027414004367539),(1217,8486326530506415587462),(1218,136901614297260),(1219,8855301948225745174700),(1220,3023191),(1221,83568722632727),(1222,1013428127551529110),(1223,1094495120404332698),(1224,3449191),(1225,1040449725315760270),(1226,123709890977992),(1227,118211594215559),(1228,121510599164104),(1229,995413729243439254),(1230,968388282987135177),(1231,8855301946026721869968),(1232,123709622509772),(1233,968389382498336903),(1234,1116998273120706712),(1235,136355885326525),(1236,58337054090517623562469515),(1237,1089995916138832007),(1238,1094477526070509718),(1239,1094477526070542490),(1240,12987016787981636993041),(1241,1099011914909311159),(1242,101716906573991),(1243,1094495120471548054),(1245,1094495120471548039),(1246,1094498968963555482),(1247,1058466322915647686),(1248,118211594494102),(1249,4316799350066922192914),(1250,8154384215269987958920),(1251,118209782145162),(1252,1135043461982658740),(1253,120410617782426),(1254,1094498968359362743),(1255,127007620407462),(1256,8634067138824709456076),(1257,4612122915974116999197),(1258,133605831123122),(1259,109412682498185),(1260,1544788004408262688),(1261,29319698144468883111936022),(1262,64987548258139110620332170),(1263,1040449725517127830),(1264,9335146991469098057834),(1265,1013413832088191132),(1266,7674777888649368625296),(1267,114363102093451),(1268,1139539913509396685),(1269,990912328102273181),(1270,29319698112943136233275424),(1271,8966176068551893532811),(1272,7674777882602323132555),(1273,1085494518957400233),(1274,12987052816778052313120),(1278,100616656593031),(1279,55616491349509745386070151),(1280,134154512908402),(1281,1058459725509836934),(1282,118761685926023),(1283,114363102478471),(1284,968389382498762887),(1286,34156139369260888311283782),(1287,8486475169637500305608),(1288,8486466158589753508040),(1289,111225344855148633803726895),(1290,623996742240588306150480822446),(1291,8486331036855090659496),(1293,37481017459623294560436276),(1294,824256049930616982),(1297,1040455771153162409),(1298,1058466323049701515),(1299,936862535235461255),(1300,62870046267194771252543623),(1301,1058469622188753101),(1302,29319845722928921377816598),(1303,1058466873409683661),(1304,9298276039463033012434),(1305,986403780672577675),(1306,76171182131344440615600298),(1307,36573843362462369485094944),(1309,98416425255046),(1310,1040450275608510671),(1311,96718234826095207838384153),(1312,102814740209754),(1313,8634058125577939419334),(1314,9003105606939157643476),(1315,1117024664621220025),(1316,195164521971718),(1317,8539496118570289373311757392994342),(1318,8634098644228005576842),(1319,1040449724778430602),(1320,1950094376806318112),(1322,9298240006267967611082),(1323,76171182131347190535807180),(1324,91819019985034),(1325,8670960626971927077021),(1326,972895731106144394),(1327,824242854582960266),(1328,106115557032093),(1329,103916265373864),(1330,544757697290793403921059741836),(1334,139103053611165),(1335,6899906535768945041562),(1336,132503232192657),(1337,11806461196059701379097),(1338,7121285486749087408273),(1339,8670811983992216232071),(1340,1139544311555875029),(1341,1139544311555596466),(1342,123624987840968476690931730),(1343,846853145309220565352855535686),(1344,34155991763780352463994912),(1345,1040449725516685447),(1346,827043686533867342118183862342),(1347,62871706699349633019265160),(1348,846779546565165170),(1349,8966104026352293486731),(1350,1058466873409495179),(1352,127008761258150),(1353,1139516821147566234),(1354,986391685037965469),(1355,73450951463264434129682638),(1356,1040450275608019079),(1357,8929066404872709161106),(1358,846779546028187787),(1359,1058449279075721355),(1360,968358042658750598),(1361,118207768879242),(1362,63475173277808086433841299),(1363,76171255918323485374070989),(1364,842270998262898835),(1365,76171182131347189529133243),(1366,1058452027854921882),(1367,1094477526137757862),(1368,139100906021032),(1369,121510733349021),(1370,896317493198766215),(1371,6774587278111916776881606179225670),(1372,972895730502123655),(1373,1094477526137757831),(1374,6899911046515666509959),(1376,279803768429039432424491483185),(1377,2039932),(1378,136903761952921),(1379,547234786332095281645961289864),(1380,103916265439409),(1381,136901614207129),(1382,118210788769881),(1383,1094495670428213395),(1384,986391133134340230),(1385,73450729886136926427529384),(1386,842273746773524627),(1387,65288746528717261354746001),(1388,842273747646120104),(1389,8523238036351483216022),(1390,113643491624268673533354039),(1391,1950162546862784544),(1392,130306826453197),(1393,986403230916870298),(1394,1094478076094898330),(1395,1094495670428688586),(1396,1058466323519676623),(1397,1058462474557808840),(1398,1103511116020621519),(1399,8966176086144348250259),(1400,986399382491603098),(1401,8265136760399987286172),(1402,986391133134405766),(1403,120409073868934),(1404,1785981),(1405,819750800968704143),(1406,121510599155912),(1407,8966176086144348250251),(1408,73450914497694500866113670),(1410,1094493471136735379),(1411,1094495119531794579),(1412,1058460275534569670),(1413,1085485721589465289),(1414,133604757094517),(1415,1094477525197996179),(1416,62871485144761566481203340),(1419,12987052816778589241376),(1420,1044962121035997319),(1421,73148055835457595490033799),(1422,1040450275608486035),(1423,623994324019910590635405590667),(1424,130306356682952),(1425,279803768724178326555694850080),(1426,614085964644618292200747696160),(1427,8965964399367460831366),(1428,972895731106570441),(1429,8966104026902922125513),(1430,106115557187752),(1431,106114953126033),(1432,1117024664621359281),(1433,995413729243398294),(1434,74962367014719950362837190),(1435,116008611299462),(1436,116009685147786),(1437,68613440138143526198296711),(1438,972895730904776839),(1439,128655075008566),(1440,8892389100502855794830),(1441,1013428126947156118),(1443,1116992773347090489),(1444,1058448728716075162),(1445,1094503917571096746),(1446,968387729405624455),(1447,936862535503962251),(1448,103916399558813),(1449,123709890822301),(1450,792727003308638254),(1451,102816485294234),(1452,986394433816969373),(1453,133605831155925),(1454,792729753027223687),(1455,1058449279075868826),(1457,932356186829086859),(1458,981904030141407378),(1459,8486322025257252274310),(1460,896312544523829383),(1461,120960977551507),(1462,1044962122311000233),(1464,70730204160228680669446282),(1465,1094478076094881962),(1466,71032730812578761746538634),(1467,309521583996816496009782427728),(1468,1044962121572728967),(1469,1040428282691272873),(1470,103366643761299),(1471,8633913987295756763182),(1472,2072688),(1473,1441257437901750304),(1474,7933036814230610911367),(1475,968388282986668167),(1476,1139531116342476954),(1477,101167351849095),(1478,113811198722191),(1480,255041945181199821217651351566),(1481,7969961829221534875782),(1483,972895730300936330),(1484,9298023808193931870364),(1485,8966135548799832473746),(1486,8486470663288824971398),(1487,1094498968963571890),(1488,73450582456316567458594962),(1489,824254950485901447),(1491,8523413684433464967302),(1492,58337496812368794716569736),(1493,968391031765778567),(1494,73147133372170714242826386),(1495,1135039063399309484),(1496,1040455773166624934),(1497,986402131404865678),(1498,1040449725651321031),(1499,69823804979453883109982342),(1500,1058470171944542378),(1501,1040450275608486038),(1502,129206173646957),(1503,128107534688406),(1504,1445686270402904102),(1505,1135039063399170237),(1506,127008760782983),(1507,1974336),(1508,9150666052579047956630),(1509,1139531115805253786),(1510,1040455769877831815),(1511,129206173147179),(1512,599229175598864247485581377675),(1513,1089992620221554834),(1514,8486511180284925698087),(1515,1099011909875818634),(1516,9335146996416699236506),(1518,1035947225669755014),(1519,74051170959814380025741344),(1521,113259361722383),(1522,11142698173774585741350),(1523,62871706577752443885592712),(1524,1058469622188712090),(1525,138553095626845),(1526,8892389113697330872488),(1527,12322934001327489499150),(1528,85768417058849),(1529,105563586043937),(1530,76171182131347188388020378),(1531,792729753094414482),(1532,846779546095444138),(1533,130304678682797),(1534,6936818043812968784040),(1535,945838393240854617),(1537,842272098110234792),(1538,134155586650226),(1540,1094503917571063974),(1541,102816753819818),(1543,76473487157030168680571050),(1544,995415378779332754),(1545,65289410570967669760229511),(1546,1139539913509134509),(1547,1139539913509036205),(1548,842269349196808334),(1550,788225053955334286),(1552,36574175471427282584936465),(1553,73450730012249808406995078),(1554,9298240006267967250602),(1555,73450324183863695800156299),(1556,1058470170803527855),(1557,1094495120404078731),(1558,131951059410991),(1559,995413179554291858),(1560,7969961829223346929810),(1562,6899893028269067485329),(1563,96217066512527),(1564,6936818045460759527558),(1565,1085466478122492072),(1566,132503232192687),(1567,1085496717980590253),(1568,1058466873409249419),(1570,846779546028318867),(1571,13577348635934797389872),(1572,111225640025577860217970735),(1573,65289410570967669760229521),(1574,65289410719586457463455889),(1575,1139531114798727325),(1576,1785971),(1577,1982682),(1578,1094498967956816050),(1579,134155586912370),(1580,2810159),(1581,990912328639144093),(1582,2072640),(1583,2064475),(1584,968375087236792467),(1585,1040432681274720431),(1586,2064602),(1587,114363102224523),(1588,8486430115490425069607),(1589,1040428282355720238),(1590,1982589),(1591,1040437628540108969),(1592,8080516174183870578843),(1593,126457662332999),(1594,1085484072456224913),(1595,842259452384067718),(1596,15704998003),(1597,9150620988537844391975),(1598,1094495120403939478),(1599,1094495120404390089),(1600,11806208974138395328529),(1602,1139539913039011979),(1603,1139544311555645621),(1604,6899915548466362048683),(1605,8892389092256384262289),(1606,9298253512116429856951),(1607,8966176069101918019757),(1608,73450914497709894297575559),(1609,11806425149670160719904),(1610,6899911046515666370695),(1611,1099011912090706067),(1612,1135043461982863577),(1613,41875225666782005104206695762565955729),(1614,1099011913835569335),(1615,279794095952431733781381193750),(1616,972895731106341011),(1617,118761685672083),(1618,9298275991627162722397),(1619,8043483056850581823504),(1620,792729753027199111),(1621,1824026575072108616),(1622,747805852612901954708832616486),(1623,98967926202513),(1625,1040432681274515591),(1628,833266548458487961),(1629,101717107900569),(1630,1094495670428459155),(1631,1058442681200550027),(1632,70729798237268071574225031),(1633,932345739992227975),(1634,1058470170803527819),(1635,1058466322915647623),(1636,986402681496150155),(1637,1062978719374221482),(1638,8966135553199758000274),(1639,299615645461932311582263738393),(1640,9150675054829426393177),(1641,12987052816778924777545),(1642,8670987648569691422859),(1643,1062978718233125037),(1644,129206173704365),(1645,842269349196734606),(1646,76169411027718040785748122),(1647,128658297012326),(1648,108202661326189092844003375),(1650,932341341542989959),(1651,6752319075129433923726),(1652,119857237680263),(1653,9335110971468507898056),(1654,833266547921584281),(1655,100615582834826),(1656,128657893621851),(1658,128657491869774),(1660,1837521980522823709),(1661,131947905556559),(1662,6491118844266153468700924303376398),(1663,37783396393906147640672288),(1664,9334894775043940892811),(1665,119859250946183),(1666,66498483964537087903039633),(1668,66196547657538609962229900),(1669,55617266144289887205113992),(1671,1094492919233421465),(1672,65288783476248604570755222),(1673,62870046285209169762017416),(1674,76171182131335094766903466),(1675,1053939631262097546),(1676,55616823422429918951276689),(1677,1982698),(1678,66800826302568819349110920),(1679,102816619585650),(1680,126447528566823),(1681,8376917447770257617167462351634511),(1682,8154420235271450837128),(1683,131957100593264),(1684,1094478076094881946),(1685,9150512902143969075257),(1686,124259109585010),(1687,1917114),(1688,136355146842232),(1689,1917146),(1690,15975961310911032246286),(1691,16913350842),(1692,2064491),(1693,2064618),(1694,1982650),(1695,119859251167286),(1696,85772108308513),(1697,8855473044873370263623),(1698,9150512885652569923662),(1699,73450730066282560789627019),(1700,126458468450406),(1701,131957100331120),(1702,8965959893569615552647),(1704,9298276039463033053394),(1705,76171477324293313964662969),(1706,614091710584567810178229362838),(1707,968387729405649031),(1708,9150593986187239162008),(1709,74962256302714915336290446),(1710,119860593377358),(1711,74961665925842512922214550),(1712,8523373161384681005198),(1713,120410953375858),(1714,1581242),(1715,2064499),(1716,2064615),(1717,1581168),(1719,869297544030822539),(1720,1040455771018895529),(1721,7121285486749087408281),(1722,1917043),(1723,136349643120727),(1724,1058466322915647559),(1727,76171182140359338062487722),(1728,106114751733806),(1729,842273747645841542),(1730,74962256293718160435380270),(1731,123155772473377),(1732,106114953125934),(1733,138555110080632),(1734,601709891971112877298493800648),(1735,133055940870240),(1737,128657893621819),(1738,128657894359136),(1739,70124486750212318741971080),(1740,968376736571383955),(1741,8966108532147924058246),(1743,299615645461891771488432029721),(1744,105563317608481),(1747,73450729886136376067539078),(1748,69521167570066619963170950),(1749,69520134534379144507187334),(1750,343045836853370347703908058280499616686113),(1751,1058466873409659027),(1753,986399382491603083),(1756,1499200),(1757,376370346118227025904720535584),(1759,1139544860908814445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573594,get4 s2573594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1642c2859118c9 0x3c0a0800d00b6 0x724464463d8ade 0x194c0a0863d0186) (w 0x1645a041c9801e 0xf1a31ec05b00a6 0x8ac2de858507f2 0x15d4126859503be)) (q (w 0x67c1b183650326 0xb142eb82a310c2 0x32406180cb057e 0x724329863d001a) (w 0x5842b7800f0282 0x16142c882388393 0x1824006805b00b2 0x15bc007814105b6))) (q (q (w 0x194c11c43f982c2 0x3c1fc81330c13 0x16f20e4c1c90282 0x9342ca88810812) (w 0x67c1b181930aea 0x177416382a310c2 0x175c15f82c517fe 0x3406480c30196)) (q (w 0x15bc0e486530c7a 0x506007814102c2 0x5860bc81770e75 0x1a020bcc65318c9) (w 0x36b20e4cbf3025a 0x368413f8dab117a 0x10c438c43f997e6 0xb6c1fc88828adf)))) (q (q (q (w 0x220a2bacc530282 0x15d416d81410392 0x21e41de8af08aeb 0x78453746818996) (w 0x9c43408ad70326 0x359a340c0f51306 0x1a043cf87490662 0x36842928567001a)) (q (w 0x15d469e8bf302ca 0x3682340c2db0282 0x188c3f346ed9b56 0x1bb469e47098f86) (w 0x1a0616d81410d02 0x34bc11c83c51795 0x3b455246ed97e6 0x1bb4006845b0502))) (q (q (w 0x2fcc6d0868107f2 0x1ab416d81410aea 0x50416d857517e6 0x1094235880287f3) (w 0xec63a446b97e6 0x1fc49a8d09015e 0x1fe12c81c700c6 0x2fcc03f843d08d5)) (q (w 0xb6c6d085250ace 0x5040b283f90a46 0x33a21ecd3d001e 0x34421e845b0502) (w 0x3c03f800d01da 0x159c6d083f902ca 0x5042918bf30a4a 0x148c5f986ad05b6))))) (q (q (q (q (w 0x332203fc2db0282 0x1fc3d041418862 0x10f632a87a287f3 0x1ca2235c8d31575) (w 0x195452b452384fe 0x1a066dd879c8aeb 0x1bb61168c89045d 0x281a39dc0270939)) (q (w 0x2b6c1444745827a 0x184c0c7818d0582 0x11844d142898aee 0x2c6a160c0091756) (w 0x79c18846138012 0x8d62f782348e93 0xd1a2f7c0570809 0x1afc38a87270c72))) (q (q (w 0x2f4231cc711109e 0x138a3b8c00b026a 0x11d408f4779877a 0x1f4611587888f8b) (w 0x1f6e1de813509d1 0x1f9e1e089e709d1 0x1a86343823d0d41 0x6b43c447ed8f1e)) (q (w 0x1fde58e800c8fe7 0x27423fdc45712f5 0xf1427147798ef2 0x4f2401c9d10fff) (w 0x7a43c4480b8896 0x203e1da89a0901b 0x1dc2412cb9309cd 0x197c3ce47718782)))) (q (q (q (w 0x216e4c58792905b 0x1e22431cb490f11 0x66442b489b844e 0x20fa455c7bf1046) (w 0x79c5b348bd976a 0x234e1cd849691a3 0x37246ec38312d1 0x37608f81250542)) (q (w 0x1ec247ac3e50b01 0x7424e491992b6 0x5cc3ad491d8042 0x5d60ba87969253) (w 0x147e1b083630a3d 0x5843b481730e99 0x5ce1bd80b482c3 0x176a49acbf30f2d))) (q (q (w 0x254624d8b9b018a 0x259e06880ef023d 0x14e41f48a790a41 0xd84579498b952e) (w 0x27de67d87909373 0x3e455c49f98ca6 0x282e11e834693f7 0x1e6250ccda10f2d)) (q (w 0x222c2b445458a8a 0x2d1c1a6488b850a 0x1d6c0b48774943f 0x1cec6d341698f1e) (w 0x9e4601473b935a 0x28e66508c309443 0x2c9a529c4371531 0x28841854a67953a)))))) (q (q (q (q (q (w 0x1a40f84a21861a 0x3e44d64a6980c6 0x16463b4a6b8362 0x299a547c8a715ca) (w 0x1eb2533ca9d18ee 0x29ac5474a99870a 0x2a0611e8a80954b 0x35ca514c0831451)) (q (w 0xc4c5fc4ab985de 0x23e255fc3490462 0x283a56dc3e907ba 0x292a579c47108ee) (w 0x11f464e4a4b85a2 0x19546324b0388e2 0x2044312882e9627 0x1a2634486b8962b))) (q (q (w 0x1e405b84b10ccd 0xacc2b0852900f6 0x292c460821f10ae 0x1ae435e88770842) (w 0xb440cc834d0d6e 0x199e258888e8ac3 0x223e63286551315 0x31a43438a4b0d71)) (q (w 0x1ece3f8855b0f66 0x5b63ba816d0e7d 0x1fe469587b30fe9 0x334c18b86668f67) (w 0x1ae437d83490a52 0x6c48e89c48ccf 0x18021c4c49d0712 0x2dc1c484a11386)))) (q (q (q (w 0x19cc45582b301be 0x8dc11986671002 0x6642b0823107da 0x1e0c411881905a2) (w 0x1ecc1e784ef106a 0x1ae40cc8a4a8713 0x2c8c343881510a2 0xe243d083cf85a2)) (q (w 0x1ecc4dc860509de 0x1efc2ad8a808713 0x1f042b0c7b90f76 0xd321c4c7b30712) (w 0x13bc1c44605957e 0x2b6c3c48653126a 0x2c4c4dc8af30a42 0x220c6998c65111e))) (q (q (w 0x1c4433c8be48713 0x1f940cc855b0a8e 0xe243f087e90f62 0x16043c481d90a6a) (w 0x14841ee8adb0b0a 0x3194329864315e6 0x26e4699888f1106 0x33c440343899626)) (q (w 0xb445918d2687bb 0x208443f876c8ccf 0x202443f87668edb 0x349c209876d0c4a) (w 0x1d9e4ad8b1507ba 0x1db627783cf1a4d 0x158427783cf0f39 0x9aa1e7c7b30f42))))) (q (q (q (q (w 0x8040a2814b0156 0x24745298a21045e 0x273c1d48571075a 0x158653381af1532) (w 0xf743d0866719e9 0x13bc53685610f12 0x190c54b85190662 0x220c3c58c650ca6)) (q (w 0x1db43d045618712 0x1d9c0b98a670f12 0x15843298a6d19ea 0x319428e85190662) (w 0x1eda2b8c8830712 0x15c62b88667967e 0xf1c47c83cf0f11 0x13bc2b08571153e))) (q (q (w 0x146444183310a3a 0x319432186530712 0xec4b3800c879f 0x1e5c6d084cb02e6) (w 0x159c6998a9f14da 0xcc428e83cf02ca 0x31941c485191106 0x190c1e388f88713)) (q (w 0xf1e198851d153a 0x319432b83890f1d 0x229a1c4cc650ca2 0x321e7cae500b2) (w 0x327429d845914d6 0x191c31f88ed1366 0xe24632888304fe 0x3e400787968ac3)))) (q (q (q (w 0x323a26cc4d90e76 0x32e44444571865e 0x148456d84d91a1e 0x9fc58989b91316) (w 0x319432985711606 0x13661c488830ac2 0xfb43cc8b250f39 0x7c25080a90ace)) (q (w 0x26b439d89870032 0x52c07c8abb0f12 0x2a945728a8f028a 0x136428c8331078e) (w 0x158444185710ca6 0x319432b8c650712 0xb120a2cc650ca2 0x74117414b853a))) (q (q (w 0xa7613e82b9001a 0x1e2a1c4c01d1745 0x95c3c443c790b6 0x13660138ab484af) (w 0x6da28cc6c91489 0xed446641b7803e 0x158600e86128a43 0x1c0a114c2290f11)) (q (w 0x18c0ad461395be 0x12cc25c86ca8d93 0x12e6461852c8967 0x318239dc0810809) (w 0x3e459e427384e6 0x26e20e809a8ecf 0x29ba3b6ca6d02c5 0x8044a547838262))))))) (q (q (q (q (q (q (w 0x1c00580fc8f67 0x1a1c34481088f6f 0x1a26481852a8213 0x1cae004872b1739) (w 0x33f2404c2c713a5 0x2b72410c6bf0cf2 0x210c059485b8ab2 0x55c059488f823e)) (q (w 0x28e05181629157 0x2ca366c00b0d99 0x260208bc15b022e 0x286a481c64f0ca2) (w 0x18bc23682950832 0x180429685290ac6 0x1af440088c10c06 0xb6434381090d72))) (q (q (w 0xc4c6df4109847a 0x1afc493834b1426 0x8f429687030dfa 0xc7c64942958826) (w 0x158e25d85288833 0x18be1d1839d137d 0x1d924a5c4451939 0x9f4554476599ca)) (q (w 0xe261c480fc92b7 0x1fa24c0cb71080d 0x1b641fa498b80fe 0x12242ee894a8db3) (w 0x26e617382be9297 0x2fd24e2c1ad0aad 0xafa509c5830b2a 0x94c3c44a1b85ba)))) (q (q (q (w 0x294e62c848c948b 0x2462533cc0b1261 0x1c4c3c44919968e 0x2a0611e867494d7) (w 0x3072302c1e90c09 0x9e44d54a9783be 0xefc27649ab94ee 0x145e28b8d04954b)) (q (w 0x22fe01980f1117d 0x98a554c3250619 0x2fe255ac18f0322 0x2afe0ee83230492) (w 0x6de11581b7044d 0x110256dc01f0371 0x33414344f189e2 0x2bce20e852a95bf))) (q (q (w 0x3392581c4130a59 0x1d941174b15835e 0x25c60f489708ecb 0x175a52dcab314b5) (w 0x63c13c8a21185e 0x1c9418441018202 0x32c22e47258616 0x315258dc47109be)) (q (w 0x2c7643785390736 0x13b44e7845b14b1 0x11f44544a5995c6 0x34064808d0bae) (w 0xff42038a5909be 0x15542db844294b3 0x21400f88cb139e 0xff41f1840714b2))))) (q (q (q (q (w 0x20141888d2e94b3 0x1540298ba71696 0x29662038a59000e 0x25be3e0896f0f75) (w 0x170c53f861b0bcd 0x1c8c374848508d2 0x2a1453e86d68dd3 0x348c242835d088e)) (q (w 0x18a431387390dd6 0xd761b6852d0df2 0x111e01d80a10ed9 0x100c202839d15f9) (w 0x8bc029829c873b 0x14ec4e6429d8572 0x7a455781ad1672 0xb443e146d783ce))) (q (q (w 0x9343c447238faa 0x86e11e821a8edb 0x110a53ec25316f5 0x141c3e44a858746) (w 0xefc66a47c98fae 0x1b6636c85a895fb 0x312a543c3db150d 0x12e45394b2382f6)) (q (w 0x2c961df884694e7 0x7a411581c30e25 0x4841d589988457 0x257c04843ab823a) (w 0x4a40ac4999886a 0x2cf62ad8268964f 0x1702051c0a70145 0x13b2053c7110e62)))) (q (q (q (w 0x89a2e0c4e912b2 0x9c6138873d1876 0x29ba4acc651122d 0x1afc5c14a6f825a) (w 0x2d065f58796967f 0x24d42b3812d0d91 0x1d6440c4b4582ca 0x2a42b345f38be6)) (q (w 0x4b427a475982ca 0x7a42c144f5826a 0x201e3148806968f 0x2d8635f86870f39) (w 0x1f3443089b90a31 0x273466689d5018e 0x64a28cc27f1366 0x122a5b7c1c5128e))) (q (q (w 0x69c56a4b7181ca 0x16448a82929707 0x101c1ed84048527 0x6d44b68a26971f) (w 0x25b62228484836b 0x17bc37a4a2786d2 0xdfc51e844d12be 0x64c4be89829727)) (q (w 0x343c44480f505ca 0x345c9807f0ee6 0x20ba4c1c27f160a 0x22b464685390c32) (w 0x20425cac83d001a 0x2e6e41e81350c36 0x153c557807d1971 0x1744af840713aa)))))) (q (q (q (q (q (w 0x26bc633820300aa 0xfe45ca83cf1736 0x260c3c982910952 0x1964329827f0942) (w 0x1d840b089da9307 0x1f406f819305ca 0x153c3c989ad155e 0x101c4c989d506d2)) (q (w 0x174204843112be 0x9fc633820300aa 0x37c5164161879e 0x1e4c1b4854f135a) (w 0x257c4c9840713aa 0x13d402d80530812 0x9fc0b0831113ce 0x21f45ca41618ca6))) (q (q (w 0xb1c2ee82a305f6 0x1dec5f98c9d034e 0x231c06582c5057e 0x3413f80c30266) (w 0x1d843e98bde85f7 0x2abc0768bd7058e 0xc4c13f81ad11c2 0x14e428c44f595ca)) (q (w 0x120c27a894d15de 0x26bc572820304fe 0x116407b849e89eb 0x2e543b9451986fe) (w 0xbec28c879309ea 0x19643298161001a 0x1e5c32c83f91306 0x13d663389f082c3)))) (q (q (q (w 0x257c23c846f1939 0x146400684f51726 0x1024539447984fe 0x9fc1e784f50626) (w 0xb1228cc4bb02ee 0x1dce5eb8c9716de 0x80c18986ab0bba 0x3417d89af15ca)) (q (w 0x9fc25d82d90a32 0x9fc3b9451982ee 0x1dce57289af0406 0x269c30d8cbd1021) (w 0xbec57287730ef7 0x32023e9c83d001a 0x248438187890d7e 0x10c42dd852d0eae))) (q (q (w 0xf3c27a83130812 0x9fc0bb85190fa6 0x1f8a0bbc6530cb2 0x108c2db8b1d0c32) (w 0x108e32987eb09ea 0x32f428cc61b0fb9 0xbec5728773134e 0x5dc3f58423001a)) (q (w 0x9fc32984790522 0x1e5c0b081050cb2 0x3274065877282ef 0x1e1440482be85f7) (w 0x9fc3bd8a8f0e82 0x128458282908847 0x20f400682fb0846 0x2e6c6a389d48847))))) (q (q (q (q (w 0x1fc21184f512be 0x4143cb81771316 0x1964329827f02c2 0x742db892e820b) (w 0x6c41c189ad0aaa 0xb74645819282c3 0x159c6d08bf313fa 0x944d641779576)) (q (w 0x184c4534423804e 0x10242bf84798a5a 0x741488405080e 0x2aec16380f101f2) (w 0x12a423c45bb8846 0x101c20487930afe 0x6ac00f81b5169a 0x1e3c2dd82c5034a))) (q (q (w 0xb1c13f87a102ee 0x11ac0b0853b1576 0x41421186530cb2 0xb6c32f87910f2e) (w 0x273c3078576820b 0x2b920b0c7290aaa 0x175464684e10c82 0x9fc1e5853b139a)) (q (w 0x19920bbcabb000e 0x2104198832d130a 0x33342bf88a70622 0x101c0b0817712d2) (w 0x3e400e8405171e 0x24003827f0046 0x33a20dac4231576 0x302c235c193065a)))) (q (q (q (w 0x2aec2bf88a70622 0xb1400f8969034a 0x323223cc42304fe 0x15e423c85d500da) (w 0x6c45c7840702ee 0x9fc0da82c5003e 0x11aa0dac4231576 0x11ae13f82c5034a)) (q (w 0x249c41b872d0f41 0x1e241f683470d76 0x11e428c87ea88f3 0x11ac07883890f32) (w 0x229c1888c0b0626 0x9fc4b485390afe 0x2aec16384230012 0x5dc0d881608713))) (q (q (w 0x102429887670712 0x10145c78407109a 0x323432d842304fe 0x58655d81b50caa) (w 0x1c920bbc01f1a99 0x17c432089a50dda 0x9fc2ea8c8d0c0e 0x5dc0b08790836b)) (q (w 0x1d020b0c10505b6 0x321c4c95b0406 0x264c3db446b8e82 0x32e455781b50a76) (w 0x7b402a805d036b 0xf3c03e8aaf0406 0xe2c69c835288f3 0x5a432a80f506a7)))))))) (q (q (q (q (q (q (q (w 0xcbc0da4519926a 0x1e542c2861b0f46 0x1f411e85a90b12 0x1e3c5b0871f00b6) (w 0x8bc3c483cf026a 0xb1c13f831100a6 0x211c28c879d155e 0x4b402d8053080e)) (q (w 0x13d420484790622 0x22241a941b584fe 0xd4e49a81690caa 0x19543cb84f30a55) (w 0x1af430d88c10f46 0x8c4366878888f3 0x1e5423c834b1926 0x9fc1a9879d0802))) (q (q (w 0x4b420483cf0626 0x14c02d8847026a 0x16c02984070f1e 0x6d415b827f09ea) (w 0x14ec24a89cc86a7 0x64a200c4071162 0x10040d3854f10be 0x80c02a805d080e)) (q (w 0x6d41a989af13de 0x80c5b741b5879e 0x19046464353935e 0x1c32200c27f0baa) (w 0x10042a7819312fa 0xd4c02d8053080e 0xb1415f81c5053e 0x6d613f83cf036a)))) (q (q (q (w 0x2414046842f1485 0x4cc632447991c2 0x3417d83530c82 0x9fc16282bf036a) (w 0x21841b2847889e7 0x1e7223cc6070cca 0x11e432a89350fda 0x153c4c082c700ea)) (q (w 0x323c09987891b4e 0x13cc5728a8f188a 0xbec15185cb0326 0x7140ca81b5001a) (w 0x11e613f82c5057e 0x1004572838f0019 0x6d413f82bf08f2 0x100459c8aae88f3))) (q (q (w 0x2bbc6324401939a 0xe244ad86d703e2 0x11ac00682fb0c82 0x232279c1b508f2) (w 0x15fc4588a11085e 0x204a27ac1f10a72 0x32f41b184f503d2 0x181c4d385f90cca)) (q (w 0xe24153864109e6 0x271c00682fb12b6 0x6d423c846b0802 0x41416d81610f22) (w 0xb141a98ae4820b 0x1e3a0b0c27f057e 0x219c34341b596c2 0xd4e1828c7085f7))))) (q (q (q (q (w 0x268a200c191181d 0x1a1a23cc0f90896 0x12a429444f39782 0xaf64ac82bc89eb) (w 0x14661b1844b1711 0xaf2298c36d12d9 0x4922ddc1a505ce 0x115407e447b88f6)) (q (w 0x204a07ecd1b1026 0xf3c23546078262 0x256c1c481f0879f 0x273429d800d035a) (w 0x1e8a1c4cd1b1672 0x346c1e783051a02 0x1e6c30c81a70712 0x346c55d82bf155e))) (q (q (w 0x2acc2688ac688d7 0x285407e84e9029e 0x80c00588130682 0xb6c42f89cd0dee) (w 0x11ac29d85d513aa 0x2abc1c481e700ba 0xafc55d83cf060a 0x13a43ca40fd9a36)) (q (w 0x14ec2ea80fd0c96 0x1894182805d08d6 0xafc1c483cf0f36 0x3f668d8abb155e) (w 0xe2407e8a41135d 0x346c55d8aaf057e 0x1e5207ec79b0c4a 0x252c300414f95ea)))) (q (q (q (w 0x1ae425786eb1002 0xb9c1a487a10d6e 0x1d6c0c987930f1e 0xb1c193832f02d2) (w 0x3f468d8d3b0626 0xe2419886068713 0x256c0a780f901e2 0x346c45389af1816)) (q (w 0x37c07e879b0c4a 0x16bc45785a0829f 0x40459d89130c9e 0x29ec16f81f10a76) (w 0x3f40c781910be2 0x346c0bb8423000e 0xadc37681f08203 0x346c0bb800701fa))) (q (q (w 0x3e41828d3b0202 0xb6c4d24101829e 0x194407880fd0202 0x1bb44a641019a76) (w 0x1c0bb8101128e 0x40607e82b71a36 0x79c00680f70959 0x7c60a78d1b0202)) (q (w 0x25343db8c2b0f29 0xc143cd862503e2 0x346c08083cf029e 0xa7c101819305ca) (w 0x346c0a78101079e 0xbea080cd3b01fa 0x1e843cc879d0ab6 0x12a42098880829f)))))) (q (q (q (q (q (w 0x53c3f487df0fca 0x194c32a87930eb2 0xcbc4538d17040a 0x6c400c81930f12) (w 0x3408281770356 0x321c5cf88fd0bba 0x4cc16d8a4d0baa 0x7140b082c7026a)) (q (w 0x3f468d8101135a 0x1e6c31287951a76 0x1f0c31387e281fb 0x12a46c987c68203) (w 0x242a0a7c5fb0f26 0xdf449a41c58e76 0x3f607e8d2e83e3 0x80e3bb86270f01))) (q (q (w 0x81612f82ef06b5 0x24d415bc3311529 0x1e3a172c6570caa 0xb9469742fb82da) (w 0x2f5a172cd3b1a66 0x61410243898016 0x11ae0048da8840b 0x1de2256c1830a2d)) (q (w 0x244440144d19222 0x5ce1b081728a2f 0x2a9a2d0cbfb168d 0xc1c14e45af93d2) (w 0xa4e0298292853b 0x4220e2c0070389 0xd141ea41098976 0x1fe2fd807e868b)))) (q (q (q (w 0x309a149c0070525 0x3dc39543d58016 0x181e0f48a128be3 0x26ea144c3a90511) (w 0xec43d24613898e 0x1b5e0458ca88c4b 0x34ea376c753103d 0x12a443e46f78cae)) (q (w 0x1c964758d168e1b 0x1d22394c6511a75 0x22c6ad472b826a 0xe0c3d6863b039e) (w 0x1d2639487a08c77 0x1e5a3a9c8b70f41 0x22943c547578952 0x1d2437b80fd0eb3))) (q (q (w 0x12a44fc88808ee7 0x177417287730f2e 0x1d241f885d70caa 0x13d23b9cd1b1a76) (w 0x1e3c3cb83491186 0xb944a784ef0eef 0x2c6c3a48d2f0dee 0x1dcc69d85070906)) (q (w 0x1d2437b80fd0eb2 0x1dee58187968ef3 0x194c32a86f90f3a 0x1cac3d6800c8f03) (w 0xa5430187890ab2 0x220437d85dd1002 0x1e743cb84131606 0xda463986530caa))))) (q (q (q (q (w 0xfc43c086eb090a 0xa563c7845b088a 0xb9414a84a910e9 0x1d2469786f71a76) (w 0x1d643bc8d1b0ee6 0xa563a486f701fa 0x150c1a488d510ad 0x179c0098317051e)) (q (w 0x1b94390844514fe 0x1b1428085d70d1a 0x11b41ca85dd0d1e 0x14b4301860107a6) (w 0x1bcc381873109ea 0x18ac1728d1b0b7e 0x1e2c14a84db1a76 0x3f437b87590f1e))) (q (q (w 0x107a147c7490952 0x90433886e30486 0x13e41e98cf906be 0x90420d8b808483) (w 0x90625484f50a5a 0x39c2a189c310ad 0x11141c884890026 0x19c42eb86d10dd2)) (q (w 0x180c30081bf0bba 0x1be437d86eb1002 0x34ec68d83170482 0xa543c58d2f05fa) (w 0xd340fd86b30952 0x1e3c14786bf0692 0x3f437b87490eb2 0xadc3ba887505ca)))) (q (q (q (w 0x4e6998d2f1a76 0x243435584551619 0x1e4c17282fd062a 0x25820dfcd1b0026) (w 0x22f45c48973077a 0x20fc24d853b06f2 0x8d422a8b9f1376 0x346c00987931a76)) (q (w 0x1fec541800c83f7 0x132c43c88e30fb6 0x11545cf81fb0a76 0x246416887bd0cce) (w 0x3f400987931a76 0x9061a185fb1a36 0x31f424f8135149d 0x194c0da424388aa))) (q (q (w 0x1a2c0018695033a 0xacc15881bb0cd6 0x90a001c6b30686 0xc06f8c7d0266) (w 0x34bc2a085bf0f16 0xc5c18d86bf069a 0x6fc30086ab0e62 0x175c29d84a10bba)) (q (w 0xb9422a8b9f03f6 0x3f400987931a76 0xe69982411a36 0x34ec69782b70ee9) (w 0x22a45c340038006 0xe0018d32833b 0xe00186f70f1d 0x4c3c984550ea5))))))) (q (q (q (q (q (q (w 0xc6998d1b1a76 0x1c6b08b968007 0x2edc5d88bc506fe 0x211c5908402836b) (w 0x3f413f890c8377 0x1e64639891a81fb 0x6fe3c987a10f3a 0x2b8a0fdcc730909)) (q (w 0x1e82120c05300ae 0x8aa121c7970ac6 0x58a147cb7512d6 0x4ee09f813b009a) (w 0xa565b681cf16f5 0x64a0efc1df036d 0xa0c2ed42e58b76 0x70c50e431b88b2))) (q (q (w 0xe46029813e86bf 0x23e004800b011d 0xe560b2815f1269 0x1eba1dec7590f41) (w 0x1ed43d043d38e46 0x333c3f2441f8f32 0x1f643f087e90ec2 0xb54610446d8fbe)) (q (w 0x1e843ad879d0e7e 0x13e63cb87990f16 0x14063cc86810f41 0x259a2a0c0ef0d39) (w 0x2304579454390f2 0xd2c39a86bd0c66 0x72c5574563848e 0x367a0cfc19f11ee)))) (q (q (q (w 0x1fd43b187f91a8a 0xb5466745bb8fe2 0x179e07780ce8bb7 0x121209dc13b02b9) (w 0x2f4c27645fb86da 0x345454f466789d2 0x36ca335c3c303da 0x5ec4eb46818782)) (q (w 0x1f7a056c0af015a 0x1c2c48d468b9316 0x19dc246469587ee 0x350c3fa469d856a) (w 0x1ace32882388d57 0x2092368c3c51515 0x2b9c22a8a05078a 0xfcc1e88ab68dc7))) (q (q (w 0x1fc462387f887a3 0x17ea1f9c5a90826 0x2042372cb0311ce 0x1ba635987d50c52) (w 0x13da37dc08b1649 0x103e294852d081e 0x13de3ad82d90f41 0x2c2a385c2c71112)) (q (w 0x17be1b9895f0bde 0x128425489bb0f25 0x32fc5ae8d9a8e43 0x220c2898d2f1a7a) (w 0x195c65789350472 0x1c8e11c86550472 0x1d26193833102d1 0x1e7c61a8c71161d))))) (q (q (q (q (w 0x319469d861701d6 0xbf465782170f46 0x1d8e32a89348ea7 0x32bc41483270662) (w 0x30d2193c7230ea6 0xc9c68d80030506 0x2862193c723195e 0x1dce32b87238caa)) (q (w 0x1de633180730409 0x1e5c50c83251a81 0x5a419487528f03 0x1d263a487810cc6) (w 0x34ea193c18f064d 0x9e462947738ee6 0x2d7c65781310612 0x85c3b980eb1052))) (q (q (w 0x1b9a3a4c74905fa 0x1d263a481691a82 0x2cb41ad82eb17f9 0x1d4a3b9c2550ef2) (w 0x31b23a9c193065e 0x2d245fb80cb0bae 0xbf410b8d3b01d6 0xa64153832b0f46)) (q (w 0x195469d47538ea6 0x24d43a988290ef3 0x1d4e0b287490ee6 0x3ac184827918d9) (w 0xbf410b87a31a76 0x34ea3c0ccaf0caa 0x28a23c2ccaf0656 0x23e400684330426)))) (q (q (q (w 0x138406584510e36 0x79430d85d70f2a 0x2d243d186170f3e 0xa64153832b0f0a) (w 0x1d4c12c8caf0f02 0x5943a48773126a 0x26ac6124299864e 0x9646578309001a)) (q (w 0x3ac4148a9f16fa 0x2d4469d82fd042e 0x2c9a3a9c299064e 0x4c4699477381a2) (w 0x1e045108d1a8f03 0x8c53b478196a2 0x2df4605800d023a 0x1e0417e821701d6))) (q (q (w 0x35c5a88a9d088e 0x2cec6438d1a888f 0x2fe42cf800d0106 0x2d442238829153a) (w 0x20c0168046888f 0x64c622800d0f03 0x1d4c54e8447195e 0x1d24193829916a2)) (q (w 0x9ec4b7432782ca 0x1dc11f8b9084f7 0x494150811e80ef 0x111e13680028543) (w 0x1e3a3a4c8290f11 0x108c1c347539926 0x15166398544870f 0x16a23c2c79d0f42)))))) (q (q (q (q (q (w 0x15c3fb47af847a 0x1ede44e88cd080a 0x14aa3dec37315d5 0x249c46085a90c66) (w 0x18ce1a686bb0d7a 0x308a3e3c98f0289 0x9e400147d38012 0x6f42a342799a36)) (q (w 0x1a0c2d541bd8382 0x23820e0c3970732 0xe3a1cbc2810186 0x288c36a43998a72) (w 0x18bc4f483668d07 0x1f6604587888fab 0x2d2222ac4550bd1 0x22541f647dd908a))) (q (q (w 0x1fae02b80550102 0x168c2bd877d0619 0x34a23f6ca5507d2 0xc845b948038642) (w 0x160421385869013 0xac33e8060884f 0x41c1ec80430286 0x7dc04d80990382)) (q (w 0xd2c296852b0e7e 0x230434286bf069a 0x87c0cb819b0e3a 0x159c03a871f0cf2) (w 0xf0c5b1402b8a4a 0x1863fb837f0087 0x57a04cc7ad0f11 0x18c06d809b854a)))) (q (q (q (w 0xb6c50c41078016 0x4dc55988968287 0x65e1b185ed08a2 0xfc4082889f1a35) (w 0xfc40828d1a8337 0x2e2c2a68a468383 0x273c4b485b7003a 0x281c0d883831632)) (q (w 0x15d422142a5877e 0x1e742138075164a 0x8ec30b87a30ca6 0x14f42d7873f0f3e) (w 0xefc5038409054a 0x36e40cd87890382 0xb120cdc3f1020a 0x9c0128587060e))) (q (q (w 0xa944b486670a7a 0x2141f88105077e 0x66c1f881051a36 0x183c15e419b8012) (w 0xfc40828c528383 0xb6c2b3419b8336 0x109e494873e87b3 0x2b6207ec0fd18a5)) (q (w 0x149616182c503a6 0x16022a6c3f10209 0x158a109c58b0426 0x66c3594563883a) (w 0x16de00e89548aeb 0x2e2c16089691a35 0x3e41f886b3020a 0x1d9c30885750702))))) (q (q (q (q (w 0x3e45a642c18aea 0x22a45438b848aeb 0xb40428381016a 0x183e0788bab02ca) (w 0x28a33ec2dd1a15 0x22a406c811f08ee 0x11c03482090156 0x3641bb84d28147)) (q (w 0x69445f8ad70052 0x24d433e80a30326 0xf64042802d0c1e 0x3c416082db02ca) (w 0x53c4298cde8147 0x1cb20a7cd4b1a62 0x1e64446879d0056 0x1e243d587970f42))) (q (q (w 0x230427a87a08057 0x1e321ecc21d0d46 0x1e8425488f105fe 0x11545a642ff87b2) (w 0x346c0828d2e88ef 0x143409b460f87e2 0x66c3eb8451112e 0x194c4af8ae308f2)) (q (w 0x4de1df8a070852 0x4dc62981050e95 0x9fc697413787e2 0x4de09b860e88f3) (w 0x11e668d84790005 0x1ad2286c6550145 0x11dc269460f847a 0x330c3c4447795d2)))) (q (q (q (w 0x249c2d5860f0462 0x268a307c52d0dfa 0x216426a846f01f2 0x201c3e5446f8582) (w 0x156c58c8d4889ab 0x135430786858ab2 0x36e423b81130dd2 0x195423780f10a1a)) (q (w 0x4dc16084a10746 0x44a237c40908f2 0x11de37481370d0a 0x183a051c0a30285) (w 0x1ba426a84770952 0x1e4c6dc81370226 0x1c843d041438146 0x11bc3b381430582))) (q (q (w 0x2ef43d744778812 0x25ca26ac78903de 0x22c37d8407144e 0x1bf4375892709aa) (w 0x36e423b852d0df2 0xefc0518793000e 0x102423787670286 0x4dc3cb879d08f2)) (q (w 0x13563b5864e88ef 0x10ac03a87ab05fd 0x135427788e3164a 0x1df42cc8cc30f12) (w 0xefc3cb847719b2 0x4dc16080a30286 0x1e4c6dc840908f2 0x34f432a846f0ece))))))))) (q (q (q (q (q (q (q (q (w 0x28c66388828147 0x14f43ea40a388f2 0x2eac0828461054a 0x66c3b380f91346) (w 0x11e400483f10146 0x199409e89be8147 0x268c5d5810508c2 0xfc40cd80f90702)) (q (w 0x8e4160800905b6 0x28e23c80a3026e 0x333406580c702c1 0x1fb209bc27f139a) (w 0x112c2c286470dea 0x2a340f68135092a 0x50e1df87711466 0x13b20b0c95b0019))) (q (q (w 0x50c0b08305166e 0x346c62983bf0146 0x28c00641438a9a 0x1a4c0a1874102c3) (w 0x15346298d1b0286 0x26643358b988287 0x8441f488cd0112 0xc342f683110c8e)) (q (w 0x4d422585850a7a 0x28cc54681ed198a 0x9fe1df82db0ee2 0xa9600681330719) (w 0x206a160cb830a79 0x142403f881f0c2e 0x2aac1a08d8b13e6 0xb042c085af0c9a)))) (q (q (q (w 0x33432481931372 0x13a461c800d08ae 0xa940f182db09da 0x314c1df814304fe) (w 0x2bdc2a68d1b0146 0x50e051854d18a6 0x1c0c12388df0f11 0x149c3aa8913032a)) (q (w 0x102445483a5139e 0x334437a89bf1066 0x1fc03a87f706ea 0x238c6c78b250c5e) (w 0x2dac277850b0f92 0x20e438483bf001a 0xb6c68d87d718a6 0x9fe0a186b30146))) (q (q (w 0x116c001857913c1 0xafa152c27f0502 0x116c2eb82a51aa6 0xa0400181430d66) (w 0x50c441427f84fe 0x28c006827f054b 0x14c5dd866684ff 0xf040058b250c5e)) (q (w 0x1c5437584848583 0x1e2432a87af19a2 0x1624419879306d2 0x194c4598969122a) (w 0x16402986c70812 0x238c22284e90fce 0x2bf429e82c112e6 0xb6c68d87d70e12))))) (q (q (q (q (w 0x9fc1e081430d66 0x34bc5a587fc8583 0x2b9c274805900a6 0x1e4a1c6c3c10286) (w 0x35543c487ab05fe 0x1bd45b180750102 0x5c403f8375108e 0x144c28382031b2a)) (q (w 0x34dc698850b11c6 0x28c16d80030202 0x13bc1e081430d66 0x40613f82c1071a) (w 0x5b43cb802b07b1 0x144c28387eb0b22 0x20403a84ef0d66 0x1542c280890f12))) (q (q (w 0x8e4015c7930782 0x14e4029878f18fa 0x137c4cd416d95fa 0x5b42f684030ffa) (w 0xe340808afd0a72 0x9fc1e0814305b6 0x4060a188830582 0x2a920b6c9890919)) (q (w 0x584061c0c70186 0xaa0b0c101054a 0x2c94317878f1656 0x8e457e853911c6) (w 0xa940a182db071a 0x32144c9402b82c2 0x5b43d74171877e 0xda44b98833088a)))) (q (q (q (w 0x102432985890f12 0x1b1c1498969164a 0x1e4c333805313ce 0x1f5c384853d02e2) (w 0x30c0b08afd0056 0x37c0a182db077e 0xff2015c2a50202 0x365403f8375139e)) (q (w 0x34dc1c688e30a0e 0xae40a186b31a62 0xa94051810111f6 0xac68d80030502) (w 0x346c0018281001a 0x2342015c0a30056 0x16f2051c0070112 0x2c02061c3e307d2))) (q (q (w 0xb1c1de88ad1576 0x40649a865b02d2 0x2d7a0a1c65b1269 0x1e220b0cb491732) (w 0x63c4cf416d886e 0x191402d830c82e3 0x1e4a101c9011696 0x3544502427f940a)) (q (w 0xa4e0118bcc8503 0xa965e281af08e5 0xae60d886830585 0x74e2a981d30da9) (w 0x7561d681d50aed 0x16da160ca2b1341 0x12a413f42ff8862 0x251c090427f8942)))))) (q (q (q (q (q (w 0xe3606580c119ba 0xe3406780d319b9 0x1a1c4618b02819f 0xe366bf858281a7) (w 0x175a1d6c5a107bd 0x1f8a1ecc965134e 0x1e821efc751048e 0x234c50743e98cb2)) (q (w 0xa144b281228863 0x11be19888a68247 0x2bca1d6c1e90759 0x243a11fc23f11de) (w 0x144c4f544738262 0x45e0bd811688ef 0xec4277868907e9 0x1c4a1fac4ed09ce))) (q (q (w 0xaca246c023003a 0x12bc5b844d585aa 0x137e17482be895f 0x14360d581ad00fd) (w 0xdc400880010765 0x1a3c55b868d0da6 0x27d425884fd03fa 0x249c460852d0a56)) (q (w 0x1adc35d86bd0e72 0x2b7c55240018826 0x466298d1b0056 0xdc60e781c30aa9) (w 0x10421d9c1af14ed 0x89c63183090412 0xd8c2f741ad835a 0x11f423885d6844f)))) (q (q (q (w 0x15361bf87b689fb 0x1e7a2c1c4611861 0x144c45145a19812 0x16f65cf879e8b5f) (w 0x1fba2ebc6e107ed 0x1ee43a6881900ee 0x17be2f987a7102a 0x183e4d88ca70a51)) (q (w 0x294a324c50709cd 0xe7c4ca466b888a 0x105c03b439f828a 0x314c482800280ef) (w 0x2d5c115875e882f 0x211468d422b83d2 0x1a0e00580090006 0x1e7a342cb0f0f3d))) (q (q (w 0x190436146898fa6 0x17544ea84d70d1b 0x31222eac283071e 0x2004493841f0c5a) (w 0x8f41a386b90d76 0x8e414c81010f12 0xbec69d81e50f32 0xc7c0a187a10f3a)) (q (w 0x24d432a87a30f1e 0x24d432a8c650eea 0x64a080c9350cbe 0x824532414380d2) (w 0x27143c441e58416 0xa6612688708417 0xc7e1e08ab309c9 0xf043f3880b09c5))))) (q (q (q (q (w 0xdcc5a781c4868f 0xf041a389951196 0x1396480879e868f 0x1e7a13ac2750f3d) (w 0x16fc2fa45398a72 0x17de2df85f68beb 0x14fa316c8450f3d 0x17343cf453f8b7e)) (q (w 0x17462e8879e8b9b 0xa1a2e5c5cb0f3d 0x16fc23042878b7e 0x1b6036879e88c3) (w 0x1e7a226c44d0f3d 0x16fc22f445188a2 0x118e2df846288bf 0x1e7a22dc45b0f3d))) (q (q (w 0x173c3cf445988b2 0xa2e2df828a8b9f 0x1e7a2f5c5eb0f3d 0x263c3cf42838506) (w 0x14f62df853c8d1f 0x1e7a349c9bd0f3d 0x26b43cf46c79462 0x1b564f0879e8da7)) (q (w 0x1e7a37dca790f3d 0x3fc3cf470990de 0x1c7641f879e81ff 0x1e7a396cad30f3d) (w 0x2cd43cf474b960e 0x1d7e5ad879e8eab 0x1e7a3b3cb2b0f3d 0x2e843cf476b959e)))) (q (q (q (w 0x1e9e5ec879e8ee3 0x146a3d5c5bf1759 0x135c3cf451b8b7e 0x16d62da879e89af) (w 0x1e7a3d6c9bb0f3d 0x2aec3cf45d38ba6 0x1f264d9879e8f6f 0x1e7a3e5caaf0f3d)) (q (w 0x32743cf47d394f6 0x1f5e615879e8fab 0x1e7a3f3cc910f3d 0x31f43cf47eb98fe) (w 0x1fde643879e8fdb 0x1e7a403cc8d0f3d 0xe243cf481195de 0x206e666879e8713))) (q (q (w 0x1e7a40fcb4b0f3d 0x16fc44c4825997a 0x20ce6c6879e9053 0x1e7a41bc83b0f3d) (w 0x16fc2b04235846a 0xa262df82888ac3 0x1e7a41cc5bf1a79 0xe3c3cf43d587aa)) (q (w 0x5160a2879e871f 0x1e7a41dc9510f3d 0x28843cf483d95ce 0x15c62b8879e907f) (w 0x1e7a422ca4b0f3d 0x16fc533484d935e 0x217e2df893090b3 0x1e7a433c5bf1205))))))) (q (q (q (q (q (q (w 0x2b943cf486f94b2 0x416082879e90e3 0x1e7a43ec5bf1931 0x16fc54d43cf879e) (w 0x5de0bb879e9103 0x1002211c4230f3d 0x16fc33344018b7e 0x148e291879e8ccf)) (q (w 0x1e7a371c6e30f3d 0x1c843cf47c78f8e 0x1b46368879e8e43 0x1e7a18dc31b0f3d) (w 0x67c3cf4387870e 0x80e101879e833f 0x1e7a237c46f0f3d 0x20243cf48039006))) (q (q (w 0xe661cc879e9013 0x1e7a1ecc3d90f3d 0x1f743cf46138c26 0x222657f879e8fbb) (w 0x1e7a44ac9b70f3d 0x16fc56f4397872e 0xa06140879e9133 0x1e7a09bc1370f3d)) (q (w 0x11543cf4197832e 0x462df801088ab 0x1e7a44fc9050f3d 0x16fc2c144fd89fa) (w 0xe7e1cf879e8b07 0x1e7a2dfc5d50f3d 0x1d0c3a341018202 0x1d0e2e883088bab)))) (q (q (q (w 0xc323a3c5b91661 0xf223cfc4d711e6 0x22342d448a39ac6 0x57a446c79d0f2e) (w 0x2b02452c0bd027e 0x104c4f6441b8836 0x22b61b08d58914f 0x1b8c25e86530875)) (q (w 0x358c1ed89d106ce 0xeaa21dc83d0fd6 0x298a1d5c36508fe 0xa7c17a48af8396) (w 0x22de1dd883c9167 0xeb245ec3bb13d5 0x7740db48bf8a72 0x1a405941b7831a))) (q (q (w 0x35043cb425d84ba 0x195432b893491a3 0x7c632481f091a7 0x15ee183857b1809) (w 0x235629a85dd0ba5 0x104c69184690bf5 0x3143f648df8dd6 0xe3e3b885bd071e)) (q (w 0x57414d80bf050d 0xcc08e47718616 0x238616883488067 0x216616d885906b5) (w 0x316a0edc1f903b5 0x24ec2b348ef8a12 0x23ce4a2848891e3 0x1bd247bc65b09ed))))) (q (q (q (q (w 0xd9a113c2270772 0x2e3c29f89cf08a2 0x742ab89690b6e 0x155e28486ce8773) (w 0x14ca0bdc17b0d91 0x11420c3c42f030e 0x1e6c2db813d0c3e 0x40c00e802512d2)) (q (w 0x35d2364c02b018e 0x40c012801d12d2 0xc2a367c02b018e 0xb1c18986150b9e) (w 0x187431985630f9e 0x1d44415881707be 0x159c69c87e31062 0x22a44af83a50cba))) (q (q (w 0x1b3c228865106ce 0x1b244b48093158a 0x13842db8409171e 0x40c00e8025080e) (w 0x193a1efc02b018e 0x10dc672856d0602 0x10de01180071982 0x158e18682070c9d)) (q (w 0xb1c3c789790f15 0xc4c19881890176 0x159c06f87f70ac6 0x53a2b1c00304da) (w 0x1e242b187c307a6 0xc31385cf086e 0x11444af867b0cca 0x16dc5c780170126)))) (q (q (q (w 0x14ec20384dd09c2 0x40c00e802512d2 0x159c1ef802b018e 0x944b48d750d92) (w 0xac0638103003a 0x12a44ec8488829f 0x159c0a7882f102e 0x25a43c9844501be)) (q (w 0x1024364801d004a 0xac06381030b6e 0x1b243cb414f87be 0x1be4375848911ca) (w 0x37c222879307be 0x14b432b86ec87a7 0x1e4c1e987a10eae 0x16dc20486c912d2))) (q (q (w 0x31c081801d004a 0xf4e0a783df0056 0x35ca21bc88b0b69 0x195c21b8aa90e4a) (w 0x364086810f08be 0x5946c3807101ae 0x1c049814f07a6 0x13845c786c9002e)) (q (w 0x25a429d840709ba 0x31c081801d004a 0x1142038c3df0056 0x1c4454814f9aea) (w 0x7401285b712d2 0xee401580c70206 0x31c08180250046 0xee658980718056)))))) (q (q (q (q (q (w 0x40c1dc84430b6d 0x11741b283630056 0x1c40bc80c700e2 0x249c11e85aa8773) (w 0x195c37787890f1e 0x156c4418489091a 0x1e8c32887a10952 0x1e743cb87950c36)) (q (w 0x8c2d080df0f32 0x101c20483cb004a 0x1c3c984450b6e 0xd94231801d004a) (w 0x30440c382ff08ba 0x24c03883b916ca 0x1c601580c70206 0x22a40ce873b0019))) (q (q (w 0x1c42268495018e 0x166418788c8830f 0x1a9217fc5850efa 0x1e841dcc1990ab6) (w 0x1d43c587990f3a 0xfb445d81d68797 0xbfc0c983cb0462 0x10241f28367074a)) (q (w 0x16142e887890372 0x224029805507fa 0x341e1896b044e 0x14e45d342ff889a) (w 0x2c842c2406180c2 0x242c42e83c3074e 0x31c5c643d3811a 0xf7c1e982fe87bf)))) (q (q (q (w 0x1840c3844d018e 0x1c4248849501e6 0x194463242ff8056 0xf2a17fc2ff07a7) (w 0x1024495865707da 0xff42c2878907a6 0xf0c113808900aa 0x31c17f8191001a)) (q (w 0x3cc0308187089a 0xac0388491092a 0x184501840680c3 0x1c424a80c701e6) (w 0x319432884f880c3 0x257c01185a1030e 0x3ec44e844d092a 0x1244063802b00c2))) (q (q (w 0x56a030cc5100e2 0x30b4446418782fa 0x1e5c29586fd124e 0x63449585131b0e) (w 0x273c27785890366 0x14f43c484e90b0a 0x10c02980550482 0x10244b483bf15fa)) (q (w 0x1bd4454800d137e 0x25a41df89bf003a 0x31c0308d630896 0x18603884950056) (w 0x358a0d9c0c70f51 0x34cc03080711aea 0x202c202406180c2 0x125406387a91302))))) (q (q (q (q (w 0x1132113c06100e2 0xbfe09e824198a2 0x89c0d98969080a 0x6ce0308071092a) (w 0x712113c53d12d5 0x1c424a834705fe 0x2d9a17fc1b300c2 0x113429f865b1052)) (q (w 0x101402e813d085a 0xbfc021808916c6 0x125403081b3000e 0x2eca021c02b00e2) (w 0x239c24340618782 0x66434840718a5a 0xbfe628883a8367 0x28c5b381eb0a76))) (q (q (w 0x10c00382db147a 0x130433d41eb8112 0xc7c0f543cb8926 0x28f45b3805d108e) (w 0x1c16d80890796 0x4bc27641eb8086 0x10c594431f8782 0x61c1ec815887bf)) (q (w 0x31421f6c17d05b6 0x57a216c043063e 0x13c62b86c708fa 0x4b454f830d0a76) (w 0x222c5004437864a 0x11fc08580d70bf2 0x2c7a22ec15f02b2 0x118e032804f0096)))) (q (q (q (w 0xb8c2218111008d 0x2c7c0c68cd90b36 0x5f402989e700b2 0x42c6cb42e38cae) (w 0xccc3be834f06a2 0x118c171845d07da 0x15cc21b883b0a76 0x6e40be865d0cae)) (q (w 0xf7c00381eb147a 0x10b4331804305b6 0x1c08180fb0cc2 0x2aa417f41b985b6) (w 0x14ec02e805b063e 0x10c51e81b90786 0x6e616d80070206 0x61c1928c5107b1))) (q (q (w 0xc7c0be82db02b2 0x14c1e541eb80ce 0x43c266887903d6 0x3ec08180430372) (w 0x28020dcc2db000e 0x4ec19c89650d86 0x4bc62882db028a 0x1304266817d025a)) (q (w 0xb8e19c88c883d7 0x5f40ac8325123e 0x7ac43c82ff80ce 0x3ec0818491021e) (w 0x43e0dc82db000e 0x145a0f5c32505c5 0xce4464844b1566 0x7341b38d7306b6)))))))) (q (q (q (q (q (q (q (w 0x40c17f817d007a 0xb6c00380fb0222 0x144c2fa82aa85c7 0x51217fc71d0516) (w 0x1eac17f431f88c2 0x198c28f42ff85b6 0x19743e382ff0cae 0xfc1b183a10b16)) (q (w 0x18c0be815d02b2 0x564032804f0326 0x40c08882e314c2 0xb6c00380fb02fa) (w 0x22ea171c10f0372 0x5f417181271352 0x43c16d800701f6 0xbfe628814485c7))) (q (q (w 0x16bc1e28aa91a6d 0x2440af805f05fe 0x924032820106aa 0x117202fc17d06b6) (w 0x2aa41be80510cba 0xb6c6b1868f0fae 0x11cc41c405182fa 0xb6c06b8051050e)) (q (w 0x35740cc869480a3 0x34fc6a481130dd2 0xd9c1d7836906f2 0x19c21f85f3061a) (w 0x5140af8663009e 0x1e245f1805118a2 0x64c10281cf049e 0x5f4081835b00be)))) (q (q (q (w 0x42c086810f0372 0x3ec17180d901ae 0x2322027c2db000e 0xc9419c80031882) (w 0xb6c4b282e302aa 0x7aa027c04f064a 0xee40894051825e 0x207a02fc6e91a92)) (q (w 0x1e2c02f8d3318a2 0x1e245f185f305b6 0x17e331835b0462 0xbbc102835b049e) (w 0xbfc10a406582fa 0xb8402f812f021a 0x164032817d04ca 0x17e02d812f025a))) (q (q (w 0x19e08682ff0275 0x35c01f851f0275 0x64c33186570ad2 0x19c1ad805f0492) (w 0x164028806502fa 0x13c02d812f025a 0x40c07d81b9021e 0x17d202fc2db000e)) (q (w 0x51414582ab08fa 0xd5c08581930276 0x5f405780ab04b6 0x144032804d00a6) (w 0x16c097812d00b2 0x40c07d81b9009e 0x195c32e82db000e 0x2942b4819280cf))))) (q (q (q (q (w 0x2460be835b06aa 0x19c04881111751 0x194026805302fa 0x4bc096805900a2) (w 0x6e4087804f00b6 0x17c16d800701f6 0x146424804f8cc2 0x17e1b28511063d)) (q (w 0xd22032c0e509a9 0x19641de40678c6e 0x1e7435b82ad00ce 0xfa2033c78f047a) (w 0x1e7437c879309ea 0x14ec2de4091847a 0x153452e8a3b154a 0x2446b18b87112a))) (q (q (w 0x102411d873f0282 0x1be429484a10a56 0x1e44632823d0f3a 0xc641a440918c56) (w 0x1adc1a286cb015f 0xfa2072c2370e6e 0x24420580e50962 0x19c29585290726)) (q (w 0x1e3c11e879d0df2 0x2463418d2e80cf 0x1e6c07586171011 0x1e3410b87a30c32) (w 0x93c12481930cae 0xb7c55e82bc81cb 0x10c5dd40eb8322 0x42e25f80fb947a)))) (q (q (q (w 0x572087c9a71401 0x1682088cab30256 0x131407d41138352 0x3ec3af81b48283) (w 0x18bc3b3417d8a72 0x6d66b183bf12e6 0x35d462883bf1851 0x73e32883ac8373)) (q (w 0x1fdc60a82950325 0x80629c88bf03d2 0x64a10ac59519ad 0x8b210ac2150e7a) (w 0x210c466423b84a6 0x2b44212424981f6 0x163a127c1ab063a 0x104c2ad86e50b86))) (q (q (w 0x3ae07582e484a7 0x98a0d1c1a30475 0x319211dc0410412 0x63c0c6833d0262) (w 0x1ac1b082170476 0x8ee32f86550306 0x29940c78ab50081 0x85c0c1865f0476)) (q (w 0x60e035836506c2 0x3ac14880f90939 0x128400681e30846 0x276c4fc8c6481d7) (w 0x1bc42988a008477 0x152c0c9870f0546 0x37c1628195034a 0x1e5c3c9836d0476)))))) (q (q (q (q (q (w 0x4dc29a85390f32 0x3f40f187b71a3e 0xac08282db1432 0x193c632413798a2) (w 0x6940c982a30af6 0x4dc0a280f9058a 0xc1468f802b01d6 0x78c628800d0f6e)) (q (w 0x33b2075cb1301fa 0x1edc075813793fa 0x314407e800d03c6 0x3ac2378c6481d7) (w 0x4b4098812918a2 0x19cc2e285fe81d7 0x142429941a59002 0xefc47a8cc68477))) (q (q (w 0x102c29542a394ae 0x78c55e800c85c3 0x434342e383da 0xbfe26e8b3285cb) (w 0x2202182c4e11101 0x14040d885510afe 0x127401484e10942 0xdec0188d5f1432)) (q (w 0x1d41b18bbf02e6 0x2f8c1dd82ff0ff6 0x35d462883bf0f1e 0x128443c8500863b) (w 0x127c24d8935070a 0x1e3c18e89dd18b6 0x194432a86570ca6 0xbfc3fd800d1ace)))) (q (q (q (w 0x31441df88390776 0xc144cb431d9aea 0x1e240f487130356 0xbfc3fd800d063a) (w 0x1d46ba8c510776 0x6bc29e41e99072 0xbfe389800d1852 0x1e3c50c84a10a01)) (q (w 0x2d424e86550ca2 0x27a445c80b58cae 0xbfc3c48d670a7a 0x20e40f48c5112ea) (w 0xc160138d7500ea 0x1e743d083bd05c9 0x1dd449a82e58f22 0x194c32a878f0f2e))) (q (q (w 0xc140d886570ca2 0x120c30f86170c42 0x1e244a08d6708ee 0x7a4628897505fe) (w 0xc166ba80751072 0x194432981d50051 0x138a0eac3850aaa 0x2d4321837b127e)) (q (w 0x14f44f488b90b02 0x1e246b3830503aa 0x7a4628897505fe 0x346ba80751072) (w 0x314441c81e912ea 0x1fec3238740816b 0x2d46b38c51001a 0xb943c741d59072))))) (q (q (q (q (w 0x194c32b86510eea 0x18840f4c7971a82 0xb96241861f0c2e 0x12343c486550262) (w 0x3cc03a802512d2 0x359c0ea80b501f2 0x332a17fcc511aea 0xc166ba8c510b2e)) (q (w 0x1e2407980f905c9 0x2d40128969091a 0x219c18542e580ea 0x31441728d74863b) (w 0x278c6b3833103aa 0x359c198832b065e 0xc742be888085cb 0x3e400484e905ca))) (q (q (w 0x35d405a802512d2 0x314417f851900ea 0x7a2172c1d51ace 0x1e2417285070a26) (w 0x187c30b8621091a 0x3cc07c8d670906 0x2d40ea802512d2 0x1e3403a8c511aea)) (q (w 0x193418640b58c46 0x7b409a8a8d0b0a 0x314405a83c51072 0x35205acd671aea) (w 0x6340ef40d5889e 0x77e213878e83ab 0x1b8a0f4c2510f11 0x34da128cd630582)))) (q (q (q (w 0x3409a805b12e6 0x270424f80c9070a 0x34cc0018d630fda 0x22a438c42c188a6) (w 0x259c0e8812085cb 0x5fe06884c702fe 0x74619681e310bd 0x207c29c805b17e9)) (q (w 0x3bc599405b83da 0x1d3c0b5852885ff 0x1960cc806482d7 0x126a18ec52f1155) (w 0x11642f3433d81de 0x3ae075884c868b 0x19921a7c3e31a39 0x2c02743519562))) (q (q (w 0xc7e18f8c10809f 0x792101c1ed0405 0x6440e841e58322 0xd5660b860683a3) (w 0x712024c6190091 0x1645b3435786ea 0x2241e08993000e 0x2241e08bb30056)) (q (w 0xf1c146807086c3 0x23ac3cb84d30542 0x1c63c9865d06b2 0x1c40b882850025) (w 0x361c01f84e3088a 0x211c1b388a907c6 0x1e4c201840906d2 0x2c0818135025e))))))) (q (q (q (w 0x1b34252897f0056 0x164117854f15fa 0x2241b088b116c6 0x25ca009c3c1000e) (w 0x9543598665029e 0x100c4238013125a 0x2bf436684a5026a 0x2d8c02c822f0a9e)) (q (w 0x1c04483611162 0x195469b40138782 0x8bc2a78afd0026 0xf0404488b116c6) (w 0xd84003813500b2 0xef43bb87a08027 0x2eca0a7c79300e3 0x4e1e080890026))) (w 0x1e3c3d184190ee9 0x113 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,436943164614871021813846915700792884461597),(1,1917106),(2,2877773149089082458118),(7,9150666050926625734753),(8,932344090925940851),(9,120410416210059),(21,1695927),(25,55616823422429918951276679),(32,515043509127709532471063355532),(33,14161666199),(35,53199119357155448965939336),(36,2535581004225035443403865492676622),(39,106113409409163),(40,7932969232745121374354),(45,76171182131349937166835826),(47,66801084584032741841150098),(48,986402128183541899),(50,93696215596118192817561625),(51,8356828163462711958177199994298400),(54,1139545409791606890),(56,614085966415816465603772252192),(57,123158255870139),(59,34155954825249060334985233),(62,103916131229862),(63,1035928528602734689),(68,96723363592960381536296992),(71,113259563843727),(72,1917075),(73,117659959230615),(76,1044962120431624238),(77,66497598520821549844570252),(81,8486434621845811880075),(83,130568453148416927244681254),(86,515043206896254627164032450700),(87,123624471534788698534379552),(90,14429347855),(92,56831271426894235342291427456484769871),(93,534854176828936409132123234440),(94,8117414157133615882380),(97,1085495068377850032),(103,343040518906877851178566094303334310789267),(105,279803768576604373966018437152),(106,64987621918987124745617555),(110,534854175943384603354314457224),(114,106114751782970),(117,842273747042017394),(125,127008090284239),(126,15705260215),(127,9335020892325443477618),(128,105563586183201),(130,102816619053134),(131,4462655047742850250367179798225035),(132,2454453846526542553223684694417430),(133,1121523315238363340),(135,9150580471538992431218),(136,66196068168295132548989075),(137,8671010155020405497970),(139,4462667441651053929332178511077516),(145,544749839051600474697813344396),(155,833266547921461383),(157,544759510679549847462585991314),(158,123709286916303),(160,1121523315909517519),(161,810740302440702093),(162,995415378846400626),(164,121508115734677),(165,7932924208295196278922),(166,869297544030929050),(167,614085967227518290321625022496),(176,623992811276126011666770133146),(179,85772108693537),(180,105563586494497),(181,871582331249567652529100824664),(182,96767157788718),(183,85771571437601),(184,1080969475833340048),(185,118210990121095),(186,123155504037921),(187,842273745229897842),(188,1974490),(189,66496713050082214595928203),(190,71032915266509249380204658),(191,68010010214469245141696659),(192,66498041368780108440174737),(193,37389000026608583168143160737224859695),(195,66498041229166870657138828),(197,222104838832168),(203,581898015011997952937150177394),(205,963884132261617799),(206,968390482009923719),(207,8670811988390866919538),(209,1085494515534733454),(210,127243907144476693860114454),(214,8523238035801391882410),(217,279805581116675472230868787222),(218,9335110967620418527346),(219,8486344547104082747565),(220,1017927327789998195),(221,1067469673812541582),(222,1612345298024603689),(223,108208011521560239842902054),(224,136904835522726),(226,936862535235518603),(227,1085463728873414795),(228,7084391982655930638369),(231,9187559541825710022831),(232,8670811987840976789619),(233,9150666051479267647654),(234,8671005642625155195053),(237,10994750418568285085706),(239,105563317993505),(242,66498742295524109997809816),(244,97318121644078),(245,119859720986781),(248,9335038905077034336289),(253,12618608887587232473170),(254,61147003124512628533347499552801423432),(256,8855495628299160641650),(257,9335110974215608688754),(258,869298093518168209),(259,1080994218401956011),(261,1040455772025577518),(263,76473081472792229632860314),(265,76171182131347187381174413),(266,72846451511323793389117610),(268,127558852329543),(269,11142342363015744405542),(274,788223404620783751),(275,1058472365866967155),(276,792727004046802990),(277,1058448728514576526),(282,1139528917520367730),(284,2064570),(285,8302021240248908120221),(287,279803768724034196522601160718),(288,119861197578451),(289,12987624843750588809241),(292,1040453024387555530),(295,71032730817071915745009831),(296,8670983145520625279090),(297,2454456322406842629050850762940448),(299,132504104607790),(302,72845455256526777952116872),(307,1080969475564880016),(308,31435871654542306642878486),(312,72844680538322124993282214),(313,968375087236817043),(314,100617462112370),(316,15705006261),(317,7626800098753644282063944331755574),(319,945830146903646297),(320,76171477238713925323776114),(321,102816350888050),(323,819754100241612915),(324,41210936224587150240700897138117329011),(325,837769598262722675),(326,1117015863091470423),(327,71032730812578761746538665),(328,1117015867252736089),(329,127008760848519),(330,1040455770481967273),(331,1080981022584717456),(332,1085496714558021798),(334,6899906540717217112215),(336,7969808679346279465096),(337,76171182131347190535807111),(338,9150666051479267565703),(347,1139531114798792861),(348,74962256293718160435232903),(350,136901547188390),(352,127008022642802),(357,131949516365927),(361,56825306493165181198278796),(365,1581239),(368,12986944727638216384544),(369,71031291813405979613388946),(370,1058462474557333643),(377,75263602025646816876478609),(379,1116998273120780440),(380,11806208971939372072977),(381,105563586428961),(383,8154429269961918849171),(386,139101979623539),(396,1842040971433844776),(397,1017931725836279922),(398,557139817803616813334603636872),(399,8154442781860782784658),(403,102816082436129),(414,972895731106128019),(418,64986330538815023928729714),(419,1013430327111704715),(423,8154384206473894936712),(424,74962256262174271748923560),(425,8080525187430506422427),(426,8670987630975357657242),(427,8523332624589249691787),(430,18943588268311194510422012578471608343),(431,100617193595030),(437,896308694488260742),(439,19647258394225192691089440),(440,127006882013353),(446,1139531116342124698),(451,64685132308770368613965938),(452,134150553231474),(454,9298240006267967348906),(455,8338914727845095194738),(456,981886983751221391),(458,67707963330606158870315041),(459,8523220017003292156018),(460,1058472916428152946),(462,995414828620832910),(463,8597196169775274377330),(469,8154420248466060157078),(470,9298240006267967332527),(473,8671010148973494280327),(475,1139539912234213546),(478,136352328237113),(483,117659959230487),(484,8634062630277010899082),(487,6936818045460558168178),(488,6774587279018832520536411041497158),(489,2040026),(490,8080642274973436698738),(491,1445708812874612768),(494,128657894621280),(495,972895730905194647),(496,1892477),(500,1974392),(505,911198830801286066893874798640),(506,542281211494560396289652293646),(508,1117019163707097185),(512,9334894774494520754291),(518,4464580488031405129753),(519,123323420671523352985853984),(520,842274846889312426),(522,7140032177226189398194071995605024),(523,127008224460978),(524,96718677764131256539545629),(525,34155733450810477121011761),(527,13873068562588793446456),(528,3383607),(529,896319142465953906),(536,8486475169637500330190),(537,123709286916241),(538,132505379938449),(540,1040432681274703918),(541,76472675644424257424441458),(542,1843324),(544,12987016787981905813536),(547,1916979),(550,118211795902578),(552,120410819158130),(553,15772475506),(554,986406525491798130),(556,118211661160562),(557,120410684416114),(559,963886882650996851),(560,981901281160478835),(562,2064443),(565,8486470650642897944723),(566,41210936217157393979016444960349552672),(569,986394433817034909),(572,1917111),(573,3732409073848838952774638649884808),(576,73752592536779443454320793),(582,1058448728514551943),(588,7933045819780329840787),(598,8301958157414907936913),(599,12618117929805699014681),(601,1837521980254421017),(602,9298167934925336166493),(604,1445708812606111776),(607,136903762043084),(612,1040450275608289415),(616,1053963273782313099),(619,846779544618819698),(620,109413756493959),(623,1121496924475826326),(626,1062978720179241074),(629,1523837),(632,106390084321065885076414496),(633,279794095989347741577211330592),(634,12987052816778924843040),(635,136349642924089),(636,74962256289213461229142160),(638,121510330515570),(641,8670983144970466771151),(646,824254950284402785),(653,6899902034917157068915),(655,1135030266232520905),(656,8523382168583667310797),(657,8523287577596651708530),(658,8597025012095827361942),(668,129208120270962),(670,15436898419),(671,15705333875),(672,64986551913254707258335368),(673,64987289796530653948436616),(674,108207347285591268805853271),(683,8302021235300434681995),(688,981902925864427635),(690,109962371203209),(691,123158188392481),(693,981901830581215370),(695,1085496716705276043),(696,9335110950026084720754),(698,968387731620216967),(705,539807147055739804713321906291),(709,111611974123661),(710,968374537145409671),(713,1085496717511073962),(717,1058458625931321514),(718,76171182140358783877128334),(719,102816485187731),(723,455612715245090992391564951686),(726,4464548965583463874585),(727,76472638633812279633854604),(729,1135036313881682090),(730,9298276030114096889970),(733,41210936217151951820151936521968410656),(734,1017933926738837618),(735,1117016964952383602),(736,76170591763467142023053466),(741,134705409843314),(742,134705409581170),(743,134704335839346),(744,124808731189362),(745,1099002568590942322),(746,9150449851753615007760),(747,1945599024791339022),(748,1099002567986659442),(749,299615645461932311582196629529),(754,932341891634348167),(756,118211594018951),(757,136905641074802),(758,1058466322848104590),(759,4868347825001918953402195382108247),(760,8486470661088258408595),(761,1080987069696835665),(763,1117027411990839411),(765,12618036865563303231567),(766,972895730301067417),(770,96722736381154319414001696),(772,1974458),(773,108202698242195238399959087),(775,871575679870109442291643645984),(777,8302021239695461113970),(786,12323339334091253866566),(790,842271545871089778),(796,888878731603387024313852297264),(797,9150666051477992497287),(798,1085496714557874315),(804,1139534415481421978),(819,8080637785666051260531),(820,164380478373928),(821,1364706691409035286),(822,222652312666118),(823,224851335921670),(824,224853617901608),(826,34155991687204313848217632),(827,2810167),(828,3547439),(829,977397681265098894),(830,55315034689386229911437448),(831,542278793642921171429886263318),(832,986402131270672523),(834,842266599142613106),(835,11806425149669892284448),(836,8486470661086043594866),(837,74961887327292797154803776),(838,136355885252797),(839,986406529451376754),(841,1017933926604423282),(843,1697980210727223328),(845,3350827),(846,26297162157928486757777430),(848,34154552733070276633559054),(851,869298644347756697),(853,8855473096552094556231),(854,120407060603014),(857,2039994),(858,34155991763778153507848224),(863,3547457),(864,2908499),(866,222656742391880),(867,9298276030116244635762),(872,8670956121169920614514),(873,842273746773524594),(874,9334998371030180708458),(875,932341891634372743),(876,34156139261164601313984526),(878,3481935),(879,3514703),(881,8670960626972531286130),(883,1581152),(885,3383639),(888,3514711),(890,1085484072322023622),(891,1917121),(893,1139534964968824946),(895,279807093454708262015361998880),(896,1581180),(900,1058473471284658290),(901,9150553435097082110009),(902,36574286124867380379582496),(905,1058448728514674830),(909,1058472370967634059),(912,8080281956762583310425),(913,139101107060769),(916,2040042),(917,986391134678147211),(918,69520134538887693346340978),(921,1445717610041311280),(922,34156139261156903793066016),(924,3383631),(926,1085468127255675049),(928,103366643605651),(929,8375772172352155369586),(930,1013426478284095623),(931,136355079987377),(932,1058449279075876910),(933,986399381619105906),(937,11806780960429002055712),(938,74962256311735308865028210),(940,105565331071033),(945,139101107093537),(946,932341341542989970),(949,990912325082046578),(950,132503030833198),(952,544750443698991235197847158899),(953,56826413324833400894414988),(956,1917153),(957,12987516696336368525344),(960,435807790716356108556700885127),(961,8080516178031825715357),(962,108208011521560239305146455),(963,435806883542358030672054009992),(975,6936818041062712983666),(978,12322934001327489499206),(979,9335038901779036323954),(982,986407080079450226),(983,13577312604387119996975),(985,101716906614955),(986,13872496542763753201720),(987,842274297670066290),(990,8670938105125499658439),(994,65289853522512868277403784),(996,1099002566443196530),(997,842274297670320242),(998,116010826260627),(1000,96768432914478),(1001,1139534962686836850),(1002,1098993770350174322),(1004,113809051148334),(1005,990912328303599755),(1006,71031291772857637833588850),(1011,71032472544640484764606578),(1013,986406529921523826),(1014,986406526230118514),(1017,127005875298350),(1019,1139534963089514610),(1022,8671005660219421343883),(1023,1058466873409683595),(1024,3449209),(1025,869297544567668850),(1026,8634098664021563957402),(1027,9298176929482153582706),(1028,869297544567799922),(1030,129205167022126),(1031,8302021240799134081227),(1032,8670956105778502721650),(1033,16913350874),(1037,8338910223695174844530),(1039,1058472919582457970),(1040,1072111387911702669827462397966),(1042,990912327095312498),(1046,1843312),(1049,581901340000777810079152406642),(1051,623994324019964650324212531314),(1052,1523827),(1054,990912328974811250),(1055,6936818041063652671602),(1056,981870491076845706),(1057,14832836817),(1058,1042382087290659613793833115686),(1061,36573843430029008950460454),(1062,842273747041992818),(1063,3383655),(1064,9150621011627119288416),(1065,299615645461891771489036132384),(1066,1058459725644046478),(1067,11437526296992653131814),(1068,58337607614447471222325363),(1069,113647623771502378138214455),(1071,6936818044912748806259),(1072,1135043461982617785),(1073,1058448728715903022),(1074,136349643186265),(1076,36574175493949131160223792),(1077,36574286196931021798768688),(1078,118211527385238),(1079,4685783854137226491796772124737650),(1080,846779546565034098),(1081,927826745054322822),(1082,2072672),(1083,3383599),(1084,119311441690777),(1085,13577312604388730871887),(1086,1135043461982658675),(1087,299615645461932312132019552281),(1088,6899902032168378056819),(1089,1786042),(1090,127243907148985244444270679),(1091,36573843362457421347078166),(1092,8670956105778502656114),(1095,4482848325663525781442146834940040),(1096,3023151),(1097,3481959),(1098,986407080079573106),(1099,1058466873409683663),(1100,950359589014364275),(1101,96768433111086),(1102,972895730972352647),(1103,1058472920119394418),(1104,119311240405195),(1105,70730241089747271422132338),(1106,544759510679549847462585925770),(1107,34155733468823776722993184),(1108,116562259992721),(1110,1117015867454496920),(1111,103916265414828),(1112,8486466158039661658246),(1113,9150449855604658192552),(1114,11142297321521979711530),(1115,8670960626972464095346),(1117,106115288629401),(1118,8670960626971792859293),(1120,3514721),(1121,2892097),(1122,1445708812874547232),(1123,102814874558598),(1124,16913219770),(1125,1013431426891784399),(1127,1139531116141191322),(1128,123155772538913),(1129,16979820577),(1130,986406523746795619),(1131,19647073926779507122053142),(1132,3449175),(1133,1013431426757615773),(1134,8671010166567827783815),(1135,68623768606604394096035635098511138895),(1136,11806461178467179749408),(1137,139103053766856),(1138,136345952133207),(1140,9150593972441799458873),(1142,103366643826827),(1143,1013430326775996573),(1144,67707483715237151939543073),(1145,36573843362474465589395478),(1147,123705259204665),(1148,1062978718233223343),(1151,111230325498569833262211089),(1155,1085494517078286505),(1156,121508719665298),(1158,15705260218),(1163,16912933043),(1164,1116998272919207993),(1165,13208413754460270542886),(1166,118761685377159),(1169,118211795427475),(1170,842274297670213779),(1171,3481969),(1177,102816485367922),(1178,123158188490785),(1179,8080646800016091431062),(1180,1116998273120780461),(1182,113809252556943),(1184,968387732895285383),(1185,65289669010057027776749704),(1187,102816753819802),(1188,98967926169768),(1190,8633918497494601515146),(1193,19647258394225192691040270),(1195,8633913992245169733770),(1198,93469629595694),(1199,132505379938511),(1201,13208332681418425950255),(1203,65289927079803932852248712),(1204,1058466322848465038),(1207,931005871429744064899861381174),(1208,9335137998015013806255),(1210,986406529451647123),(1211,1445686270402904086),(1213,990912328639144083),(1215,96218677321870),(1216,8634058125027579117706),(1219,8855301948225745174700),(1222,1013428127551529110),(1224,3449191),(1226,123709890977992),(1227,118211594215559),(1230,968388282987135177),(1232,123709622509772),(1233,968389382498336903),(1242,101716906573991),(1244,1121496924475957398),(1248,118211594494102),(1252,1135043461982658740),(1253,120410617782426),(1255,127007620407462),(1257,4612122915974116999197),(1261,29319698144468883111936022),(1263,1040449725517127830),(1265,1013413832088191132),(1266,7674777888649368625296),(1267,114363102093451),(1269,990912328102273181),(1273,1085494518957400233),(1275,131955220553809),(1277,972895730502393991),(1278,100616656593031),(1279,55616491349509745386070151),(1280,134154512908402),(1282,118761685926023),(1283,114363102478471),(1284,968389382498762887),(1285,11806425149670160793647),(1286,34156139369260888311283782),(1291,8486331036855090659496),(1292,123158188458017),(1293,824258249557745814),(1295,96723215973969593341706272),(1298,1058466323049701515),(1303,1058466873409683661),(1306,76171182131344440615600298),(1307,36573843362462369485094944),(1308,7969961829223347151000),(1309,98416425255046),(1311,96718234826095207838384153),(1313,8634058125577939419334),(1314,132503030800430),(1316,195164521971718),(1320,1950094376806318112),(1322,9298240006267967611082),(1325,8670956116774760177821),(1326,972895731106144394),(1327,824242854582960266),(1328,106115557032093),(1332,8633859946850014077069),(1333,1058448727910498350),(1334,139103053611165),(1335,6899906535768945041547),(1336,132503232192657),(1338,7121285486749087408273),(1342,1085494515534741673),(1344,34155991687204313848209440),(1346,8855446081008154804368),(1347,7564079388915934544008),(1348,846779546565165170),(1350,1058466873409495179),(1352,127008761258150),(1353,1139516821147566234),(1355,1058442131310518414),(1356,1044962121572802695),(1359,1058449279075721355),(1360,968358042658750598),(1361,118207768879242),(1362,1058466323049865370),(1364,869297543829495962),(1366,1058452027854921882),(1368,139100906021032),(1369,121510733349021),(1370,1080969475833340078),(1372,7121285482350571135129),(1375,106115422871725),(1377,2039932),(1378,136903761952921),(1380,103916265439409),(1381,136901614207129),(1382,118210788769881),(1386,842273746773524627),(1388,842273747646120104),(1389,1035927981531652239),(1390,113643491624268673533354039),(1392,130306826453197),(1393,986403230916870298),(1398,1103511116020621519),(1400,986399382491603098),(1404,1785981),(1405,819750800968704143),(1406,1058470171944542347),(1409,12987016787981637378080),(1412,1058460275534569670),(1416,62871485144761566481203340),(1417,1843418),(1418,1040445325121503367),(1419,12987052816778589241376),(1425,65289410557456870878118033),(1426,1058466322848489614),(1431,106114953126033),(1432,1117024664621359281),(1438,299615645461810701747874029590),(1439,1950164195794616352),(1440,138553499271261),(1441,1013428126947156118),(1442,67707963330605608711839777),(1443,1062978719843836079),(1446,968387729405624455),(1449,123709890822301),(1450,792727003308638254),(1451,102816485294234),(1452,986394433816969373),(1454,792729753027223687),(1455,1058449279075868826),(1459,8486322025257252274310),(1460,896312544523829383),(1466,71032730812578761746538634),(1467,309521583996816496009782427728),(1468,1044962121572728967),(1470,103366643761299),(1471,8633913987295756763182),(1472,2072688),(1475,968388282986668167),(1476,1139531116342476954),(1477,101167351849095),(1479,113813212414094),(1480,255041945181199821217651351566),(1486,8486470663288824971398),(1491,8523413684433464967302),(1495,1135039063399309484),(1498,1040449725651321031),(1500,1058470171944542378),(1505,1135039063399170237),(1506,127008760782983),(1507,1974336),(1508,9150666052579047956630),(1511,129206173147179),(1514,8486511180284925698087),(1518,1035947225669755014),(1521,113259361722383),(1522,11142698173774585741350),(1523,62871706577752443885592712),(1524,1058469622188712090),(1526,8892389113697330872488),(1527,12322934001327489499150),(1528,85768417058849),(1530,76171182131347188388020378),(1532,846779546095444138),(1534,6936818043812968784040),(1538,134155586650226),(1541,102816753819818),(1545,65289410570967669760229511),(1546,1139539913509134509),(1547,1139539913509036205),(1548,842269349196808334),(1556,1058470170803527855),(1560,7969961829223346929810),(1563,96217066512527),(1566,132503232192687),(1567,1085496717980590253),(1570,846779546028318867),(1571,13577348635934797389872),(1574,65289410719586457463455889),(1575,1139531114798727325),(1576,1785971),(1579,134155586912370),(1581,990912328639144093),(1582,2072640),(1583,2064475),(1585,1040432681274720431),(1586,2064602),(1589,1040428282355720238),(1591,1040437628540108969),(1592,8080516174183870578843),(1593,126457662332999),(1596,15704998003),(1597,9150620988537844391975),(1609,11806425149670160719904),(1610,6899911046515666370695),(1613,41875225666782005104206695762565955729),(1615,279794095952431733781381193750),(1617,118761685672083),(1618,9298275991627162722397),(1621,1824026575072108616),(1622,747805852612901954708832616486),(1623,98967926202513),(1625,1040432681274515591),(1629,101717107900569),(1631,1058442681200550027),(1634,1058470170803527819),(1635,1058466322915647623),(1644,129206173704365),(1645,842269349196734606),(1648,108202661326189092844003375),(1651,6752319075129433923726),(1652,119857237680263),(1653,9335110971468507898056),(1655,100615582834826),(1660,1837521980522823709),(1663,37783396393906147640672288),(1665,119859250946183),(1672,65288783476248604570755222),(1673,62870046285209169762017416),(1676,55616823422429918951276689),(1679,102816619585650),(1680,126447528566823),(1682,8154420235271450837128),(1685,9150512902143969075257),(1686,124259109585010),(1687,1917114),(1689,1917146),(1690,15975961310911032246286),(1691,16913350842),(1692,2064491),(1693,2064618),(1696,85772108308513),(1707,968387729405649031),(1711,74961665925842512922214550),(1713,120410953375858),(1714,1581242),(1715,2064499),(1716,2064615),(1717,1581168),(1719,869297544030822539),(1720,1040455771018895529),(1721,7121285486749087408281),(1722,1917043),(1723,136349643120727),(1724,1058466322915647559),(1728,106114751733806),(1729,842273747645841542),(1730,74962256293718160435380270),(1731,123155772473377),(1732,106114953125934),(1740,968376736571383955),(1751,1058466873409659027),(1756,1499200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7439f88ff0f31 0xa161e084e884ab 0x1bbc12ac92704a9 0x1e243cb84a9090a) (w 0x49417886610f42 0x59400988f102ea 0xda401581030f26 0x2c22283a117ba)) (q (w 0x18404080070716 0x59406e816686b3 0x8ec1ac84ec82cf 0x2f741b183a102ce) (w 0x2041e083fb0716 0x1c005810302ca 0x8e20b3c0610056 0x23c42d780551552))) (q (q (w 0x2046c3800b000e 0x12e0b280610096 0x155a1acc3a70389 0xbea0b3c04b02ce) (w 0x20402581670cc6 0x232c1ab416780c2 0xf042748013132a 0xbbc57d89ce86af)) (q (w 0xff41ac83a3024a 0x5d46c3868106ea 0x40c0b3835711e2 0xac1e0800b000e) (w 0x59403080810026 0x59c1a3804a82cf 0x20dc5e1830e8097 0x199c69d82390b0a)))) (q (q (q (w 0x1541e0800b0cbe 0x18414285070a0a 0xa144ca88cb133a 0x2bf46ba41678782) (w 0x9241e0868f0a7a 0x1e5a124c3c109d2 0x3741e3828d0cfe 0x83c5ee83a10ca2)) (q (w 0x40c3c981670096 0x924005802b000e 0x144c47184ed08e2 0x8fa107c3c109d2) (w 0x1e7439f87990332 0x21bc3cb82858f16 0x195c0c4820f0dea 0x1d400987890a26))) (q (q (w 0x59c02580610102 0x92400586670056 0x13b4274847109de 0x19a107cd3b0782) (w 0x213c33c821f0cc2 0x1e8c1b4854b0e22 0xa140cc85910dea 0x1e243c587970f32)) (q (w 0x2bf42c2881f0a6a 0x199c2778471041e 0x59c12484ed09d2 0x1d404080550096) (w 0xac1e0800b00c2 0x142c11c40138026 0x1ff429e81bb107a 0x1641e08afd0b0a))))) (q (q (q (q (w 0x12e009813500a6 0x1c4588c79071d 0x4d4029802b0782 0x12e025853b0026) (w 0x14e00981351071 0x164029881f1a5d 0xf04009804b026a 0x4c6d7800c8027)) (q (w 0x14e6b184e68097 0x2a1a02cc31b071d 0x22c5a64061805a 0x1edc1e782be80cf) (w 0x195448b40819a3e 0x22e00e81ab058a 0x195404587130471 0x195411c408b8356))) (q (q (w 0x6ee663804a82cf 0x83e3b786ab095d 0xa82124c60d1661 0x1c02142c0f3005a) (w 0x15fc140428d8c2e 0xc343168d63106e 0x34ec2398131153e 0x198432b823918ca)) (q (w 0x8e21a3c28d1a82 0xd1c1abc3250672 0x195c63243479a82 0xd1e32e834686b3) (w 0x1b9a1b0c63b0f11 0xa6c4764347868e 0xa6e199806302b2 0x34ec63283e11065)))) (q (q (q (w 0x13c00643659ace 0xf6c57188c8871f 0x54408b84cb10f2 0x4740a381251212) (w 0x2ae419c854100a2 0x97c102803905de 0xd9a08bc165068e 0x2a4058806b10da)) (q (w 0x4ec06c8115021a 0x46448e410d86b6 0x546034800d02c6 0x29820a1c14302bd) (w 0x45c0c94339822e 0x59419c835b05d6 0x2acc0a84393868e 0x340168173008e))) (q (q (w 0x45443680b2874f 0x4bc0af81591566 0xe4c03483a7009e 0x59419c835b068e) (w 0x4442658c4c8727 0xce41c980ef01a2 0x126a19cc165068e 0xb4c44780cb0236)) (q (w 0x3440c98069114a 0x2b2169c00b01de 0x22a40358c9b0722 0x11c418f836714da) (w 0x4ec24d849d1646 0x46c4218be6815b 0x2b609d80ad10f2 0x54c18f88a90165)))))) (q (q (q (q (q (w 0x4341c881428237 0x46408a849b0236 0xbac16980ad01b2 0xbac169805106b6) (w 0x5941a3866306b6 0x45c5308339022e 0xb42b0804680a3 0xc9442c81e1001a)) (q (w 0x11c0a28150815b 0x34079802d1aae 0xc946b78d73015a 0x1a46b78773074e) (w 0x35cc19282eb0326 0x45c0b2834700a2 0x14607989fe808f 0x144006812d0535))) (q (q (w 0x59459782eb01ae 0x64a056c347008e 0x96c08b80ad0b3e 0xe740a240ad808e) (w 0x147406482ab10fa 0x21e408880bd02b2 0x27405080a5099a 0x3bc2a081210076)) (q (w 0x279c0a2409d81ae 0x21f415540a19086 0x4bc53680a10516 0x5640b184cd0996) (w 0x3402780630242 0xbac06b8051013a 0xd1c056819305b6 0x11c12d811702ca)))) (q (q (q (w 0x126a023c11714c2 0x8e204ec0dd0f8a 0x235463240a197fa 0x224c3938547083e) (w 0x9b415786af0842 0x18743c681e30612 0x114c3cc81990ab6 0x1e246b38d3b0f42)) (q (w 0x195c3ce87a30142 0xb6c3c582c70cc2 0x59412d835b05e2 0x2861a382050326) (w 0x28419b83230471 0x1cc32b833e814b 0x2840238663014a 0x28041548050808f))) (q (q (w 0x1c6c6b18133001a 0x31941f088031266 0xbac32b82791ace 0x28645a879880e7) (w 0x59432b80730f45 0x11e1a380471aca 0x992039c0ef071d 0xd6c0c8818f0cc2)) (q (w 0x198c0238d870666 0x2960b2834705d6 0x2b60c78aa10b4d 0x2acc18f801b093d) (w 0x5cc033811d0756 0x2b2033c00901e6 0xbac0c785a7009e 0xbf4072404f81ae))))) (q (q (q (q (w 0xd1c17580a506b6 0x11c6c3833302ca 0x14f410940ad8cc6 0x2b46818957107a) (w 0x6400a8a990b16 0x4742bb815d02c6 0x1c079817300ce 0x198432e8657009e)) (q (w 0xbac06b8333014a 0xd1c0b2818f0322 0x13e33180471b0e 0x3cc45d80330325) (w 0x361c03983468067 0x361a033c663008e 0x6c24e40738d4e 0x1bc43c811f014b))) (q (q (w 0xd6a056c0f30066 0x2f6177811d039a 0x1bc2a1836b0931 0x3406580bd0326) (w 0x58c02680ad00ce 0x361c1a3816502ba 0x7ac0278663008e 0x13633180471b0e)) (q (w 0x2bc2056c6ad1b0d 0xf405681870b16 0x19c03985a7023a 0xd1c0b283350066) (w 0x13c33180471b0e 0x24dc1b3403d809a 0x21e408f80350036 0x2b4079803300de)))) (q (q (q (w 0x13401e815d02c6 0x11c6c3834702ca 0x304a019c04f0cc6 0x127201ac4cb01e6) (w 0xd4033811f0742 0xd1c0b28ab30996 0xcc33180471b0e 0x13632b851e807b)) (q (w 0xbbc0e68d731191 0xd1c026803f14da 0xcc33180471b0e 0x231c464404d807a) (w 0x5642658a6d007a 0xcc08f887907d6 0x13408e80731b0e 0xd1c331804700ce))) (q (q (w 0x185c0a2404d82ca 0xe045848d3280df 0xe0424e88791086 0x1e8c01e806f01e6) (w 0xcc0b2803514da 0x13433180471b0e 0x3cc0334033868e 0x2ae4275403d868e)) (q (w 0x12741d0803f039a 0xd1c0b2803d024a 0x29433180471b0e 0xf41a38165024a) (w 0xfe6b78238807b 0x34ec6328ab3116d 0x132c026c62b1ace 0x361c1a3803d10f2))))))) (q (q (q (q (q (q (w 0xd9a01ec663008e 0x361c06c8173009a 0xd1c01980470cc6 0x13401f800c809b) (w 0x34417781930c56 0x13c6c383470066 0x1c0401e80470cc6 0xf643c88948067)) (q (w 0xfe05883e70151 0x9440ef818316fd 0x1eb400384c71342 0x316c029899708aa) (w 0x11e6b180330202 0x28642b3806110f1 0xcc0b2883d008e 0x2862023c4550f5a))) (q (q (w 0x11c46d8ab30996 0x11e01981010f5a 0x286449a81731565 0x3cc5a1404d8066) (w 0x14244ca816906f6 0x12b2026c033009a 0x359a027c06b0136 0x19e02380618caa)) (q (w 0x24d40988839008d 0x34ea037c03300ce 0xcc49a88bd0662 0x1ac037815f1072) (w 0x134023816510f2 0x19c50c8567126a 0x2b240af40478066 0xdec4a1404d8166)))) (q (q (q (w 0x1ac03483670326 0x1ce48e80aa80df 0x47c09280d900de 0x3cc0168047050a) (w 0x19c50c89350ace 0x1ca023c03302ca 0x2d4a033c165005a 0x19c2b3853302e6)) (q (w 0x1ca033c03302ca 0x77c2998b530062 0xcc0b280671432 0x22742c1839e80cf) (w 0x27ec1bd8031075e 0x77c299851516a6 0x2401981651432 0x54c01a4031808e))) (q (q (w 0x1ba01ac53316a6 0xa14092811f01b2 0x3cc01a8567005a 0xcc0b280670062) (w 0x3cc016809c8063 0x594018816905f6 0x2112018c0090066 0x87c34f8a710596)) (q (w 0x1d43cc81990f1e 0x159c04187890462 0x58a01ac5610066 0x35c33e80511166) (w 0x3cc12e82610326 0x59401680b3099a 0x159c49a887900d6 0x1460198031098e))))) (q (q (q (q (w 0x5dc161813f0099 0x1d1c2aa80350f16 0x13343d080f3000e 0x11c2b08021003e) (w 0x17a402f8051156a 0x20c0598009010a 0x1ac0b2802d0156 0x131c2b3893510f2)) (q (w 0x12b201ac0330062 0x1e2455a818301b6 0x2405580b30106 0x77c03588db097a) (w 0x286401889a10cbe 0xcc01a816902ca 0xf342ce83ee809b 0x64c0278d030e26))) (q (q (w 0x5402081e504c6 0x2e1c026802f0aca 0x268446d806b0cbe 0x77c32a84bd0986) (w 0xc401a8a1902d2 0x1c0198165008e 0x77c5a18566805f 0xc600b801b0066)) (q (w 0x286421984bd0939 0x6c00b8031005a 0x90200bc02f0066 0x10cc25e8a050896) (w 0x6e017803303be 0xc611687b3045d 0x1e8c6b387ad15f1 0x6e00d84c70caa)))) (q (q (q (w 0x17dc2e782c505e9 0x1e6c69c864f0ca2 0x261c4a482090b36 0xf9401f80310396) (w 0xd9c02f8a87004e 0x5cc502891d093a 0x47c06c84351152 0x240b28285024a)) (q (w 0x159c49a8017005e 0xcc00d8a1901e6 0x4fc41c843a806b 0x4640ad81630662) (w 0x24d4004800702ca 0x21e41f388a91086 0x159c26084350cca 0x286401a84cd005e))) (q (q (w 0x2432020c0330036 0x1c5ae81ef0b0a 0x70c01440478ace 0x2b8c0c98047013e) (w 0xf940a383310676 0x35c2b384350cca 0x286449a8165023a 0x358c2c08d32808f)) (q (w 0x11c32785f70b96 0x123c020811d01ae 0x3cc49a801702ca 0xf9445083a31086) (w 0x130421a866510f2 0xd4266802f0ace 0x106019801b1432 0x193c2ee886b0f39)))))) (q (q (q (q (q (w 0xf943d084a10812 0x8c442184cd0cca 0x21e400b85e9007e 0x127c1c2879902ca) (w 0x130421a80f30082 0x6c2b38a19006a 0x2802023c02f0066 0x4740a381231072)) (q (w 0x2864004816509b2 0xcc419d88af126a 0x127c01f80470c82 0x59433280410bd2) (w 0x210c0798935002e 0x159c2608435099a 0x286401a887907ce 0x5e01780330036))) (q (q (w 0x115c09581f10f45 0x263200dc033126a 0x21c3c4402f87be 0xfe083815a806b) (w 0x1a22020cc370f11 0xdac4b3404781de 0x1e22026c17f1686 0x32bc3c4404f838e)) (q (w 0x17e12c878880a3 0x232469b850904a1 0x28640b488390caa 0x142437140678066) (w 0x40432a88c91a6e 0x19e03384c70066 0x6c3cd86d10019 0x1e34441861d0c4e)))) (q (q (q (w 0xcc41c810100ce 0x15c689401b802e 0x2acc006803b0fd6 0x14c34789cb05fe) (w 0x5c0b281311ac6 0xcc2b389351432 0x5140af40678036 0x59409682e500c6)) (q (w 0x3441a2406f8036 0x5c006862d0252 0xcc49a8a190036 0x1bc1988c5e80e7) (w 0x1cc2b380670f2a 0x1be00d8033126a 0xcb41e1856f1469 0x3fc5a28159028a))) (q (q (w 0x5940f6806f01b2 0x6c09680671432 0x159c49a807300c6 0x19e0338d330066) (w 0x1be06b832902b1 0x3409681e10619 0x594034832d0ee6 0x24d450c801b002e)) (q (w 0x6a034c0330ace 0x185c0334073861a 0x24d400d83310f46 0x24d409680730066) (w 0x35d2039c0330036 0x19c00d807303da 0x15040e5888e80cf 0x1bc0ad81930072))))) (q (q (q (q (w 0x3409480ef01a2 0x6c00b816500ce 0xcc2b389351432 0x9dc06a406780d2) (w 0x2c8c01c83670326 0x150c09480ef01a2 0x18c035800d10f2 0x24d42b3806900ce)) (q (w 0x5c01981651432 0xec5a940678036 0x304299811f019e 0x126c21980cb019a) (w 0xcc0b280ef1246 0x3426386550036 0x132034c067002e 0x1a417d800d01de))) (q (q (w 0x5c0198165098e 0x185c22c404d80ce 0x88c04a40698936 0xbc1d08b11063a) (w 0x5c2998b5302ae 0x1a406384970622 0x6c0948ca30616 0x19c0b286550f46)) (q (w 0xcc026816903be 0x10bc20b843080d7 0x1a406388ef00d6 0x19543d1801b1946) (w 0x134019816903be 0x359c500406980ce 0x272425680c1017e 0x4a42cf80691342)))) (q (q (q (w 0x77c32d8655001a 0x5c019804d02d2 0xfa00bc0670036 0xfe03184bd11b6) (w 0x14cc0ad84750865 0x1454017831e809b 0x1360268b530a12 0x5ec29980d90865)) (q (w 0x51402a888080d3 0x2d4c01d802f0156 0x126c07a80690a5e 0x4b4031804d11de) (w 0x5c005801b02ca 0x2be202ac067098e 0x19c21e80170026 0x1ae32a806680d3))) (q (q (w 0x1184440805d09d1 0x14c57c405d8016 0xe6c2fe849700ba 0x1ac3d180170036) (w 0x14bc01981df098e 0x1a4033865f052e 0xd9c3ed8af880bb 0x1a432f829700ba)) (q (w 0x5c00d80670a5e 0x6c096806b0f46 0x359c0a2405d802e 0x131c02e823b0a66) (w 0x1a4019816503be 0x319202ec06700d6 0xfc031804d11de 0x594096805d00aa)))))))) (q (q (q (q (q (q (q (w 0x1ac00b800b0036 0x185c080400b80ce 0xcc03587a30016 0x5e0fe84408017) (w 0x1e2200dc0df0581 0x7743c44033957e 0x13660c8788807f 0x1e2202ac35d13b5)) (q (w 0x18c4386405d854a 0x18e16c8cff0b5a 0x1e22033c22b0f11 0x18143c440698402) (w 0x1be614878880d7 0x6da039c2ed1a21 0x92c0ea4087849a 0x26e0c485a6812b))) (q (q (w 0xd2c1a482470ba9 0x27e37581fa813b 0x29622084f50ff1 0x14aa054ca490a6d) (w 0x103a055c40b09f6 0xb5c33880ad8966 0x230458b40b18156 0x620986bd0002)) (q (w 0x2ce49a851308c9 0x2f61ba842b07f9 0x29627a80a51069 0xb8205fc80f1079) (w 0x62c33886c519f2 0x3e403f40c1862e 0x249c4608016818f 0x1aec35e84b1096e)))) (q (q (q (w 0x104c2ad88e1146e 0x3261238674802f 0x9d401840cf883a 0x3e40d5858d0586) (w 0x35e13a8a1a81ab 0x21d4007845501a9 0x128427786e281ab 0x6ea06ccb030882)) (q (w 0x13d458b84ef0812 0x20e041878881bb 0x3be6b189c11065 0x1c5438b88df1109) (w 0x9141a640f58952 0xb7c13940ff859a 0x43654b8ce6820f 0x2ed2088c1b116f1))) (q (q (w 0x45624d849d0896 0x234a08bc1a90325 0x2da45b341198a26 0x65c1c5411b880e) (w 0x476592896906ce 0x20f201ec5930079 0x47e29083b507c6 0x104c220836d07a1)) (q (w 0xcf2090c4a70946 0x183c0b5412388ae 0x1561b680548257 0x1dba096c55b0819) (w 0x1e22097c0650ab6 0x6bc3c4413b8356 0x50e0d08788827f 0x1e22046c2170119))))) (q (q (q (q (w 0x92c3c4414583ce 0x54610b8266828f 0x27920a9c97f0f11 0x85c3964157842e) (w 0x56e483878882b3 0x1e220afc8f90f11 0x85c5d341638a36 0x5ae5fc878882d3)) (q (w 0x1e220b9cc3d0f11 0x2dd43c4417b844a 0x60e61f878882ff 0x285a0c3c7e70f11) (w 0x31143c4418b842e 0x65e20887888323 0x1e220d0cc710f11 0x85c23541a999b6))) (q (q (w 0x6be39e87888357 0x1e220dbc3d50f11 0x32fc3c441bb8c7a 0x71e41f87888387) (w 0x29a20eac2171299 0x52c3c441dd842e 0x79610b85f08297 0x1e220f3cb5f0f11)) (q (w 0x2d1c3c441eb86aa 0x7f660b878883df 0x2b6a100c9710f11 0xa743c44213842e) (w 0x89653e87888447 0x1e22115cb150f11 0xd4c3c4422d8e56 0x8ee6318788845f)))) (q (q (q (w 0x712120c2710f11 0x1b5c3c441c5842e 0x91e1938788848b 0x1e22125c28f0f11) (w 0x1e043c4424d8eca 0x9665ae878884a3 0x1e2212dc2950f11 0x1f743c4419f833e)) (q (w 0x28e051878884bb 0x1e22130c3970f11 0x5843c44263875a 0x9962f2878882c3) (w 0x1e22133c48d0f11 0x85c2f742718766 0x6b60d6878884e7 0x1e2213ac2990f11))) (q (q (w 0x21c3c442778a1a 0xa163cf8788810f 0x5f2072c0e50f11 0x6e43c4417d842e) (w 0x73e0e787888373 0x1e2210ac2150f11 0x68c3c44217849e 0xc601887888347)) (q (w 0x1e22127cc6f0f11 0x3543c4408b8116 0x436086878881ab 0x1e2208dc11b0f11) (w 0x2c3c94095812a 0x24f442a811c8517 0x2fc42b380b30ed6 0x2b7439788c101ba)))))) (q (q (q (q (q (w 0x1e5c3c681b50f26 0x1e642ad8d650f1e 0x1e843ce88391106 0x2e423385fa8167) (w 0x230458185270516 0x1c9c39787390dd6 0x1dd205cc55b0c06 0x5c37183150a26)) (q (w 0x1284254828b0f26 0x27dc44186290172 0x1e7441c80b30f22 0x1e843cb878d0af2) (w 0x35941de878f0f32 0x8e4329862b055a 0x17cc064874c8167 0x4bc33b820e8193))) (q (q (w 0x37c24f411d9046 0x213c159896306d2 0x1122097c1990842 0x14dc07384690d82) (w 0x338424584850c02 0x108444986f10e4e 0x2ca107c6af0d62 0x1afc05340b382ce)) (q (w 0x1e3a053c55b0d0e 0x1f6400642399aca 0x1cc1798192851f 0xa8c52a804a80e7) (w 0x1acc0594295877e 0x133c27e84808167 0x359a14bc5eb08a2 0x24e44da42998ca6)))) (q (q (q (w 0x114a14dc1250542 0x862059c0b31072 0x34422f4219832a 0x144c1be815d08ea) (w 0x2ce0598d2e81a3 0x576059802b0f15 0x1e2a14ec4531a5d 0x2f404642a18166)) (q (w 0xefc02588e3164a 0x1874561404b8026 0x1c8402a8792817b 0x3c3cc888301aa) (w 0x1e743cb84530826 0x1e843c5878d0f22 0x194441c815d0166 0x3594359866480ab))) (q (q (w 0x8641fb405580aa 0x1c8435a40d5843e 0x1e84007855b1106 0x1e740ae87910826) (w 0x230406c42198f32 0x8f405e821881b3 0x1e343ce879708a6 0x15441c82a10472)) (q (w 0x20842eb40559a5e 0x1560b38054817b 0x8a210cc8390539 0x9dc128810d03e6) (w 0x24003804100a2 0x1e2c078802d0cfa 0x3d2020c1650166 0x8f42d588390c52))))) (q (q (q (q (w 0x159c4fb800f0082 0xa2c3cb8a19126a 0x1e3402a80b30f16 0x156c0ae87910f1e) (w 0x59c6b287a10f32 0x1824359879d0432 0x15605580ac8083 0x98a055c2fd0081)) (q (w 0x2b6020853d18ba 0x97443183c5106d 0x360444d81a10286 0x203401988090326) (w 0x31743c780b38082 0x177c20d40ad815a 0x1ed41f985a50bc2 0x1ae435d8801124e))) (q (q (w 0x1fe43f7806b0ab6 0x7bc2c48d2b0fea 0x2fba07ac0410a7a 0xdb439c8793016a) (w 0x156c43d8a0d0e2a 0x1e7407a87a10f2e 0x16242c383b1077e 0x98c627893503de)) (q (w 0x2b41a1880d0a7a 0x403540f58082 0x20543bf82d10003 0x3d43dd88270fe2) (w 0x313c1df89350f3a 0x14f413185870c56 0xd0c406857909b6 0xa3a07ac041015a)))) (q (q (q (w 0x28c1df811b0e96 0x1e44086c041101a 0xb4400087748237 0x1042bc84db0f16) (w 0x2034627862b0f42 0x46c3cb80410f3a 0xd0c4068c4f126a 0x199402080f5015a)) (q (w 0x3252000c0ad0686 0x3c0358267058e 0x311c38f88750d7e 0x162413181fd0f3a) (w 0x3d6020853d03de 0x20543f884130db1 0x1e84118893501ea 0x313c1d883bf00ea))) (q (q (w 0x161c2c48a6b1136 0x14f40f7821704c6 0x1e740568343101a 0xd4207ac0410002) (w 0x407a8a89033e 0x10440680ad0686 0x14f4082810c8003 0x1041f883bf00de)) (q (w 0x429e81ce80df 0x1bc3c840ad8082 0x17cc1fa879681eb 0x218c03a80830ba2) (w 0x1c6c037806704ba 0x7fc060410d8082 0x1ac1a581bd0b52 0x1afc4c886f90e2a))))))) (q (q (q (q (q (q (w 0x1b6c39c84a3094e 0x104c3d288a70dc2 0x1d0a035c04106da 0x168c39a8ae10626) (w 0x20340af8cd90b12 0x306020823104c6 0x3041d8806b0f31 0x8c413185350826)) (q (w 0x1e4c3cb879d0082 0x4cc3ba800d030e 0x3d408681a10262 0x1e3c131871b101a) (w 0x2b4000865d0ca2 0x20c12e406b8082 0x4042b3813100ce 0x2b432e871b00d6))) (q (q (w 0x5ba000c0410002 0x2d64020406b848e 0x1ae0358040815b 0xc440b188990791) (w 0x102060c04116ae 0xc8402040f59266 0x46e1958040821b 0x1020aec3290081)) (q (w 0x7b4020416383c6 0x5be406804082cf 0x1020dec62d0081 0x4cc0204135826a) (w 0x4c609880408267 0x1020e7c3070081 0x4a402041e38606 0x7b618480408253)))) (q (q (q (w 0x1020f7c30d0081 0xc2c02041f3861e 0x7fe198804083fb 0x9ba10cc3110081) (w 0x347c02042298156 0xfe01f80408473 0x1020a2c1450081 0x9f402042518506)) (q (w 0x9de180804084df 0x1020f0c1e10081 0xcb4020427d865e 0xa3e49280408507) (w 0x10214ec8ed0081 0x2a3402042a18da6 0x5660ac80408547 0x102152c74b0081))) (q (q (w 0x57c02042a9955a 0xaae4bd804082bf 0x102156c6850081 0x2fd402042c596fa) (w 0xb4654980408597 0x1020b5c16b0081 0x53402042d389ae 0x5fe0bf8040829b)) (q (w 0x10216bca6b0081 0x316c020404d809a 0xb7e627804085b3 0x102170cad50081) (w 0x302c02042e5928e 0xbb656c804085d7 0x102178ca250081 0x1f2402042f38e82))))) (q (q (q (q (w 0xbf6544804085f7 0x32b217fc7cb0081 0x1f5402043018156 0xc1e38d80408607) (w 0x1020c3c1870081 0x1fdc02041918322 0xc2e40380408613 0x1020cbc1970081)) (q (w 0x684020430d9022 0xc3e41280408343 0x102188cab10081 0x231c02041a98352) (w 0xc5e53a8040862b 0x1020d5c1ab0081 0x724020431d9b32 0x71e0e380408393))) (q (q (w 0x10218fcab90081 0x27ac02041d583aa 0xc8e66280408643 0x102192c84d0081) (w 0x79c020432790be 0xca6431804083cf 0x1020f5c1eb0081 0x296c020432b8f06)) (q (w 0x8061008040865b 0x102197c7490081 0xcc020433190e2 0x88e11180408067) (w 0x102199ca6f0081 0x8b40204105820a 0xade15b8040845b 0x10219acc150081)))) (q (q (q (w 0x904020422f845e 0xcde1e780408483 0x10219cc8810081 0x108c020417782ee) (w 0xcf620080408677 0x102123c2470081 0x92c020433f8a46 0x9e613c80408497)) (q (w 0x10218dc31b0081 0x67c0204343870e 0x80e1018040833f 0x1021a2c8030081) (w 0x149402043479012 0x97612e80408693 0x1021a5c8890081 0x98c02040a38146))) (q (q (w 0xd46239804084c7 0x1020b0c1610081 0x99c020419b8336 0x9c6138804084cf) (w 0x1021a9c5bf0081 0x2d5c02041ad835a 0xd6e2b8804086ab 0x1021aec7b70081)) (q (w 0x2ac0ed436b8ee2 0x21e043804083b7 0x102142c2850081 0x22f4020437b91de) (w 0x2ae05580e4870b 0x102072c1b90081 0x85c020406980d2 0x85e6c180408373)))))) (q (q (q (q (q (w 0x102075c0eb0081 0x25d402042e385c6 0x19e0338040870f 0x1020e8c1d10081) (w 0x204020405b80b6 0x2060a981928083 0x46ba404d809a 0x81c2e7864e82a7)) (q (w 0xadc28988cf06fa 0x14a103c13103fe 0x24a029c5d30c7e 0xddc014867b0176) (w 0x7343d3818906c6 0x233c02981e90396 0x73c3ec82450286 0x9e4001800d0326))) (q (q (w 0x14ec32b82070122 0x51401f81530002 0x228a014c0011a76 0x1be2029c5bd039e) (w 0x24e58b84a9013e 0x1e8204fc1e904b1 0x21d404f85f30126 0x64c0e783c9088a)) (q (w 0x24413c8003001a 0xa40298793007e 0x429d8153028a 0x439480011a76) (w 0x62414d84f88053 0x2e3c20281a9150a 0x6401380230102 0xc0de824d0fb2)))) (q (q (q (w 0x195c328809104f2 0xa40a9800105be 0xa0400640198026 0x34ea011cd6300b2) (w 0x257200cc0010032 0x358c0de8455132e 0x1344325828480a7 0x174c0298007026a)) (q (w 0xa40a9853b1ac6 0x2e2014c0010006 0x1e844fb83bd0952 0x136c3ce87910f32) (w 0x195c32887970f26 0x34ec00c81530052 0x4c43ba40198002 0x14e12385668053))) (q (q (w 0x6600c80010dee 0x1660cd87d90ae9 0x600084790031 0x7ea00cc1330019) (w 0xa049c79311ca 0x5bc6ba409f82de 0x5bc3298d3a8173 0x8046b340bb8002)) (q (w 0x1e5a0a9c0010a7a 0x1e4c59f8703082a 0x2914188800d030e 0x8bc118825700be) (w 0x8b418981310266 0x97202fc1ed0432 0x226c5aa8143060e 0x3d412881730326))))) (q (q (q (q (w 0x21c037815300be 0x35d402fc0bb0002 0x13bc330807082a7 0x6dc02b879309d2) (w 0x1f440a18313001a 0x64c44d8b5502d6 0xc07a825102e6 0x21c05d805f02a6)) (q (w 0x1984029405f8002 0x202fc00100be 0x6e202fc05f0cb2 0xca419282410a7a) (w 0x4ec15d407182de 0xd04175800d04ce 0x1db417681ed0622 0x1c409a81330342))) (q (q (w 0xb6c0b781af0656 0x602f800108f2 0x994013c0271301 0x4628405f8fb2) (w 0x40b78d3280e3 0x9f40a18192810f 0xd540f7800d049a 0x1c40518087055a)) (q (w 0x17cc25c809c8177 0x34041878f04fe 0x1744322815f00ae 0x1e7418980670496) (w 0xab43d080bb1a66 0x64c16889350432 0x9f41aa800103fe 0x276038808703de)))) (q (q (q (w 0x7a41ee81c304b9 0x21443ef80c902f6 0x64c04e881911d2 0x7bc0ff827d126a) (w 0x2ec04382d106aa 0x3192038c0710002 0x1c603880878002 0x5bc04ec1cf0005)) (q (w 0x1f6401340bb80e2 0x7b416281bd049a 0x4e406586d4804f 0x202064c1ed03fe) (w 0x254064808181ea 0x156c067873f006a 0x28c3cc83bd0f1e 0x1e7433285790f42))) (q (q (w 0x1c41ac8c510176 0x78c00140c98002 0x462880c9004e 0x32605d80a300e2) (w 0xd404a808103d9 0x195c49a856703fe 0x195c0ff8934806b 0x2041a385b48103)) (q (w 0x574028805e8103 0x20449a85670392 0x429d802703c6 0x9c01a8c64804f) (w 0x28c05d80c918a2 0xcba013c0710002 0x5c33a83130462 0x27dc1de878f0ab6))))))))) (q (q (q (q (q (q (q (q (w 0x15e43c587910f32 0x1e8432b879d0c56 0x34cc013800118ca 0xd6402940178002) (w 0x19443cb8001002e 0x4845814017810e 0x40bc8016804f 0xd602c83f8802f)) (q (w 0xd40bf800707f1 0x5c000853d0f2e 0x21842b58214806b 0x32c15f8303053e) (w 0x19940dd800d1082 0x3ac1f88ce90622 0x8e4192819f05fa 0x40b78035020a))) (q (q (w 0x3f201ac01705b6 0x5e01a80170002 0xd60c9827d0321 0x600b800107a5) (w 0xdea00bc53d01c9 0x8640f589e31132 0x2e40608355064e 0x5e00b853d0002)) (q (w 0x58413185d106f5 0x226c6c4820902e6 0x1954183825d003e 0x19c19481e706aa) (w 0x13200fc00102de 0x7c3bc404d86aa 0x200bc001002e 0x5c589401f8caa)))) (q (q (q (w 0x7c2d940178002 0x2e46ba853d0342 0xd02028cc51002e 0x7c632405382e2) (w 0x202fc06f00b3 0x18e202fc05f0ef2 0x1e3c3d1806f8ab6 0x1e643d087850eb2)) (q (w 0x14d40c3879d0f26 0x7c131800d0166 0x4d409981a10462 0x17c0b78051002e) (w 0x1de4000865f00b2 0x5e000865b0002 0x85a00fc27b0f7d 0x19c1948325044e))) (q (q (w 0x5bc00b80010116 0x4cc09a800c80a3 0x5c000808b00b3 0x11e40008b1300a2) (w 0x51c1764001802e 0xca4001401783d2 0x17441e48d3280a3 0x2e40de836100ba)) (q (w 0x144000816f028a 0x1c61aa819280bf 0xd54019c0330325 0x23a040c001049e) (w 0xd463581e90022 0xce41aa80670002 0x35d46b3805100be 0xd619e80708023))))) (q (q (q (q (w 0x413e80691a75 0x19e008805f03de 0x3402b88051a65 0xab463583710042) (w 0x64c12d8069009a 0x4402880f500ce 0x53a008c05f0002 0x153c24f8935096a)) (q (w 0x74413a81830cbe 0x33406283130326 0x79c1aa83390102 0x4411280350652) (w 0xd66ba80b90002 0x14622d810f061d 0x71c0d1802102b5 0x5140008277037a))) (q (q (w 0x17e0088035013e 0x24641e3829111e5 0x2424061809b0ab2 0x17043c98103088a) (w 0x22cc0db84ed09d2 0x6f402780571026 0xa0c44d84e5027e 0x64c0b987a10422)) (q (w 0x7bc1aa8219009a 0x194c02f8225055a 0x4401a86610cbe 0x5bc04e80118002) (w 0x40403586e6806b 0x13e02c8010809b 0x195c19e837104d5 0x8413880110342)))) (q (q (q (w 0x401a813f12ba 0x4346c4405f809e 0x5c2029c20900a6 0x17c02983270156) (w 0x4c40d0804f04e2 0x314401a80110002 0x16e404c404f9aea 0x4fc4ae802100a7)) (q (w 0x4cc09a81a1001a 0x401a804f0022 0xd1c019404f98a2 0x34ca019c001049e) (w 0xd4115805980b2 0x44000804f00d2 0x1a402c801080bf 0x180a02cc001009e))) (q (q (w 0x49c48c82910d2e 0x34cc28981490312 0x1a432a864f0be6 0x24740f685cd1a76) (w 0x15641248209041a 0xdc42aa819305ea 0x20c010801502e2 0x1745aa895d0f42)) (q (w 0x17c02c8009027e 0x1a401a80330022 0x49202cc001009e 0xdc42aa82f50492) (w 0x8400a81df02e2 0x4fc4ae8083003a 0x134094831516aa 0x4008805902ca)))))) (q (q (q (q (q (w 0x5601a804f0066 0xe6429c85b316a9 0x68469940338002 0x13c00a86530066) (w 0x64a026c011006a 0x894026876d04f2 0x400a86530066 0x460088035009e)) (q (w 0x36140e98d710871 0x2fa462840158fe6 0x57c32286650b46 0xd7c5c58a3b00ae) (w 0x7bc1048193032e 0xb6c44d801702e2 0x14fc16b816f035a 0x400887f3002a))) (q (q (w 0x15542ac86748067 0x8416385670be6 0x88c43982c30116 0x5c137824d0066) (w 0xb5c44d81ad0462 0x36e416d853f02de 0x4400a879d0fe6 0x1a341c440178002)) (q (w 0x5dc1a1800d06c6 0xb940c98031067e 0xfc417f82a10662 0x8e40a5803f020a) (w 0x11e2010c1450fe6 0x4400a80170a72 0xbcc00640158002 0x64c1a4802500fa)))) (q (q (q (w 0x14fc4f985530416 0x1fcc0b7803f028a 0x5e0008011002a 0x9043b681970475) (w 0x543f980171136 0x5b200bc0010022 0x984006833b00a6 0xa840d681450042)) (q (w 0x1fcc00a80170472 0x359a008c0010022 0x5e00880158ca2 0x403487290021) (w 0x60088659002e 0x4617781851a31 0x1e3c05a823d12a5 0x1bcc35f8752802f))) (q (q (w 0xefc22280170126 0x191c3cb858109ce 0x764189853d0c8a 0x195400081ff0ec6) (w 0x171c2a240178f3a 0x213c5f2809318f6 0x1c0c37c86790dd6 0x2e743c98797014a)) (q (w 0x2a9432482ab09de 0x2264062800903e2 0x76400081fd050e 0x263ce828d002e) (w 0x314200bc23d0141 0x266b38d750012 0x29a010c28d0f1d 0x1e2c3d087590332))))) (q (q (q (q (w 0x414680210f32 0x226410c40218f3a 0xa340108c5103e2 0xc02004cd670012) (w 0x258a010c1f70cd2 0x13cc35b85c9109e 0x76a018c1990d0e 0x342019c1f90cd2)) (q (w 0x54004403583fe 0x19441de40098532 0x1e3c026c6a1007f 0x1e7400081990cae) (w 0x1e3c01f8030809f 0x17b43c9865718e6 0x1e8c0278075016a 0x1e6400082990f3a))) (q (q (w 0x1e2c6288d750c2e 0x19541b58934809f 0x46c32b8c510232 0x13c0b280091ace) (w 0x86c0108c928013 0x16a2010c23d01fe 0x10242c488b51122 0x2ee4663858103b2)) (q (w 0x664026404f877e 0x1cca026c0010f1e 0x8f410d80210066 0x1b7c46080268043) (w 0x27dc01086a3004f 0xb3416486550f2e 0x1e43c98c730062 0x13c3c8804d016a)))) (q (q (q (w 0x194c006879d047a 0x31443108133026a 0x1e640cc828d0f1e 0x15e4004853d0002) (w 0x266ba878b1ace 0x8625089a10ef5 0x238c5c487ff14b9 0x15642aa8379092a)) (q (w 0x8408a80df034a 0x1af446086b918a2 0x432b878f0d0e 0x21d44fb8b168043) (w 0xc1401087930063 0x21dc460821d03b2 0x1a8435b86bd032a 0x8f41de87a10d0e))) (q (q (w 0x195c3c786530f3a 0x1e4400080091aea 0x21dc39c80d48043 0x1a1c54086b70ab2) (w 0x19440104033847a 0x8745e787ae8043 0x1adc35d8877124e 0xfc17c404d847a)) (q (w 0x1024042873f009a 0x12c1c18cc712d2 0x46288021077e 0x246ba86570f1e) (w 0xc2010c6530f3a 0x1e8434386bd1182 0x2d43c9878f077a 0x4329879d0cae))))))) (q (q (q (q (q (q (w 0x12a018c6510042 0x1d40188c5111ba 0x246ba80010042 0xc60b385848043) (w 0x843c5403f878a 0x846b480088043 0xa8c321803e8013 0x132414481108043)) (q (w 0x9bc10b81b101f2 0x7bc1088bae8097 0xa8c09a8167007e 0x6c40e08110807f) (w 0x153c06582ca809b 0x64c24e849b02c6 0xc7408389b90c22 0x3410b80f705c2))) (q (q (w 0x69c15e404d809a 0x230c278404f85ce 0xfc19987950112 0x13c02687a302ce) (w 0x2416d80010ca2 0x12c385403f8f3a 0x314405a80210066 0x1e5c4fb803f0cca)) (q (w 0xb6c3c787910002 0xce030879d0012 0x13dc659828f0019 0x31440698021058e) (w 0x543d086650952 0x1e3c3ce87910f2e 0x19546b4401585b6 0x240198793002a)))) (q (q (q (w 0x12a412940158002 0xda45668b028067 0x3e441080bd0e06 0x8f40d580b5001a) (w 0x1e8201fc2db0f1e 0xfc3c986510066 0x40048c510042 0x1e743c880150f32)) (q (w 0x359c43a8d6713ee 0x2c405740159aea 0x1be402a8233046e 0xa6400a40218d6e) (w 0x4c00c85ec802b 0xfe1e183228067 0x52025c2db0d15 0xd2004c0090056))) (q (q (w 0x195449a8a190262 0x26004800b02ca 0x7ca00ac2e90579 0x1e8a015c1630506) (w 0xa3430b8c510012 0xd61df83868013 0x16ec026c86501a5 0x4bc3cc404f90ea)) (q (w 0x114c027846c80a7 0x194448c80090f3a 0x13e32980011432 0x107a02bc00908a5) (w 0x195402740598bba 0x3414982b8809f 0x194c29c820306a6 0xb1c1ae405d8012))))) (q (q (q (q (w 0x1e5a025c04b08da 0x24082804d809a 0x12c3ce84f70002 0x17432a80091432) (w 0x12e328804f0ca6 0x13e3ad82cf0f15 0x235c15984210041 0x4bc29a85bc80bf)) (q (w 0x31941578d6304da 0x1e8c00480210842 0x19ba010c0010332 0x230410f805500f2) (w 0xd3435b86bd10ee 0x17c07080e30042 0x1e2c3cc87a30332 0x43ad87910f2e))) (q (q (w 0x15c3c78a19009e 0x66402f40218096 0x1e5c3c587990f46 0x13c000875b0f22) (w 0x28643c78021078e 0x20b2010c0570096 0x13e00088d7047a 0x37c1e380ef18c9)) (q (w 0x1e2c3cc8199009e 0x402580090eb6 0x15602b80210f1e 0x9a459e865f0239) (w 0x24643d0879906da 0x1e2c3c883c70cb6 0x8402a800b0516 0xe32010c00100ae)))) (q (q (q (w 0xb8c0d382a717da 0xc2c3e682ff0082 0x8e429c889f05f6 0xcec24f40558012) (w 0x319406c86bc80bf 0x18600480010d0e 0x358c03f80c700bd 0x1e7432c8c650f42)) (q (w 0x154004810500c2 0xfa43ce405f8f2e 0x41425580d300c6 0x1e4a030c0010012) (w 0x1d6c3d1806100be 0x7641b7405f8f2e 0x1e741a0823d01d6 0x63c0c681950626))) (q (q (w 0x56417f80410cb2 0x1e3c02f82c709ee 0x15400080091432 0x27ea020c04b0042) (w 0x7941b2800d0986 0x214a02fc7a30002 0x1e4c32d87a11aee 0x4632834b00be)) (q (w 0x197c3ce80550f32 0x12c3c788f70012 0x282a02fc0210082 0x21a439886350d7e) (w 0x35dc11e855b0c06 0x1e3c3cc879d09ee 0x17c145865b0f42 0x1e8c02a80410cbe)))))) (q (q (q (q (q (w 0x86000804b0042 0x1e72020c447193d 0x43298651009a 0x1e2c16787911432) (w 0x8469d875b0f1e 0x8423c80210ef2 0x207442888448043 0x43dc8bd5102a)) (q (w 0x6c020404b8012 0x2c00487690f72 0x1284095401b8002 0x1361c0819d093a) (w 0x40be80591809 0x16600483f1020a 0x3410e80751281 0x7b414e81d90afe))) (q (q (w 0xf0c018405f8002 0x7fc322804d001a 0x1b54021845900be 0x6d43ce823500b2) (w 0xc600485790ca2 0x30c4250805312dd 0x94400085350ba2 0x5440eb404d8012)) (q (w 0xdc0ce8bc902ae 0x64c021837310da 0xcd462b8ceb037a 0x3d402686fb007e) (w 0x12c460806d0062 0x1ae435e88771002 0x1e3c11e8a1f0d6e 0x40be879d0af2)))) (q (q (q (w 0x41432882f71232 0xc6004802107e2 0xde20187bd0809 0xedc4d0802f06cd) (w 0xdc03a821d03b2 0x28e2017c001027a 0xbc2268235097a 0x8f434386b710ee)) (q (w 0x194448c80310f1e 0xfc408280010f3a 0x5a2017c0090042 0x33ac1ba8a91022e) (w 0x14e43e98d2d066a 0x241f881050002 0x64c1c181128063 0xc2401f8335037a))) (q (q (w 0xc600485390062 0x1f843f481990259 0xde3b087b10fca 0x200400f8d210565) (w 0x1a1c35b86b90842 0x1e4c48c8037078e 0x401786510f3a 0xc400483f1020a)) (q (w 0x3200fc6530042 0x714202830f08aa 0x14a420484ef1486 0x6c35e88c10a5a) (w 0x1e74456878f0d0e 0x3ec250837f0002 0x841f881051232 0x7c32886550012))))) (q (q (q (q (w 0x357c06f82b08037 0x9b43c58d630842 0x1a1c0018d330d6e 0x41448c80010f1e) (w 0xbe004802107e2 0x358c28380bf1471 0x194401780031a66 0x1e7400d853b0df6)) (q (w 0x7c01083f1020a 0x1f0200dc6530012 0x1d743df87b90212 0x1e72017c0090002) (w 0xbc3ad80378082 0x7c00083c70f1e 0xfc4082801b0ca2 0x194c32a80090042))) (q (q (w 0xf5c51f401b8e46 0x1d6c3c58b410f2e 0x1e7408f84a10f1e 0x40a0810b01f6) (w 0x2401083f1020a 0x14e414a401f8036 0x1d6c01b878a805f 0xfe1e380378f1e)) (q (w 0x7c1e38057006d 0x841f881050002 0x282200fc6590012 0x6cc3cc40379ac6) (w 0x1e3c3ad878b0f3a 0xa940068037078e 0x241f88105077e 0x7c00080210026)))) (q (q (q (w 0xffc421883c8083 0x12fc1c08455076a 0xc6c2de8c31037a 0x241f881051ac6) (w 0x10429d803f0026 0x841f881050002 0x7e32c801f0012 0x7e00f801b18c9)) (q (w 0x2400d84531a75 0xde01b800c807f 0x12ec4608cff0485 0x13c15987970d62) (w 0x32020c7a30f42 0x4c6b180351346 0x37c1e38d3b18ca 0x1e2c3cc81990082))) (q (q (w 0x24643c7803f0eb6 0xfc40828001003e 0x7e00d80090042 0x12bc69d8d7918c9) (w 0x1e6403286b10de2 0x10bc3ad87a307c2 0x1e2c0ef865b0f42 0x6c00f828b1432)) (q (w 0x841f881050002 0x7e32b801b8012 0x1e5a010c65d0035 0x1e443cc87a10bb6) (w 0x19843ce80570eb6 0xb6c3c580210036 0x198c00d403f8036 0x7c69d403f807e)))))))) (q (q (q (q (q (q (w 0xe94202403f807e 0xe0c5e287090eaa 0x16c1a9881b037a 0x40be8539005e) (w 0x1974330865705b6 0xfc020c6f70012 0xd401b40438036 0xd60048013077e)) (q (w 0x331c204887f1ad5 0x198c1528797001a 0x319416a8013077e 0x1d6c3cc87a11a76) (w 0x10c01f801b0012 0xb6c3c58021003e 0x7840a6401f8036 0x1b1c26e81808043))) (q (q (w 0x20dc2bf869301b6 0x2b409880f504a2 0x31941ab866106a2 0x5d432e86570012) (w 0x34ec00d801f11a2 0x6c331801b0cae 0x22541788aa28037 0x2400d84cd1ac6)) (q (w 0x9e013870e803f 0x3201bc5110709 0x2a8c44a403f85e2 0x246b182f10036) (w 0x1e8425488528087 0xef43cb87990f3a 0x1363c9804b8f1e 0x1c34381863114a1)))) (q (q (q (w 0xdba027ccff0a52 0x1a6c18c86ff03b6 0x1c1438380791956 0x14dc5c8855d0abe) (w 0x9c670823d0c16 0x1e444fb87a30332 0x1e2c3cb87990f3a 0x19443c980570f1e)) (q (w 0x136c2bc8009003e 0x143c51740538002 0x246b1804310f2 0x199402b804d0036) (w 0x1062026c00100a6 0x1cfa029c4ff118a 0x10ac2778075047e 0x4c419683210bda))) (q (q (w 0x1e8c0cc80530eea 0x1e2c3cb87990f3a 0x3450384090f1e 0xa940098001005e) (w 0xbe004804d077e 0xbc32880310095 0x402680350f26 0xc6254804e805f)) (q (w 0x9fc3f689d30051 0x358c023800d01e6 0x1e843d180310f26 0xc1c3c783bd0f2e) (w 0x194c00d800900ae 0x2802014c02f0cb2 0x11445768585039e 0x10a44af85b115c6))))) (q (q (q (q (w 0x4c152800d140e 0x240178029077e 0x6c52f84de8053 0xd72017c0090472) (w 0x19941ad800d026e 0xbe00d8009005e 0x2f1c3cb80310f41 0x64c0b1803d0f26)) (q (w 0x3c44fe82c705ba 0x196400687a306ba 0xc341a5802f0ca6 0xa600d80090052) (w 0x211435c402f87a6 0x1e8434381990ab6 0x1e3c3c583bd0f32 0x402b802f0012))) (q (q (w 0xd7403f402f8f3a 0x2441a88191976 0xb1c33a40318036 0x8f4007855b06ba) (w 0x1e5c3cc87a113ee 0x194402e80310f1e 0xbc08283f106b6 0xd02007c0010012)) (q (w 0xb8c0c7818d01d6 0x3b407883370316 0x426f82e9002a 0x15400482390036) (w 0xa40078c64802b 0x3e0148c650ca6 0xfa014c4510a05 0x184c2638d630246)))) (q (q (q (w 0x32017c01b0012 0x4c01482a50e8a 0x1ba014c009077e 0x197c3ce81bf047a) (w 0x196c1de87a1005e 0x3c01486550f46 0x114c3cc81990f1e 0xc6000878b0012)) (q (w 0x319401ec655001d 0x18e448d40318062 0xafc6398195058e 0xbc67787930542) (w 0xfc411c801b0696 0x411e87a3020a 0x197c3ce87a10ab6 0x319402a87990012))) (q (q (w 0xc401e80150f1e 0x114002400f801e 0xdb433c821f116a 0x212c39880e901ce) (w 0x6642ad8add110e 0x1e641de823d0952 0x1e743c784530f2e 0x432887a10ca6)) (q (w 0x1e2c2b380970012 0x23c2002c00f0516 0xefc2f682a5010a 0x159c00481010262) (w 0x19ac00b4015801e 0x8640aa81d905b2 0xd9c01d812703fa 0x2b140988001052e)))))) (q (q (q (q (w 0x114c639801b006e 0x189427640178012 0x1a7435784450dba 0x2b2c00b402f856a) (w 0x6c017826d0056 0x4c400087990332 0x5e004845318e6 0x1a6438886790601)) (q (w 0x2a433681f519c2 0x5c06f80e700e6 0x8f45c8807900f6 0x5942bc879d13ee) (w 0x1e640cc878f0516 0x2b14000878b08a6 0x240078101006e 0x543c886590036))) (q (q (w 0x31943cb800f0ace 0x76410c4017800a 0x9b400081990442 0x111429a85d88057) (w 0x18040fd8ce10bba 0x440088d91322 0x178c300402f8012 0x1aa442782290e4e)) (q (w 0x4054866d19c2 0x1e401540318012 0x3a4017869f0062 0x215c159826d016e) (w 0x543c88c73041e 0x4042bc84db0262 0x6643c780050f46 0x1e2c00484530f32)))) (w 0x1e8425483bd0002 0x1e5c007828b002e 0x2c00518ca 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,1917106),(2,129207650222262),(4,115),(5,1761313),(7,15772155936),(8,7121204404911619604625),(9,14698537099),(12,120406926246022),(13,152),(15,136904970035415),(16,106114483175563),(17,623996741539562493402816790642),(19,7281664854200162864104695428407328),(20,129207717552335),(25,1058466322848006278),(26,129207314866383),(32,15503843521),(33,129207314874583),(35,8486470661086244921458),(36,2535581004225035443403865492676622),(40,9150571452794127147122),(43,1925351),(59,34155954825249060334985233),(70,648596970684858415),(72,1917075),(86,120409476645021),(105,279803768576604373966018437152),(107,824258247879999602),(110,871580820129416288927610495008),(117,100616723734642),(122,12148170866),(128,105563586183201),(152,14698127515),(154,14698111115),(177,15772000427),(179,15771984011),(222,98415552807026),(223,108208011521560239842902054),(234,1053940179675463727),(238,8633846428353745231919),(255,16980091037),(258,869298093518168209),(265,1035927981061693487),(284,12282388594),(296,12013690994),(298,128457519000105273820717103),(313,4868347825001918953385699486392367),(336,100616455241842),(338,120410080436338),(340,129205569691802),(352,127008022642802),(361,103364428980338),(365,1581239),(367,139102919147677),(376,129207314825355),(395,869295894964707473),(399,869291496448434329),(418,106115020046450),(423,8154384206473894936712),(424,120409476710557),(427,12953559197),(458,67707963330606158870315041),(478,136352328237113),(552,120410819158130),(553,15772475506),(554,986406525491798130),(572,1917111),(573,3732409073848838952774638649884808),(633,279794095989347741577211330592),(691,123158188392481),(796,888878731603387024313852297264),(835,11806425149669892284448),(916,2040042),(956,1917153),(963,435806883542358030672054009992),(1024,3449209),(1051,623994324019964650324212531314),(1069,113647623771502378138214455),(1084,119311441690777),(1099,1058466873409683663),(1108,116562259992721),(1117,106115288629401),(1201,13208332681418425950255),(1204,1058466322848465038),(1211,1445686270402904086),(1242,101716906573991),(1263,1040449725517127830),(1275,131955220553809),(1303,1058466873409683661),(1361,118207768879242),(1467,309521583996816496009782427728),(1472,2072688),(1521,113259361722383),(1586,2064602),(1593,126457662332999),(1618,9298275991627162722397),(1635,1058466322915647623),(1655,100615582834826),(1682,8154420235271450837128),(1689,1917146),(1690,15975961310911032246286),(1693,2064618),(1713,120410953375858),(1731,123155772473377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x26d200accef0035 0x5415082bf01ae 0x8e4075816702c6 0x1200ac01b0012) (w 0x3c08080150cb6 0xa463240178012 0x8f42ad8639037e 0xef43ce87a10332)) (q (w 0x1e3c22987990f46 0x1432f8655002e 0x2c08080150f16 0x160048001001e) (w 0x1ca2005c9770699 0x8f4005400f800a 0x194c160879d01be 0x2e3c580090002))) (q (q (w 0x43c880d31701 0x216c2aa40158952 0x13cc35c81951002 0x341c18b810d0e) (w 0x2c3c980150026 0x2e136878b0002 0x1e640cc84f31701 0xc048826d0016)) (q (w 0x1e3c002878b0002 0x34ea001c7a1077a 0xc699400b800a 0x1400787970016) (w 0xb7a001c00508f2 0x7fc289839503ba 0x4c42b380050002 0x34cc00480030202)))) (q (q (q (w 0xe0028d3b000a 0xe00180050ef1 0x197400140058cae 0x4d41a281928017) (w 0x34ea007c0030012 0xd5c23d4015800a 0x22ec10280390022 0x4d41a28021001e)) (q (w 0xb6c0048103001a 0x3e00d8003030a 0x28ba008c0570029 0x11540168879069e) (w 0x11c178800d0086 0x61400880091ac6 0xb4a00bc01b0006 0x86004825100a2))) (q (q (w 0x75c09283a90ae5 0x6c0008213003a 0x1e1a00ec00305b6 0x64c12f801d062e) (w 0x614003802d1176 0x3a003c01b0006 0xaa41a280070042 0x1522003c0030012)) (q (w 0x31cc0cc855b004e 0x1e443cc87a10f3a 0x426d878b0f2e 0x15e400182db0022) (w 0x2dda007c7930016 0x13fc3cc87a10952 0x1e743ba879713ee 0x1400381310f46))))) (q (q (q (q (w 0x5c3c980110016 0x1469d80030cc2 0x1e6403b879c800f 0x1e4c3c5873f0f22) (w 0xc16d8659003e 0x5e00080070022 0xda469a871112c5 0x66429a80f3093e)) (q (w 0xbc43cc8023001a 0x243c58d63008e 0x1c5f180050036 0xb6c00880170002) (w 0x3e007801d8006 0x58c0c98231063d 0xd44056804901ea 0x361c3ce87910952))) (q (q (w 0x9cc00787a30f42 0x6c004801d0f26 0x40038be3000a 0xc16d8011002e) (w 0x1e00a80030cc2 0x1c007c00518c9 0x14ec55189de800f 0x358c01a800b0046)) (q (w 0xc16d801b0012 0x225a008c013000a 0x25a422880251a4a 0x331c01680851152) (w 0x241df82a5001a 0x4c00d8003030a 0x360078015000e 0x6f4019801903a9)))) (q (q (q (w 0x340048001011a 0xa009c0070026 0x1bf200bc0070082 0x329406e801984aa) (w 0x5c3cb800b000a 0x1c00887930002 0x642954011801a 0x4c66384090022)) (q (w 0x400b87970016 0x3c00a800d000e 0x541df88368003 0x2600483510262) (w 0xc0008007000a 0x240014001801e 0x46c38007000a 0x19840028c65001a))) (w 0x186630006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h55 h59 h61 h79 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573594 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4120,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1103 82),(R Z2007 u119 119),(R (R Z3094 u59 59) u64 64)⟩,⟨Z330,Z1277,Z2166,Z3385⟩,⟨(R Z563 u79 79),Z1478,Z2354,Z3763⟩,⟨Z817,Z1790,(R (R Z2747 u119 119) u125 125),Z3956⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4153,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1155 u31 31) u55 55),Z2039,(R u63 (R u61 Z3136 61) 63)⟩,⟨Z391,(R u82 Z1328 82),Z2223,Z3540⟩,⟨Z614,Z1527,Z2377,Z3848⟩,⟨Z949,(R u98 Z1829 98),(R Z2802 u114 114),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R Z191 u66 66),Z1197,Z2062,(R u128 Z3216 128)⟩,⟨(R u65 Z441 65),(R Z1391 u123 123),Z2253,Z3620⟩,⟨Z671,Z1552,Z2594,Z3900⟩,⟨(R u18 Z985 18),Z1893,(R u61 Z2917 61),Z4048⟩⟩,⟨⟨(R Z272 u2 2),Z1227,(R Z2115 u97 97),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z515,Z1425,Z2320,Z3688⟩,⟨Z722,(R u98 Z1735 98),Z2655,Z3925⟩,⟨Z1057,(R u98 Z1938 98),Z2969,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4127,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),Z2011,Z3111⟩,⟨Z342,(R Z1286 u81 81),(R (R Z2193 u47 47) u59 59),Z3434⟩,⟨Z588,(R (R Z1495 u95 95) u125 125),Z2359,Z3784⟩,⟨(R Z827 u79 79),(R Z1795 u97 97),Z2753,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨Z139,Z4157,Z139,Z139⟩,(R Z1178 u119 119),Z2043,(R u63 (R u61 Z3140 61) 63)⟩,⟨Z400,(R u82 Z1334 82),Z2229,Z3560⟩,⟨Z650,Z1532,(R (R Z2458 u47 47) u64 64),Z3860⟩,⟨Z953,(R u98 Z1839 98),(R (R Z2883 u55 55) u64 64),Z4028⟩⟩,⟨⟨(R u1 Z213 1),Z1210,(R Z2089 u33 33),Z3220⟩,⟨(R u65 Z449 65),Z1395,Z2257,Z3639⟩,⟨Z704,(R (R Z1629 u31 31) u64 64),(R (R Z2619 u55 55) u59 59),Z3906⟩,⟨(R u82 Z1000 82),(R Z1901 u97 97),(R u61 Z2930 61),Z4055⟩⟩,⟨⟨Z287,Z1233,(R u34 Z2125 34),Z3321⟩,⟨Z532,Z1430,(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z789,Z1746,Z2679,Z3931⟩,⟨Z1064,(R u98 Z1948 98),Z2992,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4131,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1120 82),Z2017,(R u128 Z3116 128)⟩,⟨(R Z350 u79 79),(R u18 Z1303 18),Z2200,Z3495⟩,⟨Z599,(R (R Z1499 u95 95) u125 125),Z2364,Z3792⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z2781,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨Z174,Z4161,Z174,Z174⟩,Z1182,Z2047,(R u61 Z3184 61)⟩,⟨Z404,(R (R Z1364 u31 31) u59 59),Z2235,Z3578⟩,⟨Z654,Z1536,(R u128 Z2478 128),Z3864⟩,⟨Z963,Z1852,(R u128 Z2899 128),Z4035⟩⟩,⟨⟨(R u65 Z227 65),Z1214,Z2096,(R u128 (R u127 Z3291 127) 128)⟩,⟨Z486,Z1401,Z2269,Z3651⟩,⟨Z714,(R u128 Z1647 128),(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨(R u82 Z1010 82),(R u34 Z1910 34),Z2958,Z4061⟩⟩,⟨⟨(R Z296 u66 66),Z1262,(R u98 Z2148 98),Z3328⟩,⟨Z546,Z1439,Z2332,Z3722⟩,⟨Z793,(R Z1770 u33 33),Z2683,Z3937⟩,⟨(R Z1072 u81 81),Z1958,Z2998,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1135,Z2025,(R u63 (R u61 Z3126 61) 63)⟩,⟨Z377,(R u82 Z1319 82),(R Z2218 u111 111),Z3524⟩,⟨Z607,Z1513,Z2371,Z3829⟩,⟨Z935,(R u34 Z1814 34),Z2788,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨⟨Z184,Z4165,Z184,Z184⟩,Z1189,Z2056,Z3195⟩,⟨(R u1 Z421 1),Z1381,Z2241,Z3616⟩,⟨(R Z666 u79 79),Z1542,Z2525,Z3881⟩,⟨(R Z969 u81 81),Z1882,(R u128 Z2903 128),Z4041⟩⟩,⟨⟨(R u65 Z237 65),Z1218,Z2106,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z498,Z1413,Z2275,Z3680⟩,⟨Z718,(R u128 Z1652 128),Z2647,Z3917⟩,⟨Z1023,(R u34 Z1923 34),(R Z2963 u125 125),Z4067⟩⟩,⟨⟨Z316,Z1268,(R u98 Z2157 98),Z3339⟩,⟨Z558,Z1445,Z2342,Z3758⟩,⟨Z797,Z1780,Z2700,Z3949⟩,⟨(R u18 Z1083 18),Z1988,(R Z3017 u114 114),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4121,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),(R (R Z3096 u59 59) u64 64)⟩,⟨Z332,Z1280,Z2170,Z3397⟩,⟨(R Z564 u79 79),Z1479,Z2356,Z3764⟩,⟨Z818,Z1791,(R (R Z2748 u119 119) u125 125),Z3957⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1158,Z2040,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z395,(R u82 Z1329 82),Z2224,Z3542⟩,⟨Z615,Z1528,Z2381,Z3849⟩,⟨Z950,(R u98 Z1836 98),(R Z2805 u114 114),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z200 1),Z1199,Z2063,(R u128 Z3217 128)⟩,⟨(R u65 Z443 65),(R (R Z1392 u95 95) u123 123),Z2254,Z3632⟩,⟨Z691,Z1606,Z2604,Z3901⟩,⟨(R u82 Z997 82),Z1894,(R u61 Z2918 61),Z4050⟩⟩,⟨⟨Z275,Z1230,(R Z2116 u97 97),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z520,Z1427,(R (R Z2323 u111 111) u125 125),Z3690⟩,⟨Z723,(R u98 Z1736 98),Z2664,Z3928⟩,⟨Z1058,(R u98 Z1942 98),Z2978,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1114 82),Z2013,Z3112⟩,⟨Z345,(R Z1287 u81 81),(R (R Z2195 u47 47) u59 59),Z3488⟩,⟨Z593,(R (R Z1496 u95 95) u125 125),Z2361,Z3787⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1796 u97 97),Z2767,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4158,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1179 u95 95) u119 119),Z2044,Z3177⟩,⟨Z401,Z1337,Z2230,Z3572⟩,⟨Z651,Z1533,(R (R Z2459 u47 47) u64 64),Z3861⟩,⟨Z960,(R u98 Z1840 98),(R (R Z2884 u55 55) u64 64),Z4030⟩⟩,⟨⟨(R u65 Z221 65),Z1211,Z2091,Z3222⟩,⟨(R u65 Z450 65),Z1398,Z2258,Z3641⟩,⟨Z706,(R (R Z1630 u31 31) u64 64),(R (R Z2620 u55 55) u59 59),Z3908⟩,⟨(R u82 Z1007 82),(R Z1903 u97 97),Z2946,Z4056⟩⟩,⟨⟨Z288,Z1234,(R u34 Z2131 34),Z3324⟩,⟨(R Z533 u15 15),Z1432,(R Z2327 u125 125),Z3716⟩,⟨Z790,Z1751,Z2680,Z3934⟩,⟨Z1065,(R u98 Z1949 98),Z2994,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4132,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),Z2019,Z3117⟩,⟨(R Z351 u79 79),(R u18 Z1306 18),Z2205,Z3496⟩,⟨Z604,Z1500,Z2365,Z3813⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1810 34),Z2782,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,Z4162,Z175,Z175⟩,Z1184,Z2052,(R u61 Z3185 61)⟩,⟨Z405,(R (R Z1366 u31 31) u59 59),Z2236,Z3579⟩,⟨Z663,Z1538,(R Z2483 u111 111),Z3866⟩,⟨(R Z964 u81 81),(R Z1877 u33 33),(R u128 Z2900 128),Z4038⟩⟩,⟨⟨(R u65 Z231 65),Z1215,Z2100,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z488,Z1403,Z2270,Z3661⟩,⟨Z715,(R u128 Z1648 128),(R (R Z2642 u119 119) u123 123),Z3914⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),Z4062⟩⟩,⟨⟨(R Z298 u66 66),Z1264,(R u98 Z2151 98),Z3333⟩,⟨Z547,Z1440,Z2333,Z3724⟩,⟨Z794,Z1777,(R Z2694 u114 114),Z3938⟩,⟨(R Z1074 u81 81),(R (R Z1979 u47 47) u55 55),Z3001,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1151 u31 31) u55 55),Z2028,(R u63 (R u61 Z3127 61) 63)⟩,⟨Z378,(R u82 Z1322 82),(R (R Z2219 u111 111) u123 123),Z3525⟩,⟨Z611,Z1514,Z2374,Z3830⟩,⟨Z936,(R u98 Z1826 98),Z2789,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨⟨Z185,Z4166,Z185,Z185⟩,Z1190,Z2058,(R Z3203 u64 64)⟩,⟨(R u65 Z434 65),(R Z1388 u95 95),Z2242,Z3617⟩,⟨(R Z667 u79 79),Z1546,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3895⟩,⟨(R u18 Z971 18),Z1886,(R u128 Z2905 128),Z4044⟩⟩,⟨⟨(R u65 Z238 65),Z1222,Z2109,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R Z509 u66 66),Z1421,Z2276,Z3683⟩,⟨Z719,(R Z1653 u95 95),Z2652,(R (R Z3919 u15 15) u79 79)⟩,⟨(R Z1048 u17 17),(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125),Z4068⟩⟩,⟨⟨Z319,Z1271,(R u98 Z2158 98),Z3341⟩,⟨(R Z559 u79 79),Z1446,Z2343,Z3760⟩,⟨Z814,Z1781,Z2733,Z3951⟩,⟨(R u18 Z1087 18),Z1991,Z3071,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4122,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1108 82),(R (R Z2009 u111 111) u119 119),(R Z3097 u64 64)⟩,⟨Z333,(R Z1282 u81 81),(R (R Z2191 u47 47) u59 59),Z3399⟩,⟨Z565,Z1481,Z2357,Z3773⟩,⟨Z820,Z1792,(R (R Z2750 u119 119) u125 125),Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1176 u95 95),Z2041,(R u63 (R u61 Z3138 61) 63)⟩,⟨Z398,(R u82 Z1331 82),Z2226,Z3543⟩,⟨Z616,Z1529,Z2435,Z3854⟩,⟨Z951,(R u98 Z1837 98),(R (R Z2880 u55 55) u64 64),Z4019⟩⟩,⟨⟨(R u1 Z206 1),Z1200,Z2064,(R u128 Z3218 128)⟩,⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),Z2255,Z3633⟩,⟨Z701,Z1617,(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨(R u82 Z998 82),Z1898,(R u61 Z2919 61),Z4053⟩⟩,⟨⟨Z281,Z1231,Z2117,(R u128 Z3316 128)⟩,⟨Z522,Z1428,(R Z2324 u111 111),Z3697⟩,⟨Z777,(R u98 Z1739 98),Z2665,Z3929⟩,⟨Z1059,(R u98 Z1943 98),(R Z2989 u50 50),Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4129,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1115 82),Z2014,(R u128 Z3114 128)⟩,⟨(R Z347 u79 79),Z1288,(R (R Z2196 u47 47) u59 59),Z3489⟩,⟨Z594,(R (R Z1497 u95 95) u125 125),Z2362,Z3789⟩,⟨(R u82 Z906 82),(R Z1798 u97 97),Z2768,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨Z172,Z4159,Z172,Z172⟩,(R (R Z1180 u95 95) u119 119),Z2045,(R u61 Z3182 61)⟩,⟨Z402,Z1341,Z2231,Z3575⟩,⟨Z652,Z1534,(R (R Z2460 u47 47) u64 64),Z3862⟩,⟨Z961,(R u98 Z1841 98),(R u128 Z2896 128),Z4032⟩⟩,⟨⟨(R u65 Z225 65),Z1212,Z2093,Z3223⟩,⟨(R u65 Z452 65),Z1399,Z2259,Z3642⟩,⟨Z711,(R (R Z1631 u31 31) u64 64),Z2630,Z3909⟩,⟨(R u82 Z1008 82),(R Z1904 u97 97),Z2947,Z4059⟩⟩,⟨⟨Z289,Z1235,(R u34 Z2134 34),Z3325⟩,⟨Z541,Z1436,(R (R Z2328 u111 111) u125 125),Z3719⟩,⟨Z791,Z1763,Z2681,Z3935⟩,⟨Z1069,(R u98 Z1950 98),Z2995,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4135,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1126,Z2020,(R Z3121 u123 123)⟩,⟨(R Z352 u79 79),(R u18 Z1308 18),Z2211,Z3500⟩,⟨Z605,Z1503,Z2368,Z3826⟩,⟨Z917,(R u34 Z1811 34),Z2783,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨Z176,Z4163,Z176,Z176⟩,Z1186,Z2053,(R u61 Z3186 61)⟩,⟨Z406,(R (R Z1367 u31 31) u59 59),Z2239,Z3613⟩,⟨Z664,Z1540,Z2488,Z3868⟩,⟨(R Z966 u81 81),Z1880,Z2901,Z4039⟩⟩,⟨⟨(R u65 Z232 65),Z1216,Z2102,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z489,Z1404,Z2272,Z3665⟩,⟨Z716,Z1649,(R (R Z2645 u119 119) u123 123),Z3915⟩,⟨(R u82 Z1012 82),(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z4063⟩⟩,⟨⟨Z300,Z1265,(R u98 Z2152 98),Z3335⟩,⟨Z548,Z1442,Z2339,Z3745⟩,⟨Z795,Z1778,(R Z2697 u114 114),(R (R Z3940 u15 15) u79 79)⟩,⟨Z1076,(R (R Z1982 u47 47) u55 55),(R Z3012 u114 114),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4139,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1153 u31 31) u55 55),Z2031,(R u63 (R u61 Z3128 61) 63)⟩,⟨Z385,(R u82 Z1323 82),(R (R Z2221 u111 111) u123 123),Z3536⟩,⟨Z612,Z1515,Z2375,Z3831⟩,⟨(R Z940 u17 17),(R u98 Z1827 98),(R Z2800 u114 114),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨⟨Z187,Z4167,Z187,Z187⟩,Z1191,Z2060,(R u128 Z3214 128)⟩,⟨(R u65 Z437 65),(R (R Z1389 u95 95) u123 123),Z2250,Z3618⟩,⟨(R Z668 u79 79),Z1548,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3896⟩,⟨(R u18 Z972 18),Z1887,(R Z2908 u119 119),Z4045⟩⟩,⟨⟨(R u65 Z239 65),Z1224,(R Z2112 u97 97),(R u128 (R u127 Z3297 127) 128)⟩,⟨(R Z510 u66 66),Z1423,Z2307,Z3684⟩,⟨Z720,(R u34 Z1723 34),Z2653,Z3923⟩,⟨Z1051,(R u98 Z1936 98),Z2965,Z4069⟩⟩,⟨⟨(R Z322 u15 15),Z1273,(R u98 Z2160 98),Z3353⟩,⟨(R Z560 u79 79),Z1447,Z2344,Z3761⟩,⟨Z815,Z1782,Z2736,Z3952⟩,⟨(R u18 Z1089 18),(R (R Z2005 u111 111) u119 119),(R (R Z3092 u59 59) u64 64),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),(R u128 Z3110 128)⟩,⟨Z336,(R Z1285 u81 81),(R Z2192 u47 47),Z3427⟩,⟨Z585,Z1490,Z2358,Z3774⟩,⟨Z821,(R Z1794 u97 97),(R (R Z2752 u119 119) u125 125),Z3960⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1177 u95 95) u119 119),Z2042,(R u63 (R u61 Z3139 61) 63)⟩,⟨Z399,(R u82 Z1332 82),Z2228,Z3559⟩,⟨Z617,Z1530,(R (R Z2456 u47 47) u64 64),Z3858⟩,⟨Z952,(R u98 Z1838 98),(R (R Z2881 u55 55) u64 64),Z4025⟩⟩,⟨⟨(R u1 Z207 1),Z1202,Z2068,(R u128 Z3219 128)⟩,⟨(R u65 Z447 65),Z1394,Z2256,Z3635⟩,⟨Z703,(R (R Z1628 u31 31) u64 64),(R (R Z2616 u55 55) u59 59),Z3903⟩,⟨(R u82 Z999 82),(R Z1900 u97 97),(R u61 Z2929 61),Z4054⟩⟩,⟨⟨Z282,Z1232,(R u34 Z2122 34),Z3317⟩,⟨Z528,Z1429,(R (R Z2325 u111 111) u125 125),Z3704⟩,⟨Z788,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2678,Z3930⟩,⟨Z1063,(R u98 Z1944 98),(R Z2990 u50 50),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4130,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),Z2016,(R u128 Z3115 128)⟩,⟨(R Z348 u79 79),(R u18 Z1297 18),Z2198,Z3493⟩,⟨Z595,(R Z1498 u125 125),Z2363,Z3791⟩,⟨(R u82 Z907 82),Z1799,(R Z2778 u50 50),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨Z173,Z4160,Z173,Z173⟩,(R (R Z1181 u95 95) u119 119),Z2046,(R u61 Z3183 61)⟩,⟨Z403,(R (R Z1363 u31 31) u59 59),Z2233,Z3577⟩,⟨Z653,Z1535,(R u128 Z2475 128),Z3863⟩,⟨Z962,Z1850,Z2898,Z4034⟩⟩,⟨⟨(R u65 Z226 65),Z1213,Z2094,(R Z3228 u125 125)⟩,⟨Z455,Z1400,Z2265,Z3647⟩,⟨Z713,(R u128 Z1645 128),Z2636,Z3912⟩,⟨(R u82 Z1009 82),Z1905,Z2948,Z4060⟩⟩,⟨⟨Z293,(R Z1260 u17 17),(R u98 Z2145 98),Z3327⟩,⟨Z542,Z1437,Z2329,Z3721⟩,⟨Z792,(R Z1769 u33 33),Z2682,Z3936⟩,⟨(R Z1070 u81 81),Z1955,Z2997,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4136,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,Z2021,(R u63 (R u61 Z3125 61) 63)⟩,⟨Z353,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),Z3517⟩,⟨Z606,Z1512,Z2370,Z3828⟩,⟨Z924,(R u34 Z1813 34),Z2787,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨⟨Z177,Z4164,Z177,Z177⟩,Z1187,Z2055,(R u61 Z3187 61)⟩,⟨(R u1 Z420 1),Z1375,Z2240,Z3614⟩,⟨(R Z665 u79 79),Z1541,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3873⟩,⟨(R Z967 u81 81),Z1881,(R u128 Z2902 128),Z4040⟩⟩,⟨⟨(R u65 Z233 65),Z1217,Z2103,(R u128 (R u127 Z3294 127) 128)⟩,⟨Z497,Z1406,Z2274,Z3670⟩,⟨Z717,(R u128 Z1650 128),(R (R Z2646 u119 119) u123 123),Z3916⟩,⟨Z1021,(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),Z4064⟩⟩,⟨⟨Z310,Z1267,(R u98 Z2154 98),Z3337⟩,⟨Z554,Z1443,Z2341,Z3756⟩,⟨Z796,Z1779,(R Z2699 u114 114),Z3945⟩,⟨(R u18 Z1081 18),(R (R Z1983 u47 47) u55 55),(R Z3015 u114 114),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1154 u31 31) u55 55),Z2034,(R u63 (R u61 Z3135 61) 63)⟩,⟨Z389,(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3539⟩,⟨Z613,Z1516,Z2376,Z3832⟩,⟨Z948,(R u98 Z1828 98),(R Z2801 u114 114),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R Z190 u66 66),Z1192,Z2061,(R u128 Z3215 128)⟩,⟨(R u65 Z440 65),(R (R Z1390 u95 95) u123 123),Z2252,Z3619⟩,⟨(R Z670 u79 79),Z1551,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u18 Z983 18),Z1892,Z2912,Z4046⟩⟩,⟨⟨Z244,Z1225,(R Z2114 u97 97),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z512,Z1424,Z2309,Z3686⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2654,Z3924⟩,⟨Z1053,(R u98 Z1937 98),Z2968,Z4070⟩⟩,⟨⟨Z329,Z1274,(R u98 Z2161 98),Z3375⟩,⟨(R Z561 u79 79),(R u61 Z1456 61),Z2345,Z3762⟩,⟨Z816,Z1789,Z2745,Z3955⟩,⟨(R u18 Z1094 18),(R Z2006 u111 111),(R (R Z3093 u59 59) u64 64),Z4119⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
