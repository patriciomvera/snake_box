import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 548871) (lf 4899528713) (lf 9150634525732254580904) (lf 15033663584)) (node (lf 945853788350218387) (lf 62127843434513) (lf 9298262528114529304756) (lf 16241279022)) (node (lf 811043) (lf 119311441748167) (lf 3309863) (lf 128657491050586)) (node (lf 1515699) (lf 139103322218709) (lf 3285391) (lf 1515699))) (node (node (lf 11208302727) (lf 58829979639883) (lf 1639370194860933196) (lf 14630469662)) (node (lf 14429659287) (lf 132506252353741) (lf 136905641238713) (lf 2064442)) (node (lf 1368103) (lf 66526426882073) (lf 3178821) (lf 16108003440)) (node (lf 12416524441) (lf 1585320401054597152) (lf 3383707) (lf 12416524441))) (node (node (lf 756688309946753158) (lf 5436448843) (lf 1657386792527921232) (lf 1335363)) (node (lf 3959676947) (lf 133605092925651) (lf 3219847) (lf 15033172035)) (node (lf 1400875) (lf 136904298930389) (lf 3162451) (lf 133057014022256)) (node (lf 630857) (lf 893029) (lf 133050571571216) (lf 630857))) (node (node (lf 79174434898054) (lf 1504245711217672206) (lf 134156727894194) (lf 16643981347)) (node (lf 35736342749201) (lf 14564368595) (lf 3522833) (lf 136353267253326)) (node (lf 62126769446959) (lf 120960977617098) (lf 3514795) (lf 62126769446959)) (node (lf 118211393167559) (lf 127558852591782) (lf 15369175064) (lf 118211393167559)))) (node (node (node (lf 1335431) (lf 5973286921) (lf 1630362445917470794) (lf 16107405424)) (node (lf 954862087250813074) (lf 62128917192777) (lf 991319) (lf 548922)) (node (lf 1859747) (lf 118761685926086) (lf 3457327) (lf 16913219674)) (node (lf 1515671) (lf 139103322218653) (lf 3506545) (lf 1515671))) (node (node (lf 13355835527) (lf 129206509478091) (lf 132507057873069) (lf 15435874334)) (node (lf 1253401) (lf 123709085524113) (lf 136905573990584) (lf 14630469696)) (node (lf 127004935774343) (lf 53332287234073) (lf 3293509) (lf 16644874360)) (node (lf 136901614182553) (lf 123709823778976) (lf 10939924496) (lf 136901614182553))) (node (node (lf 13624500363) (lf 7315628109) (lf 132507057856721) (lf 14362632278)) (node (lf 121506840682645) (lf 133605361377491) (lf 3326211) (lf 16241279043)) (node (lf 128654404575394) (lf 123709622395033) (lf 3424599) (lf 16913416306)) (node (lf 1679561) (lf 2007269) (lf 10200793112) (lf 1679561))) (node (node (lf 936836693155233928) (lf 114363102478534) (lf 139104933028083) (lf 475182)) (node (lf 53330676293657) (lf 14832836821) (lf 3440927) (lf 14362124374)) (node (lf 132503030800529) (lf 1810525) (lf 3342691) (lf 132503030800529)) (node (lf 118210990497927) (lf 66528037642313) (lf 133051108442136) (lf 118210990497927)))) (node (node (node (lf 89070240874630) (lf 13490512009) (lf 130307900334283) (lf 286750)) (node (lf 17044108140563) (lf 132505178595533) (lf 1684412238985478230) (lf 15033172026)) (node (lf 1482915) (lf 118761685827734) (lf 3244349) (lf 128657893703776)) (node (lf 12013854871) (lf 9298154428528259072156) (lf 3252619) (lf 12013854871))) (node (node (lf 7305658333200028598407) (lf 129207314800843) (lf 139104396091565) (lf 16643981342)) (node (lf 84628054252200188107210772) (lf 8265082710607389065360) (lf 139104597410012) (lf 15704342592)) (node (lf 12416524455) (lf 136903762043093) (lf 3342663) (lf 131956831289446)) (node (lf 1441187618644951072) (lf 63229100089443) (lf 9664225296) (lf 1441187618644951072))) (node (node (lf 43431850270727) (lf 14832771277) (lf 132506990543024) (lf 15033720928)) (node (lf 14765260957) (lf 981902380739747986) (lf 3547567) (lf 119860592590926)) (node (lf 15906250925) (lf 8265118743802991411352) (lf 3391835) (lf 15906250925)) (node (lf 1876173) (lf 6912794663) (lf 10201022488) (lf 1876173))) (node (node (lf 936845490254913672) (lf 113813011087502) (lf 139104664576181) (lf 14362001454)) (node (lf 123705863938193) (lf 14832803989) (lf 3178789) (lf 131955757547606)) (node (lf 131953274978448) (lf 123709890977997) (lf 3342697) (lf 131953274978448)) (node (lf 127007486173319) (lf 132506789404841) (lf 1335452) (lf 127007486173319)))) (node (node (node (lf 4764852231) (lf 15638143177) (lf 129758144315562) (lf 524318)) (node (lf 10268893331) (lf 114912858284177) (lf 8120901689) (lf 15704342586)) (node (lf 1482925) (lf 48934106603545) (lf 3473729) (lf 16913268832)) (node (lf 66524816023577) (lf 53332555735073) (lf 3449251) (lf 66524816023577))) (node (node (lf 84122371432583) (lf 981897982156300426) (lf 8855504637150434525356) (lf 475171)) (node (lf 7969822190145161576596) (lf 50033618231379) (lf 139104597410012) (lf 2064448)) (node (lf 12416524425) (lf 123709622509721) (lf 3408207) (lf 131957099724906)) (node (lf 811075) (lf 1089997568963535010) (lf 123154966773776) (lf 811075))) (node (node (lf 25840603750407) (lf 1695823) (lf 134706483716275) (lf 16107044899)) (node (lf 1318945) (lf 1744981) (lf 3326221) (lf 126457662455886)) (node (lf 1360113478899384334) (lf 6241869899) (lf 3408225) (lf 1360113478899384334)) (node (lf 47834058006599) (lf 127008828350631) (lf 117657945423896) (lf 47834058006599))) (node (node (lf 14161191059) (lf 53331750412361) (lf 136905641074869) (lf 1876014)) (node (lf 123156108116112) (lf 5973401671) (lf 3309861) (lf 123159932829786)) (node (lf 16443154611) (lf 121510733455517) (lf 3506539) (lf 16443154611)) (node (lf 1035945575462789254) (lf 136905372803273) (lf 1278019) (lf 1035945575462789254))))) (node (node (node (node (lf 1161964990027153414) (lf 7047094345) (lf 9150666052578913616040) (lf 1876124)) (node (lf 86321931657363) (lf 62128917192781) (lf 9298276040562678857908) (lf 16643981358)) (node (lf 1368227) (lf 119311441748119) (lf 3326247) (lf 131956025983066)) (node (lf 12416606375) (lf 123709890928797) (lf 3375473) (lf 12416606375))) (node (node (lf 13355786375) (lf 12175256455500821782594) (lf 1639371844329701452) (lf 15033171998)) (node (lf 14429642899) (lf 123709085556881) (lf 136904835801273) (lf 548928)) (node (lf 1324114368157466630) (lf 66526963769429) (lf 3195205) (lf 16241279077)) (node (lf 16711622825) (lf 123709890896033) (lf 83572547584016) (lf 16711622825))) (node (node (lf 900812294652502150) (lf 6241755211) (lf 1657386792527921200) (lf 13825064995)) (node (lf 6107160595) (lf 118211795902611) (lf 3252619) (lf 15435874371)) (node (lf 58827831894059) (lf 123709622493337) (lf 3277139) (lf 136355548954736)) (node (lf 696393) (lf 1876195) (lf 136349106503696) (lf 696393))) (node (node (lf 82209907429036952849072136) (lf 114912858300615) (lf 134156727763122) (lf 16644333688)) (node (lf 53328528793617) (lf 14832804051) (lf 3162391) (lf 16913121358)) (node (lf 62125695688721) (lf 14765744338) (lf 3539297) (lf 62125695688721)) (node (lf 127007486189767) (lf 127008761233574) (lf 126454038577176) (lf 127007486189767)))) (node (node (node (lf 1204363) (lf 14027399367) (lf 1630362445917470762) (lf 16241623154)) (node (lf 954862087519248530) (lf 53331750363153) (lf 942183) (lf 13825065018)) (node (lf 19596607522) (lf 972895731106496662) (lf 3506479) (lf 15033213024)) (node (lf 12416508055) (lf 139103053717661) (lf 3539313) (lf 12416508055))) (node (node (lf 11208417415) (lf 113813212455051) (lf 139104127639757) (lf 15704342558)) (node (lf 48929945346057) (lf 132505178546321) (lf 1121530463204868280) (lf 15033172032)) (node (lf 15503515783) (lf 66526963769369) (lf 3342661) (lf 2064485)) (node (lf 483371) (lf 123709555343520) (lf 9664053264) (lf 483371))) (node (node (lf 111062084075659) (lf 14027432139) (lf 132507057660081) (lf 14630469667)) (node (lf 10738704532) (lf 120410953375891) (lf 3350935) (lf 16643981379)) (node (lf 128654337392778) (lf 136904298930329) (lf 3178841) (lf 16913465464)) (node (lf 1745097) (lf 1892455) (lf 10200834072) (lf 1745097))) (node (node (lf 936845489248256136) (lf 936862535504150670) (lf 136905641320661) (lf 524334)) (node (lf 53330676293649) (lf 16443449557) (lf 3473695) (lf 15369683030)) (node (lf 97318323159184) (lf 53332555817045) (lf 3178857) (lf 97318323159184)) (node (lf 127007083520135) (lf 13282196222757368004680) (lf 136349643374616) (lf 127007083520135)))) (node (node (node (lf 1105927) (lf 14564335817) (lf 130307900137643) (lf 1335326)) (node (lf 17044108140551) (lf 114912858316945) (lf 2039929) (lf 827450)) (node (lf 1417385) (lf 118211594469526) (lf 3277117) (lf 131956428636256)) (node (lf 1368215) (lf 9298167940976408625308) (lf 3277175) (lf 1368215))) (node (node (lf 13745036271623) (lf 120410416439435) (lf 132507057627309) (lf 2064414)) (node (lf 84628054252200188107210760) (lf 8855378520966094717072) (lf 16980541676) (lf 16107044928)) (node (lf 15637749927) (lf 119311441764505) (lf 3162443) (lf 133056342933606)) (node (lf 581699) (lf 106994141352965631956762658) (lf 113259361976336) (lf 581699))) (node (node (lf 25840603766799) (lf 15906513101) (lf 132506722107568) (lf 1876131)) (node (lf 14765236372) (lf 1089988771796639890) (lf 3211529) (lf 123159127523406)) (node (lf 129754184655018) (lf 9150562459341049888920) (lf 3490139) (lf 129754184655018)) (node (lf 1876181) (lf 128108608643271) (lf 10201071640) (lf 1876181))) (node (node (lf 1204243) (lf 1712209) (lf 134706483601589) (lf 14630469678)) (node (lf 123705863905425) (lf 16443416725) (lf 3195173) (lf 133055269191766)) (node (lf 16308936883) (lf 139103322218715) (lf 3359083) (lf 16308936883)) (node (lf 127008023044231) (lf 136904835915977) (lf 1277998) (lf 127008023044231)))) (node (node (node (lf 2617434119) (lf 15638012041) (lf 129207784521898) (lf 548894)) (node (lf 118207768879251) (lf 132506252353743) (lf 66527500640313) (lf 16107044922)) (node (lf 1876141) (lf 53332287348809) (lf 3506497) (lf 15435874405)) (node (lf 171531867463704) (lf 1585320401323098192) (lf 3187075) (lf 171531867463704))) (node (node (lf 110511187370119) (lf 1053955576194228362) (lf 9298226494919463764140) (lf 1335354)) (node (lf 7969822186296669536392) (lf 47834460741651) (lf 3162371) (lf 13825065027)) (node (lf 15637881001) (lf 136903762043081) (lf 3457359) (lf 133056611369066)) (node (lf 598083) (lf 1089999767986790562) (lf 126453501706256) (lf 598083))) (node (node (lf 43433863667727) (lf 1504246261309063238) (lf 134706483585203) (lf 16107462768)) (node (lf 18144022437905) (lf 7852433491) (lf 3375377) (lf 128656685744206)) (node (lf 1360112928808026126) (lf 1558296054712647754) (lf 3440993) (lf 1360112928808026126)) (node (lf 47834057990151) (lf 127558852821190) (lf 119856968712216) (lf 47834057990151))) (node (node (lf 12013723795) (lf 62127843434569) (lf 139104664330421) (lf 15435874350)) (node (lf 123156108083344) (lf 5973401623) (lf 3326245) (lf 14630559834)) (node (lf 12416622741) (lf 139103053766861) (lf 3539307) (lf 12416622741)) (node (lf 1646665) (lf 136905372803241) (lf 13825704014) (lf 1646665))))) (node (node (node (node (lf 1138823) (lf 5436416009) (lf 1925227) (lf 15436316774)) (node (lf 99516339658901) (lf 53331750395921) (lf 991347) (lf 2064430)) (node (lf 1400995) (lf 119311441649815) (lf 3359023) (lf 133055537627226)) (node (lf 12416606359) (lf 139103322218701) (lf 3457393) (lf 12416606359))) (node (node (lf 10134610055) (lf 12175328519691929477186) (lf 139104396091627) (lf 827422)) (node (lf 14429642887) (lf 132505178579089) (lf 136905574121688) (lf 13825065024)) (node (lf 11342766215) (lf 53332287332377) (lf 3227973) (lf 16242221170)) (node (lf 16711622809) (lf 123709823844560) (lf 10470162448) (lf 16711622809))) (node (node (lf 11476787339) (lf 7315497035) (lf 1657386792527724592) (lf 13825761358)) (node (lf 6107389983) (lf 133605361361107) (lf 3260675) (lf 15704342595)) (node (lf 129204227498123) (lf 136903762026649) (lf 3342675) (lf 16913399920)) (node (lf 696397) (lf 1908965) (lf 16912613392) (lf 696397))) (node (node (lf 88520417992841) (lf 114912858267791) (lf 133605831098546) (lf 2064419)) (node (lf 53330676293663) (lf 16443416787) (lf 3424537) (lf 119861129461846)) (node (lf 62126769446929) (lf 14765744330) (lf 3195235) (lf 62126769446929)) (node (lf 113812943986823) (lf 1908841) (lf 128653061865496) (lf 113812943986823)))) (node (node (node (lf 1335435) (lf 14564270279) (lf 1630362445917274154) (lf 16644276344)) (node (lf 954862087519273109) (lf 62128917192721) (lf 942167) (lf 14362001466)) (node (lf 1384611) (lf 118761685926038) (lf 3522863) (lf 15369764960)) (node (lf 1466535) (lf 139103053652125) (lf 3162487) (lf 1466535))) (node (node (lf 13355901063) (lf 129207314784459) (lf 139104127639725) (lf 16107044894)) (node (lf 48932092846103) (lf 132506252353681) (lf 136904768684216) (lf 1876032)) (node (lf 1035920284480454790) (lf 103972048106303450790821912) (lf 3211591) (lf 2064613)) (node (lf 2588730) (lf 1013430876934635680) (lf 9664151568) (lf 2588730))) (node (node (lf 2195532) (lf 14832738507) (lf 132506990739664) (lf 14631067738)) (node (lf 120957017759892) (lf 133605092909203) (lf 3482023) (lf 2064451)) (node (lf 11879686315) (lf 136903761928345) (lf 3277145) (lf 11879686315)) (node (lf 1876169) (lf 7047274567) (lf 10939990040) (lf 1876169))) (node (node (lf 936845490254913678) (lf 114363102478478) (lf 136905641320629) (lf 548910)) (node (lf 88521223381137) (lf 14564368533) (lf 3490079) (lf 126458199326806)) (node (lf 131953275011240) (lf 53332555817037) (lf 3211625) (lf 131953275011240)) (node (lf 127008023109831) (lf 136905372803303) (lf 16912678936) (lf 127008023109831)))) (node (node (node (lf 2617319431) (lf 15638077641) (lf 129758144512202) (lf 376862)) (node (lf 47830836387863) (lf 123709085573321) (lf 8121032793) (lf 1876026)) (node (lf 1482921) (lf 1777753) (lf 3350935) (lf 133055940280416)) (node (lf 101167016493206) (lf 1843297) (lf 3342711) (lf 101167016493206))) (node (node (lf 40133852274697) (lf 129206509461643) (lf 139104127393965) (lf 376867)) (node (lf 101715631349897) (lf 8855446076609772716176) (lf 16980541660) (lf 16241279040)) (node (lf 12416589993) (lf 123709622509769) (lf 3342667) (lf 136354877866086)) (node (lf 614467) (lf 133606435250403) (lf 117657408552976) (lf 614467))) (node (node (lf 43432789811215) (lf 15906611405) (lf 1990771) (lf 15435874339)) (node (lf 120957017759892) (lf 1089990970819895442) (lf 3293449) (lf 13825253454)) (node (lf 1360113478899417126) (lf 9150593986187708924056) (lf 3318163) (lf 1360113478899417126)) (node (lf 125358554317000) (lf 128108608643239) (lf 10201096216) (lf 125358554317000))) (node (node (lf 188435) (lf 53331750412365) (lf 139104933028053) (lf 15033172014)) (node (lf 88521156264080) (lf 9003002018649834406036) (lf 3227941) (lf 136353804124246)) (node (lf 16308920467) (lf 123709890977949) (lf 3391851) (lf 16308920467)) (node (lf 963883583378350214) (lf 136904835915945) (lf 1278010) (lf 963883583378350214)))) (node (node (node (lf 4764917767) (lf 8560262142083443769480) (lf 1941613) (lf 13825064990)) (node (lf 10268893319) (lf 123709085573265) (lf 13872496542763149099064) (lf 16241279034)) (node (lf 1876149) (lf 66526963769431) (lf 3522881) (lf 15436914790)) (node (lf 12416622745) (lf 1585320401323098144) (lf 3219847) (lf 12416622745))) (node (node (lf 92919001391241) (lf 1053962173263995018) (lf 9298240007367613317292) (lf 524323)) (node (lf 7969822190145161576584) (lf 102158438002440724053245970) (lf 3187075) (lf 14362001475)) (node (lf 15637749897) (lf 119311441666201) (lf 3490127) (lf 136355146301546)) (node (lf 630851) (lf 827491) (lf 128652524994576) (lf 630851))) (node (node (lf 113809185431691) (lf 1504246261309063182) (lf 133605898215603) (lf 16241279011)) (node (lf 35736342749209) (lf 6241853525) (lf 3457297) (lf 131955220676686)) (node (lf 1450033) (lf 121510733439179) (lf 3473761) (lf 1450033)) (node (lf 98531217785703672605851654) (lf 127558852821158) (lf 123155503644696) (lf 98531217785703672605851654))) (node (node (lf 14161207443) (lf 62128917192783) (lf 9298276040563618513076) (lf 15704342574)) (node (lf 319523) (lf 5839052823) (lf 3162407) (lf 15369715802)) (node (lf 16443187381) (lf 121510733389981) (lf 3244397) (lf 16443187381)) (node (lf 5973286983) (lf 136904835670185) (lf 14362574934) (lf 5973286983))))) (node (node (node (node (lf 1204359) (lf 7047159881) (lf 59930564976683) (lf 15704752234)) (node (lf 117108525703317) (lf 62127843418129) (lf 991335) (lf 524346)) (node (lf 1466531) (lf 118211661586583) (lf 3408175) (lf 136354072559706)) (node (lf 1515687) (lf 123709890863261) (lf 3482023) (lf 1515687))) (node (node (lf 11208351879) (lf 120410416455883) (lf 132507057873101) (lf 1875998)) (node (lf 963853893275631750) (lf 132506252353737) (lf 136905574121656) (lf 14362001472)) (node (lf 15503532199) (lf 66526963769417) (lf 3260741) (lf 16643981413)) (node (lf 136901614280857) (lf 123709823844512) (lf 9663922192) (lf 136901614280857))) (node (node (lf 13624270987) (lf 6241787981) (lf 1657386792259289136) (lf 14362001443)) (node (lf 6107389971) (lf 133604958691475) (lf 3293443) (lf 16107044931)) (node (lf 94569476931722) (lf 136904298930377) (lf 3359063) (lf 136355683172466)) (node (lf 11953940565911115726914) (lf 1941733) (lf 10470227992) (lf 11953940565911115726914))) (node (node (lf 97317584773263) (lf 113813078204559) (lf 2007157) (lf 2064547)) (node (lf 35736342700049) (lf 14295916693) (lf 3359007) (lf 123159664394326)) (node (lf 132503030833297) (lf 14698561738) (lf 3309923) (lf 132503030833297)) (node (lf 127008023060679) (lf 66528037642343) (lf 131951596797976) (lf 127008023060679)))) (node (node (node (lf 1335443) (lf 15638012103) (lf 1630361895557480490) (lf 2064540)) (node (lf 1237015) (lf 123709085573325) (lf 843863) (lf 14630469690)) (node (lf 1417379) (lf 972895731106496662) (lf 3211577) (lf 126458870415456)) (node (lf 1466519) (lf 8265136760400524181660) (lf 3211639) (lf 1466519))) (node (node (lf 13356032135) (lf 120410282221707) (lf 139104396091597) (lf 16241279006)) (node (lf 48932092846089) (lf 8855446076609906966728) (lf 139104664527069) (lf 15435874368)) (node (lf 11879653543) (lf 123709622509781) (lf 3293511) (lf 128658296356966)) (node (lf 4362543153) (lf 1859683) (lf 9664200720) (lf 4362543153))) (node (node (lf 1171471) (lf 15906480331) (lf 132506990739632) (lf 15033172003)) (node (lf 120957017759892) (lf 133605361344659) (lf 3514795) (lf 117661569302606)) (node (lf 15906218155) (lf 9150593986187843240136) (lf 3359067) (lf 15906218155)) (node (lf 1745101) (lf 7047274535) (lf 10200924184) (lf 1745101))) (node (node (lf 7674638256168252850312) (lf 114363102445710) (lf 139104664576213) (lf 13825065006)) (node (lf 123705863938201) (lf 16443482325) (lf 3522847) (lf 128657222615126)) (node (lf 131953275011216) (lf 123709890978005) (lf 3309929) (lf 131953275011216)) (node (lf 118211393151111) (lf 132506789404873) (lf 1277982) (lf 118211393151111)))) (node (node (node (lf 2617368583) (lf 14027399305) (lf 129758144512170) (lf 475166)) (node (lf 10256777027746147745798) (lf 132505178595529) (lf 8121032761) (lf 15435874362)) (node (lf 1876137) (lf 53332287348821) (lf 3375425) (lf 136354475212896)) (node (lf 1515577) (lf 53332555800657) (lf 3424633) (lf 1515577))) (node (node (lf 1188989885655097350) (lf 129207314768011) (lf 9298240007368016167116) (lf 1335342)) (node (lf 7969714099905612644488) (lf 1728595) (lf 16980476124) (lf 16643981376)) (node (lf 15637815465) (lf 136904298930391) (lf 3359055) (lf 16913317990)) (node (lf 680003) (lf 1053968771944571042) (lf 119856431841296) (lf 680003))) (node (node (lf 43433863553039) (lf 1062970472298815690) (lf 134706483716307) (lf 15436374118)) (node (lf 1288047087694561294) (lf 1089990970954113170) (lf 3293453) (lf 15369617486)) (node (lf 1360113478899417102) (lf 1794139) (lf 3375457) (lf 1360113478899417102)) (node (lf 1630279) (lf 128108608413863) (lf 113259898847256) (lf 1630279))) (node (node (lf 679955) (lf 62127843434573) (lf 139104933028021) (lf 827438)) (node (lf 123156108116120) (lf 1761367) (lf 3260709) (lf 16913186902)) (node (lf 1089970077883973778) (lf 139103053766869) (lf 3441003) (lf 1089970077883973778)) (node (lf 1035941177416278150) (lf 128108608430249) (lf 1278016) (lf 1035941177416278150)))) (node (node (node (lf 9597689991) (lf 1663051) (lf 62129722712141) (lf 14362001438)) (node (lf 118207768879239) (lf 132505178595473) (lf 136905641238745) (lf 16643981370)) (node (lf 1026919682631073954) (lf 53332287348761) (lf 3547567) (lf 16107044965)) (node (lf 16711622837) (lf 1585320401323032608) (lf 3416479) (lf 16711622837))) (node (node (lf 110511187435657) (lf 1679437) (lf 1974385) (lf 1335360)) (node (lf 7969822190145161560200) (lf 120410953392339) (lf 3195139) (lf 14630469699)) (node (lf 8560118009301034123400) (lf 136903762043033) (lf 3539279) (lf 16913350762)) (node (lf 696387) (lf 860261) (lf 131951059927056) (lf 696387))) (node (node (lf 113809185431687) (lf 1504246261309030414) (lf 134156727894226) (lf 16241680498)) (node (lf 53328528793625) (lf 6241820693) (lf 3490065) (lf 133054732320846)) (node (lf 35737416622097) (lf 120960977617098) (lf 3490145) (lf 35737416622097)) (node (lf 98531217821732469624815622) (lf 1044962122311188646) (lf 10201374744) (lf 98531217821732469624815622))) (node (node (lf 14161436819) (lf 53331750412305) (lf 9150688575524852891828) (lf 16107044910)) (node (lf 352291) (lf 12617969311018801217558) (lf 3211559) (lf 126458467762266)) (node (lf 16443154581) (lf 139103053766813) (lf 3342701) (lf 16443154581)) (node (lf 7047028807) (lf 8855486620552901755048) (lf 14631010394) (lf 7047028807))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10823a6c2c90611 0x594335474f8782 0x5842d7475182c6 0x96a3a9c7510b56) (w 0x84c0ea475584fa 0x9c4105826c8eaf 0x1d6e24786f48eb3 0x145c273c5a109cd)) (q (w 0x1d7e06286968ebb 0x145a3b0c6ff0c52 0xcac2f347638b42 0x1a7a3b2c7430e26) (w 0x1d9e3838631018a 0x14723b4c04500c1 0x1dae0d8851d89a2 0x13b40d884cf0a35))) (q (q (w 0x165e2cc85968edb 0x7523b7c3b507b5 0x16842824771867a 0x1dd607283a08ee7) (w 0x155a3afc75f0dfd 0x1de606b877789ce 0x1dee398828d0b75 0x1df6316828d0b4d)) (q (w 0x42c294855509f1 0x314316477f838e 0x1e0e381869b0f03 0xd7a282c7630a09) (w 0x4cc20147638462 0x1e1e012826e8f0b 0x9bc3c4c24b0ead 0x1e362d085828f17)))) (q (q (q (w 0x1e3e149829903a9 0x75227cc4f90215 0x8cc1b247918456 0x13be26884ee8f27) (w 0x108429285910af9 0x158426f4421838e 0x14440d644df8b12 0x130e08584f50986)) (q (w 0x6c2288c7730b05 0x161c275479582c2 0x31431147978a12 0x1c0a3cdc6f90f33) (w 0x27c18847818f02 0x121c24486ec8f3b 0x1e7c3ad87348f3f 0x1e8624486708eb7))) (q (q (w 0x1e2c13847a38d06 0x1e960a181568f17 0x16e23d3c6150c2e 0x111a3d4c0e501c2) (w 0x160c0d883a10936 0x9ba24dc5170aae 0x84c18847ab853a 0x53c25947ad8416)) (q (w 0x1ec61b986b88f5f 0x11323d9c6a90d56 0xb843c447b5884a 0xd8c1d383a90f6f) (w 0xcfc25647b986ca 0x1ef623484628f77 0x157a3dfc6490021 0x1f0e28d87c18ac2))))) (q (q (q (q (w 0xeaa29dc5870a75 0x158429e47c5854e 0x153a3e3c50b0a7b 0x1934008454f8b42) (w 0x199e33380108c9b 0x4231fc63f0021 0x18ec00846518ca2 0x1f2614a81d48c77)) (q (w 0xe9c1d583850702 0x1f360f682688f97 0x7523e4c3710f91 0xd923e7c3850702) (w 0x1f4e1bd87d1844e 0x14223b8c3330ee1 0x14640ac8509899a 0xf1c1e484b28fab))) (q (q (w 0x1f6614781d48faf 0x194e0ea86530021 0x1f6e1e383c90961 0x151a2a4c5990a91) (w 0x12243a545478b42 0x94c25847dd8dee 0x111c268858a8fbf 0x1346268850c8fc3)) (q (w 0x13b23f1c37b03a9 0x167427944cf899e 0x1c5a276c10b0a1e 0x47a3f2c6e70912) (w 0x71a324c6eb0c92 0x122434f47e78a42 0x122431847e98d1a 0x132c27d47eb8c3e)))) (q (q (q (w 0x11a425444cb8216 0xf0c1e4846089f7 0x5643b985568fdb 0x1fc6165830c8fdf) (w 0x1fce35b84850d69 0x1fd6353848d0d69 0x105a3fbc46908c1 0xdcc1b147f9876a)) (q (w 0x1ff62d085368ff7 0x167c2a847ff8aae 0x75415083a48aa3 0x12b423a83f90f9e) (w 0xfb43a248018952 0x20160f6826e9007 0x13aa403c4690949 0x11c03048098a76))) (q (q (w 0x203613782691017 0xea4134824d03a9 0x8cc1af480f851e 0x1db63b680d69023) (w 0x42276c4ed0335 0x191400846378c6e 0xf0c1e4845e8c8b 0x5643cb80d69027)) (q (w 0xccc161830c902b 0x4b6081812c902f 0x2066097813308a5 0x206e247848b0de5) (w 0x20761e283c9094d 0x207e109821908a5 0x9c4109824b0569 0x13342c2482184de)))))) (q (q (q (q (q (w 0x19c418e86829047 0x72c0e782b4904b 0x16862d08572904f 0x6c2414c1f104dd) (w 0x1f540d8482b82be 0x20be2888442905b 0x102c221878d0ae5 0x20c620e844e8ae7)) (q (w 0x10ea419c13502d5 0x166c25d4835878e 0x20de085800309e2 0x12fe26084bf0005) (w 0x12ec00144c18a5a 0xb413744bb897a 0x20e62cf8506897b 0x20ee34f81430d05))) (q (q (w 0xee241ec29703a9 0x9c21dcc1090786 0x11c20d483f8462 0xdfc2fd4841808a) (w 0x14de3c685369087 0x13362c284cd0a31 0x1e3622285858362 0x1f8a422c4250961)) (q (w 0x211e1af87e386ee 0xd8a417c82f02ad 0x5e425a484986fe 0x21360a1840c9097) (w 0xd7a2cfc59f0ae9 0xb9425a484f858a 0x214e17282d290a3 0x12da42ac29704dd)))) (q (q (q (w 0xfbc2264857883a 0x1446288815690b3 0x12da2bac8390ae9 0x166c2a0483985de) (w 0x166c29945218a42 0x15061b787c88a67 0xd9a3e4c29b0749 0x11d425a485b8462)) (q (w 0x217e1b9863290bb 0x218633f815f0b7d 0x1d4c430486382c2 0x21961f284a490c3) (w 0x752433c1e304dd 0xc4c18681e1065e 0xcd40f0831090d3 0x21b6164836690d7))) (q (q (w 0x752437c1ed04e1 0xba40ea487186e2 0x9443d6830d10e7 0x21de0f0826890eb) (w 0xc3243cc37106c9 0x21f60fb887b841a 0xc4243fc24d06c5 0x4dc20047b78f6e)) (q (w 0x752200c44d08a2 0xcd40ea488185d6 0x7bc1894883865e 0x92c10581d4910b) (w 0xd8a443c3a50622 0x222e0ea888985d2 0x752446c34703a9 0x50c343488f841a))))) (q (q (q (q (w 0x224e17181d49123 0x1294256817d0901 0x21c61b78870912b 0x5be0b8811302dd) (w 0xd8a0b8c37f0d71 0xf9425648978592 0x4ec1ff4899832e 0x1f6244dc4a50952)) (q (w 0x144422247d9852a 0x227614d82688a23 0x42286c7e10a19 0xb8c1d345cd8b9a) (w 0x43400847e1861a 0x227e15381d4821b 0x22861d58251074d 0x228e1d48213074d))) (q (q (w 0xeda452c2eb0961 0x8340fa43b78786 0x22a614683a0914f 0xd92455c5610b11) (w 0x1e72456c37b045a 0xbbc22f479d8ee2 0x22c61628363115f 0x12d2459c23104d1)) (q (w 0x4ec25448b586e6 0x21ec18948b7894a 0x22e625a868490f7 0xf8243fc87f06cd) (w 0x117a45dc2150416 0x3c415948bd876a 0x73c0e583a5074e 0x10ee12a843a917f)))) (q (q (q (w 0x9f412e87ff0735 0x8c10880429183 0x114a09cc1390047 0xd0c0ea48c387da) (w 0xd0444648c58692 0x227e150889e911b 0x114c22681510875 0x113c21981d48877)) (q (w 0x61c1ee48c7903e 0xafc11c48c98942 0x7c02148cb83aa 0xc4a036c07100da) (w 0x9c40648cd83da 0x10ac20a48cf84de 0x157a469c22911a3 0xb24339455f9156))) (q (q (w 0x19a606286689157 0x96a46ac46f0d09 0x35a46bc3a10ffe 0x185246cc25d1012) (w 0xfc41ee46698cd2 0x4b246ec12711b7 0x235422f48df825e 0x14ac0e348e18822)) (q (w 0x10f409488da8a57 0x2842e74129823e 0x238e243867a91b7 0x19ea472c6690ce5) (w 0x112425248e7891e 0x23ae247867091d3 0x12d2476c3810d09 0xd9c47248ef8f9e))))))) (q (q (q (q (q (q (w 0xe2c2f948e191c2 0x23be477868491e3 0x23ce184802d0619 0x9a247ac27304d1) (w 0xe6a47bc26d0052 0x23da47cc4410abe 0x19e447748fb8536 0x23f629b844091df)) (q (w 0xc2247fc27d0eaa 0x7e2480c8f303ee 0x1112481c26911ee 0xcdc44d490584fa) (w 0x242619b83a4920f 0x754485c42b0d09 0x173a470c67911c2 0xb8c45c490d834a))) (q (q (w 0x242c0ea88b985ca 0xd92470c8e10cf2 0x12b2485c24f04aa 0x243e1fa83dd0262) (w 0xf72488c18108c1 0x1182489c3f5024e 0x243248ac46d02e6 0x14940e3490d863e)) (q (w 0xf7401781f48a4b 0xf8a48cc3db122f 0x1e141f1491b83e2 0xf94220478587b6) (w 0x247e1f684a4923b 0x1a12490c02704dd 0x12cc342492388d2 0x249e23484b2924b)))) (q (q (q (w 0x17ca494c4690961 0x3ac335492b871a 0x24be1148902925b 0xd42498c13307fd) (w 0x2841aa4933834a 0x71a49ac3090626 0x5e424145298a52 0x12da49bc45f08ca)) (q (w 0x24ac25b49398f9e 0x19e40ea86851257 0xcdc480493b91c2 0x9743ff839e927b) (w 0x148629081c6927f 0x12a24a0c0e50cd5 0x15842a94943868a 0x158647089248aa7))) (q (q (w 0x19aa492c8d51275 0x21c17a493b81d2 0x1586492856085eb 0x8e2492c3770961) (w 0x251620b84150092 0x236e335819911b5 0x251e23783810961 0xc224a4c3850d09)) (q (w 0xfb4226494b83da 0x19e449c8684929b 0x8b443c493991c2 0xede08483b690f3) (w 0x11fa0bbc10702ed 0xf24240447f8792 0xeee08483ba8903 0x5220a3c105028d))))) (q (q (q (q (w 0xf2423e4149820a 0x120e1e4848288fb 0x10e20a5c1050295 0xf141ff4439878e) (w 0x100e1e2840287ff 0x10da21ec3c70879 0x6cc0ef4437878e 0x8960da822483bf)) (q (w 0xfaa111c1b50445 0xf0421143eb877e 0xaf60db82bc8847 0x772091c0fd0245) (w 0x4041d941dd8366 0xece04d88168203 0x203a40bc383117d 0x2074400480f8392))) (q (q (w 0x4a600481289003 0xa263c4c70005 0x131400144c98992 0x1316278810a8007) (w 0x42a278c4f30215 0x13dc08544f389ea 0x13d629181c68217 0x12420e3c527038d)) (q (w 0x163c24844f78b26 0x149e2ca84908a47 0x1392248c58d0921 0x161c26e44e58b32) (w 0x138628f84e089bb 0x13f2271c59b09c5 0x166c24844fd8b36 0x147e2ce85648923)))) (q (q (q (w 0x13d2278c59d09e1 0x164427944f58b3a 0x14962c8852489e7 0x42a001c5810005) (w 0x16040e3410b8b02 0x13562aa84d4838f 0x14ba26bc55509ad 0x1554263452f8aaa)) (q (w 0x14a62aa8528898f 0x140a26cc51509b1 0x145426445038a2a 0x40e08180108993) (w 0x42088c1110021 0x41400841098212 0x41e0838010820b 0x42087c10f0021))) (q (q (w 0x184c00845158c82 0x159632b80108aab 0x422c0c65f0021 0x17c400845878cb6) (w 0x163e33180108b1b 0x47a008c5a90021 0x3408f40098012 0x3e007811e801b)) (q (w 0x4061de81b90201 0x203a08fc3c30775 0xf1c09443bb83a2 0x9b402286368253) (w 0x41c0f982d0877b 0xedc22f459180fe 0x75446a85939272 0x19e40ea88b90cf2)))))) (q (q (q (q (q (w 0x3400481068b2b 0x166e12983a88b33 0x1a0a2cec9490749 0xa842ce45a991c6) (w 0x16762ca86791136 0x17c6168807f08c1 0x16a42c9859d066e 0x24e42ca81cf076e)) (q (w 0x167621784b68b27 0x164e2c989230b51 0xd922d4c22f06c9 0xb2447546138496) (w 0x19ec2c9859510fe 0x165611389028b27 0x190633c88ed03a9 0x22ba32bc46f0969))) (q (q (w 0xb94232465b85c6 0x11c11e465f88c2 0x203e13782690cc7 0x113422981511069) (w 0x75446a88ee915f 0x11ac48f48b98cf2 0x2356160894a917f 0x1d4c0cc82810f19)) (q (w 0x3bc07885cf0b56 0x23323c6c0d90cd6 0x13242b448eb856e 0x3c41d448ed8202) (w 0x248e1c382a311df 0x87c11087cd0cdd 0x3c00486369273 0x4841f04949801a)))) (q (q (q (w 0x12da4a7c1d707ca 0x254e1d2895184a6 0x1e8c4aac4690969 0x255e45c8685070a) (w 0x22e4342838512a1 0x1a141c284b692a3 0x1e342f949599172 0x107412787cd0cde)) (q (w 0x1a0c2c983a912b2 0x1a1445c838512a2 0xe142ce867f12ae 0x24222c9c8b90d0a) (w 0x255c2c9892904a6 0x164e45c8685070a 0x10223c6c3ed0875 0x93c25b48b98b3e))) (q (q (w 0x28c052863692a3 0xb24125835e92af 0xc4a4acc3711212 0xd0445f495b83e6) (w 0x257e162836292bb 0x14e24b0c42f0d09 0x7e413748b99172 0x8f44b1c047000a)) (q (w 0x14dc12d49659206 0xbcc06745378882 0x1a0a4b3c4b50be6 0x25ae3408969890a) (w 0x53c21e496d8b26 0xc424b8c41b12df 0x10742204973811e 0x14a42b749758962))))) (q (q (q (q (w 0x25de4b381d48adf 0x35a4bcc4251289 0x11c31b497b80aa 0x25fe118836492fb) (w 0xd8a4c0c21f06c9 0x21743424983857e 0x25b433c81d50c82 0x25b623a84b08c83)) (q (w 0x12e24c2c21f06bd 0x1334223498791d2 0xa418944cd8362 0x19041c2859a9313) (w 0x1a143208385096e 0x262e1b484b48b37 0x263633c81d508de 0x263e1b480d10be5))) (q (q (w 0x15140ef81c30579 0x6403b84c90a62 0x153c2a2c75506b6 0xe6c46085570ffa) (w 0x18d43368221131e 0xf2c339867f04fa 0x264617b868311c6 0x26444c9c5610cf9)) (q (w 0x264633786810f46 0x12da4cac24d0829 0x2666217899786d2 0x25224cdc4230811) (w 0x195c0ea49498cf2 0x19e41b48999133b 0x268621784b2933f 0xaf24d1c42f1255)))) (q (q (q (w 0x9e413a85218a42 0x1f041ad839b00ee 0x107420485790aa6 0xb0422f83af0966) (w 0x268c0ea82d908de 0x19dc33c8221133e 0x264c17b86810cda 0x8841ad45538d02)) (q (w 0x26442a987a29327 0x154e34286730cde 0x1d540efc01903bd 0x25da4c8c27d04ba) (w 0x12da4bbc679085e 0x25a42a949a3884a 0x6426045538cea 0xe2c1c681d48983))) (q (q (w 0x17cc4d3c4b7134b 0x23c44b349a98cf2 0x26a433c842f03aa 0xadc1ad48f18cfe) (w 0x160c0eb854f061e 0x125422085370142 0x1074470867d0442 0x14de13e832b0b9e)) (q (w 0x19bc47886731352 0x259e4d4868491e3 0x1a0434188f11049 0x2642478c68512d2) (w 0x884243849511fa 0xc9c20e88e10cfa 0x1a0433f84b7063a 0x13d4296839706d2)))))))) (q (q (q (q (q (q (q (w 0xc8c336867706da 0xb0417a48fd864e 0x26640ea42f588de 0xda42f988fd05ea) (w 0x173c4b4868111e2 0x19e42a988250656 0x19cc33786830cea 0x1dc26442f58d0a)) (q (w 0xd6c298c0190a62 0x88446089910eaa 0x238447c867d07d2 0x9f431a866d083a) (w 0x121c24489a90aa7 0x1a042ab854f0ffa 0xc5413e839b090a 0x23c6341867f0cea))) (q (q (w 0x1a1247ec4cb0afd 0x40445c48f191e2 0x14a429685671322 0xebc3c248b989ea) (w 0x160c0eb85a10812 0x22e41f4844111fe 0x19f411084870cf6 0x19dc33c841d11c2)) (q (w 0x19fc13e86830cda 0xd3c25b868105ee 0x25a4340898d039e 0x23c41b4836d06d6) (w 0xd3e342866f0cea 0x10bc0ea82e912ed 0x2292478c6850cf2 0x24ac0ea48a585d2)))) (q (q (q (w 0x1a1433c88f1114a 0x23fe17484b491e3 0xd3a495c1671291 0xbd633982f511e2) (w 0x77a1a7c42f1339 0x13d412e825b0a5a 0x126a478c327072e 0x173c076866b0ea6)) (q (w 0x3641d0832b0be6 0xc2403e82d492ef 0x26460f3898d8622 0x79c4ccc3ef07b5) (w 0x26460e58990933b 0xf6a4d5c9970d09 0x28418849ad83ce 0x19ec4d8c1e7135f))) (q (q (w 0x173c18a8537090e 0x115c25945378656 0x26d60f383109367 0x121c33d80a112ce) (w 0x1a0441283150a6e 0x1a0c19585cf12d2 0x7244a245378cfe 0x26e61da899c936f)) (q (w 0x26ee107820b0899 0x26f62288215089d 0xc324dfc9b911c1 0x19e421781d50582) (w 0x1a0434289b50142 0x15824e0c0a10cf6 0x27044b349c39372 0xcac2e78537090e))))) (q (q (q (q (w 0x25a418a88250d06 0x9740ef825a92cf 0x26744d9830e83bf 0x270434289671376) (w 0xc54243867b0142 0x173c4b48681104a 0xc3e29b86830656 0xd6c3aa853103bd)) (q (w 0x1dbc33e82211182 0x23e40fd81e707ca 0x18d4336841d0aa6 0x1582298c67b04fa) (w 0x14de1ab83b5136e 0x19f411085451181 0x1ff42a785310a6e 0x1e8c24485570cf6))) (q (q (w 0x19b413e839b090e 0x1a0434182590c6a 0x752298c30f12d2 0x14de33c82d912c2) (w 0x23b22a2c3b5126d 0xd6c204801900ee 0x153c2d0825b04ba 0x8841cd85570ffa)) (q (w 0x1dc29b85208aa7 0x14de336867706b6 0xe74476c0d905e9 0xe5429b85510ab2) (w 0x250430a453786ae 0x1f0447cc39d0ab3 0x26741d784090af2 0x154c13c82750a6e)))) (q (q (q (w 0xc3c31a866d083a 0x270c33e82210912 0x1e8c34184870cf6 0x25a434085310cfe) (w 0x70c0ef453784b2 0x12fc2a1852d057a 0xd6c00c80770006 0x1ff42a7825b04ba)) (q (w 0x24d2001c39b0aae 0x236c0b9819507ae 0x59c24e8949032e 0x113422883e507e2) (w 0x23e42ad85970d06 0xadc29082d905b6 0x19b433b835b00ee 0x270c33e8221072a))) (q (q (w 0x155c2a788590d02 0x9fc2d58559073a 0xc139827904ea 0x270c33e82210a6e) (w 0x121c3d184890cf6 0x19b418785310cfe 0x25a434086830c6a 0x661da84148007)) (q (w 0x23c410f82210cfa 0xdb433686770cf6 0x23c20e1c31d06d6 0x11042c187fd06b2) (w 0x19dc1cb831d083a 0xaf61b5836d0cda 0x263a16dc36901a1 0x14ec3fe855d12ee)))))) (q (q (q (q (q (w 0xe5c33f82bd0386 0x167c4cd41c38d02 0x19f411088f10a72 0x4040e1843f1386) (w 0x159c24384950cf6 0xc7429285290afa 0x19b433b8825064e 0xdb44b486810d06)) (q (w 0x117a0e1c00306d6 0x26744cf42bd8582 0x19f41108409075e 0xc3e342841d137e) (w 0xaf21acc12707c1 0xfc05e42bd88de 0x6642e7833d01da 0x6c40cb866b11b6))) (q (q (w 0xfbc229815d0cd6 0x9fc1cc85ab133e 0x147434285f304e6 0x121c33d830f0af6) (w 0x25a434080030f46 0xcf44d743978d06 0x24ec0eb82f50b9e 0xe5c1d0825b01b2)) (q (w 0xc3c2bc853d0f82 0x88400181c3072a 0x121c33d89c30cfa 0x25a434086830f46) (w 0xf8217ac25906ae 0xbd425b430f83ce 0xbd6001868506d2 0x1ff43b785831239)))) (q (q (q (w 0x1a0445c81df0cfa 0x13d4296827d0cf6 0x11821cbc66d0cee 0x25241ccc17308e2) (w 0xed43b7842d07ee 0x79c1cb82210cfa 0x107433d868103f6 0x1f0447683a0872f)) (q (w 0x22e41f484410b12 0xe5c470867d0442 0x9643368677083a 0x25a43408357072a) (w 0xc342836b06da 0x12243d184870386 0xbd433f827d0d06 0x752001c0031356))) (q (q (w 0x8b420a41c392be 0x2944ad42f5884e 0xfa61248420872f 0x17ca1fbc3f11255) (w 0x1486342842186fe 0xd8a292c4cb0ae1 0x1094259452d8842 0x14de21084b48a63)) (q (w 0xc222a1c4af0899 0x64c1f0455383ce 0x156e0f383ef10f6 0x1a122b3c7e306c5) (w 0x121434082c90a5a 0xc33986830f46 0x14b61bf80d08007 0x4fa31ac23706c9))))) (q (q (q (q (w 0x87c12e413f807a 0x4ac0f583e28cef 0xf8c10783dc9173 0x64126894491b7) (w 0x7cc18848ed876a 0x84c10c87b491e3 0x27c04d863691f3 0x24ae44f83a8923b)) (q (w 0x24d611c800b05a1 0x2506495832f074d 0x256e0e5820b1319 0x25860e483ef115d) (w 0x17ca2cdc8a30b35 0x1a142cd88a38712 0xd922cdc0030cea 0x1a1425b8967849e))) (q (q (w 0x2c11d836492ef 0x1e8a11dc36305a6 0x225c3d1498f866a 0x88446c499b92d6) (w 0x16ac30a867d00aa 0x854154808f0ede 0x79c1d2831104e6 0x1a0c24387a30cf6)) (q (w 0xc33a896b0b26 0x266c339859b01b2 0xc33a8593131e 0x19d434288a312d6) (w 0x57441840038006 0xdf41bc81d48b37 0x106c12a896e9063 0x122c33d48d9882a)))) (q (q (q (w 0x15be2b783ea92d7 0x25be0f3833b0621 0x266e1ee81870959 0x7524cfc4270829) (w 0xcc40ea49ab87f2 0xfcc1ed49b38676 0x26b61f989ac936f 0xc224dfc0a511e1)) (q (w 0x75431b81e70596 0x270633c822d046e 0x270e1ed820d1231 0xd161a6834503a9) (w 0x247c4e2c2ef1129 0x9443ab49c787da 0xfe444a475785d2 0x109c22649c98396))) (q (q (w 0x273609a89489397 0x7cc1f9802b07c1 0x8b44e081d511e2 0x10b425b49c18cf2) (w 0x27460c48310939f 0x123433889c106c9 0x2706001868110ba 0x26ca4e9c42b03a9)) (q (w 0x27042468671115a 0x25ac00186810cf2 0x108434286730d02 0x35a210c6730d0a) (w 0xd8a055c0630156 0xd9411786370596 0xc044c288d69383 0x19c24c2c31503ae))))))) (q (q (q (q (q (q (w 0x173c19f89d5891a 0x266a4ebc00301be 0x10d425b49d987da 0xc440c583de93b7) (w 0xfcc4e081d493bb 0xc4df89830cf2 0x79c4ed81d493bf 0x5f44ee81a31292)) (q (w 0x260c4ef84ad094a 0x123424586710cf6 0x108408f86810cf2 0x277e33986850006) (w 0xd7c21787890899 0x270c18089b30662 0xe824f0c3ed07b6 0x275e13e831513ae))) (q (q (w 0x25d61f2849f12e9 0x278e23b819f094d 0x25d41ef812b1381 0xcfc2e780df130a) (w 0x208c24686711366 0x19fc13e89d70aba 0xc12c867913c2 0x1a0434289df12d6)) (q (w 0x47c30a86750ce6 0x277425644218842 0x10824c2c1e712eb 0x2342210c6730a42) (w 0x11dc25a4521845a 0x72c10a889491a3 0x108443c86729383 0x277e4ea868093af)))) (q (q (q (w 0x122c33d818b1175 0x8544ef87ad095a 0xe9434089d70c82 0x19cc34283730006) (w 0xdcc4a949d78842 0x254e21086730d0a 0x8ec25689dd12d5 0x19040e582150416)) (q (w 0xe944eb811f12a6 0x1a0412c868506e6 0x254e33984210006 0x254c446837112ed) (w 0xc33c86730842 0x254e0cf84a88843 0x10ac25b497788f2 0x27760d184ac93af))) (q (q (w 0x19a421049df87ea 0x113c09a84ac8843 0x19024f0c42507f6 0x1202320c1cb039e) (w 0x265a4f2c3ff022a 0x10ac25949e7883a 0x27ae06c80d093d3 0x272a4f6c93b0739)) (q (w 0xcdc4ea49cb913e 0x1dbc106856093df 0x254e236895293e3 0x15824f9c2cf08c9) (w 0x27a44d949f58432 0x27c433d848f0ce2 0x27a6234867913ea 0x254c4a4842d0965))))) (q (q (q (q (w 0x27a623489e9116e 0x25824f8c7e31251 0x166c20449f58426 0x954127835e8b37) (w 0x27e61bd892893ef 0xc34284690a6d 0xe21086690ce6 0x26ca210c7c10af1)) (q (w 0x75229bc2c913ee 0x69425449fb84a2 0x27fe3f184b493fb 0x14de4d9853713f1) (w 0x113422984291399 0x27e621884b2939b 0x28060ea842f1251 0x117a501c2c50fc6))) (q (q (w 0xed44d645f18be2 0x281e1da899a940b 0xf6a451c8a30749 0x8344814a0983da) (w 0xb843b14a0b84d2 0x93412784b0941b 0x283e245867b0f9a 0x19bc50787570fbd)) (q (w 0x26cc34086850006 0x273a3efc49f0cf2 0x49c3e689490eae 0x278c08f83e10452) (w 0x122c33d8a0903da 0x252633c89b30d02 0x1a14001866f0fbe 0x7523efc68113aa)))) (q (q (q (w 0x209a508c7e30fa2 0x8d4134827100ba 0x247c0c583e3023e 0xc4417289570952) (w 0x19ec4a581ed131a 0x1a04246848b0ce2 0x284e0a78146904f 0x1e1e0f787870621)) (q (w 0x217250ac4751135 0x28660ea8a178716 0x75250ac1cb1429 0x17431b4a1b85ca) (w 0x11d40ea4a1d80be 0x27b618f89ec943f 0x209a510c4770965 0x1f7c001866f06ae))) (q (q (w 0x13c3bc839e9447 0x9a4138893b04e6 0x28411985cf0c2a 0xb2c1888637011e) (w 0x19ec4a581ed137e 0x19bc246848b0ce2 0xb943b14a258006 0x21740ea476385de)) (q (w 0x1f8c4b681d4944f 0x288c512867292db 0x1f7e3ef86810cea 0x1f343c3897d04dd) (w 0x35c30a497d83da 0x289641883649447 0x7b44be807d0621 0x23c511497d9296)))))) (q (q (q (q (q (w 0x7844c64a23809e 0x1141364a298396 0x28b611a841b1457 0x1f7e34087df12d1) (w 0x9a2506c2e91419 0x24742e74a2f83c6 0x247618a832b0622 0x23324cfc229133d)) (q (w 0x75431b82bf0146 0x8641138233004e 0x19e44be87cd04de 0x7842b04a3183da) (w 0x25f419f85ce9467 0x8a400c4a359276 0x281415e88e103aa 0xd6a51bc3b50cf2))) (q (q (w 0x9bc49c8a2311d6 0x155c2a7856309de 0x288c3c548eb83da 0x19e44a588cd0662) (w 0x94c4d4493983da 0x288c50e87ad056a 0x23ac1ad821f04e2 0x155c2a7856309de)) (q (w 0xadc16688ab03da 0x22ae2b184ef1272 0xa6419f88d503a9 0x28d42d585cf0526) (w 0x23ae33c892d1276 0x2392455c6751156 0x22ac1db845f0592 0x19f423480030cde)))) (q (q (q (w 0x1f7c341868513d2 0xb3450e80689273 0x129444d845f0436 0x28d42d5833f076e) (w 0x24ec139828d0b9e 0x24e41ce839b01b2 0x19fc001866f0cf2 0x1a0c34289e908d2)) (q (w 0x27fa1cdc6750fbe 0x118c0c084a707e6 0x61c253467f88d2 0x28441f981e307c2) (w 0x19a4339867f058a 0xc33784690cf2 0x934439467f91ce 0xe6c33f867090e7))) (q (q (w 0xe6e3ef86830d0a 0x19bc4ab823310d9 0x19cc16488cd0006 0xc33787df0cd2) (w 0x1dbc10a82688cd3 0x19ce118856103c6 0x1e8a0e1c7e30385 0x238c1cd84930cd2)) (q (w 0x23ac1cf439b8736 0x9b2334c97d04e6 0x28c186467f846a 0x11ac22f48e3859a) (w 0x24e6519830891d7 0x123c10789d10ce1 0x12a433c867b1136 0xb8c4944957894a))))) (q (q (q (q (w 0x19cc45e88e10be2 0x11a41f983b5146e 0x1294001866f12ae 0xc543ef868508d2) (w 0x19a2339c6830736 0x19d4001866f1156 0x1a14341839b062a 0x19a6339867d0fbe)) (q (w 0x83c23081850621 0x19c4334889b076e 0x12a433a8679121a 0x1f7c3428469094a) (w 0x19cc341839b062a 0x19ce0f689ae8cd3 0x20942e784870cf6 0xc5433484930656))) (q (q (w 0x19d4001866f0736 0x19a6127844c8737 0x19ee14883ed0f9a 0x20f233ec22904d1) (w 0xfe445748258522 0xef241ec1d5052e 0x75420c82910f0e 0xb34160867911c2)) (q (w 0xa5c43b43bd9272 0x22ae1f68a0690ef 0x273245ec1c9125d 0x243625284ad08da) (w 0xef2497c2c508bd 0x243431b83f9046a 0x209449c82cd0f0e 0xef633c89390582)))) (q (q (q (w 0x243633c89a11365 0x109447c88a503a9 0x24e63b58562914b 0x65c49d89ed0cd6) (w 0xd34253815d0b9e 0x114a49dc3f9103e 0x23fc0ea4957826a 0x24ec23486791342)) (q (w 0x23fe234890d0ce2 0x19bc1de83b71221 0x11a448f84a90006 0x8f4501845e877b) (w 0x240c4b18561076e 0x240e23486791342 0x24a42b083b70cb5 0x19e414888e903aa))) (q (q (w 0x11a425283f9123e 0x247c1de8902921b 0x243423484a507f2 0x1a14001866f11fe) (w 0xe6c3ef86750d06 0x1f34331826e877b 0x19a4457466383da 0x75421789a88cd3)) (q (w 0x13bc51183130582 0x11c48e839d0ac6 0x19bc33c826f04d2 0xaf40ea48ff8006) (w 0x1004470842f076e 0x19bc33c88ff03da 0x2332470c4930006 0xaf423183b7031e))))))))) (q (q (q (q (q (q (q (q (w 0x7542b0846f0582 0x19bc33c88e10522 0xe2c25a45618006 0x17ce0ea846f0be6) (w 0xfda2b0c5610f41 0x1134228840108e2 0xa7c33c842f1342 0x158449685ab0be6)) (q (w 0xc33784930cf2 0x2294164880e87ef 0x13bc511831110f6 0x11c48e839d0ac6) (w 0x19e40f0826f04d2 0x19bc1fb82970392 0x156424987a30006 0x19d41cd83bd0d0a))) (q (q (w 0x934449439b8fbe 0xfde2af83a0877b 0xd82200c3ed1411 0x25fa133c31304ce) (w 0xc337839b06d2 0x1586095891a8ab3 0xfcc0f2812b07c1 0xb1416781d50c6e)) (q (w 0xd941b18233044e 0xb3c1b145ab8cf2 0x4ac0f883e08be7 0x12e41298a0e8c6f) (w 0x209c4a489b3093e 0x1a0433c84850d06 0x1e8617082d48ceb 0x7b4188807d1295)))) (q (q (q (w 0x209e07680ce8fbf 0x261a449c18b0951 0x19d433848e188ea 0x1a141b480030cde) (w 0x8643c246758736 0xbb406648ff87b6 0x1a04246867485db 0xd8c15f8a108ceb)) (q (w 0xf8c51882150cf2 0x7b42ac811f1412 0x1a1433a839b06d2 0x26da2acc0030cde) (w 0x15644ea467583c6 0x1566340896b0d02 0x129a481c25303a9 0x225a486c3f50346))) (q (q (w 0x23942ac839b06d2 0xda42d587a29237 0x23942ac891b0736 0x19c447380030cde) (w 0x157c223439b9236 0x16ae14688a90ab3 0x3523d1c087019d 0xb3418448e581b2)) (q (w 0x78418448e783c2 0x27bc1cd491b8592 0x12e248ec68112d2 0x24b6217844d093e) (w 0x72410688f9101d 0x1f6448e88a291f3 0x19e4001866f0c82 0x263a48ec39b0d0a))))) (q (q (q (q (w 0xe6c48e8593068e 0x19bc32087d91146 0xe6c34286790006 0xe6e23b84a88007) (w 0x12ca2c9c49f0969 0x10bc50f464184aa 0xbbc0ea4679896a 0x12c43ab84a48d0b)) (q (w 0xea41a387ce9147 0x11c425a491d8756 0x252629e85789277 0x258e0ea82550899) (w 0x40a4b4c28f1119 0xc42015c02b00fa 0xed420d496b83de 0xc44170878a92fb))) (q (q (w 0x55a4c3c88503de 0x304264498f8a0a 0x26a606184c69343 0x26de1c3838303a9) (w 0x4f425649cd874a 0x117a011c0230272 0xed44e8c2eb05c2 0x27a617082d093ab)) (q (w 0x27b61a089cb1119 0x9724f7c3690739 0xa741d44a038ffe 0x4f410d806c940f) (w 0x54425b406d80e2 0x641da8970941f 0x270c10c81d492e3 0x75250ec3b513aa)))) (q (q (q (w 0x288e3e98a1f83c6 0x28c60f7805f04dd 0x260a519c37f0bdd 0x1d5c1b04a358fc6) (w 0x129251bc23304d2 0x279444d49c5938a 0x215c2224895912a 0xc24015831093cb)) (q (w 0x143628681589473 0xac251dc37f0c01 0x1ec0834a3d8496 0xd9417189fa947f) (w 0x1edc13749fb86ce 0x21f643e83128f6f 0x222a520c2c908c9 0x3a42ed488b90fe))) (q (q (w 0x291604180b89487 0x7bc44282e10621 0x29260f983e2948f 0x284e20d8a130829) (w 0xf822bac5750819 0x21ec4454a4b8432 0x7b41f14a4d861a 0x9b410589fa949f)) (q (w 0x79c0ea4a5184e2 0x12cc12a838e94a7 0x5e42534a55896a 0x58c2d64a5782ee) (w 0xf14504871c94b3 0x1edc4664a5b8786 0x1e2a3dbc1ed10de 0x103a52ec2e10602)))))) (q (q (q (q (q (w 0x7b41f04a5f843e 0x864107831094c3 0x29961bd859c94c7 0x222a0a5c0450295) (w 0x222e189830d03ce 0x299e16182e90619 0xd9c16982e306c9 0x29ae04480d294d3)) (q (w 0xf7242ac1e510a9 0xe0c3ec4a6d87da 0xeaa537c3a70756 0x78c5254a718fb2) (w 0x29d60f187ce94e7 0x11320fcc20d03f1 0x93c20d4a7787f2 0x5844174a79882e))) (q (q (w 0x15c02d85a6905f 0x187402985b294f7 0xa042234a7d94f6 0x9f450183a094ff) (w 0x186407185ae9407 0x10a420b4a818d56 0x16160b085849507 0x36403887a91501)) (q (w 0x1bc42478730950b 0x2a2613e825c950f 0x2a2e352805b0c31 0x1c9400680090b01) (w 0x34004863a951b 0x1552547c00f0d2a 0x3c3138009001a 0x3c31f4a918c4e)))) (q (q (q (w 0x2a4e3568009001a 0x113c22982531069 0x2a560f88030906b 0xf8a54bc8db03e9) (w 0xed41ee4a99876a 0x2a7617182d09537 0x11f623e883908fd 0x11fe13f828d0db9)) (q (w 0x113a41cc89f08a5 0x88412d4a9f884a 0x2a86166887c84b7 0x220a161c2c303a9) (w 0x95421c4aa3849e 0x32e04280ca8873 0x10e625984390969 0x50411084190c55))) (q (q (w 0x185402b815704ba 0xa8c15481d4954b 0x1f3c3f1838e954f 0xe3e17789a504a2) (w 0x129c25482191261 0x82400a80369263 0x5426a84f8802b 0x73c158403780c6)) (q (w 0x2aa609a844e89ab 0x1552555c1a50fd5 0xe7a556c05d00be 0x1f3c3194aaf84fa) (w 0x196c1d24ab18c4e 0x5a45484ab393a2 0x28cc3104ab582ce 0x72c44f89609467))))) (q (q (q (q (w 0x10c40978a9092c3 0x12da55bc44d08a6 0x113a1c7c4b3071e 0x189c1c74ab987da) (w 0x2af64d285ee9577 0x13443fe86771549 0x3ac1cf85630aae 0x57430a861914fa)) (q (w 0x1874153862304e6 0x26f415585a7052e 0x28cc21884b706d2 0x189c1c78431096e) (w 0x24e41ce46158862 0x65c2e4861901d2 0x12942538315068a 0x19de1b484770c4e))) (q (q (w 0x22dc25684af1551 0xfec4ab4a3387f6 0x2a96313875712af 0x1d5c5528543094d) (w 0x150e1fd86271466 0x2772519c89f0749 0x11d445b49dd87f6 0x2aa623b84a4954b)) (q (w 0x11dc3138abd0969 0x27745488aa907f2 0xfe455e85929553 0x19da2c9caa90c4e) (w 0x2234311845302ba 0x11343138757085e 0x2a4233bc6270eae 0x164c55486770a86)))) (q (q (q (w 0x26cc40d86288a87 0x47c4968ab707ba 0x189c3da84b508d2 0x112c1098aba8cef) (w 0x19e4227444b8cee 0x19dc10986270896 0x23442a185931552 0x884310444b8a86)) (q (w 0x164e15581d48a87 0x7da33bc15d0ed5 0x19e616a898d000e 0x24423b5c9b313d1) (w 0xdec2584911876a 0x4ec10c84029553 0x50c205413b8946 0x864106876e8947))) (q (q (w 0x2aee2158632956f 0x17ba55ec2290032 0xed432d82e701a6 0x53c46e8a90957f) (w 0xed400c841b12e2 0x117c23786329583 0x2af40ea8abf1587 0x2af61da862703c6)) (q (w 0x73c2c884b7126d 0x104c31388ed0472 0x16461da8abd0092 0x8b40ea82c51585) (w 0x5d42aa81eb0b22 0x164602483b50c4e 0x2afe0fa800705a1 0x2b0e0f982cd0aa9))))))) (q (q (q (q (q (q (w 0x2b160ea822d157d 0x7ac4a282cf0aa9 0x197c5618ac50392 0x104c024859108ca) (w 0x164655e83b50c4e 0x24d416782370aa9 0x10b40938a90926b 0x117c232893702f2)) (q (w 0x79c0f588db126a 0x105c55e86270396 0x7ae1da859114f2 0x1c03d888b03e9) (w 0x44c54184029117 0x15540f981291232 0x117c239846f1116 0x105c55e8237058a))) (q (q (w 0x29e40f581d50cbe 0x4a61da86270b22 0x140fa82bd0c65 0x7ac0ea81290472) (w 0xed4313859114f2 0x11cc5604129957a 0x73c16082bd08be 0x2aec0ea41eb876a)) (q (w 0x189c00281f503d6 0x11ce0948019157a 0x2b0c0f589d3126d 0x4a400c83b50c4e) (w 0x1faa094c4730fd6 0x1fe2094c12903ce 0x244c548842d0f5e 0xed4234846102e6)))) (q (q (q (w 0x752094c1290c66 0x25c20f5c42707de 0x11c40f584030392 0x5cc230865f08da) (w 0x1240a280191522 0xed41f181330c4e 0x1552239c1290ede 0xf8c0ba85918256)) (q (w 0x11a416687ea8f5f 0x1ebc23284610c66 0x164409483b508e6 0x4a41da83e308e6) (w 0x10b41cc8a9088e7 0x4a43b783e30266 0x18cc1da8473082e 0x11ce0c983108253))) (q (q (w 0x100a2c8c9a50971 0xc842ee47af842a 0xc7c38b4321863a 0x1762190c3210bd6) (w 0x1722445c6e70656 0x1fc0bb49358656 0x1bd203fc17908b6 0x2402190c3211116)) (q (w 0x1c5222dc309041e 0x9b2445c5e9063e 0x23143e249378fb2 0x63c18649d38392) (w 0x63e32f89d10582 0x18a455dc1290c5d 0x1d6255ec487090a 0x1292560c1c9047a))))) (q (q (q (q (w 0xf240e983c506a2 0x40914ac3839a 0x15ac2b684fd09ea 0x188a000c3bf07d6) (w 0x13d63d485a701d6 0xeaa2b6c3750f71 0x21405f47a99106 0x11ee23d81d4958b)) (q (w 0xe3c25a82531101 0x2b12440c2130eae 0xd42563c345034e 0x2a02564c1c9039e) (w 0x11bc4924a8189ea 0x16660078598924b 0x256a565c29714ed 0x7344e4495b8426))) (q (q (w 0x23e610988f89393 0xeea0f5c3c703d5 0x74c50a43bb839e 0x24c640e8930942b) (w 0x2b1a2c8c11b0b21 0x46c4634ac7823a 0x16560e48594918f 0x2a3a514c33b1451)) (q (w 0x120c2304a8f8d2a 0x944c444838cbe 0x1dbc1da89169313 0x2b361188a50922f) (w 0x2512567c7c10739 0xf1c2274ad1878e 0x7dc1884ad3878a 0xf7446d840295ab)))) (q (q (q (w 0x70c3f185a895af 0x1054024814695b3 0x5340a34adb882e 0x2b763fc80190092) (w 0xfaa028c05100c5 0xa0436945258a4a 0x29e421e45b98b72 0x3c2c74417882e)) (q (w 0x2b7e3948009001a 0x103a54bca9707c5 0x86c0214ae18442 0x2b8e21884b68087) (w 0x2b96218847d13f1 0x54a573c3871105 0x137c0314153886e 0x340078108886f))) (q (q (w 0x40a26fc3c30012 0xb942404ae9801e 0x170414086de95d7 0x2bbe177889495db) (w 0x23ca578c2c908bd 0x208c2234af38592 0x2bde0f983e095eb 0x2be610a82130959)) (q (w 0x2bee19b834b014d 0x169a57ec0a10b91 0x4a43154aff82c6 0x137a580c62f0253) (w 0x17b2581c19f0346 0xbf406b4b0586e6 0x3c0048104960f 0x3400486449613)))))) (q (q (q (q (q (w 0x17fa36bc6d7001e 0x15d43d245ff818a 0x11a425345758286 0x2c3625089f89617) (w 0x1c12587c0570dbd 0x242c64b11818a 0x19422c6c00d001e 0x2c4e006800f0012)) (q (w 0x174430b80950d19 0xe2430187ce962b 0x2c4e3868b12962f 0x3400780090ac9) (w 0x3c5464b198e3a 0x55c3e3825c951b 0x2c7610f840c9637 0x114a58fc0c50c55))) (q (q (w 0xb245264b21853e 0x83c10c874c9647 0x41c119845a964b 0x1d3423183d300f6) (w 0x21cc177865b15e6 0x2c8c4368b2503aa 0x1ee164836310fe 0xc32592c05b0ef1)) (q (w 0xf3c1f54b27947e 0x2cae06286f89653 0x2052596c05b0da5 0x14c3b64b2f80b6) (w 0x19d40ea4b3182be 0xf241e284a49667 0x218c3a986b2966b 0x55c00b8122966f)))) (q (q (q (w 0x81c1d0401782aa 0x752220c2890882 0x13f400b4b3991b6 0xed43794b3b898a) (w 0x2cf637a875b090a 0xaa59fc05f1051 0x8cc1364b418466 0xfb42534b4380ba)) (q (w 0x2d1e1a584a8968b 0x10625a4c3e507b9 0x2d362138b4b8452 0xeac1d38383154d) (w 0x2d4649188c5169f 0x38437385b50bfa 0x176437580d901ca 0x59453f4b5381ba))) (q (q (w 0x119432f82d096ab 0x2d664ae889e96af 0x23125adcaa70755 0x26f44d24b5d851e) (w 0xe7a5afc431096e 0x208c3e0844513ce 0x14aa4f3c5190a36 0xd943724b618646)) (q (w 0x1f641d24b63818a 0xe9c44083a896cb 0x2da61fc883896cf 0x2dae4958341074d) (w 0xe9c1d482ed154d 0xea41a18aa685db 0xe242fe4b6d874e 0x2dc6216892696df))))) (q (q (q (q (w 0x29425b9c2731299 0x9540ea4b759082 0x12ea5bbc451103e 0x2dee2628b798182) (w 0xeaa5bec88d0f89 0xe0c1c387d9111a 0xeac1c3888c96ff 0x26f41c743878752)) (q (w 0x2b7656e8451137b 0x20925c0c42f03a9 0x6ac0aa4b8388ea 0x3a45678578970b) (w 0xd1437785d90946 0x12941d783b5062a 0xe341bf83f30be2 0x10741b4838b134a))) (q (q (w 0x1bac234892712aa 0x2162567c6ed0dce 0x5740ac4b879176 0x73c32d8a269713) (w 0x1642634b8b8396 0x2e3e2128450971b 0x1bc42da80f11255 0x2e46375816102be)) (q (w 0x2ce61da846f1671 0x13e25bbc2e916ed 0x2dbc4aa4b93971a 0x2e563e783a696df) (w 0x1efa5cbc79702ad 0x8b411b81d51172 0x1bac59e8b631162 0x192245cc75b0d1a)))) (q (q (q (w 0x13da5ccc19f0346 0x11ac49744f7838e 0x5340a88418925f 0x114c21989aa9737) (w 0xa942c9443388a2 0x1922219c433054b 0x26942fe459395ca 0x26f64de8b8e9357)) (q (w 0x1efa5cec4850de5 0x8644d247bf8132 0x2e7e27d8b0b12aa 0x11dc1ff82190951) (w 0xed41cc4ba193c6 0x26ae37589aa9747 0x26ac5d2c2ab10b1 0x268c4de842502d6))) (q (q (w 0x109437581150232 0x1bac56e4ba78dee 0x22ec1c74add884a 0x1bac1f8812f0f6a) (w 0x26f456e8593084a 0x1bac212875b174e 0x10ac59c45938dee 0x17f44d284b7096a)) (q (w 0x1bac324812711b6 0x2d824decba3076a 0xe7426582830512 0x1dcc1b487c10936) (w 0x5040aa84b70a16 0x10b456b87f90242 0x1af41da89bd0226 0x58437a86470dd2)))))))) (q (q (q (q (q (q (q (w 0x164c3ad8b9d0de2 0x19c437b86a70dce 0x14c30f45938dea 0x6c424c839c937b) (w 0x15ec2bc851d0f82 0x12d420e83690946 0x11c41cc83af0966 0x9142114add8d1a)) (q (w 0x141c2cf84a3081e 0x13c42bf84ff002e 0x49c1ee83af0996 0x1ba456e864907e2) (w 0x50c37a86e70c8e 0x91621f83cb0d1a 0x1b3c4de82211635 0x59c13982970b6a))) (q (q (w 0xdfc5af88590dca 0x10c425b85fd134a 0x1a340a186eb048a 0x114a122c6f5173a) (w 0x12da211c3ef0556 0x1bac2fe89a5069e 0x3b4068434f8846 0x16d41a78b9c937b)) (q (w 0x1bd4122815d02be 0x12da122c75b0dde 0x6c420e849913de 0x167c3e085170946) (w 0x5c283850b0ee6 0x13c42b484ff0202 0x58422a81430996 0x1a3437a86f10796)))) (q (q (q (w 0x9145ce86e90c8e 0x1bd42c986ef0eb6 0x19c437b86e70d4e 0x2e7c4fc8b98848b) (w 0x17f440d86eb08d2 0x65c49c434f8dda 0xe3c1b48af9073e 0x2a7c139815d096e)) (q (w 0xfb437584250f6a 0x2e0c2c844ff869e 0x10c44a689bb1232 0x47c48983db0c92) (w 0x278c27f85fd159e 0x1bac1a783cb07da 0x206a1a7c6e70d1a 0x1bac5cc85fd173e))) (q (q (w 0x249c40d44ff8dda 0x13fe37684ff085a 0x277c2b4c20d07c1 0x26ac32483f3024e) (w 0x164e25984b708ee 0xd14093856906a1 0x129c256864908ea 0x15a65cc86eb13c6)) (q (w 0x10ac2b483f31431 0x15a637585fd0b26 0x78c1f081211709 0x279c3b9827d0d9e) (w 0x1a340cb81b10a2e 0x2e122c9c3f302c2 0xf842b1812109a2 0x12b418a820d073a))))) (q (q (q (q (w 0xda44d583f30b26 0x13fc2b4842d096e 0x1bc40b086e70d1a 0x1a9c37b8245069e) (w 0xdfc2f844ff8ce2 0x206c2348b8b12aa 0x1bac37683b70bfa 0x10e623b84388ad3)) (q (w 0x2b3c08f89130c92 0xd3c2b483cb0bfa 0x26f42da45938d1a 0x8341a888a9134a) (w 0x129c2568475062a 0x1f0428b81b1032e 0x4840aa850b0ee6 0x1b9c37583dd07b6))) (q (q (w 0x24e61a786f102c2 0x1bac49c83f3134d 0x110c22085249273 0x142c3b987c10b06) (w 0x48446d8a188883 0x107421a844102aa 0x17f4567811f1272 0x50c2b483cb0b26)) (q (w 0x1bc40b084ff0dde 0x19c41228493069e 0x1a3432386eb0dd2 0x91637b86a70dce) (w 0x12b21a7cba5134d 0xd360d283f3069a 0x1b9c12280e50c3d 0xdd447742458d4e)))) (q (q (q (w 0xe941ba85fc8883 0x13fc2a08b6289ff 0x13fe34686eb0462 0x1a342fe837516c5) (w 0x1a34062861e8ad3 0x23be0ba89f28b27 0x121459e86f31172 0x1b9412283730dea)) (q (w 0x1b3a45cc6f70b26 0x87c027805b126e 0x10745c8840d0f4a 0x22d425b85fd08de) (w 0x1bbc0a184850de6 0x1bd434686eb1172 0x1b941b986710d4e 0x1dcc37b82450b26))) (q (q (w 0x103630f85170b42 0x17f42ec80ef16cd 0x176637581b10332 0xab41d480f10bf9) (w 0x5840af86f10b6a 0x1b941b9840d0bb2 0x1a9c37a86710b26 0x1b92206c6f7048a)) (q (w 0x87c2b445938b26 0x1b3c139805b04ba 0x21e444684ff074a 0x19c430f83730dd6) (w 0x107458e836489ff 0x1bbc0a18373096e 0x16842c9867109fe 0x1bdc122868d0ffa)))))) (q (q (q (q (q (w 0x2e6440044ff881a 0x1bac2178431111a 0x111410185248ad3 0x2e44378881b0886) (w 0x17f423a841d0ad2 0x1ba45b788b5096e 0x160c24986a70c8e 0x164c338824506e6)) (q (w 0x91620684ff0dee 0xe9a206c2211099 0x3cc5b644ff911a 0x164e0ce8ac48ad3) (w 0x1a9c1228b530c3d 0x176602b8156848b 0x191e244848d0e8d 0xf82338c7790741))) (q (q (w 0xa1429546e983ae 0x1de611f81d48dd7 0x11fc2d9827d0b7d 0xba410c835088ff) (w 0x114a10cc4a9094e 0x200614f83fb02d2 0x254426c05b01ad 0x24de0068b089173)) (q (w 0x24e623b81a70951 0x2d2a4d3c4690be1 0x6a405d49ab8856 0x22c05d403d807a) (w 0x26942ce81d48353 0x279e3928a8c937b 0x2aba482c1611209 0x2a2a2afc9050abe)))) (q (q (q (w 0x94415849ef82c2 0x27e61b480d293e7 0x2abc50cc7c30f29 0x1c2406286a0951b) (w 0x2b3e06285ac958b 0x1c2256ec5ff0be9 0x31430c4b09818a 0x3142db4b1d8d52)) (q (w 0x2cf60af85a49673 0x2d2e34986390985 0x268a595cb2b0d21 0x6ac0ab4b5386fe) (w 0x2c7658e86868357 0x2a525afc3ed0959 0xe404e805f0256 0x2d860bc8598952b))) (q (q (w 0x2d8e32680c50c75 0x1c1a5b3c9a50199 0x20ec39e4b6d818a 0x2dbe1f884529077) (w 0x2d2a5c2c4850dbd 0x2e7437a4b8b818a 0x2642aa46f58c8e 0xedc09581089723)) (q (w 0x109410a838e9733 0x1cca5ceca9f171e 0x1bb640d86ed091a 0x18c45d1c4870c51) (w 0x2e9e1bf84b6974b 0x34004800f0b0d 0x2eae01f80689753 0x1a1a5d6c48f0e6d))))) (q (q (q (q (w 0x46421c4baf818a 0x2ec6217894c8873 0x18ba5d9c4e30fcd 0x2c7c34c4bb59622) (w 0x2ede062861c963f 0x2d5a57fcaff0c59 0x1e9436d4bb98b32 0x50c39c4bbb8d16)) (q (w 0x16c30b47398d36 0x296434d4bbd8d16 0x2efe245872e94b3 0x17d42ffc5ff0bdd) (w 0x50420e85109783 0x2f0e24486e08a23 0x1a7a58fcb1f0e01 0x2c243194bc596da))) (q (q (w 0x174a5e4c6a1178f 0x17225e5c0e501be 0x17225e6c0e501d2 0x8644aa4bcf818a) (w 0x137c5dc4bd188d2 0x243264bb9801e 0x17aa5e9c00f001a 0x1a6a5eac489012a)) (q (w 0x1c845d44bd7818a 0x175c19586e09753 0x2f6e13e860897b3 0x1c0a5eecb390b59) (w 0x2f8634d8bdf818a 0x1a7a5e9c6fd17a5 0x3143684be38656 0x2aa5f3c68b17cb)))) (q (q (q (w 0x1aa2055c4ef09c2 0x67c1cd4baf975e 0x2f8e5f185d08737 0x2fa62f6831f0ded) (w 0x1d92324c4890c91 0xe741cf8bd904fa 0x2f0c3674765872a 0x1b9424786fe8d9f)) (q (w 0x1bde5d686f69787 0x1b925d6c31f0bc5 0x1cfa372c7070912 0x12243a14bd98286) (w 0x180c2c64beb8de2 0x2fb61188a128b1b 0xd425f7c5990fed 0x2c2c27d89d107fa))) (q (q (w 0x2b9608c8ae487fb 0xf8a5f8c0d315b9 0x14c5ee4bf3860e 0x23fc1884bf581ae) (w 0x1a5c243869e97ef 0x2fee243873697f3 0x183a5fec0d30c1d 0xd525ffc08901aa)) (q (w 0x2940844c01839e 0x121c3994c038146 0x122c3a34c05890a 0x302613e8744980f) (w 0x302e2e084850b85 0x303636f827f0b81 0x1a2c607cbb70da1 0x280e02d8a029823))))))) (q (q (q (q (q (q (w 0x2fde0f68a5b17ed 0x1f325eccbd90d41 0x1ebc4a589911682 0x296c50488ff0f0a) (w 0x1e1656b83cb03da 0x1cd23d7c3cb17ed 0x19c239acc05180e 0xf141ed467184fa)) (q (w 0x2e165c286e09683 0x1b7a5fbc48b0e61 0x2632602c6d90916 0x301e0f6894b05ca) (w 0x1bfa609c1ed0621 0x245744c15818a 0x2f945de4ae9801a 0xd525f2c0d700b6))) (q (q (w 0x305e1868313041a 0x2c8a498c4691261 0x163a60cc2c91026 0x93c4074c1b937e) (w 0x30760f687cd08a2 0x229e0168305114d 0x4b260fc0c50bb5 0x10c45d34c21805e)) (q (w 0x16ae0b185aa974f 0x308e093813707b9 0x1c72612c48d0c3d 0x123c3774c27890e) (w 0x123c2fe46ef8e5e 0x121c39e45fd8c0a 0x2c3e58785c09853 0x1ea021c13d0085)))) (q (q (q (w 0x7344b0407b878a 0x7460e889ca92c3 0x27024e5c3810969 0xefc29249c1839a) (w 0x2da60e58b688a4b 0x2d421f4c3c107d1 0x3845984b5181da 0x10ce08d84329663)) (q (w 0xda055c0db0155 0x7344e9403781fe 0x11be23789ca93a7 0x2dda4e0c2131381) (w 0x59c21949cb95a6 0x2dde13f825c8867 0x24da26ac1cb09a9 0x167423d4c2b829e))) (q (q (w 0x11d41a8447b896a 0x12242e14c2d895a 0x192456f45b58b6a 0xe9c1a1892a8b87) (w 0x3c0818a968687 0xea2324c009001a 0xc74348492b86e6 0x14d4111468d8d1a)) (q (w 0x25ce0eb89728447 0x293c3d781330f09 0x220c3f047859412 0x7523d7c2a3154e) (w 0x228452945538aa6 0x1ebc1d447e18622 0x1e9c31547af811e 0x1a36346869e8f4f))))) (q (q (q (q (w 0x30be04980910991 0x30c638784870e2d 0x305a20bc105082d 0x5d4051846305d6) (w 0x1fc260bc2cd11c6 0x2f3430c47f18146 0x27bc0ad4c339796 0x39431949ef82aa)) (q (w 0x3945d14c358d72 0x1f8c14c826a9747 0x8cc1b38365060e 0x6645984c3780ba) (w 0x121c2f185bb0c52 0x126c27380d69873 0x126e0b0827d00b6 0x1efa508c1e11421))) (q (q (w 0x2a2c33847bf8142 0x3143548c370d4a 0xf9c19585ab0b5e 0x1abc34385d30c32) (w 0x1d821f3c08f0d5a 0x126c36c4671890e 0x121c38e8629186e 0x29c1f386711872)) (q (w 0x23c005800317f6 0xf9c050875a87cf 0x126e28e879487cf 0x19fa1fbc3f7088d) (w 0x125c24d467f80ba 0x5841d083f70ac6 0x12642c284468937 0x1aba24ac161092a)))) (q (q (q (w 0xdfc3024585890e 0x8cc50186d89873 0x280e61c8365043e 0x284436c827d0929) (w 0x9141868311057e 0x18a45018315063a 0x19c42c284870e3a 0xc760018bfb07ce)) (q (w 0xc7618e8ba30b09 0x1cd21f3c03f16cd 0x1d8461c8363059e 0x1b6661c83628ce3) (w 0x2fec24386710ac9 0x20c1f3431d863a 0x19c61bf860887cf 0xc74398c4870e61))) (q (q (w 0x1d8616486d8863b 0x280e0d88497088d 0x2d9e2fb80e50bdd 0x2e8e35280e50c39) (w 0x30ee31f80e50aa9 0x2c6a61ec31d0ecd 0x20ec318827d00b6 0x87c11982370dc2)) (q (w 0x1d6c39a8c3d10da 0x1adc3a1868302c2 0x20c60b4683863a 0x5d416680810c1a) (w 0x163c3ad87350146 0xc7618e83950d06 0x2b52341c3290efd 0x2b5616a81cb05c2)))))) (q (q (q (q (q (w 0x2f22515c0491455 0x2b5443e4c17896a 0x2b560af87a490fb 0x2fe461ec0c51749) (w 0x179456a85a2987f 0x23d610f88f495ab 0x30fc620c4870dfd 0x310e13f85ac987f)) (q (w 0x2fec3cf84870ec1 0x9a23b0cc3f0e6a 0x19dc2b14bfb904a 0x30fe11982688cef) (w 0x752622c8490d71 0x3943564c4785c2 0x1d843b34c498c4e 0x2d0e14f8b428ecf))) (q (q (w 0x2232591c0a31645 0x27ec4594c4b844e 0x3842e24c4d8462 0x314606980f4989f) (w 0x1c52382d51109 0xf8409d819498a7 0x183a22eca4f08ba 0x315e1b98c5586ea)) (q (w 0x241a62cc04704dd 0xb342324c5b88d6 0xb0c4344c5d82ea 0x270415942c390d6) (w 0x317e0b3806a90d3 0x31861e283c70899 0x1f563ca81610fa9 0x293a47fcb4111fd)))) (q (q (q (w 0x7b43ef8a390212 0x28e623983e08fbf 0x318e1f78b4183ce 0x752632c46f0fb1) (w 0x319e19b83350e52 0x9aa634c72d0a81 0x9343314c6b86ba 0x2bbc44d4c6d8f9a)) (q (w 0x31be4db860e95df 0x31c62df80e70bcd 0x21c220bc10f082d 0x8f2639c3750c06) (w 0x7a41854c75800a 0x105e08484168617 0x270a529ca530e99 0x31ac1844c7787da))) (q (q (w 0x31e6630883c98d7 0x1f2a63dc253071d 0x252c4834c7d9106 0xcdc59a82e305de) (w 0x3206438836298ff 0x752641c20b0611 0xdcc63447218e42 0x3216438895e98d3)) (q (w 0x2dc05e817b0115 0xa40128310990f 0x322e07085a49913 0x1bf4646c0c50c4d) (w 0x2e8e5d186d2991f 0x324638880e50d61 0x16ca649c0e50d51 0x325636986a501d6))))) (q (q (q (q (w 0x18aa649cc930c41 0x3742e34c919922 0x290e52186a8992f 0x247a568c3c315a1) (w 0x324c37c4c9988da 0x154e40985529937 0x226a2c2c5850d6d 0xf4c22f489b966a)) (q (w 0x264c3154c9d894a 0x1b4413e87029327 0x2f1c1c485fe993f 0x1cbe614872e9943) (w 0x30a615480f30755 0x1c1a0f4c1e90f39 0x2d9c300479d9882 0x318c63089a496cf))) (q (q (w 0x264e06289929883 0x9cc1cf85570a9e 0xda42a98c41056e 0x1e6461e838b071a) (w 0x2f1c65085ff176e 0xaac6208c3c9947 0x2f1c3cc8c49134a 0x328c6508a810bfe)) (q (w 0x329623988ba9947 0x121c37f8c4103ce 0x328c37e8707134a 0x1c82620c5ff178e) (w 0x1d9455780a1136a 0x303c4c9854f0aae 0xe2c2a982b70f32 0x30f41b48bc7071a)))) (q (q (q (w 0x79c4d785dc8aa7 0x1aac31189a501ba 0x26c44d249af8e1a 0x26be4d78c491866) (w 0x2e942c280e51861 0x2f1c2a989af0b0b 0x154e62085ff1942 0x208c50181610005)) (q (w 0x2abc2b1855d0a3a 0x1be43818c9304fa 0x154c36887070d52 0x154e1b48ca11882) (w 0x2da398c7310e85 0x236a4d7c0830136 0xf1c4d281e708e6 0x26c65e388ed076a))) (q (q (w 0x2db2394cc270e51 0x26c45d28b6d8ec2 0x2e922a9c5530bfe 0x2a3400149b181ca) (w 0x26940c48a62981f 0x129459a84fb0bfe 0x154e5e3855308d2 0x31c54484c103bd)) (q (w 0x18ac243822104b6 0x264c0db86310c22 0xcd43e740c784fa 0x17fc1c4879a83bf) (w 0xadc2ad44c1978e 0x2edc0628993174a 0x30cc1ce85570a9e 0xc541b489a50ee2)))))))))) (q (q (q (q (q (w 0x2f1c2608c8d071a 0x2292260c5ff0aa6 0x1684251499395a2 0x155c00183af083a) (w 0x1e741ce899d10b2 0x1d5c4d287711486 0x130437e86f90e02 0x17fc1c4838d1326)) (q (w 0x154c18a8bc706d2 0x17fc1c487988947 0x286400144c1978e 0x175c0748199073a) (w 0x1e7635286e10dba 0x153c06280c70f01 0x2f341ce85570ffa 0x2302063c36905ee))) (q (q (w 0x1ac435982211516 0x7ec3ce8003018e 0xba418a836906aa 0x1ca418088fe818f) (w 0x31c3b883c31026 0xe341c484a30aa6 0x31e2608bc70bfe 0xba41aa8ab71879)) (q (w 0xf1c476872886ab 0x154c06383550ee2 0x2f1c2ff838d0712 0x176c0cc8c0e818f) (w 0x1be438187711486 0x1bf436887070d52 0x17fc1c4838d018e 0x154c5e383690946)))) (q (q (q (w 0xcdc1748a54818f 0x2f1c06384690aa6 0x128e3eb89a486ab 0x31c19d8bc706aa) (w 0x325c2f740c78aa6 0x5a454743558bee 0xce41d544c182ce 0xb8c17489008aa7)) (q (w 0x1ca653e81568dfb 0x1db2063c0c71695 0x18c23c0c05502ca 0x18aa3cec71701ca) (w 0x137c5f745438a86 0x230612a89269027 0x19e24c9cc8b0bdd 0x19e606389010dfa))) (q (q (w 0x1bf64db8ae71321 0x19e250cc3890c15 0x1f6c5004a4390e2 0x282c6308c4a8fb7) (w 0x227a500c3370536 0x4d45dc4a558786 0x54425284ad08da 0x2cd45b48a7707f2)) (q (w 0x10a45cd845095a3 0x2e6e06d85ae96d3 0x29543e7888d15a1 0xe141b985f10786) (w 0x1f3a52ac4690702 0xcdc59a84a507f2 0xe9252ac46914aa 0x11244a24ad190e2))))) (q (q (q (w 0x14942234bb78542 0x2f1e02980d69773 0xa4c02e89b30fbd 0x1f7a5e6c86f0f9a) (w 0x25cc12f4bef9912 0x303e17187e092e7 0x247c5af817d15d5 0x309e1b9895a95d7)) (q (w 0x1c941d383ab0f9e 0x1bf61ba86fc9863 0x11d43a44c3d8e4a 0x1a0e19286829883) (w 0x312619283290a55 0x136629584d90099 0x322e11081431635 0xc323e1c7c30741))) (q (q (w 0x62e1ee89190316 0x56412f81210dd1 0x6c428b87730ffa 0x1a042e08b0f01ce) (w 0x25340ae816704e6 0x62c08f84291572 0x279c3e485e90dbe 0x1ad40cb817d034a)) (q (w 0x277457589c9138e 0xfb439284ad123e 0x62e033816a82fb 0x23740a8826d0752) (w 0x25343c6866918ee 0xd04150811f1072 0x5f419b888d13da 0xbec3ed0e4a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648864107700828045351),(1,46),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1188999232510689289),(11,11143157534889330729002),(12,1094504467595583690),(17,1121515067826962569),(21,116009685147786),(27,370243832365260899336543630073174924861454),(30,75263602025642968384438417),(33,128103306305670),(40,673463562802440916150167601159),(54,8597119583838906024081),(61,133606300934359),(63,16443400371),(85,1072082975572320985181528924174),(99,1094496220117393614),(101,99516541018265),(128,194621209362531),(129,91819019944070),(130,94018043199622),(131,98416089710726),(132,124804368777350),(133,26911473698),(134,92918531571846),(135,95117554827398),(136,99515601338502),(143,16242262243),(145,161635054706694),(148,133606165790750),(150,126455112851590),(156,109413823348873),(157,131957033476281),(159,70124486732194071539032209),(163,11544125578),(164,15704883371),(165,15704875151),(169,76171182126831493394571434),(183,16107577488),(184,121510732996672),(187,133052988022930),(190,76171514204273961841991794),(197,797231703320174735),(199,133605831139541),(212,4381525416582647045594305558364296),(213,1360119526280519694),(225,9335147001365508227272),(227,14794739153262386675778),(232,8892389116998885998797),(238,12027736546106405347334),(239,9335079445721964552407),(244,8412683683695116361863),(245,8892398125847945208020),(252,1035947225669755014),(268,75264635291046463315312792),(273,1837518131225526347),(274,1486246157188956235),(285,599233709292125307270466224332),(290,1753174),(301,12322906976431257542726),(307,66499000721098271890784399),(338,1085492868750647441),(350,1139544311555875029),(353,68917073721254765286047891),(365,10738704477),(374,8412728728484731658385),(378,1085496717980950733),(389,7969961829224621981831),(391,1044962121573015718),(398,1117024664419352673),(400,1117015867252736089),(417,8892357587952867737753),(418,1121521666105114777),(422,136904701452441),(423,76473450484245344258597009),(426,10470228001),(428,127558852591785),(451,9187505493131415257245),(455,1139540463399346376),(459,127008023134343),(460,139104530219189),(461,139104932790453),(473,118211795427475),(475,15705358563),(476,16242229475),(477,1013423729370775712),(478,1026942225236975816),(499,626466574553785705812974510217),(500,4021867640762111950914),(501,1621361843598311496),(507,34155991763778153507848224),(510,5132066197314019215469570044534936),(511,1080992019110232232),(512,9187564043226314367183),(513,1117024664621220008),(518,109411771653779054783848495),(523,9298240006262598221958),(528,2974049),(529,1085494517279621265),(537,1121528812594897041),(539,111526358554691710335696904),(540,1139547611030438069),(541,76171219020335037466517712),(542,1135039063399170220),(544,1013430326641533073),(549,1139547611097038878),(557,8597218685024632193230),(558,40380168722265586348964992461672071318),(567,139104530211029),(569,118761685827751),(573,9335137994166320562357),(574,1117027414004564148),(575,1080977169931051089),(576,1135041812513849524),(577,9298276039463032750258),(584,1751966233396035670),(586,36574175408367542557073440),(589,299615645240530850851462701088),(593,139103053611165),(605,1751936541212688390),(606,936862532081139847),(607,1769950939722170374),(608,1085466478122246202),(609,6711361570),(610,26039058466),(611,1823994135250616326),(612,1842008533760098310),(613,27448344610),(614,34155991687204313848217632),(615,3514655),(616,3547439),(618,1008923428546789520),(619,3318029),(620,450406147326279746),(622,3481873),(623,124806650757288),(624,3547409),(625,3186967),(626,3449113),(627,3383583),(630,540486934691332120),(631,3547423),(632,26374602786),(633,26643038242),(634,123154966519841),(635,2434171433598455653919885563068482),(636,27112800290),(637,1139547611231617208),(638,3186983),(639,9187505493132220924064),(641,3350823),(642,2629935),(644,3481903),(646,34155991687194967395319822),(648,71635164107590728847581198),(650,80273610948675),(654,3547457),(655,3219811),(656,1139539913509396685),(657,1765477032278147158),(658,540489686490611746),(659,1837534626316075094),(660,14942313105852063088706),(661,15052993570294320398402),(662,139102919065757),(663,3318087),(664,139104597450987),(665,3187019),(667,76473745663674071132086487),(669,3481935),(670,3514703),(672,8412728729038447321295),(673,1053962164874338334),(674,623996742166823858302160109778),(675,3383639),(676,3449175),(679,3383643),(680,3416411),(681,1013428127618302105),(682,80273610948638),(684,1589832797848731696),(685,1085494518219423945),(687,279807093454708262015361998880),(688,127008761307271),(690,1035908187906162790),(691,1139536064748863688),(692,1026944424863801489),(694,1026944424796749981),(695,297137347494842347175700660290),(697,34156139382775536758947882),(698,32644945066125572801159182),(704,1089951383434608754),(706,136354878717985),(707,1080944184179867760),(710,98967590600860),(711,1116972981198831736),(712,9335151509361906786461),(713,7969808679346547925128),(714,8486488679886492393677),(715,3449209),(716,1026919683100868776),(717,109416679050661412314103857),(718,139104395952333),(719,3416427),(720,3383659),(724,120960977576075),(725,34155991763778151293124625),(730,136353804320784),(732,8265069165717538734161),(737,1117010367413059752),(742,684627416971264024),(748,11142189231282564972561),(760,9003105606939157643476),(761,133605428519059),(766,15436791964),(767,14631010363),(777,120960977608909),(778,1139543210903052318),(794,129207382007947),(795,127558852665479),(797,80273610948666),(799,80273610948672),(800,139104597287117),(802,927821796849270862),(803,16644980823),(804,571997215260455925765106925736),(806,981864992377716826),(808,1008886590141939808),(809,7822338331537795268742),(811,139104530170069),(813,133605831188693),(815,133605831123122),(817,70730683825120790760251596),(819,138548264124550),(820,9298244509318241714379),(824,1139542661952921712),(825,1040450275608486041),(826,1121523315976560841),(827,1589867979603378208),(828,69521389070625237620080840),(829,9187564043225576104141),(830,1058460275534569670),(831,1058460275534078091),(833,30226724559578181727961113),(834,1103507267864068296),(838,1117015867252219962),(871,136353804828750),(875,927840490828922958),(876,1139537164260491366),(882,136354073329754),(885,1010189298781407367250458460177),(886,16242229462),(887,128658297241706),(890,16644980950),(891,16913318102),(894,73148535509391543813988509),(912,1080980472493310064),(916,11142761241211866308650),(919,136355147202666),(920,136355549855856),(922,16644980966),(924,1080992560945946667),(934,1094495120471548102),(935,200118431989836),(936,7583703057),(937,9664602161),(938,12322934001327489499206),(939,125359158403281),(940,113813011112078),(941,16644882646),(942,2629919),(943,126458467762207),(944,16644882553),(945,1103511116020621519),(946,871584749913088801011032358944),(947,16644882650),(948,94017909022854),(949,75264044968212307621019794),(950,19647110820264355939139598),(951,1094503917638443206),(952,1026940026482163865),(953,3383599),(954,12986944725439260139551),(955,2892063),(956,125358554284109),(957,8855473062466563088465),(958,1080943081916342302),(959,3689727158896883679266),(960,279798327561762279809043578897),(961,16107913328),(962,74962330121229603585056975),(963,972895730972352647),(964,1026940026280878283),(965,8412692695292820635790),(966,623997044324487282064988283088),(967,1026937277300465809),(968,8412670174545636294795),(969,120960977592459),(970,11806425149669892284448),(971,2482463),(972,123151745507387),(973,123159932829755),(974,1117015860943790113),(975,15436791929),(976,1089990971155439762),(977,990909026748571801),(978,11142315338119512449038),(979,1360215733547810830),(980,8412728725739174199456),(981,1013423728900579470),(982,118211527385238),(983,68917073743777158516580375),(984,123709890977856),(985,121502478057536),(986,1139543212648366288),(987,8523422700980246069390),(988,1026944424864342176),(989,1121523864993988761),(990,1139547611231568050),(991,689133765377704022),(992,3514721),(993,1445708812606111776),(994,1085491219751575712),(995,2744623),(996,1085491220020134095),(997,9335079445721628926112),(998,1040449725382910154),(999,1139536065151606984),(1000,120960977592525),(1001,139102919450829),(1002,34154552733070276633559054),(1003,2072805),(1004,1026944424327389391),(1005,76473745663681218024734920),(1006,16913465558),(1007,8523368657784717525126),(1008,571997215223571449766892273814),(1009,1139536064883155144),(1010,136354475982944),(1011,14315123807345938333762),(1012,16644751418),(1013,16644751390),(1014,16309330098),(1015,1589797059895279630),(1016,120411020517523),(1017,16644980800),(1018,16242098240),(1019,1139547611231699122),(1020,1094504467595583658),(1021,139103322202322),(1022,3383631),(1023,2892111),(1024,1121528812259319953),(1025,1135044010933280880),(1026,1040449725382910094),(1027,1139547611231748312),(1028,2744607),(1029,111610095067270),(1030,936862535235272838),(1031,8634058125577939419334),(1032,990912328639307915),(1033,76473745663674068514472104),(1034,14508844000472858901004302),(1035,8855450584058294812829),(1036,132505111175335),(1037,16242098279),(1038,16711983288),(1039,132505715417264),(1040,72543814295617704243101838),(1041,3481969),(1042,1085492868750647503),(1043,990878239953158289),(1044,1040445877024571527),(1045,11806208971939372072977),(1046,19647110820272602746191886),(1047,34156139369243293977493518),(1048,1026942225773822109),(1049,101716705247376),(1050,9298244509318241452204),(1051,450396248902615046),(1052,8892375604000980631728),(1053,136355146301483),(1054,623997044324487280414646984908),(1055,1058466322848465038),(1056,129207784038539),(1057,1139532216458133582),(1058,1139544862318485724),(1059,9335079442422691348680),(1060,139102919475357),(1061,139102986346675),(1062,10551893420373096783894),(1063,1094495670428672202),(1064,139102986608851),(1065,1103514963975757970),(1066,1085481323139809415),(1067,16980344941),(1068,1085497268072218825),(1069,129207314825423),(1070,139104932823253),(1071,123709890977822),(1072,131951059542065),(1073,1080943079768596527),(1074,136905573990505),(1075,1040445877025054862),(1076,623997044361407779714067169424),(1077,1013428127551529110),(1078,133605361377482),(1079,1040449725315760270),(1080,1026944424931451080),(1081,1026942225639629000),(1082,8412710711340798976150),(1083,1085485721589465289),(1084,129207717552333),(1085,118211594494102),(1086,599232500292500697545736077446),(1087,14698561741),(1088,139103523512529),(1089,1026944424662982860),(1090,968389382498336903),(1091,564568668109027016408521334934),(1092,120411087610066),(1093,8929233021562488823895),(1094,1121521666642092236),(1095,1026940026280837319),(1096,58828167438379),(1097,1121530462130725015),(1098,5111783787408652626005325860470984),(1099,133605428519127),(1100,136903694032953),(1101,9187577558973267247304),(1102,1085491219147604166),(1103,1085492869623087313),(1104,123709555318944),(1105,76473745668182069678473425),(1106,9335137998015148269772),(1107,119310837670039),(1108,12987016787981636993041),(1109,9187573055923731357912),(1110,139103993290957),(1111,9298244509318241714380),(1112,133605831172309),(1113,1058466322915647686),(1114,139104597319899),(1115,136905573990569),(1116,86441406191725022686732313),(1117,127007620407462),(1118,8671005660219488985293),(1119,9187573055923462799573),(1120,1139547611231658189),(1121,1121528813870252208),(1122,1026944424662892697),(1123,8892375597952793968813),(1124,1121531012893655225),(1125,564565645462391544464620978314),(1126,1040449725517127830),(1127,936862535235461264),(1128,139104932823221),(1129,1139539913509298381),(1130,8966158070098450620623),(1131,29319698112943136233275424),(1132,9298240006267967611082),(1133,127008761258150),(1134,132506655146153),(1135,126455716831366),(1136,76473745654662473629475025),(1137,133605160050835),(1138,120956816359457),(1139,8966090515553747280019),(1140,9187577559523492823249),(1141,1121529913046376658),(1142,73450951463264434129682638),(1143,133605831172243),(1144,1040450275608019079),(1145,118761685926023),(1146,113812741693515),(1147,114363102478471),(1148,9335137988668561154249),(1149,1085491219147604103),(1150,24495554594),(1151,9150666051479267909830),(1152,8486475169637500305608),(1153,1067478470241165512),(1154,111225344855148633803726895),(1155,616567892894588977933727752392),(1156,1121520017039089872),(1157,15906595021),(1158,136905574113449),(1159,1121523315976634537),(1160,1099011915513651385),(1161,136904701657257),(1162,136905506963637),(1163,73450914556265487358607560),(1164,8560329705974331457736),(1165,8966104026902922125513),(1166,9335174022963675136160),(1167,1121530463808970968),(1168,936862535235461255),(1169,123708816728209),(1170,1139544312226996437),(1171,139104933011692),(1172,1139547611231781084),(1173,1139534415481405600),(1174,76473745654662473696542925),(1175,1121529913046425813),(1176,76473745663680668939780263),(1177,75263897389754469116870841),(1178,684613670324084766),(1179,1026919682631098536),(1180,1139547609419391129),(1181,139104530170037),(1182,75264118786712700272099528),(1183,29319845686895725909377038),(1184,8892357587952868188320),(1185,1121530461929537689),(1186,8707921672962785788108),(1187,1139544312227045589),(1188,2974031),(1189,1040450275608510671),(1190,1121528814205984976),(1191,127000640020519),(1192,139102986543307),(1193,136905506881717),(1194,139104933011676),(1195,1121528812326559913),(1196,9187573047126564462797),(1197,1089990971021205705),(1198,9187573055923462873301),(1199,133605428519125),(1200,9298244509318174744777),(1201,72846340947973834312122568),(1202,579425459663930110651060027592),(1203,130306893635789),(1204,9187505493132019638479),(1205,972895730904776839),(1206,76473745632148873740386504),(1207,1121523315238314134),(1208,76171292834334579537576138),(1209,100953275899579284265820174),(1210,75264192600716640591208646),(1211,136903694917813),(1212,76473450479738995181469900),(1213,10551893412126692392977),(1214,1094503917571096746),(1215,129207382008015),(1216,14765744203),(1217,120960977658069),(1218,75264192600716640591208649),(1219,8412683685340961161351),(1220,118211594018951),(1221,16980541533),(1222,8929206035155875692742),(1223,1445681871819456526),(1224,8929264583050610270409),(1225,85771571175457),(1226,1062978719844114637),(1227,16980475997),(1228,1085494518957547718),(1229,1121523866068074712),(1230,1085494518957662409),(1231,1085496717980852429),(1232,15089733922307694649350),(1233,139104396075228),(1234,1139536064882999453),(1235,76473745663672971553325268),(1236,14942272563556993196038),(1237,1139539912234213546),(1238,1121523315976626377),(1239,65289927079803932852248712),(1240,1117019157935169569),(1241,1121521666105204940),(1242,1040450275608436886),(1243,1026944424931295389),(1244,8966203116541158547657),(1245,132506990485703),(1246,9335137994165783691421),(1247,127008090284167),(1248,1135044011537080521),(1249,8560329705974532849870),(1250,76171514204269013838307544),(1251,623997044361412295409798979800),(1252,9298280542513911234761),(1253,1085489020795486384),(1254,8412728726288929980573),(1255,139103993299117),(1256,133605831155925),(1257,1085491218744606873),(1258,1094503917571219669),(1259,139103993299149),(1260,1121528813870399704),(1261,139102986543277),(1262,136905372663977),(1263,136904701575337),(1264,9335174030111171870889),(1265,139104932921525),(1266,13577943169909817737264),(1267,1089970077414260850),(1268,981904030141407378),(1269,14765236257),(1270,75264524660127665212891353),(1271,11142761224169368928294),(1272,76473745663678469782593736),(1273,8265136755452319170704),(1274,9298244509318174679241),(1275,130306826453197),(1276,10537304157),(1277,1026941125591122120),(1278,136905573990553),(1279,1139544861445939400),(1280,75264524637605818181296335),(1281,911220587444230069240163860512),(1282,9187573052624927908041),(1283,1013430876330262673),(1284,1044962122311327951),(1285,8486479672687237652682),(1286,1058466323519676623),(1287,139102986313901),(1288,76472970792329436978602183),(1289,129207784521866),(1290,9335174029561080512725),(1291,139104932765853),(1292,1139543761733001330),(1293,1103507267192979656),(1294,601709892008019875145216278732),(1295,8523422699330979070151),(1296,139104932954293),(1297,76473081513328474905501895),(1298,1026941125121343645),(1299,9335174022963339559112),(1300,9187568539678377894089),(1301,114363102224523),(1302,1058470171206344843),(1303,1040445877025063113),(1304,968388282986668167),(1305,8892357587952868196564),(1306,9335079442423026983112),(1307,68916852369334729495330955),(1308,1044962121640239302),(1309,1139533865859899488),(1310,8265082710607321956496),(1311,98416425255046),(1312,1094498968963571890),(1313,569521335145023207765188395208),(1314,65288783381671362860073107),(1315,968391031765778567),(1316,1040455773166289031),(1317,1040450824424702118),(1318,1026941125993840790),(1319,1040455773166624934),(1320,1026941125456904334),(1321,601708682971479263127449272524),(1322,9335174031211086225629),(1323,9187568547372878684306),(1324,1080943079298834479),(1325,125908511481958),(1326,8412692696942356586638),(1327,1630414672719790122),(1328,1044962121573064870),(1329,128107534688406),(1330,139104395944141),(1331,995413729444282515),(1332,1089991520709853330),(1333,8117522254519789093010),(1334,1121528813870399654),(1335,8412728726288862544029),(1336,8412728726289198473376),(1337,1040450824827379878),(1338,76473081513331774044364999),(1339,1121528814205796553),(1340,129207784546474),(1341,79170139185167),(1342,113259361722383),(1343,13577312602188029493265),(1344,15033565217),(1345,1085496717980573866),(1346,8265078190510522507295),(1347,131956832125040),(1348,12322934001327489499150),(1349,113253993013263),(1350,279803768724178326555694850080),(1351,98967590600762),(1352,98967590600734),(1353,98967590600768),(1354,1040445323644903559),(1355,8523413693231168536710),(1356,1094503917571063974),(1357,1094503917638443174),(1358,995415378779332754),(1359,1139543212648366256),(1360,73450730012249808406995078),(1361,8744783635362990448843),(1362,1139547609419653289),(1363,1026944424327389329),(1364,1139544861982810317),(1365,117660160565278),(1366,932325396946477086),(1367,12987016787981905813536),(1368,123709890822174),(1369,1094498969366208720),(1370,1085466478122246174),(1371,1094503917571219657),(1372,1121528814205984944),(1373,129208119345182),(1374,15771574302),(1375,65894353330339971014918343),(1376,8634058125027780444298),(1377,1121522216330772632),(1378,16913219615),(1379,75263159357832243644145800),(1380,1008925627905581208),(1381,1121528814205788361),(1382,1058471271456170126),(1383,79170944360464),(1384,8412728727938734358728),(1385,16175112368),(1386,6125867102185684126416274194628622),(1387,9150666051479267508390),(1388,9335147001365508194443),(1389,129758144512172),(1390,14631010335),(1391,1116991675178483832),(1392,13355924648408021327914),(1393,139104395952301),(1394,1139547061408899245),(1395,8412728729038313152669),(1396,1026919682631073959),(1397,76171514204273961841918163),(1398,8929151952371149840465),(1399,5111783787408652626005326196048072),(1400,1099011914909573335),(1401,1094495120471548039),(1402,1914091971019407408),(1403,1044962121572728967),(1404,136903225057464),(1405,9187491977930661314694),(1406,118207633670168),(1407,1080943078694838302),(1408,127001244287006),(1409,136904432885932),(1410,1013431426891317272),(1411,10551929462364255281166),(1412,138553095315487),(1413,1139547611231748280),(1414,9335174030111037399213),(1416,1089990964241981471),(1417,1008905284121591904),(1418,117657945194519),(1419,139103322218696),(1420,1035926881885814886),(1421,24181431311148993462222862),(1422,1785920),(1423,15705260138),(1424,1085495067438088337),(1425,1094500068475199635),(1426,13023757126250176700438),(1427,7969961829223145488518),(1428,1621361843598065703),(1429,123159932829727),(1430,8265069139324829949967),(1431,23878056036510077672480790),(1432,2398328957001978265617),(1433,75264155693717694021492940),(1434,16711983320),(1435,131951059410991),(1436,981863887563644944),(1437,91277662967081893609422882),(1438,702640711069474863),(1439,1040445877024596103),(1440,1044962121640239305),(1441,1085487920612253835),(1442,1121530463808970936),(1443,1121530462734844057),(1444,127008760971369),(1445,58),(1446,1085496716705767594),(1447,8412728726285708402833),(1448,1026944420635943057),(1449,1139543212648259741),(1450,13577312602188029632529),(1451,8966135553199758000274),(1452,75264598474125008059506897),(1453,8412728726289198088337),(1454,8412728726838752960665),(1455,1121528813870317752),(1456,1103507265045233832),(1457,981864992377716767),(1458,8412728728488490205391),(1459,15033663521),(1460,1085496716772851885),(1461,9187564041576979857568),(1462,1117019166055292959),(1463,1085494517749383337),(1464,1139547611231772845),(1465,1121528814205984849),(1466,71032804635591001771688075),(1467,12322861933837510909966),(1468,14351864159359312584710),(1469,3689646084755191750662),(1470,75264524628598617919791264),(1471,75264044999739703767072925),(1472,9335137999114659856584),(1473,76473745672688417816322255),(1474,136355683876942),(1475,1085497268072161446),(1476,1360184397399375886),(1477,745503),(1478,122406174417886809864421391),(1479,1139543212648169648),(1480,689133765377703966),(1481,30225580672271335293075471),(1482,9335079445721628868768),(1483,1292559484488859662),(1484,1053967118582825098),(1485,648553532928286745),(1486,1139543212648333488),(1487,9335174031210213474461),(1488,76473745650164369412497576),(1489,123159127375905),(1490,16644882462),(1491,1139543211574141085),(1492,1080962878159519856),(1493,7674750846159474008206),(1494,8486186877131357364311),(1495,14630256671),(1496,9335174030110903369933),(1497,10293733599277256081474),(1498,133055537627195),(1499,596758131924656327539518218446),(1500,911160140858051893006644412450),(1501,91282533384915406173888526),(1502,113253590360079),(1503,128658296430698),(1504,1786012),(1505,126458468679770),(1506,136354072559647),(1507,10551749296938616537105),(1508,2064602),(1509,83569393541151),(1510,616563963442885807079053992070),(1511,83568991100952),(1512,76473745663671871773016216),(1513,981883686357368922),(1514,1116976276310319127),(1515,131948912271391),(1516,138554168959019),(1517,1080949678986109007),(1518,119856431357968),(1519,1080983764853022751),(1520,131956025983007),(1521,1116976276981882938),(1522,86446239810629487265308694),(1523,119860592492575),(1524,1135024764042879065),(1525,136355549724784),(1526,1058470171944542346),(1527,8523368657784717566090),(1528,120960910000159),(1529,8523413693781259894935),(1530,86446239531406310368337942),(1531,131956831314032),(1532,16644882490),(1533,8892357580805170086086),(1534,16913236116),(1535,76170444157976157996908690),(1536,9150593986187239162008),(1537,124808999395466),(1538,133056343687246),(1539,74055635715979087561023695),(1540,1135039054002921551),(1541,136355683368976),(1542,8929151952371149709393),(1543,4685801187111681788436370920046742),(1544,14631419982),(1545,1040450275608486038),(1546,1035947767908229151),(1547,16376365274),(1548,133605361377430),(1549,74961924184764789455667320),(1550,596757829619378413292138127536),(1551,981868285610156056),(1552,126457193234599),(1553,127008761061545),(1554,14362239006),(1555,76473487328188397346496713),(1556,1013428676904296593),(1557,1067478468093370536),(1558,5132066197918703486205770220372120),(1559,15089733908563597926423),(1560,76473487328185648567025778),(1561,10201341985),(1562,16912228385),(1563,626466576730762744976171475083),(1564,1139537164394782822),(1565,657601420891791393),(1566,73148535495878545505493106),(1567,986402681496584331),(1568,1121531013631746162),(1569,648571678091763770),(1570,120410617389120),(1571,1026940026213728456),(1572,123314123386405014953541657),(1573,75264044999738604926918859),(1574,8670996655768946147526),(1575,1134986275296911391),(1576,990880438909304976),(1577,8929206034605582499975),(1578,138553566404827),(1579,15101305051),(1580,936862535571259531),(1581,5050921702712394336472547949453512),(1582,133605831139475),(1583,8892267487367984693384),(1584,16175112400),(1585,1085494518286573769),(1586,9335147001365910921423),(1587,8302012232500166361208),(1588,1013431426891784399),(1589,547235694022723810578241470606),(1590,70730683838633239379574991),(1591,1135032465524236488),(1592,8855121781696299016225),(1593,123709890977992),(1594,1053962173263995015),(1595,75264524642109967430238414),(1596,623997044324487271618285527244),(1597,1139536064077734088),(1598,76472970819351034407256224),(1599,616566683415326501548989210824),(1600,1026944424797159624),(1601,972895731106586825),(1602,8966144564247639269576),(1603,534854175943384603354314457224),(1604,118761685377159),(1605,264946674421302480245042307086),(1607,15369715771),(1608,128657893703713),(1610,1008919575892967457),(1612,9187573055923462799541),(1613,123159932780577),(1614,75264635376620353927921863),(1615,8855419053355559501905),(1618,8523368657784852259014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2532214c2a11761 0x11d44f3889f0862 0x10a4446891f13ba 0x1c941f6817d13c6) (w 0x1bb450c890882fb 0xe8c47046e982fa 0x1c9461886e9113e 0x1d240be86ed066e)) (q (w 0x45409e81a882fb 0x2d1c3dd83ff05ca 0x694005886b061a 0x322407a80610142) (w 0xe1444a41a9866e 0x28c1618a671452 0xa742c089090fe2 0x32240be872500ba))) (q (q (w 0x6a60be81a9066e 0x174161c0a101e9 0x6a40f68bef0622 0xa7407a41a9866e) (w 0x7b43db826f0142 0xc32374c1a90e4a 0x1f6448382e50586 0xcdc0be8725052a)) (q (w 0x1f3c57742c38dd2 0x31ac5144a678e4a 0xcdc4848a6703c2 0x2c3c14e82c2961f) (w 0x6a60be81a90dd2 0x1c943ec8a150e91 0x28a2161c17d066e 0x1c9448489cd06ea)))) (q (q (q (w 0xf9426646e9866e 0xb9425484a5032e 0x9cc3ec82c31296 0x1ad42e081650dd2) (w 0x1c9406c81a901e2 0x6a619b817d0e82 0xeac14a8c7f0fb1 0x1c9419b81a9074e)) (q (w 0xe0c30541a982fa 0x1c944b487d9074e 0xb0c48e87488587 0xa1c02642c38e4a) (w 0x135c091803300c6 0x137426284f909fa 0x14c06b881509d6 0x170404a81650d02))) (q (q (w 0x3bc07886b50bd2 0x206c16180d90c16 0x197439181a90de6 0x136317817d0e82) (w 0x2ee4031820104bd 0x13ac41184dd0a76 0x6a60b0805b1172 0x1ff4100cb0704bd)) (q (w 0x2d542c5858309de 0x6941a584ad07ca 0x170457681a90bd2 0x5f43a084930cba) (w 0x18bc02686df00b6 0xa1e078860a8353 0xb0e37980d90352 0x101c17f82b90449))))) (q (q (q (q (w 0xfac29584430632 0x97c130827b04ee 0x15c427e812303b6 0x55c26584c50a6a) (w 0x152441185090a76 0x22e459784e909d6 0x76e0b0805b012a 0x139c28b84ed0361)) (q (w 0xe141d6427782c2 0x5fc55381d50902 0x213404780b905e6 0x6941a58b4704ee) (w 0x1c940ed85e9069a 0x124c32e86c90e46 0x13436f817d0e82 0xf2c16186f30c5e))) (q (q (w 0x17a45a8860a83b7 0x18bc39281db01ba 0x170407081a883b7 0xf2c31786f303b6) (w 0xbdc26585268353 0x124c32e87230352 0x6a635a80030796 0x2be444a8c7b03a9)) (q (w 0xdcc3a441db8e4a 0x2424533820f131a 0x12b422d82e503b6 0xcdc026817d0952) (w 0x1d220edc1a90dda 0x1284107898d116a 0xcdc53381cb03b6 0x9ee0be81a90dda)))) (q (q (q (w 0x1c9413d8a191389 0x9ee0d486ed066e 0x1eb42e0808f0f01 0x1ff412f42b98552) (w 0x6c42668517079a 0x2a9c2e0805502ca 0xae449e890705ca 0x37413d890904e6)) (q (w 0x76c0cb81a50bd2 0x6a439986ed0d6a 0x1c94317804d0dbe 0x182a026c17d0e82) (w 0x220c443417d81de 0x29341b28879057e 0x3143d287050e76 0x2cc428b808f0ee6))) (q (q (w 0x3d40cc8c3d1056 0x1d1c39a87250bd2 0x18bc029869d01c2 0x1ad4605868102be) (w 0x5f60be804d0dea 0xce41d38c0f0619 0x2b9c3f041a98142 0x293415f87b90c16)) (q (w 0x2cc404780c50e0a 0x1a040d485e90332 0x1d1c39a87250d3a 0x13437a86b51816) (w 0x6a20bec17d0c5e 0x1f1c12f40f381e6 0x16c3d586de8353 0x17413741db809e)))))) (q (q (q (q (q (w 0x1ff44b980d684f7 0x7b436f42b989ce 0x1eba0edc05b03b6 0x1db430580f1187a) (w 0x18bc06e868103b6 0x5f407985e90332 0x1bd435a87250e6a 0xeaa079c04d0e8e)) (q (w 0xab414389411396 0x3cc0ae81610e82 0x1bd435a817d0d02 0x1b7a026c725009a) (w 0x3ce027805b100a 0xe74233898b0e91 0x139c2cb8557093a 0x5f6026871509d2))) (q (q (w 0x289415f824f03a9 0x3140478705149a 0x17a4195817d01ae 0x1c54392860b01da) (w 0x18bc34e80d9009a 0x1d1c21180f3035e 0xf94228862f0e6a 0x1a040b0874108a6)) (q (w 0x285c5c0417d8d6a 0x1d04392860b0e92 0x6be35a868102c2 0x1144229817d07f2) (w 0x1ad434081610e82 0x69409c806a82fb 0xc3418882e50952 0x76e021806a8273)))) (q (q (q (w 0x1a72143c1610d69 0x8cc2c042c3818a 0x15ba18cc26d1052 0x1114223839f0492) (w 0x13ac27388230aae 0x38e14680e301ae 0x1d4407180530005 0x1c5436487230b82)) (q (w 0x6945af8741009a 0x16c00144678dda 0xbbc408449d8dbe 0xa640ea84a910a6) (w 0x1bb439283190526 0x135c161870489af 0x1bb40d28a950b02 0x222c18b82fb08ce))) (q (q (w 0x13438a831b0c8e 0x18bc17b848f0912 0x39435a42c3862a 0x1a02233c04d0e2a) (w 0x197439180d704ee 0x119c0d28b5f0e82 0xb0c24e42778d6a 0x18bc18a8277009e)) (q (w 0xbec38a831f0912 0x13444582f70dda 0x92422242778c8e 0xa0c2ab8583073e) (w 0x182c0768a448493 0x38a04cc1a50132 0xa1c04c85c100a6 0x2d7c3a082770d02))))) (q (q (q (q (w 0xc5c17d86ed034a 0x122418d86471116 0x1b2439182f7091e 0x18bc18a804d0e2a) (w 0x6c03a80968133 0xffa04bc0d702b2 0xb9417384ab007a 0x170436f81e103aa)) (q (w 0x1dcc04b805300b6 0xf2c11f824909ce 0x15342718491038e 0xcb418683110a96) (w 0x1c9405481a50142 0x1bcc18a86c90e46 0x18bc35a80e50132 0x124c21f804d0e2a))) (q (q (w 0x38e052896a807b 0x75411f8b790fcd 0x78434e889b05ca 0x1c9418687b70622) (w 0x13c32e86c90e46 0x18bc02d86df00b2 0x1c1461b874884ef 0x170439280c50587)) (q (w 0x1bcc02d86df00a6 0x9dc05185810d3a 0x16c36f80e3087e 0x1dfa13bc6f30c5e) (w 0x197436487230492 0x2bd2124c04d0e2a 0x1f9c28c8b290506 0x2b425d81b10ad6)))) (q (q (q (w 0x35c0ac80910126 0x924273877304ee 0x1c8c249803d0bd2 0x26418a865d0d92) (w 0x1c5431786b501ca 0x19cc36f403d809a 0x1254195827d0bd2 0xc5401e87350e8e)) (q (w 0x1ad407280990de6 0xf602687150c5e 0x25c15c82411765 0x7b436f805b04c2) (w 0x139c3b987fd03ae 0x6c405085170622 0x1d1c19584990bd2 0xc5436487230e6a))) (q (q (w 0x1ad407280990de6 0x24602687150c5e 0x15341728779038d 0xcb4254830d07f2) (w 0x2a40d280a10f76 0x286a04bc493062a 0x71e25684a907f2 0xdb41ad8241073d)) (q (w 0x16c13a82b88483 0xafc0ea81e10dbe 0x153c3e082410e0a 0x65c0d885170a36) (w 0x394392823f038e 0xc4402687150d6a 0x97a120c30d056e 0x1c8c265424980b6))))))) (q (q (q (q (q (q (w 0x1fc0ca42778cba 0x164430543178952 0x90413b852a8637 0x1d0404883150c5e) (w 0x1b2404c86f3007a 0x317c4f342418e46 0x116c23c829f00ba 0x14ac11f81c703aa)) (q (w 0x1b24391872504ee 0xfe42548b5f13ba 0x9dc375432d895a 0x2bc27584dd00c6) (w 0x17040298b3101ae 0x6242568043065a 0x23c05280a30b02 0x18bc35a80e50482))) (q (q (w 0x25c2f483150e2a 0x1bcc01e87410122 0x1c8c364804d0132 0xdb41cf403d8e4a) (w 0x28c2c0409184ea 0x2be4f18748812f 0xffa04bc0a5012d 0x2e5c06b424194c6)) (q (w 0x29a196c05304ef 0x18ba1ffc0050016 0x13438a843f81ca 0x2c941d044678d6a) (w 0x114c59082730dbe 0x23c340804d0e2a 0x279a23cc62f08ce 0x11e40b38169015e)))) (q (q (q (w 0x26437a86ed07da 0x155c1d040af8de6 0x11e6426827d09ce 0x7fc5c6807705fd) (w 0x1de1fb8bb909f2 0x2e340ee82bb05fd 0x13e402c852f0a52 0x1dc144828303bb)) (q (w 0x13bc2a3882301ae 0x1c8c2b185570aba 0xa1c244865d0d92 0x119c317809908f2) (w 0x13438a8681011e 0x30c18c870483ff 0x35c0278b9300e6 0x1b7c32e86c90e46))) (q (q (w 0x264340808f08f2 0x13438a84670c5e 0x1b2439181dc80e7 0xa2404784790cba) (w 0x2640ff83a10506 0x152402687150c5e 0x119c340807309d2 0x1d3c0a181ac8187)) (q (w 0x1494289857d0886 0x30c13b810b09e6 0xa0c03984eb1046 0x1c8c0ff83a10512) (w 0x23c02687150cba 0x18bc04c848908ce 0x35a039c681050e 0x13bc2a3882300ee))))) (q (q (q (q (w 0xe842b185570aba 0x1d04143807304e6 0x1bb42448099015e 0x1b2439186f31036) (w 0x1a0402687150cba 0x1ce3178467011e 0x1c5419483250079 0xb0a03bc681009a)) (q (w 0x197436487251352 0x25c32e872309f2 0x1a0402d86df00b2 0x1da057c62f00e6) (w 0xa7c1d08741050e 0x1740f6826f04e6 0x25c340804d0e2a 0x155c03980a10bd2))) (q (q (w 0x23c05780d709ce 0x13da061c62f08ce 0xcac194810b864a 0x9741d0839f0486) (w 0x42e195810a835b 0x776391865d09f1 0x1d1c424830316bd 0x182c05881970332)) (q (w 0xdac16f87490e0a 0x42c1ce81dd0a52 0x9f413c82750e82 0xf2c06186df035a) (w 0x13438a86c90e46 0x2842f482f70d6a 0x14ec27484e500e6 0x35c273855709d6)))) (q (q (q (w 0x18bc233808f015e 0x11e40e387408187 0xd9418186df045e 0x1d244248197186e) (w 0xb7c382860b0162 0x25c340872506d6 0x139403980a10bd2 0xda4061873509d2)) (q (w 0x35c2738557073a 0x1c54317808f015e 0x12a2058c467009a 0x8ac18281d51882) (w 0x1740cb826d04f6 0x9e410286df0166 0x2c40ee852903f6 0xe841ce8273048e))) (q (q (w 0x1c5436487230e4a 0x2842f48097009a 0x155c27484e500e6 0x23c05780d709ce) (w 0x30c39a862f08ce 0x1740ed84528163 0x1c5413982750dbe 0x2d0c36f40b3809a)) (q (w 0xdb4121870504ba 0x13438a80b3073e 0x13ac29d80a5012e 0x2bc06b84e70aae) (w 0x1d040ae8467011e 0x17a40588077050e 0x1a0431780730142 0x2842f480b10d06)))))) (q (q (q (q (q (w 0x1974364872300e6 0x1c12039c04d0e2a 0x203416c836b1422 0x3034145852b0e92) (w 0x1dc1d0839d04e6 0x1c9405280a10bd2 0x132c02687150d92 0x1c8c35a815f0cba)) (q (w 0x14c06b84e70aae 0x23c34080730b82 0xd4204bc62f08ce 0xbac0548c0d03c6) (w 0x2d140cd83a107c2 0x122404c83ed16be 0x25c37986ed0dea 0x4840cb804d0e2a))) (q (q (w 0x143c06b84e70aae 0x2cc4029881509e2 0x1cc2e0846702be 0x1a0404786b50c5e) (w 0xda04bc7230cba 0x1c8c454828d00ee 0x2054196804d0e2a 0x13ac26e86b502be)) (q (w 0x14c06b84e70aae 0x23c34080730b82 0xe8201bc62f08ce 0x7040e28285007a) (w 0x155c01b8741012e 0x57c02980d709ce 0x119c31780730b82 0x1ad40268715011e)))) (q (q (q (w 0x6c41b40378d02 0x134406b815900ea 0x2de434e407389de 0x1660398059098a) (w 0x1a0432e86c90e46 0x13438a83a10ac6 0x1bd41f68b20812f 0x4e2058c7b7015f)) (q (w 0x93c0ea8043068a 0x2c8422881e100de 0x28c4136826f02fa 0x1c9405886ed0e6a) (w 0x170414f815d006e 0x10e35a868102be 0xb2c3f889cb04cd 0xb2c466406f8dda))) (q (q (w 0x1c1403780af0163 0x17c02e80c50b02 0xdc14f869d0086 0x1a040af85c102ba) (w 0x7441b406f8d6a 0x1b7c426824900ea 0x13bc3fe809700de 0x1c8c1d085630aae)) (q (w 0x13438a865d0d92 0x308418b401d8d02 0x2be0d78450812f 0x2ce22983f902ba) (w 0xb643bf40c382ba 0x1144211842f03aa 0x1c9406187350e92 0x9cc32e86c90e46))))) (q (q (q (q (w 0x1b7c13a8279181a 0x5740268715003a 0x26cc4bb81d48187 0x1c94218842f13ce) (w 0x15d2085c3fb07f2 0xdac26187051302 0x13438a84cb0a56 0x1b2432e868106d2)) (q (w 0x1a0402d81398e46 0x5f620e84250e76 0x56403a801b0991 0x16c2738773109a) (w 0x9e40be8748835b 0x1c5400e86df04ea 0x1d220bec0c3009a 0x5f41b481af896e))) (q (q (w 0xe74039856282fb 0x1b7c02d80c302fa 0x1c5432e86c90e46 0x162061c681009a) (w 0x1c8c1ce856300de 0x13438a865d0d92 0x2cca02cc0c30d02 0x1d24212842f023e)) (q (w 0x25345a28b5f05d6 0x1ad40d881970e4a 0x1dc412781ae80df 0x7b40cc83110bd2) (w 0x1bc37a87470f9a 0x7413980370e4a 0x18bc02c83690186 0x12b2037c6b50362)))) (q (q (q (w 0x12dc085842f1366 0x42e39a86ed0e4a 0x6c40cb806f0e92 0x18bc02c83690d6a) (w 0x68c21889e680df 0x1cd408584b7033e 0x279a085c3690e92 0x10c44f1811f1226)) (q (w 0x5f64a683ed084a 0x29cc08f8b4d03a9 0x4840a082e1149e 0x7b40ac81570622) (w 0x1a0439280f3119a 0x5f43a440f3806e 0x1dcc08580f30dea 0x74139806f0a2e))) (q (q (w 0x16631780590186 0x2c43a48b8f1839 0x160401b88c30dea 0x1bc059873480df) (w 0x10c2e0805d00be 0x30c02c815d02be 0x1a0435a801d04e6 0x994057401d8c5e)) (q (w 0x17a403b815d0086 0x27740968317034a 0xc340f081ed0e6a 0xc5401b80e30622) (w 0x10e00e80990de6 0x7dc02cc3f908a5 0x694011806b1912 0xc441868c21062e)))))))) (q (q (q (q (q (q (q (w 0x57439a89dd006e 0x1ad4340815f0b82 0xc5402180990de6 0x25c1864023803a) (w 0x1dc2f481a50622 0xdc39a89dd0046 0x7404c86f3062a 0x1be0be8aea8047)) (q (w 0x1d1c19383230079 0x13438a830d00de 0x1bcc18a80370d02 0x68409f403d8132) (w 0x2c42037c12707e2 0x10bc0ea869d057e 0x18bc392874908a2 0xdc18881e7061a))) (q (q (w 0x57404c86f3062a 0x8e011801d007a 0x75c12480730a7d 0x197436487230622) (w 0x2643798315006e 0xf6317868100b6 0x14a204bc475123d 0x155c38284f90122)) (q (w 0xc9c18682b9057e 0x1c8c3a480970e8e 0x13438a865d0d92 0x2643798315006e) (w 0xa9416c862f00b6 0x9cc01e815f0b82 0x1a0400e80430dbe 0x24639280230d6a)))) (q (q (q (w 0x23a40cf831b13cd 0x1d244ee84750952 0xaac15280910e6a 0x9cc01e815f0b82) (w 0xc5402186df0046 0x1a0435a8725003a 0x25340a888c2803b 0x10e3e1882a8047)) (q (w 0x126a048c1430e9d 0x30b425940af892a 0x2a420e804d0e92 0x124428782f70336) (w 0x2ee426284f103f6 0x208c0d88445032e 0xf942b1855d0a3a 0x197439183f70742))) (q (q (w 0xa1c35a804d0e2a 0x1d1c340801d0e82 0x149442b84428153 0x743a082870cba) (w 0x2a414483cb0d02 0x1d0402687150796 0x2ce1b48749003a 0x7540938a7313bd)) (q (w 0x11dc23a842b13ce 0x1cec4e784b5096e 0x162c2688b3b0286 0x1c8c39283690166) (w 0x1b7c34082870cba 0x1c541e580a904fa 0x1d2400e8741009a 0x242059c7470d3a))))) (q (q (q (q (w 0x149459d844311fa 0x158c2ae84d11046 0x1c8c34e80b3073a 0xa2434082870cba) (w 0x1c541e580a90506 0x2a600e8741009a 0x29cc0cc81211059 0x1dc417081d50bd2)) (q (w 0x304c08f804f0cfa 0x1e143db88cd03da 0x1bd4139827d0dbe 0x1c9405484930936) (w 0xdc35a804d0e2a 0x1a0400e8741050e 0x1c5413e803c8153 0x743a08287009a))) (q (q (w 0x1bca01ec0a90d02 0xf436f8c130132 0xf601b80a9062a 0x12b418b81330481) (w 0x1dc2f44099861a 0xdc18a8099034a 0x1a0400e8741050e 0x2a601e86ed0e6a)) (q (w 0x1c1421a822704ad 0xb9424080c503aa 0xda444d869d0c5e 0x1f041d0839d04e6) (w 0x68c3ca89e70a36 0x78404c8197033e 0x1c543928311061a 0xdc34086b5009a)))) (q (q (q (w 0x1bb439a801d0e82 0x2c42059c0a9007a 0x1a7413480c3844e 0xf3c3f740f38c5e) (w 0x3cc13983f70742 0x1c541808a5d009e 0x743a08287009a 0x26cc05487330d02)) (q (w 0xf439a86ed0e4a 0x1e241af8bb481e7 0x1bb419887250eae 0x3cc34e803d0e6a) (w 0x1cec20e813881e7 0xa1c3a489d7096e 0x8fc340801d0e82 0xe841ce828906d2))) (q (q (w 0x1b2439180730ac6 0xa1c02687150cba 0x2a4340801d0e82 0x1cd437687251366) (w 0x2a6059862f007a 0x2a402780c304d9 0x26cc34e862f01e6 0x1cd437687250166)) (q (w 0x69404c40a9807a 0x158c1d04099867e 0x18bc03b805b00e6 0xa1c32e86c90e46) (w 0x2a436f827d0d02 0x2642f487410e2a 0x7401e86ed0e6a 0x1ad421f804d006e)))))) (q (q (q (q (q (w 0x1a200ec04d0e2a 0x13bc06b403d80ba 0xe843ff825e809b 0x84c10688b280ef) (w 0x2ce14d80228153 0x30e1f689ed123d 0x3ce22a872d1389 0x22f2085ca75101d)) (q (w 0x2b2c41281d5129a 0x10bc1fc89648273 0x2e3c22888c308a6 0x11d41bb84b4827f) (w 0x5f64ab84ac8283 0x282a0cdc87312a1 0x203c4d981f918ea 0x6be06e88b88343))) (q (q (w 0x7061c480f1074d 0x7160e581cf144d 0x247c0edc45b0949 0x7fe3e28b9483bb) (w 0x8164a683c9113d 0x47a123c3ed1231 0xfec403890f13c2 0x247c04b820484cf)) (q (w 0x1f044cb839e840b 0x3254337882b0a36 0x81413985b30da6 0x1b5c21880230866) (w 0x11dc13380970d4a 0x9d65af8197123e 0x2421786750ca5 0x253426f800f001a)))) (q (q (q (w 0x11dc13a88250046 0x247c04b82670792 0x279c2458b1884cf 0x1294218895708ee) (w 0x9d6403844d095a 0x2c643fb848b13cd 0x10c413cc4df0b32 0xa0e13a83fb18c2)) (q (w 0x9d41fd8c6104f1 0xa16245860484f3 0x26940bb8195006e 0x12840ea822b04ae) (w 0x12a201bc92708ea 0x114446f8037161a 0xfe41418279021e 0x9b201bcc6104ea))) (q (q (w 0x11d40ea824d00c2 0xfe463084b3096e 0x9d40b380370016 0xde141845104f2) (w 0x75413cc24d11ed 0x318425984b708ea 0xa0c01b827507f2 0xe3a01bc2670736)) (q (w 0x163414b811b0862 0x20944d288e084eb 0xdc13a87d7052e 0x45c552882484eb) (w 0x288208bc03704ea 0xdc08b847711d2 0x45e1e48b82806f 0x251213ac425071d))))) (q (q (q (q (w 0x17ea141c4150496 0x10c425283f90b22 0xa1e4ee839b0dae 0x99c14384691809) (w 0x5842664267806e 0x246410583da850f 0xa2e0b284448513 0x1b5a06ac0ef01a9)) (q (w 0x26dc1a142ab93b6 0x65c54642b993a6 0x22e178808a8577 0x5843ca805b131d) (w 0xb661a284fa8587 0x9b41378227143d 0xddc0e242df8f1e 0xbae1a48c28838b))) (q (q (w 0xe82178c5690f9e 0x3bc15c430584fa 0xc6612682688573 0x21ca18dc1df096d) (w 0xc8e136826f041a 0xc9e48483371485 0x19400f80b50081 0x8741f0826f0262)) (q (w 0xfcc0f183ab095a 0x2f2c355401f868e 0x1960b081548083 0xad205ac8a504cd) (w 0x1024362421d8426 0x721a1c1b50372 0x109c09c436b8916 0x1f8c3b188448273)))) (q (q (q (w 0x2dd21c7c297104a 0xec05d44238462 0x10fe40b82ae8077 0x1efa226c2310eb1) (w 0x223c2564451813a 0x219a22dc4a708ea 0x16c13044678f1e 0x11e6029881484c3)) (q (w 0x272a240c0e1178d 0x2d1c05344918eae 0x29dc0b74495866e 0x2cdc394415182a2) (w 0x188c06e80408933 0x72020cc330bba 0x3c427f449b891a 0x285224ec9b71246))) (q (q (w 0x29a250c7d912d2 0xb52255c9b3068a 0x1e8425484bb85ca 0x125624a84a88987) (w 0x1326426880904c1 0x11fe23f85b90e25 0x293c4378235023d 0x20740d28ac289af)) (q (w 0xbe617c825e89bb 0x8a271cb3516b5 0x97a08dc11b16b2 0x80c29244e58502) (w 0x136027804c8407 0x13b6078829d070d 0x11b60cf846d1689 0x13c60d2834b0959))))))) (q (q (q (q (q (q (w 0x9ba279c88d0959 0x18ca27bc2710496 0x13e65ec85c5065a 0x4b60968c211241) (w 0x24ac1d488f90f9d 0x13f614d8c610f96 0x7b416680a30625 0x6941a2803a8627)) (q (w 0x13fe113826a8077 0x2a9a287c1cb1469 0x17c42a45139306 0x14a61e38c2a8a33) (w 0x14be16782c9014d 0x1ce213dc27b1019 0x151e0ad815902c2 0x17da2a5c1250259))) (q (q (w 0x73c0e8454d9326 0x153e04e8b9083a3 0x117a2b7c32f18cd 0xa5400f457188d2) (w 0x1be0b4806e803f 0x12420f4c1c903d1 0x74c287449195a6 0x10ee630843a8a1f)) (q (w 0x316a2bac4551035 0x72c233457d8396 0x9ee002827a88cf 0x233221fc1cb087d) (w 0x2cd4577445d88ba 0x164624987608b03 0x15f20f4c1cd03d1 0x73423341d383a6)))) (q (q (q (w 0x15f60cf8ba088cf 0x10fa2cbc29b176d 0x27401d443f839e 0x11760f6845c8077) (w 0x15b204cc0a10131 0x92c1d2456d81de 0x16e60af832c8497 0xe922e0c8c10969)) (q (w 0x240c13645e998ca 0x115c184460b8eb2 0xc6c55183648c8f 0xdd4306431b86e6) (w 0xb6e16d835a8cbb 0x187a1adc0c51785 0x27ea30fc629091e 0x614231466f808e))) (q (q (w 0xbdc5f483a08ce7 0x294051810e8d03 0x1a762358c9c8d07 0x1ad62e881990d3d) (w 0x1772364c9550c65 0x3445b346d38332 0x1e7435b46df81b2 0xa9410582b08dd3)) (q (w 0xac62278453085e 0x113e204894904b9 0x185c094814315c1 0x169a094c61d0c42) (w 0x114e30c862d02ca 0x188a375c771135d 0x16c36e46f3965a 0x33c56e47058c5a))))) (q (q (q (q (w 0x82c23781d4819f 0x213a38ac3a50612 0x22cc11887d90a82 0x1054294841a8a83) (w 0x1c8e1198a248a53 0x27b400f86850749 0xfb414d81d10186 0xba43ab89628187)) (q (w 0x1a163eb87e283a3 0x1c96359827d0d49 0x14a2394c27d0d35 0x311c2314733922a) (w 0x194a39dc4711096 0x2426f800f0cbe 0x166639d800d0b32 0x194e2e481990c61))) (q (q (w 0x7844128c5910ed 0xe1c154849c8e77 0x2a9c156843e8553 0x10fe49187a91106) (w 0x10fc491829d0f51 0x12765008ad0887f 0xb3418983b708c9 0x31643e6474182ea)) (q (w 0x7b44a582e30fb2 0x7843e78c6e8e8f 0x155431387d904f6 0x18ca3a7c8e301c6) (w 0xcd43a747518712 0x31a19acab10396 0x18ca19ac33510be 0x2ac41a383f3100e)))) (q (q (q (w 0xcd619a861f0fd6 0x1d3e1f681d1138d 0xc4418683d7062d 0x2d1a1ebc0a1034a) (w 0xe245e04759834a 0x2f40bd80b68ec3 0x1d8e218885882f7 0x22da3bcc3f30f9d)) (q (w 0x50c36d477f88d2 0x1e1604a8c1e8f03 0x1aa635480e10b6d 0x1ca3c4c77f1025) (w 0x1b1c59b85bf01c2 0x1e7635986590e3e 0x1112145c2810515 0x11c3ef47ab82c2))) (q (q (w 0x1ebe3c387cd04de 0x31a3dcc1990bed 0x1c55047bf90da 0x1ee63dc85c68f87) (w 0x230a3e3c4551391 0x4e23e5cab904a6 0x209402c4139839e 0xa5c4fd405983aa)) (q (w 0x10dc22342978462 0x1492104c2070412 0xccc1864437879e 0x274459343338582) (w 0x195a3f0c2c10cbe 0x1f3406347e38716 0x10bc25b837b049a 0x1ffe33180c686f7)))))) (q (q (q (q (q (w 0x12d43ff82c90ab5 0xf8440c84df08e2 0x79c1f7899d0ec6 0x22041bd81d5114a) (w 0x2a40ea437b8fae 0x123c3574763941a 0xb244c447ff8d4e 0xa454c8b1d0ffe)) (q (w 0x5c431a47ff804e 0x1ffc62282cf0c7e 0xbae175887082e3 0x25e20b8c1710bed) (w 0x8623ffc425132a 0x11a416c84fb111a 0x20261b98736900b 0x105620a85110835))) (q (q (w 0x106e4ea8ab703a9 0x160c20788f5088d 0x1e9428387730b3e 0xc3a980530286) (w 0x1ac41f285af0d0e 0x4ac1f183af1532 0x18dc1f686b303e2 0x122435b848f0d5e)) (q (w 0xc7c21083a08a23 0x50c3558041081e 0xc139829d043e 0xebc59f82710d0e) (w 0x17c0f8812b07c6 0x18642888a950ba6 0x4ac0f88a990d62 0x1a9c3fa848f0d5e)))) (q (q (q (w 0x14c03944218c7e 0x195438d851182be 0x1882353c5bb0d86 0x19041a246a98d52) (w 0x5e649c81791096 0x9e22e0c4690b81 0x93c47b46418eae 0x11a432084b104a6)) (q (w 0x5e40bb82d909f6 0x1a420bbc81d000e 0x8a450941798f32 0x5dc3e88bc885b3) (w 0x12c60d2809d032a 0xd1418b83631791 0x6540bb881d0962 0x9e2258c1a5013a))) (q (q (w 0x32405e427984a2 0x7541c9821b0076 0xbbc1a281a5013a 0x9e41a284ad0952) (w 0x65440e81770962 0x75201dc1a5013a 0x2ec57c84a905e6 0x4b427b84dd068a)) (q (w 0x4ac01381a5013a 0xec010802f024a 0x13145bc862c8043 0xee364862e804f) (w 0x199431986cd16f5 0x9c34d40bb8e56 0x9e363871f0cb2 0xd4205ec3ed0c6d))))) (q (q (q (q (w 0xdc248881f10ba 0x1a5a064c02104b2 0x32405d8125891e 0x6c40ae8027017a) (w 0x1c21080130f2a 0x9e0018245000a 0x2f8205dc2731051 0x32605e862d017a)) (q (w 0x12a2096c5ab0b89 0x11ac23181811112 0x1f420bbc1d5058a 0xf141f9817704f2) (w 0x313408f41778c6e 0xfcc2b081f102ee 0x314a0bbc637078a 0x1460188f108ba))) (q (q (w 0x9c2248c5610256 0x8f440782b500be 0x140108351039e 0x124431b83f303e2) (w 0x29aa258c0bd02ee 0x9e41a0819502e6 0x2f409d83bb01ea 0x2cfc24f8759000e)) (q (w 0x2a64258888d12d2 0x18dc1e281f10256 0x12c44b48829004a 0x4ac54c8637078a) (w 0x1a0438c413b83e2 0x58422385890f82 0x1c210863707ca 0x1040018245000a)))) (q (q (q (w 0x2f40bb84910042 0x5dc09d84fb0f06 0x65c26643bb817a 0x10431b83e50776) (w 0x1c21081610042 0x5dc2488003000a 0x11640ca43bb817a 0x4ac41484a9004a)) (q (w 0xeea258c13b0ac2 0x50c58a40bb8176 0x55c3d380d7163e 0x139c3b980bb009e) (w 0x12c40cb87950a2e 0x10840b083bb04e6 0x4ac54c8005000e 0x84020800303e2))) (q (q (w 0x32405e81770922 0x9e440740bb82ee 0x5bc0a940c9874a 0x11bc11e82710296) (w 0x32414e87d9051e 0x4ec05d89530012 0xfd40f8812b1532 0x5dc0028637078a)) (q (w 0x1244122849b017a 0x1a5205dc0bd02ee 0x21cc49640bd991e 0xa6c01b8347111a) (w 0x32605e825911f6 0x4ee1a3819b1119 0x23dc09d87610749 0x2ec5e480c90942))))))))) (q (q (q (q (q (q (q (q (w 0xcdc07140bd817a 0x17f42b685e28193 0x1c7407085b9012a 0x13b4302413b891e) (w 0xc0a1813b0b76 0x187c37786970e3a 0x2b3209dc245091e 0x4ec38e85410052)) (q (w 0x108405d849b091e 0x2f41228005000e 0xff452b40298192 0x940b58833032a) (w 0x215428c8151119e 0x75402c81e507f2 0x84630800718f2 0x8c41db85950052))) (q (q (w 0x50402cc0bb11ee 0x1cdc2ba8748817b 0x4ee01284bc8193 0x24bc05e80bb0191) (w 0x23dc1188059076e 0x2d40d040598176 0xdc47c8351039e 0x16437b8c6104b2)) (q (w 0x16601480bb0042 0xedc494891517fd 0x89c33e824f0f42 0xcfc19d83bd01f6) (w 0x291c51888f71366 0x38c05281ef110a 0x2ec0038c6100b2 0x65c33b40598052)))) (q (q (q (w 0x207456980410742 0x26cc19f86ad0e1a 0x9cc01480e3062a 0x1c3a05ec0590522) (w 0x147401340c9891e 0x2f401080410ac6 0x123c2f140278052 0x32401383a1063e)) (q (w 0x91402c82730176 0xa405e80210082 0x11244948736804f 0x123c2358219094e) (w 0x209401381970936 0x2f412280211586 0x9e01480bb00b2 0xe842b186a70c51))) (q (q (w 0x16605d80270ef6 0x38c12280211759 0x2f601480bb062a 0xf3c1fb405980b2) (w 0x158c268879d02b2 0x13c41040c98742 0x17ba064c3150192 0x3243138633173e)) (q (w 0x158c28e81b1032e 0x9c43080290742 0x914071831503de 0x32602c836b091e) (w 0x1f041ce8369019d 0x67c0d880890a36 0x9c4308007032e 0xcfc07d8315148e))))) (q (q (q (q (w 0x2214164802901c6 0x4b43a24089814a 0xef41f2824f1252 0x1fc40e84a71366) (w 0x152c19d8315032a 0x9cc3be808911ee 0x38c05288850192 0x2ec247836b048a)) (q (w 0x13fa02cc059004e 0xdac38e89b30f1e 0x2940f78a4718a6 0x16402f80bb01c6) (w 0x1cda03fc0bb0dda 0x1f041ce836912aa 0x1e54247851b017a 0x2ec0138a87048a))) (q (q (w 0x1fb2013c19700fe 0x9c05289870302 0x9e02c805f00fe 0x1fe02f80a5130d) (w 0x1bda044c0271039 0x1fc01086ed17a2 0x2ec02c80270112 0x5e437c40278052)) (q (w 0xb240018029004e 0x1c3c052888506d6 0xc01480270176 0x16424786e680b3) (w 0xc01480270e1e 0xb2458e40278176 0x221405d86af06d6 0x1c0138421014a)))) (q (q (q (w 0xcfc0714027800a 0xa401380410042 0x9e0b083f68043 0x1062014c0a51109) (w 0x329202cc2351456 0x7b43e68c4d0426 0xbc4307407f8462 0x15345b3860306aa)) (q (w 0x86c09e84028113 0xea45ae83a68177 0x9cc484847e817b 0x82c323899c8193) (w 0x75450288af03aa 0x26cc45f891f100e 0x33e1f68ad30f96 0x4b657484df14d9))) (q (q (w 0x21ca0a5c4f703a9 0x9a43d78c6d156e 0x23520a8c0c703da 0x31c0a888250eae) (w 0x54e19b83aa82a3 0x11ac18686730951 0x2da40a3416f8582 0x5de1488b4d0452)) (q (w 0x24020bcc3fb02f9 0xcdc44f82a70582 0x66e641890082fb 0x52e0f68a5b0295) (w 0xc220d0c94b0582 0x7964d981d50d3a 0xe7a019c03300a1 0x3c421f40518ab2)))))) (q (q (q (q (q (w 0x8661c482ec83df 0x21c210dc4bf09a5 0x8f65b5837116fa 0x10a13cc42317d9) (w 0x10e07481990656 0xd8c10f8369127d 0xfb414440e986ce 0x4bc1f041998046)) (q (w 0x121c2f54137826e 0x178418d85ec854f 0x176c5e785d085db 0x66a176c2ed0637) (w 0x1f241d28a330582 0x239c39d85cc863f 0xd460e5873a8657 0x5421b5c1ed0f5d))) (q (q (w 0xb0438a437186e6 0xdc41d28a330542 0x31c3c3832a8543 0x1f3c1b983810746) (w 0x17b40ff82a1063e 0x171a18fc2ed0bc2 0x17842f68a330712 0x215c227432b85da)) (q (w 0x25e42f283b10442 0xc7c1dc801d0bb6 0x1542f18273039e 0xe9415685a30b92) (w 0xcac1c087c90bae 0x178451a82ed0bda 0xcae2f6832b0396 0x17841b9850f1465)))) (q (q (q (w 0x17aa1b8c5ed05da 0x1f3c5198097090a 0xbb42f685e11322 0xc7c1b8801d0656) (w 0x25543bc8806863f 0x31c1b78a528657 0x144400143718e8e 0xd5437e83a68703)) (q (w 0xe8e17685e101b2 0xc7c2f3816513c9 0xe042c541658ba6 0x168c1d2827302ca) (w 0x17542e581ef0712 0x17242e985e10bbe 0x17b42e382ed0746 0x59600e848b0bc6))) (q (q (w 0x3842d181c10bd9 0x174c1aa82ed0b92 0xe065798c1e8383 0xdcc1b887df018d) (w 0x1dcc56a4371870a 0x87c28b841d0032 0x162c12e8a030f56 0x168c53d85110a7e)) (q (w 0x2d941398aa70bae 0x11bc2f58371074a 0x177c2ea85cb0656 0x5940e083810bc2) (w 0x58417685c90ba2 0xc7c2f385d30b9e 0x246c64041c18bda 0xbb42f0831b0592))))) (q (q (q (q (w 0xa9c2f142ed82ca 0x25542f641c18382 0x31a0e0c1c102ca 0x59417681c1160a) (w 0x1544b9897a82cb 0x21a461382b280ab 0xbd450e41c184a2 0x2a6400e42a7876a)) (q (w 0xc6e2e0801c85db 0x5be4d9816f03a9 0x42a18fca410039 0x50c196410b86e6) (w 0xdc62fa85a50c0e 0xe061c1889f070d 0x77e0ff81df1281 0x9b20ffc3c916c1))) (q (q (w 0x119400e426d8536 0xe8e32b801c8707 0x3421d8cc850039 0x23b400e43bb86ea) (w 0xff63de801c87f7 0x42a210c7c30039 0x3264096410b870a 0x3742d144498046)) (q (w 0x3842e4444f8b4e 0x245a073c44f01ce 0xd82227c3b50b2e 0x721b0c2331062) (w 0x24d431844658ff2 0xb26164801c8923 0x720b9c1730039 0x118400e447188e2)))) (q (q (q (w 0x117e22f801c88c3 0x72231c4630039 0x115408f43b5876a 0x116622c801c823f) (w 0xb5222bc4570039 0x11a400e42d588aa 0xb06160801c88d3 0x72162c2c50039)) (q (w 0x115416942c7858e 0xb5e22a82d685a7 0x72167c2cf0039 0x11ac00e42cd859a) (w 0x5d60ba801c88d7 0x1fca24dc4550fe9 0x21b400e44b188aa 0xee622a83b8897b))) (q (q (w 0x7225fc8b10039 0x251c00e44c59252 0x11be237801c89a7 0x7226ec9590039) (w 0x11544c644ed8a8a 0x144645f801c89ff 0x7228cc95d0039 0x26e400e42bd857a)) (q (w 0x15063b7801c8a37 0x722a2c65b0039 0x249400e454b8cbe 0x15b622a89c68ab3) (w 0x722bac8ab0039 0x249c00e40198032 0x165e22a89908b13 0x8ea2d2c74d0039))))))) (q (q (q (q (q (q (w 0x14dc00e423b88aa 0x16ae22a89c08a6f 0x722e0c45512b5 0x254c00e45c78be2) (w 0x17364e8801c8b97 0x28a22e7c91b0039 0x17cc00e45e188aa 0x17964b8801c8bc7)) (q (w 0x720e1c1c30039 0x115423e45eb943a 0x17c6488801c88fb 0x722f9cab30039) (w 0x120c00e45f58fee 0x180e48b801c8907 0x72303caf10039 0x1154572462795b2))) (q (q (w 0x63e0c7801c8c5f 0x72320cb0b0039 0x1ec00e464793e2 0x195e4aa801c80f7) (w 0x7227dc4fb0039 0xe6400e465b973e 0x197e48a801c8733 0x72332cb570039)) (q (w 0x115437a467392fa 0x19f622a86ec8cef 0x3012340c4550e69 0x11545c2469588aa) (w 0x1ab622a8c068d4f 0x72364c9310039 0x74c00e46e79832 0x1bb662e801c83a7)))) (q (q (q (w 0x72377c8ef0039 0x115443e445d88ba 0x1c36591801c8deb 0x72063c0c70039) (w 0x2dc400e471592be 0x1cd6529801c8e3b 0x2baa2c0c4550b01 0x269c00e473b88aa)) (q (w 0x15c62b8801c8e8f 0x723a4c8070039 0x1f6c00e474d94aa 0x1d8654d801c8ea7) (w 0x72236c46d0039 0x115426145e98bd2 0x46e08d801c8987 0x723b7c4550f41))) (q (q (w 0x115426b452f8a5e 0x12ee22a84ba89af 0x72189c3130039 0x23ac00e469d8d3a) (w 0x1dee22a8a688ef3 0x7219ac3350039 0x204c00e41298252 0x1e1e3c4801c8f07)) (q (w 0x723c4c8970039 0x24ec00e47a18f7e 0x1dfe3bf801c8f7b 0x723a0c7410039) (w 0x1ccc00e45998b32 0x5460a8801c8e67 0x721bdc37b0039 0x201400e47bf8fc6))))) (q (q (q (q (w 0x1d3e22a874e8f87 0x7220dc41b0039 0x79400e417182e2 0x5f60be801c83cb) (w 0x720d0c1a10039 0xccc00e47cb8fc2 0x33e067801c8667 0x1bf23e7cc650039)) (q (w 0xa8400e46fd88aa 0xcae195801c8543 0x720e0c4550381 0x5bc00e42a7854e) (w 0x1126224801c82df 0x15a200ec44f0039 0xf5c3dd42eb85d6 0x69404c833f07af))) (q (q (w 0x47608e847a8133 0x110a227c4850e95 0x15f2101c4450406 0x31f440b4455822a) (w 0x30020efc1cf03be 0x3c45a7447b8392 0x1ebc16087d88afb 0x154416d47af8612)) (q (w 0x15216dc2210a72 0x31a2a8c4e70ffa 0x10c42c447d186ea 0x1f864dd89988fb7) (w 0x1c23a6c74d0cad 0xfc542416782ce 0x9123f1ca810082 0x10419e87ed8912)))) (q (q (q (w 0x2a4c56386e90b26 0xe3407287e302d2 0x2a04020803f02ce 0x2c4a3f1c0d916ce) (w 0x59c54281690196 0x1f8c06c8041007e 0xe340ea8a81054a 0x1faa065cb670716)) (q (w 0xfc0b3844b067a 0xa941c681d50082 0x3645b38a810716 0x164c55a41678196) (w 0xa9401f816700e2 0x75406c8a810082 0x2d9c1c5838d0196 0x83452540718fae))) (q (q (w 0x15643f081d48197 0x59e1da82f5084a 0x2462106c38d13ad 0x7361e181cd078a) (w 0x68c0cf8b030c91 0x31dc3e3419f839a 0x12cc39641cd848e 0x1eea123c3c70792)) (q (w 0x91c178438b834a 0xe3661d865085e3 0xb221e1ca8100ba 0x3342f743c58916) (w 0xf1e16a82e705c6 0x195c1f2836900a1 0x18b43be86330e92 0xf141e382c117f6)))))) (q (q (q (q (q (w 0xc0c18380a101f6 0xc0af8555008e 0x18642d380eb072a 0x1f42c886310c52) (w 0xf1e30f8247004a 0x2aec27c865b0bdd 0x57c61287eb1556 0x91c30c85a701d6)) (q (w 0x9403e808f014e 0x1ab425440eb8006 0x18c4123807f0312 0x9cc2d38afd0086) (w 0x18642aa80470f9a 0x9407583030006 0x143203fc07d078e 0x2824090862d07ca))) (q (q (w 0x47a1e4ca4f0802 0x10c31883c900fe 0x11c3e6827315fa 0xf1c01280eb0aaa) (w 0xc2d3861902be 0x13ea03fc04f00fa 0x18c403f86330312 0x1f3457e82730086)) (q (w 0x18641e380eb0606 0xc2aa80470b4e 0x1eba021c07d004a 0x11e12381ed0606) (w 0x1faa03fc41d0885 0x1f454e82d70076 0x29c01087ea8077 0x1e3c02140eb80fa)))) (q (q (q (w 0x8cc311827b04e2 0x3ac01d82c50a9e 0x17ba16bc247184a 0x187c16b81e30e46) (w 0x91c075854f0076 0xcd42358b648077 0x1fac01d8afb0eb2 0x1f4075809d184a)) (q (w 0x1d442ff403b848e 0x2842978617074a 0xec18180e30fb2 0x30fc27f40eb848e) (w 0x155418387d901d6 0x1f401d830301c6 0x125432940eb848e 0x219431842d7832e))) (q (q (w 0x114c16b8485099a 0xe94139829d01ce 0xb9417187c90c5a 0x28430c80eb0582) (w 0x1f401d830301c6 0x17444984d681d7 0x18c41b5891f056a 0xb9424584850c52)) (q (w 0x3ac0e581cf0582 0xc0c03e80e30aaa 0x1e445fd42d78076 0x17d219ac24706a2) (w 0x18cc0c2c4fb030a 0x1e3c1b5831d076e 0xd46123833501c6 0x61618e83b70309))))) (q (q (q (q (w 0xc3a480af0c61 0x18cc0c2836b042a 0x75416a83510efa 0x18641158233046a) (w 0x28407580410c46 0x155416b83350c5a 0xc1c03e830301c6 0x9c20c2c2470076)) (q (w 0x61407586230086 0x9aa021c03b060e 0x10c075c05d0f1e 0xc1c2aa82d7030a) (w 0x1f401d830301c6 0x1e0c333403b848e 0x159424584870b1e 0x43434187df0222))) (q (q (w 0x38c03e827100ba 0x1fa021c2470606 0x13e439b8419079e 0x1074139844480ff) (w 0x1e94397841904d2 0x65c03f84fb17f2 0x218c3ca8769102a 0x145c27585091046)) (q (w 0x39c02780d709ce 0x284071808f175e 0x1fe1238bfb0006 0x1cc40cb84fb0e89) (w 0x1fc3598c710eda 0x2cdc02780a1011e 0x1fe1238bfb0006 0x61653083e5088d)))) (q (q (q (w 0x13ac09087391046 0x9cc06b881504ee 0x11c1b586730082 0x284047852f00fe) (w 0xc0c0718769009e 0xec0218003166e 0x27ea023c24717f6 0x1fe123836b1176)) (q (w 0x1a5c13c8143177d 0x1fc12383b90916 0x1fe40a82770242 0x91c06c8a711501) (w 0x2cdc02384ff00fe 0xc0c0478bfb0006 0x91c027803b0086 0x1fe422860e808f))) (q (q (w 0x65c06984950c19 0xc0c071807d0eda 0x1aba069c08f0076 0x227406986b3030a) (w 0x48406b84eb1046 0x12142458003102a 0xec17382e505c6 0x11c160808f009e)) (q (w 0x71c527868081a7 0x1db403f8197023e 0x3ec15a80cd0bee 0xb04050827301a6) (w 0xb9417188150242 0x11c0e581cf05ce 0xc04783030086 0x9a4123804f0076)))))))) (q (q (q (q (q (q (w 0x364066854c80ff 0x33459e85f681a7 0x1fc59b889d01f6 0x10c050800301a6) (w 0x9c402382e305ce 0x441198bdc8087 0x122c3d286968023 0x280c21b4047977e)) (q (w 0x20940fd8739088e 0x9cc02382c103aa 0x2d8a023c24701fe 0x11e402382350462) (w 0x145c28488230b72 0x14c24084eb09ce 0x2eba008c01102be 0x46008863f0466))) (q (q (w 0x2a040738b9b02c9 0x135c45d81a0808f 0x1f7c239807f8796 0x13dc13780470022) (w 0xc0c07180a10086 0xc047807d0076 0x10c18180e31016 0x11e1d580408023)) (q (w 0x1d9a069c48b0d2d 0xb040c984c300fe 0xc0c03e826f0f1e 0x8cc008805d0312) (w 0x1932008c2470086 0x159431d80c5078a 0xc0c07180110fbe 0x1d6a008c03b00fa)))) (q (q (q (w 0x4403e80a70042 0x114424785648087 0x10e03e8043013a 0x47c45d82c503a9) (w 0xf8c41f813b09ee 0x1fa2012c247004a 0x8401286e5018a 0x1f402183e30212)) (q (w 0x9601580110076 0xae12383750179 0x22401583c304e1 0xae06c80050466) (w 0xb4417388e50111 0xea015c02b153a 0xb441738a9d17e2 0x1802021c07d0022))) (q (q (w 0x9ec13987d9073e 0x91c075407f848e 0x158c026827081c7 0x8cc1b2836900fe) (w 0x64c1f0875a809b 0x9ea03fc27b042a 0x1c8c03f81a515f2 0xac04782c5009a)) (q (w 0x4403e803b07fe 0x123412380250086 0x16e2008c011048a 0x16d435b86731076) (w 0x9612284890eb6 0x78c59b883106e1 0x1cdc33982470f1a 0xc5401281a509f6))))) (q (q (q (q (w 0x13a4247854905fe 0x99402280d70006 0x75c15b804f00ba 0x8cc52882450466) (w 0xf45404025848e 0x1c8c1ba820b0422 0x91c01280d90112 0x1e4a012c23306ca)) (q (w 0x23c01282d305c6 0x1f401680a70076 0x2b72012c011060e 0x2a7416882e7104e) (w 0x2a7406a8adc8087 0x1b92022c2d105ce 0x152417f868d018a 0x9140018bf509d2))) (q (q (w 0x27f454081d7056e 0xb441728043008a 0xec047802513d2 0xc1c03e802d014e) (w 0x2d8c01d40258022 0x1f4008802d004a 0x43c08685c28077 0x71416940438222)) (q (w 0x43c08686670f06 0xec02182470222 0x44183802d004a 0x122435b401180fa) (w 0xb617180cc804b 0x17a201dc6570c1d 0xd7454e4043848e 0x13616a80c6808b)))) (q (q (q (w 0x13203ec24703dd 0x75203fc1cf06fa 0x91c3b840a7848e 0x3561238874819b) (w 0x220a075c2470fb1 0x91c443410d848e 0x44612388ca821f 0x1e2a0c2c247113d)) (q (w 0x91c48341a1848e 0x71e123888c838b 0x13b20eac2471189 0x91c00741ef848e) (w 0x36123800c801f 0x20f2004c2470011 0x91c2b641fb848e 0x9ae123896c84cb))) (q (q (w 0x289a15ac2471365 0x91c4a042d3848e 0xb8e123853685af 0x20c2172c2470ead) (w 0x91c45142e7848e 0xc1e12383448607 0x1eda18ec247146d 0x91c5284335848e)) (q (w 0x70e12381c2868b 0x159a1a8c247108d 0x91c2f5435d848e 0xdc61238a2286d7) (w 0x28ca1e2c247154d 0x91c41243c7848e 0xf86123876a8793 0x20e21dec2470779)))))) (q (q (q (q (q (w 0x91c31343e3848e 0x11461238880886f 0x196a229c2470c8d 0x91c1a74479848e) (w 0x12061238b7e869f 0xe1a24ac2470ad1 0x91c49b4387848e 0x130e1238a248967)) (q (w 0x312a266c24717f5 0x91c38644d7848e 0x13b61238c4c89d3 0x1cd227cc2471421) (w 0x91c573452f848e 0x153e12389b68a6f 0x27fa152c2470549 0x91c5e64559848e))) (q (q (w 0x9d612382748acf 0xc8a15cc2470571 0x91c3d44323848e 0xc9e12383268ad3) (w 0xb7a2b6c2470f1d 0x91c1c742df848e 0x108e1238422871f 0x144a05ac2470169)) (q (w 0x91c5744513848e 0x116e123845a8b23 0x12822c9c2470cdd 0x91c25544a1848e) (w 0x16d6123860a8957 0x12722dcc2470f0d 0x91c4de449d848e 0x74612381d08bd3)))) (q (q (q (w 0x13ca158c2470561 0x91c06144f3848e 0xaa612382a88187 0x4e22f5c2470e45) (w 0x91c14b4139848e 0x16661238598852f 0x54221fc247087d 0x91c3e14151848e)) (q (w 0x182e123874e8bff 0x79220dc2470835 0x91c09641e5848e 0x189e1238b64825b) (w 0x2f20bec24702f9 0x91c10c40bd848e 0x191e12387ce8433 0x8f213cc24704f1))) (q (q (w 0x91c3b1423d848e 0x196e1238b6a8c93 0xbaa195c2470655 0x91c1d842eb848e) (w 0xa8612382a08763 0x1bf20b7c24702dd 0x91c5ce466f848e 0x112612384488d07)) (q (w 0xd821c0c2470701 0x91c0854361848e 0xa9e12382a68217 0x77a1f3c24707cd) (w 0x91c2be41df848e 0x1a3612387ae8afb 0x1baa356c24714dd 0x91c0b346eb848e))))) (q (q (q (q (w 0x91e1b4865682cf 0xf8237ec44b0c65 0x7e2115c2330456 0x107c26c43e18602) (w 0x82416e84450782 0x86c00a420982c6 0x18c07e801b00ea 0x1384055815901ae)) (q (w 0x8242c584d109de 0x560b188a9073e 0x131c28083cf0245 0x111c07e801b00ea) (w 0x13bc411815901ae 0x542b1855d09a2 0x50c344401582c6 0x6d4283859f081e))) (q (q (w 0x1e94344401b8372 0x44609401b8036 0x2ae15a80759296 0x267c20d41238cf6) (w 0xbbc3c44163876a 0x146c17a8607014e 0x31430d4209876a 0x1b0417885d48437)) (q (w 0x38407280dd0b62 0xf061da827885eb 0x173a222c33700e9 0xb2411883510152) (w 0x13661b98788898f 0x216a270c37f0bf1 0xcac3664501859e 0x79c63983628a0f)))) (q (q (q (w 0x43228dc2c90b4a 0x146e164851b10fe 0x236c053822d1425 0xed437785150256) (w 0x173e1b182c50c6a 0x173c303c3730d99 0x122428386ca8b9f 0x1b32283c51b0d7a)) (q (w 0x42b9841d098a 0x103c2bd84d100ca 0x6d40b086890286 0x6fc0dd81bd0372) (w 0x1b2c362866d0d46 0x68c22b84a68003 0x253409689f711ba 0x46c0c283ed08da))) (q (q (w 0x71c1a080010d8e 0x181c28384890d96 0x146c35e83cb0b9e 0x6ee24386c28003) (w 0x1b2c36683730cad 0x412000c0010376 0x8c433986ef0846 0xddc16941bb876a)) (q (w 0xb7c23381cf037b 0x6c02780530b62 0x1b3430d866d02c2 0x1aec01081bb0d8a) (w 0x1b0c24486cb0d46 0x6ee35e86c7091e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123709755899971),(1,46),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,14161666199),(10,18777515898474076006439607502685478926),(11,11143157534889330729002),(12,1062978720179503218),(13,481921996989784078),(14,40047760311273757084720126559883165810),(15,1121523315909451977),(16,16711803015),(17,1121528813870252205),(18,16643711040),(19,279805884528870633537433624608),(20,118211594543239),(21,529902115288971272710203203617),(22,959382729845350548),(25,673463562802440916150704545799),(27,9335174030109896728654),(29,136903962886258),(30,7674777867756701311112),(32,15033630753),(33,9335065932173967745138),(34,995413179554685074),(35,972891879459979297),(38,66801195282514881545879698),(40,34155991763780352531103776),(42,6775032974612055878588697816588305),(44,1062978718636040331),(50,11142342363015744405542),(54,8597119583838906024081),(55,1085494515131949201),(56,1139543211910078497),(57,8782530966338077492384473463119886),(58,127008090284239),(59,29319698112943135964528654),(61,128107803238514),(62,123709487816849),(63,66801084584032741841150098),(68,1277985),(69,995394484165582994),(72,13429720619805338624043),(75,9335174030110903435477),(76,136905305546905),(83,14228750536),(84,1058466323519627465),(85,1121523315238363340),(87,36574175444396339576037408),(88,8523382168583599734931),(89,9187564043226247192749),(90,9335174030111171772494),(93,136355549880457),(94,1013430876330262681),(97,9187564045425673248975),(99,995415378846400626),(100,75264487699076176057335889),(101,127008157278374),(102,119311441690777),(103,9187564043225575850098),(105,15435980858),(106,995413729243439254),(113,7822351843439678726283),(115,83572547919905),(116,66196436693305054948753422),(117,123709286916303),(121,9298280537015010918515),(128,194621209362531),(129,91819019944070),(130,94018043199622),(131,98416089710726),(132,124804368777350),(133,76473192207307015183794383),(134,123709622509772),(135,68010194893611054520688790),(136,64987548258139110620332170),(139,9335174032310597722319),(141,9187564043226246914162),(142,1139543211641471157),(143,15705333875),(145,1121528813870309583),(146,15435751482),(148,896338411952406284201147883550),(150,9187564043223227007144),(155,127006882013353),(156,9187564045424532250829),(157,114363102060679),(159,626472924402985975673557475504),(160,139104932815061),(163,11544125578),(164,15704883371),(165,69823399137573463825432678),(168,8892371096552592826482),(169,1121520016703488160),(177,8892389116448593272946),(178,123709487775768),(179,9335137998015349612658),(183,1121514518407086194),(184,1058466318552809536),(185,12148170866),(186,12013690994),(187,1085496716705767562),(188,1121528812863619241),(189,7969808679346279465096),(190,616566985831266860341619441778),(194,132506252378321),(197,797231703320174735),(199,124259244089458),(204,75264524642109967228846253),(205,8486475169637500330190),(207,9187518997882849403052),(208,977397681265098894),(212,1364634672860545038),(213,1360119526280519694),(214,8377647825138995449960361045000223),(215,86441406191734919298015257),(221,8855423561354374135875),(222,9335174018015067472072),(224,5050914270538354700687120524247155),(225,1139531115939823730),(226,75264635363109005894017224),(227,136904298930380),(230,623997044324473768516387455091),(232,1085495068377948360),(233,75264487744117670493724786),(234,123709622419609),(237,75264635318065312367788238),(238,75264635367604908268863694),(239,76472860098354195905904797),(242,75264155635162102235725938),(244,118210990121095),(245,8892398125847945208020),(247,76171477279255118197964914),(252,1035947225669755014),(253,76171514199766512648708300),(255,134702188298408),(256,827030387648830269847115128846),(257,111225603132089712731619362),(258,76473745654671270729228504),(260,8892389116448727556210),(262,139103993176221),(268,1139534411521564817),(269,6107455547),(270,8855446081008154804368),(273,1837518131225526347),(274,1486246157188956235),(277,75263639108311990523805835),(285,579422437386274564424498511987),(286,1121528813467689120),(288,8855486620552029077654),(290,1753174),(291,139104931954781),(292,12322785372643577421855),(293,1013430876934611147),(301,12322906976431257542726),(304,12322780866295170981919),(306,76171514199764863985320051),(307,1139547611097399374),(309,9335174027361318961352),(310,1085491219147604110),(314,1139543212648177864),(315,14508844018487257410486286),(316,129207784661199),(317,114363102445707),(321,8707921672962785812686),(322,15436316787),(323,34155991687204313848209440),(324,8560329705974331482318),(325,13577312604387052888081),(331,1085496717511106767),(336,76473450461724046782029938),(338,132505379938449),(339,596758131850837821648973447282),(340,1121520013012082833),(341,76472675585871962764017742),(344,626470506219332373586554446000),(346,136903762043084),(348,132506251927705),(349,458071970269077539887304269856),(350,1139534964968824946),(352,118211795902578),(353,279798327561762288056119066655),(354,120410819158130),(355,117112149532786),(356,120410953375858),(358,118211661160562),(359,120410684416114),(361,1139547609688015048),(362,981901281160478835),(363,1085491220020125856),(364,1058470171139219594),(365,101253441057952751914991695),(367,8523382166934332252302),(369,9335174018015335997554),(370,14832836817),(371,121510733349021),(373,123709756219537),(374,1058472919313989746),(376,139103321661585),(378,1139447543726612511),(380,12322825909438941618190),(385,9335174031760506552529),(386,12987016787981637378080),(387,136903761952921),(389,7969961829224621981831),(391,1044962121573015718),(393,1040449725315309682),(395,9187451442237694853270),(396,995409880751382726),(397,139104932700274),(398,8080651300866537078923),(399,1017933926738837618),(400,1117015867252736089),(401,995414828620832910),(403,75264118786712700137881800),(405,9335174024612942643314),(406,14508844018487257410486289),(409,968391028141899890),(410,1040449725315334286),(417,199027308986435),(418,120410416431246),(422,136904701452441),(423,9335137998565104918673),(424,1139531116342493384),(426,10470228001),(428,127558852591785),(429,1035947775424421919),(430,139102919475400),(432,8080619774019407945867),(437,71032915275520298536501362),(440,9335092953221707718855),(445,76473450461719648668385394),(448,9187564039927443488925),(449,124258908258418),(451,1121520016233332893),(453,136904768675993),(454,1008886590141939745),(455,9335137998014544224463),(459,127008023134343),(460,139103388999794),(461,139104932790453),(465,139102986608754),(472,1013430326977429618),(473,118211795427475),(474,129208120270962),(475,15705358563),(476,15436898419),(477,123709756276893),(478,121510196502728),(480,1058472920723611762),(481,8265073670418691309601),(482,123709286916241),(483,1085491220020134100),(484,132505379938511),(491,9187518998982965002393),(496,1035947225468428422),(497,1085495068646342832),(499,76470461755878146359566473),(500,4021867640762111950914),(501,1621361843598311496),(507,34155991763778153507848224),(509,71335294367430789385797746),(510,1139547609016713330),(511,117657945956491),(512,9187564043226314367183),(513,1117024664621220008),(518,109411771653779054783848495),(522,581900130225930512271197724686),(523,9298240006262598221958),(525,1058472920589369458),(528,8486470661086043594866),(532,9335174030110903509197),(537,1121528812594897041),(539,1139531115670888562),(540,1139547611030438069),(541,9298244509318241820880),(542,1135039063399170220),(543,1013428124397052049),(544,1013430326641533073),(546,1121523315909517519),(548,75264524642104469267742834),(549,1139547611097038878),(550,1058466322848489614),(551,16913465459),(552,16980320465),(553,9335174027361318928498),(554,1139547611030405301),(555,134705409843314),(556,134705409581170),(557,9335174025161289031864),(558,594281042329920592506843742322),(559,134155586912370),(560,134155586650226),(561,134154512908402),(562,1062978720179241074),(564,139104933027954),(565,136905641074802),(566,1121528813870030962),(567,139103322153074),(568,139104664068210),(569,118761685827751),(572,1139547607271710834),(573,1117015867454496920),(574,1117027413601452147),(575,1080987069696835665),(576,9187491980133442781341),(577,9298276030114096889970),(584,1116976276981882910),(586,123709823328401),(588,11142914397690499817514),(589,14362239040),(590,616566985831266862540575596744),(592,76473745650164372164190415),(593,139103053611165),(597,9187455941986816770182),(600,16643940416),(601,98967590625448),(605,1103501769634365555),(606,120410953302130),(607,124259512524914),(608,1085466478122246202),(609,120410080870557),(610,1139547610761887858),(611,9335110967620418527346),(612,23879015370789649801011222),(613,27448344610),(614,1085484072322023622),(615,3514655),(616,3547439),(617,1139540463198052466),(618,1008923428546789520),(619,9187491979034602627275),(620,1139534415481462898),(622,9187491979034468393074),(623,124806650757288),(624,139103053766723),(625,9187491977384999256209),(626,12322933991431280402446),(627,3383583),(628,120410952851570),(630,1058466322848481478),(631,3547423),(632,136904768757913),(633,1121523865665241272),(634,123154966519841),(635,113813212414094),(636,9335038907827156017351),(637,1139547609419415666),(638,1139543211977072800),(639,8043753311868605218931),(640,1058466322848047218),(641,3350823),(642,2629935),(644,3481903),(646,34155991687194967395319822),(647,139102919516373),(648,9187564043225643262066),(649,8302025745498273095825),(650,80273610948675),(652,9187564043226247241842),(653,1040455223679311986),(654,3547457),(655,3219811),(656,1139539913509396685),(657,1765477032278147158),(658,540489686490611746),(659,1837534626316075094),(660,1058470170803470504),(661,15052993570294320398402),(662,139102919065757),(663,69823546729544850863652978),(664,139104597450987),(665,3187019),(667,1013431426757615773),(669,3481935),(670,3514703),(672,1058473471284658290),(673,1053962164874338334),(674,124259646742642),(675,91282754871937933362118670),(676,3449175),(677,124259109585010),(678,10470162465),(679,123709890822301),(680,1022603762376443580140264611857),(681,1013428127618302105),(682,80273610948638),(684,139104597270728),(685,1085494518219423945),(687,279807093454708262015361998880),(688,127008761307271),(690,1035908187906162790),(691,75264155635160452833616006),(692,1013428127618662560),(694,116562259992721),(695,1013429227600052344),(696,1139547610090717298),(698,9187564045425673175154),(702,123709554925713),(704,623997044287575774020696080499),(706,136354878717985),(707,1080944184179867760),(708,139104932954226),(710,98967590600860),(711,1116972981198831736),(712,98967590600871),(713,986403230782185611),(714,8486488679886492393677),(715,8523377665534265466995),(716,626464158805286995980201558130),(717,109416679050661412314103857),(718,139104395952333),(719,3416427),(720,3383659),(722,986407080079966322),(724,120960977576075),(725,1135044009322422387),(730,1067469673812541582),(732,9335174016363585175666),(736,981902930294153331),(737,1117010367413059752),(739,9003029041347177382002),(741,136903694655602),(742,124259378307186),(748,11142189231282564972561),(752,9187460451637516640371),(753,120960977100914),(754,76171182131349938308202610),(756,1139543211104600221),(757,986402131270672523),(760,1099007517198327922),(761,1017937225139748978),(762,1139547610090455154),(766,15436791964),(767,76473745564587181741637746),(769,71032952232058840738758770),(773,76171514199764863985188979),(777,120960977608909),(778,1139543210903052318),(783,15436791838),(787,1013430876934668495),(791,1139547061341233267),(794,129207382007947),(795,127558852665479),(797,80273610948666),(799,80273610948672),(800,1139547610493157490),(802,927821796849270862),(803,1139534414810308722),(804,1058466323519627468),(806,981864992377716826),(808,1008886590141939808),(809,1116976274834137118),(811,139104932823154),(813,1121528813467697312),(814,1117016417478860920),(815,136904365744242),(817,70730683825120790760251596),(818,8338910223695174844530),(819,138548264124550),(820,9298244509318241714379),(823,8523409193480435769459),(824,1139542661952921712),(825,1058472919582457970),(826,1121523315976560841),(827,16644751475),(828,69521389070625237620080840),(830,15436791923),(831,1058460275534078091),(832,16644882547),(833,139104396075184),(834,139103053766856),(838,69823768090473735042678898),(842,126457662562382),(846,75264155639667351533183090),(851,136353267212366),(852,119856431841313),(854,1013428677307007133),(858,1116976274834145337),(868,76473745650164369412382834),(871,136353804828750),(873,8264825958692135903289),(875,927840490828922958),(876,1139537164260491366),(879,15034187809),(882,136354073329754),(883,120410952876146),(884,136354475212833),(885,64987289796530653948436616),(886,124259243548786),(887,124259511984242),(889,1008919572671488015),(890,569518312461471699435135221875),(891,16913318102),(894,136905372303390),(898,1080977167783157775),(906,120960977641586),(910,1139547610694393970),(912,1080980472493310064),(914,1080977166776803392),(916,1080917242319331386),(921,9187537018878160076914),(924,1080992560945946667),(925,76171514199764863649734771),(928,1053960524197421170),(931,76473745587107379573063794),(932,1139547610493419634),(934,1139547611097473138),(936,123709890469918),(937,76473745654662473360932978),(938,12322934001327489499206),(940,136905574064281),(941,16644882646),(942,2629919),(943,126458467762207),(944,1058473471284396146),(946,871584749913088801011032358944),(948,94017909022854),(950,19647110820264355939139598),(951,981904029939548275),(953,3383599),(954,12986944725439260139551),(955,2892063),(956,1121520566325100658),(957,986405979695497331),(958,1080943081916342302),(959,1139547609419292786),(960,8634004010904221769771),(962,8043465011113440305175),(964,120960977657970),(969,120960977592459),(970,11806425149669892284448),(971,2482463),(972,123151745507387),(973,123159932829755),(974,130875075059018910893596686),(975,15436791929),(976,995413728974946418),(977,990909026748571801),(978,11142315338119512449038),(979,1360215733547810830),(981,13577312604387119996975),(982,118211527385238),(984,123709890977856),(985,121502478057536),(986,1139543212648366288),(988,85772108505145),(990,139102986346610),(991,139102516387954),(992,3514721),(994,1085491219751575712),(995,9298280541962477576307),(996,1085491220020134095),(997,8338896712343852466290),(998,1040449725382910154),(1000,8302030246898272804978),(1001,139102919450829),(1002,34154552733070276633559054),(1005,1139547611097047154),(1006,16913465558),(1008,1085497268072366281),(1010,136354475982944),(1011,14315123807345938333762),(1012,16644751418),(1013,16644751390),(1014,1753209),(1015,1589797059895279630),(1016,120411020517523),(1021,139103322202322),(1022,3383631),(1023,76473450479738995382894798),(1024,1121528812259319953),(1025,1135044010933280880),(1028,1035951624186191974),(1030,936862535235272838),(1031,8634058125577939419334),(1035,8855450584058294812829),(1036,132505111175335),(1041,3481969),(1044,1040445877024571527),(1045,11806208971939372072977),(1047,34156139369243293977493518),(1049,101716705247376),(1050,9298244509318241452204),(1051,450396248902615046),(1053,136355146301483),(1056,129207784038539),(1057,1139532216458133582),(1058,1139544862318485724),(1060,139102919475357),(1062,10551893420373096783894),(1064,139102986608851),(1067,16980344941),(1069,129207314825423),(1072,131951059542065),(1077,1013428127551529110),(1079,1040449725315760270),(1083,1085485721589465289),(1084,129207717552333),(1085,118211594494102),(1087,14698561741),(1096,58828167438379),(1100,136903694032953),(1104,123709555318944),(1107,119310837670039),(1110,139103993290957),(1113,1058466322915647686),(1116,86441406191725022686732313),(1117,127007620407462),(1118,8671005660219488985293),(1121,1121528813870252208),(1123,8892375597952793968813),(1124,1121531012893655225),(1126,1040449725517127830),(1127,936862535235461264),(1128,139104932823221),(1129,1139539913509298381),(1131,29319698112943136233275424),(1132,9298240006267967611082),(1133,127008761258150),(1134,132506655146153),(1145,118761685926023),(1148,9335137988668561154249),(1151,9150666051479267909830),(1154,111225344855148633803726895),(1156,1121520017039089872),(1157,15906595021),(1158,136905574113449),(1161,136904701657257),(1164,8560329705974331457736),(1167,1121530463808970968),(1173,1139534415481405600),(1177,75263897389754469116870841),(1185,1121530461929537689),(1186,8707921672962785788108),(1190,1121528814205984976),(1191,127000640020519),(1200,9298244509318174744777),(1203,130306893635789),(1207,1121523315238314134),(1210,75264192600716640591208646),(1215,129207382008015),(1216,14765744203),(1218,75264192600716640591208649),(1220,118211594018951),(1229,1121523866068074712),(1230,1085494518957662409),(1232,15089733922307694649350),(1233,139104396075228),(1237,1139539912234213546),(1238,1121523315976626377),(1239,65289927079803932852248712),(1240,1117019157935169569),(1242,1040450275608436886),(1245,132506990485703),(1247,127008090284167),(1249,8560329705974532849870),(1255,139103993299117),(1259,139103993299149),(1260,1121528813870399704),(1262,136905372663977),(1263,136904701575337),(1265,139104932921525),(1269,14765236257),(1271,11142761224169368928294),(1273,8265136755452319170704),(1274,9298244509318174679241),(1275,130306826453197),(1276,10537304157),(1280,75264524637605818181296335),(1283,1013430876330262673),(1284,1044962122311327951),(1287,139102986313901),(1289,129207784521866),(1290,9335174029561080512725),(1302,1058470171206344843),(1303,1040445877025063113),(1308,1044962121640239302),(1309,1139533865859899488),(1310,8265082710607321956496),(1311,98416425255046),(1316,1040455773166289031),(1319,1040455773166624934),(1324,1080943079298834479),(1327,1630414672719790122),(1329,128107534688406),(1330,139104395944141),(1334,1121528813870399654),(1337,1040450824827379878),(1340,129207784546474),(1342,113259361722383),(1343,13577312602188029493265),(1344,15033565217),(1345,1085496717980573866),(1348,12322934001327489499150),(1349,113253993013263),(1351,98967590600762),(1352,98967590600734),(1353,98967590600768),(1355,8523413693231168536710),(1358,995415378779332754),(1359,1139543212648366256),(1364,1139544861982810317),(1366,932325396946477086),(1367,12987016787981905813536),(1372,1121528814205984944),(1373,129208119345182),(1374,15771574302),(1375,65894353330339971014918343),(1376,8634058125027780444298),(1378,16913219615),(1380,1008925627905581208),(1383,79170944360464),(1387,9150666051479267508390),(1389,129758144512172),(1390,14631010335),(1391,1116991675178483832),(1393,139104395952301),(1403,1044962121572728967),(1404,136903225057464),(1407,1080943078694838302),(1408,127001244287006),(1409,136904432885932),(1411,10551929462364255281166),(1412,138553095315487),(1418,117657945194519),(1419,139103322218696),(1420,1035926881885814886),(1421,24181431311148993462222862),(1422,1785920),(1429,123159932829727),(1435,131951059410991),(1436,981863887563644944),(1437,91277662967081893609422882),(1439,1040445877024596103),(1440,1044962121640239305),(1442,1121530463808970936),(1444,127008760971369),(1445,58),(1449,1139543212648259741),(1455,1121528813870317752),(1459,15033663521),(1460,1085496716772851885),(1462,1117019166055292959),(1463,1085494517749383337),(1465,1121528814205984849),(1467,12322861933837510909966),(1468,14351864159359312584710),(1469,3689646084755191750662),(1475,1085497268072161446),(1476,1360184397399375886),(1477,745503),(1484,1053967118582825098),(1489,123159127375905),(1490,16644882462),(1491,1139543211574141085),(1492,1080962878159519856),(1493,7674750846159474008206),(1495,14630256671),(1496,9335174030110903369933),(1501,91282533384915406173888526),(1502,113253590360079),(1504,1786012),(1505,126458468679770),(1506,136354072559647),(1508,2064602),(1509,83569393541151),(1513,981883686357368922),(1514,1116976276310319127),(1515,131948912271391),(1517,1080949678986109007),(1519,1080983764853022751),(1520,131956025983007),(1521,1116976276981882938),(1522,86446239810629487265308694),(1523,119860592492575),(1525,136355549724784),(1528,120960910000159),(1529,8523413693781259894935),(1531,131956831314032),(1534,16913236116),(1537,124808999395466),(1540,1135039054002921551),(1544,14631419982),(1546,1035947767908229151),(1547,16376365274),(1549,74961924184764789455667320),(1553,127008761061545),(1554,14362239006),(1559,15089733908563597926423),(1562,16912228385),(1564,1139537164394782822),(1569,648571678091763770),(1570,120410617389120),(1572,123314123386405014953541657),(1575,1134986275296911391),(1576,990880438909304976),(1578,138553566404827),(1579,15101305051),(1585,1085494518286573769),(1588,1013431426891784399),(1590,70730683838633239379574991),(1593,123709890977992),(1595,75264524642109967430238414),(1603,534854175943384603354314457224),(1604,118761685377159),(1605,264946674421302480245042307086),(1608,128657893703713),(1613,123159932780577),(1615,8855419053355559501905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3420e84e10989 0x14e42cf81b90812 0x6d400086c10eaa 0xb143bc41bf8366) (w 0x4ac46d80a70683 0x14a411682370a2a 0xed437789130cbe 0x1b0c0dd81bf0d8a)) (q (w 0x1af4244848f0d96 0x13841b141bb8d8e 0x6ec0dfc2c90d9a 0x6fc24486bc8377) (w 0x27742e584de86ef 0x58c153440996d2 0x27da211c575054f 0x253428a8307059e))) (q (q (w 0x25413987930baa 0xe7417f877506d2 0x1a8c07281b7062a 0x15dc2a480010d82) (w 0x98435d80210f82 0x50c20785790a7a 0x1b0c21186c50d12 0x6ec0df86bd091e)) (q (w 0x6d40d9866d0372 0x61bb86cb0c36 0x14444ee83c90891 0x14f413086bb0002) (w 0x1b140a1840f0af2 0x1a2424786c30846 0x186c1bb86cb0cda 0x6cc0dd81bf0d7a)))) (q (q (q (w 0x1afa000c1b9036a 0x634480010436 0x6de000848b0d85 0x1f3405485930a29) (w 0x8403a886f0162 0x121424686cb0d7a 0x1afc11881b70002 0x4442d40a98436)) (q (w 0x1a2410d86bf0152 0x8b408883628153 0x25bc26182e7046e 0x1b2c35e86bf0bf2) (w 0x1214246808f018a 0x1a2405486bb0992 0x39400081b50366 0x6dc36086a30c36))) (q (q (w 0x1d417287cc8153 0x6ee24680008373 0xc7435f80c50d11 0x28c03a81ed0a2a) (w 0x186c00881bb0d7a 0x2a408f81b70ac2 0x58400d41bf8002 0x1214365401b8d46)) (q (w 0x6c36384010437 0x6dc3628335009e 0x1af217fc001023e 0x40df82ff091a) (w 0x2e2455c41bf8152 0xd0c536841d0242 0x1b2c268859f0d8e 0x121429f85390036))))) (q (q (q (q (w 0x6fc35d826100b6 0x6cc05486c5023e 0x6dc30d8001036a 0xcdc087401b8cda) (w 0x1b2c35e8365057e 0x1214246837506c6 0x1a2406286bf0bf2 0x6c00084c9011e)) (q (w 0x2a630d81b50366 0x7b403a832f0341 0x1d419b821a821f 0x2a435d81bb0d7a) (w 0x186a000c01b0002 0x436686a305ea 0x1db2000c1b70cda 0x69402085dd012a))) (q (q (w 0xbb200dc623032e 0xb1c3bc40a98256 0xed40c683828343 0x6342a541b385da) (w 0xb420dac2ed076a 0x106c0d981b508e6 0x2c17683b514f2 0x100c0e485e48367)) (q (w 0x197c1cc854b03d6 0x12400c852902e6 0x150409983b50366 0x2b7455d41b385da) (w 0x46424184b70712 0x284c0a381750826 0xbb405483b50206 0xef412541198366)))) (q (q (q (w 0x11841c180a7093e 0xed41f98733031a 0x150417681190266 0x152c0ba81028233) (w 0xe442be880c8267 0x3ac2e38627095e 0x29e411c841b0d1a 0x4cc08c84650ce6)) (q (w 0xed417680a90366 0x13cc21681ee8233 0x1194093818303fe 0xed453c80a711b6) (w 0x171c005866505a2 0x78c10781e70472 0xed453c8673014e 0x17c425441338232))) (q (q (w 0x4cc53c841b08d6 0x8d43014183876a 0x2b5c201802f0206 0xbe1da843d0226) (w 0x1f2411c800503e9 0x119416382c1005e 0x46453c841b0ce6 0xed409985450396)) (q (w 0x23740ff41b38306 0x117c099854b1506 0x2b5a0dac1b3076a 0xbc089830d0322) (w 0x19cc23281b5087a 0x72c08c8a790836 0x60c1da81330a96 0x98c2f941838366)))))) (q (q (q (q (q (w 0x19cc0c1800b0472 0xed4099811914f2 0xed409985450746 0x82c1d180a68267) (w 0x31c2e34183874a 0x60e0c18545095e 0x78c0538b170745 0x10ac20d83b50306)) (q (w 0x3ac14141838232 0x6d61808abe8367 0x6de0f18229014d 0x640db83fb096d) (w 0x60e08c818309a6 0x7bc484849f0c05 0x4641da81b508be 0x7240dac3a50306))) (q (q (w 0x6cc0db894507f6 0x6ce00c8119076a 0x15144a282630749 0x640d981cf0b9a) (w 0x17ca0d9c119076a 0x63c00e41b7876a 0x15142f287c9036e 0xed40e581cf0b9a)) (q (w 0x4cc0d984130306 0x5cc0938528803b 0x6d20dbc3b50ec2 0x6cc053825504a6) (w 0x2c0a341b5803a 0x171c09781ff0cca 0x83c0f385e507c6 0x4641da81c911b6)))) (q (q (q (w 0x6cc0a784130306 0xb6208cc01d0266 0xed40538253145a 0x740d98119036a) (w 0x4660008c2e803b 0x195a099c3c51211 0x277c5494147818e 0x10b421582b50736)) (q (w 0x1a1425b414f8d72 0x60e0ac8121170e 0x183a0d9c27301d1 0x8b405341b585ce) (w 0x4ac06582bf0986 0x29a0ddc9bf072e 0x36c30c41bf857e 0x39e07385d30b5e))) (q (q (w 0x17120f5c0a30161 0x37c06d871900fa 0x26d206dc6330c1e 0x2a206fc0a70836) (w 0x9344eb40a983e6 0xaf406f842b0032 0x1f2c0f741f3876a 0x7d61da800b059a)) (q (w 0x106c06f82c10619 0x29f420a8be081bf 0x4f4035847f166e 0x120c00681b71846) (w 0xc1da8841003a 0x5fc5fe413d9576 0x4f40b9846102ff 0x94c51687a1084e))))) (q (q (q (q (w 0x41402481450032 0x37c53c80a903ea 0x197c0064019876a 0x29e40a283b51226) (w 0x7cc00c83b501be 0x6437681048033 0xed406f8a790152 0x1ffc4d140198dce)) (q (w 0x2a60eb88d68093 0x37e29f82f90741 0x91418f86ed020d 0xc3a082c48f0916) (w 0x15b433f413d94c6 0x174086821c82e7 0x6de13882690612 0x1d120f9c6570e89))) (q (q (w 0xb3c0ba846308d2 0x1d120fac4e917d6 0x123437882cb1092 0x2ea20fac60903ea) (w 0xd242a741ff939e 0x2f607780bd0d5a 0x83e2b483850751 0x1b242fa83d50c81)) (q (w 0x43f3421b832a 0x8e6000852a843b 0x20da125c0011341 0x45bc42558002) (w 0x9c600083e884c7 0x3122039c00100e5 0x40d642838002 0xb060008b7a835b)))) (q (q (q (w 0x1d12000c0010029 0x13454e40158656 0xb461c0865a809b 0x5f217ac29b0941) (w 0x1dbc466417d8536 0x14c00042f980ea 0x16bc35886190d56 0xbfe2f5860e8003)) (q (w 0xb14266837103c6 0x1bda187c23306ce 0x12f418785fd06fe 0x2187c23306ca) (w 0x1740b885af051a 0x8cc355866b068a 0xd92000c30f0d66 0x1a20b8c2330f62))) (q (q (w 0xf0c2b685eb0422 0x2a045e580890056 0x5c4355800101b2 0x12f400580050c32) (w 0x61198367058a 0x1041e1856d1755 0x2242f5837509ea 0x16005800501b2)) (q (w 0x12c035814d0291 0x15b40b980e30422 0xd12015c23300ba 0xa342d6404b8466) (w 0xe7c09087ee80d7 0x78c13482731176 0x218400187190dee 0xdfc015804b009e))))))) (q (q (q (q (q (q (w 0x141878369097a 0xd941b382c50002 0x1ee4306402b8466 0x321c09086090faa) (w 0x85410b88bb0e92 0x17f40f1826905ca 0x3e4005804f0006 0xac1c9804b00ba)) (q (w 0xc3c00884bd0392 0xd9c1628001000a 0xbfa000c23306ca 0xd9462b8001086e) (w 0xbdc3bd40018466 0x1600082330016 0x18642d3815f0f4d 0x21dc17f402b8006))) (q (q (w 0x161198005048a 0x6da025c48b0e6d 0x8cc1b081c903c2 0x3e63d6826880bb) (w 0x17400885eb03c2 0x8cc005877b0466 0x16002860f0002 0x4434284f901f1)) (q (w 0x1dec1b383650a1e 0x1400082330016 0x1626582388003 0x5da02ec15f0bb1) (w 0x166148842700b2 0x1ff40ac83d104bd 0x3e62c5858309a2 0xf3c1e681a902b1)))) (q (q (q (w 0x1b8a07cc0f9088e 0x1dfc1204149909a 0x2244358414d8e92 0x65c0d8815502e3) (w 0x158c253851d09a2 0xfdc1d083e5079e 0x1a1c072861682ab 0x5de26f852882e7)) (q (w 0x19220d4c27d01d1 0x14920d8c07508f6 0x6de2ab8305040e 0x1e5208ec4a30239) (w 0x5a45b74207832e 0x6de0db844682d3 0x2414192832904e1 0x158c2c58305073e))) (q (q (w 0x9f402d816100e6 0x8ce0958a488423 0x29a11cc53701a1 0x8bc261424183ce) (w 0xa4603f80d084e3 0x1a217fc2811915 0xc3e06c80391912 0x36418783ab1501)) (q (w 0x2622023c0d9008e 0x1a4003805f0522 0x2d9c06680d90072 0x1a602383391502) (w 0xd520b9c1730d21 0x11c03480410472 0x153c1d3404781b2 0x39c540854d0672))))) (q (q (q (q (w 0x1a6023821701b2 0x85e020807d06a9 0x36a01cc0690072 0x5941e2832f03be) (w 0x11c06c835501ce 0x153c026830a80d3 0x21c07583a706ea 0x27c05b8047000e)) (q (w 0xe406c80690672 0x77c04583a683bf 0x27c19c817b016e 0xe400380d900d2) (w 0x29c03f86df00d3 0x15b400381e911e6 0x36404f80b7010e 0x2a045b380410072))) (q (q (w 0x1b7a003c04700d2 0x1a4003804705ca 0xe661a8718800f 0x11e5b380d90a5a) (w 0x1a6023837513d5 0xd542a682f10c1d 0x11e023806980d2 0x10fa03fc0d90755)) (q (w 0x2b3a045c08901b2 0x22c02386a901c2 0x27c3a883a6813f 0x39c2a6833901b2) (w 0x22e0238b1d0116 0x12ec0e78845055d 0xf9c4d7409f85aa 0x27e04f8018816f)))) (q (q (q (w 0x27c64882db04b5 0xc0401c84a3016e 0x2d9c13980d9056e 0x2e8c0238c9b1502) (w 0x82c00381f703ae 0x27e04580410142 0x28404f80d50dbd 0xe204fc08b0082)) (q (w 0x33412982e5096e 0xc2205bc08b0082 0x1b7a016c0d9005a 0x22c05b8309009a) (w 0xb2026c047013e 0x2dc5b3804d010e 0xb60458041013e 0x2dc016809b0621))) (q (q (w 0xb60458041013e 0x13630c8047175d 0x1d44d88a150071 0x15b4066804d0f32) (w 0x5cc64d8293053e 0xb402380411502 0x3ac2a787a2809b 0xa7414a80e70a9a)) (q (w 0xb606c802d009a 0x36407385531501 0x1fe016807e809b 0x1612043c4a30071) (w 0xb34186408b80fe 0x22c19c8584813f 0x136016804d042e 0x1040b2820f01b5)))))) (q (q (q (q (q (w 0xf401f80868117 0x2a045b3804101b2 0xe3404d809e807b 0xcfc00380c7007a) (w 0x27e06c81530082 0x2e421981a7001d 0xcfc04d80830766 0x3c01e838c801f)) (q (w 0x178425185811002 0xcfc5408b67000e 0x27c06c81530082 0x1bac05086f4801f) (w 0x3c33c81c9007e 0x2a045b38007013e 0x3640a98041067e 0x54c5b3804701a2))) (q (q (w 0x1e02680d9005a 0x2d9c0638597010d 0x1c03a807f008e 0x3e0d283d6800f) (w 0x1e03f80070dbd 0x2d9c19e80870dbd 0xb404580070672 0x784053400781b2)) (q (w 0xf621584c4805b 0x14ba023c42f014d 0x13615a81e50396 0xb4a002c36d0009) (w 0x1a1203fc4b7086a 0x21e32b874907e6 0x22e277884d0005 0x137a024c3b50091)))) (q (q (q (w 0xe7204dc7bd15c6 0x764292409f8eee 0x2e61f28026816f 0x56a06ac0c502e5) (w 0x2a5a06dc0ff01fa 0x155c06f415b8012 0x1da0bdc4e709de 0x5aa03bc2fb05fa)) (q (w 0x14c41a7847d022a 0x456212862f0d06 0x166a0d3c4851789 0x14fc29c80730b3e) (w 0xebc1ac81d704c2 0x2b8c54788dd07e2 0x1a6406382210f7a 0x31434986390fd2))) (q (q (w 0x964024800300b6 0x12606a8ac5034e 0x12dc21787bf014d 0x2f4c1f8835903ce) (w 0x96406387bd15c6 0x69c02486e50e12 0x121434f404995ba 0x19da0e7c0c501ab)) (q (w 0xcbc1bd41d9800e 0x1fa435081df8542 0x7860628049039e 0x121437281df0e11) (w 0x1260f080490e0e 0x2f9a0f0cb170749 0xfc41ac41e58092 0x2b8c3de8a8e83cf))))) (q (q (q (q (w 0x73c0a881ed03ce 0x198a0e7c7e903ca 0x40c52741e58b3a 0x58c22881e483d3) (w 0x203a0a8c07502a2 0x3140e741e58632 0x1c1a0e7c0c50d42 0x1b920fbc1cf090a)) (q (w 0x73c36881f702a2 0x1260e787090092 0x9f40e7c0af0005 0x82e078821883ef) (w 0x1a82107c04917c1 0x85e2d685d105e2 0x1aa42ed82f10e11 0x1a7c0fb86908433))) (q (q (w 0x9f40db42218d16 0x8860628220836f 0x1c1c37c8c9f039d 0x73e10780490442) (w 0x1c2453f820b0b6d 0xb0c2c58add092e 0x58402d814300e6 0x1a3c38387010006)) (q (w 0x2e2c32586fb0da2 0x69c0e7801d041e 0x16b402f863a839f 0x9cc146826f04f6) (w 0x7b41898003015e 0x31434f86910fd2 0x73c0d3804917c2 0x484047845c8417)))) (q (q (q (w 0x1ad43ea81610eda 0x43c19c804f0006 0x2f5c06287e900ea 0x73c0d380490416) (w 0x16dc02f864c8417 0x9cc146827b04de 0x297a02fc003015e 0x3ac03987cd0af6)) (q (w 0x1be4087832f009e 0xc0b0814300be 0x23fc1d783b50e02 0x1b9403a81ed0626) (w 0x1bec34787070e06 0x69c024820b0c96 0x5ca024cbaf039e 0x12406e80e1042e))) (q (q (w 0x86464d405f818a 0x2ebc02480dd00be 0x18345a9874a8093 0x180202fc049090a) (w 0x160c0db40dd96a6 0x6ec165858e81c3 0xdfc33b863506c6 0x4c12a40eb8c1a)) (q (w 0x18241bf86350b0e 0x7d438f86590182 0x7dc06a805f0092 0x113c353804901d6) (w 0x17c242871680bf 0x87c29f8a8880bf 0x3060b0841500e6 0x91424481670e95)))))))) (q (q (q (q (q (q (q (w 0x35602f80490412 0x19843a1827d0181 0x14ba060c05b0e4e 0x148420d87ed057a) (w 0x7ba075c049076a 0x1fb41da82c9031e 0x12400180c101d6 0x30606a805f076a)) (q (w 0x17c02481670e31 0x1b4c3b640d58182 0x1f9400c808f0142 0x1c5c001805b02c2) (w 0x17c06080d50e26 0x64403d87608183 0x661da8019063e 0x17c06080490d9e))) (q (q (w 0x7b419e84ec80bf 0x12433b81b100ea 0x1a144bf407b80be 0x17c03d83c08183) (w 0x1ee258805f8092 0x12400c80250489 0x306a02fc07b00be 0x8b411b856f0fe2)) (q (w 0xd9432e804880f7 0x1214024805f00f6 0x12fc1e3407b8cee 0xa9c0b383b518aa) (w 0x12402f807b0032 0xa2410a81c281ab 0xdcc290841b074a 0x7ba075c019076a)))) (q (q (q (w 0xed41b788d9008a 0xbc0898ada808b 0x4ac17688db15ae 0x645098417045a) (w 0x11431a83b50dde 0x6437780d501d6 0x1ec1da804900be 0xbe1da84be8033)) (q (w 0x29c1d282150511 0xed41b985210836 0x31cc6348a2e808b 0x17c00c823112fe) (w 0x1c3f240198092 0x1ee00c805f81ca 0x3560f1829904d1 0x3962a682eb06a9))) (q (q (w 0x313a075c1d90031 0x1ec003802f008a 0x11607580490032 0xf141d6887906d5) (w 0x1c06c802f008a 0x6403d80e506ea 0xdd44bf80eb0092 0x64024807b01ca)) (q (w 0x11600387ec805f 0x6600c802f0d6e 0x113a017c4850c19 0xbe024802f06fe) (w 0x214411d899d014d 0x47c0248a6506c6 0x1ee017860f0032 0x164400482bf152d))))) (q (q (q (q (w 0x8ea004c11d014e 0xd8c00481cb133a 0x2608f8a6515c6 0x3961b18271037d) (w 0x47c46e8009089d 0x12400c802f00f6 0x29940df83628013 0x3843b98156805f)) (q (w 0x1d0c41d805b02c2 0xc33086e10e2e 0x641e5848500f7 0x2625881d90012) (w 0x15842c781eb0ced 0x640248001023e 0x293c0f5810281d7 0x3aa089c5610002))) (q (q (w 0x2600480eb890a 0x55e164855b06b9 0x57420580730af5 0x79c25b82b1083a) (w 0xdfc38a809b07e2 0xc41d805b0c1a 0x1b8439e86610e4e 0x24374874b075e)) (q (w 0x2b8a0b3c0490032 0x170c21887e10d0a 0x18320b9c8dd0732 0x1d2c1cc8adf174e) (w 0x124004816711ba 0x6437483cb00f6 0x44c60188cc80f7 0x79a0b3c0010592)))) (q (q (q (w 0x178c04d858f03e2 0x63e000860d06fe 0x163a0c8c0490e96 0x69e00086ef0ac2) (w 0x15ec1258223081d 0xc8401341b180e6 0x20a40188273013a 0xc631b83e503e2)) (q (w 0x13c417841f0361 0x18dc1f280bb0062 0x178c2c78b990026 0x20ec0b0874b06fe) (w 0x6443a1860d0006 0x40b381a7075e 0x1241ab807b04b2 0x1ba433087270012))) (q (q (w 0x6439e87170d3e 0xc61bf87888027 0x2f8c1ce808b0ac5 0x1e2404780a106d2) (w 0x243f4868b0dce 0xa03dc6910092 0x1a2c16480e9177a 0x240ab860e8117)) (q (w 0x23c373409d8092 0xc5404f884c8177 0xdf443d852f011e 0xd8c1b482e706f2) (w 0x2124371409f8592 0xb2404e8003013e 0x1c6204ec0090092 0x24024809d02ae)))))) (q (q (q (q (q (w 0x27e009809d8fda 0x17ec02d8bdb01d1 0x1fb4164803102af 0x5220c8c0490006) (w 0x2843b2856309de 0xda4173887b011e 0x914164815706c6 0x1240c880030912)) (q (w 0x52604f80130012 0x58413b80bb0fc9 0x1c4c00186f30286 0x1ec04f81490e22) (w 0x17c00480190092 0x3f4032865880bf 0x1ee0b387ec80cb 0x4c024800900be))) (q (q (w 0x4c04e86b68027 0x3a4164824480bf 0x2402f8725004a 0x2a2c35286ab0092) (w 0x1adc02280130cd6 0x124004807b0026 0x1d2a004c0130d6e 0x47c4ce8c73005e)) (q (w 0x1d2a009c4850cee 0x1cc2c5820310ae 0x183402d81610cde 0x198400987430006) (w 0x121433b86a70e4e 0x6400480490796 0x32c1a940138962 0x183404d82b9024e)))) (q (q (q (w 0xf1c122848902e6 0x241b9871503be 0x1832012c0490026 0x9141a984890572) (w 0xec463983c70f12 0x2400c802512c2 0xeea012c0490026 0x9dc3068bd501de)) (q (w 0x122402d81611076 0x136412286cf17d6 0x4c00480190006 0x1f72012c0250092) (w 0x4c00480250a36 0x146c3f640258092 0x12400980250d6e 0x1a402440138012))) (q (q (w 0x3ac009c0130012 0x12240c781a6804b 0x4c0128167048a 0x59c3ee402f8092) (w 0xae438a8352808b 0x31cc3e481670c1e 0x9400c802f12c2 0x6600980090092)) (q (w 0xd4c0f188cf14e5 0x202017c0bd0882 0x64c0c6810308ae 0x78c5398b3f11fe) (w 0x29c23880f5011a 0xd9411384b503aa 0x10c495846f005e 0x400483730c8e))))) (q (q (q (q (w 0x124012801302ce 0x11400940098032 0x260048049004a 0x36405e8a0701cd) (w 0x6600486808027 0x2eba012c0930581 0x2db45a5402f86ca 0x1e243ad40438012)) (q (w 0x1163a5860d06fe 0x121c16486d90e6d 0x212430040498f3e 0xdcc51d405f8ff6) (w 0x10c024804480d3 0xc7a004c0190012 0x41648029020e 0x170413a40198dde))) (q (q (w 0x12341228ac50f6a 0xa92014c00907da 0x10943da830308ea 0x247c1798bf08087) (w 0x16ac30582a50662 0x25c05340458012 0x34456e4049856a 0x2ec4128838b01f6)) (q (w 0x241f689ad0092 0x230c4198b5e8093 0xfb4144819918ee 0x230c40c816a80f7) (w 0x124562408d8046 0x24014811f00f6 0x5a44f1812c8093 0x25a049c3ed0046)))) (q (q (q (w 0x24c15282890662 0x5fc5a2409387da 0x8c0b4812d030e 0x7344d6860b14da) (w 0xa408f80490126 0x24c0e680450012 0x24014811f0092 0x32c0e885988053)) (q (w 0x230c5d8808d026a 0xfb432087490046 0xc0c1098046808b 0x11a43a4804509aa) (w 0x5e4224404587da 0x12622c8194808f 0xa400480451589 0x5a4236812c808b))) (q (q (w 0x11400480290046 0x14441748c16811b 0x11404682a508d6 0x1ca014c0090052) (w 0x3042022c4d101b6 0xa4046cbe104fa 0x50c13b40979656 0xa1c0b08211015a)) (q (w 0x1bec2ed8703004e 0x16c5c5868f0c96 0x14028409b801e 0x9c0b08329064a) (w 0x1b5436e86430bae 0x16007809b0da2 0x14fc28e879517c1 0x13fc0eb8c110492))))))) (q (q (q (q (q (q (w 0x12b4252819708ea 0xc595800507ca 0x2cec2bf8090800b 0x16c32185d70232) (w 0x1eac1df8045177a 0x8fc5f08161004e 0x13bc4118be5056a 0x1dd42b1855d09a2)) (q (w 0xc595833f062a 0x912002c3cb000a 0x25c0028051891a 0x1656280290012) (w 0xe7a048c7290d15 0x5840228563048e 0x25e349869b177a 0x16c27380771099))) (q (q (w 0x31432586d101c2 0x2f7c0b08147048a 0xc595808d012e 0x1456283cb0926) (w 0x34a002c0090052 0x3140924029818a 0x3143508147048a 0xa600480050052)) (q (w 0xa4002848b0dfd 0x25e0a38bc2811b 0x1c2204dc0a30841 0x14014808d012e) (w 0x58407c40058012 0xa634d868b177a 0x23634b80910006 0xda44e781e702ed)))) (q (q (q (w 0x9241cf821f03ae 0x1cc29f856316ee 0x278c0ae85ad04e6 0x1a4c54f80430f6a) (w 0x25e00183ed0c72 0x276305833b04c9 0x1cec04fc22d0569 0x28e04e836306ca)) (q (w 0x1a82056c12b15ed 0xc5de8009012e 0xc044ec40978d16 0x19a205dc9ad06ba) (w 0x2f6074835f04e6 0x2741f689d90602 0xfb408f83db0176 0x734049807a818b))) (q (q (w 0x47c0018bbd018a 0x1ee04b80090d16 0x33c04584c11885 0x4b2045c46d0d16) (w 0x11b423487db121a 0x3a422b891e8197 0x10ec139828905ca 0x115c0d940cf87da)) (q (w 0x37a068c91f008e 0x1cc2d6856304fe 0x18e4349815d0982 0xa2446380d081a7) (w 0x1c5406988c3106a 0x22c12280cb019e 0x1ec2368003177a 0x1a2c00483ed012e))))) (q (q (q (q (w 0x26410885d080f7 0x1a2c31c86930006 0x1ec00484050d36 0xf944ba408b800a) (w 0x1dd422381d7062a 0x14fc2b1858b0492 0xc5de816100e6 0x47c34586390d26)) (q (w 0x24434d80090116 0x22e028800500f6 0x158c5de81610089 0x21c18a83050006) (w 0x22c350868b0d26 0x14004807b0d36 0x75c18a8a3880f7 0x14fc2b182490eea))) (q (q (w 0x22c26881828117 0x2a7c3da815d04e6 0x246001805b084a 0x47c04bc0bb07b5) (w 0x2461f680910177 0x28c001805b0189 0x2400280510122 0x1a143098bb08123)) (q (w 0x1b8c133833b056a 0x24002809100a2 0x28e507816c8123 0x2aa2062c39b03fd) (w 0x34e15a849f0856 0x34c1cd89cf09bd 0x36e1f983f50d0a 0x61c0c4813d0d09)))) (q (q (q (w 0x3ae4ef84ad018a 0x1a14215822d04ad 0x9f4075833b056a 0x58439040eb84e6) (w 0x23c0d5896f115a 0xafc26884ef109a 0x1ec07580e90116 0x24002800300b6)) (q (w 0x3408881a880f7 0x14844e780c50a52 0x34c06d86850736 0x16c03d83f307ea) (w 0x3600480050006 0x161c07280f700d9 0x7d434282330146 0x264139847f04fa))) (q (q (w 0x241f9811f1226 0x1ee2d4858680db 0x65c0908bf3062d 0x9c143850d062a) (w 0xc119807b02c2 0xb2c004868505a6 0xfcc03680e9000a 0x14001805b07ca)) (q (w 0x24048800d023e 0x1ee19d898480db 0x1fe13e807f1751 0x3a41ed83011335) (w 0x278c03d868500fe 0x3408f891300da 0x24002800300b6 0x1142c5400d8122)))))) (q (q (q (q (q (w 0x16c0b084470e56 0xb74299821c80db 0xe7c0fe8243044a 0x158c124825d0eea) (w 0x1b41df80450a7e 0x1d14001805b02c2 0x3404883571812 0x2203dc005080a)) (q (w 0x1b203fc00d1006 0xf94001807f04fa 0xc544ba407f801a 0x158c124830503ae) (w 0x1b41df80450a7e 0x16c3a2827d02c2 0x1ec03f811f0006 0x1440488009001a))) (q (q (w 0x273c1cd86d6801b 0xfcc1fa80d30d0a 0x1fc404f836480f7 0x1fc31a864480ff) (w 0x2d02045c07b015a 0x1ec04586850676 0x10e4155407b8dc6 0x47c489868505a6)) (q (w 0x1ec371811f135a 0x104448986d680f7 0x11dc485823b139e 0x50425a84b706ca) (w 0x1ec2fd86e306fe 0x140048091001a 0x1ee1718086801b 0x16c4fb8b7301d1)))) (q (q (q (w 0xb242ad800302de 0x2403d81b48117 0x72c19d852e8123 0x2441b1409f8392) (w 0x246004809f0592 0x236c05382c50d39 0x15d420b812b05da 0x8b411b841b010e)) (q (w 0x244c377865f0a52 0x6945a24087876a 0x29c06884571592 0x33c05e87151232) (w 0xfb4065800300b6 0x3444ec409f810e 0xc02d809f13ea 0xb4a04fc0870196))) (q (q (w 0x24229868512ce 0xda415d86708147 0x28c1f984b50c82 0x28e00484690006) (w 0xefc022856301bd 0x1d1413e816100da 0x28c122800300b6 0x340488009013e)) (q (w 0x210c32b406d800a 0x3403686e30123 0xa12006c0050012 0x5042f4406d86fe) (w 0x2c62051c48b0c0a 0xcec4ee839b15c6 0x24036848b0146 0x14006804b0cfa))))) (q (q (q (q (w 0x2abc121822480db 0x158c3d28a890a6a 0x1143b987fd035a 0xc02d816101c2) (w 0x122c5fb871b0caa 0x2341ab80090926 0x1a54002800d00da 0x5ec06b406d801a)) (q (w 0x30e432b407780ee 0x236122848f0dee 0x772051c48f0489 0x2f6164846905c6) (w 0x12ac26481d70b49 0x21fc10f808f014a 0x26c16483670dce 0x340048003011a))) (q (q (w 0x76a006c00500da 0x236164846905c6 0x3437180910011 0x2ea006c00500da) (w 0x1c6400483ed01ba 0x1942036c00d000a 0x17c03482cb0c6a 0x1074135405f815a)) (q (w 0xfcc06d84430a42 0x1142c5805f07ca 0x17e001870b02c2 0x1c440a1802504ed) (w 0x1bcc0b085dd00be 0x1c2c32780030132 0x2403687190e26 0x1440068691000a)))) (q (q (q (w 0x94245870e804b 0x32c38c4025801a 0x1a603d871880bf 0x6c32083f30ab1) (w 0x11a400186f302c2 0x1c4c03482450e32 0x23438c401b80be 0x6c38780a30036)) (q (w 0x14004800d004a 0x10c08f8092800b 0x504053400d87da 0x9629089ad0037) (w 0x10e16484dd0099 0xc3418882bf0481 0x7a202fc0cd009b 0xcc40a540698212))) (q (q (w 0x250a036c3cb00ea 0x2c4034407b88d6 0x28fc1c140918002 0x253c27240938022) (w 0x29642d6815914fe 0x26ec459409b8d36 0x2961c780c1084a 0x1b2058c6350aa9)) (q (w 0x135c1b240bb8bc2 0x14dc3e2854e8183 0x29f43d340c585ae 0x912066c00315fe) (w 0xfe405340cf800e 0x34e26f815a81a3 0x31a06ec2e50645 0xf206fc657011a))))))))) (q (q (q (q (q (q (q (q (w 0x29a01ec8bd04a2 0x3962f082b5142a 0xaa2075c2791791 0x120400940ef81e2) (w 0x344256401381b2 0x116a068c30700f6 0xfd41ee83db0262 0x14a411880d281ef)) (q (w 0x273c07b88d10b22 0x34e1b98521004a 0x3de34380050c2d 0x2c0d082d9014d) (w 0x3f60e581bc81f7 0xad407e802d0611 0x7241138350805b 0x24319402d805a))) (q (q (w 0x6e3e9801a81fb 0x2aa032c0ff00c9 0x10742af40ff8636 0x44632b858906d2) (w 0x15c140840704b9 0x187202bc05d0516 0x1864311862d0222 0x4461958bc880bb)) (q (w 0x46657c88a10565 0x15e39f80570b89 0x7ea05ec0bd028d 0x4961a083c90b2a) (w 0x4ae084810314d9 0x4c605581c900d9 0xcdc2f082f503c1 0x4f63c280d6826b)))) (q (q (q (w 0x18c20a3c0091749 0x1a20a4c009157a 0x9cc3be8b3f04f6 0x1a60f6862d015e) (w 0x233c406813b08b9 0x43c0868aad051e 0x1d43a080690c46 0x18c424287eb03da)) (q (w 0x59c0a8863280d3 0x1a431884850fd6 0x240a386190292 0x1c3f540698006) (w 0x1a60048069000f 0x1a446980e50cf9 0x3aa072c3b904f2 0x16e2072c0e50772))) (q (q (w 0x3ae18d82b50e3a 0x1a422a848f048a 0x43607286a10d2e 0x1c7401e8b030bfd) (w 0x1a413c84c712fe 0x3ae0758068807b 0xf4075835b0c3d 0x434072806908aa)) (q (w 0x42808416807b 0xf45e480690042 0x354030403d81ca 0x8c44bf8685089a) (w 0x159c3b440d58002 0x2ac05d82291356 0x1a4010805101aa 0x6e402840bb807a))))) (q (q (q (q (w 0x35601e823112fe 0x2c22072c0bb0d41 0x18cc07280d50176 0x41c33240bb8176) (w 0x14a411482350156 0x244c33a865f01f6 0xf405d83b50782 0x14201ec0690042)) (q (w 0xb2c2b240ab888a 0x8433e848b005a 0xb602580690002 0xb4025c48b0ebd) (w 0x2ee2458628805b 0x173450a40d5805a 0x1bbc082856481cb 0x3ae03480210002))) (q (q (w 0x3ee06a803d076e 0x38c0354105975e 0xc541f0822b02aa 0x15c40728011029a) (w 0x1a6c1db800308d2 0x123c12287410c76 0x1a8403480210d2e 0xc34d869102c2)) (q (w 0x5541468b3880d7 0x1e6c60a80690006 0xc541f0822b01c6 0x440ba8107029a) (w 0x15c42fa80e50e8e 0xedc034802108d2 0xf406a80fb00d6 0x2b14001810502c2)))) (q (q (q (w 0x8ac071406b81f6 0x394008814d07c2 0x2f82071c0210ae2 0x552035c0fb00d6) (w 0x53407183150efa 0x5d408380010e8e 0x15c42fa80e50022 0x18a40b0863308d2)) (q (w 0x1ac30c862d0c46 0x1a401083b701aa 0x1ae2035c003007a 0x47c58e86750036) (w 0x6e034803d00d6 0x17dc31f82cf1889 0x8400d8baf0002 0x27e41ce401b80d2))) (q (q (w 0x233456e8b2b00f2 0x35c047809105f2 0x151c28584cf0f82 0x1b418a8121009e) (w 0x19d41228075149e 0x1a4010811f091a 0xf4035801b0006 0xb3c1fe86a080db)) (q (w 0x84000863b02ea 0x3fc034407980d2 0x65449987488123 0x29c27b83d907a6) (w 0xff400885f51582 0x69458a876c81ab 0x86c02780d7832e 0xff400882c701aa)))))) (q (q (q (q (q (w 0x1a4010863b02ea 0x6c01e806d0122 0x91c1ce40e380d6 0x35c2b184fb062a) (w 0x18e4034800300e6 0x2a7432b40d78d26 0x195c06e84fa81cb 0x13c07283fd0302)) (q (w 0x244071800b01ae 0x1b4035801b00d2 0x1b403c86a10d22 0x1e6001801b02c2) (w 0x2460ba82cf07f9 0x35e084810708c1 0x11a401080010122 0xb941e982688123))) (q (q (w 0x13ec32085ff049a 0x15c41fe81810cae 0x24403580ff01ca 0x4f206ec06900da) (w 0x69402787950eba 0xb1c10d80d5032e 0x5d412283fd0022 0x24406e800b0626)) (q (w 0x1ac01e80690006 0x37603c806d0036 0x183c04080830bd9 0x20613b808f012a) (w 0x13c02982df0b89 0x11ac39f81430102 0x5d4167824508c6 0x8400086670626)))) (q (q (q (w 0x2b14001816100d2 0x6c036807901ba 0x2f8200dc03d00d6 0x6c3a280690122) (w 0x31b425c401b80da 0xfdc4178273083a 0xf9418a849f009e 0x282403a81310226)) (q (w 0x14e0b0811f184a 0x195c1e982e503c9 0xff40c084fb0c82 0x1e9a036c0910ae2) (w 0x65c02787950a0a 0x5d4163821b01aa 0x1b400880e50016 0x18cc02980ff0122))) (q (q (w 0x188c31581610286 0x6c30b86190c5a 0xc01e806900d6 0x1a4055802c8017) (w 0x21ac0e2401b8016 0xedc2b885c70022 0x195a008c46908de 0x24432380110216)) (q (w 0xedc00d80ea8023 0x44562404f807a 0xf4005801b00a7 0x189a027c04f00d2) (w 0xb3c23180c108d6 0x652035c06902ea 0x41c08180931192 0x31cc035810901ae))))) (q (q (q (q (w 0x1a400f80210002 0x1a401e805280d7 0x2c00d804f00d6 0x3092027c0bb0037) (w 0x2c034804f088a 0x44319404f8036 0x1a4005801b009e 0x1234067400b807a)) (q (w 0x11e200dc00b0023 0x6c01ec039034a 0x2c04480690082 0x2c03480890026) (w 0xf6c0c3845a8017 0x2943e9811f14da 0x4e405a401387da 0x45c25c401b84b2))) (q (q (w 0x244c2c884310046 0x74400d811f14da 0xdc4f1801311f2 0x4e09183ed04b2) (w 0xb4034812300a1 0x16405a401b8016 0xb6034800b04b2 0xf843a983c903c9)) (q (w 0xb41db85710b9a 0x96401b809111f2 0xb600580690042 0x192413c82310811) (w 0x13e0058069052e 0x164027802d1589 0x492027c01b0016 0x13c56283b70032)))) (q (q (q (w 0x1a4005801b005a 0x13e0b185748033 0x7ec1e489f71299 0x5d4167846308d6) (w 0x84000812b0196 0x23e417089328003 0x96401b806d0c82 0x14e000812307da)) (q (w 0x640278001158a 0x600d80690016 0x2ea016c02d0c65 0x13e000802d0002) (w 0x18ca02cc0130c65 0x13c02c8abb00a6 0x600580690002 0x280424e82670f8d))) (q (q (w 0x9b2027c29b04b2 0x19a408f8c230316 0x2cc06188c30026 0xa6c11e804f07da) (w 0x13dc033880c8027 0x4d409f81c703f2 0xa6c12c803709fa 0x1841ff8048806f)) (q (w 0x23740d18127121a 0x16d4096865b00ce 0x13c40e881c7049e 0x2534461851908da) (w 0x48c059801f008e 0x8400d801907da 0x2c000829b00d2 0x4c01b86328033))))))) (q (q (q (q (q (q (w 0x2c00c802d0042 0x1bf2009c0690002 0x400c80130166 0x12ca000c00b00d2) (w 0x22b40a282b513be 0x278c31f82370832 0xb2c01280db015a 0x122c357849b029e)) (q (w 0x2400086a501d2 0x4e25189ce8017 0x1ae4355800b175d 0x186435587251516) (w 0x2c2005c0010006 0x2b42f7837f00fe 0x18a4612802501b6 0x6600080050916))) (q (q (w 0xc544e7839b1521 0xfcc1fa83f70946 0x83415a401b87ca 0x165c0098a90803f) (w 0x6c4f1801f13be 0x642f7816104fa 0x18c42458c250c52 0x188c30e827d015e)) (q (w 0xc00580050c5a 0x2c00286330002 0x21c1fd400b8002 0x406f8657029e) (w 0x6616481a88027 0x1dc12280130d71 0x1aac3928a8b0012 0x400186190d4a)))) (q (q (q (w 0x17431940138016 0x4c0028abb028e 0x2e00080030016 0xb2c31f822f005d) (w 0x1aac54586b30352 0x29c34280010d4a 0x8cc30c80090282 0x126c24586af135a)) (q (w 0x47c30c80090cd6 0x18645d786b90016 0xa0c28180168027 0x2d24013401782c2) (w 0x1a14169823f002e 0x6e090827d023e 0x107c1ef80170171 0x188412d840d03ae))) (q (q (w 0x17244f781210036 0x26b43b987fd0b42 0x309431480e10132 0x58431886330916) (w 0x9f40018143015e 0x187431686230c56 0x4c00286110c4a 0x4005811f01ee)) (q (w 0x2ebc00c82448017 0x1aac3928a8b00ee 0x400286b30d4a 0x18c2009c0030016) (w 0x9f4057863300ba 0x186430e862d0c46 0x400580030026 0x43c0868a8017))))) (q (q (q (q (w 0x5e03e85ee8027 0x4ca00cc3750cad 0x304200dc1d3018e 0x81c256401f8002) (w 0x111c2a883e50a2e 0x1141e2858b0b76 0x16c0b08273057e 0x202419b89090336)) (q (w 0x1a5431486af0e36 0x51c2458bf70cfa 0x8600180010016 0x1a5c2d682810051) (w 0xc000869b0d16 0x6600c8146804b 0xb24013c19b1211 0x6439b4029866e))) (q (q (w 0xdd40148245091e 0x2c0008021028e 0x4046860e8033 0x6401081470bfa) (w 0x912010cb1d0033 0x1a5c012848f0036 0x51c00c800b0002 0x3bc2fe40258042)) (q (w 0x12c00580010036 0x1d7a014c019028e 0x31c064801f01f2 0x2cdc00c81470096) (w 0x4001802914fa 0x12c00080c703e6 0x941ad8019028e 0x3e200fc0190096)))) (q (q (q (w 0x31c00d80c914fa 0x18b430f848b02c2 0x8400f86290c3a 0x40058019028e) (w 0x3bc30440198006 0x29f417f85a68037 0x5845808621002e 0x186430e84850a36)) (q (w 0x18c43f5862d0c2e 0x2400c800b0002 0xa8c48440178006 0x7e4b7804d18e6) (w 0x8663985131211 0x7c0c484ad07e6 0x273c2c6401f866e 0x165c307839b162e))) (q (q (w 0x91419b89df003e 0x5a00fc0ef091a 0x26b45e0800b0042 0x64077801f023e) (w 0x2c00b848d048a 0xfac131856a803f 0x18c0198a7f006a 0xa042a884db0b06)) (q (w 0x18f430c86a50b5e 0x8612280010d0e 0x162c02a87970135 0x16b403982810a7e) (w 0x18e434986170d16 0x2cdc24682450032 0x34a012c00114fa 0x5c00584170212)))))) (q (q (q (q (q (w 0x19bc31a40298032 0x54c0e083a6805b 0xb40144033866e 0x91419b89bf0fe2) (w 0x640058017091a 0x1e5444c84468053 0x3042016c5170b06 0x91427f81d704be)) (q (w 0xd60008a7d091a 0x18ac2de85510db5 0x1ff401a87a50052 0x205c064802d0ee6) (w 0x9401980f50cde 0x7c59b8a7d0042 0x91419b800f02ca 0x641e58001091a))) (q (q (w 0x2c00180170926 0x4a40d686e2801f 0xb43b985a100ca 0x2424080816104e6) (w 0xcac063851f163a 0xcdc02185230a4e 0x641e5800105ee 0x2c00180170926)) (q (w 0x21c00e401f801e 0x3c195860e803b 0x860058019002e 0x841a38c730075) (w 0x3c005801701de 0x2c6c3d98980804b 0x1a942d781710502 0x2cdc1ab800b072a)))) (q (q (q (w 0x2eea019c00114fa 0x1dcc3fe80cd0402 0x7c122802d09ce 0xcc0008a7d166e) (w 0x5c007801d004a 0xb6001800b0032 0xdd4639834d01e9 0xb413983ab074a)) (q (w 0x9400580170032 0x16cc04a832c805b 0x4e00080130bae 0x168c022853f09c9) (w 0xd658388b90bbe 0x142429d865700ad 0x4c01a84eb1046 0x111a009c00114fa))) (q (q (w 0x14f42c1825f016e 0x169c28587730502 0x4c308861d0f4e 0xb41a3834b18e6) (w 0x9459b8a7d0066 0x91424983cb0002 0xc007801d003e 0x960058019002e)) (q (w 0xd1c3078b170075 0x2c00b80ef0042 0x940884021801e 0x64007800b002e) (w 0x169c17f862a805b 0x29f430b861d0c42 0x2c5c56240338002 0xd1c1a580330026))))) (q (q (q (q (w 0x2c740b08021005a 0x7c122801d004a 0x640058003001e 0xa4304400f802e) (w 0x6c0054013801e 0x15200fc00f002e 0x126429f850b099e 0x9cc00f85bf0f3a)) (q (w 0x47c4d68c731212 0x123412280130e72 0x1b7400580170032 0x3c00187050c5a) (w 0x6400580150002 0x1262009c00f002e 0x13ac39c85090036 0x179c24681af003a))) (q (q (w 0x2c19b834b048a 0x1b7435980170032 0x400780030c5a 0x2c0098be08017) (w 0x1c005c00f0c5a 0xbbc271400f8012 0xd541a58759092a 0x69408c40138552)) (q (w 0x153407383870696 0x3c06c80011502 0x4400540158016 0x3c0208b67007a) (w 0x36400a80130016 0x2fa005c00b001e 0xfbc4ce803f1386 0x2a4408e819d010a)))) (q (q (q (w 0x408a862f023e 0x18cc004800b00de 0x2a42007c009028e 0xc406387bd15c6) (w 0x400780fd0fd6 0x2c004814700de 0x79c13980a8801f 0x1ef45718a9102d2)) (q (w 0x3f401880c70a86 0x18c42428abd0027 0x1fac06286230922 0x2c0a380010c3a) (w 0x1faa007c00f0012 0x18742428abd0026 0x51c318800b0002 0x3b407886230922))) (q (q (w 0x17a2007c009001e 0x188402f86330392 0x121458083331916 0x9fc24482450142) (w 0x18c400582b90c46 0x29f430e81470c2e 0x1864001815f0002 0x4e004800f0b4e)) (q (w 0x2af428b87730055 0x29f400986531056 0x18c400785a70006 0x17bc00080090c32) (w 0xe00480070012 0x3ca002c0010009 0x1f441c4800787f2 0x2c0008909064e)))))))) (q (q (q (q (w 0x2f435c4009866e 0x14357800b0916 0x1abc05180030002 0xdcc003400f800a) (w 0xafc0c283c7064e 0x1e19b800b0002 0x40038809004d 0x1e245875f066e)) (q (w 0x2f40be80090c1d 0x40058003000e 0x2633e8007801e 0x1c004874d0ded) (w 0x1e001800b001e 0x424580bd0c65 0x2c00180070c52 0x318a003c0070c3e))) (q (q (w 0x27cc01740098676 0xfb43da8009147a 0x260058001001a 0x2408f80971639) (w 0x1c00583ed0936 0x2600286b90006 0x1aac58e808b013d 0x400480050d4a)) (q (w 0x1600380030016 0x277410284310259 0xfb44f18429038e 0xab41798c508013) (w 0x196c48483c7123e 0xfb4278809d066e 0x1c00580050012 0x652004c0510006)))) (q (q (w 0x4bc09b8459114e 0x11b40cf812d168a 0xf8c02383371386 0x2428c811b030a) (w 0xc1f68001000a 0x8a000c00b000e 0x18cc005844b0c2a 0x60008003000e)) (q (w 0x1c43a940058022 0x34403d81c90072 0x2241688041034a 0xc00080d9000a) (w 0x16 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h59 h62 h91 h95 h97 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u34 Z1803 34),Z2697,(R Z3952 u14 14)⟩,⟨(R Z455 u77 77),Z2021,Z3016,(R Z4031 u87 87)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2198,Z3505,Z4128⟩,⟨(R u95 (R u91 Z1368 91) 95),Z2367,Z3823,(R u95 (R u91 Z1368 91) 95)⟩⟩,⟨⟨(R u65 Z117 65),Z1866,(R (R Z2778 u22 22) u62 62),(R Z3971 u79 79)⟩,⟨(R u91 Z548 91),Z2051,Z3112,(R (R Z4064 u62 62) u93 93)⟩,⟨Z917,Z2233,Z3632,Z4146⟩,⟨(R u91 Z1428 91),(R (R Z2460 u47 47) u64 64),Z3881,(R u91 Z1428 91)⟩⟩,⟨⟨(R Z188 u66 66),(R u34 Z1906 34),(R (R Z2880 u55 55) u64 64),Z3991⟩,⟨(R u13 Z630 13),Z2093,Z3320,Z4085⟩,⟨Z1023,Z2261,Z3697,Z4162⟩,⟨(R u34 Z1719 34),(R u34 (R u18 Z2560 18) 34),Z3915,(R u34 Z1719 34)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z1984 u47 47) u55 55),(R (R Z2960 u123 123) u125 125),Z4013⟩,⟨Z785,(R u98 Z2145 98),Z3399,Z4112⟩,⟨Z1191,(R (R Z2324 u77 77) u111 111),Z3763,Z1191⟩,⟨Z1777,(R (R Z2645 u119 119) u123 123),Z3933,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u34 Z1814 34),(R (R Z2721 u55 55) u61 61),(R Z3957 u14 14)⟩,⟨(R Z509 u66 66),Z2028,(R u63 (R u59 Z3024 59) 63),(R Z4051 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2217 u111 111) u123 123),Z3540,(R Z4132 u62 62)⟩,⟨(R u95 (R u91 Z1373 91) 95),Z2371,Z3831,(R u95 (R u91 Z1373 91) 95)⟩⟩,⟨⟨(R u65 Z127 65),Z1881,Z2783,(R Z3975 u79 79)⟩,⟨Z565,Z2055,(R (R Z3120 u123 123) u128 128),(R Z4069 u96 96)⟩,⟨Z953,Z2241,Z3639,Z4150⟩,⟨Z1440,(R (R Z2485 u111 111) u128 128),Z3899,Z1440⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1922 34),Z2897,Z3996⟩,⟨Z710,Z2102,Z3327,Z4097⟩,⟨(R (R Z1071 u87 87) u93 93),Z2267,Z3719,(R Z4166 u62 62)⟩,⟨(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),(R Z3919 u79 79),(R u98 Z1735 98)⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z2005 u111 111) u119 119),Z2992,(R (R Z4018 u87 87) u93 93)⟩,⟨Z796,(R u98 Z2154 98),Z3463,Z4116⟩,⟨Z1227,Z2329,Z3774,Z1227⟩,⟨Z1781,Z2664,Z3937,Z1781⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1829 98),Z2732,(R Z3961 u79 79)⟩,⟨Z513,Z2040,(R u59 (R Z3042 u27 27) 59),(R Z4056 u93 93)⟩,⟨(R u82 Z903 82),(R (R Z2221 u111 111) u123 123),Z3601,Z4136⟩,⟨(R u91 Z1381 91),Z2380,Z3854,(R u91 Z1381 91)⟩⟩,⟨⟨Z139,Z1892,Z2794,(R Z3979 u79 79)⟩,⟨Z588,Z2059,(R (R Z3224 u125 125) u128 128),(R Z4074 u96 96)⟩,⟨(R u82 Z998 82),Z2252,Z3651,Z4154⟩,⟨(R (R Z1631 u31 31) u64 64),Z2499,Z3904,(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨Z307,(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128),Z4000⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R Z2112 u97 97),Z3339,Z4104⟩,⟨(R u82 Z1115 82),Z2271,Z3735,(R u82 Z1115 82)⟩,⟨(R u98 Z1740 98),(R u59 Z2614 59),(R Z3924 u93 93),(R u98 Z1740 98)⟩⟩,⟨⟨(R Z405 u70 70),(R (R Z2010 u111 111) u119 119),Z2998,(R Z4023 u87 87)⟩,⟨Z818,(R u98 Z2161 98),Z3488,Z4120⟩,⟨(R (R Z1233 u87 87) u96 96),Z2357,Z3800,(R (R Z1233 u87 87) u96 96)⟩,⟨Z1791,Z2680,(R Z3942 u14 14),Z1791⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),(R (R Z3966 u79 79) u96 96)⟩,⟨(R u91 Z541 91),Z2044,(R u59 Z3081 59),(R Z4060 u93 93)⟩,⟨(R u82 Z910 82),Z2227,Z3617,(R Z4140 u62 62)⟩,⟨Z1413,Z2450,Z3861,Z1413⟩⟩,⟨⟨Z172,(R Z1900 u97 97),Z2802,(R Z3985 u93 93)⟩,⟨Z614,Z2065,(R (R Z3229 u94 94) u128 128),(R (R Z4078 u62 62) u96 96)⟩,⟨(R u82 Z1010 82),Z2256,Z3682,Z4158⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z2538 u97 97),Z3909,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z317,Z1958,Z2947,Z4009⟩,⟨Z777,Z2117,Z3380,Z4108⟩,⟨(R (R Z1154 u31 31) u55 55),(R u13 Z2285 13),Z3759,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1751,Z2636,Z3929,Z1751⟩⟩,⟨⟨(R u65 Z441 65),Z2016,Z3007,(R Z4027 u87 87)⟩,⟨(R (R Z827 u79 79) u96 96),(R u59 Z2178 59),Z3495,Z4124⟩,⟨(R u82 Z1323 82),Z2362,Z3808,(R u82 Z1323 82)⟩,⟨(R Z1796 u97 97),Z2690,(R Z3947 u14 14),(R Z1796 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u34 Z1811 34),Z2699,(R Z3954 u14 14)⟩,⟨Z486,Z2025,Z3017,(R Z4032 u87 87)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2200,Z3506,Z4129⟩,⟨(R u91 Z1369 91),Z2368,Z3826,(R u91 Z1369 91)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1874 u5 5),(R (R Z2779 u22 22) u62 62),(R Z3972 u79 79)⟩,⟨(R u91 Z554 91),Z2052,Z3117,(R Z4065 u96 96)⟩,⟨(R (R Z941 u20 20) u27 27),Z2235,Z3633,Z4147⟩,⟨(R u91 Z1429 91),Z2476,Z3895,(R u91 Z1429 91)⟩⟩,⟨⟨(R Z191 u66 66),(R u34 Z1910 34),(R (R Z2881 u55 55) u64 64),Z3993⟩,⟨(R u13 Z631 13),Z2094,Z3322,Z4091⟩,⟨Z1038,Z2262,Z3703,Z4163⟩,⟨(R u34 Z1720 34),(R u98 (R u82 Z2577 82) 98),Z3916,(R u34 Z1720 34)⟩⟩,⟨⟨Z378,Z1985,(R (R Z2961 u123 123) u125 125),Z4014⟩,⟨Z786,(R u98 Z2148 98),Z3422,(R Z4113 u62 62)⟩,⟨Z1192,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3764,Z1192⟩,⟨Z1778,(R (R Z2646 u119 119) u123 123),Z3934,Z1778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),(R Z3958 u14 14)⟩,⟨(R Z510 u66 66),Z2029,(R u63 (R u59 Z3029 59) 63),(R Z4053 u93 93)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R Z2218 u111 111),Z3542,Z4133⟩,⟨(R u91 Z1375 91),Z2374,Z3832,(R u91 Z1375 91)⟩⟩,⟨⟨(R u65 Z128 65),Z1882,Z2787,(R Z3976 u79 79)⟩,⟨Z574,Z2056,(R Z3121 u123 123),(R Z4070 u96 96)⟩,⟨(R u91 Z963 91),Z2242,Z3641,(R Z4151 u62 62)⟩,⟨(R u30 (R u13 Z1455 13) 30),(R (R Z2486 u111 111) u128 128),(R Z3900 u87 87),(R u30 (R u13 Z1455 13) 30)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R u98 Z1932 98),Z2901,Z3997⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z2103,Z3328,Z4099⟩,⟨(R (R Z1075 u87 87) u93 93),Z2268,Z3725,(R Z4167 u62 62)⟩,⟨(R u98 Z1736 98),Z2594,Z3920,(R u98 Z1736 98)⟩⟩,⟨⟨(R Z402 u70 70),(R Z2006 u111 111),Z2994,(R (R Z4019 u87 87) u96 96)⟩,⟨Z797,(R u98 Z2157 98),Z3464,Z4117⟩,⟨(R (R Z1229 u87 87) u96 96),Z2330,Z3793,(R (R Z1229 u87 87) u96 96)⟩,⟨Z1782,(R Z2671 u20 20),Z3938,Z1782⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1836 98),Z2736,(R Z3962 u79 79)⟩,⟨Z517,Z2041,Z3071,(R Z4057 u93 93)⟩,⟨(R u82 Z906 82),(R (R Z2222 u111 111) u123 123),Z3602,Z4137⟩,⟨(R u95 (R u91 Z1384 91) 95),Z2381,Z3855,(R u95 (R u91 Z1384 91) 95)⟩⟩,⟨⟨Z146,Z1893,Z2795,(R (R Z3980 u62 62) u79 79)⟩,⟨Z590,Z2060,(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4075 u96 96)⟩,⟨(R u82 Z1000 82),Z2253,Z3661,Z4155⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2512,Z3906,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z308,(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),Z4004⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R Z2114 u97 97),Z3352,Z4105⟩,⟨(R (R Z1126 u70 70) u94 94),Z2273,Z3739,(R (R Z1126 u70 70) u94 94)⟩,⟨(R u98 Z1742 98),Z2623,(R Z3925 u96 96),(R u98 Z1742 98)⟩⟩,⟨⟨Z406,Z2011,Z3001,(R Z4024 u87 87)⟩,⟨Z821,(R u98 Z2163 98),Z3489,Z4121⟩,⟨(R u91 Z1265 91),Z2358,Z3801,(R u91 Z1265 91)⟩,⟨Z1792,Z2681,(R (R Z3943 u14 14) u87 87),Z1792⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),(R Z3967 u79 79)⟩,⟨Z542,Z2045,Z3091,(R Z4061 u93 93)⟩,⟨(R u82 Z912 82),Z2228,Z3618,Z4141⟩,⟨(R (R (R Z1418 u20 20) u26 26) u27 27),(R (R Z2456 u47 47) u64 64),Z3866,(R (R (R Z1418 u20 20) u26 26) u27 27)⟩⟩,⟨⟨Z176,(R Z1901 u97 97),Z2804,(R Z3986 u93 93)⟩,⟨Z615,Z2068,Z3317,Z4079⟩,⟨(R u82 Z1011 82),Z2257,Z3684,Z4159⟩,⟨(R u34 Z1714 34),(R Z2539 u97 97),Z3912,(R u34 Z1714 34)⟩⟩,⟨⟨Z320,(R (R Z1979 u47 47) u55 55),Z2948,Z4010⟩,⟨Z782,(R u34 Z2125 34),Z3392,Z4109⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2297 u47 47) u61 61),Z3760,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1764,(R (R Z2641 u119 119) u123 123),Z3930,Z1764⟩⟩,⟨⟨(R u65 Z446 65),Z2017,Z3010,(R Z4028 u87 87)⟩,⟨(R (R Z828 u79 79) u96 96),(R u59 Z2180 59),Z3496,Z4125⟩,⟨(R u82 Z1328 82),Z2363,Z3809,(R u82 Z1328 82)⟩,⟨Z1799,Z2691,(R Z3949 u14 14),Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z1812 34),Z2700,(R Z3955 u14 14)⟩,⟨Z497,Z2026,(R u63 (R u59 Z3019 59) 63),(R (R Z4033 u62 62) u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2205,Z3536,Z4130⟩,⟨(R u91 Z1370 91),Z2369,Z3829,(R u91 Z1370 91)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1877 u5 5),Z2781,(R Z3973 u79 79)⟩,⟨(R u91 Z558 91),Z2053,(R (R Z3118 u123 123) u128 128),(R Z4067 u96 96)⟩,⟨(R u91 Z951 91),Z2236,Z3635,Z4148⟩,⟨(R u91 Z1430 91),(R (R Z2482 u111 111) u128 128),(R Z3896 u14 14),(R u91 Z1430 91)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1911 34),(R (R Z2883 u55 55) u64 64),Z3994⟩,⟨(R u13 Z634 13),Z2096,Z3323,Z4093⟩,⟨Z1059,Z2265,Z3706,(R Z4164 u62 62)⟩,⟨(R u34 Z1723 34),(R u98 (R u82 Z2583 82) 98),(R Z3917 u62 62),(R u34 Z1723 34)⟩⟩,⟨⟨Z384,Z1991,(R (R Z2964 u123 123) u125 125),(R Z4015 u62 62)⟩,⟨Z787,(R u98 Z2151 98),Z3434,Z4114⟩,⟨Z1202,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3767,Z1202⟩,⟨Z1779,Z2647,Z3935,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),(R Z3959 u14 14)⟩,⟨(R Z511 u66 66),Z2031,(R u63 (R u59 Z3030 59) 63),(R Z4054 u93 93)⟩,⟨(R u82 Z901 82),(R (R Z2219 u111 111) u123 123),Z3543,Z4134⟩,⟨(R u95 (R u91 Z1378 91) 95),Z2375,Z3850,(R u95 (R u91 Z1378 91) 95)⟩⟩,⟨⟨(R u65 Z129 65),Z1886,Z2788,(R Z3977 u79 79)⟩,⟨Z575,Z2057,(R (R Z3122 u123 123) u128 128),(R Z4072 u96 96)⟩,⟨(R Z966 u87 87),Z2247,Z3644,(R Z4152 u62 62)⟩,⟨(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R Z2487 u128 128),(R Z3902 u93 93),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62)⟩⟩,⟨⟨(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22),(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),Z3998⟩,⟨(R (R Z719 u70 70) u77 77),Z2106,Z3335,(R Z4101 u62 62)⟩,⟨(R u82 Z1103 82),Z2269,Z3729,(R u82 Z1103 82)⟩,⟨(R u98 Z1737 98),(R u59 Z2602 59),Z3921,(R u98 Z1737 98)⟩⟩,⟨⟨(R Z403 u70 70),(R (R Z2008 u111 111) u119 119),Z2995,(R Z4020 u87 87)⟩,⟨Z814,(R u98 Z2158 98),Z3465,Z4118⟩,⟨(R (R Z1230 u87 87) u96 96),Z2331,Z3794,(R (R Z1230 u87 87) u96 96)⟩,⟨Z1789,Z2678,(R Z3939 u62 62),Z1789⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),(R (R Z3963 u79 79) u87 87)⟩,⟨Z519,Z2042,(R u59 Z3079 59),(R Z4058 u93 93)⟩,⟨(R u82 Z907 82),Z2223,Z3613,Z4138⟩,⟨(R (R u91 Z1391 91) u123 123),Z2435,Z3857,(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨Z159,Z1894,Z2799,(R Z3981 u87 87)⟩,⟨Z608,Z2063,(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4076 u96 96)⟩,⟨(R u82 Z1007 82),Z2254,Z3670,Z4156⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2525,Z3907,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z309,(R u98 Z1948 98),Z2912,Z4005⟩,⟨(R (R Z723 u70 70) u94 94),(R Z2115 u97 97),Z3357,Z4106⟩,⟨(R (R Z1151 u31 31) u55 55),Z2275,Z3756,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2624,Z3926,(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z2013,Z3003,(R Z4025 u87 87)⟩,⟨(R (R Z824 u79 79) u96 96),Z2166,Z3491,Z4122⟩,⟨(R u91 Z1277 91),Z2359,Z3803,(R u91 Z1277 91)⟩,⟨(R Z1794 u97 97),Z2682,(R (R Z3945 u14 14) u93 93),(R Z1794 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1850,Z2753,(R Z3969 u79 79)⟩,⟨(R u91 Z546 91),Z2046,(R Z3097 u64 64),(R Z4062 u93 93)⟩,⟨(R u82 Z914 82),Z2229,Z3619,Z4142⟩,⟨(R u91 Z1423 91),(R (R Z2458 u47 47) u64 64),Z3868,(R u91 Z1423 91)⟩⟩,⟨⟨Z184,(R Z1903 u97 97),Z2805,(R Z3987 u96 96)⟩,⟨Z616,Z2088,Z3318,Z4081⟩,⟨(R u82 Z1012 82),Z2258,Z3686,Z4160⟩,⟨(R u34 Z1715 34),(R u34 (R u18 Z2551 18) 34),Z3913,(R u34 Z1715 34)⟩⟩,⟨⟨Z330,(R (R Z1982 u47 47) u55 55),Z2958,Z4011⟩,⟨Z783,(R u34 Z2128 34),Z3395,Z4110⟩,⟨Z1182,Z2307,Z3761,Z1182⟩,⟨Z1769,(R (R Z2642 u119 119) u123 123),Z3931,Z1769⟩⟩,⟨⟨(R u65 Z447 65),Z2019,Z3013,(R Z4029 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u59 Z2190 59),Z3498,Z4126⟩,⟨(R u82 Z1329 82),Z2364,Z3813,(R u82 Z1329 82)⟩,⟨(R u34 Z1801 34),Z2693,(R Z3950 u14 14),(R u34 Z1801 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z1813 34),Z2710,(R Z3956 u14 14)⟩,⟨Z498,Z2027,(R u63 (R u59 Z3023 59) 63),(R (R Z4050 u93 93) u96 96)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2211,Z3538,Z4131⟩,⟨(R u95 (R u91 Z1372 91) 95),Z2370,Z3830,(R u95 (R u91 Z1372 91) 95)⟩⟩,⟨⟨(R u65 Z126 65),Z1880,Z2782,(R Z3974 u79 79)⟩,⟨(R Z560 u79 79),Z2054,(R (R Z3119 u123 123) u128 128),(R Z4068 u96 96)⟩,⟨(R u91 Z952 91),Z2240,Z3637,Z4149⟩,⟨Z1436,(R (R Z2484 u111 111) u128 128),(R Z3897 u79 79),Z1436⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1916 34),(R (R Z2884 u55 55) u64 64),Z3995⟩,⟨(R u13 Z637 13),Z2100,Z3325,Z4095⟩,⟨(R (R Z1070 u87 87) u93 93),Z2266,Z3716,Z4165⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),(R Z3918 u14 14),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z387,Z1997,Z2965,(R Z4016 u62 62)⟩,⟨Z794,(R u98 Z2152 98),Z3460,Z4115⟩,⟨Z1224,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3773,Z1224⟩,⟨Z1780,Z2652,Z3936,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),(R (R Z3960 u14 14) u62 62)⟩,⟨Z512,Z2039,(R u63 (R u59 Z3035 59) 63),(R Z4055 u93 93)⟩,⟨(R u82 Z902 82),(R Z2220 u123 123),Z3582,Z4135⟩,⟨(R u95 (R u91 Z1379 91) 95),Z2377,Z3852,(R u95 (R u91 Z1379 91) 95)⟩⟩,⟨⟨(R u65 Z130 65),Z1887,Z2793,(R Z3978 u79 79)⟩,⟨Z585,Z2058,Z3220,(R Z4073 u96 96)⟩,⟨(R u82 Z997 82),Z2250,Z3649,Z4153⟩,⟨(R u30 Z1617 30),Z2488,(R Z3903 u96 96),(R u30 Z1617 30)⟩⟩,⟨⟨Z300,(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z3999⟩,⟨(R (R Z720 u77 77) u94 94),Z2109,Z3337,Z4103⟩,⟨(R u82 Z1109 82),Z2270,Z3733,(R u82 Z1109 82)⟩,⟨(R u98 Z1739 98),(R u59 Z2603 59),(R Z3922 u87 87),(R u98 Z1739 98)⟩⟩,⟨⟨Z404,(R (R Z2009 u111 111) u119 119),Z2997,(R Z4022 u87 87)⟩,⟨Z816,(R u98 Z2160 98),Z3467,Z4119⟩,⟨(R (R Z1232 u87 87) u96 96),Z2356,Z3799,(R (R Z1232 u87 87) u96 96)⟩,⟨Z1790,Z2679,(R (R Z3940 u14 14) u79 79),Z1790⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),(R (R Z3965 u79 79) u93 93)⟩,⟨(R Z536 u27 27),Z2043,(R u59 Z3080 59),(R Z4059 u93 93)⟩,⟨(R u82 Z909 82),Z2224,Z3614,Z4139⟩,⟨Z1394,Z2446,Z3860,Z1394⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1898,Z2800,(R Z3982 u87 87)⟩,⟨Z613,Z2064,(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4077 u96 96)⟩,⟨(R u82 Z1009 82),Z2255,Z3680,(R Z4157 u62 62)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z2537 u97 97),Z3908,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z310,(R Z1955 u70 70),Z2946,Z4006⟩,⟨(R (R Z749 u31 31) u47 47),(R Z2116 u97 97),Z3378,Z4107⟩,⟨(R (R Z1153 u31 31) u55 55),Z2276,Z3758,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1746,Z2630,Z3928,Z1746⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z2014,Z3004,(R Z4026 u87 87)⟩,⟨(R (R Z826 u79 79) u96 96),Z2170,Z3493,(R Z4123 u62 62)⟩,⟨(R Z1286 u93 93),Z2361,Z3805,(R Z1286 u93 93)⟩,⟨(R Z1795 u97 97),Z2683,(R (R Z3946 u14 14) u96 96),(R Z1795 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1852,Z2756,(R Z3970 u79 79)⟩,⟨Z547,Z2047,Z3111,(R Z4063 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2230,Z3620,Z4145⟩,⟨(R u91 Z1424 91),(R (R Z2459 u47 47) u64 64),Z3875,(R u91 Z1424 91)⟩⟩,⟨⟨Z185,Z1905,Z2859,(R Z3988 u96 96)⟩,⟨Z617,Z2091,Z3319,Z4083⟩,⟨Z1021,Z2259,Z3688,(R Z4161 u62 62)⟩,⟨(R u34 Z1716 34),(R u34 (R u18 Z2557 18) 34),Z3914,(R u34 Z1716 34)⟩⟩,⟨⟨Z333,(R (R Z1983 u47 47) u55 55),(R (R Z2959 u123 123) u125 125),Z4012⟩,⟨Z784,(R u34 Z2135 34),Z3397,Z4111⟩,⟨Z1190,(R (R Z2323 u111 111) u125 125),Z3762,Z1190⟩,⟨Z1770,(R Z2644 u123 123),Z3932,Z1770⟩⟩,⟨⟨(R u65 Z452 65),Z2020,Z3015,(R Z4030 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2192 u47 47),Z3500,Z4127⟩,⟨(R u82 Z1334 82),Z2365,Z3817,(R u82 Z1334 82)⟩,⟨(R u34 Z1802 34),Z2696,(R Z3951 u14 14),(R u34 Z1802 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
