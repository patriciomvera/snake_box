import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 97318524493969) (lf 139103053766813) (lf 117657408552976)) (node (lf 5570224147) (lf 1548349) (lf 62129722712141) (lf 1687630)) (node (lf 121508719730837) (lf 15906513101) (lf 1121530463204868280) (lf 121508719730837)) (node (lf 3288670247) (lf 14832803989) (lf 3547567) (lf 3288670247))) (node (node (lf 1400973) (lf 133053390684339) (lf 1585320401054597152) (lf 131951596797976)) (node (lf 118208171548823) (lf 1745101) (lf 1657386792259289136) (lf 136353267253326)) (node (lf 720663361889681550) (lf 1712209) (lf 2040049) (lf 720663361889681550)) (node (lf 32438747504683) (lf 118761685827734) (lf 3359063) (lf 32438747504683))) (node (node (lf 1171471) (lf 101717107957927) (lf 128108608643239) (lf 117658348077086)) (node (lf 119307280490633) (lf 5973286921) (lf 133605831098546) (lf 128657893703776)) (node (lf 88521357631641) (lf 132505178595473) (lf 3211529) (lf 88521357631641)) (node (lf 4094042157) (lf 119311441666201) (lf 3342697) (lf 4094042157))) (node (node (lf 13892837519) (lf 1116994424494424216) (lf 128108608430249) (lf 123157516910646)) (node (lf 10404224882845128286226) (lf 129206509478091) (lf 991287) (lf 138555109113976)) (node (lf 1482925) (lf 133605361377491) (lf 3326245) (lf 1482925)) (node (lf 97318524510375) (lf 120410617757850) (lf 3252619) (lf 97318524510375)))) (node (node (node (lf 4764852231) (lf 1080961229026328744) (lf 139103053717661) (lf 128652524994576)) (node (lf 117108525703317) (lf 103916399665309) (lf 13429734148749316948012) (lf 1884262)) (node (lf 8117414157133615939732) (lf 8707854109071898132620) (lf 1711436585662906428) (lf 8117414157133615939732)) (node (lf 11879653543) (lf 5973401683) (lf 3293509) (lf 11879653543))) (node (node (lf 1663119) (lf 12148170901) (lf 1013430876934635680) (lf 100066027552796)) (node (lf 117658348617879) (lf 12027736550504451858438) (lf 16174948529) (lf 126458199326806)) (node (lf 87421510402190) (lf 62127843434513) (lf 3162371) (lf 87421510402190)) (node (lf 11745468587) (lf 53332287348761) (lf 3490139) (lf 11745468587))) (node (node (lf 43432789811215) (lf 101167352135846) (lf 127558852821158) (lf 128653464518686)) (node (lf 7969822190145161576596) (lf 13490512009) (lf 68727597867061) (lf 128658296356966)) (node (lf 123705863954585) (lf 132505178546321) (lf 3490065) (lf 123705863954585)) (node (lf 15906218155) (lf 9150593986187708924056) (lf 3506539) (lf 15906218155))) (node (node (lf 1187857) (lf 1414163272303001626) (lf 1925227) (lf 133053121708086)) (node (lf 14698127515) (lf 15772262603) (lf 843863) (lf 14698127515)) (node (lf 56628540203047) (lf 133055538446547) (lf 3359023) (lf 56628540203047)) (node (lf 792729753094504590) (lf 68725718605853) (lf 3391869) (lf 792729753094504590)))) (node (node (node (lf 92919001391241) (lf 1466419) (lf 9298167940976811344028) (lf 85772107743256)) (node (lf 17044108140563) (lf 139100906021021) (lf 139104127639757) (lf 2031736)) (node (lf 1302559) (lf 1504246261309030414) (lf 16980549821) (lf 1302559)) (node (lf 12416589993) (lf 5839052823) (lf 3359055) (lf 12416589993))) (node (node (lf 909820593553129612) (lf 16443187381) (lf 15705358563) (lf 123155772080156)) (node (lf 48929945346057) (lf 127008023109831) (lf 7718199347) (lf 138552827412566)) (node (lf 53328528793629) (lf 123709085573325) (lf 3260675) (lf 53328528793629)) (node (lf 15772000427) (lf 66526963769369) (lf 3408225) (lf 15772000427))) (node (node (lf 43433863667727) (lf 101717107974297) (lf 1908841) (lf 1425454)) (node (lf 17044376608787) (lf 15638143177) (lf 136905641320629) (lf 138553901154406)) (node (lf 123705863905425) (lf 8855446076609906966672) (lf 3359007) (lf 123705863905425)) (node (lf 15906349229) (lf 1558296054712582170) (lf 3285391) (lf 15906349229))) (node (node (lf 114910844690577) (lf 103916399648923) (lf 1630361895557480490) (lf 117660227125306)) (node (lf 120409073901723) (lf 15772377291) (lf 8121032793) (lf 120409073901723)) (node (lf 127005338443943) (lf 7852466261) (lf 3522863) (lf 127005338443943)) (node (lf 96218677297294) (lf 123709890978005) (lf 3383707) (lf 96218677297294)))) (node (node (node (lf 109962438246537) (lf 133603213615283) (lf 1843297) (lf 113259898847256)) (node (lf 47832447000599) (lf 1135011022027194524) (lf 1135039063399170220) (lf 126457662455886)) (node (lf 1288047087694594062) (lf 936862535504150670) (lf 139104664395965) (lf 1288047087694594062)) (node (lf 15637881001) (lf 119311441649815) (lf 3539279) (lf 15637881001))) (node (node (lf 13758505101) (lf 9002857885867424759956) (lf 7047274567) (lf 138548935098396)) (node (lf 88520954929289) (lf 1646665) (lf 133605898215603) (lf 131956025983066)) (node (lf 18143888220177) (lf 132505178595529) (lf 3482023) (lf 18143888220177)) (node (lf 15772115115) (lf 123709622509769) (lf 3539297) (lf 15772115115))) (node (node (lf 96217938927759) (lf 136901614297241) (lf 132506789404873) (lf 1490998)) (node (lf 32437673615379) (lf 1663051) (lf 1135043461982617780) (lf 133057014022256)) (node (lf 1008894837687255184) (lf 12470512451469814947858) (lf 3522847) (lf 1008894837687255184)) (node (lf 1360113478899417126) (lf 120960977617098) (lf 3482023) (lf 1360113478899417126))) (node (node (lf 7674638256168252850316) (lf 103366643826842) (lf 129758144315562) (lf 128655343566906)) (node (lf 51129237069837) (lf 14027432139) (lf 136905641107641) (lf 51129237069837)) (node (lf 126455515512999) (lf 14295916693) (lf 3473723) (lf 126455515512999)) (node (lf 62125695688721) (lf 139103053766869) (lf 100065222246416) (lf 62125695688721))))) (node (node (node (node (lf 17314234374) (lf 132503030849705) (lf 123709890928797) (lf 119856431841296)) (node (lf 5570256915) (lf 68723570860085) (lf 62129722712109) (lf 1753174)) (node (lf 121508719730829) (lf 15906611405) (lf 2072701) (lf 121508719730829)) (node (lf 2751782921) (lf 16443416725) (lf 3178821) (lf 2751782921))) (node (node (lf 1663117) (lf 4094074931) (lf 15101305049) (lf 136349643374616)) (node (lf 118209782161559) (lf 14228750536) (lf 16175177905) (lf 138552290541646)) (node (lf 87971601793174) (lf 53331750412365) (lf 2040033) (lf 87971601793174)) (node (lf 58827831894059) (lf 118211594469526) (lf 3359067) (lf 58827831894059))) (node (node (lf 17043571204103) (lf 101717107957911) (lf 128108608413863) (lf 119857371365406)) (node (lf 119309428072601) (lf 14027399367) (lf 2007157) (lf 131956428636256)) (node (lf 88521357631633) (lf 123709085556881) (lf 3178765) (lf 88521357631633)) (node (lf 7315365933) (lf 136903762043033) (lf 3359083) (lf 7315365933))) (node (node (lf 13892968591) (lf 1531963) (lf 136904835670185) (lf 126456051843126)) (node (lf 10671595675) (lf 13893214411) (lf 942183) (lf 10671595675)) (node (lf 12081004712) (lf 119861130461395) (lf 3211559) (lf 12081004712)) (node (lf 97318524510351) (lf 1810525) (lf 3187075) (lf 97318524510351)))) (node (node (node (lf 2617434119) (lf 1080961229026328720) (lf 139103053652125) (lf 131951059927056)) (node (lf 116560313385109) (lf 139100906021045) (lf 13429788191944845393964) (lf 1917034)) (node (lf 8117414157133615939724) (lf 1695823) (lf 1711436585126035516) (lf 8117414157133615939724)) (node (lf 12416524455) (lf 5973401671) (lf 3342661) (lf 12416524455))) (node (node (lf 1400987) (lf 16443154611) (lf 1859683) (lf 102265050841116)) (node (lf 117659959230615) (lf 118211393167559) (lf 1990771) (lf 131955757547606)) (node (lf 1318945) (lf 53331750395921) (lf 3187075) (lf 1318945)) (node (lf 129204361732267) (lf 66526426882073) (lf 3539291) (lf 129204361732267))) (node (node (lf 43433863553039) (lf 101167352135830) (lf 1044962122311188646) (lf 131951999451166)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 13724918087124272185396) (lf 131956831289446)) (node (lf 123705863954577) (lf 132506252353681) (lf 3522833) (lf 123705863954577)) (node (lf 12685025453) (lf 1794139) (lf 3539307) (lf 12685025453))) (node (node (lf 82209907429036952849072140) (lf 1414163272302936090) (lf 1630362445917470794) (lf 136351656640566)) (node (lf 120409073885339) (lf 129207314800843) (lf 843831) (lf 120409073885339)) (node (lf 56628003266567) (lf 1744981) (lf 3408175) (lf 56628003266567)) (node (lf 96768768688294) (lf 53332555767837) (lf 3416479) (lf 96768768688294)))) (node (node (node (lf 110511187435657) (lf 11289920813158069854226) (lf 9298167940976811278492) (lf 86871619387416)) (node (lf 17044108140551) (lf 139100905971869) (lf 139104127639725) (lf 2064508)) (node (lf 17044242358287) (lf 1504245711217672206) (lf 16980484317) (lf 17044242358287)) (node (lf 11879653513) (lf 12617969311018801217558) (lf 3408207) (lf 11879653513))) (node (node (lf 1207006484530167821) (lf 12685058197) (lf 16242229475) (lf 126454307012636)) (node (lf 88520954929301) (lf 117661570236615) (lf 134706483716307) (lf 123159932829786)) (node (lf 18144022437905) (lf 132505178595533) (lf 3293443) (lf 18144022437905)) (node (lf 12550791339) (lf 123709622509781) (lf 3473761) (lf 12550791339))) (node (node (lf 10671497359) (lf 136901614297269) (lf 62129454243913) (lf 123156980039726)) (node (lf 32437673631771) (lf 14564270217) (lf 139104664576213) (lf 131957099724906)) (node (lf 1008894837821505688) (lf 8855446076609906933904) (lf 3408159) (lf 1008894837821505688)) (node (lf 15906218125) (lf 1558295504352788506) (lf 3375473) (lf 15906218125))) (node (node (lf 6493974569610265067656) (lf 103916399583387) (lf 130307900137643) (lf 119859250413626)) (node (lf 14698373275) (lf 1053962173398221003) (lf 16712114409) (lf 14698373275)) (node (lf 127005875314855) (lf 14564368595) (lf 3162419) (lf 127005875314855)) (node (lf 1450033) (lf 123709890977997) (lf 83572547584016) (lf 1450033)))) (node (node (node (lf 109962438312073) (lf 133603213631667) (lf 1585320401323098192) (lf 117657945423896)) (node (lf 47832447049751) (lf 178126521466952) (lf 1974385) (lf 128656685744206)) (node (lf 1288047087694561294) (lf 114363102478478) (lf 2072825) (lf 1288047087694561294)) (node (lf 15637749897) (lf 118211661586583) (lf 3162451) (lf 15637749897))) (node (node (lf 13758603405) (lf 1499191) (lf 7047274535) (lf 100066161770526)) (node (lf 119307817394327) (lf 7047028807) (lf 134156727894226) (lf 136354072559706)) (node (lf 53328528777241) (lf 114912858284177) (lf 3514795) (lf 53328528777241)) (node (lf 1053944579064430763) (lf 136904298930391) (lf 3342691) (lf 1053944579064430763))) (node (node (lf 113810124972175) (lf 136901614280857) (lf 132506789404841) (lf 113261912113206)) (node (lf 50029859659795) (lf 58829979623499) (lf 991347) (lf 136355548954736)) (node (lf 160532187676712) (lf 120410953392339) (lf 3178789) (lf 160532187676712)) (node (lf 1360113478899417102) (lf 990912328639266970) (lf 3506545) (lf 1360113478899417102))) (node (node (lf 7674638256168252833928) (lf 103366643761306) (lf 129207784521898) (lf 131953878499386)) (node (lf 121506840682651) (lf 14832738507) (lf 16712016089) (lf 121506840682651)) (node (lf 126456052383911) (lf 14832836821) (lf 3506491) (lf 126456052383911)) (node (lf 62125695672337) (lf 121510733455517) (lf 102264245534736) (lf 62125695672337))))) (node (node (node (node (lf 2617319431) (lf 132503030849681) (lf 123709890863261) (lf 123154966773776)) (node (lf 5570453523) (lf 68723570860077) (lf 68727060930637) (lf 1785946)) (node (lf 6936696433977169445004) (lf 14832738445) (lf 1711436585663037532) (lf 6936696433977169445004)) (node (lf 7046766631) (lf 9003002018649834406036) (lf 3195205) (lf 7046766631))) (node (node (lf 1269903) (lf 12416622771) (lf 15101305041) (lf 138548666662936)) (node (lf 118209782210711) (lf 1630279) (lf 132507057660081) (lf 119861129461846)) (node (lf 87971601793166) (lf 62128917192783) (lf 1974497) (lf 87971601793166)) (node (lf 1342104577880981547) (lf 1777753) (lf 3391835) (lf 1342104577880981547))) (node (node (lf 43431850270727) (lf 101717107859607) (lf 127008828350631) (lf 123155906297886)) (node (lf 119309428007049) (lf 14564270279) (lf 68727597867123) (lf 136354475212896)) (node (lf 123705863954589) (lf 132505178579089) (lf 3326221) (lf 123705863954589)) (node (lf 11879686315) (lf 136903762026649) (lf 3391851) (lf 11879686315))) (node (node (lf 113811198828687) (lf 33539064422427) (lf 1080992019110232232) (lf 128655075131446)) (node (lf 102815008792731) (lf 129207314784459) (lf 942167) (lf 102815008792731)) (node (lf 1368103) (lf 133055269994707) (lf 3309863) (lf 1368103)) (node (lf 97318524477583) (lf 68725987057755) (lf 3219847) (lf 97318524477583)))) (node (node (node (lf 4764917767) (lf 1080961229026295952) (lf 9298167940976811344076) (lf 136349106503696)) (node (lf 116560313417877) (lf 103916399599773) (lf 132507057873101) (lf 1966192)) (node (lf 8117414155484147122316) (lf 1504246261309063238) (lf 16980549869) (lf 8117414155484147122316)) (node (lf 11342766217) (lf 5973401623) (lf 3211591) (lf 11342766217))) (node (node (lf 1663131) (lf 12685090997) (lf 194621209362531) (lf 1277980)) (node (lf 117659959279767) (lf 127007486189767) (lf 7852679251) (lf 133055269191766)) (node (lf 18144022470681) (lf 62128917192777) (lf 3195139) (lf 18144022470681)) (node (lf 12550774955) (lf 53332287332377) (lf 3318163) (lf 12550774955))) (node (node (lf 25840603750407) (lf 101167352037526) (lf 127558852591782) (lf 136350046027806)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 139104933028083) (lf 133056342933606)) (node (lf 88521223381137) (lf 8855446076609906966728) (lf 3277079) (lf 88521223381137)) (node (lf 15906250925) (lf 1558296054712647754) (lf 3244397) (lf 15906250925))) (node (node (lf 82209907429036952849072136) (lf 1414162721943142426) (lf 1630362445917470762) (lf 138550679928886)) (node (lf 12550660251) (lf 14698537163) (lf 712759) (lf 12550660251)) (node (lf 10847144912192706764806) (lf 5973385299) (lf 3457327) (lf 10847144912192706764806)) (node (lf 96768768688270) (lf 68725987057741) (lf 3473789) (lf 96768768688270)))) (node (node (node (lf 110512261243017) (lf 102816619602099) (lf 9298154428528259072156) (lf 100065759117336)) (node (lf 30238650343447) (lf 139100905906333) (lf 1135039063399416012) (lf 119860592590926)) (node (lf 10551681742394114621454) (lf 114912858267791) (lf 16980484285) (lf 10551681742394114621454)) (node (lf 15637815465) (lf 119311441748167) (lf 3457359) (lf 15637815465))) (node (node (lf 10537279629) (lf 16443220149) (lf 16242262243) (lf 131951865233436)) (node (lf 84122774184073) (lf 126457663258823) (lf 134706483716275) (lf 126458467762266)) (node (lf 53328528793625) (lf 114912858316945) (lf 3326211) (lf 53328528793625)) (node (lf 129205167055019) (lf 136903762043093) (lf 3490145) (lf 129205167055019))) (node (node (lf 11745239183) (lf 101717107875993) (lf 13282196222757367775272) (lf 136351119769646)) (node (lf 50029859676187) (lf 15638012041) (lf 139104664576181) (lf 136355146301546)) (node (lf 1008894837821505680) (lf 8855446076609772716176) (lf 3473695) (lf 1008894837821505680)) (node (lf 1433647) (lf 121510733439179) (lf 3408241) (lf 1433647))) (node (node (lf 7674566190327676371080) (lf 102816351084699) (lf 129758144512202) (lf 123157785346106)) (node (lf 981886983952629915) (lf 1679437) (lf 16712114393) (lf 981886983952629915)) (node (lf 127005875364007) (lf 14832804051) (lf 3359035) (lf 127005875364007)) (node (lf 62125695688749) (lf 139103322218715) (lf 85771570872336) (lf 62125695688749)))) (node (node (node (lf 1171597) (lf 102266796671155) (lf 1585320401323098144) (lf 119856968712216)) (node (lf 84023517546404981246148614) (lf 1679561) (lf 1657386792527921232) (lf 131955220676686)) (node (lf 1288046537603203086) (lf 114363102445710) (lf 2072817) (lf 1288046537603203086)) (node (lf 8560118009301034123400) (lf 118761685926086) (lf 3277139) (lf 8560118009301034123400))) (node (node (lf 95118293082253) (lf 3691405351) (lf 6912794663) (lf 1294366)) (node (lf 101715094462601) (lf 5973352521) (lf 134156727894194) (lf 138553095848026)) (node (lf 53328528777233) (lf 132506252353743) (lf 3547567) (lf 53328528777233)) (node (lf 4094009387) (lf 123709622509721) (lf 3211625) (lf 4094009387))) (node (node (lf 113811198713999) (lf 136901614182553) (lf 136904835915977) (lf 117659958689846)) (node (lf 50031738740763) (lf 58829979639883) (lf 991335) (lf 138554572243056)) (node (lf 1417385) (lf 133605092925651) (lf 3195173) (lf 1417385)) (node (lf 1360113478899384334) (lf 120960977617050) (lf 3539313) (lf 1360113478899384334))) (node (node (lf 1812127763) (lf 846779546229620890) (lf 1941613) (lf 136351925076026)) (node (lf 121508719730843) (lf 15906480331) (lf 16712016057) (lf 121508719730843)) (node (lf 126456052433063) (lf 16443449557) (lf 3522875) (lf 126456052433063)) (node (lf 97318524526737) (lf 139103053766861) (lf 1179664) (lf 97318524526737))))) (node (node (node (node (lf 1543626759) (lf 132503030800529) (lf 139103322218653) (lf 126453501706256)) (node (lf 99516339658901) (lf 68723570860061) (lf 68727060930605) (lf 1835104)) (node (lf 8117288054694580748428) (lf 15906480269) (lf 1711436585663037500) (lf 8117288054694580748428)) (node (lf 7046832169) (lf 1761367) (lf 3227973) (lf 7046832169))) (node (node (lf 1400975) (lf 12685058227) (lf 15101304993) (lf 86871887822876)) (node (lf 100066162573463) (lf 56630151028807) (lf 132506789224625) (lf 123159664394326)) (node (lf 87971601760398) (lf 53331750412305) (lf 138555110064352) (lf 87971601760398)) (node (lf 102816082665643) (lf 66526963769431) (lf 3473755) (lf 102816082665643))) (node (node (lf 25840603766799) (lf 100617327796375) (lf 127558852821190) (lf 126454441230366)) (node (lf 7969714099905612644488) (lf 15638012103) (lf 68727329415221) (lf 138553498501216)) (node (lf 88521357598865) (lf 123709085524113) (lf 3457297) (lf 88521357598865)) (node (lf 12684992683) (lf 136903761928345) (lf 3457387) (lf 12684992683))) (node (node (lf 927837191354318991) (lf 1414163272303001642) (lf 1117024664621220008) (lf 131953610063926)) (node (lf 12550643867) (lf 14698520779) (lf 942135) (lf 12550643867)) (node (lf 56628003282983) (lf 133055538430163) (lf 3309867) (lf 56628003282983)) (node (lf 96218744414351) (lf 53332555816989) (lf 3375485) (lf 96218744414351)))) (node (node (node (lf 9740205152083657170950) (lf 1080961228892078224) (lf 8265136760400524181660) (lf 138548129792016)) (node (lf 1237015) (lf 139100906021037) (lf 132507057873069) (lf 1982578)) (node (lf 8117414157133615890572) (lf 1504246261309063182) (lf 16980549853) (lf 8117414157133615890572)) (node (lf 15637749927) (lf 5839151127) (lf 3342663) (lf 15637749927))) (node (node (lf 1663147) (lf 12416622741) (lf 133606435250403) (lf 119857237147676)) (node (lf 1253401) (lf 127008023060679) (lf 7852679219) (lf 136353804124246)) (node (lf 18144022470673) (lf 62128917192721) (lf 3227907) (lf 18144022470673)) (node (lf 129205167038635) (lf 53332287234073) (lf 3375457) (lf 129205167038635))) (node (node (lf 43432789794823) (lf 100617260679318) (lf 127008761233574) (lf 138549069316126)) (node (lf 1269787) (lf 14027399305) (lf 136905641320661) (lf 136354877866086)) (node (lf 123705863938201) (lf 8855378520966094717072) (lf 3244315) (lf 123705863938201)) (node (lf 12684992653) (lf 1558296054712647706) (lf 3309933) (lf 12684992653))) (node (node (lf 114910844559497) (lf 103916399648939) (lf 1630362445917274154) (lf 1523770)) (node (lf 14698143899) (lf 15772278987) (lf 2039929) (lf 14698143899)) (node (lf 100617059377319) (lf 6241853525) (lf 3506479) (lf 100617059377319)) (node (lf 96768768655502) (lf 68725987057693) (lf 3539325) (lf 96768768655502)))) (node (node (node (lf 109961364504713) (lf 133602945179827) (lf 9298167940976408625308) (lf 1245208)) (node (lf 47830836387863) (lf 1135011022429913260) (lf 1135039063399415980) (lf 123159127523406)) (node (lf 1288047087694594070) (lf 114363102478534) (lf 16980353213) (lf 1288047087694594070)) (node (lf 12416524425) (lf 119311441748119) (lf 3490127) (lf 12416524425))) (node (node (lf 11611021453) (lf 16443154581) (lf 1892455) (lf 136349911810076)) (node (lf 119307280507029) (lf 126458200129735) (lf 134706483585203) (lf 128657491050586)) (node (lf 53328528793617) (lf 123709085573321) (lf 3350935) (lf 53328528793617)) (node (lf 15772016811) (lf 119311441764505) (lf 3514795) (lf 15772016811))) (node (node (lf 13892722831) (lf 136901614297257) (lf 136905372803303) (lf 102266795671606)) (node (lf 50031738724379) (lf 8560262142083443769480) (lf 1135041812513849524) (lf 138554169589866)) (node (lf 1008894837821472912) (lf 1728595) (lf 3490079) (lf 1008894837821472912)) (node (lf 26941189349391) (lf 121510733439131) (lf 3457393) (lf 26941189349391))) (node (node (lf 7674638247921714299016) (lf 103366643826858) (lf 129758144512170) (lf 126456320278586)) (node (lf 1286173) (lf 7315628109) (lf 16712114361) (lf 1286173)) (node (lf 100067236446375) (lf 16443416787) (lf 3391803) (lf 100067236446375)) (node (lf 62125695688745) (lf 123709890977949) (lf 86871082516496) (lf 62125695688745)))) (node (node (node (lf 1269901) (lf 133053122248883) (lf 1585320401323032608) (lf 123155503644696)) (node (lf 100615985504407) (lf 1745097) (lf 1657386792527724592) (lf 133054732320846)) (node (lf 88521357615255) (lf 113813011087502) (lf 2072801) (lf 88521357615255)) (node (lf 1400875) (lf 118761685926038) (lf 3342675) (lf 1400875))) (node (node (lf 112710479126669) (lf 3691307031) (lf 128108608643271) (lf 113260301500446)) (node (lf 119307280507017) (lf 7047159881) (lf 134156727763122) (lf 126458870415456)) (node (lf 53328528744465) (lf 123709085573265) (lf 3383707) (lf 53328528744465)) (node (lf 7315234859) (lf 136903762043081) (lf 3260777) (lf 7315234859))) (node (node (lf 11745353871) (lf 833265998702641304) (lf 136904835915945) (lf 119858981978166)) (node (lf 50031738707987) (lf 120410416455883) (lf 991319) (lf 136355683172466)) (node (lf 1482921) (lf 133605361361107) (lf 3309861) (lf 1482921)) (node (lf 1360112928808026126) (lf 120960977551514) (lf 3309941) (lf 1360112928808026126))) (node (node (lf 3422740499) (lf 102816283967642) (lf 68727060930667) (lf 138550948364346)) (node (lf 121508719763613) (lf 14832771277) (lf 136904835801273) (lf 121508719763613)) (node (lf 1384489) (lf 16443482325) (lf 3350935) (lf 1384489)) (node (lf 132503030849709) (lf 121510733389981) (lf 113259361976336) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x194a371c3610739 0x1942329c60503f2 0xc32372c5fd03f2 0x1b1435086e7864a) (w 0xb2c15146e98db6 0xc7c161831a8dd7 0x1bbe27486ae8ddb 0x1542378c4eb0cd5)) (q (w 0xec431046f38be2 0x45a37ac6db0d86 0x9c18d46f781ba 0x1bee19a831a8df3) (w 0xa8a37ec42f088d 0x17c42b446ff8782 0x1c0637985ae8ad3 0x137437847038236))) (q (q (w 0x1b3c27086628de3 0x17c42ba46f18de2 0x192c19785f68aeb 0x1c1e28d86f08e0b) (w 0x119a384c18b0495 0xbe4375470b831e 0x1b22387c31d0e1b 0xb8c151471189ba)) (q (w 0x1c562f885d28e27 0xa8a38bc0290639 0xa8a38cc3350676 0x1bb415b471b8612) (w 0x14f42ac471d863e 0x161c2f085cc8ab3 0x1522245c29b0916 0x161e2ed85498b6e)))) (q (q (q (w 0x174a2e6c1b503e1 0x17642aa471f8ad2 0x137433e47218ada 0x137c36d47238cee) (w 0x1c9e26f86c48e4b 0x1a22394c4df0d21 0x137c354472b89ba 0x1bbc367472d89ba)) (q (w 0x37408c46ef8e5a 0x137c276866a8e5b 0x1abc270865c8e5f 0x1c3c18f46af8e5e) (w 0xc7c01283de8e1f 0x68c0ed473185da 0x1cd60a581268e67 0x84c2ad85e30ae5))) (q (q (w 0x294094421382b6 0x8c611884d88ae7 0x1cde16182cb0741 0x46239cc02908f1) (w 0x89410e473b8e42 0x14e42b681dc8e7b 0x1c3239fc11b0aaa 0x5d4224474186e6)) (q (w 0x196434484570e87 0x115e348868d0ca2 0x1d162f485eb0b61 0x48a3a3c0a1024d) (w 0x19409247498142 0x1d3627686588e97 0x1d3e33684ed0d61 0x16523a8c5b70b69))))) (q (q (q (q (w 0x164418845958bb2 0x165a3a9c5af0a7e 0x107a2cbc56f0b6e 0x17c42d147558e02) (w 0x15ea3acc5af0eaf 0x17ac2bb475b8a76 0x16a23aec5530aef 0x1d5c2f345a98eb6)) (q (w 0x1a94276865e8eb7 0x1d8619b82a28ebf 0x1d823b1c2b1062d 0xb7c1ef476187e6) (w 0xedc37f476587fa 0x15b629c856c8dff 0x9a23b3c3310545 0x17c42d047698422))) (q (q (w 0x154638a85508b43 0x1dae35084e10cb5 0x19023a6c74d0d05 0x15c23b6c63b09da) (w 0x6a40f645718a7a 0x1dc629186ae8edf 0xa8a3b9c175049d 0x16842d7477587fa)) (q (w 0x17a62f585e88eef 0x1a9a29dc53b0aad 0x96412545578e4e 0x1c9e03081248d4f) (w 0x19f23bcc06503d9 0x1932338c67109be 0x15823bdc64109be 0x7c229bc15b0a6e)))) (q (q (q (w 0x9ec13b8241004a 0xbb41ef4561834e 0x1dfe02f81248efb 0x1e0613c802b04ed) (w 0x16ba3c1c02704fd 0x7aa3c2c1dd0ad2 0x17c0944787836a 0x1e2e03086808f13)) (q (w 0x1a3a3c6c1b508f1 0x1a423c7c69109b6 0x1e4e32c879189c2 0x1e5633084e10d89) (w 0x1a3a3cbc3cf0d09 0x1e6e341879989ca 0x11da266c4cd0979 0x17c42c8479d885e))) (q (q (w 0x16923d0c5af0f3f 0xaac18e47a38bd6 0x1e9e2ca85548f4b 0x40404647a98622) (w 0x46a3d5c2330702 0xa418b47ad8f52 0x5d422647af863a 0x1ece0ba81f08f63)) (q (w 0xc6c15b87b5805e 0x2323dbc063063a 0x6cc0f647b98452 0x1ab23dec0630f77) (w 0x175a356c4e909c6 0xfa435945398a72 0x11e22ebc6310d8e 0x1f060e387bf83a2)))))) (q (q (q (q (q (w 0xd523e1c3010931 0x170a3e2c29f0542 0x68c13545c38be2 0x1ca3e3c2870be3) (w 0x48a3e4c021004e 0x179a3e5c0a10282 0x8b413c47cd8b86 0x178c29447cf844a)) (q (w 0x1f460ad80030ab6 0xa3e9c1a303bd 0x1752294c52b0a52 0x17ac2b5452b8bd2) (w 0x1f561ba84168bab 0x195633e81a30ca9 0x15f23ebc3390545 0x15d42f3453d8a7a))) (q (q (w 0xac016847a8aeb 0x1f66175831e8afb 0x1f6e013802908f5 0x1dd22c8c7150b21) (w 0x1c561ec83f987f2 0x15e43bac5d90b8d 0x71c0e581ec8fbb 0x1f860c481ec8fbf)) (q (w 0x11ba3f1c02b03e1 0x1f7413547e58346 0x17ac2e247dd88de 0x1fa638f81da8fcf) (w 0x166a2e2c5d50b89 0x1d822c1c5830bc6 0xb1c0ce459b87e2 0x11fc28545d58592)))) (q (q (q (w 0xaac1d982a28bc7 0xad23b0c3a3073e 0x1fae1d1839f058a 0x1fb61dc82ab0741) (w 0x127a3f7c36107c1 0x1c240bc47f188fe 0x1fce158831e8e13 0x18b21f9c3f30545)) (q (w 0xdec15147f5850e 0x1fe615583168fef 0xe823fdc161041d 0xee415147418e82) (w 0x57413047fd8766 0x1ffe0d1866e84c3 0xfca400c3750545 0x57410543f187e2))) (q (q (w 0x109c092420b841a 0xcde19b8766841b 0xc7a1f9c7e9093d 0xcf418b476780ca) (w 0x200e0c58178867b 0x142a384c709049d 0x136229fc53f0bce 0x201e28c8805846a)) (q (w 0x93a404c0530249 0x86c13f480b8436 0x203e16282b2901b 0x104620882a10825) (w 0xc7a209c32f0841 0x16dc2ed4811805a 0x176e1b0839e8b6f 0xb961fe82e507bd))))) (q (q (q (q (w 0xc5a1fec37f0975 0xb141cf481385d6 0xc1403b48158746 0x1c0420e481785fe) (w 0xf8417d83dc9033 0x207610d84c09037 0x11322f5c5eb0aa5 0x9aa40fc2cd0586)) (q (w 0xb41ec48218eba 0x3c413c482387ba 0xf3429f85a2904b 0xe6c1cc83848a7f) (w 0xc3c3d0841a8b47 0x11fc2354827864a 0x20ae164801a9053 0x1bdc2d2c5eb0b49))) (q (q (w 0xf422f5c0dd07a2 0x169a416c2dd01aa 0x9da2e3c5c70bb2 0x1082417c22b046a) (w 0x20ce08c88318e02 0x45a41ac049064e 0x4bc308483781a6 0x6c03d45f38be6)) (q (w 0x20e615883a28c23 0x7c241dc3e507a1 0x147c14c47e18fc2 0xb4012831a907b) (w 0xf3c3ac841c907f 0x210e0a381269083 0x12f22dac5b70b69 0xcb424e45b78436)))) (q (q (q (w 0x20c408b432d88a6 0x2116192849c88a7 0xa6a423c1b91019 0x18418f458b8b16) (w 0x212e020811a9093 0x492426c701022d 0xa1c134484f8256 0x214e15a839c90a3)) (q (w 0x5e242ac1790491 0x107a42bc24902be 0x64412648598eb2 0x21760b9844890b7) (w 0x85c25e485f88be 0x1c2c227486189a2 0xb6423c470b888e 0x13e627c824a90c7))) (q (q (w 0x1192432c0dd04d9 0x85c25f4867831e 0x130c282486989a2 0x21b606e83d090d7) (w 0xe741d180a30791 0x16262c4829a90df 0x12ec260822b09b1 0xc3c3d0841e90e3)) (q (w 0x4dc43ac04910e7 0x160c14d4877864e 0x1d4e3a984208b07 0xe1243cc0f307c1) (w 0xecc42943858112 0x21f6017847490f7 0xac41ce487f88ee 0x220e2ba85089103))))))) (q (q (q (q (q (q (w 0x21f63ce842f10f9 0x462442c0490231 0x201a3d4c0490f52 0x14cc001480786fe) (w 0x14d629a80028a67 0xa296c52d0005 0x14c4001452f8a5e 0x14c62ad815a8007)) (q (w 0x56a2adc55d02b5 0x161414d415b8abe 0x151e2ec85468537 0x14b22a5c5810a95) (w 0x17942ad452d8bca 0xa6e2f2829a8ab7 0x16fa297c5e10a5d 0x1744001455d8ba2))) (q (q (w 0x14ce2d685328007 0x15122afc5ad0b11 0x15fc29a45458afe 0x15fe09b88348a6b) (w 0x21422c0c7a30b25 0x90c39e458581ae 0x996132846e8b13 0xff22d6c5a50231)) (q (w 0xddc26043fd86ea 0x1e9c08c45bf897a 0x17662d283d28ba3 0x35c285875b07a1) (w 0x127a2f0c28707d2 0xac43d745e58a72 0x42c119808a8e7b 0x1e02428c107106b)))) (q (q (q (w 0xd5c25f48878436 0x17462e8830e9113 0x222e09980490652 0xf3a446c0a3073d) (w 0xb7429f488f8eb6 0x16941e7453f88fe 0x35c44785089123 0x1654189488f850e)) (q (w 0x22560e484989127 0x23c1d0489788f6 0x12242af85ce9133 0x5260a487468913) (w 0x141a2e7c3e9111d 0x11fc24e45078bd2 0x12b444185848e8f 0xe7a256c3e90962))) (q (q (w 0xfa41e744b186ae 0x160c1ac488381aa 0x223e16e83cc8b07 0x24154489b86ae) (w 0x227e050839e913b 0x2286204840b0545 0x228e269835d0709 0xf3415283570739)) (q (w 0xd9c1ce48a58dce 0xabc22c8446914f 0x22ae15784469153 0xe82454c42f1151) (w 0x227418648ad855e 0x10bc438489d861e 0x22c62178474915f 0x22ce269835d0975))))) (q (q (q (q (w 0x12f245ac0a30741 0x22de10b84d589aa 0x22e6092802907bd 0x170245dc0e907bd) (w 0xabc1ce45c18a6e 0x14243a2841c917b 0x230607487ee917f 0x3cc461c2f107bd)) (q (w 0x113c1638448918b 0x13641188856918f 0x9ec113821e90af 0x1d5408b421f84fe) (w 0x232e073827a9193 0xabc45348cd8372 0x86c12448cf853e 0x234e04680cc91a3))) (q (q (w 0x45a46ac7a7061d 0xfec15148919122 0xc0c44a48d787fe 0x127a44ac47508f6) (w 0x142a46cc30f0b22 0xfbc143841f0e8a 0x236e0bb84488e8b 0x93c12682250441)) (q (w 0xabc1df83a091bb 0xefc1da82a291bf 0x22ae22e88aa91c3 0x238e1e383c50545) (w 0x1bae1bd82ff0dd5 0x2c603680b10235 0x11e2472c451088d 0x8d426b48e78372)))) (q (q (q (w 0x23ae00880ca91d3 0x58a476c5a9079d 0x12f2149c293052a 0x1d5c45244f989f2) (w 0x1722452c5af0f3e 0xbfc15145c98ea2 0x23c610d827891df 0x12fa479c3250e8d)) (q (w 0x12ea47ac4d10432 0x86c42a48f786c6 0x16c0a1812491f3 0x23f6158844691f7) (w 0xc7a47fc057063d 0x240e02b890185de 0x9e2482c7170ec5 0x16d424f4907846a))) (q (q (w 0x242e46b83de9213 0x229a486c0dd0239 0x11ea487c29f0556 0xf7a488c2ef0df2) (w 0xbb43b14913907e 0x245e14f840e922b 0x4a248cc2d90635 0x15c18d491b80c2)) (q (w 0x157c2ef84ca923b 0x157e17d87f68997 0x21aa2efc5590ded 0x3cc423486b88fe) (w 0x2486177831a923f 0x133c25d492380ae 0x1bea493c35d124b 0xb8418b46fb85c2)))))) (q (q (q (q (q (w 0xcce19987d69253 0x49219cc3390ff1 0xcca3ebc31f005a 0x1fe6440873d06ba) (w 0x872495c2ab0f5d 0xbec400492d844e 0x12742da84209003 0xc7c2ac884a925f)) (q (w 0x24c61b983669097 0x24ce22382d10e15 0x5da49ac025063d 0xc0415149378312) (w 0x24ee19084529273 0xcbc20985b50941 0x24fe2d4826a927b 0x104a1eac3d50739))) (q (q (w 0x49a484c32f1212 0x35c1e74941813e 0x251622884a09287 0x12624a3c42f0e15) (w 0x143628684d902c2 0x492335c4db0cd5 0x252e029894981c6 0x253623c84a303d9)) (q (w 0x253e35782b10de1 0x1cba4a8c1b304f5 0xef41d049538a46 0x1cbe28d872e92ab) (w 0x198a4abc5210de1 0xa943a9495989c6 0x256e1cf83a3074a 0x11ea4aec1b504fd)))) (q (q (q (w 0xa1c285495f885e 0x258e031831a92c3 0x58a4b2c94f0f5d 0x25a614689678512) (w 0x25ae20284030545 0x25b613d822704fd 0x21020f2c1e5126d 0x10ac472493787ce)) (q (w 0xdf41b984ba91cb 0x25c60da827a92df 0xc7a4b7c42f12dd 0xdcc1b1497380c6) (w 0x1f840bd81f092eb 0x25e60b8844892ef 0x25ee07281450249 0x10744bec7590799))) (q (q (w 0x1e863d0830e92ff 0x1d403c81931055 0x22c421788969057 0x86426884bc912f) (w 0x260e0b881ea9303 0xa8a4c2c0d50231 0x26263b28987855a 0x178a4c5c13d0c4d)) (q (w 0x263614387c70aea 0x7724c7c3f907b9 0x941ed499182ca 0xbb418b831f0dd6) (w 0x1fc40d187e89327 0x265611382988fd3 0xdd447749978396 0x8724ccc3e107be))))) (q (q (q (q (w 0x266e26084bb0456 0x13023a0c7410639 0x8ac260499d86c2 0x13024cfc3610976) (w 0x26861b0899f043a 0x9324d1c1b3043d 0xac43b349a582ea 0x7b40c5802f02f6)) (q (w 0x25da3b3c06503de 0xc7418d82b1005e 0x1f5e03087d6934f 0x111c227818f02ed) (w 0x26ae18184989353 0x113a2e2c5c508dd 0xb0c4cc49ad8562 0xa8a4d7c31f0636))) (q (q (w 0xac44d449b1855e 0x62c110824a9367 0x26d646e817902be 0x59e0b581670fa1) (w 0x17ea0b5c3ef1319 0xbfc1aa47d183f2 0x1fcc3a08838936f 0xac422647418562)) (q (w 0x146628c88e89373 0x1262474c4650a01 0xdd41ef49bb83a2 0x24624dec87906ca) (w 0xdd41b249198642 0x26fe0b486be86cb 0x11ea4e0c2c5056d 0x1a224e1c47705fa)))) (q (q (q (w 0x271e34189c589d2 0x272602580510bed 0x272431f80470bfd 0x272e27586589393) (w 0x13ac34c49cd8d12 0x13ac35f49cf8cb6 0xca425049d18cc2 0x275634b860513a7)) (q (w 0x275e33384eb0d95 0x1982497c325125d 0x1e8421049bf937e 0x4dc2fe47a1864a) (w 0x19724ecc6870c7a 0x198a4edc4e909d6 0x198e4ed86a909da 0x11da4edc3ef0839))) (q (q (w 0x1ec4ec448f891e 0x13ac32349dd8256 0x13ac33649df8c76 0xc9418749e18da2) (w 0x11dc4dd827a93c7 0xb3428049bb9386 0x14431e49e58596 0x14cc2b349e78d02)) (q (w 0x3c413f41a5834a 0x27a62c0830e8acf 0x9ea4f5c02503d9 0x27ac13d49ed81da) (w 0xf5c1ba836693df 0x12f42df823093e3 0x227c06181268463 0x27ce46382b28187)))))))) (q (q (q (q (q (q (q (w 0x11224fac42f089d 0x8b413b49f7885e 0x6440c581ea93f3 0x27f61ba836293f7) (w 0x9ea4ffc49308ed 0x27e2500c1a70fbe 0x62c0f449f9844a 0xcbc34e41e98322)) (q (w 0xf9c31c4a03864e 0x3b433a4a0587ca 0x30e04f80c2940f 0xc3a504c7e30251) (w 0x16ec2164a0b8f3e 0xb74186442d8a6e 0x16ee16e830e861b 0xf3415288930b4d))) (q (q (w 0x2836078827a9127 0x281431783ef0d79 0x494013827a940b 0xa43f74a0f81da) (w 0x222626188889423 0x284e14e829f0829 0xe7a2ebca050bad 0xd1c1514a05814e)) (q (w 0xbc445d4a158686 0xb04002800e942f 0xd4414e8352800b 0xd46192841e801f) (w 0x62c4fd802703dd 0x35c47643538322 0x286616e83d091db 0xf721a4c3490545)))) (q (q (q (w 0xb442334a1b81d6 0x11b227fc4ff0332 0xf943214a1d8346 0xb4416286fc8c87) (w 0x28860b9821c943f 0x1122511c3011221 0x119c46d4a2588be 0x28a6126821c944f)) (q (w 0x116624684590545 0x187a515c2cd08cd 0x1b121d3c3a70756 0xe9e1d386230752) (w 0xb3423284a703d9 0xa7c150834e8757 0xe74163885288cb 0x188e01381ea8c3f))) (q (q (w 0x269a516c2210491 0x188c0f749a780c6 0x6540c781ee8c47 0x28c60768572945f) (w 0x20fc01584a903d9 0x6616480188953 0x332519c19f08f1 0xc942104a35810e)) (q (w 0x28e61cb8974946f 0x1228cc37f0a31 0xedc45140058306 0x277608889dc9147) (w 0x243a451c4091145 0xa1c256490f877e 0x16fc26c84bc895b 0x28f615986fc9477))))) (q (q (q (q (w 0x178251fc2eb135d 0xd5c3f545e185ba 0x290e15a83a09483 0x29162d885e90bc5) (w 0x291e10b81a902c5 0x18b2524c47f08d9 0xac4f5413b8276 0x112446384669497)) (q (w 0x293e25c8432949b 0x1152528c09f0245 0xca434b45c18b82 0x85c21a4a538c0a) (w 0x11dc4e1849894ab 0x27ce4f9844e94af 0x1c7252cc5230d0d 0xb741e94a5b85de))) (q (q (w 0x297e16e847094bb 0x2352530c3e50d25 0x45608a88d585ba 0x92a531c2d50035) (w 0x86c1184a658146 0x11c62e3847094cf 0x234451d81730861 0x10143fe45c78436)) (q (w 0x23e40c488d094d3 0x161e2c3806c94d7 0x135a536c21502c5 0xb413d4a6f86ee) (w 0x29ce1b084ba94e3 0xd42068c0d10a69 0x29d61f78a45948a 0xf7a049c0930a69)))) (q (q (q (w 0xd5c4464a7781d6 0x29e61788878911b 0x1fc253dc9ab08f1 0x29b2295c5e30a56) (w 0x29f613f827b051a 0x1fda53fc21b04ed 0x1fde1cf83a3058a 0x135a540c3290fe1)) (q (w 0x1f7a26bc21b042a 0x2a0e13b827f004a 0x11da542c3290a55 0x17da543ca57039a) (w 0x6545264a8983f2 0x2a360ba82489517 0x92c126817314d9 0xf3c4448508951f))) (q (q (w 0x27e44fd81629113 0x94c12b81629523 0x2a5614582789527 0x1fba483c9070b6d) (w 0x46a54bc02b005e 0x34c31743918722 0x2a6e08c872d1533 0x17160d185c50e65)) (q (w 0x2a623eec1a30fb9 0xb742f54a9981ba 0x2a7e0bd8622953b 0x186a550c4eb0d99) (w 0x189a30dc09b012a 0x18aa551c0d701ba 0x25c32e4aa581aa 0x1cb230ac61b0c2a)))))) (q (q (q (q (q (w 0xc3a30dc1db0e42 0x186a2cbc1db0b2e 0x1fdc1ee461b808e 0x1b8a32ec3611036) (w 0x1b8a553c2c705a2 0x187a554c2c30596 0xff4371843f05da 0x1fbc55382a30abe)) (q (w 0x187e1b083dd1036 0x1c0e1a880510e05 0x9fa553c0510625 0x3cc0dc847b149e) (w 0x86426a4a4f90f2 0x27fe0d789fe89ab 0x2aae53384f70b6d 0x2a1e23b84a3150d))) (q (q (w 0x1152183c3070931 0x29a0c2c43b030a 0x1cfa22ac25b04a6 0x1444864aad80a2) (w 0x41401f840c955f 0x1b943464ab18212 0x2ad60c882089567 0x98255bc21b097d)) (q (w 0x24fc1e8426182c2 0x2aee26f86a49573 0x2af60e981cd00f1 0x46255fc3e30215) (w 0x186a560c0dd008e 0x14c093461b8346 0x2a1c0e889ee9587 0x27be0da847714ae)))) (q (q (q (w 0x20ba562c5110f01 0xbc423d4ac78056 0x28ec0dc882e9593 0x188a417c5b70436) (w 0x13242164acb82ea 0x5d4545442d898a 0x2a0a262cacb0e86 0xb44dd44c98366)) (q (w 0x2a2e46382a29507 0x7b217bc2f70915 0x1eea245c7db036e 0x1543b747bb80aa) (w 0x2b361f2841e8edf 0x6dc567c06303d9 0xaa62c782a895a3 0xbc4527458f8a6a))) (q (q (w 0x2b4e176831a949f 0xfdc1ef4ad580ae 0x28960b88a2495af 0x2b6626085bf06c5) (w 0x22262f487a31111 0x2b6e37985af06a1 0x9ac3aec75d0239 0x2b361978acc95bb)) (q (w 0x2b7e06e83e51191 0x250a416c5a51059 0x34c134494387ce 0x1bb44db831a95c3) (w 0x36606c8528936f 0x2a2a026c04d0a65 0x1902269c42f09a6 0x1c840ed45298c2a))))) (q (q (q (q (w 0x8c6118824a8c83 0x26ba545c42f13e5 0x2b8e23d87db0056 0x2b960e281cd08f1) (w 0x99a1a2c3450691 0x23c37b42678346 0x21760cc885c8693 0x134a573c42f116d)) (q (w 0x2c06c44d38922 0x89c116824895d3 0x2bae028872c844f 0x1f92576c3e91111) (w 0x5bc51647e585ba 0x2bbe21d81dc945b 0x2bc61f288191581 0x232a579c3e51031))) (q (q (w 0xa942264af58366 0x2be626f860c95ef 0x2bee08d872103bd 0x194257ec0470e7d) (w 0xe3c4264aff83de 0x2242426c841083a 0x21364268389071a 0x15643cf83910621)) (q (w 0x1eb2448c5b90b5e 0x2244210838d0716 0x1eb603187e0871b 0x1422448c0210219) (w 0x28043284b0187ca 0x17fc192860a9607 0x117c22645ff9406 0x2c161bf84d69407)))) (q (q (q (w 0x69c583c1fd03d9 0x185404c86129613 0x14408d4099870e 0x7ba04bc0971617) (w 0x1552586c20102de 0xbc423c4b0f8bca 0x1a0402585fc9623 0x2c5627186be9627)) (q (w 0x21161a885b51089 0x180a58bc2dd1075 0x193a58cc60f07ca 0x13ac30346438c86) (w 0x138430646078bf2 0x1aec270865e9637 0x1b84270866c963b 0x2c7e41689848dc3))) (q (q (w 0x2132590c3e3083d 0x13a435a484d81ba 0x2c9658d85f89647 0x1802593c4eb0ced) (w 0xf4085460195f2 0x58c5368a94807b 0x2be61158162952b 0xc2201ec2950079)) (q (w 0x2240834295805a 0x23c49d4b2987f6 0x21361f2884c9277 0x1a7a32ac6550da9) (w 0x9544754b2b89b6 0x94410b8a6491d7 0x2cbe01a8074965b 0x1122598c4db0d89))))))) (q (q (q (q (q (q (w 0xa540854b338316 0x14bc2a780e0852b 0x11fc34e40e18106 0x1394366452f8d36) (w 0x191a2a7c6ad0d52 0x322326c64d09ba 0x5e234ec3c50112 0x73c0834179831a)) (q (w 0x13ac34446a9852e 0x1cae39586908d5b 0x219259ac1310c59 0xf9c31648658346) (w 0x2ce626f8682966f 0x11c44364b3b8d22 0x1d6c28244718346 0x2cfe0e28162967b))) (q (q (w 0x19a24acc4e712b1 0x2612550c9591542 0x17d25a0c3e70eaa 0x29325a1c131026e) (w 0x2a243254b4582ee 0x19ec0d186d29513 0x1ea619387a8968f 0x262e5a1898b0bed)) (q (w 0x1b223e8c7d10cf5 0x138433e4b4389c6 0x11f41f9467d8cae 0x4bc31843f3833e) (w 0x2bc609b8af08c63 0x1b6a5a4c1350c2d 0x20c25a5c66709c2 0xec43504b4d864a)))) (q (q (q (w 0x152c05846198c32 0x138c34440b18ab2 0x257c0e488b0969f 0x18941d486b096a3) (w 0x1a8c02889848c4b 0xc9437a46b18c72 0x106420e841f0c32 0x1a9659186a48c33)) (q (w 0x180a37acabb0d75 0x1aaa55dc6950096 0x14bc28546ab8e4a 0x2d4434547258d46) (w 0x22a591c2d905ba 0xe06082810b0702 0xc2417c42f105d 0x11141d14b5385f6))) (q (q (w 0x19fc06e86bc96ab 0x180c06e85fa96af 0x2d6608d8117008e 0x1b3626d84dd0d99) (w 0xf6a5adc4e30dbd 0x1c418443db81d2 0x1e8602887a096bb 0x2d7e33f81a30dad)) (q (w 0x1c2c5158915119d 0x1c2e15888fd1266 0x1b363668b5b0d9d 0x1a82367c4db0db5) (w 0x138c36546db9656 0x1a7a36cc6d9122b 0x282a34fc69909c6 0xe82505c5af064e))))) (q (q (q (q (w 0x6e423d4a2b8562 0xe8c16283c89657 0xac43874b5b873e 0x2d8e157889896c3) (w 0x19ca5b2c399101d 0x1ee25b3c62b01aa 0x29941cf80c906f2 0x10f41884b698146)) (q (w 0x174c2b8879f03ba 0x2dae0fc89d30bba 0x18ba49ec1f91279 0x1122317c8370dee) (w 0x76a41bc173032a 0xcbc31a473b8e76 0x178c35c4b6d8bea 0x1c9e071872696df))) (q (q (w 0x2dc602980ef0249 0x125c24a83011579 0x2af60528126892b 0x137435d4b7380a6) (w 0x1843a04b758d6a 0x2de6077865c96ef 0x1cc03c82cf0035 0x48c0128126859f)) (q (w 0x66c5314b7b814a 0x74e0e9830694c7 0x1dba183c1d51565 0x8ec04c476f83fa) (w 0x252e0a1894a8133 0x171a483c215120d 0x57454f45c782be 0x2c609980b0953f)))) (q (q (q (w 0x12a2559c42f0975 0x4c45a044a980c6 0x7260e481628263 0x182249bc0d7126d) (w 0x2d060d18b4703f2 0x26125bec1330be9 0x1af431c8047025e 0x184a4c2c64f0c1e)) (q (w 0x4b45be45f38be6 0xca43f446138be6 0x295e0e88a5696fb 0x29323c3c16f0f0d) (w 0x18c43224b7f82ea 0x296a318c98b0c0a 0x35408a498b80c6 0x22661528898822b))) (q (q (w 0x1c2a516c15f1459 0x1c2e47e89ad031e 0xf625bec1f916f9 0xa1c5704b8186c2) (w 0x2e0e071812295c3 0x12c245ec8bd0545 0x15641a444b1874a 0x158c000816c8693)) (q (w 0x88c0c0855b0426 0x219413581df0382 0x15dc2b681a30e66 0x606e85530aaa) (w 0x17da0c0c21110c9 0x184c2f986270272 0x84e3ac8a188383 0x88e06b83e706a2)))))) (q (q (q (q (q (w 0x156e028800115d5 0x58a09bc1370825 0x24842ff41a7834e 0x5bc31145638642) (w 0x184e5a4863c8be7 0x77a490c13f0bf9 0x241c51d4b8593ce 0x86c4238431170f)) (q (w 0xc6c0e687c29713 0xbbc03181ed08f2 0x1644214b8b836e 0x210e02b8a5a80b3) (w 0x178a5c6c0e91215 0xa3c54a4b8f87ca 0x7a44684b9184f6 0xa3c012816302de))) (q (q (w 0x6cc53f827f0516 0x6b454a41e98436 0x1d941514a959722 0x248430b4b918556) (w 0x2cd659a863c9243 0x2741b580af16b5 0xc2cf854d06b2 0x1cb400380810a6a)) (q (w 0x16e41ab85590dee 0x37420c841d1082 0x1e0db8ac88007 0x1a1204ec14d0209) (w 0x2974340436b966e 0x1d220cc68b0d0a 0x195413545358026 0x8a6114810c8a9b)))) (q (q (q (w 0x29422cfc5810619 0xdcc52146558282 0x2b263f58367053e 0x58a37cc02f0df1) (w 0x14745c34b3783fe 0x86c13f81b50862 0xc1a485b896b7 0x129423c4003883a)) (q (w 0x6dc1778ad112c6 0x129610185f28693 0x122e0db8a870915 0x258e101816f03d5) (w 0x2834543c02f1379 0x2a1e543827a95a3 0x18b25c3c333062d 0x1c725c9c69307de))) (q (q (w 0x25325cac02d004a 0x253601680250056 0x2cd25cbc05b024d 0xd044914b9981ce) (w 0x2e761fe840c9737 0x2e7e316813d0bf9 0x2b4450680270ae5 0x2b561a08ad495a3)) (q (w 0x7bc0f88191034d 0x2e8e077891a9743 0x1d825d2c1b304fd 0xcc6198833706ba) (w 0x244a3b0c0f31379 0x3b43c1491385da 0xcda4deca310436 0xbb43b04a3186b6))))) (q (q (q (q (w 0x26604c8528974f 0xff443888011129 0x21c60258b7c8a53 0x1b8a461c0ef1185) (w 0x6cc4bb4b7d9362 0x32c117808c9753 0x1ecc32840c7818e 0x167e2cf8a189757)) (q (w 0x1994314898d0ccd 0x286435e46298cda 0xbca5d6c6d70d46 0x2c9c32b4baf85f6) (w 0x2dbe5b786b6964f 0x2ec616e81a30b2d 0x1e8c5d683cf16dd 0x11fc2f04bad8bd2))) (q (q (w 0x1a1434586810d26 0x1b522f0c68d0c5a 0x3741e74bb389c2 0x1a8426e8698976b) (w 0x1bdc2d28bb48d33 0x1a860528a428b4b 0x290e32f84eb0d69 0x1b225d9cbb30cc9)) (q (w 0x167a364c66509d6 0x4b431e459f81ba 0x2ae2096c62d0c2e 0xb7455cc0d7050e) (w 0x2e0e0508b82976f 0x1a342f1847f04c9 0x170c3ab8a1905ba 0x10742d885e90b5e)))) (q (q (q (w 0x21b43ac841a9773 0xb74346863d064a 0x165a3acc6850d16 0x99450c4bbb8096) (w 0x2ef62e1875705ba 0x10525dfc1ff0ca1 0x21f4217830307fa 0x1b5638886d49783)) (q (w 0x1c4614e829f0819 0x107a5e1c1411705 0xc9c0258a0b9416 0x5045c18410978b) (w 0x38c5284b838822 0xec430b81418282 0x2941cf835712fe 0xb7434886870f26))) (q (q (w 0x2e0c30b4bc78d0a 0x1e4a5c1c687027e 0x2e0c5e4c5fd16e6 0x14843458bc70256) (w 0x149420883e30d02 0xc0c43e82b49707 0xe7c1d08375081a 0x14843c98711014a)) (q (w 0x2e725c1c5251706 0x2e7643e842f0606 0xdfc29e8769097d 0x142c20685ef06ea) (w 0x17be1f1847d0606 0x1da619387551109 0x17f432882051595 0x374343876915d6))))))))) (q (q (q (q (q (q (q (q (w 0xc4c02886508ed3 0x23ac0b182a50ede 0x184c0518b2d0742 0x1a243b4812b13b2) (w 0x15642ca879309ba 0xb7450c85ab0b4e 0x18f4345869101ba 0x14841f186810d0e)) (q (w 0x37449f8bb48ed3 0x22165ce872a8edf 0x14842928b830ed2 0x109c5bd47698d0a) (w 0x2dec3c9493f8f26 0x18f25c1c12b16f7 0x5fc5bf493f927e 0xa14215842d0ca2))) (q (q (w 0x14fc23587e50a0a 0x1d5c1ab87750bce 0x11fc50c88bd0b4e 0x1a2c201840505ba) (w 0x1e4c2f0868d0d22 0x10dc49f80dd0d02 0x1a14395876907c6 0x10b6152830c82ff)) (q (w 0xd5c2f3839d0f3e 0x1416192853f0bc6 0x5fe3b4817f0a4d 0x5fc26e8bc10d11) (w 0x5841238a3a927f 0xabc24c88c70742 0x25ac5bfc87d085e 0x24fc20287930d12)))) (q (q (q (w 0x1a443b4817f09ba 0x2f1e2d88350927f 0x5fe0bf893f1109 0xafc2e048858a46) (w 0x24fe02f89488b83 0x1a3434585050d0d 0x61c2e04bcb8d02 0x174c3f8841b11e6)) (q (w 0x11fc5de83250b5e 0x1a04346868b0d0e 0x2f2c2e0c283050a 0x1416282868c977b) (w 0x11ac47982a511c9 0x1e7c2e18539061a 0x11fc19285e70bda 0x1a2a235c2dd0bc6))) (q (q (w 0x2e745de45058a0a 0x1da41f18437110a 0x28622f6c17f09de 0x2732472c47f167a) (w 0x17b444287110d42 0x23ce12c8a648d43 0x1d6e2f1875b1431 0xd5c4008a330edd)) (q (w 0x17bc3ad868b10a6 0xf8c346863d01ba 0x1a8434087110bda 0x132a2f7c769110a) (w 0xdc420682a705ea 0x1d641fe859f11ca 0x12ac1f184310d16 0x1a1c34683250d12))))) (q (q (q (q (w 0xd42153c63d01ba 0x12e42d788f31692 0x20045da88950eae 0x1964153885306ae) (w 0x18f4344868709d6 0x1a042f782830d1a 0x17b444287110d42 0x5fc277876907c6)) (q (w 0x14f40c084bc82ff 0x286423885ab0856 0x1a120c0c0dd05ba 0x108c0bfc69302fe) (w 0xbd63ac8686854f 0x2772238c4b9049d 0x10744d28205018a 0x17f40c085af0ca2))) (q (q (w 0x21b42bf84d90eae 0xb7406e80a3165a 0x1a1c345863d0cb2 0x1a4429383a509c2) (w 0x10441f186811786 0x2e74206830505fe 0xa9c388837b0792 0x1a32062c68502fe)) (q (w 0x1704343868b08d6 0x13bc29086810d0a 0xf8c21b8b9d018a 0x60639580c5854e) (w 0x2af2265cb731399 0x4ac4e685c18082 0x1a3416e8bb9104e 0x1a0429086870d16)))) (q (q (q (w 0xe941538181018a 0x17b634283e302fe 0xbd22f7c88f0c91 0xf8c2f686810a42) (w 0x5fc0c082a7074a 0x17b60db847885eb 0x2942b980fb024d 0x14c37281dc8d43)) (q (w 0x1a840208311087a 0x1a3419285ed0ca2 0x19642b8879f0a42 0x107427585b90b5e) (w 0x1a240bf83a507c6 0x4fc26585fc887b 0x1a1c30b843d0256 0xbd41e186810822))) (q (q (w 0xc0c17d80c50302 0x5fc1bd82a7081a 0x2ed40478a4085eb 0x1d5c342863d0dee) (w 0x10742dc85af0ab2 0xf0c17a86870c26 0xe941f180c50302 0x1f92062c17f054e)) (q (w 0xb74414417f88fe 0x31606286928303 0xa9e1cf80a51335 0xbd634a85a50c7d) (w 0x31221ec51f0189 0x10444944cb8a3a 0x29435082dd0742 0x2dd41f186f10daa)))))) (q (q (q (q (q (w 0x11c426245ed8d32 0x88c346447182ea 0x1a04343868b0c5a 0x10f45c18685098b) (w 0x2943b546958996 0x1d6645082af0742 0xb743b4c8a506a1 0x1dbe5a58bb30f2a)) (q (w 0x2941d082af1141 0x1d645c183e30ede 0xe840528b1c8eb3 0x10f43ac88a1055e) (w 0x1d6606286950996 0xa9c1ab85ed0d29 0xa9e13187590862 0x13142f6cb350d0d))) (q (q (w 0xa9c21e84cb0d0a 0x22845b18a9c898b 0xf8c34b86c10c8a 0xbd45b188a08d2b) (w 0x2ed42f742f587c6 0x28c45682a28bdf 0x17bc3ab85af0c32 0xd5c34a82f50ede)) (q (w 0x3142058409117a 0x1b9c36542f587c6 0xa9437484dd0d7e 0x23c2d383a10b2a) (w 0x37416e8a9d1432 0xbd434c864d0daa 0x28c3c942f587c6 0x184c45082af0742)))) (q (q (q (w 0x31417a872b0d0e 0x132c26282a7087a 0xbd65658650854f 0x21f2153c2a70d09) (w 0x22cc20744098a26 0x10f643e842f0606 0x1caa262c29d122d 0x6dc32844098812)) (q (w 0x31420482a68a27 0x10264908686854f 0xa9e062851b054d 0x10bc2f7c2af1351) (w 0xa9c21186868c33 0x1b5444d87ea8d2b 0x11c402f80c28d2f 0x16bc3ab8697134a))) (q (q (w 0xe9402c85ff0836 0xc31e40598146 0x12ac1c380590bda 0xe943c986810476) (w 0x15cc02985f48007 0x28645e280cf01ae 0x10742d7875705ba 0x104413868c80b3)) (q (w 0x28c02c812b024e 0x84c20e405985ba 0x1a2c02c85ed1546 0x1e4c34080030ca2) (w 0x132c1d283e30d2a 0x108c1bd84c50792 0x10f43954003854e 0xa9c06284230006))))) (q (q (q (q (w 0x101c34340038d0a 0x14b202cc0c50006 0x2864004858d01be 0x1e7c3ab86e7113a) (w 0xc94413841b0b5e 0x1dac5a5843705ba 0x1caa004c6f11766 0x1a844f340c38f62)) (q (w 0x1a3416e88270082 0x1a0406186510d16 0xae416882c50012 0xe941f183870792) (w 0x132c15386ff06f6 0x314001840b080e 0x287c395400980b2 0x2437f837b0792))) (q (q (w 0xc2058407054e 0x1a32001c685018a 0x146c0014009864a 0x86c42b4003818a) (w 0x149420840598b6e 0x193c41686b08187 0x31635186390dae 0x18b431e80d50eb5)) (q (w 0x314340868d0d16 0x1324113883c818b 0x194206fc78102ea 0x1e0414080df018a) (w 0x19bc5bd87930436 0x109c1f180030186 0x2b1c51d40c38822 0x1e4c10d8b890b6e)))) (q (q (q (w 0xc33780c30862 0x18b409c8bc88187 0x109c061812d0c2e 0x109c20840c38822) (w 0xe842228230818b 0x1e4c10d80a3049e 0x2da206fc411077a 0x37c21886f114ce)) (q (w 0x19bc06183bd018a 0x21ea061c4110006 0xc39140c586ea 0xbec47380c31782) (w 0x2f0406284150606 0x1a140618a130822 0xb741948bba8187 0xc1c345868d0bfa))) (q (q (w 0x104429180c2818b 0x37e02f80308187 0x69a109c2dd1789 0xc9c43a41a78432) (w 0x9e410d8792854f 0x3ec07f80030cde 0x38207dc0c30a42 0xc3c1e68a19008a)) (q (w 0x107c2d7879f0eae 0x19ba022c2dd064e 0x3943bf40e18006 0x192402285f6858b) (w 0xa9c16e8bb2808b 0x1e543b58045164a 0x9ec0d3827885a3 0x3dc1f182d0834f))))))) (q (q (q (q (q (q (w 0x149407d80e1058a 0x2a42168c0030186 0x234405182610366 0x98610d8175049e) (w 0xb4629080e105a2 0xa240b181710c45 0x101e1028af5051a 0xb4606180e105a2)) (q (w 0xb14168840713b1 0x30c29280fb01c2 0x14841308b1c85a3 0xb4616880030ce6) (w 0x1a0434582130bf9 0xf8c29286510d0e 0xd5c449421385a2 0xe94168c39f0742))) (q (q (w 0x81c0cb8072880f 0x9fc0b180270b8e 0x3f41448103051a 0x30c3c9821b110e) (w 0x1484070821301f6 0x65c3e442138d0a 0x26f42e3819113b2 0xa24146827f02c6)) (q (w 0x1e4c10d888701fa 0x149410980fb0cde 0x3ee29080030186 0x39c5ad42138de2) (w 0xc06187230426 0x164378421381f6 0xc109872300b3 0x3ee07d843107fa)))) (q (q (q (w 0x3ea109ca3909f1 0x3943e540fb8a42 0x101453488bc8817 0x1dd40c0443d8806) (w 0xb741e68b4b0b4e 0x10ac3b586e11766 0x2bd2238c35707c6 0x25ac463817112d2)) (q (w 0x98421188bd08e2 0x1c92130c4050806 0x76c2b585e9018a 0x65c3e483071392) (w 0x58c0cf85c7156a 0xa3407f865104fe 0x221c07382810512 0x12e41d08471014a))) (q (q (w 0x29a44b5843d055e 0x25aa21ec26107c6 0x98621e82610bde 0x9842db8807110d) (w 0x3ec3378527087a 0x1b4a130c0030186 0x3fc57a443d864a 0x1f342f14471858a)) (q (w 0x1b1c36086c30302 0x182c10087ba898b 0xa9e3b4864b054e 0x1042618ba10a01) (w 0x15642f4811b1602 0x1b4c1a885b90b62 0xa9c16e86d70c92 0x97400880cc854f))))) (q (q (q (q (w 0x131415389d90c26 0x40414680ff02c6 0x2bd4222843f0502 0x23d41cf839d011e) (w 0x11c4215852307c6 0x11c607e8ba4854f 0x1a02265c4b915ea 0xa9e33784cb054e)) (q (w 0x256a06fc0e501bd 0xc410080410bfe 0x13144c180a70c26 0x9bc06f80fd02c6) (w 0x1a0457a8281051a 0x238427a8305097e 0x23d421582a70786 0xf8c291866f0996))) (q (q (w 0x5d427b88d081bf 0x19bc26580df156e 0x1a6c297846c81bf 0x5c450142a78d46) (w 0xa34512816288db 0x19bc06f898115ea 0x98407d8baf0006 0x6b446540df8186)) (q (w 0x28144a580c48997 0x1e0425a850104ba 0x67c32888f502c6 0x1a0444388cb035a) (w 0x37c337839d087e 0x98400180fb0186 0x170c52f868a89f3 0x4ac343841d0b5e)))) (q (q (q (w 0x39c13d8381033e 0x10f2297c3a50856 0x10f6189831105ba 0x148c1f1852f0d01) (w 0x238418283c311ea 0x30c130866f09f2 0x39c13c44f98006 0x30c33784f90972)) (q (w 0x141434944f98006 0x1a0421584c50a0b 0x5cc124452f87c6 0x1a2a2c6c21b1526) (w 0x1e7c18785a785ba 0x252c2ff841b0b5e 0x1b5a2f7c1250082 0x67c2618a5f117e))) (q (q (w 0x16bc2e1827f097e 0xa9421e460b883a 0x29c01883a30082 0x1e7c140860b04de) (w 0x25fa1d1c41d0b5e 0x184c1d183570b4e 0x1a04262842b0bde 0x2ebc29783a50786)) (q (w 0x3fc08180fd0502 0xa3414481630b1a 0x148c215866f09f2 0xf8c00180fb0186) (w 0x67c06243a384c2 0x283c0a1827b018b 0x1402072c65101ca 0x117c50284b71666)))))) (q (q (q (q (q (w 0x27645568044898b 0xe7c40b808f060e 0x12dc0b28189031a 0x131412e85010892) (w 0x9c0d6816308be 0xf8c073827904f6 0x1a1c4c0852301ee 0x148c337868101ca)) (q (w 0x11633788870ca2 0x11414085050d0d 0x1161f185230d02 0x188407bc0951615) (w 0x1a2a13cc6670c96 0x2e140b2844b085a 0x15643cf8279064a 0x10742dc85af0ae2))) (q (q (w 0x4ac0b1845f0d0e 0x9ec1c0819f035a 0x1944340898101ce 0x3941e18887074a) (w 0xc1429183e30d02 0x17a4284869281cb 0x112c0b281dd0ad6 0x12ec183845f0986)) (q (w 0xe6451c894b02c6 0x260409281230082 0x178c34543818ca2 0x15642f4869304f2) (w 0x184c20e85b90b62 0xe9432883810d0e 0x207213cc6810786 0x3fc13c821b0426)))) (q (q (q (w 0x39414080fd051a 0xff4206866f008a 0x98429180df0746 0x3ec061800307c6) (w 0x2bd439140458d0a 0x37e00180c3008a 0x10c440385b70de1 0x39406f805881cb)) (q (w 0x11421883fd0e46 0x273202cc5230006 0x11c444340df808a 0x31434040e58436) (w 0x39c07f807b04fe 0x2344535888702f2 0x394328821b1556 0x3ec33780df0862))) (q (q (w 0xc1417f80030186 0x10c41fe8059081a 0x1c8a022c685008a 0x1660018045173a) (w 0x112062c8a90e45 0x19f4062872316fe 0x30c2028a6912d6 0xe02c8003008a)) (q (w 0x12e450280150199 0x9fc0b18a9101ca 0xa24080828d1376 0x109c1628af501fa) (w 0x101429287fd0546 0x1140da80c30806 0xc0c17d878c802b 0xdfc55b86f080b3))))) (q (q (q (q (w 0x2e7402c840d06ea 0x560018045002a 0x1bc421786190a51 0x562928015008a) (w 0x5441780e71711 0x5600180450186 0x1661ba837b10a5 0x239a061c9c903b5)) (q (w 0x164206830305f6 0x540228b9d0e22 0x199a001c5230006 0x38200ac6cb02d2) (w 0xc0c17d84790372 0x2e743888059081a 0x1a2a001c0450006 0x2bd2022c62d163e))) (q (q (w 0x146c3c940c58522 0x1e02072c00301bf 0xc070821b0a2e 0x1641b3400381ca) (w 0x1b7a02cc00310a6 0x19a2070c4e109ce 0x233a070c0e10cd6 0x18ea072c96b14d2)) (q (w 0x18b204cc6150132 0xfa455c40fb828a 0x40616e85c481fb 0x99a0a2c1330bf9) (w 0x1a2c316866f050e 0x1bdc55241698d26 0x12408d4179822e 0x98616f87628427)))) (q (q (q (w 0x41a13cc8990621 0x8040b142c5806a 0x9409142fb83fa 0x3961fb80e48607) (w 0xc161d683af0b15 0xdee0f981f905e9 0x1fca1c0caf70621 0x15c18e439985da)) (q (w 0x9e613c811a8747 0xe261b683890b05 0x29ba1d6c0510621 0x146c125839f0456) (w 0xbe41a6422b8a02 0x109e3d389e2875f 0x29f2216c0d30231 0x644516444b81d6))) (q (q (w 0x12de320811a88e3 0x16bc21044c5808e 0x14165a68b0a89f3 0x14a608386eb0199) (w 0x2cba297c30108f1 0x30403d458380ae 0x11e22d3c03f020e 0x57c23345c58922)) (q (w 0x182e19287528bdf 0xf7a170c2e10b89 0x108434345c581e2 0x1a1c1f480fa8c2b) (w 0x1f840b140fb87ca 0x282a30cc1b31402 0x5d42274621864e 0x190603883548c77)))))))) (q (q (q (q (q (q (q (w 0x19260e581cf00f5 0x1814360861b0c89 0x70c0df826a8c37 0x3742ec872c837f) (w 0x19a60768a948387 0x19da335c06115a5 0x5e4339469589c6 0x6ac58341798c5e)) (q (w 0xe3e1c781168357 0x2142317c0510239 0xf9420e469788ca 0x1a8616e88768d33) (w 0x8260af81610411 0x7c40ca80410701 0xd420b8c1711306 0xb7c4c3438187ca))) (q (q (w 0x1ac638c831b063a 0xf42360c32f083d 0x79418e46c787ce 0x16e02d831c83cb) (w 0x1a0a365c0d315b9 0x2d043e846d589ca 0x1a0a36fc1dd03be 0x19643f786e789da)) (q (w 0xc7a374c31f004a 0x35c3634753805e 0x10842a385b28d8f 0x154107454780d6) (w 0x6cc3acc62303e2 0x1ae406e867a8eb7 0x1dbe5a486868ed3 0x155a3bac3611541)))) (q (q (q (w 0x2a222abc795014a 0x15c42ac81db0236 0x2b84069875c83b7 0xd5616583548ebb) (w 0x4623c6c4e30d1d 0x1eee023832f161e 0x17323e6c2eb15c5 0x1f460da81ed0312)) (q (w 0xf823f2c1b913d9 0x1a223eac3df0faa 0x214c2a748078f1a 0x20a610d8806902f) (w 0x11e426b82a10931 0x117c21a8b650a02 0x258c4148a2508da 0x6cc121821b02ba))) (q (q (w 0x1d6a414c0630052 0x91c4a886230396 0x1d6e01288290a42 0x17da061c3070185) (w 0x19122fbc64b13a6 0x18fa309c6130ede 0xbe429745f78bee 0x29410d879a8a5f)) (q (w 0x1dbe0f886508c7f 0x21e2414c37706cd 0x20b60798a87072e 0x2612417c5050d0d) (w 0x164c2ac85e90a12 0x272434083130b32 0x6c0a982d90c92 0xacc21a80a30f82))))) (q (q (q (q (w 0x205c2268449054a 0x86c2eb899502ba 0x18f2324c281048e 0x191242bc5591616) (w 0x1e9c55346438c86 0x10d4431886d9616 0x214c1ce885f054a 0x18f434087990d06)) (q (w 0x19241468a7d0932 0x130c31f808f04e2 0x148c1a684f309ea 0x135c1508823053e) (w 0x146c582821514de 0x1a32138c5210436 0xeb42b1864994a6 0x1124152882b086a))) (q (q (w 0x28c429839d02a6 0x15543cc85950d06 0x18f4340808f022e 0x33c012801f01ce) (w 0x158c138827a8ac7 0x135c14f82a1069a 0x13d4279821514de 0x148431f85230a36)) (q (w 0x205a138c21b048e 0x6b421a816310be 0xa7c27a82710372 0x146c10a8a6f09ae) (w 0x39c16242718436 0x158e09585ed13b2 0x91c0d9875b03e1 0x117c403475b8a36)))) (q (q (q (w 0x201c22f8a7c902f 0x218e0ce81629057 0x18f434f882f0db1 0xe945b2844d0db3) (w 0x1944047882b0a02 0x54c308482f804a 0x1d8414e82ff0146 0x1ae2208c4110faa)) (q (w 0x1c943438351087a 0xa942f485950b5e 0x113c2a985550de6 0x10d431e88070236) (w 0x1f0420883df0bae 0x20bc4cb899502ba 0x90c047821b04e2 0x146c2918521048e))) (q (q (w 0x7401480410ca2 0xa0431f875b00ce 0x1402208c02504f6 0x90c04480b709ae) (w 0xe0c1da8500887b 0x85421e80a90116 0x153a21ec63f0486 0x113e1a682a1114e)) (q (w 0x66c0ca82b500f6 0x13ec53e846308be 0x86c1ef8563087a 0x9401485210a36) (w 0x4ac3ad8067003a 0x18fc29184110bda 0x33402c80a880cf 0x118c22f819b1216)))))) (q (q (q (q (q (w 0x9ec3d584fb14fa 0x153c0518612887b 0x10f42808b65089a 0x4ac2f680670a32) (w 0xa4012827b0822 0x18fc12382430436 0x157c01840678a46 0x1b642f685630206)) (q (w 0x1b62081c3a504f6 0x22c08180e70bda 0x23c05183bf076a 0x11342a783a50a46) (w 0x158a081c65116ca 0x2c1426b82710706 0x1d6c328851b0a46 0x65403942718c7e))) (q (q (w 0x39c53e80350336 0x104609585ed13b2 0xc3c21ec5ff0c91 0x272434088570b32) (w 0xebe16683ae89af 0x1e403b80b902a5 0xc416c84d7075e 0x20ac4cb8995039e)) (q (w 0x1484047821b04f6 0x10443ad86510a36 0x2e631f852300ce 0x7cc19084a10d19) (w 0x27520e7c07300ea 0x73c183868d06a2 0x1a040518a6302a6 0x1e6429c85af0d06)))) (q (q (q (w 0x18f408b85550de6 0x3cc00f80e70bae 0x114420880b9019e 0x146c291808f0436) (w 0x148431f875b0ca2 0x40c28040b980ce 0x85410d80670172 0x18fc29082470486)) (q (w 0x218a033c2710eb6 0x17b205cc20b002e 0x2e436c812b1562 0x28c1df83b50116) (w 0x11241d2882d0a9e 0x10d4328808f0a02 0x4ac03989d88173 0x1dc4cc844e8207))) (q (q (w 0xad40178021004e 0x12dc2ee85f682a7 0x54c18389c903b6 0x117c0cd81950206) (w 0x114427d816308c6 0x6e4010802f0172 0x9c1378275035a 0x19441388067033e)) (q (w 0x86c291851b0eb6 0x91c121808f042a 0x58a033c63f0a42 0x85410d81ad102e) (w 0x201c4d686828173 0x175a0a9c4350f32 0x9ea0e7c0f301ce 0xc7c0b1802503a2))))) (q (q (q (q (w 0x2cac219843f08be 0x2e40a982ef08f2 0x19c12382150436 0x1134158879a8173) (w 0x86c1778b2b0866 0x2e605c8067048e 0x86c05c815300cd 0xbbc21a4067848e)) (q (w 0x26ea05cc9ad0fe6 0xdc16741538afa 0x82e16e85d083b7 0x1a2a10ac3e50d41) (w 0x9c624e869308fe 0x1a0431e89e70089 0x3541c78882859f 0x19ba1c7c7570de6))) (q (q (w 0x67c16c85b701fa 0x3f63ce88b1085e 0x1a2c23f85210d19 0x142423e84c301fa) (w 0x3f634883e90a16 0xa0414388870cdd 0x1a241c785e701fa 0x1e6427686590c7a)) (q (w 0x1a1a07ec4df09d2 0x46210ac681042a 0x1a421c7c0dd0002 0x104626f83af8a46) (w 0x2342227c84d0d0e 0x1e02231c25702e6 0xa34443449d92ce 0x19bc10d8463093a)))) (q (q (q (w 0x196431e8689089e 0x1e6427686910c5a 0x3f607e84df09d2 0xc42227c1fd0ca1) (w 0x86c56c43118652 0x62c3e78162893b 0x213429186be8987 0x191c27483870dde)) (q (w 0x1ecc5ca44d789d2 0x1c441f45198056 0x17cc0b145e79496 0x1a9426b86d08be7) (w 0xbe418e44d789d2 0x1cfc32245f7863e 0x193a2ffc6c30ca6 0x13165af860f098a))) (q (q (w 0x932221c44310cd 0x1fcc59c406780ce 0x1be441f827e8c23 0xdf41b98ab68c7f) (w 0x86c31f87f90666 0x148439585211676 0x2b14555437d8d02 0x1852323c21b097a)) (q (w 0xd5c1c985a10b5e 0xe9c2938511156e 0x18544bd883c8c2b 0x10c43f986830152) (w 0x221c113808f0c8e 0x58a30ac8d11526 0x213c054464984aa 0x191c21887f30c2a))))))) (q (q (q (q (q (q (w 0xbc18f82a50c92 0x9cc0e381b9004e 0x234410d863f0642 0x2cea139c887044e) (w 0x17b409685230146 0x1a1c1f388c88c2b 0x154c57686930a3e 0x18f4342862d022e)) (q (w 0x3b407986150c8f 0x9cc13f80cf01ce 0x18fc19088870502 0x17f2139c08f0436) (w 0x191c09785ed067e 0x3b4079863d0c5a 0x221c14080cf01ce 0x23c10d863f0642))) (q (q (w 0x10c41cd881c8c2b 0x58a31fc31f0e3a 0x18fc0b98445120e 0x71c013802f063e) (w 0x9cc30a880d108e 0x71c2614273910e 0x144455541c7901a 0x200a261c21b097a)) (q (w 0x130c22281630992 0x71c0168025063e 0x93c125818b045a 0x1a0410d888704e6) (w 0x71c478427386fa 0x71e10d824b049e 0x263a033c0670491 0x2a2125c29f06b6)))) (q (q (q (w 0x2d54218437d86c2 0x17f2261c99d06c2 0x1326316863d025e 0x2eda288c2631681) (w 0x5740ed461587d2 0x1466012851883b7 0x186231fc0ed15a1 0x5342d3461981da)) (q (w 0x191e1948b6a8b4f 0x1862324c1f90f75 0x12c323461980be 0x11ae1f2846a8c8f) (w 0xa2e147828b02c5 0x46a350c0f31749 0x24e418d4427884e 0x34c41046a58dda))) (q (q (w 0x27a41e846bf885a 0xf340678abe87a3 0xb1c22146d987a6 0x110e23f8744858f) (w 0x2662179c2f905e5 0x12fa392c0250052 0xf9430e45898b12 0x108420f83a90c4a)) (q (w 0xdac022461d870e 0x11634286870d02 0x4b22d6c5ad079d 0x43a312c12b0212) (w 0x4223adc0f5003e 0x156c33f46a98d52 0x1a8c32786d70d7a 0x25e40ca89828c9f))))) (q (q (q (q (w 0x1d8658486508daf 0x2a6a3ccc0dd14b9 0x4623ddca991042 0x216a3e7ca9b16ce) (w 0x1d6c31247d58312 0xb5c38d46258256 0x4ac08585ec85af 0x22c0ab810e8e37)) (q (w 0x2724183873a8ff3 0x177e2ef85ca8e77 0x5bc3c3819111a1 0x200e1d886168f0f) (w 0x201e00e80250219 0x2cda084c75b0211 0x18c0f8475b8406 0xf7c1b283e0902f))) (q (q (w 0x5d40db881686cb 0x11d40e4847a9057 0x20be1768b8c905b 0x20f61f2851d0d25) (w 0x18b44ec812b0e4d 0x4f634385fd027a 0x1a1a004c0090835 0xc94340441b973e)) (q (w 0xbc4460484f8d1a 0x216e1788b8090af 0x1d62431c1fd13b1 0x1c5c19c4759836e) (w 0x9aa19cc2ab0666 0x197a285c50b0aea 0x1e3435a457589ce 0x1e3600186cc8e2f)))) (q (q (q (w 0x19cc06a8aa30c55 0x2c3432840d59532 0x21d601483088c57 0x2a0243bc7fd119d) (w 0x21ee34685fd060e 0x183243ec7ef0005 0x1b72306c6370286 0x1bcc19785af13b6)) (q (w 0x11c069842d1066 0x2ba42a148838c7a 0x156401981dd0236 0x12142a388330ae2) (w 0x242402385b9090e 0x189c31c841303f2 0x1a1c441863516da 0x1222242c0690c62))) (q (q (w 0x6841b8832b057a 0x1b044b08509083e 0xa1c1f787c704d6 0x154c2f4857701a6) (w 0x11c21686f30b5e 0xfac15f82f68343 0x1b042508733037e 0x1b7419781f90c92)) (q (w 0x14e42b685af0342 0x154c2aa86f30aee 0x18f402380d3085a 0x18c434384850c5a) (w 0x13c40c241a180d2 0xb042c384a0837f 0xedc1cf42bd857e 0x20fc48d42c186ba)))))) (q (q (q (q (q (w 0xcae273865885ef 0x1a421b8c0270251 0x1a1c1dd83eb89b6 0xb7407d8bc505a2) (w 0x1a2c095868f0d0a 0x1a341838a8485a3 0xa0426d86910a42 0xb442e2863f07c6)) (q (w 0x48c0ae8a950d26 0x2940e3868f0082 0x19443c580290d16 0x15cc02985fd00be) (w 0x3fc28b899487df 0x71c2e2863f04fe 0x15cc01480a50246 0x5cc54a8692890b))) (q (q (w 0xfbc2428ac905a2 0x14c48d86510bfa 0x48c0e3805f0f16 0xfbe2b98041014a) (w 0x19a4243c25707d5 0x10405282d10d26 0x1e2c02f86510d1e 0x562168c0530bfa)) (q (w 0x136c34882590a46 0x14c16884870896 0x48c2b983ef049a 0xb4605281c70d1e) (w 0x6bc13d81d10e71 0x121c12641af94da 0x71c34781af014a 0x6be2b980a5049e)))) (q (q (q (w 0x2b2423c81d1151d 0x9043c5830b0052 0x71c1b8827f04f6 0x6be2b981af014a) (w 0xa424287bf0fc9 0x6be0d78573004e 0x15cc0d7802705a1 0x90621787da835f)) (q (w 0x1caa127c0ef1421 0xeec39542d18a42 0xfbe128816286e3 0x90627482410d11) (w 0x941208a110d05 0x9442389cc8483 0x1a3453086c0890b 0x148428d81330d0e))) (q (q (w 0x196405186170a46 0x1bcc2d784eb0e56 0x374344808f023a 0xdc434344878cde) (w 0x1a041d083a50afe 0x1a1433780dd0bfa 0x148c39543718c7a 0x1a1c4ec87a88913)) (q (w 0x121c1b882a50912 0x17f4242866f01ba 0x17c02a86810c7a 0x904342804100c6) (w 0x19bc13989cc86e3 0x1a14346864901ba 0x17f41b886510482 0x122434389d905a2))))) (q (q (q (q (w 0x9c014847908fa 0xdc602b830b0c7a 0xfce23a83f308f5 0xac423dc2ef12e5) (w 0x111c27d8932890b 0x25bc50f82a2890f 0x142601a883489f7 0x145e34683070fe1)) (q (w 0x1a3227ec4fd00cd 0x150e34385fd0826 0x1e3a2a3c0631751 0xd0c151857f8582) (w 0x28c2648523068e 0x1e3a2c3c12d0bda 0xa313c5ed0a46 0xfc44008627123a))) (q (q (w 0x28c1cf84290992 0x4ac09683bd0b0e 0xb2406346278bda 0x10a41cf83750c4e) (w 0x161c0518955077a 0x161e09685ed0256 0x161c34184110bd9 0xe437c80308c4f)) (q (w 0x18d602b883f05c6 0x1fea31cc05f0ca1 0x25b430c463f82be 0x29c230cc1b301da) (w 0x14563ce895f0a2a 0x112622481991499 0xb5616a819b08cd 0x48223bca5708ed)))) (q (q (q (w 0x19a6071864980a6 0x1ce64d4839b1335 0x10f23d4c4f51565 0x33c09147bf8a46) (w 0x6140ee40fb81f6 0x1a4a0c2c1f90942 0xafc25047c78a36 0x19442fe81f9030a)) (q (w 0xd642ce855d0efe 0x33c1b6812b0106 0x20ec4138351079a 0x174c3e38a5907ca) (w 0x1e7c2b887a30b5e 0x1efc18785990b26 0xc2c3c884e10936 0x1e42041c4e709da))) (q (q (w 0x148434841858a42 0x26b425381e4857f 0xa8a0f2c2b111fa 0x254229430f8bee) (w 0xed41ae885286b3 0x25437b436d853e 0x1d5c1ab8bb48937 0x68c52f82a6894f)) (q (w 0x1a6c0258608854f 0x1782153cabb054e 0x1e4428d855d830a 0x1ab4273868f085e) (w 0x18260308b608b3b 0x1a6e1b080ef1035 0x8a610e892d0451 0x8a41cb84f5097d)))))))))) (q (q (q (q (q (w 0x1674001803b01c6 0xed430488e10d36 0x139c34786ad0f22 0x8ec13184ed0d06) (w 0xa9c399868a8f7f 0x16e42d785710b86 0x61421e83070842 0x19a60a18668854f)) (q (w 0x1944334851b054d 0xeec1d280e30f12 0x1a6c2ce842f0856 0x1e441da860911c2) (w 0x1a3c27686830d5a 0x11aa153c7bf09ce 0x11fc16e883b04ca 0x1a4c34586810d0a))) (q (q (w 0x16bc3ab85c30d1a 0x1ab40c2843d0842 0x11ae0328b6084cb 0xe563d48395090d) (w 0x146c2ae894b04c9 0x1a3c4d0846b072a 0x1ab40c2826309ce 0x1e441da83bb074a)) (q (w 0xa9c11d84ed0d06 0xe544a5855c84cb 0x9944d9851b030a 0x1e4415386ad1342) (w 0x1a0c273868f04c6 0x1a2a235c23b09da 0x14e41ca86930a2e 0x11ac21e84210b66)))) (q (q (q (w 0x99432889b30a36 0x614273868f054e 0x1e441dd83a50d5a 0x1a1c11d84ed0d06) (w 0x13b434187910776 0x146c217848a84cb 0xc3e158830e854f 0xf9416e897d06a1)) (q (w 0x61434686810d0a 0xe6c2798446872b 0x38c1148129097a 0xa8c111862d0076) (w 0xe5435186dd0d7a 0x148c4cd83570d0e 0x17c1878003030a 0x26843c888ab124e))) (q (q (w 0x13b434182630d5a 0x1a2c273868f0476 0x1a3c3c886ad054e 0xb74041439589ce) (w 0x22041ae830e8107 0x121e2c4850088d7 0x58c1848201001d 0x121c26784d10546)) (q (w 0xbc0108003092e 0x188c0f88a970352 0x22041578445087e 0x13ce28d839f073a) (w 0x17c222839b1411 0x21f408685e08a2f 0xac01780210ece 0x8b4226836103c2))))) (q (q (q (w 0xe84050825f045e 0x12cc28083530a2e 0xa9c02f852309e6 0x146c1ca8263030a) (w 0x13b434186ad0f22 0x994273868f0476 0x1c44d385e083c3 0x7b4107894b06c2)) (q (w 0x28412f816103c2 0x14041a985170742 0x17c29184f30966 0xe540c282a704c6) (w 0x1ab43c882650a36 0x13b434184e70d1e 0x1f5c2f0455d8476 0x7b4107894b0aba))) (q (w 0xd4c12f816103c2 0x28425983610a02 0x148c27985170742 0x98c0c282a700be) (w 0x1ab43c8851b072a 0x1a0c273868f04ca 0xf0c23b09da 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,1094496220117393614),(2,1188999232510689289),(3,129207784661167),(4,12987588745134581940303),(7,1080987069898670224),(10,8855473083357954695207),(12,109412682432649),(30,76472675437228434505547921),(34,579423646275164631311231213582),(38,1823983689688825871),(44,69521389070625237620080840),(45,936862535235395729),(51,1121499123901980838),(65,393708457991703149919779348494),(73,1841989291702673426),(75,86441406191725022686732313),(76,963870386419859479),(78,56825306493165181198278796),(88,1072082975572320985181528924174),(92,8929264581400738447502),(97,91282754745888277596069930),(98,139100771704989),(99,65289816399338940839149704),(104,1841989291971141638),(106,8043618172539943247899),(108,1751932692720738310),(111,2072758),(112,16644980918),(114,8929264586899236511901),(123,86441110935733452277014553),(125,5866740224109461594139),(126,711637466708893728),(128,267427390608980068933149515790),(129,67706339863979995392180257),(132,544759510679549847462653173908),(138,2170443156859309796560849583915022),(150,86871888822305),(152,3579078221848289452046),(155,12987016787981636984849),(157,85768416796697),(158,123159195025441),(160,100615985537177),(162,79167052046361),(164,1013428124329910414),(169,9298240006267967332522),(173,222104838832168),(179,3800263492206267260946),(180,94909975052706117683920943),(181,309519165923789295375412863002),(184,100953829121806994521063503),(188,86446239720617418101612566),(191,896306371543924372040243961903),(192,109412398870107956041179215),(194,1974327),(208,623994323613861535828511416337),(210,2140029502325308669958),(211,8965964399368870363290),(213,1058442131310518414),(215,968376736504078490),(223,1621353596187115559),(224,711654513233231905),(225,27506087995559712257204238),(227,1094477526070411414),(228,130304208887976),(231,1135030263950303325),(233,138554573168781),(237,6494033124652429222030),(240,8560077467551156068384),(242,72846304045475188767637681),(244,1139544308938367151),(260,131953543487662),(261,264946674421302465400494309390),(262,1013431422864801934),(265,10551893412126692392977),(266,67707446519986385519370257),(271,1089973926376063130),(273,279806791223248854758038175773),(275,103916131229862),(276,66497783087353573571510412),(277,616567288136468207895427080342),(280,76171477315281164491440278),(288,133606435152015),(293,1139531116678127770),(295,1094495120403980431),(304,8523382168583667310797),(306,977368534273679392),(307,11585037196439035723823),(312,13577938674006771957840),(313,133603213631566),(316,6775032974612055878588697816588302),(325,139100906021032),(329,139100905865373),(330,584374197137547170308611612812),(333,216059672625224),(339,1121529913650503855),(340,15053002578592818323462),(350,279801350429790208583092281358),(351,1974392),(352,1094492921246458006),(354,8117288054694580748433),(355,131957033328807),(359,579418203895141861473017782304),(360,1974502),(362,136355549880457),(363,39216931939441972540383522010923368584),(368,1139539912234213546),(370,1139539913039519898),(377,1053962173599563979),(378,127005875372078),(379,114363102126230),(381,98967926202513),(385,87971601760399),(386,1837521980254421017),(387,131951059410991),(390,12322906976431257542726),(391,8523364152535823220878),(392,12322933991431280402446),(405,1491059),(406,13577312604388663763017),(408,8966131047950527881366),(409,132505379938511),(411,123709286916303),(412,1085485721925050569),(414,1085491219147604166),(418,132505379938449),(420,132506923425967),(424,12987016787981905813536),(426,8855446081008154804368),(428,240186966941122062539573903385),(434,1089991520709853338),(437,119857237205085),(438,9187573049875075080398),(440,73450914547249491540689039),(445,1040432126820229137),(446,8966104024150317400215),(448,106390084321065885076414496),(450,73752592536779443454320793),(452,4206258514807447158802),(454,29319661219454985995280398),(455,18943669410329915171187442776304508942),(456,10551929462364255281166),(458,76170665352260304647938080),(460,1040451924875927694),(465,114363102445713),(467,1117015863091470423),(469,70428415436174596618125454),(470,12322785372643577421855),(471,1843320),(488,27808651518889292021841934),(490,8154447287659701821638),(493,990912328639266973),(501,2031731),(503,833266547921584281),(504,123709890977992),(505,581900130225930512271197724686),(508,139103053766856),(510,133605831188693),(515,532359555005559852862892752910),(516,123155504037921),(517,968376734893449369),(520,1843287),(521,12987016787981636993041),(524,12766200861180406939674),(525,123155772473377),(531,279803768244540444497489870862),(534,10551803340134145040398),(542,1080987069696835665),(545,309519165923789306921090285597),(548,9150666051479267647654),(549,8080516178031825715357),(551,97318390079534),(553,29319698112917294823981078),(554,1121498024188821655),(555,8338468814851498491950),(556,8892398125847945208020),(561,9187573050422951600297),(562,1080981022584717456),(565,73450766910246507081433230),(566,1121523314097250473),(568,8929061901823307538601),(571,9298240006267967348906),(573,129206509420719),(578,1058472920455176367),(579,616567893005278442977163165847),(580,1884385),(581,138554237534383),(583,1085496717980573866),(586,76171182140358783877128334),(589,86441553675610017862246425),(590,8966135553199758074039),(594,132503433502889),(595,15237960914989107077151),(596,132505044115611),(598,4612203982417885093917),(600,118207567044691),(603,14508844018487257410486286),(609,73450877604221746274427030),(610,41875428411633556984606132144085139478),(612,86871888756769),(613,103366643785885),(614,1139547611231699122),(617,76473598089726430331855014),(618,1139544311555645621),(619,623991301078203773051583553568),(633,22747329098213754984032886442226631585405758464142),(636,1855536378696826912),(637,1094503917571219660),(638,1121524412870746278),(639,131957033476281),(642,279803768576604364068803043350),(643,1878069771875745852),(644,544757696257672149703024877713),(645,37782916774041237999403034),(646,9150688574425945243852),(648,72544182901655031775617067),(649,15771983918),(650,9335147005214604091562),(651,69823841872944230693200031),(652,963884131993116827),(660,4239479217460481894408915371786376),(661,37783101309053563100954672),(662,26373931014),(663,129206643695786),(664,213308745809960),(665,27179237382),(666,62871558931738411075223692),(667,224853617901608),(668,3481969),(669,3514655),(670,3547451),(671,309519165923766794971811274812),(673,12987588814957059964960),(674,3350797),(675,1035941726299537583),(676,3514641),(677,3547409),(678,6369290704535133481679323430084634),(679,16242229462),(680,3023135),(683,1117015863561740384),(684,3547423),(685,18943669410329915909079727572120764447),(687,121510599155912),(688,6936818046562217615533),(689,8265132239754842243105),(691,986391134678106271),(692,3383599),(694,3481903),(696,3547439),(697,968374535870169230),(698,119858982183002),(699,3416379),(702,15772434587),(703,1117010919383310486),(704,2842959),(705,7674777867757506666632),(706,11585118278274758623261),(707,968374535803076641),(709,224306009833544),(710,75264598429064819509657769),(711,3763523140191885869062),(712,3023183),(714,3481935),(715,24181431311148993462222862),(717,1013431426891784399),(719,264946977058590268120166260767),(720,3383639),(721,73752592532275843088703636),(722,27808651527885493341773846),(723,4462667441652123926058495919726737),(724,2842939),(726,27808651527870649867649038),(730,3023201),(731,1099011914909311159),(733,12322906976431257542670),(735,133605831123122),(736,968374535937318927),(737,3383659),(738,990912328102273183),(739,623996742166819330510323900585),(740,2974049),(742,1058448728514674830),(743,4612208486017445355549),(744,24181431311140196295327758),(746,7416487435123968778406),(747,1135030266030686301),(748,1292583126337929242),(749,1094495120471548054),(751,13392746057516965945366),(752,76171182126839191989092411),(753,14020088508102268911676),(754,1914091971287842864),(755,932341340938920081),(756,3416445),(757,27808651491856696322809878),(758,123155906789409),(759,1117024664621220021),(760,11585037196439035699226),(761,824257699667894444),(763,113813212414094),(767,326708294157513406181957256344753058005006),(768,136353804320784),(771,126456052187152),(772,8523373161384681005215),(773,34155733468823776454246414),(774,9150310227519171952656),(776,1040445326933213305),(777,123155906756641),(778,37782879876059936313393181),(780,12550791327),(781,38884462527692584542482336373040078880),(782,871585958027008451779867836448),(783,1094502817254269082),(784,29319845682389374684241934),(785,11812593830),(786,544759510679549846362738819105),(787,100615918420001),(788,41875550224940676663520618621694238746),(789,824251650273296430),(791,10551893420373029634070),(792,1008893188419747873),(794,114363102503057),(796,10671480878),(797,1040455772025577647),(799,131953543487632),(800,72543814259587258091184289),(801,9298167939323516395550),(803,4169432591649756012561),(804,720663361889681553),(806,136354878177310),(807,2810212435535938036314063761064562042285187104),(809,8264925050529462878257),(810,824246153520562329),(814,1094495120403939478),(817,15436791990),(821,120410483581087),(824,136353804664890),(830,136351925583930),(842,126456320385082),(843,39881302521181481559271841915175305356),(844,12987070831177367224352),(846,75263491412736369298186390),(847,133056343687246),(848,120409074057391),(850,1067469673812541582),(851,1121496924475826326),(852,623988277582909994478114914452),(853,136355549724784),(854,1884215),(855,16644751542),(856,8523382166934332252302),(863,18136064199188913963900942),(864,12987016787981905428497),(867,12765583798203610259485),(868,128658296979562),(869,18136064199188364073811982),(870,16644980966),(871,136355548913776),(874,1753203),(875,1040455770481967273),(876,856711332602670283501880361034),(877,136355683876942),(879,747788327911460538984306098190),(880,138555109589116),(881,1094495120471548102),(882,95667176218673),(883,1753143),(884,8966104021954247311542),(885,14832836817),(886,113813011112078),(887,16644882646),(888,16644882614),(889,3383583),(890,136354073329754),(891,10551947470165694996502),(892,13960339627),(893,1058459725644046478),(894,1094503917638443206),(895,119311441690777),(896,2892063),(897,279803768724178316658479456278),(898,8855148803293056737310),(899,16980426934),(900,1035928531555958934),(901,74962330121229603585056975),(902,119311240405195),(903,977397681265098894),(904,1135030266232520905),(905,116562125742280),(906,1139531116342493384),(907,133056343785562),(908,116562259992721),(909,67707963312575267686416417),(910,1035945575932575886),(911,3023151),(912,2482463),(913,136354878406714),(914,120410550632591),(915,113810192195741),(916,2031703),(917,2031846),(918,10551947470165694996494),(919,16980033623),(920,120960977592518),(922,1013397337400287374),(923,118211527385238),(924,601708682897674255939212263575),(925,4868288383930469227183953877917722),(926,127008023118031),(927,14508844000472858901004302),(928,1040449725315334286),(929,1044962122311065775),(930,37782916796570231252451357),(931,13577366650333239771216),(932,968361891486449817),(933,932341340871843994),(934,1753270),(935,138552827887740),(936,3514721),(937,113812742430862),(938,1292586425543950368),(939,3383643),(940,8855495597511828373670),(941,132503232192687),(942,37781108803954885181751310),(943,119861130215514),(944,842268247806033966),(945,1040449725382910154),(946,1139531116141191322),(948,8855419042361449373723),(949,136353267761230),(950,117659959279646),(951,93469629595694),(952,15101247670),(953,1040432131183337622),(954,1035948325248590006),(955,2892119),(956,932341891634380959),(957,136353804435486),(958,120960977592474),(959,96218006151322),(960,12617998514),(961,102816283836559),(962,1589797059895279630),(963,8966176068551893704873),(964,96217939001494),(965,10671480910),(966,9150621009984899178702),(967,2031858),(968,2031671),(969,2031798),(970,136354475720800),(971,1558365324012306458),(972,104576031409769848825667615),(973,1982678),(974,1094504467595583658),(975,3383631),(976,279803768576604378913216659487),(977,3416411),(978,968388282987126926),(979,2744607),(981,14832607381),(982,113811198918825),(983,13960339654),(984,1044962120432017583),(985,1040432130981970062),(986,1040443126635159694),(987,7896143326083057901743),(988,116560246309013),(989,539789007449265794708884676622),(990,113812004274351),(992,129206173802669),(993,1135039063399211180),(994,1080987070167130256),(995,2039932),(996,792727553399988360),(997,968361341596418201),(998,129207784661199),(999,86446239720617418101612558),(1000,1058448728514699406),(1001,11142315338119445266446),(1002,100617193595030),(1003,113812742340767),(1004,1058466322848465038),(1005,15772434575),(1006,32644945066126123295170586),(1007,103915594293390),(1008,96218677321870),(1009,96218408771726),(1011,3416427),(1012,309519165923712734181814820878),(1013,1035946125889749142),(1014,1013428127551529110),(1015,1094495120404332698),(1016,13577366650333239574576),(1017,1040449725315760270),(1018,85770296074299),(1019,995413729243398294),(1020,37222846537033850620862511810000060556),(1022,123709622509772),(1023,102261762416683),(1024,121510196502728),(1025,83571004678233),(1026,1135043461982617789),(1027,990895282651824271),(1028,87971601793169),(1029,1094477526070509718),(1030,1094477526070542490),(1031,119311374598343),(1032,113812742299790),(1033,1058466322915647686),(1034,118211594494102),(1035,113811198918822),(1036,1292586425544015904),(1037,120410617782426),(1038,1094498968359362743),(1039,127007620407462),(1040,1292566082363932698),(1041,14765744338),(1042,986391685037965471),(1044,134706416533715),(1045,1058472919918108847),(1046,1058470170803470504),(1047,120410416414877),(1048,1292586425275514912),(1049,29319698112917294823981070),(1051,1040455771018895529),(1052,1040449725517127830),(1053,12765709902292852490266),(1054,132497661468763),(1055,13960339611),(1056,29319845736440270149648410),(1057,1058472370632253585),(1058,34156139369260889183739936),(1059,1094503914618151066),(1060,113813011087519),(1061,130873857835166102444040214),(1062,37782510941182860168790047),(1063,131955220553809),(1064,66498742218954119836795020),(1065,8486475169637500305608),(1066,8486331036855090659496),(1067,1094503916765896861),(1068,1562802403186180128),(1069,1094503916833038551),(1070,1040455771153162409),(1071,1121523315976364201),(1072,1121529913046130869),(1073,8264938578374802260001),(1074,94904624852840169098043423),(1075,1080992019110232231),(1076,1121529911972389045),(1077,14020628946655025913948),(1078,23879015370789649801011222),(1079,614085967264501865862003212471),(1080,37783101309046414865981457),(1081,29319845686895725909377038),(1082,8707854109071897649292),(1083,73148535495876896238436553),(1084,120410617757883),(1085,111230030490288337657126959),(1086,8966113033551817031834),(1087,15839617250),(1088,1040450275608510671),(1091,133603280773303),(1092,1032515441575152628765896966170),(1093,34155069322960336895287313),(1094,972895729294188627),(1096,8117414163180929892500),(1099,76171292834334579537576138),(1103,972895731106177177),(1105,9335146994218279608473),(1107,8929206035155875692742),(1109,1121523315976626377),(1110,1040450275608436886),(1111,76171477315286115515269330),(1112,1094504467595583690),(1113,1139544311555875029),(1114,972895730301067417),(1115,1139544311555612853),(1116,990912325283471514),(1117,120960977551517),(1121,129207382007967),(1122,129207382007995),(1124,29319845686869884500394006),(1126,129205234262173),(1128,1094477526137757862),(1129,534854176828936409132123234440),(1130,10588913033502559690766),(1131,121510733349021),(1132,34156139261164601313984526),(1133,8560329705972183711912),(1134,1089973376687325334),(1135,1121523315238314134),(1136,136903762043084),(1137,136903761952921),(1140,616567892894588971334980010152),(1141,65288746528717261354746001),(1142,11621863147636018077725),(1143,121510263660744),(1145,1121514516997619865),(1146,1121529911972421813),(1147,9003105606939157643476),(1148,73450729886136926427529384),(1149,932332544577454225),(1150,1044962122311327951),(1151,113813011087505),(1152,129206509420686),(1153,129206509420689),(1154,1040449725382910150),(1155,8966135536155247419546),(1156,34156139337730741036646417),(1158,10551947470165627813902),(1159,9187568539678377894089),(1160,129207784571087),(1161,120960977600719),(1162,131956831314032),(1164,113808983597131),(1165,113810125045910),(1167,1094503916765667511),(1169,129206576603281),(1170,1121529913046376658),(1171,1121529913046393045),(1172,1058460275534569670),(1173,118211460325577),(1175,34156139369260888915304480),(1176,133055538471123),(1177,9150666051479267909830),(1178,113813011087515),(1179,29319808829438023770046493),(1181,63171945428472179177283610),(1182,34155991763778151293124625),(1183,96218006151325),(1184,824246703410585742),(1185,12765583798204147130397),(1186,1657452763560935472),(1187,74962367014719950362837190),(1188,87971601817742),(1189,10671595665),(1190,132506923163803),(1191,136353335009462),(1192,103366643802266),(1193,15100985431),(1195,16175120566),(1196,15436529779),(1197,532377691032703401500782886926),(1198,1058448728716075162),(1199,1094503917571096746),(1202,136353402183862),(1203,851283145454321821),(1204,103916399558813),(1205,123709890822301),(1206,102816485294234),(1208,1058449279075868826),(1209,113813011087535),(1210,119861331804371),(1211,1035927981598785678),(1215,29319845736440270149992480),(1216,1121529913046163637),(1219,1040448076048335047),(1220,76473081472792229632860314),(1221,1058472370632253615),(1222,309519165923766777377276010522),(1224,1360178899908419598),(1225,986407629500309702),(1227,1135011021960126620),(1228,986403230916870298),(1229,1094498968359354550),(1230,1094498968963571890),(1231,1094498968963571893),(1232,8966135553749580988598),(1233,1089973926376104090),(1234,1040432681274695830),(1236,1040455772025569454),(1237,1135039063399309484),(1238,1040455773166624934),(1239,986402131404865678),(1240,1040449725651321031),(1241,8523413693780991590574),(1242,8929260061856581927062),(1243,72543814313632103021019278),(1244,1044962121573064870),(1246,1094492919501873311),(1247,8486511180284925698087),(1248,126458401571015),(1249,129207784546474),(1250,1884247),(1251,1884374),(1252,927828394320977935),(1253,1491047),(1254,1884342),(1255,126457663111246),(1256,126458871070816),(1257,13577312602188029493265),(1259,131956831862896),(1260,123155906691105),(1261,12987070831177165439005),(1263,126456052301854),(1264,138553901629564),(1265,12322934001327489499150),(1266,1121530461661241528),(1267,113260301246479),(1269,96768768688283),(1271,9298240006267967332527),(1272,133055739748507),(1273,1040455773099507878),(1274,1094503917571063974),(1275,1094503917638443174),(1276,102816753819818),(1277,101716571013289),(1278,121510666354899),(1279,1139539913509134509),(1280,842269349196808334),(1282,7969961829223346978968),(1283,1008893738108059706),(1286,986391685037899935),(1289,1135028616763613340),(1290,123709286916241),(1291,129207382007965),(1292,12765628834750780792858),(1293,990912328639144093),(1294,13355929156955920621615),(1296,8523233530552564129959),(1297,1067482319471370445),(1298,1121523315976298665),(1299,614090803558139179633424580776),(1300,6863017556719449718934),(1301,1040450275608486038),(1303,128104850071694),(1304,8302021239699354034383),(1306,65288783476248604570755208),(1307,12987016787981637378080),(1309,9298276039463032750258),(1310,73450914556265487358607560),(1311,1058466322848104590),(1313,126458468417626),(1314,309519165923789313519502458912),(1315,8965941876972687024296),(1316,13356005721448725102634),(1318,9150666051479267508390),(1319,129208053096635),(1320,824246703410593945),(1322,1053967119656853683),(1325,1058472370632253582),(1327,13355924648408021327914),(1328,138544975421531),(1330,968375087236792473),(1331,76171477315281164759933111),(1332,1013431426757615773),(1334,842273747646120104),(1337,1099011914909573335),(1338,309519165923789306371401580573),(1339,990912328102273181),(1340,129207314825403),(1341,76171182131344440615600298),(1342,6899906535768945041562),(1343,1094478076094898346),(1345,76171182131347189461901482),(1348,8855148803289835233310),(1349,8966176092743230144678),(1350,1040432681274720431),(1352,842274846889312426),(1354,1139513522344231066),(1355,133605361377451),(1359,1035927981665935533),(1363,12322780866295170981919),(1364,1094495120404390089),(1365,9298253512116429856951),(1367,86441553765684210439544854),(1369,1099011915513651410),(1371,1099011913835569335),(1376,86441553675605619815735313),(1377,87971601760401),(1380,8929260079450915717270),(1381,127005875372207),(1382,106390084321065885076029457),(1383,113811266068650),(1386,132505849684113),(1387,1013430326238879898),(1388,1094498968896454834),(1389,10588940058399664103456),(1391,309514329630138465305336471574),(1394,129206173704365),(1395,9335147005214604058805),(1397,86441553765684210439553055),(1398,1032515441575152628214060523546),(1399,11142306355109513519118),(1400,309514329630174494103362068497),(1401,10588994101595125514272),(1402,103366643802269),(1404,134702188298408),(1405,14206428078128464511811598),(1406,14508844000472858901004305),(1407,96768164479022),(1409,842268248410013742),(1413,10551893420373096783894),(1414,824254950418817166),(1416,129758144454826),(1417,113259361722383),(1418,126458870521952),(1419,104576695564622343550132250),(1420,9298140877039728304144),(1421,136349105971216),(1422,136354073067610),(1424,1585388571379499040),(1425,8966158046450628026443),(1427,126456320933946),(1428,66196547657538609962229900),(1429,129207784521915),(1430,1094492919233421465),(1431,7674566196924947480712),(1432,136354475171936),(1436,1753209),(1437,2031830),(1439,98967926169768),(1441,128658296430698),(1442,74962256293718160368320680),(1443,8855491099955487432747),(1445,136355549462640),(1447,1884275),(1448,1094503917571096749),(1449,8154384211972057055372),(1451,9298140900131283918875),(1452,708167595791243854139286085654),(1454,584374197026853189020225249420),(1455,9298212957725321977899),(1458,119310837670039),(1463,940906974040123966614305194044),(1464,120407261962385),(1465,968374535937319057),(1467,1040449725315408022),(1468,1094495120403980438),(1470,73450766923757856256327884),(1472,1094495670428688586),(1474,11142761248908380553254),(1475,1085484072322023622),(1477,1135039063264977071),(1478,120410080870557),(1479,114852565058373787260248124),(1480,76472638732920062094139546),(1481,138548934877277),(1482,126458200187035),(1483,932333094467453073),(1484,842260002139545633),(1485,132506923425937),(1489,120410416078998),(1491,1089991520709894331),(1493,1040432130646196270),(1494,69291121041790809157195973726378098714),(1496,264946674421302480245042307086),(1498,12765561280206010277919),(1503,132503030833198),(1506,29319845682389375690997777),(1507,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125c1078b5d0249 0x6a4015802f0042 0xa8c31181f10006 0x11b422e844108d6) (w 0xd841ae851703c2 0xe5402f852309e6 0x61413182a70a36 0x1a3c13286ad0f22)) (q (w 0x786276868309ce 0x2b620f6c3a912fd 0x16444e94265842e 0x45c02180d8854f) (w 0x1e1436040438236 0x14b42a040d983f2 0xe562008a7686a7 0xf7416c83e310e5))) (q (q (w 0x2c841ec44f387c2 0x174437982d90b5e 0x13ce27980cf0232 0x8e6043825b0471) (w 0x2692112c2250ee5 0x72c548425b813e 0xb3e2c382ce8a2f 0x9da0d7c0ed035d)) (q (w 0x5d40f58a8d0a2e 0x29b40e585608a2f 0x6d40ba81eb0322 0x14b4033878e8a5b) (w 0x6d428b81750436 0x2b94251820e8a2f 0x27ec0ba81eb08f2 0x1ecc0148055151a)))) (q (q (q (w 0x7343ce44a3836e 0x2b2c0ca8b3f02c6 0x128c0ba89f7042e 0x1d64290878e8a5b) (w 0x8822a0c52d02ea 0x11c4251854102c2 0x194456585170a5a 0x19440f18aca82c3)) (q (w 0xc9456f86848443 0x1a4c343861307c2 0xe6c28d863d0a46 0x1a044f985730146) (w 0x11c6047863b02ea 0x115c23889ad0f35 0x10d421b823b09de 0x1e3c328817502c2))) (q (q (w 0x884015802f11ba 0x88632881750cde 0x884137827512a1 0x2cfc31142218ca2) (w 0x2a3442e817504a6 0x19440b084350442 0xa9c18842218f1e 0x15434085fd04df)) (q (w 0x1e3c277845700c6 0x1d0c22884370476 0x58421a863b054a 0x7ac0f987b30082) (w 0x88632881750442 0x11213ac0630ca1 0x21f43f788070a4a 0x1dcc30b80a90266))))) (q (q (q (q (w 0x85c113822f04a2 0xa401281ff02c6 0x18f40b084a50c46 0x19440ba822100be) (w 0x1d6a022c5fd04ea 0x7fe5468acb042e 0x1161108651008a 0xa9e26f83af13b1)) (q (w 0x1a1437186830722 0xa942ac879f0b76 0x274c13785dd0ba6 0xca431e845109fe) (w 0x1a1a1c8c5fd0d1a 0x1a4427881370a3e 0x174c3f886930a36 0x9bc188879f0b5e))) (q (q (w 0x7cc1c887b1054a 0x17c31e81610d16 0x1a3419486510442 0x17f413a8681008a) (w 0xfd41ef426f85ea 0x3744ec86930d0a 0x174c08e82130fe2 0x5c42cc879f0ab2)) (q (w 0xca431e81610d16 0x114346837b0d02 0x78c4d28025011e 0xa4468866f1596) (w 0x5d4110805f04de 0x5c632885fd04ea 0x18b45918ad70d09 0x1a4c23f875d11b2)))) (q (q (q (w 0x19bc346868b0a3e 0x4dc1c5868283c7 0x16542d787ef0622 0x2c8c2aa86f30d0a) (w 0x1a1c4ec84270426 0xa40b8816303c6 0x84410b808f004a 0x2a344d288d106f6)) (q (w 0x114346832904de 0x9d4340805f0c7a 0x8840b0865102ea 0x1fbc34140458bfa) (w 0x1a4452f84df0d0a 0x2d942c985010fce 0x17e152830b0622 0x1a4c1d2847f1211))) (q (q (w 0x137c348851b0a02 0x4de2fe8687027a 0x1a0415886830822 0x12d4015802f00be) (w 0x64421587b1151a 0x83c41b87d5032a 0x8840b0868b0d1a 0x1ecc0e2819f0bfa)) (q (w 0x5d402281ef03e6 0xbc308405f8ca2 0x15cc08d863c827b 0x137c2dc86830ab2) (w 0xc9c1d8813f0842 0x4fc2928686827f 0x17f4015813d0d02 0x94430b85210d22)))))) (q (q (q (q (q (w 0x85c3b9808f03fe 0x71402f820302c6 0x5d402281ef0f66 0x1a02022c6510442) (w 0x6441f7405f8092 0x1dcc3ea8a4682e3 0x5d40f787b30442 0x148410741e38ca2)) (q (w 0x121c09b880e83ff 0x2a3425a84b90a46 0x6540c8846d0d1a 0x1a440ff8837094a) (w 0x1a0c0d981e31672 0x71411081610d16 0x1040f781f30f66 0x4de3288175008a))) (q (q (w 0x1ec431e82b100bd 0x7bc3ea8195014a 0x18f202fc1750082 0x4f405286810092) (w 0x7fc10b86910ee6 0x71409b805f02c6 0x11402087b303de 0x88432881750bfa)) (q (w 0x18942ef8a5e808b 0x1fcc43e86850d02 0x67c015802f152e 0x18f402a866f0f66) (w 0x58434580a5110e 0x5c43b9808f044e 0x5d4224842b045e 0x88410b8a8d04a6)))) (q (q (q (w 0x8140fe820102c6 0x1a4459c80450ca2 0x58c10b8a8d04a6 0x88432881fd0402) (w 0x1163288acb008a 0x279c34288d51615 0x2a5c3f982730c7a 0x4ac1908b39014a)) (q (w 0x11404787c900ee 0xc1a02fc02f0042 0x4cc25b86870a4a 0x9cc31e89e7027e) (w 0x11404780a50fe6 0xbc02f8b390bfa 0x67c0dd80270056 0x65c0ae861703aa))) (q (q (w 0x5cc0cc89f70d16 0xe6c226405f808a 0x222c28e868c826f 0x33c07382dd0532) (w 0x19bc53f880d04e6 0x12ac21b823b0002 0x114023815d02be 0xdfc28784d8827b)) (q (w 0x4f43428823027f 0x11c08d8137097e 0x57c04785fd0266 0x1140b989f70d16) (w 0x12fa09bc0a50c7a 0x4f61be8823027e 0x452000c0011219 0x1dc316812d0642))))) (q (q (q (q (w 0x9cc01280e7003e 0x8ec000866f101a 0x18f42558045086e 0x279c09b813d0d0a) (w 0x137c34180a51372 0x65c4fb868b00be 0x23c02282430332 0x1a440b9815f0c2e)) (q (w 0x18b414386ca80bf 0x4561fc88d70d26 0xa7414f82d316f9 0x1a141be8823022a) (w 0x67434581a30002 0x23c21b823b13ee 0x5cc468866f0956 0x45634180450c7a))) (q (q (w 0xf8c345898d0d25 0x18b4411895f0e2a 0xdf406780e9005a 0x4de337861f152e) (w 0xc8426981d300ed 0xc441d68ab30bfa 0xa941cd85950d02 0x155443f87db135a)) (q (w 0x1a2c08e842f13ea 0x4dc342800101ba 0x116c16a84610d1a 0x10dc11d8683022a) (w 0x19bc255808f008a 0x18f40b9805f11a2 0x2a209bc69109be 0xe94229413d8732)))) (q (q (q (w 0xcfc23586870c26 0x26e43d784610642 0x18f404780a90562 0x17f409e868501ba) (w 0x4dc02089e7008e 0x234433780450c7a 0x2ce202fc17300be 0x17e348805f014a)) (q (w 0x5c29e894b02d1 0x113452485d50b96 0x92429082110d1a 0x67428d86930856) (w 0x68c0b9825708be 0x19bc42f842f0d16 0x1140ae805f0b1a 0x26e44f38114802f))) (q (q (w 0x11400b80a9070e 0x5cc02f825708be 0x17e06b862c802f 0x1e4206bc29f0671) (w 0x27d434741158a46 0xa8c155805a826f 0x23845be405b8e32 0x1a3a09ec3ff07f6)) (q (w 0x2084216413f933a 0x34e02380d3025e 0x112097c4c10d1d 0x1044341416983aa) (w 0x65e291879282e3 0x19420ccc5ed0c4e 0x1784337419d80aa 0xbb446b83da8377))))))) (q (q (q (q (q (q (w 0x244c51883d8838b 0x166c49541d385da 0x1a3a0e9c1d307e2 0xd8434741fd8f3a) (w 0x80e10b868e83ff 0x1a3a107c2190d1d 0x12f4347421389a2 0x86625d868e842f)) (q (w 0x1a3a110c4bf0d1d 0x12ac21a422f885e 0x9be25a868e84a3 0x1a3a143c4b90d1d) (w 0x12ac1b342d58966 0xc9e1ae868e8623 0xda219cc35f0d1d 0x86c347435d8956))) (q (q (w 0xd7e267868e8437 0x10ca1b0c7ef0d1d 0x207434743678956 0xdee423868e86d3) (w 0x1a3a1c5c80b0d1d 0x22bc347439190d2 0xebe25588a68733 0x1a3a1edc8b30d1d)) (q (w 0x228c34743ef8dfa 0xff61fe868e87eb 0x1a3a208c5bf0d1d 0x22c43474427924e) (w 0x10ce371868e885f 0x1a3a21ac8f70d1d 0x251c347444d91f2 0x115e255890e88a7)))) (q (q (q (w 0x26d222dc9a10d1d 0x267c34744618956 0x128e25588dc88e3 0x1a3a259c8970d1d) (w 0x12ac4d144b59302 0x12ee25589f08973 0x1a3a25ec4cd0d1d 0x28ec34744bf94ce)) (q (w 0x133651e868e8983 0x1a3a267ca730d1d 0x29fc34744d18b6e 0x13be468868e89a7) (w 0x1a3a278c5c70d1d 0x23d434744ff956e 0x145e4cd868e8a1f 0x1a3a296ca970d1d))) (q (q (w 0x176c3474541920e 0x158630f868e8abb 0x1a3a2c3caa90d1d 0x135434745898cba) (w 0x1636555868e89ab 0x1a3a2c8c8610d1d 0x22dc347459d95ce 0x16fe56c868e8b6f)) (q (w 0x1a3a2e3c8890d1d 0x8c434745d192be 0x1756596868e8463 0x1a3a2a7c4ab0a9d) (w 0x12ac36645db96a2 0x1786255870a8bbf 0x1b6a308c4ab0d3d 0x2de4347461f8956))))) (q (q (q (q (w 0xcc6198868e8c47 0x1a3a312c4ab1591 0x26f434741e983d2 0x19762558ba68c77) (w 0x1a3a070c4ab01c1 0x2e0434740038006 0x1a6e443868e8cd3 0x1a3a0d3c1a70d1d)) (q (w 0x2034347469f96fa 0x8ae255822a8d47 0x1a3a35ec9f70d1d 0x9cc34746cb8dd2) (w 0x118e231868e84e7 0x1a3a366caed0d1d 0x12ac10f41c7838e 0x1b6e2558930843f))) (q (q (w 0x1a3a261c4c30d1d 0x12ac05c437d86fa 0x1b8e25588288173 0xd92374c9250d1d) (w 0x216c34743658956 0x1c2e43e868e8dfb 0x1c5a399c4ab10ed 0x215c34747178956)) (q (w 0x1d763c3868e8eb7 0x1a3a28ac5150d1d 0x13ec347426584ca 0x906120868e89f7) (w 0x1a3a39cc7390d1d 0x11ac3474487890e 0x1d9e48f868e88d7 0x1a3a160c2c10d1d)))) (q (q (q (w 0x1274347436d86da 0x93e127868e893b 0x3921b8c3710d1d 0x2a2c34740e58956) (w 0x5e00b868e8957 0x1a2a09ec13d0d1d 0x1a1431e866f10ca 0x1dce1ab84188d1f)) (q (w 0x1e223c2c8ed0b09 0xbc3bc478781c6 0x22423bcc0650fe6 0x1854316478f8056) (w 0x127a30ac68b0d02 0x191632586450e0a 0x192e36289430c6d 0x20c2382c0c100e9))) (q (q (w 0xa5a04bc0970752 0xc9c19b479b8396 0x4823cec39d120a 0x3a41ee412181c6) (w 0x27bc46d47a983fe 0x1efe11789ee8f63 0x1a123eac1a9159d 0x26c44d4405f80be)) (q (w 0x185c09d86868fcb 0x20e04186848277 0x3b40d786d50d45 0x93c041868a8fdf) (w 0x1964273874d0ba2 0xa401380530fde 0x196435680410f16 0x2562041c0270fde)))))) (q (q (q (q (q (w 0x50c090424f9366 0x50e51781628243 0x227a3f7c7f50d25 0xfdc50d47f5877a) (w 0x201e02b89d88ff7 0x1e7615883970f39 0xc2c139865d06b9 0x203629087c49017)) (q (w 0x35e06b8713170d 0x1caa1d1c7190745 0x1c6418c47138a36 0x1c4c5af431980ae) (w 0x1a14337837115be 0xcdc30984b70d0e 0x104051808f0642 0x1b9418b830b04e6))) (q (q (w 0x1c4e5c3868d0ca2 0x14e440ec9451371 0x12dc2aa8165168e 0x184c190811b0e7e) (w 0x1c4c3ce873d0ba2 0x28c047827306fa 0x194418380270082 0x18f447f830b00c6)) (q (w 0x207c4cc437d970e 0x59427186890e7a 0x74c4ec44b78e7e 0xdf401283af096e) (w 0x2e1c0318651060e 0x18f447f8397011e 0x2074344437d8082 0x155429c833d0d1a)))) (q (q (q (w 0x194439f81650236 0x10431e897309c6 0x12de1be8327011e 0x1a1434381310c59) (w 0x55c3cec1070e27 0x740518321096e 0xd6c1bc8375004a 0x10431e88ff06fa)) (q (w 0x41c26444b7862e 0xc843ce481d8256 0xc1c19e831702ae 0x74328881d096e) (w 0x23fc0518973004a 0xde41ad80410c7a 0xcf618f837d06ea 0x177a1bec0dd0bb1))) (q (q (w 0x185a25bc27300ce 0x148c4064145828a 0x19bc13983af07d6 0x17f434280470386) (w 0xbb416c83570616 0x18f4051831d028a 0x11aa0e1c33d072e 0x1bda05cc0b9103e)) (q (w 0x10343fc437d86fa 0x146c19385230b22 0x15640bc84e30e46 0xcda2ecc1450b56) (w 0x1b64086815706f2 0xf4c1e680d507c6 0x176433b415786ae 0x5141ab837d02ae))))) (q (q (q (q (w 0xf4e2c8816282af 0x19dc27187230fbe 0xd5c0a2837d02ae 0x55e280872a828b) (w 0x1a140a282730dc6 0x1eb41d580230bee 0x7c41228431063a 0xbbc017802d0f66)) (q (w 0x70c328839705da 0x18f419e82d90146 0xcf4014830b011e 0x1a141be866e828b) (w 0x1a541be87168387 0x184c121808f04fe 0xcfc38c80b9064e 0xe5c31e8357063a))) (q (q (w 0x15c12282d90146 0xcf401682ed028a 0x19da121c33d005e 0x138c25b86b506fa) (w 0xd5c047830b0172 0x55a122c327072e 0xf9433a415790ce 0x45c1be83cd16ae)) (q (w 0x174c2ac87570d0a 0xdf433d43ab8bba 0x9fc1d582710d72 0x178447e84510a36) (w 0x23c122824702ae 0xddc190839706ae 0xcec309832704a2 0xc7419f87190682)))) (q (q (q (w 0x90c16c80a30c7a 0xbbc176814500ae 0x51619e802d005e 0xc7a0abc3f70e61) (w 0xbb43138157100e 0xd440881068487 0x664095880713b2 0x9400e881c848b)) (q (w 0x8c0168106867b 0xcfc19e831e8757 0x6641d582450852 0x27f41b183790256) (w 0x16fa121c24312ea 0x53c1d54245848e 0x23c16c81c2829f 0x202c31e824306ae))) (q (q (w 0x434241c3828a 0x1a2c328804709d2 0x1a0c11d85fd12e6 0x271219ec8ff0cde) (w 0xcf418f80270ba2 0x192c338433d8d06 0x70c19e44b78d76 0x18f40a2835d1016)) (q (w 0x107c34341c3811e 0x1ebc1908337067b 0x178642585b88bb3 0x24d41ef83e30bb2) (w 0x90c047833905da 0x13940e181450c7a 0x19ba0a2c1450d06 0x235c0e1c5fd0342)))))))) (q (q (q (q (q (q (q (w 0x1a2429082ad07e2 0x19442748b3b0a36 0x26bc341805700c6 0x1a2a1ebc3d705da) (w 0xc1c34684c50fe2 0x2cec19083330a36 0x1a2435885d11226 0x45c2aa853909d2)) (q (w 0xac07486510332 0xf7c0678519004a 0x1a0c176833907ae 0x23c405868309ca) (w 0xf5e0a2839b0c7a 0x5e2162c14d0589 0x45c06782c504e6 0xc2c13941798616))) (q (q (w 0x15362a68670898b 0x1ae433d884d0db9 0x140422882710d0e 0xa042a682590a36) (w 0x53419083410212 0xac07a883f0ba2 0x13140678519005a 0x175c3cb40f589be)) (q (w 0xb1406a84b70a36 0x3d626284df01ea 0x54619f81510851 0x5440bc855101e9) (w 0x546108868e81eb 0x10fc25bc6510b7e 0x148428084b30a32 0xeac16282590a36)))) (q (q (q (w 0x3d409586270d22 0xddc1bc835709be 0xadc26282a10d06 0x27f41ae8363053e) (w 0x54432840f592ea 0x10fc3d984b682a3 0x1484280802b0966 0xeac16282590a36)) (q (w 0x5e409581990d22 0xddc07a85ab0ab2 0xde44ba84df098a 0xa7c15b80570d06) (w 0x27f41ae83630542 0xc84138868c81eb 0x140418d84b308a2 0xeac12c851b0a42))) (q (q (w 0x5e409581990d22 0x15e42bd85390a76 0x15c34184df01ea 0xde415089fd12ea) (w 0xa7c15b835d06ee 0x2d6402240f586c6 0x5e62bd853b098a 0x5e60bc82a70d05)) (q (w 0x1edc2df891102a1 0x964280880d087e 0x5e40b884c51676 0xa7c1bb82b701ea) (w 0xf5c4ba836306ba 0xe6c054863d011e 0x1fbc33740f5828a 0x54607a80ac828b))))) (q (q (q (q (w 0x5e63028b19083d 0x1cfc2aa85e50029 0x8bc4d440158236 0xe6c07a8371090a) (w 0x5441cd890102a2 0x1a1c41e841e84e3 0x46c19086f30b5e 0x151a153c0470f5e)) (q (w 0x178420f4377890a 0xc843028b1905de 0xddc32887af054e 0x107c2d2867486ef) (w 0x16bc153817887af 0x2d643d786f30642 0x5e423d865082f3 0x25620bcc57506ee))) (q (q (w 0x5e4153c7c50e7a 0xa9a0bcc63d075e 0x23c4ec81790a3a 0xe6c13883af01ea) (w 0xe6c4818151072e 0x2a24322417982a2 0x16cc2ac85390236 0x18c42ff841f0b72)) (q (w 0x5dc0ae87c30802 0x207c1f1847d02ca 0xd9c32883df08f2 0x11ec01280270e4a) (w 0x1f6402082eb0f9a 0x2e1c38c88130642 0x7fc1ad82eb1026 0xe6c07a808f02f2)))) (q (q (q (w 0x26b44ac417982a2 0x3d44b9824e84e3 0x5440ff82510736 0x195a127c2ed02f2) (w 0xa9e273865f06fa 0x25cc3de82d913b2 0xd0412889b303ca 0x5f20f2c7af12b2)) (q (w 0xa9a0bec4b91366 0xb4162817d0bda 0x1f1402b831f05b2 0x23c05387af03ca) (w 0x94431e80f506ae 0xebc1ba837902f2 0x93c0a883970736 0x4ac1d585ec82fb))) (q (q (w 0x9440be827083cb 0x5f60bc815101ea 0x2e40c4863f02c5 0x39c03187bd1402) (w 0x140458d4271920a 0x5dc57e818b0bf2 0x2e2153c1650882 0xb5418382a70f06)) (q (w 0x9c432889b3050e 0xb1419380d7120a 0x18f40be80a701ce 0x3d40a883970736) (w 0xcbc00a42a7811e 0x278457e847f137e 0x194428d81f9008e 0x151c37889d70d92)))))) (q (q (q (q (q (w 0x39c16282a70c0e 0x35c31e8179011e 0x29c0a8839b064e 0x1b0200ac17d01ea) (w 0x175c37989bf0b5e 0x146c0fc811b0e7e 0x181c37889d7008e 0x9fa153c5470ca2)) (q (w 0xbc16688fd050e 0xbae482831f08d6 0xc8417580410e25 0x9440842eb920a) (w 0x541d182a705d6 0x18f41278397011e 0xe6c0be832701ae 0x1e0200ac0f502a2))) (q (q (w 0xc9c3dc808d0466 0x9fc0138752811b 0x39c13889b3050e 0x9c64e6832701ae) (w 0x23413887190b05 0xe5c00a80b3016a 0x5440be83270736 0x200200ac0f5014e)) (q (w 0xc6401a814d0a6a 0x9f2046c71900ae 0x1fcc3f2802f050e 0xa44062851b0de2) (w 0xc9c18e82ff081a 0x207c47740b381ce 0x1b044df40c5920a 0x594062860713ae)))) (q (q (q (w 0x1bcc18385af0e7e 0x104031811b0ca2 0xc9c06b808d0166 0xbfc18b408d87c6) (w 0x54046840f05c6 0xc9c31e824f011e 0x29c0a8839b02fa 0x1694521401581ea)) (q (w 0xb644b9408d964e 0x1d5c5ac83cd0ca2 0xf5c2dc85af0ab2 0x7ec14185308167) (w 0x1fc42f18043030e 0x156429c85e90e8e 0x16e42d985b116ae 0x2c7420f88c90a36))) (q (q (w 0x1acc30186730d72 0xc8438c80b30d6e 0x35c1ab808d120a 0x93c3424043864e) (w 0x1b0c329861a811b 0x9b411e85f88167 0x316250851103f2 0x199c369823d10c9)) (q (w 0x5944dc8451018a 0x3743f980410dbe 0x31438389e0818b 0x25cc32880b307ca) (w 0xb642bb85390ada 0x1bdc1be85530aaa 0xf9428d867e8167 0xc62062c6750cfa))))) (q (q (q (q (w 0x3141be80b305b2 0xc9c06b8357011a 0x18f40be80150086 0x5441cd8179049e) (w 0x2782046c08f01ea 0x1ab428d866107ca 0xc8439e89651486 0x5f400a8043011a)) (q (w 0xe6c0bc824f0c7a 0x5604780f502a2 0xb8c01185350545 0x10e38c80570632) (w 0x29c00a812b13b2 0x5f4193839b01ea 0x384193401582a2 0xe6c29187af066e))) (q (q (w 0x5607a801502a2 0x540cb80a502e1 0x2ce2728338811b 0x31600a80a50d05) (w 0xd8c070c2ed135d 0x53630e868681eb 0x1a3433784430d25 0xc840a8c6870d16)) (q (w 0x155c00a41798276 0x146c394417d811a 0x202c062862d02f2 0x27c046894b014a) (w 0x5443164179802a 0x167400b81c8830f 0xd742e884b3085e 0x5e451f82ef14b6)))) (q (q (q (w 0xcd4052812500e2 0x13e200bc015013e 0xe9c1c9817d0b42 0x3141ab808f0a36) (w 0x27c046813b0642 0x1d5c3cb4179802a 0x5e42eb814d0b5e 0x47c07787d7054a)) (q (w 0x252c09d8017019e 0x31404f808d06ae 0x3d200bc0150642 0x5c3e2836301de) (w 0x18400a80a5011a 0x1ddc1c94017802a 0xea430b40f58842 0x4ac34380f5023f))) (q (q (w 0xc7441f82a5024a 0x27c0468357011e 0x5400b8061018a 0x175c47d8542829b) (w 0xe4c2d085af083a 0x24dc306411f823e 0x1aac33886f5065e 0x47c26f851b074e)) (q (w 0x20fc15281250256 0xd5c047831d0cd6 0x184062809f011a 0x5400b80a51016) (w 0x5e0468687029a 0x47e1a085210c01 0x10742eb88fb1631 0xe9c1c985a10b5e))))))) (q (q (q (q (q (q (w 0xa9428e812b0a42 0x19ac41f831d024a 0x2341ab808f023e 0x5c06280a5013e) (w 0x7b208fc01500c2 0xbb4342851d14c2 0x3d20a6c35705b2 0xc6c18f8321054a)) (q (w 0x102430b83a9029a 0x23c030811f00d2 0x5404f808d06ae 0x155a034c017018a) (w 0x5403480170a42 0x139c1934017811a 0x1a1a062c0d700d3 0xe6c06240f5811a))) (q (q (w 0x196437380170cb2 0x19043bf40c5802e 0x23f44d982cd0ef2 0x62c4f28792823f) (w 0x27943c8414d82ee 0x1f8431f865904be 0x11ac02d814d0ef2 0x47c12882d5064e)) (q (w 0x2e6030873d0172 0x47e3f885b51599 0x181c372851b13c2 0xc7437883210e32) (w 0x275c4ac832712ee 0xbc05c86c91486 0xbb4177802d05c6 0x541cb839b00c2)))) (q (q (q (w 0x31407a8017011a 0x1d3205cc0170156 0x5405c80a1002e 0x3163ba86628173) (w 0x212400b839b0e99 0xeaa05cc0150172 0xcec02d880106f2 0xc742fb84090276)) (q (w 0x234055839b063e 0x18405c812b002e 0x284373405b802a 0x5c32c801500b6) (w 0x5e197811e802b 0x256202dc3110005 0x42a046c2510fca 0x412055c03b16a6))) (q (q (w 0x7fc34140b9810e 0x46407c803281eb 0xce2a4853b00d6 0xcc2b781bf03b9) (w 0x162c14d85450b7a 0x127c25084830902 0xce0fc82bd06de 0x2c03e83530009)) (q (w 0x77408d811900da 0x15c42ac854b0162 0x104c20f80330bba 0x8fc0b6400583f2) (w 0x60c29985650876 0x1b4250800b00fa 0x14e40ee811b0232 0x16cc2b885590a96))))) (q (q (q (q (w 0x160fc80050b72 0x54515400b8082 0x1ae47080339102 0x26ca036c3bb0065) (w 0x1b5c0b140b1845e 0x1efc0da84d513fe 0xfc441140f9845e 0x47e0ff8433055e)) (q (w 0x7fc08f84231045 0x53619c86e8823f 0x217c2c882f11059 0x294311416d845e) (w 0x5e61f1882282ef 0x164442f82ef1059 0x1d4c3d9417d845e 0xcc37587628307))) (q (q (w 0xcc36d88388317 0xcc1d9870e837f 0x147c24541c98562 0xe620eec22f1352) (w 0x124c2918453053e 0x8640978af9091e 0x4dc1f7818f045e 0x123c229412f83fa)) (q (w 0xc9c13281630a46 0xfbc0c7822f053e 0x7b60ee812f026e 0x1174123850d042d) (w 0xd8c15184590742 0x270c27d812f03da 0xfbc09b822f03fa 0xa74259412f83ba)))) (q (q (q (w 0x16dc208845908ce 0x10bc41682030b22 0x63c117812f005e 0x4be0ee813707de) (w 0xd8c28f85230731 0x8bc4e182a3055e 0xbbc2664137825e 0x63e24c815d08ce)) (q (w 0x17440fe83270a4a 0x8bc09b829f1386 0x1ec428b41dd8a46 0xe7c5268467048e) (w 0x149424c818f02ba 0x270c27d85d103fa 0x8bc09b8411053e 0x4de28f81dd0a46))) (q (q (w 0x63e09b802f085d 0xa840eec5250965 0x4dc0c784730a3e 0x57c10188da83db) (w 0x288441641fb845e 0x7ee11786bd03f6 0x119c224815f1451 0x8f611781fb058e)) (q (w 0x1304118815f144d 0xe6c24581b9047a 0x123429183990566 0x147c097822f0546) (w 0x7b409b818f08e6 0x147c14e81dc825f 0x4de09b818f08e6 0x4bc1178a230545)))))) (q (q (q (q (q (w 0x4be0f6818f026e 0x24a09bc4171045 0x259c0d340918122 0x1040908b128127) (w 0x1e642c08aa68243 0x3ec1e6418f85ba 0xc4c2c987a30832 0x63c31e80a50242)) (q (w 0x68c30a82dd0796 0x170207dc30b08d2 0x88c1e882cf0256 0x1a3434383e7109e) (w 0x18b416e851d0a3e 0x185434983cb00be 0x1a0c18584690346 0x37c28d869109be))) (q (q (w 0x11a40d186150d26 0xaec2c741218616 0x182c419807d001a 0x1f619280510a0a) (w 0x5ea0c7c3f70851 0x58a0eec5cd0fa2 0x6d43e88a0112da 0x10341ba87f6836b)) (q (w 0x88e410811683db 0x18f2118c45f0d79 0x4ce30b85fd0266 0x8f615184fb1159) (w 0x8f424882e9085d 0x7ea11fc22f07b6 0x2d1210ec21d0bde 0x6dc10e84c102be)))) (q (q (q (w 0x8f414e89c305fa 0x8761178517064e 0x8f4127c327073d 0x2cac10e423d89f6) (w 0x8f4117848d05fa 0x27241f98768843b 0x97e21e83070e76 0x20dc0cd871b00ee)) (q (w 0x13040b1829703f6 0x194411787db025e 0x1c843e7419b8c7a 0x1e3c340805103be) (w 0x59440282370e36 0x57c1018a4d042e 0x8742b9863d0336 0x843858651091a))) (q (q (w 0x10bc18089110fb6 0xbc0db81b10372 0x270c0cf82a10056 0x66e097822f047a) (w 0x7ee117885f07a5 0x1dc081825f0c79 0x8c40c4818d0252 0x1f6c2be812f02c6)) (q (w 0x16b43394077845e 0x51406a89e70f76 0x8a431e85d70332 0x1dc10982170252) (w 0xc040fd851706ae 0x1c2c23a8651091a 0x6dc0d881b90e82 0x15f43ed802105d2))))) (q (q (q (q (w 0x8bc11e89c3033e 0x14b411f819b025e 0x1de117823d1386 0x248a094c28f04f5) (w 0x1ff41aa41898e32 0xc7c18b839d00ae 0x66e1588932831b 0x6e42e8822f1505)) (q (w 0x54e0dc815283f7 0x194210ec1d50e11 0x39c3514229951a 0x35608880d48463) (w 0x2e6211bc1110c4d 0x16c4fe423d81da 0x8fe0dc851480b7 0x1a0a04bc135012d))) (q (q (w 0x541f0413589ae 0x97e17680ef1746 0x18f434380470009 0xcdc002c5fd0d16) (w 0x174418d86b10642 0x1a0c17684e90d12 0x66434680250056 0x194412f833901d2)) (q (w 0xc6a023c1ff0a32 0xbb401280470666 0x68c06940478672 0x1a2c31e866f0c5a) (w 0xab441781450bfa 0xc2c13985d11312 0xccc37c8ad504be 0x19441f08339170e)))) (q (q (q (w 0x34e17689af00c6 0xd8406985210ddd 0xcbc00240d385da 0x26bc02b82410bfa) (w 0x1a1c2748689008a 0xbb41b0868304be 0x5c2069c0d30d1a 0x1d2120c2ed06c2)) (q (w 0x1c6441780350592 0x27640cc8243100e 0x97c12080d30256 0xbb41f0833906c2) (w 0x90615687ae81a7 0x34c01282ed0dd9 0x15ec3a8833c8487 0x664067866f04d2))) (q (q (w 0x1c540a283f107c6 0xdfc11082110642 0x9418d82ff0546 0x3a4411824305da) (w 0x11c12f830b04e6 0xdcc4c9404781a6 0x1b54158803301ae 0x2d3c02340d3808e)) (q (w 0x1d142fa40d381a6 0x1fcc34440d78bf6 0x11c17684e30daa 0x148c1f54221804a) (w 0xf7a134c0470487 0x9a40e142718316 0x15c03080630ca2 0x70e11080e101a6))))))))) (q (q (q (q (q (q (q (q (w 0xbb4110c063135d 0x632134c1c301d2 0xbb40e2829d0556 0x71639b8316831b) (w 0x63413ec01508c1 0x636023854f008e 0x63413886d5008d 0xbb40e180e904d2)) (q (w 0xcbc343418d81a6 0x245432885fd000a 0x26bc0e98057100e 0x62c52780d304be) (w 0xbb41ef80470cba 0xfc2002c18d01e6 0x88400240d38fda 0x16176818d01e6))) (q (q (w 0x62c1d088e10bbd 0x92c1ef80151722 0x197407988790eca 0x636002804705da) (w 0x541fc8b910389 0xd941f083df0496 0x70e002804705da 0xaac18e82cb0739)) (q (w 0xf620e2c4bb07f2 0xbb43f981c504fa 0x940c68005008e 0x63602386d50386) (w 0xac3d9851b0bbd 0x140c68063135e 0x25da002c2ed008e 0x18c17687f30056)))) (q (q (q (w 0x25641b04047800a 0xbb402380050fe6 0x18c40c3404780c6 0xc6c19087190e5e) (w 0x3bc07980e90d06 0x11143e684a9000a 0x1c744b9802b03e2 0x6361768063008e)) (q (w 0x1a0c29380b30e29 0x2cc28d81508167 0xc84376818d0bda 0x12a407780f30636) (w 0x11143e680e90c5a 0x1c744b9802b03e2 0x254c1768063008e 0x26bc02380050d06))) (q (q (w 0x198a023c2ed00c6 0x31c0e040b3800a 0x63c40340c78256 0x270414f82c9018e) (w 0x4ac02b8315056e 0x3840308005015a 0x3840308806815b 0x31c0568156818f)) (q (w 0x38403080570992 0xfc42cd8240815b 0x201c17683df02a3 0x2b60708061015a) (w 0x2b605681d3018d 0x2ce3be81510165 0x2cc1f0801501a5 0x2562059c2ed0efa))))) (q (q (q (q (w 0xbb41b083df0316 0xcbc00540c7800a 0x17e40d086568017 0x1484005866681a7) (w 0x19842fc8665129e 0x11c32886cb09da 0x2cc05680e100ae 0x31c1b280050d06)) (q (w 0x384030876d05da 0x312005c0c7000a 0xf841b2800b0ba2 0xbb40708027018e) (w 0x144e6400b800a 0x14841f18628815b 0x2ce19c87151046 0xccc19b851b01a5))) (q (q (w 0x13b432b80b30d62 0x33c02386510d5e 0x1bb407780f301d2 0x943f986830636) (w 0xac17685d1000a 0x1a0c27280ad0016 0x2c01280ad0fe6 0x13a4341400585da)) (q (w 0x11e0ff83dc8017 0x1a2a056c5230ddd 0x238c06640b38ffe 0x8442e340c584ba) (w 0x33619284f2818f 0x1cb2069c47f1089 0x2c42070c3e50eaa 0x8944d24151836e)))) (q (q (q (w 0x1a1406e866e82af 0x63e1e183ea831b 0x6861318a071011 0x6de1d98a6910a1) (w 0x1a1434583291761 0x1e2c33785fd0d1a 0x18b20e0c3070082 0x2cfa0e1c5fd0272)) (q (w 0x7160f781f10322 0x237a0e9c8bb0bd9 0x1a4434486590146 0x1c2c26d84e309ce) (w 0x184c46b800501d2 0xcaa0e9c1d30bda 0x64406582218146 0xa8c0b1801300e6))) (q (q (w 0x21c044803d0dfe 0x3a401482e7008e 0x1a4c200803503ca 0x27642f686130256) (w 0x21c3cd403d83a6 0x89601a82c50216 0x1d403982c307aa 0x2ca437f82a30026)) (q (w 0x4ac01a802905ce 0x140c4ec85ed0c26 0x17b40e9803d01d2 0x28c54f808c807b) (w 0x1cdc3cd8297088e 0xd3c08582cd0586 0xbe40118a15010e 0x208c1ef835b029e)))))) (q (q (q (q (q (w 0x9441de84290a3e 0x4ac29280e9008e 0xf400283f7142e 0x14241bc88228047) (w 0x8c0998035020e 0xf409583f701d2 0x2dc42fe40238332 0x18b43a486170272)) (q (w 0xfdc45c403d8256 0xf609580ef007a 0x28432a832b0b11 0x1a7c1698074811b) (w 0xffc46b84310b0e 0x11c22d875b07f6 0x14c01a865909ce 0x4ac046840916e6))) (q (q (w 0x1922046c023007a 0x23409d841b0142 0x3bc011803d0256 0x48434540238046) (w 0x284561841a807b 0x252c046c12b0276 0x1e40c9801a8273 0x1d24204401b80ea)) (q (w 0x234095813901c6 0x4e60e18616811b 0x53e20a83750fea 0xfca0c9c4db0005) (w 0x70439983670652 0xc3408b130052 0x1c9c4a486510dca 0x4ac2fe868d127e)))) (q (q (q (w 0x1494214814f12d6 0x53e095851f0ffa 0xef4071803b036d 0xee09584050852) (w 0x4e405083030291 0x53a0a4c12b0273 0x1a5a01dc1490076 0x7421287cb0a4a)) (q (w 0x4ac07187271292 0x8c09581390076 0x4bc429403b811a 0x8c0dd832b064e) (w 0x252c50a83470696 0x1ff428f812b16e6 0x38e046803b0686 0x6a09cc0a10e69))) (q (q (w 0x10a41068a13003e 0xe400d401f80a6 0x252c00f83b90ffa 0x4ac029851f0272) (w 0x7c19f80e2803f 0x7e011808d0076 0x7c32c80691409 0xee1f583268073)) (q (w 0x18f431787a70759 0x23c3d982a50ca2 0xec1cf8853073a 0x7c34080cf0056) (w 0xa5c3cd81da8077 0xec08581070466 0x7c09680350256 0xfac000868a8077))))) (q (q (q (q (w 0x10dc31e866f0d0a 0xe7c42987c1011e 0x19441198379052e 0xa402a810b020e) (w 0x8ec01d8041004a 0x100c29180350072 0x8c095812d0a3e 0x28541a38321003e)) (q (w 0x15fa000c3430ffa 0x285429187930146 0x3ec34540018002 0x147c349866f008a) (w 0xad41ab8311025e 0x1cdc1d0839f054a 0x119408a86590146 0x1a1434083bd0a4a))) (q (q (w 0x7c01180010266 0x138428d86908003 0xee193839c8073 0xbec03784551469) (w 0x1be0fe868a80d3 0x7c046c18f0c25 0x2ec4037868881c7 0xbec32889e709ba)) (q (w 0x94015810303e6 0x42438d80870182 0x1a1433786130256 0x27642f680350d02) (w 0x1e4c0d1804480df 0x10642d5853d04d6 0x1e4a07dc4530d16 0x1cac07d835710de)))) (q (q (q (w 0xc84071806f0502 0x18f4011818d0cde 0x1bac1e089d9068a 0x1bfc18083c30d22) (w 0x38e00f80010c26 0x1664022853d0be1 0xa04345830d0f26 0x1a14337806f085e)) (q (w 0x1a4431e818d0d02 0x38c15282b507d6 0x1c3437f86eb0602 0x184c19083c10786) (w 0x1be00f80010046 0x8c1888221073d 0x106444680de81c7 0x164c1f287a30d26))) (q (q (w 0x10bc345830d0b3e 0xa8c17c830101c6 0xc8415282c3056a 0x1a04342866f0c26) (w 0x18f4011818d0d0e 0x37e037801f0002 0xa04217853f0d15 0xa8c1d581090602)) (q (w 0x1a40398013016a 0x2abc08e86510082 0xf945da85ab0ab2 0x4ac3c980390d26) (w 0x1a1c34086850cde 0xd14346863d031a 0x19644ec85ed006a 0x7c0008613116a))))))) (q (q (q (q (q (q (w 0xe8404780230006 0x37c037839d06ae 0x37c45a86590d5a 0x7c000861300de) (w 0x8c03780df075e 0x1be29083ea80d3 0xe14051835f0f25 0x1bc00183270582)) (q (w 0xa7c15083b7069a 0x430985ed00d2 0x2732000c01f0046 0xcc38c82c10146) (w 0x276430983350dfe 0x1a242718001003e 0x276419a86ff0066 0x1a600f80010c26))) (q (q (w 0x138c32c80a30581 0xcc24440df89d6 0x1a419f8133077a 0xe72000c01f0002) (w 0x1a63f682ab002a 0x13241de842912d6 0x38e095813313b2 0x41a07dc05d0ca1)) (q (w 0x6c01281038a12 0x9403c401b807e 0xd408482c50f36 0x47605189ca807f) (w 0x1ec03a80250449 0x4741d04139806a 0xf0c3448807056a 0x17b428d81390026)))) (q (q (q (w 0x1cac29189d90c26 0x47600f812b0002 0x2d40f88209007d 0xad445a83a102f6) (w 0x1e4112883f0056 0x4e40088013023a 0x148430983c30046 0x27642f680350a36)) (q (w 0x4ac000872b0a46 0x2f4474411d803e 0xa8c0f6801106fe 0x1c4402c86350b06) (w 0x27642f68023023a 0x429186130786 0x146c290801f0256 0x3940cc40598e56))) (q (q (w 0x8c09584290006 0x1640198001003e 0x8ac16384a2817b 0x39605188b504b2) (w 0xfac29084e70cb2 0x16401180330006 0x8b4149803e823b 0xc4404480c90212)) (q (w 0x4ac05188eb073e 0x27642f680010046 0xcac08e801f017a 0x5262d1803a807f) (w 0x53e3ee82050ca1 0xa8c184847d092a 0x8d411680c90292 0x1a2c149816305ba))))) (q (q (q (q (w 0x174400880130396 0xac140807500f2 0x79408480cf004a 0x19bc000812b020e) (w 0xcc34080230d0a 0x27642f6803500b2 0xfc08e801f017a 0x196401c8138807f)) (q (w 0x409580a3016a 0x17b401f811d13b2 0x32a05ac01f017a 0x326008807b0322) (w 0x1e6c0e8887500f1 0xa8c064829302c6 0x4ac05a83a1055e 0x276401a80590002))) (q (q (w 0xfc0448087023a 0x2d600f80bd0bda 0x58c15181cd0529 0x1d403c80110026) (w 0x22405a871b004a 0xd408e803f010e 0x4ac05e85ed13b2 0x1c1201fc001003e)) (q (w 0x4ac38d810f004a 0x64a05ac9d90bda 0x405a855f0316 0x1a4401183c100b2) (w 0x27642f680350786 0x2d600f803f077a 0x1a2c23e81f30201 0xc2e883090b4e)))) (q (q (q (w 0x94340865109b6 0x201c014802700aa 0x19bc02c80010082 0xf0415180230d0a) (w 0xd41e18691076e 0xfc1de89d90bda 0x53c24b4055803e 0x33c18482dd08fa)) (q (w 0x1dc16281e50d16 0x17b401a86850006 0xa4c26d868113b2 0x4405f80c10396) (w 0x154187807500f2 0x1a4401a80b50502 0x17b44ec866f0546 0xef41db83c10786))) (q (q (w 0x7c011812b007e 0x6a011c0590002 0x1ff41d983b914d2 0x184c0968133017a) (w 0x4ac00f80010046 0x161c0148b2e8003 0x11c1b088d70026 0x17b4309812b01d6)) (q (w 0x42a00dc00113b2 0x39c0c480350006 0x1ab200fc0010256 0x7ec35640238ba2) (w 0x8c0148075068a 0xa3414481630022 0x184c095801f0522 0x6e44ec80350036)))))) (q (q (q (q (q (w 0x17b4073837b0cb2 0x2e6c53d401f8002 0x414001828d05de 0x7c04483f50ac6) (w 0x6c309812b0372 0x17b401a800101ce 0xabc344401f93b2 0x1bfc15184eb05ae)) (q (w 0x4ac03d8309032a 0x158c04482310cb2 0xa3414481630022 0xc440380030e36) (w 0x17b401a80e70036 0x8e4ec86130002 0x164c2f48b8f0d0d 0x125c01183210b76))) (q (q (w 0x7c34586850d1a 0xa3414086810082 0xc38d82910d26 0x39c00d8031100e) (w 0x17b400089d9006a 0xd14103807a8047 0x2240b180110046 0x1c6c2b1828d0512)) (q (w 0x4ac01888070006 0x4073801b0c26 0x8e4ec85ed006a 0xc604382890209) (w 0xa44321852b0d25 0x165c38d80510502 0x1c64340800305ba 0xc8434685290112)))) (q (q (q (w 0x1d40f982070322 0x19440b180110f92 0x67c0d681b3004e 0x7c345801b0d0a) (w 0x39c4ec80350062 0x4ac00086130bda 0x1c640448528807f 0x1d403982f30322)) (q (w 0xaac15140118022 0x2ac00180890086 0x58c146810b020a 0xfc01180290022) (w 0x39c01a801f0062 0x184c000812b0036 0x132a008c9d90bda 0x6e2f68001051a))) (q (q (w 0x23aa00fc08d0021 0x276400f832b0146 0x39c01881630022 0x4ac00086130bda) (w 0x17b44ec80350036 0xecc53481028023 0xde450a401b806a 0x16a00fc429020e)) (q (w 0x25ac1fb840300d2 0xabc3c6401f803e 0xe74291896b00d2 0xd400d801f0ff6) (w 0x4cc000812b01ce 0x8e00880af025a 0x28541c183eb09fd 0x28140118429020e))))) (q (q (q (q (w 0xd4291801b003e 0x2bc096813301ce 0x6e00880010256 0xb1421480891429) (w 0xc013821e8047 0x25ac009806900ea 0xe7c0518023084a 0x39c01a801f0ff6)) (q (w 0x441de80010256 0xe00d86170332 0x1a2c061871f10f5 0x67c0d981b90ca2) (w 0x136c11887928027 0x1a0400985230d22 0x44292851f0d26 0x4e00080030992))) (q (q (w 0xcc19b80df0d11 0xef4001801301c6 0xe008801b0c2e 0x3b409180a5032d) (w 0x46001812b0002 0x2840d0823d0245 0xc095813b0836 0x1022009c0110002)) (q (w 0x4c205801b9296 0x600080030022 0x1942001c0f31529 0x6d4328401188da) (w 0x24c14681a68027 0x8e07c8650803f 0x2692018c11101f9 0x96412d403f838a)))) (q (q (q (w 0x5d40ab803e8087 0x1560b48792807f 0x1a6202cc0450f25 0x28c30b86930762) (w 0x1a4426f868300ee 0x16e3c986870b5e 0x1a633a8b170cf1 0x193c034855b0d15)) (q (w 0x154c37987a300b6 0x14428e818d0232 0x4440c280550ca2 0x1561f5830b086e) (w 0x15402dc0011675 0x15634085250d0a 0xbbc13285db02c5 0x18c0c14069845e))) (q (q (w 0x17f4578868680c7 0x149439e83410d26 0xac41d280630ca2 0x19bc28e80550066) (w 0x18a02ac7931676 0x15434240638562 0x1ce143895a80ab 0x200a03ac19b0065)) (q (w 0x1dc3438a370146 0x1bcc341812f0b5e 0x156c57584df0d16 0x1a1421b823b008a) (w 0xfac34087930cde 0x1e602a868d0d22 0x1d0418e893b0d0d 0x1a2c1c780410392)))))))) (q (q (q (q (q (q (w 0xac403a83a5045e 0x11411d84370066 0x63434283eb1672 0x1e402a86910cde) (w 0x89c05c40558f26 0xbec01580350152 0x5d40f787b3007e 0x16c02a403f80ba)) (q (w 0xc8c1f6841e80ab 0x1af42be856080bb 0x8bc03b813f048e 0x1e4c1f580551676) (w 0x1e60008b3880eb 0x23c1d288191615 0xfec1ff88150d3e 0x7fc41183e311ae))) (q (q (w 0x51435f862c80f7 0x1541f5851d00f6 0x1a2c33781a30d0e 0x4444f3868100ea) (w 0x1d63488b39008a 0x1ca403dc0f509e5 0x1541f58075109e 0x4444f386810d0e)) (q (w 0x143488079008a 0x2ce203ac79300aa 0x1541f58691023e 0x1e94151405580ea) (w 0xf8c37e40758e32 0x141c2a9407986a2 0xf3c2588698810f 0x154c37987a30b5e)))) (q (q (q (w 0x24642f5408d87ca 0x1caa049c3e515be 0x2ae28d805580aa 0x2be06786a901a9) (w 0x1e7c2dc855904f1 0x2c340b140b58b5e 0xefc05a40b98356 0xc941f188d706a2)) (q (w 0x7fc0bc88c8817b 0x14b412381f0817f 0x105c3ad8431027e 0xdb41ee85891036) (w 0x30602081ff0a36 0x183c0a8847d01ad 0x10405c875b087a 0x206c06780be8173))) (q (q (w 0x10fc243835f0d3e 0x7fc2ae8433011e 0xfa42578784817f 0xd6c4d840c38b9e) (w 0xc3a064c39f0742 0x322065c033076a 0xbfc33440c98dfe 0x5a06ac26105be)) (q (w 0x12c57740d783f2 0x32a025c64703f2 0x5bc32840cb88ae 0x38e0f5865081bf) (w 0x194207ac1b30ca1 0x79c32840f982ea 0x19603286508203 0x1942081c2010ca1))))) (q (q (q (q (w 0x1f8432841058352 0x4260ea844c820f 0x26a2085c1d508c1 0x27ac328410f83aa) (w 0x48e4fd8650823b 0x2152096c7430ca1 0x25cc328413383aa 0x5265c586508273)) (q (w 0x19420a7c77f0ca1 0xd243284151929a 0x5a64c5865082af 0x19420b7c4a50ca1) (w 0x2bd432841758916 0x5ee512865082f3 0x19420c1c9710ca1 0x1d2c328418992ba))) (q (q (w 0x63e35086508317 0x19420c8c5e70ca1 0x17cc32841938a32 0x66e4158650832b) (w 0x19420d0c8170ca1 0x1d7432841a78eb2 0x6ae0ea87388353 0x19420d6c1e10ca1)) (q (w 0x186432841b38a8e 0x6de4f78650836b 0x19420ddc1e90ca1 0x50c32841c18f12) (w 0x70e17d86508287 0x19420e4c7d50ca1 0x1f8c32841cb8f0e 0x2c60ea80b0839b)))) (q (q (q (w 0x1942003c0070ca1 0x774328401f803e 0x10e021865083a7 0x19420e2c1c50ca1) (w 0x1ed432841d590c6 0x18e031865083b7 0x194205cc0b90ca1 0xfc32840c18182)) (q (w 0x7760008682807f 0x28620f0c06114b5 0x12b406141e590b2 0x79e4a585fc8187) (w 0x6ae11781ab00ed 0x24c19780fb0bf9 0x1a4c346868515be 0x6ac37341e98d0e))) (q (q (w 0x146c11781748357 0x6ac356879109ce 0x5d611d86ad09ce 0x6ae15885f700d5) (w 0x1ac01982a10c11 0x7b61e1803283d7 0x7a20f7c1eb0dcd 0x7b406a8617012a)) (q (w 0xd6430b41e980d6 0x11c1d283c3019e 0x8ec22d813d017e 0x6341f281e4817f) (w 0x213c0c380bf0d0a 0x1d3431e81e90d02 0x139c11d86ad035a 0x5d434587910cde)))))) (q (q (q (w 0x6b634380390d26 0x6b40f2c0010e99 0x1c0424d41ad8476 0xe9430b86850d32) (w 0x1ac01981ed01aa 0x2fc070868483d3 0x7a442789e7030e 0x6b4356874d0222)) (q (w 0xe43c886930d0e 0x8ec273866f02ea 0x21c40f38186817f 0x7ac340884f0223) (w 0x1ab43a680bf0c7a 0x1a343c8866f0476 0xe434981750d16 0x8ec0f281ad0d0e))) (w 0x193201cc185022a 0x15431e40bf80aa 0x22b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761313),(1,1139531114798833832),(2,1794255),(3,129207784661038),(4,12987588745134581940303),(5,1753191),(7,1080987069898670224),(8,1121523314097201198),(9,1058448727105191982),(10,14161666199),(11,309519165923789312967666040849),(12,109412682432649),(13,1008893738242736161),(15,6899838974626769027118),(17,8855495628299160141870),(24,562999987039109151),(25,127008090284239),(28,1523767),(29,972895731307823218),(30,8633778838071021101103),(31,4685766519349013404740321694326830),(33,9187518980837264793646),(34,15503646766),(35,990912328974418034),(37,11142342383908612857873),(38,1823983689688825871),(42,16644522015),(44,16644890670),(45,2031649),(46,12987070831176561827872),(47,119857236893723),(49,1040449725315604526),(50,113810124955694),(51,1121499123901980838),(52,581901641973955774306785230962),(53,1121523315238363340),(54,1121523315909517519),(55,1974387),(57,37721205541689645991482902957818904590),(58,7933054828629254611086),(59,1058472920454709362),(60,7139990078500473355283763900833824),(61,4442129982848297215513963608137742),(62,18777475346039407842518329999451488287),(65,102815008678001),(67,1292601820317581372),(70,710642567847198789508945674266),(72,224852208459799),(73,4198810400709563766922617561538582),(75,29319661219454987001913369),(76,963870386419859479),(78,56825306493165181198278796),(85,16980066335),(86,15436882134),(87,5111711979630826682684276702699547),(88,71032915266509249379713071),(89,128655343083563),(90,874050957662197947152369704974),(92,12656108470127120141998123555504044316822661068508859476344847),(94,338957961819018332781626433962186216038414),(95,136354878406814),(96,338959457301935559883411952067702633644047),(97,563013181447299101),(98,75263159303789047847223432),(99,1032479775902142136430881038362),(100,8523382168583398432918),(101,75264155648675650097758323),(102,542281209981927381692559122446),(104,1841989291971141638),(105,309519165923820841466545692704),(106,8523382168583600185458),(107,309519165923789312967598931985),(108,279803768724034196522601160718),(111,100616656707630),(112,309514329630138465305336471566),(113,96768433111086),(114,616566683083258070679520747635),(122,12550758446),(123,86441110935733452277014553),(124,127005875298350),(125,113809185431598),(126,711637466708893728),(128,94019452526638),(129,97318121644078),(130,11611234350),(131,93469830922286),(132,69520134538887692943245359),(133,8486340044052465868847),(135,1040455772025569327),(136,188590712389034493798705470197259250445165982072037408),(138,16644522142),(142,96768433020974),(143,1040455223679311986),(144,5755866086190589894703),(145,101716235460654),(148,1139513521673158810),(150,1044962122311065646),(151,1058472921126355058),(152,3579078221848289452046),(153,8486331036855090610223),(154,76170813119897921514856480),(155,76170591763471540606828700),(156,113813011087406),(157,123155772538913),(158,75264155662188648540119154),(159,1017933926738837618),(160,100615985537177),(161,1049437680767713326),(162,138550948626493),(164,1135039063264976942),(166,1121520566727778418),(167,87971601793070),(168,132506922999854),(169,1135039063265132731),(171,132506923425838),(173,222104838832168),(176,129208119910446),(179,3800263492206267260946),(180,1058472370632253486),(181,309519165923789295375412863002),(182,9187537021628080119922),(183,132503433453614),(184,1843414),(187,986406528176349298),(188,103366643654702),(189,1121523315976249390),(190,9187537021627274813554),(191,896306371543924372040243961903),(192,109412398870107956041179215),(193,1058449279075696686),(195,623994323983093671377293148192),(196,1058448728715903022),(197,932333094467485742),(198,119859249930267),(199,120409074057262),(200,932333643954790446),(201,963884131992952878),(202,824257699667869742),(203,1843382),(204,10604478497),(205,1058472919918108718),(206,9731956782),(208,113810863341614),(210,2140029502325308669958),(211,8855495595862292480046),(212,8670811988390463815726),(213,1121523315238363278),(215,118210050842783),(217,1035941726299537454),(218,12550660142),(219,9298240006267967332398),(221,1139513522343788590),(223,8523377664983972364403),(224,87421510402094),(225,98967925956654),(226,833264898251276334),(227,842273745968218226),(228,113811266052142),(229,87421711728686),(230,91269868142638),(231,1135030263950303325),(233,8671005645374336647214),(234,8264938577274283081761),(237,1040443126634889262),(238,704545),(240,1058472370632253599),(241,1040432129304018990),(242,1490977),(246,1121523315238363289),(247,1121523314701099063),(253,9298240006268302876786),(255,120410953375858),(257,100617462112370),(261,264946674421302465400494309390),(263,102816485367922),(265,136905640812658),(266,67707446519986385519370257),(267,134155586650226),(268,134155586912370),(269,102816619585650),(270,1035928531555762223),(273,18136064199188913963876374),(276,1040432681274720302),(279,129208120270962),(280,842273747042017394),(283,100615783194655),(284,75264635128894884081279129),(287,1139539913844678770),(289,1843315),(290,68312352552513622515048562),(295,972895731307430002),(296,15705333875),(306,8338910223695510675570),(307,11585037196439035723823),(311,134705409581170),(313,102816619053134),(314,13892706350),(323,124808731189362),(325,139100906021032),(340,15053002578592818323462),(351,1974392),(360,1974502),(368,1139539912234213546),(370,1139539913039519898),(378,127005875372078),(379,114363102126230),(386,1837521980254421017),(387,131951059410991),(405,1491059),(406,13577312604388663763017),(408,8302003222002040750194),(424,12987016787981905813536),(431,136905641074802),(432,986406529451376754),(435,15436898419),(436,1017928977057505394),(437,119857237205085),(440,71032878373021100350234738),(448,106390084321065885076414496),(452,4206258514807447158802),(453,842273746773524594),(454,29319661219454985995280398),(455,18943669410329915171187442776304508942),(456,1121511768218574962),(458,1139531115805499549),(470,12322785372643577421855),(493,1139534964968824946),(501,2031731),(510,124259646742642),(515,532359555005559852862892752910),(516,123155504037921),(520,124259109585010),(525,123155772473377),(531,1121520566459342962),(534,10551803340134145040398),(537,986407080079966322),(538,9003029041347177382002),(549,8080516178031825715357),(551,97318390079534),(561,9187518983037898793074),(568,1017933926738862194),(571,9298240006267967348906),(579,616567892599378012461369319538),(580,1884385),(583,1085496717980573866),(590,8338910223695779127410),(593,837770147146154099),(595,15237960914989107077151),(597,8671010163818981802098),(602,1121520564580032626),(606,1139547610090455154),(607,76171477238698530483658866),(608,9298276030114096889970),(609,70730241089731879131857010),(615,1099002568590942322),(616,1099002566443196530),(617,846779546565165170),(631,842274297670320242),(632,623996741834566266351730892914),(638,1121524412870746278),(642,279803768576604364068803043350),(645,37782916774041237999403034),(647,1121511768487010418),(649,15771983918),(663,129206643695786),(667,224853617901608),(668,3481969),(670,3547451),(672,8338770595064497520754),(679,15436791923),(684,3547423),(691,986391134678106271),(692,3383599),(694,3481903),(696,3547439),(697,968374535870169230),(699,3416379),(702,15772434587),(706,11585118278274758623261),(708,986406526230118514),(710,9298176929482153582706),(712,1121520564311597170),(714,3481935),(719,264946977058590268120166260767),(722,27808651527885493341773846),(724,2842939),(733,12322906976431257542670),(737,3383659),(738,990912328102273183),(740,2974049),(746,968374537346556018),(747,1135030266030686301),(751,16644882547),(756,3416445),(758,123155906789409),(773,34155733468823776454246414),(776,126457662562382),(777,123155906756641),(783,136353267212366),(784,29319845682389374684241934),(785,986406526565662834),(786,8486484176836486152307),(789,824251650273296430),(794,114363102503057),(796,10671480878),(797,968376736504078450),(799,131953543487632),(806,136354878177310),(817,15436791990),(839,94909310897861870236352559),(844,12987070831177367224352),(845,103366643867762),(846,75263491412736369298186390),(849,842273747041992818),(850,1067469673812541582),(851,1121496924475826326),(854,1884215),(855,16644751542),(867,12765583798203610259485),(868,128658296979562),(870,1032495794575179479080858001434),(871,136355548913776),(874,1753203),(877,119861331779699),(880,138555109589116),(887,16644882646),(888,16644882614),(889,3383583),(892,13960339627),(893,1058459725644046478),(897,279803768724178316658479456278),(899,16980426934),(901,8154429267762761384050),(908,116562259992721),(909,67707963312575267686416417),(912,2482463),(915,113810192195741),(916,2031703),(917,2031846),(934,1753270),(935,138552827887740),(936,3514721),(939,3383643),(943,119861130215514),(944,842268247806033966),(947,1058466321506164850),(949,136353267761230),(951,93469629595694),(952,15101247670),(953,12766200861180743499802),(957,136353804435486),(968,2031671),(969,2031798),(970,136354475720800),(973,1135011022429913265),(975,3383631),(976,279803768576604378913216659487),(977,3416411),(980,990912328974442610),(981,14832607381),(983,13960339654),(994,1080987070167130256),(995,2039932),(1001,11142315338119445266446),(1005,15772434575),(1011,3416427),(1012,309519165923712734181814820878),(1013,1035946125889749142),(1016,13577366650333239574576),(1026,1135043461982617789),(1031,119311374598343),(1037,120410617782426),(1041,14765744338),(1042,986391685037965471),(1046,1058470170803470504),(1049,29319698112917294823981070),(1053,12765709902292852490266),(1055,13960339611),(1056,29319845736440270149648410),(1057,1058472370632253585),(1063,131955220553809),(1071,1121523315976364201),(1077,14020628946655025913948),(1078,23879015370789649801011222),(1087,15839617250),(1109,1121523315976626377),(1114,972895730301067417),(1117,120960977551517),(1121,129207382007967),(1122,129207382007995),(1124,29319845686869884500394006),(1126,129205234262173),(1129,534854176828936409132123234440),(1131,121510733349021),(1136,136903762043084),(1145,1121514516997619865),(1150,1044962122311327951),(1165,113810125045910),(1172,1058460275534569670),(1175,34156139369260888915304480),(1182,34155991763778151293124625),(1184,824246703410585742),(1185,12765583798204147130397),(1189,10671595665),(1195,16175120566),(1196,15436529779),(1197,532377691032703401500782886926),(1204,103916399558813),(1206,102816485294234),(1219,1040448076048335047),(1224,1360178899908419598),(1227,1135011021960126620),(1237,1135039063399309484),(1238,1040455773166624934),(1243,72543814313632103021019278),(1249,129207784546474),(1250,1884247),(1251,1884374),(1254,1884342),(1255,126457663111246),(1256,126458871070816),(1259,131956831862896),(1260,123155906691105),(1261,12987070831177165439005),(1263,126456052301854),(1264,138553901629564),(1265,12322934001327489499150),(1267,113260301246479),(1273,1040455773099507878),(1276,102816753819818),(1286,986391685037899935),(1291,129207382007965),(1294,13355929156955920621615),(1313,126458468417626),(1314,309519165923789313519502458912),(1319,129208053096635),(1320,824246703410593945),(1322,1053967119656853683),(1330,968375087236792473),(1334,842273747646120104),(1338,309519165923789306371401580573),(1340,129207314825403),(1342,6899906535768945041562),(1354,1139513522344231066),(1376,86441553675605619815735313),(1389,10588940058399664103456),(1391,309514329630138465305336471574),(1401,10588994101595125514272),(1405,14206428078128464511811598),(1407,96768164479022),(1409,842268248410013742),(1413,10551893420373096783894),(1417,113259361722383),(1418,126458870521952),(1422,136354073067610),(1429,129207784521915),(1432,136354475171936),(1436,1753209),(1437,2031830),(1441,128658296430698),(1445,136355549462640),(1447,1884275),(1463,940906974040123966614305194044),(1464,120407261962385),(1467,1040449725315408022),(1474,11142761248908380553254),(1478,120410080870557),(1481,138548934877277),(1482,126458200187035),(1483,932333094467453073),(1493,1040432130646196270),(1494,69291121041790809157195973726378098714),(1496,264946674421302480245042307086),(1498,12765561280206010277919),(1503,132503030833198),(1506,29319845682389375690997777),(1507,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1140bac0390cb1 0x5220d6c72b030b 0x6520a4c1ad0a36 0x5c34241958392) (w 0x1a34349868b0bfa 0x6540f981c30d0e 0x10c400285910a36 0x5d40d68b4f0292)) (q (w 0x9444d686d4802f 0x5c0cd81748293 0x5c0ba80f90292 0x19fc07e86728293) (w 0x4340a282228337 0x121c05b80bb015e 0x5ec31e89b704de 0x58c0e1879b0286))) (q (q (w 0x2a412c82290406 0x67c08281930042 0x2bfc0ed808f002a 0x1a0c0cd81e31756) (w 0x146c07c800500c6 0x6b40a4801702ea 0x1e6c086406384ea 0x18fc4db81590116)) (q (w 0x1be401080710f8a 0x1dbc57f81db0316 0x18c0328043039a 0x5c0ba80f90a36) (w 0x40b44017835a 0x2e540a74021802e 0x18e27281dc8087 0x10e000812b0085)))) (q (q (q (w 0x16440b181d50391 0x276407d862b00c6 0x8439580430862 0x8601c80170cb2) (w 0x4ac4ec803f0bd9 0xfe01c86590002 0xfc31c81cd0315 0x4ac32c802101f2)) (q (w 0x177a00bc039002e 0x2fa010c0170a46 0xbda01fc0170a46 0xfc05680a50662) (w 0x61400b81750042 0x5c29085de802f 0x58c5df81948043 0x2fa01fc01702de))) (q (q (w 0x562021c0170a42 0x175409381cb0322 0x99403280a50ae6 0x10c42928005007e) (w 0x84021801702ae 0x5e0ba804502ea 0x2dda010c0a50215 0x140df403f814a)) (q (w 0xfc59d4043814a 0xfe08a872b02ea 0x106c09d809f172d 0x19609587270256) (w 0x21fa038c51b007d 0xbbc21387db0d4a 0x238412780748117 0x23456085fd0df6))))) (q (q (q (q (w 0x4d41b88093011e 0x1a1c349818d0d0a 0x1401f80170c7a 0x1d65a7866f00e2) (w 0x1ac065802705c1 0x1d401f86d5000a 0x24a419080e0811b 0x1ac06582b10082)) (q (w 0x1a1c34986850daa 0x1d401f866f0c7a 0x1d40be8005011a 0xfc291803f02ea) (w 0x2764000884280eb 0x24e0318074811b 0x24c117885f00d1 0xfc0ba808d000a))) (q (q (w 0xfc29180750002 0x1340fb815a80d3 0x1360b387d303b2 0x1fc5da85a90d1d) (w 0x1d6342866f0102 0x154c04285770d1d 0x19bc03a81170b4a 0xe2203ac685031a)) (q (w 0x20ec20e832d05b6 0x1e8c3a885d3079e 0x1342b5856f0ad2 0x142c142828300ea) (w 0x1c4349847f07ca 0x2cc343818d0d0a 0x19bc34686890d16 0x1a45a78005002e)))) (q (q (q (w 0x1c843e9404d8c7a 0x1040c681650232 0x1b540d58005135a 0x19bc01f801704a2) (w 0xc43e340758d16 0xe3c02081ab0d06 0x1a2c03a80050d0a 0x1a401f80390cde)) (q (w 0xc60268437002e 0x1c6418e8635130d 0xc6018863c809b 0xc60188523007d) (w 0x27140ee407580c6 0xb421f831e80ff 0x140400a809d0432 0xd7c1e2869d0112))) (q (q (w 0x4ac02b8035009a 0xc4309825913b2 0x1a1a00ac175007e 0x68c23f850b07ca) (w 0x54140868d009b 0x1a4c002868501ba 0x1a2c03a807f0a36 0x1a401f80170cde)) (q (w 0x148c0ba8031046e 0xfc290863d007e 0x5c010854e802b 0x1a92010c959002a) (w 0xac23c839f076a 0xbbc030808b050e 0x784052821d1236 0x8400a801702ea)))))) (q (q (q (q (q (w 0x5ac3164021807e 0x17f448d894b019e 0x1a1434180d7014a 0x1a24349800509d2) (w 0x19bc346868b0d0e 0x5d40388015002e 0x10c34140218042 0x5d400a802109ca)) (q (w 0x8401f817502fa 0x51402f804c8043 0x1a1406b85fd1296 0x1a3434586870d26) (w 0x1c400a80050cde 0xfc29080170042 0x19200bc03f0a46 0x5c01c86590a46))) (q (q (w 0x45200ac03f002a 0x5845a740178a36 0x12405c402182ea 0x1a0c0ff8391019a) (w 0x18f4346852709d2 0x5c34380150d02 0x840ba81610d12 0x16bc25387ea8043)) (q (w 0xf9456f8351011e 0x213c01081350d0a 0x18f434086870d26 0x5433781610d1a) (w 0x285a010c175002e 0x2b6c216402b817a 0x1a34015862d1726 0x1a1436a86870c7a)))) (q (q (q (w 0x154055869301c2 0x1a04343884f13ce 0x54010866f0c7a 0xc60ff80cc8057) (w 0x146c34980e10d0a 0x279c02a838d0d06 0x18f43408687109e 0x54010866f0d1a)) (q (w 0x1145a740218056 0x63410586848057 0x21a01fc0150d02 0x14dc08d84c70506) (w 0x2d402e40438122 0x24ba024c3a5060a 0x10c024404d80fa 0x1341d280e50c2e))) (q (q (w 0x11fc3f481f703ea 0x138c36a80170d26 0x15401589e7071a 0x1a04343868b109e) (w 0x19bc0ba868d0c7a 0x30200bc0150042 0x1540ff80cd01d2 0x5402286870d02)) (q (w 0x34c21c859e8057 0x1a0c015868507ca 0x146c349818709d2 0x1a2c42780450d12) (w 0x19bc34686810d0e 0x5d400a802100aa 0x1a0a015c63d002e 0x279c1c6803f0062))))) (q (q (q (q (w 0x1a04343868b109e 0x5c00a80210d1a 0x70200bc63d0056 0x1894010c0a501de) (w 0x5405284a301f2 0xae00b81750daa 0x5942fe83e301b1 0x128c02980411186)) (q (w 0xc605280ef0ae6 0x128c1838b131321 0x18b42dc894b0ae2 0x19bc1f280c306a2) (w 0x1a2a01fc0150d02 0xfc34280310222 0x1a04427851b0d26 0x29400a802b0cde))) (q (q (w 0x1b541f58175002e 0x72a015c6870d1a 0xc601c8659014a 0x5c01c80210cb1) (w 0x16bc3ab89428043 0xdac3f5835106ae 0xc431680210d0a 0x1a043378017014a)) (q (w 0xe432c8045002a 0x196402286890016 0x7fc3f5400b8072 0x1612010c015014a) (w 0x18b402f8145018e 0x14f402585fd1296 0xd442dc85b10ae2 0x1a1428d869307ca)))) (q (q (q (w 0x19bc34086890042 0x2c0ba8015002e 0x864e3872b0056 0x252c1838b131761) (w 0x5dc34280318242 0x213c05280770d16 0xe433786810cb2 0x840058017002a)) (q (w 0x1a4a01fcb3b0056 0x5b4345851b0222 0x84005802b002e 0xe432c86810cde) (w 0x10e01f8015109e 0x5434080310cdd 0x252c363862c8063 0x2f142d785fd0eae))) (q (q (w 0x20b41f282d906a2 0x146c42f85910d26 0xac018868b045e 0x1a0433780210016) (w 0xe432c8015109e 0x1a12005c03f002e 0x12aa005c00b0086 0x5e117816d048a)) (q (w 0x2e343800b0d19 0x52c5b840218912 0x1a14097803c8057 0x2502015c94b0056) (w 0x614010403d804a 0x4bc018868a807f 0x1a0c19481770d0a 0x1a4401584df0bfa))))))) (q (q (q (q (q (q (w 0x54337868107d6 0x8401f811502ea 0x2c291868d0016 0x2942010c0630017) (w 0x4ac4a5813b007a 0xc602d800a8057 0x276201ec07f0015 0xfe00580310a46)) (q (w 0x40c0b181a714a9 0xbd411489f303aa 0xf4000801501f2 0x19643098259007e) (w 0x10e01880390016 0x1a7423b840d0e35 0x15f401b81b105d2 0x16440b1882d002e))) (q (q (w 0x12ac0b6822f02e6 0x964000812b002a 0x184c2f680210a36 0x2c32c803f007a) (w 0x121a00bc0310072 0x1a3c05b88d708ba 0x33c140809d0e36 0x172c29e826d04ce)) (q (w 0x10ac143826f143a 0x1a2c0d186130bda 0xd44f982110cde 0x54000824d0492) (w 0x1a2c23f804304b2 0x8428d8693002e 0xfc346803d0bda 0xc401c86590c26)))) (q (q (q (w 0x21ac28040218016 0xf7c22e83c707c6 0x1a1416c80e9171a 0x1f9c2f4817f08de) (w 0x840b28b850ad6 0x5c34581a308fe 0x96400a86810cde 0x17b428d86930086)) (q (w 0x1964309868d007a 0x148c00580310072 0x50420440178062 0xe432c802b0836) (w 0x2c01880170a46 0x2c29081148017 0x86037800a802f 0x2cea015c94b002d))) (q (q (w 0x5c0ba802102ee 0x29403b868a8063 0xf94310868305ba 0x1a4c2fe8b1309be) (w 0x1a0434886870d0a 0x1cac010851d002a 0xc401580170016 0x1da015c1ad02ea)) (q (w 0x137c3458683014a 0x1a0434886850242 0x8400b80150cde 0x5d4018802b008a) (w 0x16c00585250e56 0x98c005c00b0a42 0x5e0d9800a802b 0x2a010ca4f0015))))) (q (q (q (q (w 0xa24005402b841e 0xd60dc800a8063 0x2a01bc0f30015 0x3c4005403981d6) (w 0xfe076800a807b 0x2a021c0e70015 0x9ec005404584ee 0x12e148800a8093)) (q (w 0x2a029c27f0015 0x3d400540558436 0x17e146800a80bb 0x2a030c3690015) (w 0x231400540658716 0x1be466800a80d3 0x2a038c1090015 0x540d24075896a))) (q (q (w 0x1f6506800a802b 0x2a040cb030015 0x12fc005408593f2 0x226536800a810f) (w 0x2a045ca7d0015 0x1344005408d94f2 0x24e269800a8123 0x2a04ec4ef0015)) (q (w 0x143c00540a589e2 0x2ae2a0800a8153 0x2a056c58d0015 0x2a5400540af8ec2) (w 0x2de0bc800a8167 0x2a05cc69b0015 0x1a8c00540bb9656 0x2fe0c1800a817b)))) (q (q (q (w 0x2a060c1890015 0x171400540c38896 0x32e4b4800a818f 0x2a069c2730015) (w 0xa2c00540d9831e 0x386231800a81bb 0x2a033c0670015 0x73c00540e5838e)) (q (w 0x3a6412800a81cf 0x2a075c1a90015 0x1d9c00540ed847e 0x3c60da800a81df) (w 0x2a079c1b70015 0x127400540f589fa 0x42631d800a8207 0x2a085c1af0015))) (q (q (w 0x6ec005410d92da 0x4562b3800a8223 0x2a041c0830015 0x7c00540238046) (w 0x486118800a803f 0x2a093c1d30015 0x4c0054135872a 0x4a6094800a8027)) (q (w 0x2a0a0c1fb0015 0xc005414382a6 0x2e08381628007 0xff441140818102) (w 0x11c426781ff09b2 0x58c16480c4820f 0xa8c02f80ff0866 0x29c3d5813711c2)))))) (q (q (q (q (q (w 0x1242c480471036 0x41c0a6803703fe 0x2564010843108e2 0x316331870700ba) (w 0x1bba07fc0010cc5 0x10c42ef8055027e 0x19a083c021018a 0x1b4206fc25701be)) (q (w 0x124094828114ea 0x18445a18633006e 0x8406c808909c6 0x1406f80c30d1a) (w 0x2c54062810700ba 0x8402a80d88043 0x1a010c07f018a 0xdc28980bd06ce))) (q (q (w 0x15405584c0800f 0x14842ef85210a3a 0x31401080070862 0x6f400a4007806e) (w 0x33c0208012802b 0x302009c1170236 0x23c067811300e6 0x46402081268043)) (q (w 0x16e42ac80130042 0x290c19283e5083e 0x275c33189cf13c2 0x1c1c00b895901e6) (w 0x36c00a4013800e 0x16ec41d846f009e 0x16bc3cf87570b86 0xb741f2841f148a)))) (q (q (q (w 0x2784521832508fe 0x4c4eb89cf0d92 0x1c383801713be 0x4e4ab89d101fe) (w 0x24c06e81510a4d 0x144c2ef80bd01d6 0x44440240158026 0x15404884110172)) (q (w 0x4c00a84310bbe 0x5e07d80ae802b 0x4040b1825300cd 0x1a12010c0df020a) (w 0x175c1a885b10d9a 0x1a4c31680cf0502 0x146c06080930242 0x1a3402a80d30a26))) (q (q (w 0x2eb45e3404f8a42 0x48406782810bae 0xd5c02e80bd0126 0x13c21884bd00c2) (w 0x34c1858055000e 0x545a785210d1a 0x7a003c6870026 0x2d3c00385ed0086)) (q (w 0x3c4009801501be 0x4e00d813a800f 0x85a00ac10d0101 0x1a00dc045100a) (w 0x104400d40078912 0x17f410a86848037 0x1a00fc68b0d26 0x2914330404380b2))))) (q (q (q (q (w 0x199c332866d0cb6 0x5c07d800a808b 0x1d3c07e875e802f 0x23843858308809f) (w 0x48c1378501101e 0x125c0bd801108be 0x12428d805f0196 0x674007801d0052)) (q (w 0x5402982750a46 0xa1c4554011800e 0x1c01d839d0546 0x109c151403b91c2) (w 0xc2401d8445055e 0x11201dc0070e16 0xf7c1f1804589da 0x175c02240598d06))) (q (q (w 0x38c01d868300b2 0x4414c899703a2 0x674014801d001e 0x10c291851b04ea) (w 0x12414080530046 0xcac003805d002a 0x2e012800a801f 0x6aa008c05f016d)) (q (w 0x23243434015804a 0x13d427b88d30132 0x1f142228019086a 0x39c31e81390642) (w 0x68401b802d107e 0x5740088155002a 0x148c28d80170016 0x33c003832b0086)))) (q (q (q (w 0x18f2008c05d001e 0x146c2278037003e 0x148c005811d0086 0x3c00380230086) (w 0x794195801100ba 0x3e02786828017 0x46005805d0219 0xe9434288410d0d)) (q (w 0x2143b784410a02 0x17401b802501ce 0x1d400385230a36 0x2a406783570426) (w 0xcac021800b0022 0x184c01882388023 0xac10980110332 0x10c19585230016))) (q (q (w 0x265a005c0430a42 0x4606080bf0116 0x4412880f50259 0x2f428d80df01c6) (w 0x19c12981c50042 0x2c003804301f2 0x19c12981c5004a 0x1c00580f90086)) (q (w 0xd423c400781e2 0xb94064400b85e2 0xd441f180688023 0xaa200ac325016a) (w 0x18b41e480d10572 0xb6406781350022 0x182c3d08833001a 0x541d283970a0a)))))))) (q (q (q (q (q (q (q (w 0x1c19280cd06b6 0x144341851b086e 0x1b3c30f86c5000e 0x3628d84db09ca) (w 0x4c431b804b00dd 0x14419284db0d76 0x146c003861f0a36 0x1b3c006851b1662)) (q (w 0x7444d5400d8a36 0xdc01a800b0092 0x256a005c00d00d2 0x2d4381808f0db6) (w 0x1a4c342838107ca 0x1a04003832500a2 0x95c0b980668023 0x2c0088686802b))) (q (q (w 0x90c36a868d001a 0x146c0a1400b8c7a 0x177c0058367001b 0xc342400b8016) (w 0xe34585990b76 0x156408c80cf0165 0x541f540038006 0x1a1c4278b4f0006)) (q (w 0x1c195868113ce 0xbc06140038016 0xf8c5c986851176 0xe9405a83510702) (w 0x1a1c427847f009a 0x14421b86930d16 0x1a0436a8015070e 0xc00580070656)))) (q (q (q (w 0x148c34683eb169e 0xfac290863d07d6 0x1ebc013852e8007 0xc15881ab00d6) (w 0x2c1b381428017 0x146c29084e50d06 0x24f402b85fc8017 0x1a1c34683a508a2)) (q (w 0x148401981ab11fa 0x1c36a868900da 0xc005825109c6 0xbbc05d400387d6) (w 0x4612c80668017 0x1a32001c0630005 0x294400940158106 0x42c36a40138256))) (q (q (w 0x43a001c0030656 0xc003822f055e 0x660538076802f 0x39200ec00301d9) (w 0x2c2c08c808f019e 0x14400180d3000e 0x7e00180d3000e 0x8628d801d0e55)) (q (w 0x1a0430b884f012d 0x18f400380238d0e 0x148400180190d06 0x1dc400180190d5e) (w 0x664e680030032 0x8d423b848f02c5 0x27405c803502e6 0xc1178091015a))))) (q (q (q (q (w 0x1e41c08684804b 0x13a429086830d1a 0x7c37985af0e56 0x34c31e86870d12) (w 0x6401280030d26 0x482013c6130042 0x59414c81df033e 0x27405c815f02ba)) (q (w 0xa6003800300e2 0x9c01080250911 0x10cc34240198032 0x10842dd82a5074a) (w 0x9e0018007075a 0x1d340138521109d 0x6434586870f26 0x16bc2aa859513ce))) (q (q (w 0x196431e80f70de6 0x184c00386170d02 0x1474427402b832e 0x34c0038051004e) (w 0x16bc2aa85950006 0x8a016c01f0de6 0x1a2c01686830a3a 0xac00c80070d0e)) (q (w 0x1ea2018c63d0c26 0x1074316868507c6 0x1a441d889db0d32 0x1a2c013884f0a42) (w 0x1a4c00c86870c2e 0x34c00380510062 0x16bc2aa85950006 0xac309801f0de6)))) (q (q (q (w 0x137c15f8022804f 0x18f401380070d06 0x9e001811e8047 0x11bc215819f0035) (w 0x6e16e847f0302 0x1a1400d85250d19 0x1a4c291872b004e 0x34c02a868b0a3e)) (q (w 0x154c3f380230006 0x640158001003e 0x148c01140198c7a 0x6600c86830e52) (w 0xc290822f0019 0x291200dc6ad001b 0xbc1f1807d0502 0x401e8361008e))) (q (q (w 0x11bc0eb87f08047 0x1e7c2e1853913c6 0xb741c085af0b66 0x1a4c23f80230d0a) (w 0xc346884f0a36 0x1a2c00080070d02 0x643c985210036 0x148c3a686870cb2)) (q (w 0x5401f81248037 0x6e00d8792802b 0xc00d81090031 0x146c01289c48047) (w 0xf8c06340278036 0x4c140802f148a 0x15401e811501d2 0x172400440138006)))))) (q (q (q (q (q (w 0x1a1421583e50302 0x146c34980130206 0xc34680270d16 0xea400d86810032) (w 0x185c34380230d06 0x42459c40098a42 0x6400480138d22 0x4a004c0030036)) (q (w 0xc00d80090a46 0x7fc04640098032 0x6600181408027 0x6e293801d0de1) (w 0x2418580d30f25 0x273200ec51b0006 0x24011c30b01a6 0x2bcc08d40278006))) (q (q (w 0x1a1c3428693012a 0xe9431e86170cb2 0x6ac01980d50082 0xc2c069806d00d6) (w 0xae00e80030012 0xac00780050011 0xc004830b01a6 0x34c3c98027003a)) (q (w 0x1600180090616 0x1400087710c25 0xc004830b01a6 0x40f786588003) (w 0xc004830b01a6 0xc2c06986590f22 0x8a000c0030012 0x600480010006)))) (q (q (q (w 0x1abc002c0030025 0x1a045c987028013 0x1600286628027 0x1400cc51b0031) (w 0x148400440058036 0x1600180ef000a 0x270a00cc0191399 0xf6c00b82a3006a)) (q (w 0x21b200bc003045e 0xf94381401b85b2 0x5c047876b0dc2 0x2d2c58e80770162) (w 0x1c31e86af0f2a 0x1bc400c80050006 0x48414c40058032 0x4cc01a815f02ba))) (q (q (w 0x400382590172 0x5e012800300aa 0x1600280210a4e 0x6c05d40198a42) (w 0x1dc047810f054a 0x6400386af0ed6 0x8bc0058003045e 0x18f400c86f10006)) (q (w 0x147401282d08017 0x148c002c00b000a 0x1bc2004c0090017 0xc0058009025e) (w 0x147c0024009800a 0x5c012872a800b 0x794002c009000a 0xc01a81208013))))) (q (q (q (q (w 0x1600281990012 0x279c340809b00f5 0x1c0018013109e 0x7b43a640098d1a) (w 0x1484000851b0012 0xc09e80468013 0x1a1c004874d0072 0x107a004c659139a)) (q (w 0x213c4f38681016a 0x1c00083c303da 0x1a1434983e5001e 0x148428d80090d0e) (w 0x263c9863d139a 0x1a2c26f802d0d05 0x34c18586870d22 0x14004851b0006))) (q (q (w 0x67c01b80bc8017 0x44047816515f6 0x14402a80010d4e 0x3e00180d3000e) (w 0x405184c300c9 0x2cec009c00300aa 0x3f4341400f801e 0x32c29085d716de)) (q (w 0x2e401481730502 0x412c801111e6 0x154c2f4805100aa 0x34c00f85550ada) (w 0x2c349800f000e 0x4600280090006 0xb741f280a3080d 0x1a2c3428b3b0d32)))) (q (q (q (w 0x1a4c00780110d0e 0x14437985af0016 0x34c0028001003e 0x18f400380030012) (w 0x2e2005c1e50013 0x240cc800b0096 0x954052400f8006 0x1fc000800301c2)) (q (w 0x3c00480050016 0x66406580b8801f 0x3c001800b0012 0x2e3c985230013) (w 0x1dca007c1710011 0x4c072839f019e 0x1e8c00783bd0146 0x24000801f0aa6))) (q (q (w 0x2c069830b000a 0x24291805b0006 0x1942228086800b 0x28c532851f116a) (w 0xc02a8001077a 0x2c291877b0a46 0x1432680050012 0x188a002c0090a46)) (q (w 0x1d3400080030142 0x51c00a4009800a 0x1a4c34280d70bfa 0x1c343868b0d1a) (w 0x146c00480050002 0x1e4a003c793001a 0x27340f280070a42 0x392003c7930a46))))))) (w 0x14003809f007e 0x10006 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h59 h69 h96 h97 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1214,Z2365,Z3907⟩,⟨(R u1 Z421 1),Z1500,Z2756,(R (R Z4067 u32 32) u96 96)⟩,⟨Z716,(R u98 Z1943 98),(R Z3121 u123 123),Z716⟩,⟨(R u18 Z971 18),(R u98 Z2161 98),Z3620,(R u18 Z971 18)⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1286 u73 73) u81 81),(R (R Z2460 u47 47) u64 64),Z3936⟩,⟨Z545,(R u98 Z1739 98),(R (R Z2884 u55 55) u64 64),Z4112⟩,⟨(R Z772 u111 111),Z2011,(R u128 (R u127 Z3295 127) 128),(R Z772 u111 111)⟩,⟨Z1025,(R (R Z2221 u111 111) u123 123),Z3716,Z1025⟩⟩,⟨⟨Z300,Z1369,Z2624,Z3970⟩,⟨Z606,(R u34 Z1814 34),(R (R Z2964 u123 123) u125 125),Z4136⟩,⟨Z804,Z2047,Z3352,Z804⟩,⟨(R u18 Z1087 18),Z2258,Z3800,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 Z341 69),(R Z1446 u96 96),Z2683,Z4041⟩,⟨(R Z639 u5 5),Z1881,(R u63 (R u59 Z3025 59) 63),Z4167⟩,⟨(R u82 Z910 82),Z2102,Z3496,(R u82 Z910 82)⟩,⟨Z1156,(R (R Z2328 u111 111) u125 125),Z3854,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1230 u96 96),Z2374,Z3913⟩,⟨Z498,Z1532,(R Z2776 u50 50),(R (R Z4073 u32 32) u96 96)⟩,⟨Z720,Z1955,(R (R Z3200 u61 61) u64 64),Z720⟩,⟨(R u82 Z997 82),(R u59 Z2173 59),Z3639,(R u82 Z997 82)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u82 Z1322 82),(R Z2483 u111 111),Z3944⟩,⟨(R (R Z560 u67 67) u73 73),(R Z1770 u33 33),(R u128 Z2905 128),Z4118⟩,⟨(R (R Z776 u95 95) u111 111),Z2021,Z3317,(R (R Z776 u95 95) u111 111)⟩,⟨(R u69 Z1052 69),Z2230,Z3739,(R u69 Z1052 69)⟩⟩,⟨⟨Z309,(R (R Z1389 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3976⟩,⟨Z614,(R u98 Z1829 98),Z2978,Z4153⟩,⟨Z810,Z2056,Z3397,Z810⟩,⟨(R u82 Z1109 82),Z2275,Z3808,(R u82 Z1109 82)⟩⟩,⟨⟨Z353,(R (R Z1470 u31 31) u61 61),Z2700,Z4047⟩,⟨(R u69 Z653 69),(R u69 Z1888 69),(R u63 (R u59 Z3035 59) 63),(R u69 Z653 69)⟩,⟨Z935,(R (R Z2116 u73 73) u97 97),Z3536,Z935⟩,⟨(R Z1176 u95 95),Z2339,Z3874,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨Z184,Z1235,Z2378,Z3918⟩,⟨Z513,Z1536,Z2787,(R (R Z4077 u32 32) u96 96)⟩,⟨Z724,(R (R Z1983 u47 47) u55 55),(R u128 Z3216 128),Z724⟩,⟨(R u82 Z1007 82),(R u59 Z2190 59),Z3680,(R u82 Z1007 82)⟩⟩,⟨⟨(R u69 Z244 69),(R u82 Z1329 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3952⟩,⟨Z574,Z1789,(R u59 Z2928 59),Z4123⟩,⟨Z781,Z2039,Z3323,Z781⟩,⟨(R u69 Z1059 69),Z2242,Z3759,(R u69 Z1059 69)⟩⟩,⟨⟨Z320,Z1423,Z2647,(R (R Z4019 u32 32) u96 96)⟩,⟨Z619,(R u98 Z1839 98),Z2995,Z4157⟩,⟨Z821,Z2061,Z3460,Z821⟩,⟨(R u82 Z1120 82),(R (R Z2300 u47 47) u61 61),Z3823,(R u82 Z1120 82)⟩⟩,⟨⟨Z399,Z1479,(R (R Z2726 u55 55) u61 61),Z4054⟩,⟨Z660,(R u69 Z1898 69),(R u59 Z3079 59),Z660⟩,⟨Z950,(R u34 Z2131 34),Z3543,Z950⟩,⟨(R (R Z1181 u95 95) u119 119),Z2356,Z3881,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1268,Z2435,Z3928⟩,⟨Z522,(R Z1552 u96 96),(R Z2805 u114 114),Z4108⟩,⟨(R (R Z748 u31 31) u47 47),(R Z2006 u111 111),Z3222,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1011 82),Z2205,Z3688,(R u82 Z1011 82)⟩⟩,⟨⟨(R u69 Z277 69),Z1337,(R u59 Z2602 59),Z3960⟩,⟨Z596,Z1799,Z2958,Z4129⟩,⟨Z788,Z2043,Z3335,Z788⟩,⟨(R u69 Z1069 69),Z2254,Z3764,(R u69 Z1069 69)⟩⟩,⟨⟨Z334,Z1430,Z2679,(R (R Z4035 u32 32) u96 96)⟩,⟨Z630,Z1852,(R Z3017 u114 114),Z4162⟩,⟨(R Z829 u96 96),(R Z2088 u33 33),Z3467,(R Z829 u96 96)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3830,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z403,(R (R Z1496 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4060⟩,⟨Z680,(R u98 Z1932 98),Z3113,Z680⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z2152 98),Z3594,(R (R Z966 u67 67) u81 81)⟩,⟨Z1192,Z2361,Z3901,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z1215,Z2368,Z3908⟩,⟨(R u1 Z424 1),Z1507,Z2757,(R (R Z4068 u32 32) u96 96)⟩,⟨Z717,(R u98 Z1948 98),Z3177,Z717⟩,⟨(R u18 Z973 18),(R u98 Z2163 98),Z3632,(R u18 Z973 18)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R u18 Z1293 18),(R u128 Z2473 128),Z3938⟩,⟨Z548,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z2900 128),Z4113⟩,⟨(R (R Z773 u95 95) u111 111),Z2013,(R u128 (R u127 Z3296 127) 128),(R (R Z773 u95 95) u111 111)⟩,⟨Z1038,(R (R Z2222 u111 111) u123 123),Z3733,Z1038⟩⟩,⟨⟨Z305,Z1370,Z2630,Z3971⟩,⟨Z610,(R u98 Z1826 98),Z2965,Z4137⟩,⟨Z805,Z2052,Z3372,Z805⟩,⟨(R u18 Z1094 18),Z2259,Z3801,(R u18 Z1094 18)⟩⟩,⟨⟨(R u69 Z342 69),Z1447,Z2693,Z4044⟩,⟨(R u69 Z646 69),(R u69 Z1882 69),(R u63 (R u59 Z3029 59) 63),(R u69 Z646 69)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2112 u73 73) u97 97),Z3500,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1158,Z2329,Z3866,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1232 u96 96),Z2375,Z3914⟩,⟨(R (R Z509 u66 66) u73 73),Z1533,(R Z2778 u50 50),(R (R Z4074 u32 32) u96 96)⟩,⟨Z721,Z1958,(R (R Z3201 u61 61) u64 64),Z721⟩,⟨(R u82 Z998 82),(R u59 Z2178 59),Z3641,(R u82 Z998 82)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u82 Z1323 82),Z2488,Z3945⟩,⟨(R (R Z562 u67 67) u73 73),Z1777,Z2912,Z4120⟩,⟨Z777,Z2026,Z3318,Z777⟩,⟨Z1053,Z2233,Z3741,Z1053⟩⟩,⟨⟨Z310,(R (R Z1390 u95 95) u123 123),(R Z2644 u123 123),Z3977⟩,⟨Z616,(R u98 Z1836 98),(R Z2989 u50 50),Z4154⟩,⟨Z812,Z2057,Z3399,Z812⟩,⟨(R u82 Z1113 82),Z2276,Z3809,(R u82 Z1113 82)⟩⟩,⟨⟨Z377,(R (R Z1471 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z4048⟩,⟨Z654,Z1892,(R u63 (R u59 Z3036 59) 63),Z654⟩,⟨Z936,Z2117,Z3538,Z936⟩,⟨(R (R Z1177 u95 95) u119 119),Z2342,Z3875,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z185,(R Z1259 u17 17),Z2379,Z3919⟩,⟨Z517,Z1545,Z2788,(R (R Z4078 u32 32) u96 96)⟩,⟨Z735,(R (R Z1984 u47 47) u55 55),(R u128 Z3217 128),Z735⟩,⟨(R u82 Z1008 82),(R Z2192 u47 47),Z3682,(R u82 Z1008 82)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R u82 Z1331 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3955⟩,⟨Z592,(R (R Z1794 u67 67) u97 97),Z2946,Z4124⟩,⟨Z782,Z2040,Z3325,Z782⟩,⟨(R u69 Z1063 69),Z2250,Z3761,(R u69 Z1063 69)⟩⟩,⟨⟨(R u69 Z328 69),Z1424,Z2653,Z4025⟩,⟨Z621,(R u98 Z1840 98),Z2997,Z4158⟩,⟨(R Z826 u96 96),Z2062,Z3462,(R Z826 u96 96)⟩,⟨(R u82 Z1121 82),(R (R Z2302 u47 47) u61 61),Z3826,(R u82 Z1121 82)⟩⟩,⟨⟨Z400,Z1481,Z2736,Z4055⟩,⟨(R u69 Z664 69),(R Z1899 u97 97),(R u128 Z3108 128),(R u69 Z664 69)⟩,⟨Z952,(R u98 Z2145 98),Z3553,Z952⟩,⟨Z1182,Z2357,Z3895,Z1182⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1274,(R (R Z2456 u47 47) u64 64),Z3929⟩,⟨Z531,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2859,Z4109⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2008 u111 111) u119 119),(R u128 (R u127 Z3291 127) 128),(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1012 82),Z2211,Z3697,(R u82 Z1012 82)⟩⟩,⟨⟨(R u69 Z282 69),Z1341,(R u59 Z2603 59),Z3964⟩,⟨Z598,(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),Z4131⟩,⟨Z790,Z2044,Z3337,Z790⟩,⟨(R Z1071 u81 81),Z2255,Z3774,(R Z1071 u81 81)⟩⟩,⟨⟨Z335,Z1436,Z2680,Z4038⟩,⟨Z631,Z1860,(R u63 (R u59 Z3019 59) 63),Z4163⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2091,Z3488,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2324 u111 111),Z3831,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z405,(R (R Z1497 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z4061⟩,⟨Z701,(R u98 Z1936 98),(R u128 Z3114 128),Z701⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z2154 98),Z3595,(R (R Z967 u67 67) u81 81)⟩,⟨Z1198,Z2362,Z3902,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1218,Z2370,Z3909⟩,⟨(R u1 Z426 1),Z1509,Z2767,(R (R Z4069 u32 32) u96 96)⟩,⟨Z718,(R u98 Z1949 98),(R (R Z3198 u61 61) u64 64),Z718⟩,⟨(R u18 Z974 18),Z2166,Z3633,(R u18 Z974 18)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R u82 Z1316 82),(R u128 Z2475 128),Z3939⟩,⟨Z557,Z1746,Z2901,Z4114⟩,⟨(R (R Z774 u95 95) u111 111),Z2019,(R u128 (R u127 Z3298 127) 128),(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1044 u5 5) u17 17),Z2223,Z3735,(R (R Z1044 u5 5) u17 17)⟩⟩,⟨⟨Z307,Z1375,Z2636,Z3972⟩,⟨Z611,(R u98 Z1827 98),Z2966,Z4139⟩,⟨Z807,Z2053,Z3380,Z807⟩,⟨(R u82 Z1103 82),Z2265,Z3803,(R u82 Z1103 82)⟩⟩,⟨⟨Z346,Z1455,(R Z2696 u114 114),Z4045⟩,⟨Z647,Z1886,(R u63 (R u59 Z3030 59) 63),Z647⟩,⟨Z917,(R (R Z2114 u73 73) u97 97),Z3505,Z917⟩,⟨Z1161,Z2332,Z3868,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1233 u96 96),Z2376,Z3916⟩,⟨(R (R Z510 u66 66) u73 73),Z1534,Z2782,(R (R Z4075 u32 32) u96 96)⟩,⟨Z722,(R (R Z1979 u47 47) u55 55),(R u128 Z3214 128),Z722⟩,⟨(R u82 Z999 82),(R u59 Z2180 59),Z3644,(R u82 Z999 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u82 Z1325 82),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z3946 u32 32) u96 96)⟩,⟨(R (R Z564 u67 67) u73 73),Z1778,(R u59 Z2915 59),Z4121⟩,⟨Z778,Z2028,Z3319,Z778⟩,⟨(R u69 Z1057 69),Z2236,Z3756,(R u69 Z1057 69)⟩⟩,⟨⟨Z317,(R (R Z1392 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3979⟩,⟨Z617,(R u98 Z1837 98),Z2992,Z4155⟩,⟨Z814,Z2058,Z3427,Z814⟩,⟨(R u82 Z1115 82),(R (R Z2297 u47 47) u61 61),Z3813,(R u82 Z1115 82)⟩⟩,⟨⟨Z378,(R (R Z1473 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z4049⟩,⟨(R u69 Z658 69),(R u69 Z1893 69),(R u63 (R u59 Z3037 59) 63),(R u69 Z658 69)⟩,⟨(R Z941 u17 17),(R u34 Z2119 34),Z3540,(R Z941 u17 17)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2343,Z3877,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z187,Z1262,Z2380,Z3923⟩,⟨Z518,Z1546,(R Z2800 u114 114),Z4104⟩,⟨(R Z746 u47 47),Z1991,(R u128 Z3218 128),(R Z746 u47 47)⟩,⟨(R u82 Z1009 82),Z2198,Z3684,(R u82 Z1009 82)⟩⟩,⟨⟨(R u69 Z275 69),(R u82 Z1332 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3957⟩,⟨Z593,(R (R Z1795 u67 67) u97 97),Z2947,Z4127⟩,⟨Z784,Z2041,Z3327,Z784⟩,⟨Z1064,Z2252,Z3762,Z1064⟩⟩,⟨⟨(R u69 Z329 69),Z1428,(R Z2671 u50 50),Z4032⟩,⟨Z622,(R u98 Z1841 98),Z2998,Z4160⟩,⟨(R Z827 u96 96),Z2063,Z3464,(R Z827 u96 96)⟩,⟨Z1129,Z2307,Z3827,Z1129⟩⟩,⟨⟨Z401,Z1490,(R (R Z2747 u119 119) u125 125),Z4056⟩,⟨(R Z667 u73 73),Z1905,(R u128 Z3109 128),(R Z667 u73 73)⟩,⟨Z961,(R u98 Z2148 98),Z3589,Z961⟩,⟨Z1186,Z2358,Z3896,Z1186⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1282 u73 73) u81 81),(R (R Z2458 u47 47) u64 64),Z3930⟩,⟨Z536,(R u98 Z1735 98),(R (R Z2880 u55 55) u64 64),Z4110⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2009 u111 111) u119 119),(R u128 (R u127 Z3292 127) 128),(R (R Z750 u31 31) u47 47)⟩,⟨Z1021,(R (R Z2217 u111 111) u123 123),Z3703,Z1021⟩⟩,⟨⟨Z287,(R u59 Z1356 59),(R u59 Z2614 59),(R (R Z3966 u32 32) u96 96)⟩,⟨Z599,(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z4132⟩,⟨Z792,Z2045,Z3339,Z792⟩,⟨(R u18 Z1081 18),Z2256,Z3794,(R u18 Z1081 18)⟩⟩,⟨⟨Z336,Z1440,Z2681,Z4039⟩,⟨Z634,Z1866,(R u63 (R u59 Z3023 59) 63),Z4164⟩,⟨(R u82 Z906 82),Z2093,Z3489,(R u82 Z906 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3832,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1498 u125 125),Z2753,Z4063⟩,⟨Z707,(R u98 Z1937 98),(R u128 Z3115 128),Z707⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z2157 98),Z3596,(R (R Z969 u67 67) u81 81)⟩,⟨Z1211,Z2363,(R (R Z3903 u32 32) u96 96),Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1227,Z2371,Z3912⟩,⟨Z497,Z1510,Z2768,(R (R Z4070 u32 32) u96 96)⟩,⟨Z719,(R u98 Z1950 98),(R (R Z3199 u61 61) u64 64),Z719⟩,⟨(R u18 Z983 18),Z2170,Z3635,(R u18 Z983 18)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u82 Z1319 82),(R u128 Z2477 128),Z3940⟩,⟨(R (R Z559 u67 67) u73 73),Z1752,Z2904,Z4115⟩,⟨(R (R Z775 u95 95) u111 111),Z2020,(R u128 (R Z3316 u96 96) 128),(R (R Z775 u95 95) u111 111)⟩,⟨Z1051,Z2229,Z3738,Z1051⟩⟩,⟨⟨Z308,Z1381,(R (R Z2641 u119 119) u123 123),Z3975⟩,⟨Z613,(R u98 Z1828 98),Z2972,Z4140⟩,⟨Z808,Z2055,Z3395,Z808⟩,⟨(R u82 Z1107 82),Z2269,Z3806,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z351 u67 67),(R (R Z1469 u31 31) u61 61),(R Z2699 u114 114),Z4046⟩,⟨(R u69 Z652 69),(R u69 Z1887 69),(R u63 (R u59 Z3031 59) 63),(R u69 Z652 69)⟩,⟨Z924,(R (R Z2115 u73 73) u97 97),Z3524,Z924⟩,⟨Z1167,Z2333,Z3873,Z1167⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z1234 u96 96),Z2377,Z3917⟩,⟨Z512,Z1535,Z2783,(R (R Z4076 u32 32) u96 96)⟩,⟨Z723,(R (R Z1982 u47 47) u55 55),(R u128 Z3215 128),Z723⟩,⟨(R u82 Z1000 82),(R u59 Z2186 59),Z3651,(R u82 Z1000 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u82 Z1328 82),Z2525,Z3951⟩,⟨Z565,Z1780,(R u59 Z2916 59),Z4122⟩,⟨Z779,Z2031,Z3321,Z779⟩,⟨Z1058,Z2241,Z3758,Z1058⟩⟩,⟨⟨Z318,(R (R Z1393 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3980⟩,⟨Z618,(R u98 Z1838 98),Z2994,Z4156⟩,⟨Z816,Z2060,Z3445,Z816⟩,⟨(R u82 Z1119 82),(R (R Z2299 u47 47) u61 61),Z3816,(R u82 Z1119 82)⟩⟩,⟨⟨Z398,Z1478,(R (R Z2724 u55 55) u61 61),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u69 Z659 69),(R u69 Z1894 69),Z3071,(R u69 Z659 69)⟩,⟨Z948,(R u34 Z2128 34),Z3542,Z948⟩,⟨(R (R Z1180 u95 95) u119 119),Z2345,Z3879,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1265,Z2381,(R (R Z3925 u32 32) u96 96)⟩,⟨Z519,(R Z1548 u96 96),(R Z2801 u114 114),Z4105⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2005 u111 111) u119 119),(R u128 Z3219 128),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1010 82),Z2200,Z3686,(R u82 Z1010 82)⟩⟩,⟨⟨(R u69 Z276 69),(R u82 Z1334 82),Z2594,Z3959⟩,⟨Z595,(R (R Z1796 u67 67) u97 97),Z2948,Z4128⟩,⟨Z786,Z2042,Z3328,Z786⟩,⟨(R u69 Z1065 69),Z2253,Z3763,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 Z330 69),Z1429,Z2678,Z4034⟩,⟨Z628,Z1850,(R Z3016 u114 114),Z4161⟩,⟨(R Z828 u96 96),Z2064,Z3465,(R Z828 u96 96)⟩,⟨Z1132,Z2309,Z3829,Z1132⟩⟩,⟨⟨Z402,(R (R Z1495 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z4059⟩,⟨Z671,(R u34 Z1922 34),(R u128 Z3110 128),Z671⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z2151 98),Z3591,(R (R Z964 u67 67) u81 81)⟩,⟨Z1189,Z2359,Z3897,Z1189⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1285 u73 73) u81 81),(R (R Z2459 u47 47) u64 64),Z3931⟩,⟨Z544,(R u98 Z1736 98),(R (R Z2883 u55 55) u64 64),Z4111⟩,⟨Z751,(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3293 127) 128),Z751⟩,⟨Z1023,(R (R Z2219 u111 111) u123 123),Z3706,Z1023⟩⟩,⟨⟨Z288,(R u59 Z1361 59),Z2623,Z3969⟩,⟨Z600,(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),Z4135⟩,⟨Z795,Z2046,Z3341,Z795⟩,⟨(R u18 Z1083 18),Z2257,Z3797,(R u18 Z1083 18)⟩⟩,⟨⟨(R u69 Z340 69),(R Z1441 u96 96),Z2682,Z4040⟩,⟨Z637,Z1880,(R u63 (R u59 Z3024 59) 63),Z4165⟩,⟨(R u82 Z907 82),Z2096,Z3495,(R u82 Z907 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3848,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1499 u95 95) u125 125),Z2755,Z4064⟩,⟨Z713,(R u98 Z1942 98),Z3117,Z713⟩,⟨Z970,(R u98 Z2160 98),Z3613,Z970⟩,⟨Z1212,Z2364,Z3906,Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
