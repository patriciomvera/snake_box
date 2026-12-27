import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2546950 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131956428636256) (lf 90119) (lf 90119)) (lf 4094042157) (lf 62128917192781) (lf 16712114409)) (node (lf 96217938911371) (lf 11289920815357093109778) (lf 14564384967) (lf 3309875)) (node (lf 102815008792731) (lf 103366643826858) (lf 1585320401323098144) (lf 3424633)) (node (lf 123708011454621) (lf 1646665) (lf 1657386792527921232) (lf 133051511095326))) (node (node (node (lf 11208302727) (lf 136355683172466) (lf 11208302727) (lf 11208302727)) (lf 1360112928808026126) (lf 132506252353737) (lf 8389566557)) (node (lf 7674566190327676371080) (lf 7852236853) (lf 136904298930377) (lf 3227973)) (node (lf 8043618171440365453450) (lf 139100906021045) (lf 57731273252903) (lf 105562780467216)) (node (lf 56628003266567) (lf 12175328519691929477130) (lf 64329148424243) (lf 138550679928886))) (node (node (lf 5033287691) (lf 35737416605713) (lf 133605361377491) (lf 3187075)) (node (lf 14161436819) (lf 12416639155) (lf 990912328639266970) (lf 3359063)) (node (lf 1288047087694594070) (lf 1441187618913386528) (lf 132506789404841) (lf 1572928)) (node (lf 3288670247) (lf 6241787981) (lf 68727597867123) (lf 126456722931776))) (node (node (lf 43432789811215) (lf 132503030833297) (lf 16443416787) (lf 3490079)) (node (lf 963857191810515078) (lf 136902151184553) (lf 139103053766861) (lf 3457383)) (node (lf 53328528793629) (lf 1630279) (lf 129758144315562) (lf 119857237147676)) (node (lf 1400875) (lf 1504246261309030414) (lf 2040039) (lf 123159664394326)))) (node (node (node (node (lf 1204359) (lf 128658296356966) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 123709085573325) (lf 1024115)) (node (lf 113810124955783) (lf 102816619585683) (lf 972895731106496662) (lf 3506487)) (node (lf 102814874558603) (lf 102816283967642) (lf 123709890896033) (lf 3539321)) (node (lf 1008911880453079196) (lf 7047159881) (lf 132507057856721) (lf 131953073193006))) (node (node (lf 13355835527) (lf 792729753094504590) (lf 8855446076609906966728) (lf 68727329366077)) (node (lf 7674638256168252833928) (lf 12685090997) (lf 1794139) (lf 3293511)) (node (lf 103914654638235) (lf 139101174472885) (lf 1612345298024710182) (lf 123154966773776)) (node (lf 96218610196615) (lf 120410282221707) (lf 16443662563) (lf 119859250413626))) (node (node (lf 13624254603) (lf 62126769446929) (lf 1089988771796639890) (lf 3326211)) (node (lf 1237015) (lf 35737953558581) (lf 53332555816989) (lf 3539287)) (node (lf 88521357615255) (lf 106115557105825) (lf 136904835670185) (lf 1835104)) (node (lf 7046897705) (lf 14027432139) (lf 139104933028083) (lf 136352327729216))) (node (node (lf 43432789794823) (lf 132504104607889) (lf 14564368533) (lf 3260709)) (node (lf 1269787) (lf 1116998273120764072) (lf 123709890928797) (lf 3342697)) (node (lf 35736342732817) (lf 12027736550504451858438) (lf 13429788191944845393964) (lf 136349911810076)) (node (lf 102815948431499) (lf 114363102478534) (lf 1990871) (lf 133055269191766)))) (node (node (node (node (lf 1543626759) (lf 138553901154406) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 132505178595529) (lf 942187)) (node (lf 7600770206283894702214) (lf 1089971177462849682) (lf 66526963769431) (lf 3375425)) (node (lf 120407194820755) (lf 35738221912093) (lf 123709555343520) (lf 3416479)) (node (lf 1417385) (lf 13490512009) (lf 132506990739664) (lf 117659958689846))) (node (node (lf 7305658333200028598407) (lf 96218677297294) (lf 1728595) (lf 139104127525053)) (node (lf 3422773267) (lf 16443220149) (lf 121510733439179) (lf 3359055)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 15503777959) (lf 133050571571216)) (node (lf 100617059360903) (lf 129207314768011) (lf 134706483716275) (lf 131953878499386))) (node (node (lf 11476885643) (lf 106114751783081) (lf 6241820755) (lf 3514795)) (node (lf 30238650327047) (lf 66524279136297) (lf 68725987057693) (lf 3440993)) (node (lf 720663361889681550) (lf 106115489988768) (lf 1925227) (lf 1982578)) (node (lf 15637749927) (lf 14832771277) (lf 139104933028021) (lf 123159127523406))) (node (node (lf 96216999387275) (lf 8855301943827497320592) (lf 9003002018649834406036) (lf 3326247)) (node (lf 50029859676187) (lf 4094124059) (lf 139103053717661) (lf 3457393)) (node (lf 88521357631633) (lf 118210990497927) (lf 139104127639757) (lf 105563719991326)) (node (lf 129204361715851) (lf 113813011087502) (lf 1761463) (lf 126458467762266)))) (node (node (node (node (lf 4764917767) (lf 138554169589866) (lf 4764917767) (lf 4764917767)) (lf 26941189316623) (lf 132505178595473) (lf 876603)) (node (lf 114909770817679) (lf 7852171315) (lf 123709622509781) (lf 3522881)) (node (lf 120409073868947) (lf 106115557187757) (lf 15705358563) (lf 86871082516496)) (node (lf 1368103) (lf 14564270217) (lf 1990771) (lf 128655075131446))) (node (node (lf 92368641532038) (lf 62125695688745) (lf 120410953392339) (lf 139104060407996)) (node (lf 12013723795) (lf 1396146674501828630) (lf 120960977617098) (lf 3539279)) (node (lf 1302559) (lf 1581121) (lf 13282160193960348811304) (lf 1294366)) (node (lf 1035927981531660455) (lf 1679437) (lf 16309182643) (lf 113262583201856))) (node (node (lf 918828891648401546) (lf 132504104607919) (lf 5973385237) (lf 3359007)) (node (lf 118208171532435) (lf 136901614297269) (lf 139103322218715) (lf 3539297)) (node (lf 87421510402190) (lf 1679561) (lf 130307900137643) (lf 100066027552796)) (node (lf 12416524425) (lf 15906480269) (lf 1117027414004367540) (lf 133054732320846))) (node (node (lf 113809185431687) (lf 32439284441139) (lf 1540279456911376406) (lf 3506479)) (node (lf 50031738740763) (lf 103916399648939) (lf 9298167940976408625308) (lf 3309941)) (node (lf 123705863954577) (lf 127007486173319) (lf 1080994218401956012) (lf 123155906297886)) (node (lf 1053937981860438154) (lf 62127843434569) (lf 1693419988130267224) (lf 136354072559706))))) (node (node (node (node (node (lf 155655) (lf 133055940280416) (lf 155655) (lf 155655)) (lf 3288702989) (lf 62128917192777) (lf 16712114361)) (node (lf 113810124955787) (lf 102816619602099) (lf 118211661586583) (lf 3359031)) (node (lf 120407194837147) (lf 103366643826842) (lf 1585320401323032608) (lf 3449251)) (node (lf 123708011454609) (lf 7047028807) (lf 1657386792527921200) (lf 136350046027806))) (node (node (node (lf 13355786375) (lf 138554706460786) (lf 13355786375) (lf 13355786375)) (lf 97318524510375) (lf 123709085524113) (lf 8389566525)) (node (lf 7674638247921714299016) (lf 12416622771) (lf 1117015867454570708) (lf 3293509)) (node (lf 1286173) (lf 103916399599773) (lf 1612345848116297798) (lf 113259361976336)) (node (lf 56628540137479) (lf 120410416455883) (lf 7718330419) (lf 105565599039546))) (node (node (lf 2885902347) (lf 62126769446957) (lf 120410953375891) (lf 3227907)) (node (lf 7748434236364146507923) (lf 12282388631) (lf 120410617757850) (lf 3424599)) (node (lf 1288047087694594062) (lf 1441187618644951072) (lf 136905372803273) (lf 1687630)) (node (lf 3825541159) (lf 7315529805) (lf 66528306159701) (lf 128655746220096))) (node (node (lf 43433863553039) (lf 106114751733905) (lf 14295916693) (lf 3522847)) (node (lf 963870386419851410) (lf 1116998273120780468) (lf 121510733389981) (lf 3506535)) (node (lf 35736342749201) (lf 47834058006599) (lf 1062978719843958954) (lf 123155772080156)) (node (lf 58827831894059) (lf 1504245711217672206) (lf 2040023) (lf 126458199326806)))) (node (node (node (node (lf 1204363) (lf 131956831289446) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 132505178595533) (lf 1024107)) (node (lf 113811198697607) (lf 133603213631667) (lf 1777753) (lf 3522871)) (node (lf 120407060603019) (lf 1548349) (lf 123709823844560) (lf 3187075)) (node (lf 1008911880453062800) (lf 14027399367) (lf 132507057856689) (lf 102266795671606))) (node (node (lf 11208417415) (lf 96768768688294) (lf 8265082710607389065360) (lf 139104664527069)) (node (lf 1812127763) (lf 12416622741) (lf 6241869907) (lf 3342663)) (node (lf 121506840682651) (lf 106115557073053) (lf 128108608413863) (lf 126453501706256)) (node (lf 127005338443943) (lf 129207314800843) (lf 16443662547) (lf 123157785346106))) (node (node (lf 10403045515) (lf 106114751783085) (lf 1089990970819895442) (lf 3350935)) (node (lf 30238650327059) (lf 66524279136309) (lf 68725718605853) (lf 3244381)) (node (lf 88521357615247) (lf 106115288670369) (lf 1117024664621465800) (lf 1884262)) (node (lf 11879653543) (lf 14832738507) (lf 139104664576213) (lf 138551351017536))) (node (node (lf 43433863536647) (lf 7084346957107568115856) (lf 16443482325) (lf 3309861)) (node (lf 17044376608787) (lf 1531963) (lf 139103322218701) (lf 3244397)) (node (lf 53328528777233) (lf 118211393167559) (lf 139104396091627) (lf 138548935098396)) (node (lf 129205167038635) (lf 936862535504150670) (lf 1990839) (lf 136353804124246)))) (node (node (node (node (lf 2617368583) (lf 131957099724906) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 114912858284177) (lf 942171)) (node (lf 7600842263877932630150) (lf 1089973376486105234) (lf 66526426882121) (lf 3440961)) (node (lf 102815008776331) (lf 68723839311901) (lf 1859683) (lf 3383707)) (node (lf 1482921) (lf 14564335817) (lf 132506990739632) (lf 119858981978166))) (node (node (lf 92918464454791) (lf 1450033) (lf 47834460741651) (lf 139104597410012)) (node (lf 5570453523) (lf 9002857885867424759956) (lf 121510733439131) (lf 3440975)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 1044962122311188646) (lf 136349106503696)) (node (lf 127005875364007) (lf 981897982156300426) (lf 134706483585203) (lf 133053390143546))) (node (node (lf 13624369291) (lf 97318524493969) (lf 7852433491) (lf 3547567)) (node (lf 47830836371463) (lf 66524816023605) (lf 105181121517887267174711324) (lf 3473761)) (node (lf 87971601793174) (lf 106115221553312) (lf 7315742795) (lf 2031736)) (node (lf 12416589993) (lf 15906513101) (lf 139104664330421) (lf 126457662455886))) (node (node (lf 113809185431691) (lf 8855301943827497287824) (lf 1761367) (lf 3359023)) (node (lf 50031738724379) (lf 3959840811) (lf 139103053652125) (lf 3482023)) (node (lf 106113677910173) (lf 127007083520135) (lf 139104127639725) (lf 113260301500446)) (node (lf 129205167022219) (lf 1712209) (lf 1117025763931635894) (lf 128657491050586)))) (node (node (node (node (lf 4765048839) (lf 133057014022256) (lf 4765048839) (lf 4765048839)) (lf 1360113478899417126) (lf 132506252353741) (lf 745531)) (node (lf 97317584773257) (lf 4094107701) (lf 123709622509769) (lf 3547567)) (node (lf 120409073868939) (lf 106115557187741) (lf 16242229475) (lf 95667175669776)) (node (lf 30239724216359) (lf 15638012041) (lf 7852679267) (lf 131953610063926))) (node (node (lf 109962438189190) (lf 35737416622097) (lf 133605092925651) (lf 1139544861982818492)) (node (lf 14161207443) (lf 1396146674501730326) (lf 990912328639266970) (lf 3211601)) (node (lf 18144022454295) (lf 35737953509409) (lf 13282196222757367775272) (lf 1425454)) (node (lf 1035923583082487942) (lf 5436448843) (lf 133605898215603) (lf 117660629778496))) (node (node (lf 918828892453707914) (lf 132503030849681) (lf 7852499029) (lf 3408159)) (node (lf 100615985488007) (lf 106115288719529) (lf 123709890977949) (lf 3342691)) (node (lf 1318945) (lf 1745097) (lf 129207851638955) (lf 102265050841116)) (node (lf 15637881001) (lf 1695823) (lf 1135041812513849524) (lf 136353267253326))) (node (node (lf 96217938927759) (lf 63225610018867) (lf 1540278906820018198) (lf 3522863)) (node (lf 85232590957988797898440714) (lf 103916399648923) (lf 1843297) (lf 3342709)) (node (lf 123708011454623) (lf 1035945575865450695) (lf 1135037413930401964) (lf 126454441230366)) (node (lf 1053944578930204810) (lf 62128917192783) (lf 1693419988130267192) (lf 138553095848026))))) (node (node (node (node (node (lf 141838208024582) (lf 136354475212896) (lf 141838208024582) (lf 141838208024582)) (lf 7315267629) (lf 62128917192721) (lf 16712016057)) (node (lf 113811198697611) (lf 102816485367955) (lf 14430134423) (lf 3424567)) (node (lf 102814874558611) (lf 103366643761306) (lf 1585320401054597152) (lf 3473785)) (node (lf 864779649745649808) (lf 5973352521) (lf 1657386792527724592) (lf 138549069316126))) (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (lf 97318524510351) (lf 132505178546321) (lf 8389501021)) (node (lf 7674638256168252850316) (lf 12685058227) (lf 1117012018962530504) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 139100906021037) (lf 1612345848116297766) (lf 117657408552976)) (node (lf 10847144907794660253702) (lf 129206509478091) (lf 7718199347) (lf 113262180548666))) (node (node (lf 5033385995) (lf 35737416572945) (lf 133605361344659) (lf 3285391)) (node (lf 116558702747794) (lf 828762948696850582) (lf 1810525) (lf 3473751)) (node (lf 1288047087694561294) (lf 106115557171377) (lf 136905372803241) (lf 1753174)) (node (lf 3825606697) (lf 5436448781) (lf 66528306159669) (lf 131954281152576))) (node (node (lf 25840603750411) (lf 132504104607913) (lf 14832836821) (lf 3178789)) (node (lf 963870385950048390) (lf 1116994424628740264) (lf 139103053766813) (lf 3539303)) (node (lf 53328528793617) (lf 56630687948871) (lf 129207784521898) (lf 126454307012636)) (node (lf 102816082665643) (lf 114912858300559) (lf 2039991) (lf 128657222615126)))) (node (node (node (node (lf 9799024774) (lf 133056342933606) (lf 9799024774) (lf 9799024774)) (lf 12685025453) (lf 114912858316945) (lf 1024091)) (node (lf 113811198828687) (lf 133603213598867) (lf 66526426882133) (lf 3277117)) (node (lf 120409073885339) (lf 35738222026781) (lf 123709823844512) (lf 3219847)) (node (lf 434217) (lf 14564270279) (lf 132507057660081) (lf 105565330604086))) (node (node (lf 13355901063) (lf 96768768688270) (lf 8855378520966094717072) (lf 139104664527037)) (node (lf 3422740499) (lf 16443187381) (lf 6241869899) (lf 3162443)) (node (lf 121508719763613) (lf 139101174472877) (lf 15504007367) (lf 128652524994576)) (node (lf 100616656707719) (lf 120410416439435) (lf 16443662515) (lf 126456320278586))) (node (node (lf 11476787339) (lf 97318524526737) (lf 1089990970954113170) (lf 3449251)) (node (lf 47830836371475) (lf 35737953558569) (lf 53332555767837) (lf 3318163)) (node (lf 88521357582479) (lf 106115490054320) (lf 1117020816129196200) (lf 1917034)) (node (lf 12416524455) (lf 15906480331) (lf 139104664576181) (lf 117661569302606))) (node (node (lf 43433863667727) (lf 8855301943827497320616) (lf 14832803989) (lf 3326245)) (node (lf 17044376608779) (lf 4094124083) (lf 123709890863261) (lf 3375473)) (node (lf 53330676293661) (lf 127007486189767) (lf 132507057873101) (lf 100066161770526)) (node (lf 102816082649227) (lf 114363102478478) (lf 1892567) (lf 138552827412566)))) (node (node (node (node (lf 4764852231) (lf 133056611369066) (lf 4764852231) (lf 4764852231)) (lf 8707709976289488486540) (lf 132506252353743) (lf 942139)) (node (lf 88520417992841) (lf 3825639475) (lf 66526963769429) (lf 3473729)) (node (lf 120407194820747) (lf 95509714816837451367415836) (lf 194621209395299) (lf 1179664)) (node (lf 1482925) (lf 15638077641) (lf 132506990543024) (lf 123157516910646))) (node (node (lf 110510650499207) (lf 35737416622125) (lf 63228026216531) (lf 139104597409980)) (node (lf 10403094675) (lf 1499191) (lf 121510733373595) (lf 3457359)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 1908841) (lf 138548129792016)) (node (lf 127005338427527) (lf 1053955576194228362) (lf 16309313747) (lf 136351925076026))) (node (node (lf 13624500363) (lf 132503030849705) (lf 6241853525) (lf 3244315)) (node (lf 47832447049751) (lf 66524816023593) (lf 123709890978005) (lf 3490145)) (node (lf 87971601793166) (lf 696397) (lf 130307900334283) (lf 2064508)) (node (lf 11879653513) (lf 14027432077) (lf 1135043461982863572) (lf 128656685744206))) (node (node (lf 87420906365063) (lf 8855301943827363070096) (lf 1540279456911474758) (lf 3440943)) (node (lf 32437673615379) (lf 3959840795) (lf 8265136760400524181660) (lf 3506545)) (node (lf 123705863954589) (lf 127008023109831) (lf 139104396091597) (lf 117658348077086)) (node (lf 837765199746654346) (lf 62127843434573) (lf 2039929) (lf 131956025983066)))) (node (node (node (node (lf 9597689991) (lf 136355548954736) (lf 9597689991) (lf 9597689991)) (lf 1360113478899417102) (lf 123709085556881) (lf 13946297028757492023354)) (node (lf 114910844690577) (lf 3825639445) (lf 136904298930391) (lf 3178821)) (node (lf 6862900449933387776138) (lf 139101174472891) (lf 16242262243) (lf 100065222246416)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 7852679251) (lf 133053121708086))) (node (node (lf 1812062219) (lf 62126769446959) (lf 133605361361107) (lf 1139544861982818492)) (node (lf 12013756563) (lf 1396146124410372118) (lf 120960977617050) (lf 3162451)) (node (lf 18144022454287) (lf 1441187618913452080) (lf 136905372803303) (lf 1490998)) (node (lf 1035927981128999046) (lf 6241755211) (lf 1099011914909499570) (lf 119859653066816))) (node (node (lf 1171471) (lf 106114751766673) (lf 14564368595) (lf 3440927)) (node (lf 118208171532423) (lf 136902151184567) (lf 139103053766869) (lf 3359079)) (node (lf 18144022470673) (lf 1745101) (lf 129758144512202) (lf 105563585773596)) (node (lf 15637749897) (lf 1504246261309063238) (lf 1135043461982617780) (lf 138552290541646))) (node (node (lf 113810124972175) (lf 32439284424723) (lf 14564384979) (lf 3162419)) (node (lf 87421711769747) (lf 103916399583387) (lf 1585320401323098192) (lf 3252619)) (node (lf 106113677893777) (lf 963883583378350214) (lf 1135039063399170220) (lf 128653464518686)) (node (lf 1417261) (lf 53331750412305) (lf 1693419988130136120) (lf 126458870415456))))) (node (node (node (node (node (lf 1138823) (lf 138553498501216) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 101553901283135817486237712) (lf 1121530463204868280)) (node (lf 96217938911367) (lf 133603213615283) (lf 14430036119) (lf 3473719)) (node (lf 120407060603027) (lf 846779546229620890) (lf 123709890961569) (lf 3506553)) (node (lf 1008894837821505680) (lf 7047094345) (lf 1657386792259289136) (lf 105564793733166))) (node (node (lf 11208351879) (lf 96218744414351) (lf 132506252353681) (lf 8389369917)) (node (lf 7674638256168252850312) (lf 16443154611) (lf 1117015867454570696) (lf 3162439)) (node (lf 85837127663781805736280076) (lf 139100906021021) (lf 1612345848116068390) (lf 119856431841296)) (node (lf 100617059377319) (lf 129207314784459) (lf 63228563054643) (lf 117660227125306))) (node (node (lf 9597722763) (lf 62126769446953) (lf 981902380739747986) (lf 3293443)) (node (lf 116560313360530) (lf 1515577) (lf 68725987057755) (lf 3490135)) (node (lf 1288046537603203086) (lf 106115557171361) (lf 132506789159081) (lf 1785946)) (node (lf 7046832169) (lf 7315628109) (lf 13724936101522781667380) (lf 133053792796736))) (node (node (lf 25840603750407) (lf 132503030800529) (lf 16443449557) (lf 3195173)) (node (lf 963870386419851398) (lf 1116998273120780456) (lf 139103322218709) (lf 3211625)) (node (lf 53330676293663) (lf 12027736546106405347334) (lf 1941613) (lf 131951865233436)) (node (lf 129204361732267) (lf 113813078204559) (lf 1990887) (lf 131955757547606)))) (node (node (node (node (lf 1105927) (lf 136354877866086) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 123709085573321) (lf 1024059)) (node (lf 6420178585566483398790) (lf 837769598330101906) (lf 53332287348809) (lf 3350935)) (node (lf 102815008776339) (lf 35738221977629) (lf 123709823778976) (lf 3342715)) (node (lf 160532187676712) (lf 15638012103) (lf 132506789224625) (lf 113261912113206))) (node (node (lf 13356032135) (lf 96768768655502) (lf 8855446076609772716176) (lf 139104664395965)) (node (lf 5570224147) (lf 12685058197) (lf 6107586587) (lf 3342667)) (node (lf 121508719730829) (lf 139101174472861) (lf 15504007335) (lf 131951059927056)) (node (lf 127004935774343) (lf 129206509461643) (lf 134706483716307) (lf 128655343566906))) (node (node (lf 13624270987) (lf 132503030849709) (lf 5973385299) (lf 3482023)) (node (lf 47832446984211) (lf 66524816023607) (lf 53332555702301) (lf 3375457)) (node (lf 87421577519247) (lf 106115490054304) (lf 1117024664621220008) (lf 1966192)) (node (lf 11342766217) (lf 13758980237) (lf 139104933028053) (lf 119860592590926))) (node (node (lf 87420906365067) (lf 8855234388183685070992) (lf 16443416725) (lf 3309863)) (node (lf 32437673631771) (lf 4094124075) (lf 139103322218653) (lf 3441009)) (node (lf 53330676293649) (lf 113812943986823) (lf 132507057873069) (lf 102265185058846)) (node (lf 129205167055019) (lf 114363102445710) (lf 1892535) (lf 123159932829786)))) (node (node (node (node (lf 2617434119) (lf 136355146301546) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 123709085573265) (lf 876635)) (node (lf 97317584773263) (lf 4094074931) (lf 66526963769417) (lf 3506497)) (node (lf 120409073901723) (lf 106115557187765) (lf 133606435250403) (lf 85771570872336)) (node (lf 12081004712) (lf 15638143177) (lf 132506722107568) (lf 126456051843126))) (node (node (lf 110512261177481) (lf 62125695688749) (lf 12470512453668838203410) (lf 139104597278908)) (node (lf 10403111059) (lf 1396146674501828646) (lf 120410684874907) (lf 3490127)) (node (lf 8117414157133615890572) (lf 9298023808193998979228) (lf 66528037642343) (lf 1277980)) (node (lf 819750800968704134) (lf 1053962173263995018) (lf 16309313715) (lf 138550948364346))) (node (node (lf 95118293082253) (lf 106114751783057) (lf 7852466261) (lf 3391773)) (node (lf 100615985488019) (lf 106115288719541) (lf 123709890977997) (lf 3514795)) (node (lf 87971601760398) (lf 178126521466952) (lf 130307900334251) (lf 86871887822876)) (node (lf 15637815465) (lf 15906611405) (lf 1135043461982863540) (lf 131955220676686))) (node (node (lf 96216999387271) (lf 1466419) (lf 1540279456911474710) (lf 3457327)) (node (lf 32437673615371) (lf 3959775259) (lf 9298154428528259072156) (lf 3539313)) (node (lf 106113677910161) (lf 118211393151111) (lf 139104396091565) (lf 119857371365406)) (node (lf 1053944579064430763) (lf 53331750412361) (lf 66527500640313) (lf 133055537627226)))) (node (node (node (node (lf 10134560903) (lf 138554572243056) (lf 10134560903) (lf 10134560903)) (lf 1360113478899384334) (lf 132505178579089) (lf 2072701)) (node (lf 6493974569610265067656) (lf 7852204085) (lf 136904298930389) (lf 3195205)) (node (lf 8043492070650799079562) (lf 103916399665309) (lf 1892455) (lf 102264245534736)) (node (lf 56628540203047) (lf 1663051) (lf 7852679219) (lf 136351656640566))) (node (node (lf 2885804043) (lf 62125695688721) (lf 120410819158163) (lf 3162371)) (node (lf 14161240211) (lf 101717107957927) (lf 120960977551514) (lf 3342675)) (node (lf 17044242358287) (lf 1441187618913452064) (lf 132506789404873) (lf 1523770)) (node (lf 1035927981531652230) (lf 7315497035) (lf 2007157) (lf 123158187999296))) (node (node (lf 25840603766799) (lf 132504104607917) (lf 14832804051) (lf 3473695)) (node (lf 118209782210711) (lf 136902151184565) (lf 121510733455517) (lf 3424615)) (node (lf 35736342749213) (lf 14228750536) (lf 129758144512170) (lf 113260167282716)) (node (lf 8560118009301034123400) (lf 1504246261309063182) (lf 2040051) (lf 119861129461846))) (node (node (lf 113811198713999) (lf 63225610002451) (lf 119311441748119) (lf 3277107)) (node (lf 87421711769739) (lf 102816351084699) (lf 12986944727638820388896) (lf 3375481)) (node (lf 123705863938193) (lf 1035945575462789254) (lf 1974385) (lf 131951999451166)) (node (lf 4094009387) (lf 62127843434513) (lf 1693419987324829752) (lf 128657893703776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e1e11f82490f0d 0x1e1c38d823d0e41 0x1e1e1fd83dc8e37 0xfb2413c39306bd) (w 0x161a414c3f10716 0x17c10e482b8e36 0x20be38986dc905b 0x1c4c32c48318d22)) (q (w 0x504419c6910cb3 0x20de3818674906b 0x14dc40248398dbe 0x1c4c348483b8ffa) (w 0x20fe07c8140907b 0xfb2420c0b70605 0x193c3824843881a 0x1a62382c6e10bf6))) (q (q (w 0x194434b46998ca6 0x1c02422c6610686 0x212634988478e06 0x21361a1884b8bf6) (w 0x1b42427c7130ce5 0x1c0638088518e06 0x32429c5370bf1 0x1b3a42ac0b9004a)) (q (w 0x21660a288578cb2 0x216e3fc861b0f69 0x1b8242ec82f0dfd 0x20f4339485f8c9e) (w 0x20f61d584b88ce7 0x153a382c7050a49 0xf244134861872a 0x1bb2432c3ef10c7)))) (q (q (q (w 0x104c1af48678e26 0x194c3314869881a 0x1a8437e86ea8cc7 0x8c22b4c3570ad2) (w 0x67c10d46eb83de 0x21b642786ec90d7 0x1d9a437c23d0685 0x197a438c7f50992)) (q (w 0x6f2439c6770de6 0x21d611682310396 0x1fba43bc61b0fe9 0x186c3f848798c36) (w 0x185c30c87a890f7 0x219643283f090fb 0x1ca2415c5371055 0x1d1243fc16702c6))) (q (q (w 0x22060ad85050922 0xd0c28285f70b0d 0x220e34886cf0dda 0xfba442c28d0019) (w 0x5e40ab4887882e 0x19f6385867c9113 0xada445c0df02b1 0x219c36e488d859e)) (q (w 0x8b402785608dbb 0x22464398142911f 0x18d2449c2a3051d 0x63a44ac2090416) (w 0x1f2a44bc6450cd2 0x22663de87bf09b2 0x4ca44dc56b0b21 0x11744314133865e))))) (q (q (q (q (w 0x12fc25e850d0a1e 0x227e2b5855c913b 0x22861a088330289 0x1442451c1ed0019) (w 0xc9c18148a5882a 0x22a60468154914f 0x1a5c455c6d70da9 0x1ad637986b4915b)) (q (w 0x1442379c26506a5 0x1b5c35b48af8842 0x65a458c6790d6f 0x83413288b38652) (w 0x22de3268684916b 0x3245cc8570a05 0x1eda45dc1050212 0x1a9245ec7a90c1a))) (q (q (w 0x103c1af48bf8c96 0x144427584e71183 0xdd41f448c38a1a 0x230626b88c0918b) (w 0x231e27584e706bd 0x232627083a3097d 0x2272465c4450019 0x193c33b48cd89b2)) (q (w 0x233e34a821f0cef 0x1a0a468c40906bd 0x21242fe46838e26 0x2356341869091a7) (w 0xaec46bc6510d11 0x218c25c48d98cc2 0x1b0a46dc4d90a1e 0x237e32e88dd8e06)))) (q (q (q (w 0x1c4c36048e188f2 0x238e45b865c8d83 0x23962c386530ded 0x235e33088d70579) (w 0xd42329c6530cf5 0x13841af48e78496 0x1e44248879e91d3 0x1b0436747918f2a)) (q (w 0x1946328866091d7 0x1e543df82cf1009 0x23b612881968cc3 0x92c0cb48ef862e) (w 0x23ce046822c91e3 0x19a414086450cfd 0x19a634e83568c8b 0x192e0c7864b0cd9))) (q (q (w 0xa761ab829d0d4a 0x552336c0bb0979 0x46c182467f8102 0x23c612888f08d3b) (w 0xc641a682070601 0x199e333818e91eb 0xd0247bc31d0605 0x45c0ac48f9915a)) (q (w 0x44c087800c91f7 0x23fe0f7822a91fb 0x2406089808102b1 0x562481c1ef0ac1) (w 0x9641a64905811a 0x24261458750920f 0x157a485c2890019 0x233c1a0490d8a2e)))))) (q (q (q (q (q (w 0x24460888152921f 0x1ac2489c1110019 0x245636787138e26 0x1084463491787c2) (w 0x246e36f85269233 0x246a48ec6b50cbd 0x217c362464d8c9a 0x1a1641b86849237)) (q (w 0x20de196825f06a1 0xfbc1f4804f011d 0x1ebc30d87f2923f 0xeb425c487d90fa) (w 0x248e0d982309243 0x24963d6830d0ec9 0x512493c5370a4d 0x21cc0a24929908a))) (q (q (w 0xe542a6492b843e 0x1d92496c5950b26 0x24be3d6877b01de 0x24c618b82830601) (w 0x24ce1c983970b2d 0x147249ac64f0de1 0x1fba49bc0530ac2 0x132e3b188070996)) (q (w 0x24e61ad835d085d 0xb8e173819305c5 0xb9e0c8819505c9 0xc0418280bd0521) (w 0x24f61e483b69277 0x15ea49fc5931001 0x25062cb859307a6 0x12f426183cb0769)))) (q (q (q (w 0x251614483029287 0x324a3c1cd0371 0x67c3f849498112 0xddc1f8494b8f26) (w 0x253e06c800c929b 0xfcc1f7495181ba 0xa8c154830292a7 0x255e103819692ab)) (q (w 0x7e24acc6850441 0x256e18183090412 0x14332870b0c7d 0x23439d495d831e) (w 0x874339834092bf 0x190431f800492c3 0x19061c5837e8c7f 0x258e06d80d70019))) (q (q (w 0x5624b2c02d07dd 0xfb2336c1110cda 0x7ea320c3f10c82 0x7ee118822f040e) (w 0xcfa4b3c45f09f1 0xb3c3a949698616 0x25b608b84bc92d7 0xd7a4b7c2a50521)) (q (w 0x178c3ed49718822 0x67c29449738f9a 0x25de044815692eb 0x15924bcc64f0d0d) (w 0xfc24bdc05100a6 0xe54215497d8756 0x15924bfc5930b2a 0xd0a4c0c04d009e))))) (q (q (q (q (w 0x14dc2ff4983859e 0x261e2b5855e930b 0x1a52358c8670d61 0xc840cb464f8c9e) (w 0x193e32786f090cf 0xc2c31b46f18686 0x15ac31949898b7e 0x263616787709317)) (q (w 0x15724c7c5f10e89 0x21c00649918c62 0x14402681549327 0x177c28d499583ea) (w 0x17bc28d49978bc2 0x137447449998bd6 0x130a4cdc4b911d3 0x344cec1190886))) (q (q (w 0x268605d8152933f 0xae24d1c4670bb1 0x65a4d2c33f11aa 0x12f24d3c321064a) (w 0xac431949a98232 0x83411649ab8c72 0x72c11649ad8412 0x72c01581bc935f)) (q (w 0x17624d8c22d0462 0x14411849b3854e 0x1b864bc86e0936b 0x18e431982b10bb1) (w 0x26de2df863492f3 0xd324dcc4610891 0x10441f749bb85b6 0x26fe1538290937b)))) (q (q (q (w 0x16424e0c58d0af1 0x21b410e49c38a7e 0x271608b830890db 0x1af24e3c46b0c71) (w 0x15dc0cb46bd8e16 0x1ab638586ac9393 0x1f724e5c17b02a5 0x135446049cd8b82)) (q (w 0x142a4e7c5111183 0x25a418149d1882a 0x274e1cc80a892d3 0x1cba4eac31d0c6d) (w 0x85c11e87890476 0x275e36086ec8f13 0x130a4ecc4b702b1 0x64419b49db8882))) (q (q (w 0x1b7e38186de93bb 0xd7a1bac37507e1 0x11941af470389ae 0x27860ca827493bf) (w 0x16442ca81d70a99 0x2796233835e93c7 0x279e233839906bd 0x27a624c849b06bd)) (q (w 0x143a4f5c20d0669 0x12841af49ed82ea 0x1c0e26a870293df 0x9c6139819104e1) (w 0x9ce31b82130af1 0x103c46849f18c66 0x21b6436858491a3 0xfa24f9c08d07e1))))))) (q (q (q (q (q (q (w 0x239433d49f5882a 0xd4c15483508cf7 0x64c0ca826f11cb 0xa3c152834e93ef) (w 0x9f44ae48939126 0xac42ee427984f2 0xb924fdc62f13f3 0x27f61a8834f03a6)) (q (w 0x552210c42106bd 0xf4428649ff80de 0xd641ae84a50a22 0x280e211835e9403) (w 0xc12502c28b0611 0xe4c2864a078632 0x119c3194a098a1e 0x28360cf874a9417))) (q (q (w 0x283e037817902a9 0x39201bc03706bd 0xe341be4a118176 0x23e647c850086fb) (w 0x1bd2509c4050a09 0x7340cb4a158dae 0x13841d384be942f 0x12c013800c9433)) (q (w 0x28761d583e89437 0xd0a50fc4d90c6d 0x19140c74a2191aa 0x11da322c2990b3e) (w 0x28960a08a2391be 0x14022eec4670bb9 0x472513c14110ae 0x23c2514c0bd05f6)))) (q (q (q (w 0x10742874a2b85ae 0x17b428d4a2d8306 0x14c1da4a2f8bd2 0x512518c4bd0972) (w 0x1762519c2b911c6 0xcfa51ac2a70b66 0x5fc21648d391a6 0xd741ad850b0a1a)) (q (w 0x28e61eb857a946f 0xc2251dc1170605 0x28f608b84c30ab6 0x141251fc53d0b2d) (w 0x290e23c8a4191d6 0x10824f7c49f13dd 0x84451c44218836 0xc0251cc5970b22))) (q (q (w 0x1412522c2a70562 0x3bc0a04a4790ae 0xd7c21c83b29493 0x1c540ae87369497) (w 0x29400e803a949b 0x26bc118403b8152 0x14c02583ec935f 0x29462b8855c949f)) (q (w 0x285436a4a53874a 0x285608181548dab 0x2956282891507b9 0x65a52bc8e30571) (w 0x21442804a5985c2 0x291c0a046c38d86 0x291e1fd858090a3 0x354470c8e10281))))) (q (q (q (q (w 0x29761fb850494b7 0x7d252fc32f069d 0x1a941ab4a618416 0x15f410585648d4b) (w 0x1b1e36b86c694c7 0xfa2345c69b0d15 0x13f234dc3ed0052 0xd4a36bc5810daa)) (q (w 0x105434d4a6583b6 0x29a601980a294cf 0xfec3c386b10b01 0xfa434d837e94d7) (w 0x29be1fd858494db 0x171a4ebc9d708e9 0x3540a0429f853e 0xf5c1e9850a94e3))) (q (q (w 0x148e29b852294e7 0x29d636888dd08ed 0x12e2350c6a106ad 0xe8253bc3a709ae) (w 0x23ac27e4a798082 0x1a8c1ab4a7b88f2 0xd5c45f86708d47 0x15a610285688ce3)) (q (w 0x278a45fc7010bf1 0x24542814a7d8836 0x46c2614a7f87be 0x2a0e06a82b89503) (w 0xeca542c4dd0c65 0x2a1e2af855d00aa 0x17fc544c849067d 0x2a3627386329517)))) (q (q (q (w 0x9840cb4a8f8b96 0x11942884a9184ce 0x135441e4a938a1e 0x2a5e18d8302952b) (w 0x14d42c94a998202 0x2a7605c81529537 0x1e1a54fc8c70c65 0x8240fa4aa186ca)) (q (w 0x2e40064aa385f2 0x14f629e8590954b 0x28da4fdc46b13f5 0x191c0024a3789d2) (w 0x192632480048c8f 0x63a002c6430009 0x19ac0c746438cca 0xd5e34f8356831f))) (q (q (w 0x195a30ec70f0c39 0x1c2c35346578e22 0x199e38686668ccb 0x121abc70d06ad) (w 0x1bf435040058dfa 0x1a7e36686a88cd7 0x1a8a323c6cd0c8d 0x1a3c32446a18d9a)) (q (w 0x1a3e2308a348c93 0x24da351c3d31381 0x123435046a780a2 0xbc00646a98926) (w 0x1bf6186833e8d9b 0x392385c3d70b29 0x1440fc470d804a 0x2c05f895a8e1f)))))) (q (q (q (q (q (w 0xd0432785848e23 0x27061328196926f 0x29b2340c6470d01 0x1aa40c74a358746) (w 0x2a9e2ba89e28d53 0xf8c554c91d0285 0xfa402783b69557 0x8442bd4aad87de)) (q (w 0x2a32557c5910b2e 0x404181427384e6 0x2ac6089800c951b 0x143a36dc6490db5) (w 0x2ace276841d02fe 0x17fa55ac04d03f1 0x14d4424c3431092 0x2ade2ca85910466))) (q (q (w 0x482554caa907bd 0xffc55441218012 0xc7431c4ab980c2 0x296616f8a589577) (w 0x13c003837f07dd 0xf7255eca6d076e 0x65a55fc5810d62 0x159c2ae4ac184ba)) (q (w 0x2b1623086369587 0x15f2563c3270c6d 0x298c2ae4ac98416 0x8cc163834c94c7) (w 0x2b362b58a869597 0x262619f89890bf9 0x1b0434c8acf8dfe 0x1b9c29c4ad18d92)))) (q (q (q (w 0xeac25f45398cce 0x1b9e03a81568ccf 0x12dc527869b0019 0x97c18c835095a7) (w 0x2b5e2e7863295ab 0x2b66218839f0971 0x161a531c3ab14c5 0x18e2327c3430c9e)) (q (w 0xf2c2ae4adb8562 0x2b7e0b688f895bb 0xda2570c8eb08e9 0x13cc1af4ae3802a) (w 0x119450544f389e2 0xd42572c9791417 0xe2c2c84ae784d2 0xe542c94ae9871e))) (q (q (w 0x2b8c1ee4aeb8b2a 0x9a42cb4ae387be 0x17e414f85fe95db 0xf041de83dc853f) (w 0x1040088648877b 0x10da577c3e107ba 0x2bc623a8479015e 0x2bc21b8aef0d7d)) (q (w 0xed2057c47508f2 0xdcc0064af3879a 0x2bde05d800c95eb 0x134a57cc1070019) (w 0x1572269c66b0d96 0xf72335c56d074e 0x15a2365c3e114f2 0x14dc2c08587078e))))) (q (q (q (q (w 0x1ba632586e88ad3 0x46c53cc3b1097d 0x2bf625a830295f7 0x2bfe184832503f1) (w 0xc0a580c31d0609 0xc0a581c6370b66 0x29d42804b058c5e 0x2c1e2d4855e94eb)) (q (w 0xc0a584c05503f1 0xc3456f4b0b821a 0x2c364b7830495bf 0x2c462ac8b0f8612) (w 0x226a589c8b90281 0xc1258ac393072e 0x2fc2244b178212 0xe9c53b8b19897e))) (q (q (w 0x143a58dc35d09ae 0xd9423a4b1d8842 0x1c460608710963f 0x2c8618c81eb0609) (w 0x2c8e58e84990a19 0x12fa592cb15115d 0x2c05f8b27876a 0x146a594ca310892)) (q (w 0x15ac44d8a870a7e 0x138c26f835e9657 0x15941eb8ac889c7 0x1ab43344ac98aba) (w 0x15b42ae4b2d8d96 0x11941e88826965f 0x2cc62b68590904f 0x12f258ccb190971)))) (q (q (q (w 0xcbc31c4b33820e 0x29461d38a50966b 0x2cde2b983250c71 0x174459cc3210c6d) (w 0x2cf608c800c9677 0x2b0a59fc6490d5d 0x25140064ac3873e 0xac615885da928b)) (q (w 0x9aa2edc5d1032d 0x108444d4b41840e 0x2d1614181969687 0x18da598c4211661) (w 0xf3425c4b478426 0xf441af4b4987ae 0x2d3659f83a09697 0x10400883550866))) (q (q (w 0x1e1c1f080af08ea 0x29ec36787130d82 0x18d23c3c3fb09fa 0xc641a64b4f8aee) (w 0x1f40b8815496a3 0x2b241ae8b1896a7 0x1f40aa4b5594c6 0xfa41c68a6c96af)) (q (w 0x2d6e22e883c96b3 0xd7a5aec3a31631 0x1cc0064b5f874a 0x15cc31a4b6180f2) (w 0x11ac230883c96c7 0x23a456b835e96cb 0x2d561d58b5495af 0xd9a5b3c6d50b09)))))))) (q (q (q (q (q (q (q (w 0x6623b84750032 0x2da61af857112f1 0x2d6a5b5c04d07d9 0xdb41f44b5b88ca) (w 0x2dbe347863a96db 0x2b4a597c3a5165d 0xeac41e84bf017e 0x1c06380850095a7)) (q (w 0x13d25b8c32d1165 0x91c3254b7386b6 0x3540a242438486 0x46408d800c96eb) (w 0x2de601381b696ef 0xd3a5bdc17d069d 0xf2c4ef4b7d85ba 0x111408c84c296ff))) (q (q (w 0x210e1d288429703 0x29b24b8c40b12e1 0xd7a5c1c359074a 0x2e162b58b151416) (w 0x2e1e1f8805302a9 0x12f25c4c28d0611 0x18dc2de8b8b85f6 0x1be25c6c5cb087a)) (q (w 0x1b542824b8f8d42 0x14125c9c5811723 0xd844a94b958922 0x10fe21f84bc92a7) (w 0x1412599c4451665 0x15d44bc48bf917e 0xf4c1af4b9786ba 0x2e6e1ae85789733)))) (q (q (q (w 0x101450986d50b0d 0x2e7e21a8476973b 0xc0a5d0c5370b0d 0x35c0a94ba3910a) (w 0x2e9e1ac84a4974b 0x2ab25b4c8c716d1 0x2ea61ac838d162a 0x144428784a1118d)) (q (w 0x2eb62e686369757 0x27025d7c5cd0c69 0x15dc52c4bb184be 0x2ece060844894b3) (w 0x27425dac40913dd 0x84431a4bb789b2 0x2eee18b81969773 0x2d9e2028b671425))) (q (q (w 0x1625dec5130a49 0x16c42b14059879e 0x2efe30b8798879f 0x80c1e284590539) (w 0x4960938125038a 0x49e1d584450985 0x15920e2c1ef0611 0x7cc18442038a2e)) (q (w 0xf16307878a853b 0x1166191831f032d 0x2f0607a80f70c91 0x2f0e27684e906bd) (w 0xc225e2c1170985 0x2f261828bc7854a 0x8aa5e5c10d0609 0x1dc1174bcd84b2))))) (q (q (q (q (w 0x2f460f78304979f 0x8b25e9c5c10bf1 0x22c0064bd5849e 0x2f6604283f097af) (w 0x8c25edc2a50c6d 0x2fc25c4bdd805e 0x117425e4bdf897e 0x2341f74be188ca)) (q (w 0x14642de85f297c7 0x2f9e50484a497cb 0x12925f4c2870601 0xf341d9446788ce) (w 0xf7a5f5c5650abe 0xd6c2534915922a 0x2e3c14f44a38946 0x129e20b850e853f))) (q (q (w 0x21225f6c07f045d 0x6f2424c23d0a6e 0x21742934bef8a62 0x84431c485d8bfe) (w 0x121c0724bf1841a 0x7440de4487805a 0x2fd6423885297e7 0x8aa5fbc17706a5)) (q (w 0xc645dd4bf98356 0xc1405e83009777 0x2ff6106859497f7 0x2ffe2d584610bb1) (w 0xfd41ee83bf0b01 0x20bc37686e30d6e 0x30060b58756877f 0xfa2601c8e90979)))) (q (q (q (w 0x1b742924c058822 0x644127892c8dbb 0x19ee33d821e980f 0x562604c3c90855) (w 0xcda605c0d90222 0x117c5a54c0d854a 0xfba5a5c4c3097e 0x303e4f9893d927a)) (q (w 0x2442608c20b032d 0x7fc4ae491181b2 0x30560f68b0e9827 0x14525c3c083170d) (w 0x103439445158db6 0x1b6e1eb857c881b 0x305e13781d3069d 0x29862b28a610ab9))) (q (q (w 0x2d2a60cc0d902a5 0x306e1f883ed0716 0x159260ec11502a9 0x6744ae4c1f8756) (w 0xf5c27a419d8342 0x10ba4aec6370c6a 0x19cc10d4c2187a2 0x2d4612f8b508ce7)) (q (w 0x308e3488683056d 0x1d02158c62f0561 0x84c2be4c25867e 0x30a611e8960984f) (w 0x562615c4490985 0x12fa616c1110176 0x392617c10309ca 0xc0a618c0070016)))))) (q (q (q (q (q (w 0x117c25f4aff95fe 0x562619ca810892 0xf0c5c74c3592c6 0x8442bc43c38b8e) (w 0x30de22f8448971f 0x26f261cc19f0ff9 0x10f460149bd86de 0x2b146014c3b86be)) (q (w 0x2342562c35b09ba 0x231a61ec51109d2 0xe3c1bf4c3f86da 0x310e1c6837e9883) (w 0x1592622c5430b21 0x1c62623c55f079a 0x1c8a624c06300da 0x3126624877300be))) (q (q (w 0x312e403860d0fdd 0x161a626c36507c1 0xfec5c94c4f87fe 0x207c30687f49727) (w 0x314e30687bc98a3 0x141261ccc390f29 0x31561fd8915922a 0x204262bc0d508ed)) (q (w 0x1c8262cc7f10c1a 0x316e3df877102ca 0x31761d384d7097d 0x1e943b980ef0ebd) (w 0x1dfc077876698bf 0x13442804c618f62 0x31962b7855e98c7 0x1c52633c60d0e8d)))) (q (q (q (w 0x319c3aa4c69880a 0x31ae06a8a3298cf 0x31b63c2860d0eed 0xf8a637c3fb07bd) (w 0x31c63eb880b06ca 0xc12639c23d0f71 0x31d6623855f184e 0x2a84326c64d0d65)) (q (w 0x1b43b84c7786ca 0x21c0ab4c798f72 0x8b450d822a98f7 0x31f608983049437) (w 0x31fe1828bfb1435 0x112e259845f0895 0x320631a846b0bb1 0x264a641c1e5032d))) (q (q (w 0x1c042fe49938102 0x25dc04681ba8e03 0x12443dd4c8582ae 0x322606084c2990f) (w 0xb042af82130601 0x1eea645c1eb1332 0x17a4646c7c106ca 0xaa41804c8f8bce)) (q (w 0x74c0e6822a9923 0x15cc6408b369927 0x20bc2924c81864a 0x325e192893a992b) (w 0x176264cc45f088d 0x2d1c31949c7938e 0x326e2bb8c06968f 0x79c64ec5730abd))))) (q (q (q (q (w 0x7944d68304993f 0x32461518c909943 0x328e0e981cd0451 0x1f5a2ebc9c70bad) (w 0x1daa4e3c3fd080a 0x24b2652c4c70992 0xb5c0cb4ca78ade 0x32ae21085969953)) (q (w 0x164a656c71307bd 0x3f460c4caf8ad6 0x30660878c189963 0x32ce06e808702b1) (w 0x27a265ac94f02b1 0x1c4c1f14cb7879a 0x32ee08b83049973 0xc0a65ec02902b1))) (q (q (w 0x24c0ac4cbf8522 0x32f2661caa51983 0x255465f4cbd81ba 0x32a616d8ca8997f) (w 0x32943b084d10ff5 0x27364e687d8994b 0x331639a85c10e61 0x44c0aa804d0609)) (q (w 0x55442a8302998f 0x33262e4863490ab 0x1e3a665c1d312ad 0x1b0c5cf4ccd86ca) (w 0x29c1ea805a8d87 0x331c42a43d5813e 0x331e02789da90ab 0x15e2667c317069d)))) (q (q (q (w 0x18d40f78cd187ae 0xab46488cd38c6e 0x335e190830099ab 0x285a66cc1cd045d) (w 0x7bc5f54a1792aa 0x336e0f7856497d7 0x65a5f2c5e717c9 0xc6418b8cdd9926)) (q (w 0x2c4d0894299bf 0x132e65284ca9343 0x18da670c2e106a5 0xd3a668c63519a2) (w 0x326266ac31719aa 0x32662de85e90966 0x8a25e7c1a9179d 0x338e12981a900ee))) (q (q (w 0x8ba20ec41d1405 0x65a672c0250056 0x33a612a8ce7849e 0xf4446388e909e9) (w 0x10aa675c46b09e6 0x74c2c94ced86ba 0x33c61fd850299df 0x8f4679c5370b05)) (q (w 0x33de1938bca99eb 0x262a67cc31d0699 0x18e256dc56b15b6 0x18d2675c63519d6) (w 0x33e267dc5d10642 0x10842854cfd85c2 0x34062b5863499ff 0x61a681c5890c65))))))) (q (q (q (q (q (q (w 0x10941af4d058832 0x341620a8d049a0f 0x18da684c10d0979 0xe5c2a74d0b8662) (w 0x343e1d8800c9a1b 0xfb2688c8b1043d 0x183c3c24d138756 0x263c39e4d158ede)) (q (w 0x23403d842c9a2f 0x1d4c24887489a33 0x347616d83529a37 0x347e1ad835d0859) (w 0x1492690cd1b0e89 0xfcc2854d2390be 0x139c2bc863c9a4b 0x321c3e4463d86ba))) (q (q (w 0x1dd2643c5e50be2 0x17942f887830922 0x223e0f8888e9a4f 0x7460eb81d1045d) (w 0x20a2445c8fd1115 0x2ab2694c359076e 0xe5c1ac8a3909ca 0xc140f68aa4872f)) (q (w 0x5bc3bc4d2b8606 0x1e3a43fc87f0e32 0x2272696c79b07f6 0x27a42884d2f89b6) (w 0x34ce1fd85049a63 0xac2351c2110d45 0x2fc22542b188d6 0x12602480588897)))) (q (q (q (w 0x2fba02cc87f18b5 0x172c542487f805e 0x2fbe2088c44950b 0x2ea25eac1e717a9) (w 0x6546404ba98726 0x316e0ca8cd4988b 0x2682640c191194d 0xd6451a49a18222)) (q (w 0x2e3626e8b8c946b 0x38e071800901cd 0x2caa073c00b1829 0x2346074b2b86b2) (w 0x30561058578981f 0xf82653c17701c5 0xf861b283fd00c6 0x14be29785b70a35))) (q (q (w 0xeda4d9c5ad1365 0x1daa1dbc053096a 0x47266ac80702c2 0x55a69ac0070012) (w 0x131425e4d378056 0x7460e881969a73 0x306a090c0070241 0xb9c1a64d3b8756)) (q (w 0xbc2958bf29a7b 0x1f741fe87348a57 0x1c5c1fe875e9a7f 0x350e16b834c9a83) (w 0xd942934d45832e 0x351e1e483b28a4f 0x35263ee83651021 0x352e0c985ef0375))))) (q (q (q (q (w 0x19026a6c0fd1749 0x14450d4d4f80aa 0x204429b88249aa3 0x143c4ef85109aa7) (w 0x22cc1a649df9402 0x117c216850a9167 0x2b4a6aac35b06ba 0x1540fa4d5787e6)) (q (w 0x297a6acc55f0aba 0xd1431a4a5f82e6 0x14ee374853a868b 0x26f2063c46f018d) (w 0xffc3e8446f8112 0x1ec44446e98e52 0x356e042800c9113 0x35762af8c470af9))) (q (q (w 0x357e0d880db0589 0x358600383af0c81 0x17063f485c10fd9 0x2426b1c0b7023d) (w 0x4140064d658096 0x35a638783029acf 0x35ae18b81951262 0x2405b81bb0589)) (q (w 0x35be26c8aba9adb 0x26ea6b8c56b1575 0x15dc31c49bb84ca 0x15dc2eb8b4e9ae7) (w 0x35de26c86389aeb 0x32a26bcc4ed13d1 0x35ee1a983510632 0xafe11482bf0601)))) (q (q (q (w 0xd326bec931032d 0x24c618b89310446 0x47a346c8970d19 0x225e5fd830500a6) (w 0xc0a6bfc5370bf5 0x31fa644c1191912 0x3ac3244d8183de 0x43425f40eb81da)) (q (w 0x360e1d88a808c93 0x2d126c2c25b0459 0x361e18483050646 0x2d126c4c0770461) (w 0xc026c5c25d04c6 0x90c3524d8d8516 0x36462eb86349b1f 0x31126c9c5070945))) (q (q (w 0x363618c81eb1b1a 0x33446c88b9b0bb1 0x225a6cac2ad1737 0x26043754d97896a) (w 0x2e6c1088d909b33 0x3574108855e9b37 0x367e11f87189b3b 0x149269cc4311a71)) (q (w 0x9445fc4da18a6e 0x369608c8a1a9b47 0x2ba6d3c3650ee5 0x7bc6d140af86ca) (w 0xac428386069b53 0x33766488cdc8563 0x276a6d5c3210605 0xcf26d6c05100aa)))))) (q (q (q (q (q (w 0x7945fd4daf919e 0x1f4c0cf878e9b63 0x36d6132834c9b67 0x1d8241cc839043d) (w 0x18443d94db781de 0x30aa6dcc74d0c32 0x45c0fc800b00aa 0x13d40c38db91976)) (q (w 0x14044014c2b88ca 0x35439e4dbb8c22 0x19e44558dba9b7b 0xc1439f4dbb843a) (w 0x1d346dd81e103c6 0x4ac1cb873b1892 0xd7c1c68c2b14be 0x27bc31b84c508ca))) (q (q (w 0x181c2ef85e30916 0x15ac2ba86a30b16 0x241c1a7815b0c6a 0xd3412f82690466) (w 0xd3412f8db50bb6 0x1d321cbcb7103c7 0x30ae39f85db8c32 0x78c2a28caf063a)) (q (w 0x1d420f1c39704ca 0x36da1cbc7470c26 0x29640f14db581f2 0x29641a2859294b3) (w 0x78e0f186050c06 0x18d21a2c31d0601 0x31ac39e4605863a 0x185430887ae94b3)))) (q (q (q (w 0x36ee06a87449b6f 0x1d5a0b5c16b0e29 0x1d6a079c0f301f2 0x36ec39e4dbf81e2) (w 0x3706194834e9b77 0x24aa6e1c05f0e29 0x22c41ef4dc5833e 0x67c40748b1843a)) (q (w 0x10642cb4dc78f3e 0x33c403688589b93 0x373603683e29b97 0x35415d4dcf86ca) (w 0x86c01f8c129ba3 0x5dc1a84dd3843e 0x8f43788cf49bab 0x17ec2cd85248de3))) (q (q (w 0x32760f58c9c8b37 0x54a370c6e10a49 0x8f41a04cf5804a 0x376613e82bc9baf) (w 0x24a26edc06d0fa1 0x1f126eec23b00be 0x9b23c4c7890e36 0x7541364ddf83a6)) (q (w 0xd42052c0a50142 0x1ec6c24de184ae 0x379612e83509bc7 0x8ba6f3c9af0e75) (w 0x5ec0aa4de98352 0x215642a81529bd7 0x9346f6c253032d 0x37c61d885649bdf))))) (q (q (q (q (w 0x14ea52ec49714b9 0xb2c32541c98392 0x43433342cb85a2 0x17ec314858285a3) (w 0x18a602e8d128a77 0x26a2333c1f30d39 0x1ec0aa469d888a 0x37d607f89fe9be7)) (q (w 0xfb26fbc3ab0d35 0x156c2614df9875a 0x299a6fdc4450b7a 0xe942b04a678756) (w 0x13a420e4dfd8ada 0x16426ffc5110a1a 0x313a700c9e3071e 0x60444e4c4f8492))) (q (q (w 0x1b3c6784e0389b6 0x102451a4e058cb2 0xd7426b8b5c9c0f 0x38260cc888c96bb) (w 0x363a705c541195d 0x2bac4744d8f8802 0x383e0138bf29c1b 0x384632c82f50281)) (q (w 0x1432709c8d10a15 0x4da58ecb1d093e 0x172431b413788d2 0x20a461083ec88d3) (w 0x385630a87e89843 0x165449983d706bd 0x386616f834e9c2f 0x143c28884ed13dd)))) (q (q (q (w 0x386e2e7897089db 0x165270ec5cb0c6d 0x60c2534e1f8ad6 0x16f405f8c989c43) (w 0x388e20a85969933 0x872712c8c70a19 0x14460d4e2790e6 0x1582714c5651302)) (q (w 0x341a715c2070422 0xaa431a4d07883e 0x38be0cb8e2d855a 0x38c62ca8aeb19d5) (w 0x171a719c4251385 0x115e2fd85ff08ae 0x143c5498e170a21 0x38d62a3835e9c2f))) (q (q (w 0x38de305860d0fe5 0x1d62629cc530f95 0x18243fb4e39859e 0x1a0634082809c77) (w 0x131e41284c70ff1 0x2c5a42cc8590a09 0xff43ed4b1783da 0x38f628085030922)) (q (w 0xc0c1848209066d 0x1432a80fa9c7f 0x3ee4398220800b 0x82c1824655828a) (w 0x8cc1f980a290e7 0x390e045822e9c83 0x864722c22f0e75 0x866119805d0332))))))))) (q (q (q (q (q (q (q (q (w 0xd0a340c0b10d01 0x39261668e47848a 0x295e06a8a5714e1 0x26ba18ac68d0629) (w 0x183471d468d810a 0x182c30488149c77 0x25d61b289749c97 0x290a6c4c1ef1b11)) (q (w 0xd8e1b1848f07ee 0x1cca1fbc08b0461 0x123e71e85010922 0x38f63b48d411729) (w 0x13444128d3f1729 0x1cba247c48f1c7a 0x271e4e3872307f6 0x38ec3fd86131045))) (q (q (w 0x289e0788a269c77 0x140420284911039 0x182c3ff4e3d8a06 0x393e30587a09c9b) (w 0x10642a282670b2d 0x394e4b5873c9ca3 0x1ce272ac96b0e81 0x7ac6324e579b76)) (q (w 0x3966036814498cb 0x205630986171029 0x1cb25afcb5f0ab9 0x206a72dc72f0ad6) (w 0x1a0272ec73116ce 0x13245134e5f8532 0x2c0fc8bfa944f 0x18443ec4e618522)))) (q (q (q (w 0x35a41804e638faa 0x21ce19288729ad3 0x399611d806312c1 0x1c726b9c3251ae5) (w 0x8ec733c733059e 0x7e2734c341067e 0x21cc26080550ab2 0x18dc18186390d1e)) (q (w 0x33dc2728327021a 0x1542ac8af290e7 0x29be11e8a6e95e7 0x1b5667886d5148d) (w 0x47a735c23d18f1 0x22b44374e6d8096 0x13343524e6f99e2 0x13142814e71899e))) (q (q (w 0x67c6888c4c9ce7 0x39d630787fa9a23 0x1f7e3ef80d50f25 0x234a73bc3110c85) (w 0x1fda310c6270c42 0x189e40a87f30c22 0x1fce0038009023d 0x20560cb8b451b55)) (q (w 0x1ec210ac30b0429 0x1e2a73cc81f0c1e 0x18543ec4e7b81f2 0x39d630d8e749cfb) (w 0x372613385471b91 0xaf273fc2970d01 0xf84407495992b2 0x1c4c36080ae9d03))))) (q (q (q (q (w 0x149e0cf85269d07 0x3a1640f860b1025 0x38dc3fd86171031 0xb3c24885fe9c6f) (w 0x3a2614383029d0f 0x1f643ed849117a5 0x38e671c876897a7 0x3a2e3c782cf0fb5)) (q (w 0x11d2746c16d0ebd 0x1bb43608e8308a2 0xfec29b87870b0e 0x25023c3c3650922) (w 0x2ef2747c5930426 0xfcc2ca4bbd8a6a 0xd7c2b88b5e9d23 0x3a4e13b82bc96bf))) (q (q (w 0x5843ae4e958602 0x3a66264875c9d2f 0x1dea74dc1d712ad 0x2e6a74ec773189a) (w 0x1f9274fc31d1382 0x35d23f2c7e90c22 0x184440c4ea1865a 0x1ed430c88169d47)) (q (w 0x5840b287169d4b 0x6541948cd09d4f 0x205c30b87f89d53 0x202430b87f09d57) (w 0x50c74e87749d5b 0x1b6436786630e26 0x367e6cf877e8eeb 0x3a763da860f1049)))) (q (q (q (w 0x1eda3d7c60f0f5d 0x1e12757c6190c16 0x18643cc4cd599aa 0x182c3c24eb18f16) (w 0x654137477d8efa 0x300438c4eb38326 0x1b43b74c019d4e 0x39d445e4ea78f4a)) (q (w 0x1dbc30d8776917b 0x185430788228edf 0x1edc30487b29ceb 0x18343934e759cea) (w 0x3ade329821c9d6b 0x21b275aceb50e69 0x1d8a436c1e10ace 0x183c403415d82ba))) (q (q (w 0xc646f24eb98f56 0x3af61328cf89d77 0x1eca75fc25f0699 0x1d023d9c6130c36) (w 0x18543fb4ec182ce 0x1ce23d9c7b30f52 0x186c39f47f782ce 0x1e2a762c7471d87)) (q (w 0x1c52763c7930c36 0x1d32560c1651582 0x1cda764c7470c2e 0x61a765c73902c2) (w 0x3b361a7834d04d2 0x3752767c3651015 0x18c38a4dd584ba 0x1c9c30d871e9da3)))))) (q (q (q (q (q (w 0x5ae0b587369da7 0x1f026eac32d1ba9 0x183c39f4ed58a6e 0x1da276cc7551daf) (w 0x13443ee4edb89a2 0x18543a84edd8ebe 0x1d0a770c73f1dbf 0x3b6c4124ee380da)) (q (w 0x3b96305874c9db7 0x59439c4ee78eaa 0xb6c3794ee98e2a 0x3bae08083048de7) (w 0x3a063998e810fd5 0x2dea3d7ceaf0f5d 0x6547504b7b865e 0x35662b58d589d43))) (q (q (w 0x3bb62f78ea10a36 0x208e7258ea31045 0x9bc04b809d1a25 0x65c16b8d43069e) (w 0x392e18e85e5188a 0x2b6c1a7812b1d99 0xc0c0cb82d71ad6 0xc740f18ea1168a)) (q (w 0x130c2dd8ac89d47 0x1ebc40c4ecd897e 0x186440447af9d5e 0x2b145d948198f5a) (w 0x4342728d090606 0x1edc07c87fa9767 0x207c304881a81f3 0x31560368c548f6f)))) (q (q (q (w 0x3abe3ec86090fb9 0x216603683fb10b1 0x1eda6b5c2831ad5 0x32b2757ceaf07f6) (w 0x1592656c6cf07fa 0xcb475f4eef83e6 0x3a8c16d8ebc9d7f 0x1f3c513875e9d47)) (q (w 0x3342513c87107f6 0xcb45b14bb99772 0x1e9430d87ce96c7 0x15cc2eb8b629de3) (w 0x15044a045d7865a 0x3bce0c882651283 0x1fe277ac21104dd 0x161a77bc8250c1a))) (q (q (w 0x3be629b8405047e 0x2dec119882d0e29 0x3b7a416c32f069a 0x2e7276fc73f0bd6) (w 0x20fc3b04efb847e 0x18243a84a499492 0x360a77ec7550bd6 0x38ec4118afb186e)) (q (w 0x2246448821c9dff 0x259e25f89670985 0x3c061d5856505fa 0x2c62781c6090fd9) (w 0x3c161ae83a71592 0x81c55d812b1601 0x17ac751826f1dea 0xc741a7818719f2))))) (q (q (q (q (w 0x3c1e308874c9d47 0x68402180ab0009 0x20b40a181450c26 0x1bdc3298663043e) (w 0x1d2c2f287531df2 0x17ac3a787510bde 0x48c02f8ea304ca 0x13ec10b81870e2a)) (q (w 0x56c67c823305d6 0x3b7c77e831d069e 0x15ac25a855c800b 0x1446b58adb023e) (w 0xd1418181971ada 0x68618e8b51168a 0x1b408f8e4b0e85 0x3a42f788911ada))) (q (q (w 0xc0c6b581e103e6 0x362c0cb85eb068a 0x2dec134825d04c6 0xd3c119815b000a) (w 0x3b7c18e821719f2 0x18443a840059dfa 0x35b63a685eb105b 0xb5c0cb82dd1b1a)) (q (w 0x1477e8edf05b6 0x99428d81a0800b 0x1ce20d0ccf90bde 0x13446a04005800a) (w 0x3bec40f44d19a7e 0x350640f8d530e6a 0x1b9a60ec06f1839 0x37d40064d8b81b6)))) (q (q (q (w 0x2e926c5cd8b1a9a 0x18c3ed4e4b8222 0x20c0ac4ea38e66 0xede1e583b69e13) (w 0x3a823c4c2170f11 0x6542eb4ea183c6 0x37d60b88df48baf 0x3b02420c0b91081)) (q (w 0x2c77f4ac19582 0x9ce27382729dff 0x35526bac1951ae9 0x58c6ee4d5588ba) (w 0x2ece1938bb29bbb 0x28526cbcd970609 0x3bfc73a4f0b82e6 0x9ce2e582729dff))) (q (q (w 0x3c12498c2d71261 0x3bfc0064f058cd6 0x35c06d85eb1dff 0x9945a24f0d800a) (w 0x134448a8edc9e1f 0x131425f839f0756 0xd3478783029dbb 0x3a043ed4f0f96a2)) (q (w 0x2f4e5e987dc9d03 0x1702788c3fd07bd 0x17e46628f1117a6 0x14d42b2839f1d02) (w 0x65c16281df05f2 0x3c04049801d004e 0x26047878349062e 0x17bc28d8f0516a2))))))) (q (q (q (q (q (q (w 0x1b4442386cf0e26 0x56402e8edd0a02 0x5cc0bb81171e1a 0x17ac2f28d2102b6) (w 0x1427d82171db2 0x141426885008b83 0x17e60278c3289a3 0x11241ae857b12fd)) (q (w 0x17e400680891286 0xc1418483490512 0x45c0ac85c1156a 0x5dc10b84fb0bd6) (w 0x3b645a88f0d000a 0x33b22bdc5eb1c76 0xb0418145c186b6 0x15ee2bd83471db2))) (q (q (w 0x38ea5e9cc8b032d 0x17ac2bd8c8b822e 0x15ee2f880051db2 0xd3c1a983171381) (w 0x15ec56a8ca915aa 0x17ac411457b9db2 0x1f4c4e68852998b 0x8cc10e49cd8fae)) (q (w 0x1b645518653069a 0x22401384d1058a 0x34840bb817302b6 0x56402e81e10bca) (w 0x146c63a81f312c6 0x85c27d85eb0bde 0x13460028ed90af6 0x13440498b551c75)))) (q (q (q (w 0x31d40f9896302b2 0x85c76c85eb0a36 0x140bb857b0bde 0x2c9a268c5eb1046) (w 0x250c224845f06ba 0x17ac64584d08af7 0x2d12268c0051db2 0x331464583031642)) (q (w 0x17ac268834705b6 0x321a3c0051db2 0x54c5d280250bf2 0x38ec268c11702aa) (w 0x17ac0028ed9068e 0x3adc36c43478be2 0x3404489c70a0a 0x994161815900ba))) (q (q (w 0xa2474f8b4503e6 0xc0c0f082070506 0x56c1a3831d1602 0x14690823302ee) (w 0x84474f45f989f6 0x2c9e18e8d6b1b22 0x1fc43fa8cf30ff1 0x1b4c30989350fe3)) (q (w 0x132438b4c8b8a02 0x21c45b38cc58e4e 0x36442b38e5d1916 0x13ec69082331d66) (w 0xf2c2e984f49917 0x35c40cb855d0c6a 0x146c64582650ad6 0x45c5938d8d0bde))))) (q (q (q (q (w 0xc7427d82170bf2 0x140bb817302b6 0x17e62f2834719f2 0x32ec5a28c450c4d) (w 0xb746c88c110602 0x142fc82db05ae 0x65a16ec347063a 0x2c9c16d82d71b1a)) (q (w 0xb741a7835116fa 0xb761a38217063a 0x13d41ac83d113c5 0x17e631c863508d6) (w 0x1c7c11f85371739 0x2df63d887ad0f6a 0x206c4108ef91019 0x1b4c30a89350e62))) (q (q (w 0x1412645c501188b 0x12fc1d589c7188a 0x2df43d98c8b098a 0xd1c10b8eed0bde) (w 0x56c16e8db916fb 0x13ec0028d2102ee 0x322e16e8db8988b 0xb140d68d0f0ac9)) (q (w 0x6b60c989990526 0x7d40d6826f1165 0x85c3d981150222 0x31140a4817705ba) (w 0xd1c64585d7000a 0x322c2eb81968527 0xd1c14982db05ae 0xa4c7768db88527)))) (q (q (q (w 0xa4e16e8347042e 0xd4c52f826302d5 0x36c0d648b3832e 0x1ecc53081111a1e) (w 0x26641318b7d12f6 0x26540cb8005042e 0xd4c16e8c8b0bae 0x85c27d80051a42)) (q (w 0xd1c149834f0652 0x141a783291166 0xd1c64585d70526 0xd1c64585d71952) (w 0xca47598d42800b 0x162f28004835b 0x7e2149cef90e95 0x98c68e42dd840e))) (q (q (w 0x22ce16b8dc0868f 0x1bce41b86f3032d 0x162f885eb0009 0x2656002817b0e91) (w 0x1d225bec2db19f1 0x18243aa4c45800a 0x2a5a654c7511917 0x369c3bd4a97821a)) (q (w 0x1eb41b287a499db 0x3636305872c9a3b 0x68416d82d717a5 0x82c74f8b7c8343) (w 0xc746c88b011822 0x3054160834496fb 0x142c67c8a311a0a 0x268c4dc8b2714e6)))))) (q (q (q (q (q (w 0x60426c8119143e 0x35ac5be831d1b22 0x3bf462282170c4e 0x25f2593cdb9132a) (w 0x2d9468f4d0586c2 0x287c4d185d90a16 0x6b41cb85d989b2 0x265410b831d0342)) (q (w 0x60c0c08efd164e 0x185438f41a1988a 0x185439f41ad8e62 0x17ac0d08ee0932b) (w 0x2e3c55d41a18bca 0x333a593c4d916ba 0xb0418042d785ae 0x280421689de8583))) (q (q (w 0xa946a582c496bb 0x13a409b850c971f 0x31163048806826f 0x293439c4ccf9006) (w 0x143c4318b18949b 0x2f2e18d8bca90c7 0x352e40186150f55 0x2d6c3514d6b800a)) (q (w 0x28244318ae516ba 0x1ecc26c850f0a1a 0xc741a983471ad6 0x2dc465481a1069e) (w 0xd1e0d08ca9069e 0x15cc6088b450689 0x18da431cd911b36 0x1eca4d1c50d1346)))) (q (q (q (w 0x352c4d18d6b89b2 0xd1c16d835110c6 0x68465488b3000a 0x32a41a382db16e2) (w 0x68465488b30de6 0xffc62640058bca 0x1ffc30c87aa8343 0x162f58004868f)) (q (w 0xee28889d30075 0x143a379c2131ab9 0x94439d486389b2 0x39d24d1c0051167) (w 0x1cec0d3822b03de 0x23fe0d388fe93a7 0x268c411800513a5 0x274e0f78d7c9347))) (q (q (w 0x1e9e3d384910f55 0xd3412589d31ce9 0xd2c6c08e749afb 0x1439d89a31afa) (w 0x2dc16249a39046 0xc0c11181ed023e 0x23fc41142238602 0xd24002873b1776)) (q (w 0xd3a4d1ce751346 0x35ec1288bbb1456 0x2fd62488bf49457 0x144d18a2b0e75) (w 0x1ca40ae87789347 0x268c73a415d9802 0x16002873a9347 0x1fb2515c8f10e75))))) (q (q (q (q (w 0x268a3f6c8070922 0xcac47349a38bd6 0x239e304881e8657 0x2084600c6091049) (w 0x202c11f872a9af7 0x268e2f889a29afb 0x369e2b0822507d9 0x201a6e0c05f1121)) (q (w 0x18643964e4d9c9a 0x3a0630487849cbb 0xafa002c5f10009 0x36445be8c110296) (w 0xc7467c8d4305b6 0x24c40a482c4857f 0x9446cd8b451b56 0xc7415f834b0496))) (q (q (w 0x61c5d98626857f 0x268c00282bf04ae 0x2ca45a4863896fb 0x6041118b2709b2) (w 0xb1405b89b916fa 0x2d146d589310ba6 0x92c1288d9b1772 0x1415f831d0696)) (q (w 0x304416042239346 0x33e46a182db1b22 0x88e4d1831d0446 0x175c4e9825111fd) (w 0xd4416b8d9a857f 0xafc18e85f10446 0x3512111c9a3000a 0xafe4dd82591936)))) (q (q (q (w 0x1415f85eb0445 0x1eb2002c9a3063a 0x21e43d5422390f6 0xb5e73e87a4857f) (w 0x1ec2002c0051dc1 0x175e40d82db8c2a 0x20743f384911001 0x208430a87b48f57)) (q (w 0x124470a87a69037 0x1ed2410cd4b1036 0x17ac00247a78f4e 0x21e6423829e800b) (w 0x1243dc32d1bc9 0x59450940058bde 0x8b450d8cc691ff 0x1fdc3b849319b5a))) (q (q (w 0x1e1c3f449a39d82 0x1edc30487d9101a 0x8240fc855116aa 0x38ec08c83090606) (w 0x146c6a087890c1a 0x27723c3c73b0016 0x5c40dd83030326 0x35c0878ba5058a)) (q (w 0x372c3c041bb8512 0x211c3aa89cd0c12 0x26a426285010da2 0x2d543db80c90176) (w 0x1fa671d851b1046 0x26ee10d8e6b0441 0x211c4558d331399 0x6644dd86750cf2)))))))) (q (q (q (q (q (q (q (w 0xc240f087e9058a 0x208c3db811916aa 0x143c381bb1c76 0x3bfc39d82890a36) (w 0x2e920ddc4fb1a42 0x6ec0ad89a3021e 0x17fa0ddc0051dfe 0x1a64423886f1daa)) (q (w 0x1e1e28286d90da2 0x1e1c0ad84d11345 0x38ec4118b551d5e 0x6ec163873b0f6e) (w 0x13ec69080051cea 0x7bc41141bb8a36 0x46463347878612 0x6ec77f82890f0e))) (q (q (w 0x2e920ddc5eb1cea 0x1ec0b5478782e2 0x6ea3dbcd4d02ae 0xeac5ef41bb8be2) (w 0xeac5648bde8fd3 0x27360398d609377 0x274e18283251029 0x1d02264c4c90d85)) (q (w 0x104c1f546c3800a 0x130c25f848311d2 0x20524eec073075a 0x1c5240ac9d303d2) (w 0x274e3a585371df6 0x220c593c6590289 0x2ca611e83fb00da 0x1d325bec5670c75)))) (q (q (q (w 0x23e430884c515f6 0x7cc7834bb3847a 0xe5c5d9830b060a 0x1b0c39d85eb0ea2) (w 0x2e0c51387729767 0x6244d480a500b6 0x13ec06480d70176 0x29a052c3f3098a)) (q (w 0x6246ef82e903b2 0xfec0528159058a 0x86c282819907e6 0x1a5c02e884f1156) (w 0xd0447c89610d22 0x784185832713a6 0xc246d5830303d6 0x3414485f115fe))) (q (q (w 0x6ec27d80051766 0x29639d86c3047a 0x46c513c5eb072d 0x3408c8a2695ff) (w 0x2c9a052c0a515fe 0x31a438a888300be 0x124468b4aff847a 0x2152052c2b5014a)) (q (w 0x2ece1938b278202 0x56c0b689a30e6e 0x1b0c0dd8005014a 0x2ee61858960814b) (w 0xc241818cc783c2 0x30cc1d887e49a83 0x2943a747e58016 0x19ce3398340814b))))) (q (q (q (q (w 0x1ee41fd8c8d1485 0x1bc30c87c31ac2 0x1e8c29b8efb0e42 0x1d14064873b0f82) (w 0x131453c4d4381be 0x1cfc39b8adf1856 0x274c6fa8ec5047a 0x1406f8d211a86)) (q (w 0x274e052873b09f6 0x2bfc4ee8b290e85 0x1d0476280c90e72 0x6ec00289d301c2) (w 0x38600580a50e76 0x13142728adf0e2d 0x1c7c39183ad097e 0x10c42628a7493a7))) (q (q (w 0x1ef24eec4c3097e 0xd0253ac7a30c36 0x24d441587c1124a 0x140c36c86d30d32) (w 0x3b1461784bf098a 0x20c027871b138e 0x20ae002815900de 0xfb253ccb910b0d)) (q (w 0x3b1257fc073075e 0x3bc3ba4b29814a 0x1ee4280875d07f6 0x273426284e518f2) (w 0x1f1c1d885e9097e 0x1c8430c86150f86 0x1f1a3bac7711df6 0x1d142f489cd8c2a)))) (q (q (q (w 0x1e8c29b87750922 0x2b843a247758f82 0x13141b089db0a02 0x12fc1f58db90862) (w 0xeb40398aff0986 0x139456f875e95c3 0x1f541d884bf098a 0x274c57087a50c32)) (q (w 0x3bec53c83f307f6 0x263a4e9c537047a 0x1cec4e9898f8922 0x139449288f893a7) (w 0x31543e94ae1898a 0x12fc1cf83ad15ff 0x1dec4c7823d15c2 0x20ac594877513a6))) (q (q (w 0x1cec0dd800501c2 0x27fc38a40e1814a 0x56c3a0816f1346 0x268a070c00501c2) (w 0x20ae0ad8775974a 0x1d0c77081271855 0xeac5304127801a 0x298628d8db913a7)) (q (w 0x29e41fd81271d89 0x263c39d8537047a 0x1b0c07080a50e96 0x56c3ba800c824f) (w 0x38600280e1024e 0x1f62093ce970ee1 0xfb43d286150bd6 0x14dc53c83f307f6)))))) (q (q (q (q (q (w 0x1d040258053047a 0x384002873b014a 0x50c03687d28d87 0x1a4422086591ac2) (w 0x18541a084b9101a 0x20643bd892515c2 0x8f407486c30f5a 0x3b14085811500a6)) (q (w 0x1cec05287410096 0x263c07080050376 0x1dd62f58a608d87 0xd0426688790d25) (w 0x1d7c30a830d15be 0x2be429b87750f4a 0x29e41fd84010806 0x1dd611e861f0a6e))) (q (q (w 0x20f43bd839f15fd 0x2b8405f811117be 0x8f43ba800d1032 0x1b0c762898f0e76) (w 0x6ec05280e10e82 0x3fc39b46c3800a 0x1dbc08587568eeb 0x17ac3d947758eea)) (q (w 0x41c3ab47d99226 0x1dd43ec876f001a 0x1d04361816d02ce 0x1d3c052800501c2) (w 0x366430887c2814b 0x146c0cb87c7034e 0x3860f683090516 0x1b0e6cc81a71029)))) (q (q (q (w 0x92411480710e29 0xc1418583410466 0x15e44bc407183da 0x12fc25e83a90872) (w 0x33c424884c50fca 0x1c434b88ab0a0a 0x69c3468e6307f6 0x3843618627102a)) (q (w 0xc84192828b0a36 0x140f683050612 0x3862f5880c80e3 0x37c2114c7ad0c2a) (w 0x1c476f43a983e2 0x1f4a038c0a50376 0x1a361f983fb149e 0x17ac313851b0ac9))) (q (q (w 0x1b0e02880530236 0x160a3b7c5eb1b71 0x15942b385130dba 0x8cc0cc876f0ac2) (w 0x2c29b8a1b0462 0x1b0c028804b00a6 0x24da36ec0a500e2 0x286c2b389250466)) (q (w 0x88c34685610216 0x1b0c36e87c11032 0x2c038805300a2 0xc22038c0a5000a) (w 0x1b0e0f7868d8512 0x1b763e186110f8d 0x35b23bac82d0e99 0x101436b47c78d86))))) (q (q (q (q (w 0x131403f8567035a 0xeac5ef86410aba 0x2b0c52a46d78a36 0xb5c1fd83651726) (w 0x17ac16bc51b0dae 0x1d142488ec50ede 0x38236bc5370f8e 0x8a436188090c22)) (q (w 0x29400685f10dae 0x3a643de40e180e2 0x69c64982c48daf 0x2fec1908325032e) (w 0x4642f5862703de 0x1c123b7c0b7017a 0xb5c3a247058a26 0x17ac2f88db90f66))) (q (q (w 0x1dbc114898f0a6e 0x6ec03880e1001a 0x59c3ab4071814a 0x1dca070c12702da) (w 0x12f2093c7b902ce 0x19fc4d141bb89ca 0x59c3bd422982b6 0x8a400642d78f82)) (q (w 0x8a4002882a8453 0x8a603880a5000a 0x1d0407f816d0e6d 0x1eda3e3c9a30edf) (w 0x1f1c0ad800d016e 0x1405280710452 0x8a66b380e0814b 0x1c400280a51345)))) (q (q (q (w 0x29643b87b080e3 0x1c63a980710e9d 0x2daa3dbc4e50ed1 0x25545c747c780aa) (w 0x1f96361800c8fb3 0xd7a16ac2d51c8d 0x15ac700480d954e 0x261c1048d74902b)) (q (w 0x69c115482b9ab2 0x15bc603482d84aa 0x261c1048d5890ef 0x1540058c3290f3) (w 0x1f941d88c329227 0x4b40c546c38d86 0x25144898304931f 0x298665081969227))) (q (q (w 0x24c04c80971c3d 0x258c26883ab11f6 0x261c2f8855d03e6 0x18c470644d18ad6) (w 0x131447c823314f3 0xa9c5ed4ac38616 0x262c56d8bfe95bf 0x2be664687b895c3)) (q (w 0x1b3c3dc8c791972 0x2b0e26285011586 0x1b453c82331a81 0x12446438d270f9a) (w 0xeac4898aa31586 0x261c2f884d11b06 0x12f4261839f0eea 0x32a428d8a27000a))))))) (q (q (q (q (q (q (w 0x1dd2268c73b00e2 0x1344654807115c2 0x12c444f87749227 0x289c03884d11226) (w 0x36e2268cca90a36 0x146c03884d11056 0x1b0c77044d19952 0x289c26885f10eea)) (q (w 0x35243078d1c89a3 0x13462f584d08d87 0x13444bd8b3d1c75 0x208e73a88230a36) (w 0x17e2489c97b0019 0x146c2b5898705fa 0x189c28d8913020a 0x208c268807109f6))) (q (q (w 0x1ecc2fcc4d116ee 0x14c02586409227 0x2b862fc8db89587 0x2b6c31c81070669) (w 0x157460384b5001a 0x2b842b5882b12f6 0x146c41185f91226 0x17ac2688071000a)) (q (w 0x13461f283b2820f 0x3a9c036860f0fb9 0x5bc38a45f99a2a 0x56c3a089ff1047) (w 0x244e0ad8ba5001a 0x27fe08380051346 0x1eca3b7c76f0019 0x8a24ffc9ff11fa)))) (q (q (q (w 0x268a114c0e10212 0x17ac083800513fe 0x392c3b7891293ff 0x41c4ff89a302b6) (w 0x1fc6c24107800a 0x244e08387528edf 0x27ba4ffc17502ad 0x2d2c50e43a38746)) (q (w 0xc3439b4ae18756 0x2ca615482c495ff 0x287a094c129143d 0xeac2b28a6305fa) (w 0xd642b88a9e96d7 0x2e4608a8f08971f 0x1bb437f853b0679 0xcf6372882f0d32))) (q (q (w 0x14ee005811b1865 0x10fa5edc22d0e75 0x293c25f443f8222 0x8f44674c07875a) (w 0x110c4d448cf90de 0x28c41d884b8985f 0x315621c88d09867 0x29da646c1ef0e75)) (q (w 0x391265cc9e908fa 0xeb429d4d1d8466 0x350e1d289e89a4f 0x23144f1856d13d1) (w 0x23164e8849b1a86 0x1026204827311a1 0x45c42a4d45882a 0x36160b487149a9b))))) (q (q (q (q (w 0x29da373c0dd0dcd 0x12645b489e90882 0x366e381850a9b33 0x372e1ae843d1461) (w 0x5626c2cd850e6d 0x75401c4ddf9862 0x16a01cc597073a 0x28605080a7041e)) (q (w 0x14325f1cbe30e75 0x7b443a4de582f6 0x380604481589be3 0xde44be4e0d81ba) (w 0x38561e9855c86f3 0x391631c82fd0abd 0x1d3a723ce550f19 0x57c38b4e4b847a))) (q (q (w 0x18439a4e6382c6 0x39f677487489cd7 0x1f0a093c1270fa1 0x1ef274bc7ff02ce) (w 0x268c3a44e9982ce 0x3a7e0ed81969347 0x1c8274cce990eed 0x1cea753c73b04b6)) (q (w 0x32b42814eaf849e 0x1d22656c3fd00c6 0x3a643f748239046 0x1c2e1e8870a9d33) (w 0x278a573cae71cf9 0x164a75bc3d107ae 0x38ac385459394ca 0x58c38a470b8796)))) (q (q (q (w 0x3ba6036873a9dbb 0x1cda776c18109d9 0xfec3fa4ef982be 0x108c28847cf8f9e) (w 0x1dcc0b187229df7 0x57c3bc4efd8f72 0x38607087bf0ec6 0x2baa77fc8d90281)) (q (w 0xd645b94f018ad6 0x1dcc1fd877e96e7 0xb4e16986429e1b 0x1fba787c8230e81) (w 0x3bea788c7ff0c2e 0x148c3bd4efb8306 0x3c560be8de09e27 0x1ee278bc49b118d))) (q (q (w 0x394c1a14e8d9d1a 0x338278dc7411e33 0x3be439c4ce184c6 0xffc3274ef98e82) (w 0x1dac0af87ca9e3b 0x1dae0cf890e82bf 0x3c7e395819f0e39 0x2502790c2871905)) (q (w 0x2c5c5d149418322 0xc1479083029747 0x3c8e12a8de89e43 0x2c9e18d8173164d) (w 0x2c5e58b8d671745 0x31fa5d1c8ab19e1 0x359e19f82330616 0x3c961eb83cb1205)))))) (q (q (q (q (q (w 0x1e6a793c06d0e71 0x8f4794c80b033e 0x3cb630b88089e57 0x396230bc6170f85) (w 0x185c3de48d991b2 0x2efe5df87928c2f 0x3cbe21181790a21 0x1c6278ec2491e39)) (q (w 0xd0a798c75702d2 0x3a343e84d679ace 0x20140b387829d1b 0x27de4fb89fc9e67) (w 0x3cd62b58ceb13c5 0x375a79bc5450b21 0x398c7984f399066 0x3cc61b2874a9cc7))) (q (q (w 0x127420a83a316b1 0x3cee12c873a8747 0x16524acc19f12b1 0x11ea79ec56f1c56) (w 0xd9423d48df91be 0xa400e839c9e7f 0xa652c8738803b 0x1d1a52cc0270379)) (q (w 0x8b221ac47b086a 0x36fa707c22b1c1e 0x159241fc141107e 0xfba44bc1ef112e) (w 0x62404f4dbf80e6 0x3d064558500813f 0x5126c3c10d1b0d 0x3d0e02f8e279c4e)))) (q (q (q (w 0x10c00b81c31825 0x50c10f821d0156 0xa6c3318653028a 0x10e2bb8bfc802f) (w 0x2ae080817102a5 0x1a641a180170681 0x39d46848e3a802f 0xa76089829c8387)) (q (w 0x5125fec00b1aa1 0x2622609c6c90cc6 0x197432c88470d22 0x2b3e3488ace9313) (w 0x245e1fd89170a09 0xd04537830b16f9 0x1b643698699126a 0x29be1fd823d0a0a))) (q (q (w 0x13425bec3131bad 0x22dc6e844d18792 0xe3450e4d518cba 0xb0c14e43938726) (w 0xb0e4cc8beb1202 0x356a71dc1b10dd5 0x2dc1844d5b87ee 0x24f41f84f458512)) (q (w 0x3d1e05d8942927b 0x65a539c4a514e5 0x26be0f68ca1135e 0xfba358c6b107bd) (w 0x15bc63a4f498a12 0x107c56b456f8abe 0x1504406441f884a 0xd641ae841b1662))))) (q (q (q (q (w 0x109671a8b428837 0x1cea63ac2a90c6d 0xf2c1d94f4b84aa 0x2f565ea81969e9b) (w 0x38ba7a7c8fd0609 0x25c42e7860703a6 0x38be103858f0b1a 0x7e455a80071a9d)) (q (w 0x2ab661f8aac9a9f 0x25c41af853d1705 0x8ac39d453d97de 0x30fe648893a9707) (w 0x3d46303858919d5 0x3d4e2a281d30b2d 0x165c2ba85431579 0x15d670f8595147e))) (q (q (w 0x28fe2a28f530c0d 0x1cea00ec01d1379 0x395c0a04abd9436 0x3d56118873a9ea7) (w 0x1654574809707dd 0x7e402a853a9eaf 0x16f44cc8be480ab 0x2f967298e468a77)) (q (w 0x143a723c4eb172d 0x28927acc179083a 0x2d2425f843101d2 0x5fc2864f5b879a) (w 0x3cbc7124f5d89de 0x1bac39d4f5f82f2 0x13bc0ba850c9ec3 0x38964578e249ec7)))) (q (q (q (w 0x1cea4d8c9b10e75 0x270c4634ce999d2 0x2caa7b2c50b0c56 0x2cae26c88c70a12) (w 0x300c1cf80e91551 0x33640cb4f678972 0x3da62a1859699b3 0xf8a02ac05503ed)) (q (w 0x237435a847b15b2 0x2dd406a865d0cbe 0x2aae0748aaa83ef 0x3dae25c8c03073e) (w 0x181a7b6c2610309 0x16240cb85d118ea 0x340e68186069edf 0x3dc628d89871b71))) (q (q (w 0x18da7b9c93b1b71 0x33ec3d94f7591d2 0x162c31a8043032e 0x15d42ef85450c02) (w 0x177c31345758bc6 0x28fa2bac5751136 0x18060cb866d0c56 0x65c1af85cf147d)) (q (w 0xeb4300800d137a 0x18062f18a3507da 0x65c51f862d1ee5 0x177c300808d1a9e) (w 0x15d42f085e30bca 0x23a421f46018ad6 0x25546dc443f86be 0x44421f85430c0e)))))))))) (q (q (q (q (q (q (q (w 0x15d451a85df001a 0x17442b585e10bc6 0x20c6fc466d8c02 0xb44ec84709bf3) (w 0x23a47ba83ef055e 0x11bc34d808906be 0x28d430085d10cda 0x17842ba8df90bc6)) (q (w 0x11be5f78ad6855f 0x15ac0cb8b3b1b71 0x23a42bb85cf147e 0x28d423785df06be) (w 0x28fc0cb44718bc6 0x3dca300c5770c5a 0x18040cb82551a9e 0x17942b585e30bbe))) (q (q (w 0x30a300c5970aee 0x36e2061c4b1076e 0x130a061c0c31912 0x342248a4f075a) (w 0xaa431b80e30186 0x174430382a30556 0xd6c2a1801d0c02 0x15dc2b582af08e2)) (q (w 0x178c2ba8a3508de 0x30e2f085df0bca 0xaae2bb86311edd 0xc94157cad70f65) (w 0xaac2058411032e 0x33aa155c0c30bbe 0xede0cb84110aee 0x25c427985cf0c6d)))) (q (q (q (w 0xaac1db446f8822 0x3dd431342ab8186 0x74c65785df0822 0x25c42e785450c0e) (w 0x200c30887fe876f 0xcfc34b88ab0a06 0x32bc1db830b0dba 0x173c30382c703a6)) (q (w 0xaac2a289710bbe 0x106420a805907e6 0x20fc3d442ab8186 0x181c2c482ae876f) (w 0x104415483210bbe 0xeda157c5d10816 0x2c4c07489551492 0xfcc28186d90cc6))) (q (q (w 0x11c62f18e56876f 0xb6423883b70e91 0xabc2378f751ea2 0x104415585d10e72) (w 0x30c20c841500b2 0xabe2ef87748557 0xaac2628e1b1316 0x33bc30342ab8186)) (q (w 0x23a43d942d98a8a 0x65c19085df0822 0xb66318862f05b2 0xc9410485df1ee1) (w 0x30c478442d985b2 0x11be0038ac3076f 0x261c20888e90c4d 0x33aa238c5df0a36))))) (q (q (q (q (w 0x21fc49e44f38ad6 0x3d44117846f039a 0x178c70d88e91c5e 0x104427985e5011a) (w 0x2d3c2f18d4e88df 0x11c4279846f1c36 0x18da16cc41105b2 0x27146dc446f9c36)) (q (w 0x102c313843f12de 0x178c6a785df08de 0x386c3198577042e 0x11c616c84110bca) (w 0x18cc2bb858d19b1 0x386c68182a90c06 0x386c4c54575811a 0x11bc2ba873b08e2))) (q (q (w 0x208c3df42d985b2 0xb64155446f82d6 0x2a1a061c5e10186 0x1d0a16cc55d0792) (w 0x23546e840c38186 0x15d659c819688e3 0x1ee22c4c0531e99 0x10642ca46019d16)) (q (w 0x31fc66f83528c23 0x130a313c1ef04b2 0x654136466d8756 0x2ad46ef426d8326) (w 0x92c63f46dd83f2 0x8aa3d9c1e50632 0x23323ffc22d14b2 0x3041484803822e)))) (q (q (q (w 0x21fe2028502907f 0x81c1088cc9187d 0x27660f78d66919b 0x28fe2b883a71205) (w 0xd7a524c1b507ed 0x60c5168dcb1412 0x356c1184a4f9c42 0xc84522863494b3)) (q (w 0x2ce60f78986950f 0x32aa5f7ce2d1b21 0x14fe46384e70a7e 0x213229cc1c70a71) (w 0x16542c882330a6a 0xb4627182d0909b 0x1c3a66cc5d30c09 0x38b464889550ad6))) (q (q (w 0x337e1738ebe8e1f 0x50c0a280d101d5 0x12cc05f844681a3 0x144c64a40bf88be) (w 0x43c04840eb8d22 0x111e1168bfd1436 0x2b92259c5230f81 0x26143cb45239e2e)) (q (w 0x18342e349858f3e 0x11d4229859d15e2 0x1a9250dc6fb0d7e 0xa421fac3f907ea) (w 0xd3a1fcc4430882 0x14ca352c3511996 0xe725fec5e70a3a 0xe7628488c70a0e)))))) (q (q (q (q (q (w 0x10cc3658aef0d5d 0x1b04741847506aa 0x1b3c30d86190e26 0x240a1aac3650a0a) (w 0x91416944338ad6 0x9061a0833f0482 0xfb41f7838d16fd 0xb4e24d8d98848b)) (q (w 0x275425e868f0605 0x2d8a30cc4d9063a 0xb121e7c573079e 0x20d419f42c18582) (w 0x1ed416787a295df 0x2dfe76087be96c7 0x2c3614e81f31619 0x16ac18189fb0979))) (q (q (w 0x24b264ac5df0b5a 0x1cea665c1910aee 0x8f410d4cef8ffe 0xdce1b985328437) (w 0x198c10e81451b3d 0x155c1a24d038ca6 0x16a42db85190c0a 0x2e140614d5b8bce)) (q (w 0x11ec22784368187 0x15b429e443788f2 0x14f66b58e74889f 0x194c1a082ef10d5) (w 0x7c42b242ef8d32 0x2d944c54d6b875e 0x3666208897111d2 0x29c054804700b5)))) (q (q (q (w 0x23a456d8196814f 0x36e61d58e289b3f 0x250a358c6b10b09 0x1c4600581190e22) (w 0x226a214ca370851 0x20a251bce1f03ae 0x5d45044dcb8756 0x297c4aa86a49bbf)) (q (w 0x404193830502e6 0x107460b835082e7 0x1baa60bc4e70a12 0x37e60f7822d0396) (w 0x28861678a211119 0x157a70dc3271dd5 0x184c3a34e21932e 0x38be05e8e6c9c53))) (q (q (w 0x39b61a782a30d49 0xc0407481e11121 0x13c2684eeb9a82 0xc2c79c814289a3) (w 0x8f46a08eeb01d2 0x2a361938a8c9a83 0x257263ec1f318f9 0x17c4954eeb88ca)) (q (w 0x1b441c89749e13 0x1c242cd4839833e 0x237c5ba459b8dca 0x2e4c3bc4f1781aa) (w 0x20b4673822a9e73 0x2f141cb42838506 0x3d4630987ee99cf 0x1f5a79ccf390efd))))) (q (q (q (q (w 0x13641cb4c7398e6 0x396448e8dcc9edf 0x271c37488009b9b 0x271e1938ef88dd3) (w 0x20427b8c1ef0abd 0x13b27b9c7ad0c1e 0x13a6274817f083a 0x1434287849f1405)) (q (w 0x722274cab309d2 0x95c1a944ed870e 0x2dc0ab4a038306 0x2b0a7bbc08d1152) (w 0x17940024ac3800e 0x2b7c0958d96800b 0x3de618e83451602 0x3dee1f883c907dd))) (q (q (w 0x218c2878ba9118d 0xfba5d4c4151186 0x182c3ea4f7d80fe 0x10c423a47d58fba) (w 0xaa615482e89eff 0x3092174cec10e91 0xe5a612c6590d22 0x7ac3ba4ec1822e)) (q (w 0x212e425886e9f03 0x325a7c1c2fd1b49 0x38d46554c97832a 0xd7c4998cfe9c6b) (w 0x214e24888529267 0x21ba7c2c06d1a81 0x173c7ba4c239846 0x124428045cf86b6)))) (q (q (q (w 0xd6c21c8c029eeb 0x7de1b281f69f0f 0x33c27c4c5450b2d 0x36c0ac4f8b8ad2) (w 0x5627c6c117010e 0x36fc48f4f8f9082 0x36fe0dd80e0923f 0x1cea72ece5d0e3d)) (q (w 0xc9c5854f9190de 0x1bc03d81f89617 0x5a40aa83090e52 0xc9407087bf022e) (w 0x5a63b1815b063a 0x3846f0887b1ad1 0x5a443dcd4d02ba 0x5a60ad88631616))) (q (q (w 0x2ad400688a91341 0x54c0aa804d004a 0xc9407081170612 0x21ea55ac15b063a) (w 0x2c2c55a887b82b6 0x5a6615816909f6 0xc7455a88031df1 0x2e6255acb0b02b6)) (q (w 0x282450f86390b96 0x2c2c55a887b09b2 0x30ac0b4815b0eea 0x201a0b4cee71d92) (w 0x3a5c30587cb02ce 0x2ad61ae8b3090f7 0x2e5a139c35d04e5 0x3f43c34b3189c2))))))) (q (q (q (q (w 0x27b627789ec8f0f 0x3c12490c9211865 0x10544624b9794a2 0x30ce1ac8eb6918b) (w 0x30a387c1950e1d 0x83446640c383c6 0x247e003891e919b 0x26ba74bc4191ead)) (q (w 0xd6c21449af8226 0x2c360058b0c8853 0x3d9a1ebc3d71eb5 0x7bc1164eb791d2) (w 0x41e2fa81069e0b 0xb4a498c00b1261 0x2044d742d3893a 0x10a61ae8428935f))) (q (q (w 0x1e622b7c1ef0add 0x4c72f4e4f9c9e 0xf46e88a830bfa 0x3d5e64a85bc9cbf) (w 0x20926f4c08b1bd1 0x1f027adc8170c16 0x17fc3e285370bce 0xcfc64187c904aa)) (q (w 0x1b2436086990dfe 0x1a8c2854c8388ee 0x122c69084d90c66 0x5a43ba822f1906) (w 0xc2c1848dab08e6 0xc0c18e8d6d17ca 0x325429d84311dce 0xac06484730eea)))) (q (q (w 0x3b243ba85df02b2 0x5646b6847301ca 0x18bc25e8ec89907 0x56464180bb0a76) (w 0xc0c3ba85df08e6 0x232c4a1462f9dce 0x18bc04680871d92 0x18be18481ed0eea)) (w 0x18be31781171d91 0x28ec18483250db9 0x35b43178ec9022e 0x317c4731dce)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1581239),(11,130868618266211813188427790),(12,846849518089030855946956030024),(14,72846340893923491622494343),(20,55011954355436876929957902),(27,954875282531164297),(28,596757224603021240072737521798),(29,68009751991583458383241356),(33,1139543210836074669),(36,111611974123661),(42,73148646149317538956542123),(44,1008911880251637793),(56,9150666050926625734753),(79,4543735173391625697801987450568840),(80,515044717463179285298995609736),(82,131956026589296),(83,515044718053547161499015979144),(85,842260552030011537),(87,56831271426894235342291427456484769871),(95,121510397894811),(97,9335174030111171772494),(99,134702255218834),(104,123623216840921568749264910),(112,1008911880251736097),(113,117659959279767),(115,8929066404873044705419),(117,1445780281935847462),(121,711654509138894875),(124,9298140900131283918875),(125,1292558934397468686),(131,1035928528602734689),(144,981886983818403975),(146,386576056749472643801173466243810168381466),(147,8265069192108837552161),(148,76473561115163589048770715),(153,76472675527300427052957836),(155,8301994203254759858316),(174,1008893188419747873),(175,9298023790048297885727),(180,15704932385),(181,85771571437601),(185,1139516821147476125),(199,222104838832168),(206,31131758528153741401669642),(208,100949475365900790123339790),(214,133053390389264),(221,1139531116342124698),(225,1135040161769996445),(226,1058448728716075162),(228,36271648864101102483046444),(232,1049437680969285774),(241,139104932995265),(251,4462672361673624434188937089769486),(253,8633913992245169733770),(257,1094503917571096746),(266,8707655931444491026493),(268,3288653839),(269,11142342363015744405542),(273,126458468450406),(276,58035339135439730027274273),(288,117277610963797497126060049),(289,1842034374364004401),(290,995414828620832910),(310,1080969475833340078),(312,1080969475564880016),(313,9335147007963584798933),(316,17833685210871661313736710),(321,72844680538322124993282214),(329,111229661451817474295455761),(334,1058448728715944075),(335,7626493056676983223126425174900808),(340,1116998273389240488),(341,76473745654660274002067614),(343,2040042),(344,616567288136508743590943850657),(351,123159933567072),(352,56826413428427738337034390),(353,71032435610619941236367519),(357,1842038771873669164),(360,8670956116774760177821),(361,9335110970919221928151),(362,11806461178465904492561),(363,8486367051903113371681),(364,8707921672962785812686),(365,131953878524016),(366,1053939631262097546),(369,136352328261814),(371,136351858475181),(372,123158187483167),(375,1072087206259336866963938205728),(394,37478951172067865624117276),(405,869290946961080477),(414,888878731603387024313852297264),(418,1139516821147631786),(419,128657894359136),(426,18943588268311194510422012578471608343),(427,216059672625224),(433,3579060206902842753046),(441,8560329705973458714759),(442,1040449725315760270),(444,8671010166567827783815),(446,977398780709625990),(457,1058466323519627465),(459,1982682),(462,76473118393306922014220424),(465,75264524637605818181296335),(468,1058470171944280203),(475,7896138808736783483019),(478,1504253408134668358),(479,13245271208861257801798),(481,307044495029346623428428890164),(482,102266796220470),(487,626471110792823555704424341674),(490,435806883542358030672054009992),(491,586849774873455586068528357398),(496,100949106403997718168330257),(506,1837530776011939919),(507,932341341542989959),(508,8080642294215360282803),(516,76473524289237686672826575),(518,8265082711157211136016),(525,76473708761182573151494313),(526,123709286916241),(527,76473745654671269923790993),(528,132506252378321),(530,76473450479738445022986409),(532,8855410050012112601245),(537,9335137998013403193519),(538,12618554794363857715222),(539,846853145309220564801958363154),(543,9335038901779036364947),(547,510087819961685794521800114310),(549,133055739748507),(551,75264524660117768534352077),(555,931043344219167655751412285492),(556,103916399558813),(563,1117027412326662344),(564,1139547611231649980),(567,1008911880117420065),(568,11843201539279130247199),(579,109413622014098),(583,7140032177226189398194071995605024),(593,136354476007638),(595,1013430876330262673),(601,886434588447054839993682411584),(611,9298276025712023183453),(612,284755528844466903997535723542),(613,1135030266030686301),(616,119860794843279),(617,37480131907821365445066780),(625,121510733349021),(628,1121520013012082833),(630,36271648864106050285371436),(633,9335137998013873062076),(650,4206335084793312657414),(657,76473708765686722534777047),(659,108202698242195238399959087),(661,128106460790951),(663,15235178663),(668,33853797224871843798065196),(669,74962403921718345767469234),(670,133056008265914),(671,9335137995815923720368),(692,61147003124512628533347499552801423432),(695,76170997623352613364146330),(698,9335151500564941340840),(701,599233709255209296722970951818),(708,995415378242396315),(713,8892393599154747941024),(717,130568453148416927244681254),(736,1008923428546789520),(743,1139547609620979900),(747,133057014612080),(748,42041866003515193329132112970132127888),(749,1916987),(750,1135043461982658740),(764,9298086856938037305359),(768,9150512907648506642489),(770,1139544861982597307),(776,1085497266461343889),(779,128657491755072),(780,76473708689116180872913050),(782,15053101673180065120314),(784,37783396393906147640672288),(787,8892389095555858817184),(788,1058466322915647503),(791,1053945129088573527),(798,626471413208890032881357258924),(799,213856219643910),(800,8486466158039661658246),(801,213308745809960),(802,4316799350066922192914),(803,222652312666118),(804,990912328102273181),(805,224853617901608),(806,1508763056686546982),(807,34155991687204313848217632),(808,3514655),(809,3547439),(810,14206428078128464511811598),(811,3416349),(812,3383583),(816,9150593972441799458873),(817,3547423),(818,3187015),(819,1058466321573306507),(820,213310893555784),(821,1085496717980950733),(822,1058466323049865370),(824,162183602864200),(825,19647258394225192691089440),(827,3481903),(829,34155991687194967395319822),(830,3186995),(831,788217906391629963),(832,34456525915544701768908806),(833,3383607),(834,2548015),(837,3547447),(838,842273747041992851),(839,136355885244595),(844,3547457),(845,114363102478471),(846,1094495670428459155),(847,3318087),(848,222656742391880),(849,130307833077937),(850,869298094256513184),(851,1090000867430719627),(852,36573289955642605348159528),(854,3187019),(856,34156139261164601313984526),(858,3481935),(859,3514703),(862,3187027),(864,3383639),(865,9298194954326089850951),(867,3514711),(869,827043686533867342118183862342),(870,109412615340170),(874,34156139369260889183739936),(875,8043645193034236928064),(877,1135039063399309484),(879,3449191),(880,1400676665629884454),(883,968361891486376071),(884,1080987069696835665),(885,1058448728514674830),(888,299615645646426766220542205984),(889,76171182140359338062487722),(894,11806208973589243494429),(896,36574286124867380446691360),(897,123709890977992),(898,68611004897670781668360230),(901,1085496717645291693),(902,963870385950048399),(903,9335137971623983227054),(904,8634062628076712738963),(905,3383631),(909,864786795631353905),(949,255035295351214087569393582094),(951,1085481321395208337),(954,1982698),(958,138554169868318),(963,824246153520504977),(964,1080969473349263407),(968,9150593984536427307062),(979,9150593984536695742522),(981,9150666047630171045977),(983,16913350842),(985,106115422871725),(987,9335169515515353694236),(995,114363102224523),(999,8855419053355559501905),(1002,138554170261582),(1004,467997858884264306003884032134),(1007,8043744286519219970071),(1010,71031291808897980798419078),(1012,1058466873409659027),(1014,9298167937122211668057),(1016,911198831170329092483483123760),(1017,981871590655615111),(1019,86867928686625),(1023,8486322025807343861928),(1025,9335065931622265389215),(1030,76473708761179823500034248),(1034,76473708761182573487063239),(1036,128658297012326),(1037,136355683713144),(1040,9150675054829426393177),(1041,123154966519841),(1043,14832836817),(1044,113813011112078),(1045,626472622208528154501192302766),(1046,1085468127255675049),(1047,3383655),(1048,2941249),(1049,2629919),(1050,1445673074652561430),(1051,1139543209829310624),(1052,255045269985458178479815516191),(1053,9150621011627119288416),(1054,1058466873409683663),(1055,1089987120515678387),(1056,103366643605651),(1057,1058459725644046478),(1058,1292568830941724704),(1059,3449209),(1060,299615645461891771489036132384),(1061,299616552525263421529146122272),(1062,596758433233301089616807788576),(1063,3383599),(1064,29319698112917294823981078),(1065,113643491678320666228826199),(1066,846779545021571226),(1067,2892063),(1068,279803768576604364068803043350),(1069,136354073100408),(1070,36573843430029008950460454),(1071,3481959),(1072,1117024664621293736),(1073,1139534415481405600),(1074,977397681265098894),(1075,1139514622124327080),(1076,116562259992721),(1077,11142297321521979711530),(1078,71635164107590728847581198),(1079,11806425149669892284448),(1080,8855419025868775497821),(1081,9335169514413695025309),(1082,8486322025257252274310),(1083,9150670557278186627245),(1084,76473450479738993235148974),(1085,9298212978620606193695),(1086,15705260218),(1087,12987016787981905428497),(1088,12987471686730588627024),(1089,1020099166546597742856454406176),(1090,1094477525801844870),(1091,1013423728900579470),(1092,1013406134097330321),(1093,7932942225441410891910),(1094,11437526296992653131814),(1095,1062978716488294539),(1096,14508844018487257410519054),(1097,7121280982050149761170),(1098,139104596893867),(1099,581900130816564151434351984796),(1100,8154325639884241059904),(1101,1139543212648366288),(1102,1013430877135569050),(1103,1139543212648317130),(1104,19647258394216945615552526),(1105,842269349062525062),(1106,1085491219751624864),(1107,1139513522008596634),(1108,932341340871843994),(1109,3514721),(1110,2892097),(1111,1085491219751575712),(1112,24181431311148993462222862),(1113,106114751733806),(1114,1139543209829441713),(1115,3449143),(1116,1292586425543950368),(1117,102814874558598),(1118,16913219770),(1119,36574286156395326617550880),(1120,1013431426891784399),(1121,1139534415280070816),(1122,74962293205220159091564751),(1123,139103322218696),(1124,1139531116141191322),(1126,76473745411448850015985837),(1127,34154552733070276633559054),(1128,123709286916303),(1129,36574286084320138514333728),(1130,2629943),(1131,1292563332980850710),(1132,195611453197918226425913270294),(1133,76472860111866094232944800),(1134,3449175),(1135,1292580927314640918),(1136,26599578080260235488083990),(1137,2547999),(1138,106115020226720),(1139,138554572169328),(1140,139103053766856),(1141,2892119),(1142,869293696008708268),(1143,7121294495597676847276),(1144,106114953126063),(1145,932341891634380959),(1146,869297544769192109),(1147,1139516821147631770),(1148,29319845722916825407553568),(1149,986391133402873998),(1150,102815008776326),(1151,12987016787981636984849),(1152,842269348257251467),(1153,1062978718233223343),(1154,932341340804694166),(1155,1085473625686343855),(1156,102816619585650),(1157,842273747645841542),(1158,1094504467595583658),(1159,19647258394225192422604814),(1160,986406526632845459),(1161,1117019163707097185),(1162,29319698112943136232964110),(1163,34155733468823776454246414),(1164,1139543211977187537),(1165,2941271),(1166,2744607),(1167,7674777888649368551563),(1168,990912328639283339),(1169,1040432130981970062),(1170,8486340029205837258813),(1171,13208413754460270542886),(1172,19647110820264355939139598),(1173,14508844000472858901004302),(1174,9150670557827942449320),(1175,8486340030308973068315),(1176,8966104026350548803723),(1177,8892344074404670046384),(1178,3481969),(1179,34156139261156903793066016),(1180,1080987070167130256),(1181,8929070911221921120426),(1182,8634058125027579117706),(1183,8707908161061572706400),(1184,9298244509318174343337),(1185,8634062630277010899082),(1186,6936818045460759527558),(1187,1035929631336022183),(1188,932332543839166602),(1189,8486484158686758821927),(1190,968387732895285383),(1191,968361341193633926),(1192,118208171532426),(1193,113808983597127),(1194,102816753819802),(1195,98967926169768),(1196,31131869222130632009891854),(1197,8633918497494601515146),(1198,76473561110659443088392348),(1199,113810124955694),(1200,19647258394225192691040270),(1201,100615985488010),(1202,936862532081139847),(1203,76170591763467142023053466),(1204,96720965453179301778620448),(1205,136343804387383),(1206,990912328639144095),(1207,1089975025887764626),(1208,132505379938511),(1209,113257751429198),(1210,108202661326189092844003375),(1211,932333094467453063),(1212,9335169527061367455956),(1213,129207784136843),(1214,1058466322848465038),(1215,72846488503903778604712080),(1216,129207784038539),(1217,11806461178466844147744),(1218,931005871429744064899861381174),(1219,1139543212648317098),(1220,710654055225011279457386168352),(1221,1139544862318485724),(1222,7084261359569871495198),(1223,8265136746105329164432),(1224,9335110971469111836861),(1225,96217938935951),(1226,1523827),(1227,2040035),(1228,1859767),(1229,1139531116342493384),(1230,986406529451647123),(1231,8080642289267893158022),(1232,8634062628074900676755),(1233,123158188507169),(1234,19647258430258388293386262),(1235,139100906021032),(1236,990912328639144083),(1237,139104060407989),(1238,103915594293390),(1239,842272098110136459),(1240,8486322022507198136366),(1241,136355885252787),(1242,788221204657979531),(1243,139104060145781),(1244,1103514963975757970),(1245,76171182131347190535807123),(1246,1085481323139809415),(1247,1103514961828012178),(1248,1085473625149415596),(1249,1085497268072218825),(1250,986391134678106271),(1251,9334917296341887729697),(1252,1139543212782157992),(1253,1013416029702013078),(1254,133053792387131),(1255,8302030249097967558816),(1256,1085491220020134095),(1257,71032730817082911062605962),(1258,1139544860908855483),(1259,1661876646850478150),(1260,96722736381154319414001696),(1261,1094495120404332698),(1262,542278793642921171429886263318),(1263,9150598488137800417440),(1264,8855301946026721869968),(1265,9150670557827942711496),(1266,134704738697416),(1267,134704738697353),(1268,123709622509772),(1269,7084401006900703273116),(1270,1139534414742806685),(1271,136904298930380),(1272,9335151511563212128460),(1273,932356186829086879),(1274,1085491219147604166),(1275,614090802156015483349516943504),(1276,1135043461982617789),(1277,136355885326525),(1278,9150454358654328406176),(1279,1013397337870090382),(1280,1117016417008984224),(1281,1013416031379906705),(1282,1094477526070542490),(1283,869297544030929050),(1284,123709823721632),(1285,139104060383445),(1286,126447528566823),(1287,1013397337668722827),(1288,963886330949066886),(1289,12987016787981636993041),(1290,986376289995956366),(1291,842274846687944858),(1292,1139539913039519898),(1293,123323051700608133906350132),(1294,1058466322915647686),(1295,1139544861244612796),(1296,36572404367797585294180384),(1297,1292581477406097430),(1298,26599578134303431016529942),(1299,1786039),(1300,6973675491067398676618),(1301,106114953125934),(1302,1013430876196315281),(1303,1859799),(1304,8634067138824709456076),(1305,16926990841650492131688462),(1306,8486488679886492393677),(1307,1139543212648169641),(1308,9298244509318241820880),(1309,986391685037965471),(1310,71032767710572707816292511),(1311,9335110967619747274927),(1312,1544788004408262688),(1313,29319698144468883111936022),(1314,134702725243050),(1315,13577312604388730871887),(1316,1040445325121503367),(1317,64987548258139110620332170),(1318,86871888756769),(1319,73450877631246095569395857),(1320,1139539913509396685),(1321,1139539913509298381),(1322,29319698112943136233275424),(1323,26296202859679909463449626),(1324,932341341542989970),(1325,26599578080272879938953242),(1326,12987052816778052313120),(1327,1139516820946149533),(1328,6899893027718841974926),(1329,76171182131347190535807180),(1330,1049444827861950624),(1331,8892389113150192607367),(1332,62870636635062723996123271),(1333,34156139369260888311283782),(1334,8486466158589753508040),(1335,42041784819369028507202486142413168672),(1336,10551929453568162258970),(1337,74962145586225525290541256),(1338,119859653853248),(1339,1058469622188753101),(1340,9335137990317962666160),(1341,29319845722928921377816598),(1342,74962293209726507833467080),(1343,29319845686895725909377038),(1344,986403780672577675),(1345,11437373169657520209951),(1346,1139544312226996437),(1347,1139540460647653546),(1348,1697892797673570336),(1349,36573843362462369485094944),(1350,1139513522008613021),(1351,1139544312227045589),(1352,132503232192657),(1353,123709354016928),(1354,8670983144970466771151),(1355,986394433817034909),(1356,869297544366383261),(1357,132506990280809),(1358,806232304901111955),(1359,1139544861982859464),(1360,100949475365906288218857546),(1361,851278747542053002),(1362,98416425255046),(1363,76473708761179823231574216),(1364,24181431311140196295327758),(1365,46848790428935384109146126),(1366,5132029055486026288220689879654604),(1367,9298244509318241714380),(1368,842260551895761030),(1369,123708816728209),(1370,1085496718383653069),(1371,596758433233301074223644999712),(1372,34155069322960886986653713),(1373,1139540462862344379),(1374,792727003308638254),(1375,34156139369251542462447686),(1376,6641625096034969722911),(1377,1035945575932190859),(1378,1139531116543705242),(1379,1139544860908806301),(1380,9298240006267967611082),(1381,106115489013809),(1382,76473450479738995181469900),(1383,1020139065046356348182167224352),(1384,849303339624973870246088081440),(1385,1058466873409667279),(1386,1085473625619144864),(1387,9335174027361318961352),(1388,120960976576587),(1389,1139543212648267957),(1390,1062978719844114637),(1391,139102986346675),(1392,8670956116774760267930),(1393,827042477460455760500823244872),(1394,9335169527061367455961),(1395,72846045642424522569400353),(1396,132506990485703),(1397,132506990485680),(1398,1085495067505336465),(1399,19647258430245742634549270),(1400,846853145309220565352855535686),(1401,130305953980587),(1402,1040442028197036170),(1403,116008611299462),(1404,8486466157489234174016),(1405,1058466873409495179),(1406,8154447280511064170674),(1407,85766269542459),(1408,1139516821147566234),(1409,76473524199153047258488986),(1410,9335156004714324574362),(1411,1103515515208163498),(1412,1053953924913266859),(1413,1139531114798792861),(1414,73148682898672905106964619),(1415,8929066404872709161106),(1416,599234616539820268014175207570),(1417,29319845686869884500394006),(1418,1139543212648243401),(1419,8965964399368870273158),(1420,8929215044004330766538),(1421,8929282601297611768013),(1422,1121528813467697312),(1423,12618036865563303231567),(1424,1058452027854921882),(1425,1085491220020125856),(1426,9335137998014946812064),(1427,106115422740637),(1428,6973693518111768363158),(1429,626470808782878217314353397921),(1430,6774587278111916776881606179225670),(1431,1085496717980852429),(1432,9335169527061702992077),(1433,1094495670428213395),(1434,1139540462862344349),(1435,1139539913106481325),(1436,9335137998015013806255),(1437,1139547609687875765),(1438,986391133134340230),(1439,181970382438406),(1440,7084346957107501006992),(1441,9335137998015416770772),(1442,842273747646120104),(1443,139104597278893),(1444,130306826453197),(1445,986403230916870298),(1446,32039854976035745423245318),(1447,1139544862318100653),(1448,1085473625619234989),(1449,932332544577454225),(1450,623994928667413969166757707983),(1451,932333094467485841),(1452,8486479672687237652682),(1453,1058466323519676623),(1454,614090803336724210853124243600),(1455,9335110971468507898056),(1456,113809252556943),(1457,9150449853946866901047),(1458,1103511116020621519),(1459,34156139337730741036646417),(1460,76473708765686172778922184),(1461,40546322231644941599426053730656018587),(1462,1040445877025063113),(1463,76473708738656327737770163),(1464,139101174472872),(1465,1008927827197239452),(1466,10551929453568162258958),(1467,120409073868934),(1468,819750800968704143),(1469,1139516820946133137),(1470,96718677764131256539545629),(1471,1008911873942495263),(1472,1094495119531794579),(1473,96768433111086),(1474,1139543212648243404),(1475,932353985255563403),(1476,1094477525197996179),(1477,8117553796212002873523),(1478,9335147000265996673211),(1479,1139544861915750605),(1480,986402128519151755),(1481,34156139369260888915304480),(1482,12987052816778589241376),(1483,8929282601847367581901),(1484,130306356682952),(1485,626472622208523650349258932396),(1486,34155991763778151360233489),(1487,12618090910408166268950),(1488,13577348635934461657136),(1489,15827815375333176762400),(1490,824246703410593939),(1491,1117012018962530509),(1492,1139543211977072800),(1493,1139547610023592096),(1494,1139544311153000629),(1495,1139544312226742453),(1496,132504104632497),(1497,1139513520800653469),(1498,1121520016837714127),(1499,9335137992516986142927),(1500,57124143269719434202447886),(1501,106115557187752),(1502,1612416774937829414),(1503,128657491673142),(1504,1842004685268148230),(1505,123709890822301),(1506,986403780672577695),(1507,851283146058317978),(1508,102816485294234),(1509,986394433816969373),(1510,1085473624813813926),(1511,792729753027223687),(1512,1058449279075868826),(1513,8670811989490915508392),(1514,8892389088408227872910),(1515,932341339932188810),(1516,932356186829086859),(1517,96768432914478),(1518,896312544523829383),(1519,120960977551507),(1520,120411087610010),(1521,936862535235395630),(1522,136352328237113),(1523,74961702841851407526166688),(1524,1094478076094881962),(1525,71032730812578761746538634),(1526,932341891634348177),(1527,9335169527061367193785),(1528,139102986313901),(1529,1049465169229701254),(1530,127243907148985244444270679),(1531,869295894964723857),(1532,1040428282691272873),(1533,103366643761299),(1534,1053969871657287846),(1535,136355885244596),(1536,138555109081203),(1537,1139531116342476954),(1538,1085481323207401670),(1539,990912328505090187),(1540,8265082710607321956496),(1541,986406526565638286),(1542,9298023808193931870364),(1543,70730204160225930347012234),(1544,130304208887976),(1545,1544752266454679566),(1546,1080994218401956011),(1547,5132043908952961355352514464432300),(1548,968376734960574611),(1549,986402131404865678),(1550,986376289995858059),(1551,1058470171944542378),(1552,72543814313632103021019278),(1553,279794095989347741577211330592),(1554,1292638650198589472),(1555,1135039063399170237),(1556,34154552751084675411476494),(1557,1917114),(1558,986404327542382734),(1559,990912328974688403),(1560,117659959222411),(1561,1117025214175879373),(1562,824246153319137418),(1563,1089992620221554834),(1564,8486511180284925698087),(1565,9335146996416699236506),(1566,8302030247448095752349),(1567,8929070911222122463402),(1568,1049465171377447046),(1569,1035947225669755014),(1570,138553498427488),(1571,129207784546474),(1572,927828394320977935),(1573,138553499271264),(1574,12322888959833724805134),(1575,13577312602188029632529),(1576,138554573013104),(1577,138553096405056),(1578,8302021239699354034383),(1579,12617969311018801094687),(1580,138553901924454),(1581,76473413397078220452782240),(1582,1058469622188712090),(1583,7600896314770914394139),(1584,8855274911783164182555),(1585,12987070831177165439005),(1586,1085496717980688557),(1587,2064602),(1588,79172421296209),(1589,26296202859679909463449614),(1590,138553096126494),(1591,12322934001327489499150),(1592,827016490278240978391219650574),(1593,8855365002462174257199),(1594,1139544860908789941),(1595,279805884750272098667825020966),(1596,7600923336362504347663),(1597,788217906391597191),(1598,1058449279075737739),(1599,846779546095444138),(1600,9150670557278186635437),(1602,69520872336584250657857686),(1603,864791740279365696),(1604,986399381686542483),(1605,2064499),(1606,129205167022126),(1607,1094480267869478976),(1608,102816753819818),(1609,101716571013289),(1610,1103515514066919578),(1611,9335142475223409205418),(1612,9003105606939358675099),(1613,9335169526511208620205),(1614,1139539913509134509),(1615,1139539913509036205),(1616,842269349196808334),(1617,833262149740863630),(1618,1135026963334570077),(1619,7896075758342134489233),(1620,2064626),(1621,1085495068646342832),(1622,29319845682389375690997777),(1623,1139543212648366256),(1624,968361891486474387),(1625,968370137823658119),(1626,7932816108707785031814),(1627,1067476821309317323),(1628,1058469622188810455),(1629,986391685037899935),(1630,968383331963191431),(1631,73146948904731627220058258),(1632,510083890325488161882828259462),(1633,510085402036187522577743298694),(1634,8043483056850581823504),(1635,57128054056024804384047118),(1636,1139547611231781052),(1637,9335169526511208628397),(1638,7600878270131204579382),(1639,138554707279968),(1640,9335151511563211866284),(1641,626471413208682846405227020459),(1642,9298167906338033598497),(1643,1139513522210095274),(1644,9335115467920034455733),(1645,1058470170803527855),(1646,842274846889312426),(1647,9335169526508725649581),(1648,1121502421430042769),(1649,788223404620783751),(1650,96768768532615),(1651,1089986572102099103),(1652,132503232192558),(1653,1139540462124204220),(1654,8486430102296889712670),(1655,8486322025807008301102),(1656,12987016787981905813536),(1657,13577348635934797389872),(1658,720663361889624199),(1659,1139531114798727325),(1660,1139516821147680944),(1661,1139547610761617589),(1662,9335174003719671251113),(1663,1085491220020134100),(1664,1139544862318485692),(1665,8782877617357913024864466516492302),(1666,1058466322848006215),(1667,132505379938449),(1668,990912328639144093),(1669,1139544860908757149),(1670,1117024664621359272),(1671,1058466322579603590),(1672,255041945181199821217651351566),(1673,1058466322915647630),(1674,138550948642846),(1675,704566),(1676,72543260834744847966658703),(1677,136354474958935),(1678,91268994965550),(1679,1080981022584717456),(1680,136354475982937),(1681,1914087023150120998),(1682,123709823844433),(1683,8929210537655454359691),(1684,8634058125027780444298),(1685,6936818041062713122950),(1686,8855364996965891448886),(1687,1013430323420307610),(1688,1013428127618662560),(1689,12987016787981637378080),(1690,837756402579759239),(1691,752189109372567687),(1692,120406858768467),(1693,1058466322848104590),(1694,9150454358654328373421),(1695,9298086833846011830353),(1696,463043376060961994285355622414),(1697,8670983143871089336523),(1698,9335147004664445804751),(1699,981899631557959818),(1700,9298194954321929101383),(1701,133055940870240),(1702,986391685037818015),(1703,70730646913613844503167147),(1704,10588822942266880737311),(1705,9298276032309361516649),(1706,8855450582408893153424),(1707,1058466873409658961),(1708,76473450479738993033724076),(1709,1139544311622803643),(1710,9298240006267967209642),(1711,6789226075725204021383),(1712,8671005660219421343883),(1713,8043492070650799120522),(1714,7600770212331275804806),(1715,96720965439677298989531168),(1716,8633923006042299809964),(1717,1058470171138973835),(1718,1917111),(1719,9335115474518849102011),(1720,9335137998014611202235),(1721,1139543211641364653),(1722,9335169527061702738093),(1723,1139540463198101692),(1724,1013431426757615773),(1725,138555110080632),(1726,8855473062466562695215),(1727,13872496542763753201720),(1728,1058449279075877039),(1729,1058466323049701515),(1730,85771571175457),(1731,8080516178031825715357),(1732,8670811983992216232071),(1733,824246703410618513),(1734,128652525150224),(1735,279803768429039432424491483185),(1736,9335169527061367193780),(1737,1117014218187128993),(1738,5132063722038993922395282962063532),(1739,66800641758581733673123996),(1740,9335137998014544224463),(1741,1013430327178821832),(1742,9298240006267967250602),(1743,76473450479735145682534568),(1744,13208413754460270772262),(1745,1040437628540108969),(1746,8080516174183870578843),(1747,71335294263840300300902575),(1748,8671010152272834715817),(1749,1139513522210095258),(1750,1094495120404078731),(1751,19647258430254539801411598),(1752,846779546028318867),(1753,8486430115490425069607),(1754,981870484633411611),(1755,15704998003),(1756,1058470171944542347),(1757,117659958239255),(1758,100061396852759),(1759,626465367804920604102992543777),(1760,14508844018487257410519057),(1761,79167991570447),(1762,255032272593907155633241767950),(1763,9150620988537844391975),(1764,1085481323140030609),(1765,1058466322848489614),(1766,23879015370789649801011222),(1767,100949106358957323512569887),(1768,11437373169657520111647),(1769,6125438744705404038538038238920710),(1770,1139516820207952017),(1771,11806425149670160719904),(1772,11437247068317056942099),(1773,8265069139324829949967),(1774,2398328957001978265617),(1775,1013430875927601309),(1776,869298093920878737),(1777,1085463728873529489),(1778,1013430876934512799),(1779,93469830922286),(1780,932341891634372743),(1781,1013416029702013070),(1782,810745251451207825),(1783,98967926202513),(1784,69520134529876093897367686),(1785,788217906391629969),(1786,87421711687819),(1787,1058466322915647623),(1788,1058448728514699406),(1789,604188190085763263703031169171),(1790,1085496716705767594),(1791,1013428674152865937),(1792,932332544376094855),(1793,1013430325634900122),(1794,10588940058399664103456),(1795,8486515704233438339277),(1796,11437733493362508881970),(1797,9335137998015349260457),(1798,968387730009702535),(1799,8597218666330316988586),(1800,15237276345301798739990),(1801,1013430876934668495),(1802,1058470171273437386),(1803,1085491219214500000),(1804,1121502422705283232),(1805,1139513521471742109),(1806,1139544311153205436),(1807,1139543212648169648),(1808,136905037275306),(1809,1085495068646301872),(1810,1139543211977146528),(1811,14508844018487257410486286),(1812,1785971),(1813,129206173704365),(1814,139104060121269),(1815,8043586647342552670351),(1816,1139543212715114672),(1817,1085497268072161425),(1818,8892344070006086434985),(1819,16913350874),(1820,9150404801458388541468),(1821,8670811988390866698375),(1822,871584749912597875665628561425),(1823,76169411027718040785748122),(1824,5350195369497797992497),(1825,932341891634348167),(1826,76473266012298258220015771),(1827,9335169527061703041229),(1828,11806208971389213605905),(1829,131945757810735),(1830,138554170409056),(1831,138554170064950),(1832,1121528812259319953),(1833,136351656190009),(1834,136352327213111),(1835,117659959279639),(1836,10551893420373096783894),(1837,9335119933581074186256),(1838,128655343878160),(1839,4192962067565624963148821678747610063980158991),(1840,4908922536848503224489126426689708),(1841,711654512695713825),(1842,23878683284360327426474001),(1843,9150404794861318774800),(1844,792356585258722879859044245536),(1845,9297807599670978142223),(1846,869298094189404320),(1847,279803768724178326555694850080),(1848,1837521980522823709),(1849,1585388571379499040),(1850,16913416378),(1851,14314966168712985772061),(1852,138554572750960),(1853,6863008500583537827867),(1854,123155906691105),(1855,34456636623030741790441478),(1856,138549069242398),(1857,8376917447770257617167462351634511),(1858,138554573144176),(1859,113643491624268673533354039),(1860,1094478076094881946),(1861,9150512902143969075257),(1862,8265069192108703334433),(1863,9298244509318241558704),(1864,132506990280785),(1865,1396214294466838550),(1866,93698687838172068329078806),(1867,8892393606853006991505),(1868,8265123235304366096417),(1869,128105185681579),(1870,138555109621880),(1871,128105521250476),(1872,1139543762806513837),(1873,9150512881256066572303),(1874,136355146842232),(1875,8892195431967533416464),(1876,9335151511563211907253),(1877,136355147104376),(1878,128658297274470),(1879,132503030833198),(1880,128655344189494),(1881,1080963428250927248),(1882,138553096011792),(1883,5131991910937064201547978931167246),(1884,138553499009120),(1885,869297544030847121),(1886,9335137974922652352681),(1887,1139543209829400749),(1888,133053457621147),(1889,1523803),(1890,1786042),(1891,119859251167286),(1892,1917146),(1893,86871888371745),(1894,623995230898868868974619549850),(1895,8855473044873370263623),(1896,79170139185167),(1897,119859250855952),(1898,8486367031562886520896),(1899,1523837),(1900,2064570),(1901,9298275991627162722397),(1902,79169199546399),(1903,1523895),(1904,1982650),(1905,113252852031503),(1906,1917053),(1907,2064618),(1908,95662813470735),(1909,626471412618535671879473528988),(1910,1121520016233603229),(1911,1058470170803527819),(1912,119860593377358),(1913,9298244509318174482601),(1914,8855504605810728960144),(1915,138555109884024),(1916,105563720744993),(1917,1013428676904624273),(1918,7600923336367873310753),(1919,16926990787607296603275286),(1920,1139543212648112304),(1921,138552827338838),(1922,1058448728581857422),(1923,1917043),(1924,14508844000472858901004305),(1925,986394431937814670),(1926,8855364983771751915550),(1927,123158188392481),(1928,128657894621280),(1929,886434587192676242981432901662),(1930,869298093920854161),(1931,26297162157928485549760526),(1932,11807033199941621514272),(1933,11807033205447031390240),(1934,34155991682700714220716049),(1935,8486322008206566809616),(1936,8965964399368870363290),(1937,1085463728806281351),(1938,1058467422225785007),(1939,86866720579599),(1940,8855473083357954695207),(1941,72544035498842526474166311),(1942,128658296324187),(1943,1013428676904345745),(1944,126449676312647),(1945,9150593953745940783137),(1946,76473708761182573486997692),(1947,1121528814205796521),(1948,4868332949770555592031013840355358),(1949,132504104607790),(1950,1085496716772851885),(1951,12618036865013211848726),(1952,1932097572630626336),(1953,14508844018487257410486289),(1954,842273747041968275),(1955,70730241049186287272222858),(1956,8302030242499689455758),(1957,132503030800430),(1958,995415378242396298),(1959,846779545692659846),(1960,123159932985440),(1961,86446092128651529427345434),(1962,93469629595694),(1963,73450582456313818746601626),(1964,1013430876665798801),(1965,138555110015096),(1966,1139534415279661201),(1967,1139534415279677585),(1968,1058448727910498350),(1969,1139534415279677597),(1970,76473598080715931871019216),(1972,1121528812326690992),(1973,42041298039091981039655947453574930446),(1974,72844864978737964850069660),(1975,139104463102173),(1976,1062978719843836079),(1977,138553901662310),(1978,12987052816778924843040),(1979,932341340871843987),(1980,626459019985033346628990541982),(1981,113813212414094),(1982,936862535235526801),(1983,1540347076943732806),(1984,133053457735851),(1985,8080525187430506422427),(1986,463043376061025054576750100511),(1987,1139531116678127770),(1988,1121528812326486185),(1989,33618462758565869366754145803688131229328651911200),(1990,8080516178032161185927),(1991,6936818032266620067982),(1992,11806699895636045004832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546950,get4 s2546950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2444c849113b9 0x18bc61546dd8952 0x173412c8ea88c5f 0xd4410386a51ad2) (w 0x1dd4615831d068a 0x356c64c48999dce 0x232e18e830313aa 0xc2641c4910e01)) (q (w 0x12e47644c9981c6 0x2e9c2854d5b95e6 0x61c65588d10af2 0x356c6f48bed162e) (w 0x94467c81cd03b6 0x2aec1058c111ad2 0xc741a288990c5e 0x16ac2e585c90b9a))) (q (q (w 0x1dd477384731196 0x61c26c8ec8974f 0x13643f94bed97da 0x30460958091030e) (w 0x46475587011e21 0x1dc0c18d1b001a 0x7341178bed1822 0x65c1288cf9058e)) (q (w 0x14431781691ad2 0x17242e685bf068a 0x4ac26287751196 0xc741818ba71132) (w 0xb9447a48999dce 0x17342e488990322 0x3b9c6b687751196 0xabc3a948999856)))) (q (q (q (w 0x1a64074896891eb 0x315c06a86c9144a 0x31c46eb8c8e974f 0x179c1ed806d1b9a) (w 0x1cec6f68f8297db 0xc2c192880d17da 0x266c31c839f0792 0x1ad42f384e11692)) (q (w 0x50432c86910cbe 0x2ae43904c1181d2 0x3e0c11983410f8a 0x1a446088bed0e76) (w 0x50432f86590d6a 0x18e4185839f01d2 0xf2440684e11692 0x3ba25f6c5e71336))) (q (q (w 0xd9438e8f6b19c6 0x1e5c0cb800d1572 0x20345f680d50f36 0xe7c1e4832505fa) (w 0x13845a4899b0c72 0x3a42f385f506be 0x24fa1e4c1190236 0x17ec11985350a6e)) (q (w 0x1efc3fe86610686 0x211c34886cf1eea 0x1cf4538865d0cb2 0x28c4262862b09b2) (w 0x5a46b683c906b2 0x17342df83db1132 0x3a42f38ee70b96 0x17d4239853b192a))))) (q (q (q (q (w 0x1ce4615877511ea 0x26343b643c98c5e 0xe2414b853889c3 0x1a442fd85fd067e) (w 0x196411a823d108e 0x39644948c6b0cba 0x14e249fc0d500da 0x35436e4235846a)) (q (w 0x22b47ba45398f1a 0x1dc43bc833f0dbb 0x2fb606a8f3e931b 0x22ac7ba87950ffa) (w 0x304634886970d82 0x2634608833f0a71 0xc0a29cc4c50bea 0x1dd42f385390616))) (q (q (w 0x18bc30f81691ada 0x10c447a8c2b1132 0x3b9c26c8473017e 0x35b45f283c90962) (w 0x14e647a85f51132 0xcfc10082a10d51 0x66c0368929127e 0x396432c869111b2)) (q (w 0x397c5ba419b81aa 0x198c34586ff0543 0x11dc51286c90d82 0x19bc1b281a48d53) (w 0x191c0c68dd108f6 0x2c434086830d82 0xc2c19f89a50d22 0xf403480e90606)))) (q (q (q (w 0xbac72c8b7514e2 0x19c40d2406981aa 0x7041af83b90336 0x11ec1a1801b06ca) (w 0x22dc46e86911ba2 0x354034865d0cb2 0x1d045d38493091a 0x30ac44c81690b32)) (q (w 0xf2421e843111ea 0x6e6b6873d0eea 0x27c2058cd6d0e79 0xf2477387750b56) (w 0x6e00d83590a72 0x6361b285e70ff9 0x11ec364866300d1 0x6c67f87bf031a))) (q (q (w 0x30ac44c81690b32 0x1dd41e4843d0862 0x122c05880d50a72 0x35435488f50922) (w 0x5a43ba85990162 0x10c447a8c2b05d6 0x2f9431787390792 0x23d42fa88991ada)) (q (w 0x2744204850a8037 0x2c644c874080d3 0x20ea0c6c36f07dd 0x1ca4124864f0bce) (w 0x1eac0c683f310d2 0x1dd45ba805d137a 0x124444c866102d2 0x23d42fa8d6d0f22)))))) (q (q (q (q (q (w 0x1a444b4419b88e6 0xeb4006819b0cb2 0x12f425f8c3b087a 0x1a7405881691192) (w 0x122c03486611856 0x124444c87751dce 0x66e47a85f51ada 0x11ea0d2c52106cd)) (q (w 0xa04059c1a50166 0x1a7c37d867d08ae 0x7040c7864b0c86 0xcfc1a182970622) (w 0x3c42388dd0d22 0x343b1865d0cb2 0x4345388a571dfe 0x3540cd80e90236))) (q (q (w 0x35b403487910cc2 0x3b9c30f81690b32 0x17d4175889908e6 0x124424580b10036) (w 0x30ac34e88f50926 0x3e00d87430eea 0x1dd42e5843d0a75 0x23d42fa84731dce)) (q (w 0x12f40748f528337 0x10c46dd8476834b 0x11cc5688989034a 0x5a46b6800f17ca) (w 0x17d444c862f1dce 0x14ea007c0b111ea 0x1dd425884b5192a 0x11cc2fa800f1856)))) (q (q (q (w 0xc3c73b41a591ea 0x3b416a863f0482 0x50c38e80d3019a 0x2e0402e8b61028a) (w 0x1a6433181a51052 0x1d644748f750db2 0x35b43ba878f0f2a 0x6c47a8c2b02d2)) (q (w 0x139426c84c50162 0xa82069cee7001e 0x289436486630d16 0x16fc29d843118ae) (w 0x5a43ba85990bfa 0x17d461582eb08e6 0x2c406982cf01aa 0x5473f40ed91ea))) (q (q (w 0x29c45418479007a 0x1a2c360833f16ea 0x1c2437f86990cc6 0x5a43ba859901da) (w 0xb3c06a8c2b05d6 0x5647a80b101a6 0xc3c01e80130d01 0x2dd45388dd11506)) (q (w 0x1a64331868b067e 0x12c4582853a8027 0x29c402e80e91052 0x11cc0b4877516ea) (w 0x23a406985f51856 0x3b60078ee711ea 0x115c14080030165 0x190c34f86fb0cfa))))) (q (q (q (q (w 0xa5c188818f0c96 0x2a0c19f83430382 0x196445b86911ba2 0x3b416780d50cba) (w 0x1d8c00986c90e12 0x166400a84910926 0xbac30f81690eea 0x139426c801b1856)) (q (w 0x34c1678ee7001e 0x1b62001c8f50162 0x1f443af8f750026 0x139406982cf0006) (w 0x2c400784c509b2 0x3b9c0b487750b32 0x6c47a8c2b05d6 0x3e46a888c8007))) (q (q (w 0xc3c14c8521067e 0x10c457885c70032 0x14ec33286bd0df2 0x16fc33486a109a6) (w 0x17f41e0845b070e 0x1c247ba85050bfe 0x1dd42cc86c90db2 0x11cc773861f02d2)) (q (w 0x1db400d84a90bea 0x226400184e10ee2 0x23d42488d6d0c5e 0x1aec72484068027) (w 0x39c41ab82430c96 0x203200ac4cd0782 0xe04201877f0bce 0x3dd428283f3002a)))) (q (q (q (w 0x223200ac4910bea 0x6406785210c8a 0x286c218838308ee 0x16fc325853b0d56) (w 0x211c2ff85fd038e 0x5436786d10d82 0x11cc7738775061e 0x66c2fa8c2b05d6)) (q (w 0x1a2c248801b0eda 0x1a6419f83430402 0xc27087710026 0x35b4317889911ea) (w 0x2d84432401382d2 0x381c1af8185071a 0x234434e88630bce 0x4c3bc84d900d2))) (q (q (w 0xc3b98b0b0eae 0x3b9c3ba801b0336 0x30ac44c862f08e6 0x8ec6e040039d92) (w 0x20a45cc83ec8027 0x662f48744802b 0x12fa00dc7750006 0x2c626c8523196e)) (q (w 0x2272059c1810a19 0x11d2069c11702f6 0xca45d640ed9e62 0x63e030871482d3) (w 0x1e120cdc1a70e75 0x193462641a59cd6 0x143a041a786ca 0x71e76587488383))))))) (q (q (q (q (q (q (w 0x65a100c9811bf1 0x8045f5424195be 0x8b66ce822c8403 0xb642ca8e9b0b21) (w 0x1e82140cc470ada 0xb563c982a18c1a 0x1ffa16cc60f0f49 0x2c04841e783ce)) (q (w 0xa5434043578012 0x1f2214ac2bd0576 0x13843c143679e66 0xe0e5b1878a8703) (w 0x1e6c3e282cf1039 0xee61408acc870f 0x1d021e0c6911e35 0xb643ee43c99c96))) (q (q (w 0x101e6ed877885b3 0x1f5a204c0170d71 0x252a22bc77f00da 0xa8662c819f0542) (w 0xc2222dc5cd1a15 0x133608c828d1bf6 0x134e0cf8f2d1295 0x2efa290c2cf1349)) (q (w 0xe5c00d828b09a6 0x1a0c56744d390fa 0x130a291c88d059e 0x1b3229cc4bf186e) (w 0x1f5a2e3c6eb021e 0x3543bd45f59d9e 0x18543ce462f8f2e 0x27343d1463f8f16)))) (q (q (q (w 0xf161e287a08c87 0x19163e283fb0f71 0x1cd2323c2551f11 0x3b82325c71f0c1e) (w 0x3334317464d8bbe 0x33b423b847518ae 0x33cc3ed466f88ea 0x19c62c283fb0fa6)) (q (w 0x19f669988eb163d 0x492340c64d10b5 0x124400c4125870a 0xe1618e89c68033) (w 0x10a234fc10d1a5d 0x2792214c41d084e 0x1a862778f5d1412 0x34c44f484170851))) (q (q (w 0xe8c6cd44299566 0x1aae44b873a8d53 0x344235dc0050e79 0x24f235ec063047e) (w 0x260c40b46cd800e 0x1f2237cc7c30f32 0x1bee3e287c11742 0xe5a3abccc90ea1)) (q (w 0x834108875f9992 0x21323c5cbf109b2 0x38bc180479d859e 0x13c7a647ab860a) (w 0x3c4079875a902f 0x27f2078cdb50f52 0x65419683510f16 0xdc05340f3800a))))) (q (q (q (q (w 0x27647c8403784c6 0x1cea053c7410e9e 0xcbc4fe475b97f2 0x10923d4c0050f17) (w 0x1c9a212c56b151e 0x1e4a3dec7bd02c6 0x360439d485b9cf6 0x225e6fc873a90cb)) (q (w 0x1dfc3c18ced1e25 0x235617f801a9133 0x1dd2475c23d0b09 0x23d62f58f6f166e) (w 0x144249fcf430e71 0x27a24b4cd0d10c2 0xab463a4983956a 0x140c09285009313))) (q (q (w 0x1a443678341067e 0xc3432d86590cae 0xc1414386a4824b 0x33c6ec46578606) (w 0x136465c850a819f 0x1dd4143801a8cb7 0x113e1ae844e931b 0x271e1af89711ed1)) (q (w 0xa02278c4f11c39 0x5b43a042818cd6 0x1de20b6c7370e92 0x1b324e6c79514ae) (w 0x2341188875005e 0x2d6c1c9835e8d9b 0x279644d87c48727 0x1cea50dca2f0ac9)))) (q (q (q (w 0x28dc1354ab5844a 0x28f47ab4acf9c3e 0x22c39d4ad1910a 0x2c1644281c495e3) (w 0x11602283bb1699 0xeee29a853713c9 0x27962b58add1599 0x2b3620b84150f11)) (q (w 0x2fa25a6c3171d11 0x21b42b24b61862e 0x58c3bf486d8aba 0x1d02397c7c50e5e) (w 0xbc3204b639dba 0x40c67a8a149733 0x34d4271883c942b 0x138e1ad8d3b087a))) (q (q (w 0x38ea5d0c0db1c01 0x2e9e2f587750116 0x6725d0c1171741 0x198c10d8141019a) (w 0x19418783110ca6 0x16146a089370dee 0x182439a8e5b0e36 0x1c9439887170e56)) (q (w 0xbfc00985670e76 0x146c2ae856503c2 0xfcc07485510e76 0x14e40868e630d36) (w 0x2d945b540138756 0x1746e58015085e 0x1e146cc877f10da 0x1c643c0823b0c12)))))) (q (q (q (q (q (w 0x146c5cb855d0026 0x14e434d83f30bde 0x2e9c39d8d6d0756 0x2e842f581c1000a) (w 0x23a45b286368027 0x15945aa801505fa 0x14e428d84190aba 0xeac2f78d131b96)) (q (w 0x1d92066c0790bd6 0x1dd20cec8110626 0x4c2f58009019a 0x1dda009ca270012) (w 0x2e543fe40cd8f7a 0x1ce210dc7e3101e 0x24fc38a430f96c6 0x194e47c87488623))) (q (q (w 0x85234dc02512c9 0x8561a1833f0466 0xc2c2b3815b126d 0x92431b86331186) (w 0x20f40d6846116b6 0xfcc29e841711a2 0x2d1c19a41ad872e 0x17c400947178c6e)) (q (w 0x17c469340139dbe 0x1cc67a2800c8e37 0x1cc417e8af70985 0xe5c1d580130e36) (w 0x32398c5eb0eea 0x199c39888410026 0x17ac1cb87750e62 0x3408c868c8ccf)))) (q (q (q (w 0x136c0838cce8d1b 0x18c419b8d7b0bde 0x1f642f289990aba 0x7ac00284bf128a) (w 0x199c38d868d03de 0x1dd400983970756 0x17ac1cb8b770bd6 0x17bc083455d8026)) (q (w 0x345ef853d1a96 0x1dd41cb881b0756 0x17ac2ae864d0026 0x199e2ae8ec48a7b) (w 0x372c02585ed0a71 0x275a346c3ad0016 0x1cec0d688eb1042 0x159c2eb874506c2))) (q (q (w 0x36642f6897d1246 0x14402586a707e6 0x23a421884bf180e 0x36e428d868d1336) (w 0x143ba8e750c86 0x14f41d6855d0c9a 0x15820d6c6670bd6 0x19b229ec3af0f8e)) (q (w 0x3ae205bc0bb016e 0x2146f8455d9626 0x93c11545d7800e 0x2f42321c1b103ca) (w 0x2782333c1c5181a 0x17478b468d8326 0x7742a746a786c2 0x22b469941dd8736))))) (q (q (q (q (w 0x1bcc2af439b90de 0x3fc03781508a9f 0x26bc0f68bc681ff 0x369c0fa41519a56) (w 0xe942b68f3d0b2a 0x3fa0fac40b1bfa 0x2d8428d40ff82e2 0x3c1412c88f1045a)) (q (w 0x2b5474f422d83de 0x10a21d2c35311ca 0x15c31e442982fe 0x2acc20e86a1026e) (w 0x3202bc4ef0a1e 0x4de3738df51962 0x7bc2a78d9d1b01 0x1dd433683968a9f))) (q (q (w 0x18f62488c628abf 0x1a92350c3f31bed 0x8fc7a146f39c32 0x1cc66dc89d28e37) (w 0x11e2324c4e50c91 0x29fa3c0c3650922 0x130c25e839f098a 0x1b3c73984b88f7b)) (q (w 0x50c5548659073e 0x35d23e3c7bd01d2 0x316a40dcacf0086 0x7bc66d893b1ef2) (w 0x2bcc31c4821800a 0xac01286ea90db 0x23c60f78a4491d7 0x13ca47cca791315)))) (q (q (q (w 0x23d464b49239e02 0x2f4473a48f583ca 0x6cc08349378eea 0x14ac1f741078362) (w 0x41d041b3845e 0x1994356836915c6 0x133c2b48669165a 0x14142818a5d092a)) (q (w 0x1a5c38989351156 0x61fd86910d2a 0x1dd40d6883f0cd9 0x248c70f4369872e) (w 0x6ce0d985968743 0x1b3c23c89530a09 0x133e32e865911ba 0x65a295c1b51b11))) (q (q (w 0xc7441045699c16 0x153c73a466582f6 0x383a334c39710c6 0xd6455346ad8b16) (w 0x254e26c84be927f 0x27447b2846b0ba9 0x2da465445d5882a 0x127424c849b0bd2)) (q (w 0x231c3818c668933 0x266624c8ee492cb 0x127405884411805 0xbec31c40b18936) (w 0xa2c1fc80b11692 0x6c7648c2b131a 0x126c463849913d2 0x12643ba89990eaa)))))))) (q (q (q (q (q (q (q (w 0xa2e2f487508163 0x33fa1fcc5e91951 0x17a41fc80b11ede 0x126e2f483968933) (w 0x18424d84391d6d 0xd6c712815b0e72 0x1c544e8874307e6 0x1264273850b084e)) (q (w 0x2f5224ec0b107f2 0x344158adb1e46 0x25b451885e30296 0x10e47c38921087e) (w 0xd6c2f4851b1c4a 0x126427389d106ba 0xe5c24e80b107f2 0x345a24cc5ed0bd2))) (q (q (w 0x2046f8449d88e6 0x136461744e7800e 0x1d443048755072e 0x139c659800d0bd2) (w 0x127624e82b50bda 0x1274273c1170935 0x67c72a88ce893b 0x1cf42f6874b0bc6)) (q (w 0x5640ad805d0be2 0x12643a784e702a6 0x254424e873b0e82 0xc2445b8e929057) (w 0x1d2c0cf821f0cea 0x80c76446758e7a 0x19d44a8cb0f13b6 0x13c02680c901be)))) (q (q (q (w 0x8f40aa815300ba 0x1d3c3a0849d0e76 0x20ac089800b0932 0x1d2c185876a81bf) (w 0x1cf43a08951060a 0x17c40ad8741047a 0x2c02e804f009a 0x17a458746758226)) (q (w 0xebc764476b8016 0x36b43ba43af875a 0x222c3b581f31d92 0x1c08980df0cea) (w 0x1d3c24e873b1056 0x34ec3a140df8932 0x19d64868750893b 0x37c3b5c5e91dc1))) (q (q (w 0x1cfc086839681bf 0x20ae2f487510c2a 0x196434880a70ee9 0x193c10c859a9117) (w 0x196c05383f30d32 0x50c3ba83971952 0x1cfc4158ef91116 0x1ce43a080e90c2a)) (q (w 0x39542f4875101be 0x1d4c29b84731a2e 0x1d3c2f6874b0bc6 0x2c444bc40a78932) (w 0x13647c38c2f097e 0x17c43ba83971952 0x3b8405385e30bd2 0x13bc28640a78bd2))))) (q (q (q (q (w 0x17ec19d858681bf 0xcee475873a8433 0x196a415c5e90ee9 0x184c33d874707e6) (w 0x1cec02f823f033e 0x1439e831d1042 0x1d445178139014e 0x17b43a585370bd2)) (q (w 0x20ac24c874f0ea6 0x143232dc5e91952 0x2c40c18efb12ca 0x316c60b467b814e) (w 0xfe418e80f313fa 0x1ce40bd850d0a22 0x2c433d87150cb6 0x178c05380050932))) (q (q (w 0x282c25240b18ed6 0x1d42079c56b162a 0x30c407f44998bce 0x3b145d98c6681ff) (w 0x5b43a487f702b6 0x338c39d465b8672 0x20862ef87508cf7 0x2d4a32dc4a90cb5)) (q (w 0x5b432d87470206 0x208c3a487f70672 0x24367a3800c9117 0x24343a88ad11db1) (w 0x6ec3aa888b0c12 0x3fc50a800d0176 0x56c0a988231b16 0x5b43a487f70206)))) (q (q (q (w 0x4dc32d87470672 0xce441187f702da 0x4ca07fc74902b6 0x98c560413389ca) (w 0x2dec1a88637055a 0xfe40ad84e5065e 0x56c3a481370e72 0x32a209bc0ff0e82)) (q (w 0x11c027813313b6 0x24447858103001a 0x1d0409b8e7d142a 0x32099c15b01fe) (w 0x5ac60e86e71222 0x1d240ad81331d96 0x5540898ec48267 0x1be373800d00de))) (q (q (w 0x3b2c0378c191d89 0x1be099874902b6 0x13ec09bcec1030d 0x1eac297823087f3) (w 0x1d2450f817b0cca 0xc044ea812b07f2 0xc745e881ef11e2 0x9440cb8c5b04ae)) (q (w 0xfe63ba82590496 0x1dd232dcd9519a1 0xfe618e83f91b02 0x52c043888511ed) (w 0x360446a8c7e8ccb 0xd6453946e7863a 0x9dc01447ab8af2 0xb1c02e86e711ee)))))) (q (q (q (q (q (w 0xd343a2835102b6 0x17a62f48005063a 0xbfc0cb85cd1195 0x17a2373ca17039a) (w 0x7b4373822f0cca 0xd441a687b318fe 0x1843c745e9863a 0x1843ed46658e3a)) (q (w 0x16cc4ea46e78e66 0x173466947f7817e 0x944125819716c2 0xfe418e85e904b2) (w 0x1fd438d872684a3 0x3e0464b43f98eee 0x172469e45e9800a 0xc740028895040e))) (q (q (w 0xd4446689fc8b93 0x65418e8005069e 0x11a477a8d3c8e37 0x64418e80051576) (w 0x3b246cb83ce88d3 0x60c23484d90256 0x172450383010e36 0xf3e2f48251063a)) (q (w 0xf3c0f182e716a1 0x5ec38d42e7800a 0x38f440242e785ce 0x158c76443cf8e66) (w 0x61c65d84f50796 0x18d409585cb0b62 0x3afc12e821108d2 0x1c6c173825119f2)))) (q (q (q (w 0x17a42e48301140e 0x177c172425d863a 0x6540c885e904ba 0x13941cb425d800a) (w 0x184c1fc42e5830e 0x1d440f182e509b2 0x784128873b1cae 0x9740cb8cfd04c6)) (q (w 0x1449d86a502b6 0xb962e8831d0bbe 0xa442ac8c89072d 0x181400285df1276) (w 0xc7412e82e519a2 0xc400642e783c6 0x2dcc1bdc37b07f3 0x7cc17f853907da))) (q (q (w 0x1592234c0e30ab2 0x17840dc84691ef2 0x5f404e80970136 0x33e41a78ef50306) (w 0xb9c0c982a3050a 0x94400289970bbe 0x9741728cd10c0a 0x312173c1e3063a)) (q (w 0xaca05ac46d016a 0x141c0c340c585be 0x74c0eb82630c0e 0x2d4062819719fa) (w 0xc0c18086f30256 0x97418e82e505ce 0x75c23286068567 0x65c4ae8cfd03a6))))) (q (q (q (q (w 0x2d437980c502f6 0x5cc18183011476 0x2f1477540b5863a 0x75c2ac817b0c0e) (w 0x20fc3528cfd03a6 0x5cc00281971276 0x78c18e8cd10c0a 0xd3c0bb8ef4818b)) (q (w 0x3140c982a319f2 0x78c18e8605016a 0x3163368cc2816b 0x7e40628add09e9) (w 0x20fc17f80090016 0xdea062c46b137e 0x5245b985e116be 0x28ec14e810f0296))) (q (q (w 0x5dc06283031ad2 0x33f40e581d502f6 0x11ac0cb893b0d4a 0x5cc05a85d10c56) (w 0xc7400289970566 0x2d62ef825d04a2 0x1a940b9817b026d 0xc0c0cb8cfd04c6)) (q (w 0x2d459d893b04ba 0x31618e85df000a 0x1a940ad81e10621 0x1cec18e8b3b1276) (w 0x9440628e57000a 0x98c11985df000a 0x2d459d819719fa 0x13041cb40c584ba)))) (q (q (q (w 0xbfc00581f90ab2 0x24ec06289bf107e 0x2d44ea8abb1676 0x94418e80050bbe) (w 0x3acc67c40b584ba 0xc74002893b187e 0x4de00289f6818b 0x370c14eca0d1255)) (q (w 0x22dc1638dd08567 0x35f432e834d033e 0x370c15981450466 0x1cec72b873d0e72) (w 0x1d1409b815b02f6 0x1405a8251063a 0x78445b8e948567 0x67c0a286550cba))) (q (q (w 0xc7435d874b1b86 0x395c128873b02b6 0x5ec39c800502f6 0xd3c38789fc85cb) (w 0xc7400282b305ca 0x17ca159c0b504a2 0x27f415682a31196 0xacc0c182e5869e)) (q (w 0xace05a831d000a 0x2d418e800505c9 0x173414388ca85cb 0x2d400285f305cf) (w 0xf5c41e85788623 0x13142558abb1296 0x11dc7ba87430fee 0x1b3c42c83051276))))))) (q (q (q (q (q (q (w 0x371c79481e111ba 0x389c32e86591872 0x97418e81451256 0xacc172815b1a42) (w 0x1cec39c8e570622 0x143a280b504a2 0x11dc25787f086f7 0x3a436089351a76)) (q (w 0x14040a086cf0da6 0x27542b384c5099e 0x34842f985ad0c0a 0x395c3a482e502b6) (w 0xdec036874300ba 0xacc128873b0e72 0xf5e0028745016a 0x3a45808b090985))) (q (q (w 0x3b2436c86630282 0x98c53444658a02 0xf4c1f5871506fe 0x15e41ac83cd07b2) (w 0x1a3c23284c51576 0x17c3a183d719a2 0xc741bd805d00da 0x65c172815b1a42)) (q (w 0xacc3a4825d0622 0x94439d87391cae 0x17ca188c005016a 0x1405a89d50b5a) (w 0x2a0c4c2879a86f7 0x1b64368868b108e 0xb1c1bd84c50a02 0xc741888233069a)))) (q (q (q (w 0x1d24172815b1a42 0x1d1405a87390566 0x17d2188c277000a 0x1fd21bdc74310b2) (w 0x20f43a5875310a6 0x12ac4ea85bf06f6 0x211c3678501098a 0x289432e86590862)) (q (w 0x35a4074814111c2 0x395c39c83110606 0x56c690825d063a 0x94439d874905ca) (w 0x143a280b50566 0x15645b98aba8623 0xfbc1f88f7b085e 0xc0c6b483010296))) (q (q (w 0xdee0bb831d02e6 0x24e4442808907dd 0x3b2463e85ad12ba 0x94412e837b072e) (w 0x5dc18e81730566 0x31a21bdc31105ca 0x21c428043d382ee 0x11e436086cf07a6)) (q (w 0x34841bd83611486 0x2d4159874902b6 0xb9418881730e8a 0xeac1d681f887a7) (w 0xf4c08b8cbb13ba 0x56c690825d063a 0xacc128874905ca 0xf4e1888745016a))))) (q (q (q (q (w 0x7e400680c10cd9 0x28ec65d8b911c02 0xa4c38a43d7822e 0x12ac39342938ea6) (w 0x22ac23a85011426 0xa4c37686f50d82 0xf5c1bd83610e9e 0x97418e83d30192)) (q (w 0x1cec3a4815b1a42 0x1d1405a82b304a2 0xdee172831102ee 0x1b4c49a82930e9d) (w 0x5dc1bd86e90a0a 0x348439d87490622 0xacc05a82e502b6 0x2ec41d0431184a2))) (q (q (w 0xf5c1cb8ec905ce 0x1b3c38983e10e86 0x56c12e831d0a0a 0x395c0bb87150192) (w 0xb94188873b0e96 0x1d1415980b51a42 0x3b221bdc251000a 0x17cc1738197146e)) (q (w 0xfcc1fe874307ae 0xc4412e871506f6 0xc740648251016a 0xb940028e5702ee) (w 0x1d221bdc2b30e92 0x131427f43d38566 0x165c2d683f313aa 0xd341d081db1ad2)))) (q (q (q (w 0x17cc173819704ca 0x974128831d000a 0x65c1638ebc87b3 0x17cc34582e70576) (w 0x56c12e83d90db2 0x1d2c0cf83d306f6 0x348417283110e76 0x94400282b3016a)) (q (w 0x3342159c0050e7a 0xc466b48b9b054e 0xdee08b8c890a71 0x1b1c23c836117f9) (w 0x35a413b82b90d12 0x16b432d43d39c16 0x1ce21eccd6919a2 0x9dc18180e914e2))) (q (q (w 0x1b24331868b0572 0x155c299836108f2 0xf642f38c3f17de 0xb1c0e681db07a6) (w 0x1418e8263069a 0xf6652d873883b7 0x1dca1f5ceff0e71 0x1694512442f9e72)) (q (w 0x28c02e842f1466 0x14d443081dd07d2 0xd841f581990a66 0x159c2b8805b07b2) (w 0x3a402885590aae 0xd2c4aa8c911c5a 0x5dc0be815b058e 0x3de2051c183032e)))))) (q (q (q (q (q (w 0xa1429c41dd8ab2 0x9740cb82e711ee 0xaf40cc83f88697 0xd8451288b70b4a) (w 0x4640a088e10cba 0xe5c1a580e90236 0x1d4469086bb0e8a 0x97405a819705ce)) (q (w 0xa9c57e84f48697 0x2aec31a8cd90796 0xd2a0eec31d03ba 0x33e404d8097194e) (w 0xc440ee87510146 0x76c0cb831d05ce 0x1aec0ad8d211cae 0x1d1412880b50566))) (q (q (w 0x5f40bb825d000a 0x26e0bb87390306 0x26c134870f0699 0x348472b81db032e) (w 0xc743a2818302ee 0x1405a825d04a2 0x26e0ad86bb0566 0x1c545cf805f1825)) (q (w 0x1cec43987390e8e 0x56c1288745030e 0x1d4405a8d210136 0x1cdc26487468147) (w 0x56c3a2874902e6 0x28c3a880b51a42 0x1564302417385ce 0x32ec1bd82a700aa)))) (q (q (q (w 0xb9c05181731476 0x15612e8251063a 0xd3416381cd07a5 0x1540cb82650a82) (w 0x974128831d0e8a 0x2d469082b30d76 0x382c2f3877480ab 0x28ec1cb40a384ca)) (q (w 0xb9c4c68d01054e 0x15472b80a3032e 0xacc002825d063a 0x34042ea8b2a80ab) (w 0x2d418e80f31ae2 0x28e15980550bce 0x1ce20b9c4d91559 0xe20e6c66316ea))) (q (q (w 0x1424463839d0042 0x1b2421a836117fa 0x162c0b98c49039a 0x364c26c85090c0a) (w 0x1c3c67c8241054e 0x26c0ad87450326 0x5ec72b873b0d76 0x179c7238751000a)) (q (w 0x35a405a80550566 0xc74128825d0146 0x179c0518d691cc2 0x974128831d000a) (w 0x35bc76440218566 0x334418885cb0f56 0x8405a825d063a 0x340c364403984a2))))) (q (q (q (q (w 0x155c2998361086a 0x9bc0e581d71b22 0x1560f087511d66 0x1541a682c70051) (w 0xa6062831d000a 0x18640148dc30e71 0xe42f380c505fe 0x2d412e874504ee)) (q (w 0x8404d815b0566 0x5ec72b82510e76 0x179c1cb4029800a 0x156458c40398566) (w 0x287c6b785d90ba6 0x179c01c831d09b2 0xc740148d690602 0xacc05a825d04a2))) (q (q (w 0x1402014c0210136 0x18d201cca13198a 0xdec56285591366 0x21cc0c381171476) (w 0xc7418880c5072e 0x26c05a825d04a2 0xacc2f380290042 0x14042ff88048043)) (q (w 0x14cc42386cf0a6a 0xd8432e86590332 0x71c52d8a711dfe 0x21cc51d8e570e72) (w 0xb1c35d82b30e8a 0xb742ab80e90546 0x32444aa805106a2 0xab44ea84c51c5a)))) (q (q (q (w 0x2d400289fd1a42 0x94418e8021069e 0x144fe82e7072e 0xa618e8021016a) (w 0x14cc77d836d06f9 0xacc3f981b7118e 0x14416e8557026e 0x13bc7168c9112aa)) (q (w 0x25a41568a1f13aa 0x27f4387835103a6 0xc74010834f000a 0x15601480b504a2) (w 0x6da04dcaf5118d 0x26c2998b791a6e 0xa44b48055021e 0x14416e89d50aae))) (q (q (w 0x1c3c15689551c5a 0xd444fe8c9103a6 0x2d41598021069e 0x86128831d000a) (w 0xa605e85ad137d 0xa3c05e80c10979 0x21f400d84d915be 0x30c4012809280ab)) (q (w 0x26e00289cb1bd6 0x1f6c7518d11101d 0x8fc6e240a38f3e 0x2d602f881f1022) (w 0x1d2a062c0b10e89 0x136425e413792b2 0x61e20a83ec82e7 0x6de0f1800519bd))))))))) (q (q (q (q (q (q (q (q (w 0x3120e6c5a71041 0x9a430841d381aa 0x76e2d4875083af 0x6820eecb070c65) (w 0x23b439d41a180c2 0xd441d28e8e84a3 0x9a61ff86bc84bb 0x7bc5e48df914c1)) (q (w 0x6c442877484df 0x1d42159c00b0012 0x182c3e142dd9712 0x71439d42e78f96) (w 0x352430588088623 0x71a1a5c7d506ca 0x4e40ad8b7f0656 0xdf607f87408657))) (q (q (w 0x27f21cbc4b30f89 0x3b443a1439d800a 0xf2e7938742874b 0xf2a1e9c5e30041) (w 0x1d421d2c3a502ee 0x17ac3a843d98882 0xa1e143875087d7 0x1d421fcc5cd0ea1)) (q (w 0x145c3a8442f8b7a 0x11064428750886b 0x1d42232c5990a39 0x16ec3a844698b62) (w 0x11d62da875088db 0x1d42255c5b70ea1 0x166414844af8b5e 0x12ce2e587508523)))) (q (q (q (w 0x1d4221dc43b0ea1 0x1664224443d887a 0x11362cc844c8893 0x1d42222c4450ea1) (w 0x16cc3a844c18b72 0x13fe2cc85f28993 0x1d42283c5ab0ea1 0x276c3a8428d851a)) (q (w 0x145e2cc89b88a13 0x1d4228dc5990a35 0x9cc3a8451d951e 0x14ce2cc897884e7) (w 0x2c622a0ca850ea1 0x2e043a845578b32 0x15e658187508ac7 0x2b922c5c5991635))) (q (q (w 0x2e343a845a58b32 0x16a659987508b4f 0x39a2d5cc3b0ea1 0x166422540e78b32) (w 0x16b62cc8cbe8897 0x35d22d7cc8f0ea1 0x16646c845b18b32 0xac62cc82b08b67)) (q (w 0x1d422dacdad0ea1 0x1a743a842038406 0x16e62cc85d88b6f 0x3a822ddcecd0ea1) (w 0x16645cb45bd8b32 0x172e2cc8b308b93 0x1d422e6c9310ea1 0x3c843a845d1962e))))) (q (q (q (q (w 0x17562cc896e8ba7 0x1d420e1c5990385 0x16642bd45d9940a 0x177e2cc8c3e8af7) (w 0x1d422f3c5991275 0x1664595453b8a76 0x17ae2cc89be8bd3 0x1d422f9ca4f0ea1)) (q (w 0x166458645f5992a 0x184e2cc8ce68c23 0x2c3a034c0690ea1 0x3d5c3a846198b32) (w 0x19562cc8c968c57 0x1d4229cc5990a71 0x5a43a84425884a 0x116e22d875082d3))) (q (q (w 0x18fa32bc6570ea1 0x643a8463f8b32 0x133626687508033 0x1d42278c4f10ea1) (w 0x2d843a8465b969a 0x1a762cc881a8d1f 0x20fa352cb050ea1 0x35143a846bb8b32)) (q (w 0x157e2cc855e8d7b 0x23d2271c4e30ea1 0x166449b46f38b32 0xda62cc83688deb) (w 0xdea334c5990cd1 0x2ebc3a8437b8b32 0x7760ee87508b33 0x1a02387ce670e41)))) (q (q (q (w 0x32ca38dcec7059e 0x146c35244e789ce 0x1ecc0cb89af1b52 0x1d460f788fd1792) (w 0x165c61785c109f1 0x5ec0068bf317d6 0x2f344d788f30bda 0x153c12c86271bc6)) (q (w 0x2c045e48751188e 0x139c0f78b2711fa 0x96412e4775800a 0x1eae046842a84bb) (w 0x2ac23bac7751055 0x250a3e1c10f09ce 0x84c33347f187b2 0x4b428d8f710c62))) (q (q (w 0x2f447148c2f0bda 0x139c60c82b30d4a 0x139c00687c30eea 0x240427381508fef) (w 0x21d20a8c7c30fee 0x7c6003808103e2 0x139e3f784910ff1 0x51a3e1c0051cad)) (q (w 0x13b42c147f791ae 0x100c6c744ed8b0a 0x208e1fd8a549037 0x20ae244844b0515) (w 0x155a0a7c14f0489 0x34ba122c4b908ba 0x5fc6ff41038206 0x40e0ba81028aaf)))))) (q (q (q (q (q (w 0x3bb45da8c3d0a19 0x6043c5483f8302 0x216618d86568f17 0x1e74755417d82fa) (w 0xff438748618c2e 0x124464188bf0c02 0x1efc330884c90e3 0x21c62c8853510e2)) (q (w 0x1ccc3ed83fd0145 0x146450e8871100a 0x2bac1198ae91386 0x10d621a800290e3) (w 0x395464140a38146 0x10d410d487388de 0x18c34b8d111156 0x198439487d1042a))) (q (q (w 0x25c405188730f7e 0xa2c3a2887107e6 0x1cec31a85bf08d2 0x255c106820f08de) (w 0x8cc130825f049e 0x6440ca82b515d6 0x139426285770a82 0xa051c8e909b2)) (q (w 0x8344c386351366 0x15dc0c8819512ae 0x15dc2a0874515d6 0x28e14580a311d2) (w 0x834107c4991995 0x15dc0518639042b 0x319432640a39042 0x1784051851b1e0e)))) (q (q (q (w 0x1ca65f28c24886b 0x10d42d883251329 0x10d671480a38146 0x29d415f816f1da5) (w 0x65412f89571c36 0x38c20b7c0a30322 0x5bc10745b18aee 0x20dc2378059086a)) (q (w 0x9842d8416f82b6 0x13ac1af416f82de 0x83c5928ec8841f 0x18e431a84b302de) (w 0x10d40ad80a30aee 0x83e210859482df 0x8340b685770a3a 0x10d40b78333065a))) (q (q (w 0x2c7448c8baa82db 0x78c1be416f82b6 0x5b60b6816f02da 0xccc05185770ebd) (w 0xcb60518ec882df 0x140c0298307057d 0xfcc4b88d471156 0xb3c1a1884d0d2e)) (q (w 0xb2418a446f8e82 0x39a472483430c36 0x14d429286e50d32 0x32b43ed89710b22) (w 0x203c40287331b8e 0x11a423787c90ff2 0x1cec4c386750a26 0x9841278957073e))))) (q (q (q (q (w 0xcb41d08e2b0466 0x6440ca82b50c3e 0x48c0b680a303fa 0x13bc26284f102de) (w 0x10d431a85bf0c72 0x48e0db85770666 0x5be15a81e319bd 0x6de0c881e50ffd)) (q (w 0x7f61678a890bf5 0x21f453a8caf0a6a 0x5bc0b680a30d02 0x1c2c43e426185d6) (w 0x18e431a846b09ea 0x15dc1758261041a 0x7f2130c1230146 0x18e43da820d1536))) (q (q (w 0x7f60b685771ae6 0x11ac27a83d110c1 0x15dc43e83250c6a 0x5bc091816d0146) (w 0x340218ac26103fa 0x1c2c27a84b3042a 0x48c05181fd062a 0x185a0fec261086a)) (q (w 0x18d423584f50e16 0x7f43d183250c72 0x5bc09180a30aee 0xc9432641fd84c2) (w 0x10d42bb81fd0eae 0x16fc10a8b4e83fb 0xc94326843503fa 0x7f60fe85bf169e)))) (q (q (q (w 0x28c29f8c8110f9 0xbac21a81fd1042 0x29d438d884c842b 0x5b405182b50d02) (w 0x18d42df82eb02de 0x10842bb8215041a 0x10d40fe85770a3a 0x18e4106820e842b)) (q (w 0x7f42bb851d042a 0x122c469420f886a 0xe0c3d185bf19fe 0x14746b986330f6a) (w 0x213210ac8210aee 0xe0c3d18043136e 0x1c12021c5770f6a 0x67c30b8c9d0776))) (q (q (w 0x16fc3ce82618f82 0x28c02183250c6a 0x231c4e18c9b0e76 0x10840b6820f042a) (w 0x7f441085770a3a 0x39540b782b5086a 0xc560b784351042 0x20bc64e8bbd1135)) (q (w 0x395419f86911d56 0xc543e4880f1b8e 0x270c64d873b0086 0x147405188c70842) (w 0x83c10a88210aee 0x5b40b7843503fa 0x98453a4043856a 0x1cec2df80a30f92))))))) (q (q (q (q (q (q (w 0x108446389c31936 0x1d5c31c863508d6 0x10d42bb80430616 0x3ac4c341fd82de) (w 0x14d44078dc70686 0x226c426823312ae 0x15dc0c881951902 0x5b405181fd1d92)) (q (w 0x270c64d873b0b7e 0x18d42358421118e 0x10c18587570c72 0x395415a84350aee) (w 0xc2c21a875702de 0x3b22075c5770086 0x18d423584f50e16 0x48c31c80a301d6))) (q (q (w 0x10e2bb80430616 0x82051c2590741 0x22d468040eb8eea 0xcbc5734123995e) (w 0x5b64d1815b038e 0x38a20b7c4e51c51 0x3b0a0fec37d09b2 0x7f43a380b10042)) (q (w 0x844ca420f89b2 0x7f40b7820f00de 0x7f60b5874880df 0x1be0b7820f00de) (w 0x5be3b081610fdd 0x36fa107c6311351 0x288c0a2421582e6 0x3a0c2298b1e84c3)))) (q (q (q (w 0x39a18ac6c107f6 0x6d4118432d8226 0x14ac0064333810e 0xf46199800c8777) (w 0x43c5fd82271f1d 0xcb40068867086b 0x11ae5e4819688a7 0x114a237c00d021e)) (q (w 0x114e2f781ab036a 0x13ae100820f1ee1 0xecc40b835d0a65 0xd740b9818a86bb) (w 0x269c27586130aaa 0x71455280c102a6 0x386c196810f17f6 0x3403d808d03de))) (q (q (w 0xcb40f786eb0666 0xd7622985ef0bc2 0x3c1a229c2cf067d 0xd76010873b06ba) (w 0x11ba275cc311201 0x7bc6fc832d0666 0xcb62f7808d1e0e 0x7bc375843507a1)) (q (w 0x1427588ef1e0e 0xf447828f0687a3 0x25044aa819687a3 0x241c1a8814b17a2) (w 0x36a4779443584b2 0x3c1a21ac4351776 0x11be18b81971b52 0xc142ef814b069d))))) (q (q (q (q (w 0x1d4423244f5800a 0x3044a18e2888cb 0xd440a583030b5a 0x153c27a8225069a) (w 0x21c21a846f08ca 0xcb400284eb07a2 0x7bc783414b86ba 0x3d3a1e8c22b065b)) (q (w 0x8961e88225010e 0x2e40a9812d0385 0xc2430c83370d76 0xd742f788fd1792) (w 0xcb411280870296 0x89647e846a8387 0x892196c6090f95 0x21c0e181ab044e))) (q (q (w 0x38a408b86668357 0x89618f81c39e0e 0x8940cb8df91e0d 0x89408086f4844b) (w 0xd740a581ab0386 0x114a0d5c73b0297 0xfcc2c041c38dba 0x89e26d8d08844b)) (q (w 0x67c1b2853710b9 0xf4621e835e86bb 0x1cd221ac1670f89 0x2d6727860b016a) (w 0x3c22232c7ed1049 0x20240cf823f847e 0x11ae40987990e5a 0x8fa071c1ad01c5)))) (q (q (q (w 0x1c9c3fa894b02ca 0x1214071423f8eee 0x11be367887e81c7 0x1a3431982911c7d) (w 0xac72181fb0d46 0x5240728c311a76 0x105c286817b02ea 0x117c22e8461082a)) (q (w 0x1134071808d11a2 0x22f20fdc0bb090a 0x24f434681ef0e2e 0xac0168e430462) (w 0x5ec0ba80e51862 0x7ec21d843d0a1a 0x105420b80bb011a 0x117c071845d08c2))) (q (q (w 0x10f476241fb91a2 0x2cdc2ba423191a2 0x19cc3a044eb80d2 0xc24150830b03c2) (w 0x13ac39d84c10606 0x2084171854b03be 0x39424c802b003e 0x103c05d815b0292)) (q (w 0x9c439d8acd08c2 0x38c22e845f1bca 0x10f420a841703f6 0xae11888d10876) (w 0x10f401588c318cd 0x1432015c8d108ba 0x7ee468845d08be 0x3c1c69d84850899)))))) (q (q (q (q (q (w 0x2ec0fd814d0292 0x2e1a015c02b01c6 0x5341f741498906 0x284423f84830a22) (w 0x6b4071802b0d36 0x29020a6c7490057 0x348434d847707e6 0x10c4064874501ca)) (q (w 0x7ee0d6802b0176 0x8c607180dd15ed 0x8c2138c8750e75 0xabc0fd4231875e) (w 0x7ea150c231029a 0xa841d5844d1042 0x53605d814d0462 0x6b401684831421))) (q (q (w 0x7ec04183f083f7 0xfc2118c0e3029a 0x38c1188af70112 0x11320a6c1fb029a) (w 0x2ec24c8155096e 0xfc406e814d02b6 0x38c57b8089005a 0x3b141728c6683f7)) (q (w 0x534015837d02b6 0x552015c0e301ba 0xfc40fd802b096e 0x38c57b8089005a) (w 0x30c2015c14d02b6 0x5340ad81ad0292 0x38a2015c0e30056 0xa02071cf070cd6)))) (q (q (q (w 0xc7412e4149965e 0x820a6c25906a2 0xc2c1d041fb8bda 0xd0c22982318466) (w 0x130425e425d859e 0x372c4cd428189b2 0x38a41d58cda8543 0x2c5467f42e39e0e)) (q (w 0x1f92172c35b09b2 0x6c41a8c3a9167a 0x147c28d8995075f 0x167445f440f9c52) (w 0x10ee1fd85370cfa 0xffc33480970e49 0xf8c358836507e6 0x17428f851b0afe))) (q (q (w 0xc2c2dc43ff8466 0x3e3477e868d0682 0xffc3dc83511b12 0x1bdc37686990e26) (w 0x142f2875319e6 0x38a42f8857f0a9e 0xe7c7b885670dd6 0x8cc28f851b19b6)) (q (w 0x103c4ca81ef0456 0x2d9c248875287ff 0xd446c487230bca 0x1474687d10f9a) (w 0x15fc2a78cf70be2 0x8ac1198f710ace 0x2aac3bc435183de 0x1ec1b287e501c2))))) (q (q (q (q (w 0xfec37487e100ee 0x8cc1ff83510d62 0x8ac2b3839f00ba 0x336c2f886eb19ee) (w 0x26540f7854f1ee2 0x15fc71483a9081e 0xd46002851f0a36 0x1652063c0c70269)) (q (w 0x21140a141359a0e 0x65c594830087ff 0xeac70a8df6881f 0x7bc30c444d94c6) (w 0x1d40ac445f9e0e 0x2652241c0dd08ff 0x1216714805d11f6 0x47625f8bdf0239))) (q (q (w 0x122457984b70c31 0x322c1ad83710a66 0x38a46178f070756 0x160c720858089d7) (w 0x14dc493882f0dda 0x25cc3e987d71b66 0x2afc692877889eb 0x1dfc3c1853714d6)) (q (w 0x15ac27a806d0ef6 0x3914624805d0ace 0xbc01186eb0e76 0x3424244805b06c2) (w 0x11cc2758a4b1806 0x17c41d3839f00ba 0x17b428d8c9d0bc6 0x2654617800d1916)))) (q (q (q (w 0x12147838e290756 0x72c67c809e8047 0x27e01889470372 0x27c01989e70ae9) (w 0x72e02e873b1892 0x37e40cb824119ad 0x3424579805b0396 0x32e4240847d0b4a)) (q (w 0x174617800d0046 0x38a41d583a7090a 0x146c64e85e30be2 0x322c78389950bda) (w 0x1cec04f8c488047 0x27e02e800908be 0x312405083a50311 0x37e40de40a180ba))) (q (q (w 0x2840c4c73b0dd6 0x209c1cc809f0143 0xeac242805d0912 0x23a426c84b50be2) (w 0x8c272805b0962 0x26542f6851b193a 0x3c1c71483a71916 0xe441c580a0813f)) (q (w 0x1394474809f06e2 0x17b42f8802309b2 0x2654242805d1916 0x3c1c71483ab074e) (w 0x336c0da851a8047 0xf2a04fc6eb001a 0x27c39d8485129a 0x26540118e29133a)))))))) (q (q (q (q (q (q (w 0x26740068f0700ba 0x8e71489950046 0x71404fc3cb0e75 0x267c1d5800d0232) (w 0x8c7838e29154a 0x2864ca8023129e 0x25f406e88eb013d 0x3c1c01180a1005a)) (q (w 0xa42011c05d1c52 0x8c4ca409f95be 0x158431883048047 0x26540f9811b15f6) (w 0x3c1c71480230762 0x12d431c40239916 0x6f60c881e68143 0x1d3a0e2c2530e75))) (q (q (w 0x1e1c66041cb98d2 0x35c07e800b0012 0x79e4f28ada81fb 0x14ca120c1510e75) (w 0x79c1dc425395e6 0x95612a859683cf 0x29c402e80e904dd 0x238c0a0439196ea)) (q (w 0x7ac2f343998572 0x8cc4b043a58646 0xf2e2e8873a8773 0x117e69d86a71439) (w 0x11f6229883316e9 0x321a240c2770571 0x4e40784485800a 0x12c6002889281e3)))) (q (q (q (w 0x15ba1d2c1950749 0x171c13744eb993e 0xde0c8803689eb 0x247a0a5c1510295) (w 0x14443a415186da 0x2141d68375000e 0x2141d68c1b035a 0x14c44da8c1a8a67)) (q (w 0x214299864117b2 0x29c2042c3ad000e 0x306a298c0d511be 0x59475c4533875a) (w 0x39f229ac64b1a2a 0x14fe299808300e6 0x2cc41f846317cd 0x136c18784bb0262))) (q (q (w 0x20c0238073075a 0x293429f815b0a66 0x11e299808300e6 0x21438188c102a1) (w 0x4c626d8a4c8167 0x4c425d8c550a1d 0xeb40ad80470a7e 0x11e299808300e6)) (q (w 0x11aa098c3ad097d 0x35472740b5816a 0x2d63a2873b016a 0xeb44fa8a1d0efa) (w 0x11c0398085035a 0x4c405984d91182 0xc1a0a8c5330106 0x34542b085bb184e))))) (q (q (q (q (w 0x11d46dc44638efa 0x1cc23180b508d7 0x112426c84d7009a 0x11c059800b09aa) (w 0x6b404285330106 0x2aba026c131075a 0x5441c7804d08d6 0x135446087030892)) (q (w 0x2c09884d909ae 0xfa2026c3ad0986 0x1c0c460804d06d6 0x3c1a026c3ad0262) (w 0x14242f6851b1b72 0x9843bc4073875a 0x208472b8d1b13ba 0x1d14026804700ba))) (q (q (w 0x14e42998083035a 0x130c21880730016 0xfcc45c4047875a 0x3582026c45f16ea) (w 0x12c02883ad1436 0xa2c5614073808e 0x46c0398db7008e 0x9fc15e4073808e)) (q (w 0x45408581c68107 0x105c5264085808e 0xfb408a810b010a 0x2161d680470096) (w 0x2ce02381150e71 0x1af452d8491068d 0x1ebc758864d1d4a 0x46c02880e90406)))) (q (q (q (w 0x6b41ba874507da 0xeb403983f106c2 0x2cc04280470096 0x2d408d8db6816b) (w 0x13142ae410b808e 0x10c44cd883d152a 0x46c07480d50a62 0xfcc1f883611052)) (q (w 0x1d14059808507da 0x1442b0801506ea 0x11c02583ad0216 0x46c05a863f00e6) (w 0x3200ac1ad008e 0x12f2023c0150fd2 0x18c48a405187b2 0x15b429e81f480e7))) (q (q (w 0x273c28640858816 0x17f42d082b88167 0x301453640b5859e 0x4c66aa84488217) (w 0x190c4168283081d 0x324c5e941518362 0x1401281510d1a 0x3b7c0f7822b00ee)) (q (w 0x2e2c2dc41f58362 0x17c42a7813109b2 0x17bc16285e50a36 0x8ac0a8868d03ea) (w 0x289c76f81ef07d6 0x1401280770116 0x2b6a03bc1b10012 0x1bac4ca408b89b2)))))) (q (q (q (q (q (w 0x1de1f581b100ee 0x22ac23b8d390a01 0x54634886970d82 0x7be03d808d0e45) (w 0x1f2a0fac4350efd 0x1f1a101c78502ce 0x13640b4422b87f6 0xa6c1c481c884c3)) (q (w 0x1b3c1a083431a66 0x4340be41c98d22 0x9fe0cf82ba82fb 0x4ce27d81330935) (w 0xa6e52f89890f51 0x36021b5c0b10e91 0x1a1415d43758636 0x4cc1b5438990d6))) (q (q (w 0xb5e16b87fc8267 0xfb2101c203100d 0x57c3c2436b90d2 0xeb63b7873a82bf) (w 0x1cea1f6c07f0e75 0x96c39d440b9bde 0x12c40888a9c881f 0x2340158156886b)) (q (w 0x5a60b4819688bf 0x14ea231c4c51ee9 0x1b642df868b0902 0x1cea235c5011906) (w 0x79439d44818f66 0x126e650873a83cb 0x67c4ba81cd0579 0x12ee72c873a839b)))) (q (q (q (w 0x290a27dc3f3156d 0x384415c435586aa 0xe4439d45098d16 0x14f66b3873a8a67) (w 0x142636c85090d9d 0x12ea137c26f0e75 0x2d423b44bb8722 0x2d642388b711ba)) (q (w 0x1cdc1fe817d0e29 0x1964367863d0a0a 0x1cf43a98ed90976 0x11de39c8755000a) (w 0x12ee77380211855 0x1cea1a8c3510e75 0x92c0de453f93b2 0x191c39d424b800a))) (q (q (w 0x157666d873a8a97 0xe461c8883313b1 0x6f20dbc24f036d 0xcc4680424d849a) (w 0x96c09a424f87f2 0x35446b8a7084b7 0xcfc124870e8663 0x3dd43ed43f98682)) (q (w 0x35445ba456d99e2 0x18340b187ca8adf 0xc2c1dc45759d6a 0x15de0e9873c8773) (w 0x1ee43ed825d0f1d 0xfec0e485868aff 0x164627784a68393 0xd7c47c84611805))))) (q (w 0x11862e583a11e02 0x2e522b4ca910ad1 0xfec34b80011156 0x72637681c88003) (w 0x18a22cec9950931 0x23a456945a187e6 0x5b19b32 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53337788649276247780010609826286796829),(1,15704932439),(2,1581239),(7,11843354666614263267366),(9,13893034119),(10,14698537099),(11,130868618266211813188427790),(12,66528104685657),(13,1917106),(14,72846340893923491622494343),(16,139102583791803),(17,14429347855),(20,134702389682331),(21,14161666199),(27,524949448326762066995364200593),(28,871575679870109442291643645984),(29,68009751991583458383241356),(33,139104395567159),(34,32039854998553744164143110),(35,1058466873409659014),(36,111611974123661),(38,2620635682577669083426277507141292302430101518),(40,990912328974418034),(42,1139539363686203574),(43,626470204061668936626499461265),(44,1008911880251637793),(52,76473192180282668304949362),(55,139103052914721),(56,9150666050926625734753),(57,240186966941230172021448769553),(59,1058469619772547207),(65,11437499269896189689875),(66,1085496716705767610),(69,9335137998014946959541),(77,557137702810698355130053640336),(79,9335043393282626437235),(80,9335115471219240435867),(81,9335137998012799221935),(82,131956026589296),(83,15101255872),(85,842260552030011537),(87,56831271426894235342291427456484769871),(88,1843415),(89,1013430327178813600),(90,1042382087327481035551121268758),(91,1058466322848080019),(95,121510397894811),(97,9335174030111171772494),(98,1843286),(99,606657117106701645274896547980),(102,8043645194136902647841),(103,11437373171306787553299),(104,123623216840921568749264910),(105,8302025745496796520607),(111,1139534415279685789),(112,1008911880251736097),(113,132506319429747),(115,6899902034917157068915),(117,1139516821147607199),(118,12618608822715979284559),(120,981886983817388059),(121,9335169526511544508630),(124,9298140900131283918875),(125,1292558934397468686),(126,7600882812768327278739),(127,15032918049),(129,123709756268701),(131,824254950284402785),(133,72846267097939997529555142),(142,66499000662538279307149450),(144,981886983818403975),(145,9335151512113035149505),(146,710606902395427608525661249562),(147,8265069192108837552161),(148,76473561115163589048770715),(152,594279228830492691171216851059),(153,1761313),(154,1085497266796888209),(155,69515263994895108306812942),(164,1085496717980836020),(165,69822365953252905672663086),(166,8892384591956231446688),(167,66801158357498784466034839),(168,794823699591872109683300106262),(174,1008893188419747873),(175,9298023791149957742625),(180,9335043399329470808178),(181,85771571437601),(182,1139543211909562401),(183,8265123215508592926751),(185,1139534415481421978),(190,8080543201827740590194),(195,1085491219147604110),(196,71032878246906565814698030),(198,936862535436583047),(199,79170139054095),(205,100616656707630),(206,9298194926832661831741),(208,100949475365900790123454481),(210,9297870661063897899023),(211,31435871731116696058249230),(213,69823362131476081516896302),(214,1695927),(217,72845455409661261185933454),(219,8892366574258851537069),(221,1139531116342124698),(222,8671005642625155195053),(224,1499200),(225,299610809352780439751368302624),(226,97318121644078),(227,123155906789409),(228,68457675951880885720917222853313921056),(229,131951059804241),(230,59489240974877389944358554225391034390),(232,1049437680969285774),(233,123698749366295),(235,1085497266461483153),(237,16443531378),(238,9335115480016474161266),(241,139104932995265),(242,102815948431406),(243,9335137998015014060238),(247,788217355561451536),(248,8671005642625087955083),(250,8855301933377975492641),(251,4462672361673624434188937089769486),(253,139103724642491),(254,123155772473377),(256,71032730812578761746538665),(257,9298167925029865488417),(263,76473302833720013427794067),(266,76472638710391065552306209),(268,7627097171416228316218063256559649),(269,871584749544235018415329902624),(273,126458468450406),(274,1657439569421631592),(275,1013430326775996573),(276,58035339135439730027274273),(277,542281209981927381692559122446),(278,76170997641370311213834382),(280,1139543212646965297),(282,277330306866150151540777033775),(287,39881505367553185154349684130587205654),(288,118210050646062),(289,1842034374364004401),(290,8117553800061971415155),(293,1058472369222705325),(294,8671005642625088069777),(295,9335137998011993661554),(296,869293696008683566),(297,626472621396740794924316057715),(298,1085495067505189033),(301,1085497266796880017),(302,792358098593123057195991621664),(304,9335065931622668214386),(308,34155954825249060334985233),(310,1080969475833340078),(311,1058448727105191982),(312,8486322022506594091054),(313,9335133493865563725938),(316,17833685210871661313736710),(319,11437445227251558113302),(320,9335065931621728469106),(321,72844680538322124993282214),(323,102816485367922),(325,1761394),(326,102816350888050),(328,819754100241612915),(329,111230326025513530727079983),(330,6287829244992428595538186706436102),(333,76473708666583886870077597),(334,569469042572393745457619320846),(335,7626493056676983223126425174900808),(336,76473229046743719797670030),(340,1116998273389240488),(341,76473745654660274002067614),(343,2040042),(344,616564265563687257995042103411),(345,15705006227),(351,123159933567072),(352,56826413428427738337034390),(353,71032435610619941236367519),(357,1842038771873669164),(360,8670956116774760177821),(361,9335110970919221928151),(362,138553096323126),(363,8486511185786645037089),(364,138552291049550),(365,131953878524016),(366,842266599142613106),(369,1017927327789998195),(370,9335137998014946959561),(371,138554170146880),(372,123158187483167),(375,1072087206259336866963938205728),(391,105563720646689),(392,1058448728715903022),(394,68623768606604394096035635098511138895),(405,8264929570068720001055),(406,138551350943808),(408,26296165943667166837727258),(409,1040427732599824519),(413,1058448726903808046),(414,888878731603387024313852297264),(418,1139516821147631786),(419,128657894359136),(421,9298212981920081043527),(424,71031992785139793660796974),(426,18943588268311194510422012579210027040),(427,927828394523099279),(430,2454451367623817491130020786528303),(433,3579060206902842753046),(435,9150593972440189042721),(436,932344090925940851),(437,954876934013198478),(441,8560329705973458714759),(442,8670839012187721556125),(444,8671010166567827783815),(445,66196584740194986375766131),(446,15033958433),(448,9150449851754554531870),(449,9150449853955188408377),(450,1139514622124212257),(451,9150666030035837517881),(452,255032575083620988169172074518),(456,4766829299326549916224033975959583),(457,1058466323519627468),(459,886437612163876186140134916160),(460,16926990841650492131721238),(461,279803768576604373966018437152),(462,1116998823077904544),(464,1139543212648005808),(465,75264524637605818181296335),(466,8670811987840976789619),(468,1058470171944280203),(470,1085481321059459118),(471,71032730817071915745009831),(475,7896138808736783483019),(476,57128275416953138807308302),(477,71032915140390865211629706),(478,1504253408134668358),(479,13245271208861257801798),(480,15201234115009588887584),(481,307044495029346623428428890164),(482,138550948839478),(484,131954280636463),(485,6936818031165765992494),(487,7140022271288687504652877993533472),(488,986404330562715762),(489,139104932602043),(490,435806883542358030672054009992),(491,542280306054979657979772788886),(492,120410953375858),(496,100949106403997718168330257),(501,1499250),(502,113809185431598),(506,1837530776011939919),(507,932341341542989959),(508,6490985149463174689204974150713376),(511,19647110820264355939172366),(515,8265069173412978876431),(516,101249935685653398408126478),(517,98967925956654),(518,8265082711157211136016),(519,132503030603822),(525,76473708761182573151494313),(526,123709286916241),(527,76473745654671269923790993),(528,132506252378321),(530,76473450479738444485828722),(532,123709487816849),(535,1099002567986659442),(537,9335137998013403193519),(538,8080543201279461294239),(539,846853145309220564801958363154),(541,2454456322406842629050850762940448),(542,120410819158130),(543,9335038901779036364947),(544,842271545871089778),(546,120410684416114),(547,510087819961685794521800114310),(548,963886882650996851),(549,121510196109427),(550,76171182131347190535807111),(551,9187564045424532250829),(553,11806461178467179749408),(555,8855364983772758269967),(556,103916399558813),(557,1139531664151781490),(559,950373332574011551),(560,626472622171607635956560248947),(561,12987503189936136970272),(562,9298276029016866521177),(563,1117027412326662344),(564,134705409581170),(565,185597008749640286934885949793137348518734030342193174),(566,124808731189362),(567,15200626076827051622417),(568,11843201539279130247199),(570,15235440754),(571,23021416400268155195940631287091634381064992194582),(574,299607786041985620508739362830),(575,716157013214765191),(576,106115422855214),(577,968361341395017863),(578,100611824230464),(579,109413622014098),(583,7140032177226189398194071995605024),(588,1892466),(589,842268248410013742),(590,1058466319291236430),(593,136354476007638),(595,1013430876330262673),(597,15235178610),(599,134705409843314),(600,869296994677686418),(601,139104664330354),(605,15705227457),(608,14161436786),(611,9298276025712023183453),(612,134704335839346),(613,1135030266030686301),(614,9003069574291767058546),(615,710640149700285549333606301718),(616,119860794843279),(617,1053968771272007719),(624,7084369466306188484638),(625,4766908538978287230469930816168050),(627,9150593986729276547159),(628,1121520013012082833),(629,8670987630975357657242),(630,7464223873909382567510261274902572),(632,1139527816330846322),(633,9335137998013873062076),(634,71031734548770148672716938),(637,596758430023418982762189094944),(639,1117019165787865203),(643,16443400306),(644,106689880549023540245159958),(650,4206335084793312657414),(651,1103499570611110003),(653,15436898419),(654,1139540463198052466),(656,36572404390318332344270870),(657,5131994359914411147643331310567456),(659,108202698242195238399959087),(661,8671010148973494280327),(663,15235178663),(664,26297162157928485549760538),(665,708172733762614003680923615263),(666,9298167921731330768929),(668,8080637785666051260531),(669,74962403881174953736159346),(670,96720965417101575888158752),(671,96722736381093845670412320),(672,1139540462795399282),(677,1121528812326428718),(679,9298240006267967332527),(683,123709554925713),(686,1058470170803527726),(687,115462613713011),(689,986399381619105906),(692,76473450479741741410123921),(694,871584748658291338996532043808),(695,26296202859673312393682958),(698,76170370280908074770505759),(699,123707272192023),(700,76472675608380615521681522),(701,579422134970316159343226077299),(703,53174251895117464725847500555589107744),(708,995415378242396315),(709,8670983144970533838963),(712,9335065925023383658641),(713,8892393599154747941024),(716,1139540460714762354),(717,130568453148416927244681254),(718,1892538),(720,1058466322847506447),(722,9335169523761758806131),(723,9335070435223637811314),(724,990912325082046578),(725,9335038901779036323954),(726,56826413437437135541125235),(727,864753805920100416),(728,9335137998014544208072),(729,9335169523759611019379),(730,986406527370879090),(731,990912327095312498),(733,623994324019964650324212531314),(734,1139543209829310579),(736,1008923428546789520),(740,8670987648570161209459),(742,8080642274973436698738),(743,1139547609620979900),(745,6936818041063652671602),(746,851280397144834163),(747,8486434621845811880075),(748,842273747041992818),(749,1916987),(750,1135043461982658740),(755,6936818044912748806259),(756,626470506330017346576241139827),(757,1103481976277581939),(761,70730462473201303516487794),(762,1103502317779632242),(764,9298086856938037305359),(768,9150512907648506642489),(770,1139544861982597307),(776,71031291804385585078034547),(780,6899902032168378056819),(782,15053101673180065120314),(784,37783396393906147640672288),(787,8892389095555858817184),(789,68312389427989571186147442),(791,8486322015906839584791),(798,106390084357094681826557981),(800,8486466158039661658246),(802,8855365002463449587776),(804,1139531115805499549),(805,138550948528144),(806,2039994),(807,34155991687204313848217632),(808,3514655),(809,67703240495681301704474656),(810,9334894774494520754291),(811,7121289991996908454002),(812,3383583),(813,869297544567668850),(816,9150593972441799458873),(817,3547423),(818,7600878292668978028559),(819,623992811276126011666770133146),(822,1058466323049865370),(823,846820507706706249576388157522),(824,911198830801286066893874798640),(825,19647258394225192691089440),(827,3481903),(829,765704855117422638),(831,788217906391629963),(832,14631256184),(833,3383607),(837,3547447),(838,1080969475833340048),(839,869297544567799922),(844,3547457),(846,5132063720829809704225343093735539),(847,1013430325232271517),(848,1058466322847948881),(850,71031291772857637833588850),(852,616566985831266862540575596744),(853,581900130816564151433211117614),(854,72846525437937515333279914),(856,34156139261164601313984526),(858,3481935),(859,3514703),(861,950359589014364275),(862,9335106467318923386994),(864,3383639),(865,9298194954326089850951),(867,3514711),(869,827043686533867342118183862342),(870,579425459663898571157869510815),(874,34156139369260889183739936),(875,8043645193034236928064),(877,1135039063399309484),(879,3449191),(880,1400676665629884454),(883,9150512881256066441231),(884,1080987069696835665),(888,299615645646426766220542205984),(889,9335065914029274144883),(890,1135010471935688819),(892,792356587177400500631468638240),(893,911198831170329078187952701488),(894,11806208973589243494429),(896,36574286124867380446691360),(897,123709890977992),(902,963870385950048399),(903,9150449851753615007760),(904,8634062628076712738963),(905,3383631),(907,76473561092630749182853276),(916,10589548096582201081888),(919,8855301933380123099169),(920,8670987648569691291822),(941,1040428282355720238),(949,1761466),(958,138554169868318),(960,103367622153040725921095702),(964,1080969473349263407),(965,76473708689101886483497117),(968,9150593984536427307062),(979,9150593984536695742522),(981,554660311501097625746096128143),(983,16913350842),(987,9335169515515353694236),(990,542281211494560396289652293646),(993,117660697477143),(999,8855419053355559501905),(1002,138554170261582),(1004,467997858884264306003884032134),(1007,8043744286519219970071),(1010,71031291808897980798419078),(1012,1058466873409659027),(1014,9298167937122211668057),(1016,70730241089747271422132338),(1017,981871590655615111),(1019,16624574865262352122691598),(1025,9335065931622265389215),(1030,76473708761179823500034248),(1034,76473708761182573487063239),(1036,128658297012326),(1037,34155733450810477121011761),(1040,2039922),(1041,34155733468823776722993184),(1045,8154433776309922652310),(1046,1085468127255675049),(1047,3383655),(1048,2941249),(1050,1445673074652561430),(1052,255045269985458178479815516191),(1053,9150621011627119288416),(1054,1058466873409683663),(1056,103366643605651),(1057,1058459725644046478),(1059,3449209),(1060,299615645461891771489036132384),(1061,299616552525263421529146122272),(1062,596758433233301089616807788576),(1063,3383599),(1064,29319698112917294823981078),(1065,113643491678320666228826199),(1066,846779545021571226),(1067,2892063),(1068,7121285473553672781938),(1069,8043618185727237677083),(1070,36573843430029008950460454),(1071,3481959),(1073,1139534415481405600),(1074,1058449279075876910),(1076,116562259992721),(1077,11142297321521979711530),(1078,9335043406478376927403),(1079,11806425149669892284448),(1082,8486322025257252274310),(1083,9150670557278186627245),(1084,76473450479738993235148974),(1085,9298212978620606193695),(1086,15705260218),(1088,12987471686730588627024),(1089,1020099166546597742856454406176),(1091,1013423728900579470),(1092,1013406134097330321),(1094,11437526296992653131814),(1095,1062978716488294539),(1096,14508844018487257410519054),(1099,1058448728111824942),(1100,7261716728910819167369514036420638),(1102,1013430877135569050),(1103,1139543212648317130),(1104,19647258394216945615552526),(1105,842269349062525062),(1106,1085491219751624864),(1107,1139513522008596634),(1108,932341340871843994),(1109,3514721),(1110,2892097),(1111,1085491219751575712),(1112,24181431311148993462222862),(1113,106114751733806),(1115,3449143),(1117,102814874558598),(1118,16913219770),(1119,36574286156395326617550880),(1120,1013431426891784399),(1121,1139534415280070816),(1122,74962293205220159091564751),(1124,1139531116141191322),(1127,34154552733070276633559054),(1128,123709286916303),(1132,195611453197918226425913270294),(1133,76472860111866094232944800),(1134,3449175),(1136,26599578080260235488083990),(1138,106115020226720),(1139,138554572169328),(1140,139103053766856),(1147,1139516821147631770),(1148,76473561187229983072297136),(1149,986391133402873998),(1151,12987016787981636984849),(1152,842269348257251467),(1153,1062978718233223343),(1154,932341340804694166),(1156,102816619585650),(1157,842273747645841542),(1159,19647258394225192422604814),(1161,1117019163707097185),(1163,34155733468823776454246414),(1165,2941271),(1166,2744607),(1168,990912328639283339),(1169,9335137998013872963760),(1170,8486340029205837258813),(1171,13208413754460270542886),(1172,19647110820264355939139598),(1173,14508844000472858901004302),(1174,9150670557827942449320),(1175,8486340030308973068315),(1177,8892344074404670046384),(1178,3481969),(1182,8634058125027579117706),(1183,9335169526511208890573),(1185,8634062630277010899082),(1186,6936818045460759527558),(1188,932332543839166602),(1189,8486484158686758821927),(1190,968387732895285383),(1193,1139534415481356442),(1194,102816753819802),(1195,98967926169768),(1196,31131869222130632009891854),(1197,8633918497494601515146),(1199,113810124955694),(1200,19647258394225192691040270),(1201,100615985488010),(1203,76170591763467142023053466),(1205,136343804387383),(1206,990912328639144095),(1208,132505379938511),(1210,108202661326189092844003375),(1211,932333094467453063),(1213,129207784136843),(1214,1058466322848465038),(1215,72846488503903778604712080),(1216,129207784038539),(1217,8892389116998886039767),(1219,1139543212648317098),(1221,1139544862318485724),(1222,15705006261),(1223,8265136746105329164432),(1224,9335110971469111836861),(1225,96217938935951),(1226,1523827),(1227,2040035),(1229,1139531116342493384),(1230,986406529451647123),(1232,8634062628074900676755),(1233,123158188507169),(1234,19647258430258388293386262),(1235,139100906021032),(1236,990912328639144083),(1237,139104060407989),(1238,103915594293390),(1239,842272098110136459),(1240,8486322022507198136366),(1245,76171182131347190535807123),(1246,1085481323139809415),(1248,1085473625149415596),(1249,1085497268072218825),(1250,986391134678106271),(1251,9187564032779678744752),(1252,1139543212782157992),(1253,1013416029702013078),(1254,4543710409148386094868209466605594),(1256,1085491220020134095),(1258,1139544860908855483),(1262,542278793642921171429886263318),(1263,9150598488137800417440),(1265,9150670557827942711496),(1268,123709622509772),(1269,7084401006900703273116),(1270,1139534414742806685),(1271,136904298930380),(1272,9335151511563212128460),(1273,932356186829086879),(1276,1135043461982617789),(1277,136355885326525),(1279,1013397337870090382),(1280,1117016417008984224),(1281,1013416031379906705),(1284,123709823721632),(1285,139104060383445),(1286,126447528566823),(1287,1013397337668722827),(1292,1139539913039519898),(1294,1058466322915647686),(1295,1139544861244612796),(1296,36572404367797585294180384),(1298,26599578134303431016529942),(1300,6973675491067398676618),(1301,106114953125934),(1302,1013430876196315281),(1303,1859799),(1304,8634067138824709456076),(1305,16926990841650492131688462),(1306,8486488679886492393677),(1307,1139543212648169641),(1308,9298244509318241820880),(1310,71032767710572707816292511),(1311,9335110967619747274927),(1313,29319698144468883111936022),(1315,13577312604388730871887),(1316,1040445325121503367),(1318,86871888756769),(1320,1139539913509396685),(1321,1139539913509298381),(1322,29319698112943136233275424),(1323,26296202859679909463449626),(1324,932341341542989970),(1325,26599578080272879938953242),(1330,1049444827861950624),(1331,8892389113150192607367),(1333,34156139369260888311283782),(1335,42041784819369028507202486142413168672),(1336,10551929453568162258970),(1338,119859653853248),(1339,1058469622188753101),(1340,9335137990317962666160),(1341,29319845722928921377816598),(1342,74962293209726507833467080),(1344,986403780672577675),(1347,1139540460647653546),(1349,36573843362462369485094944),(1350,1139513522008613021),(1353,123709354016928),(1354,8670983144970466771151),(1355,986394433817034909),(1356,869297544366383261),(1359,1139544861982859464),(1360,100949475365906288218857546),(1361,851278747542053002),(1362,98416425255046),(1364,24181431311140196295327758),(1369,123708816728209),(1370,97318255845422),(1371,596758433233301074223644999712),(1372,34155069322960886986653713),(1374,792727003308638254),(1375,34156139369251542462447686),(1379,1139544860908806301),(1380,9298240006267967611082),(1381,106115489013809),(1382,8301976199303757439023),(1385,1058466873409667279),(1387,9335174027361318961352),(1388,120960976576587),(1391,139102986346675),(1392,8670956116774760267930),(1396,132506990485703),(1398,1085495067505336465),(1399,19647258430245742634549270),(1400,113809051148334),(1401,130305953980587),(1404,8486466157489234174016),(1405,1058466873409495179),(1407,85766269542459),(1408,1139516821147566234),(1413,1139531114798792861),(1423,12618036865563303231567),(1424,1058452027854921882),(1425,1085491220020125856),(1426,9335137998014946812064),(1427,106115422740637),(1430,6774587278111916776881606179225670),(1434,1139540462862344349),(1435,1139539913106481325),(1436,9335137998015013806255),(1439,181970382438406),(1440,7084346957107501006992),(1441,9335137998015416770772),(1442,842273747646120104),(1444,130306826453197),(1445,986403230916870298),(1451,932333094467485841),(1452,8486479672687237652682),(1454,614090803336724210853124243600),(1457,105562780213279),(1458,1103511116020621519),(1462,1040445877025063113),(1463,76473708738656327737770163),(1464,139101174472872),(1466,10551929453568162258958),(1467,120409073868934),(1470,96718677764131256539545629),(1471,1008911873942495263),(1473,96768433111086),(1474,1139543212648243404),(1479,1139544861915750605),(1481,34156139369260888915304480),(1482,12987052816778589241376),(1484,69521130766660912129826958),(1486,34155991763778151360233489),(1489,15827815375333176762400),(1490,824246703410593939),(1492,1139543211977072800),(1496,132504104632497),(1497,1139513520800653469),(1499,9335137992516986142927),(1500,57124143269719434202447886),(1504,1842004685268148230),(1505,123709890822301),(1506,986403780672577695),(1508,102816485294234),(1509,986394433816969373),(1511,792729753027223687),(1512,1058449279075868826),(1515,932341339932188810),(1517,96768432914478),(1518,896312544523829383),(1520,120411087610010),(1521,936862535235395630),(1522,136352328237113),(1525,71032730812578761746538634),(1526,103366957998188231465033759),(1530,127243907148985244444270679),(1531,869295894964723857),(1533,103366643761299),(1535,136355885244596),(1536,138555109081203),(1540,8265082710607321956496),(1541,986406526565638286),(1542,9298023808193931870364),(1543,70730204160225930347012234),(1546,1080994218401956011),(1548,968376734960574611),(1550,986376289995858059),(1551,1058470171944542378),(1552,72543814313632103021019278),(1553,279794095989347741577211330592),(1556,34154552751084675411476494),(1557,1917114),(1558,986404327542382734),(1559,990912328974688403),(1560,117659959222411),(1561,1117025214175879373),(1562,824246153319137418),(1564,8486511180284925698087),(1568,1049465171377447046),(1569,1035947225669755014),(1570,138553498427488),(1571,129207784546474),(1572,927828394320977935),(1573,138553499271264),(1574,12322888959833724805134),(1575,13577312602188029632529),(1576,138554573013104),(1577,138553096405056),(1580,138553901924454),(1581,76473413397078220452782240),(1582,1058469622188712090),(1583,7600896314770914394139),(1584,8855274911783164182555),(1586,1085496717980688557),(1587,2064602),(1589,26296202859679909463449614),(1590,138553096126494),(1591,12322934001327489499150),(1593,8855365002462174257199),(1595,279805884750272098667825020966),(1596,7600923336362504347663),(1597,788217906391597191),(1599,846779546095444138),(1602,69520872336584250657857686),(1604,986399381686542483),(1605,2064499),(1606,129205167022126),(1608,102816753819818),(1609,101716571013289),(1612,529898185357576209040342581383),(1614,1139539913509134509),(1615,1139539913509036205),(1617,833262149740863630),(1618,1135026963334570077),(1623,1139543212648366256),(1626,7932816108707785031814),(1629,986391685037899935),(1630,968383331963191431),(1635,57128054056024804384047118),(1637,9335169526511208628397),(1640,9335151511563211866284),(1642,9298167906338033598497),(1646,842274846889312426),(1648,1121502421430042769),(1650,96768768532615),(1652,132503232192558),(1653,1139540462124204220),(1654,8486430102296889712670),(1655,8486322025807008301102),(1656,12987016787981905813536),(1657,13577348635934797389872),(1659,1139531114798727325),(1660,1139516821147680944),(1661,1139547610761617589),(1663,1085491220020134100),(1664,1139544862318485692),(1666,1058466322848006215),(1667,132505379938449),(1671,1058466322579603590),(1673,1058466322915647630),(1676,72543260834744847966658703),(1677,136354474958935),(1678,91268994965550),(1679,1080981022584717456),(1680,136354475982937),(1681,1914087023150120998),(1684,8634058125027780444298),(1686,8855364996965891448886),(1687,1013430323420307610),(1688,1013428127618662560),(1689,12987016787981637378080),(1690,837756402579759239),(1693,1058466322848104590),(1695,9298086833846011830353),(1697,8670983143871089336523),(1700,9298194954321929101383),(1702,986391685037818015),(1703,70730646913613844503167147),(1705,9298276032309361516649),(1707,1058466873409658961),(1708,76473450479738993033724076),(1710,9298240006267967209642),(1711,6789226075725204021383),(1713,8043492070650799120522),(1714,7600770212331275804806),(1716,8633923006042299809964),(1717,1058470171138973835),(1718,1917111),(1721,1139543211641364653),(1723,1139540463198101692),(1724,1013431426757615773),(1727,13872496542763753201720),(1729,1058466323049701515),(1730,85771571175457),(1731,8080516178031825715357),(1732,8670811983992216232071),(1734,128652525150224),(1739,66800641758581733673123996),(1740,9335137998014544224463),(1743,76473450479735145682534568),(1744,13208413754460270772262),(1745,1040437628540108969),(1746,8080516174183870578843),(1749,1139513522210095258),(1751,19647258430254539801411598),(1752,846779546028318867),(1753,8486430115490425069607),(1758,100061396852759),(1763,9150620988537844391975),(1764,1085481323140030609),(1765,1058466322848489614),(1767,100949106358957323512569887),(1769,6125438744705404038538038238920710),(1770,1139516820207952017),(1771,11806425149670160719904),(1774,2398328957001978265617),(1775,1013430875927601309),(1776,869298093920878737),(1779,93469830922286),(1780,932341891634372743),(1781,1013416029702013070),(1785,788217906391629969),(1787,1058466322915647623),(1792,932332544376094855),(1793,1013430325634900122),(1794,10588940058399664103456),(1795,8486515704233438339277),(1796,11437733493362508881970),(1797,9335137998015349260457),(1798,968387730009702535),(1799,8597218666330316988586),(1801,1013430876934668495),(1803,1085491219214500000),(1807,1139543212648169648),(1808,136905037275306),(1809,1085495068646301872),(1810,1139543211977146528),(1811,14508844018487257410486286),(1812,1785971),(1813,129206173704365),(1816,1139543212715114672),(1817,1085497268072161425),(1818,8892344070006086434985),(1819,16913350874),(1820,9150404801458388541468),(1823,76169411027718040785748122),(1825,932341891634348167),(1829,131945757810735),(1830,138554170409056),(1831,138554170064950),(1832,1121528812259319953),(1833,136351656190009),(1834,136352327213111),(1835,117659959279639),(1836,10551893420373096783894),(1838,128655343878160),(1842,23878683284360327426474001),(1846,869298094189404320),(1847,279803768724178326555694850080),(1848,1837521980522823709),(1852,138554572750960),(1854,123155906691105),(1856,138549069242398),(1858,138554573144176),(1859,113643491624268673533354039),(1861,9150512902143969075257),(1864,132506990280785),(1867,8892393606853006991505),(1868,8265123235304366096417),(1870,138555109621880),(1874,136355146842232),(1875,8892195431967533416464),(1877,136355147104376),(1878,128658297274470),(1879,132503030833198),(1880,128655344189494),(1881,1080963428250927248),(1882,138553096011792),(1884,138553499009120),(1885,869297544030847121),(1890,1786042),(1891,119859251167286),(1892,1917146),(1893,86871888371745),(1897,119859250855952),(1898,8486367031562886520896),(1899,1523837),(1900,2064570),(1901,9298275991627162722397),(1903,1523895),(1905,113252852031503),(1907,2064618),(1911,1058470170803527819),(1912,119860593377358),(1915,138555109884024),(1916,105563720744993),(1917,1013428676904624273),(1919,16926990787607296603275286),(1920,1139543212648112304),(1921,138552827338838),(1922,1058448728581857422),(1923,1917043),(1926,8855364983771751915550),(1927,123158188392481),(1928,128657894621280),(1930,869298093920854161),(1931,26297162157928485549760526),(1932,11807033199941621514272),(1934,34155991682700714220716049),(1935,8486322008206566809616),(1938,1058467422225785007),(1940,8855473083357954695207),(1941,72544035498842526474166311),(1943,1013428676904345745),(1946,76473708761182573486997692),(1947,1121528814205796521),(1949,132504104607790),(1952,1932097572630626336),(1956,8302030242499689455758),(1957,132503030800430),(1958,995415378242396298),(1960,123159932985440),(1962,93469629595694),(1964,1013430876665798801),(1965,138555110015096),(1967,1139534415279677585),(1968,1058448727910498350),(1969,1139534415279677597),(1974,72844864978737964850069660),(1976,1062978719843836079),(1977,138553901662310),(1978,12987052816778924843040),(1979,932341340871843987),(1980,626459019985033346628990541982),(1982,936862535235526801),(1983,1540347076943732806),(1985,8080525187430506422427),(1986,463043376061025054576750100511),(1987,1139531116678127770),(1989,33618462758565869366754145803688131229328651911200),(1990,8080516178032161185927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fc08e8b650251 0xeac26c88c31c26 0x23045b64129802a 0x104c1f445b98e06) (w 0x109c287436d86da 0x20721f4c15b16c6 0x1d122e3cf750ada 0x1af443145cb8516)) (q (w 0x56c253830e8ba3 0x3bc3db84be8bbf 0x159c112460d81d2 0x15e0bf8056844b) (w 0xcd2094c3930251 0x22c79a89eb1996 0x894285408b85ca 0x17fc2df848b0c66))) (q (q (w 0x1a5442389351afe 0x89629b833f0d26 0x1092172c4db008d 0x28244ef43358836) (w 0x13bc214817f083a 0x245c09f8a428837 0x27c209fc49107f6 0xf362648633079a)) (q (w 0x109650c8f010b55 0x262c31c84af10f1 0x399439a44298ad6 0x1d9c1b2813e8c27) (w 0x185e09c892f18be 0x2694314c0d50b95 0x190e71c87590c7f 0x20941e282cf0c7d)))) (q (q (q (w 0x191e35a8aa08c7f 0x1d4c6de85210e79 0x18fc27280510e8a 0xbd41788edf0c86) (w 0x3a4762873f01de 0x22ac7c54051932a 0x1a5c24a8497126a 0x14dc2298a8b0d2a)) (q (w 0x92432742f187f6 0xbb41cc4249880a 0x154c411439995de 0x10a425c44959726) (w 0x4d447484211812 0x15ac2a08f011c3e 0x19840928768826b 0xe6426284d909ca))) (q (q (w 0xa2c3a280d503ee 0x265476280510286 0x1e7c3da859d101e 0x96c39d41259dbe) (w 0x49403686e70843 0x3b14752856b0a82 0x1cf2092c3db132a 0x10a632c869104ba)) (q (w 0x3ac41a380d50f01 0x1d1421480551032 0x167432e88dd0516 0x36f42e54347932a) (w 0xd1c0a089950853 0x49676f8051024a 0xd1e6cc88151439 0x15fa2a9cea50fb6))))) (q (q (q (q (w 0xb3c52b4347868e 0xd1c00d8eb104ee 0x26542a9828b0e8a 0x10a40a043478b3a) (w 0x4941a386910cb2 0x3b7c7628051132a 0x1e7c72a8398824b 0xd1e0288edf0f6a)) (q (w 0x12443c08d331015 0x187414b82428aa7 0xe6452b83430f62 0xd1c39e82cf08a6) (w 0x36f40a086590d22 0x12a4028828b0e8a 0x4944ca8ec51dbe 0x17468241258aa2))) (q (q (w 0x2e542628d568487 0x381c09442979eea 0xb3c52b87448253 0x6c758828b04ee) (w 0x4943aa43479d4a 0x26540288edf068e 0x313402283e280a3 0x14676b8050808b)) (q (w 0x188438086230385 0x34ec2228bd6824b 0x33fa1a3c0150cda 0x2ba408543998a3a) (w 0xa2c2b585b11b32 0x3a44ee410b8756 0x1443a043e38282 0x177a174c2e900a3)))) (q (q (q (w 0x237421b457f8272 0x2f0402286bf0d66 0xd9409d813d01ea 0x862022c1330e8a) (w 0x211c37686330b7e 0x2afc35987130ace 0x12bc528413b87ba 0xd7c46d8219971e)) (q (w 0x218c50480df1a3e 0x136c0ad8e5d0c96 0x4ea21bc9951df2 0x14dc1b284b9073e) (w 0xfcc3a98743087a 0x56c431841b0e9e 0x3be426d81330e8a 0x136c1f484371db2))) (q (q (w 0xba43a589951df2 0x1440b181391d8a 0xba426d857f0b3a 0x3b1402881391df2) (w 0x1bbc18a8bf480a3 0x29da09dc4910dda 0x1443a042198432 0xb34123834280a3)) (q (w 0x356410383a0848f 0x387a103c879130e 0x25fa166c56b083e 0x1c0a174c56b14a2) (w 0x1eba1f4c50d1df6 0x60c1f4405580aa 0x10de1978de087d3 0x1f0a257c85707c5)))))) (q (q (q (q (q (w 0x1244257457f8272 0x39f2257c3ab052e 0x177e0ad835304ae 0xb8416f832b032d) (w 0x143c504842c85bf 0x51c17980fa85c3 0x139459a40fb8fee 0x8e411b82788657)) (q (w 0xfc45ee8874846f 0x9e62ce874a8473 0x4e42ef833905bd 0x352441187dc85bf) (w 0x3a744ee84af073e 0xfc63a2864d08ca 0xcbc283c5070c6d 0x185c2efc4e50376))) (q (q (w 0x16741f88753095e 0xfc63a280e90c9a 0xfc463085df103d 0x4e4145874501aa) (w 0x2b2c28443f181d2 0x1c9c27388ff173a 0xa2c78a87450fbe 0x3c43408537065e)) (q (w 0xfc411180a5117a 0x18542ed859d000a 0x3bc307861b0c9a 0xf142ef875887e3) (w 0x3bc3a483f110b6 0xfc630a800501d2 0xb62284c4c51e81 0x3dcc74e8781095e)))) (q (q (q (w 0x115459645df8c9a 0xd941b18d33077a 0xd8e3ed85c707f6 0x139419785071079) (w 0x131403f83ce877b 0xef469a811d0c82 0xd8c00a83ab068e 0x15442ce8139101e)) (q (w 0x14dc14f411d8e8a 0x100420187d308a2 0x2e542a98f75144a 0x193408e8491095e) (w 0x1d3c2ce87450bbe 0x211c46e86b50d9e 0x29c432e865f0cb2 0x476145874501aa))) (q (q (w 0x1f3c2028f7d1da5 0x296c428836107e6 0xa2c3a287df09ce 0x1934002811d014a) (w 0x183c1f8873d0e92 0x176c00286150c36 0x8de11b886a823b 0x1f4c46e86cf0aa5)) (q (w 0x256432e8659101e 0x14dc370429f96ea 0x36cc3ed8515057a 0x1b403384570fa6) (w 0x3a7214fc139053e 0xa7c1d584af0c1a 0xbd4326828b0e8a 0x3dc07a82f70c52))))) (q (q (q (q (w 0x348a14fc5510c2a 0xaf403386870a2a 0x1a044a589590a6e 0x101a1b1c223014a) (w 0x1ff44ac805d1a76 0xbdc3148363053e 0x3a407b80f505ea 0x186c30a85510272)) (q (w 0x3de30a862881eb 0x115c17982370fa5 0xaf4036806700ca 0x1854145423781f6) (w 0x371c2a98db2853f 0x237445b8139046e 0x1b3c32f86770cba 0x3ea11bc1410cb2))) (q (q (w 0x203c6e385290486 0x8dc39884af0a26 0x193439d829f0e8a 0x8de0a0865d0dbe) (w 0x19c032827d0a29 0x19607d82bd0a4a 0x1ff44008c391076 0x14dc03242438c2a)) (q (w 0x88c05286811296 0x22dc36f8243046e 0x3d407b81410cba 0x1cec2ed8551000a) (w 0x193430a859d023a 0x196002873d0c36 0xeac4be8b99045d 0x10dc3b440f580fe)))) (q (q (q (w 0x69a07bc64d1d3a 0xb6402283fb0346 0x186c30a81330e8a 0xcbc0e34045827a) (w 0x3e208ec15b1bc2 0x354c022807f1a76 0x9e438a811d1cf2 0x1cf42ed85510272)) (q (w 0x183c326859d000a 0x116032816501d2 0x167402281370e75 0x1cf4099874501aa) (w 0xbd4032813d000a 0x1aba022c74905ee 0x81436585ff0596 0x29ec1e386b50dfe))) (q (q (w 0x291c36286c10b0e 0xb6423c813b07f6 0x3d47b984910d86 0x47473c87fb1aa6) (w 0x58438a825701ee 0x56c2a8813902ca 0x1cf4099874501aa 0x3d62ce864d000a)) (q (w 0x3d475c811d1cf9 0x372c1af40f58272 0x13c42b8805d1892 0x3c7c197832b01f6) (w 0x4e40ae823f0a6a 0x4cc3a280d50b3a 0x1cec02280050e7a 0x185430d860f01ea))))))) (q (q (q (q (q (q (w 0x3de03281650bb6 0x25f41af84e306fd 0x246c49340f99b96 0x21a41f7836108f2) (w 0x5bc273832f09e2 0x3e405288bd0d02 0x17403687431086 0x3dc13c819f01f6)) (q (w 0x1d1406a859d0272 0x1934002873d0266 0x183c07a873b008a 0x176c03286150c36) (w 0x344c20680f881ef 0x3ec02e840700be 0x1cec07b82bf1872 0x186c307804501ea))) (q (q (w 0x1d1439e80d50c2a 0x142ed80650266 0x6ca022c59d0272 0x28a032c41900fe) (w 0x1314026407f865e 0x1fb423b404d8862 0x4e42128e9d05b2 0x9642ed860f0c9a)) (q (w 0xa2c3a2857f01d2 0x3c207ac0450c2a 0x3d207bc8bd00fe 0x176c07480f7068e) (w 0x15fa07ac615008a 0x15ac74840f78516 0x4de3268f730436 0x96c2128d350121)))) (q (q (q (w 0xca42a0888f03a2 0x15ac051807f195e 0x21dc12c81390bbe 0xa2c3a2864d0b3a) (w 0x1a043c08ef080ff 0x1fe145874500fe 0x2e5209dc10b0bbd 0x1a042b5859507e6)) (q (w 0x4dc03f813b117a 0x197432c88dd0d9e 0x1d1407a80f70282 0x18542ce82590516) (w 0x256203fc0450bb6 0x88c7638ef100da 0xf142fc895881eb 0x20e462f41379ee6))) (q (q (w 0x144c119892f0eb2 0x15ac10381350656 0x3d41458745026e 0x1cec2ce8139000a) (w 0x12bc0858e9c81eb 0x270471841378c9a 0x10c2b5832f049e 0x4dc76388bd01e2)) (q (w 0x3dc07a828b0e8a 0x1407782f505ee 0x3da078c6150b3a 0x67c07d40f58c2a) (w 0x4e47b985f901ef 0x252c03680fa8277 0x58630d8ec71de2 0x97c5b88599032d))))) (q (q (q (q (w 0x5be2b5813504ca 0x58414f87450bbe 0x237430a859d000a 0x1cec07a81410cba) (w 0x1142ed807f01e2 0x3ec02e84ce82c3 0x4dc763894b09ce 0x5040b0828b0e8a)) (q (w 0x1fc39d80f101ea 0x193430a859d000a 0x1fe02285db0c36 0x96c47c81db05d1) (w 0x15ac2a082590146 0x101c21480fa81e3 0x3bc078873b1872 0x15ac085832b0ec6))) (q (q (w 0x143ca82bf1d72 0x176c30a859d0272 0x4743aa40ef808a 0x59430781390e2a) (w 0x9e207ac0ef00fe 0x4f417a82f712b2 0x1cf4099874501aa 0x1cec00280ef00fe)) (q (w 0x5b409d40fb81ea 0x1d1406a859d0272 0x3bc03f873d0266 0x11407a873b000a) (w 0x3dc7b9411d81f6 0x4e407c810b00ba 0x15ac0eb40f78c2a 0x21407b88bd1da6)))) (q (q (q (w 0x3d439d80fb023a 0x1d1439e816501aa 0x176c077807f0266 0x1cfc2ce8005008a) (w 0x67c0338294808b 0x1cc4714403d807a 0xf40a2407f8a36 0xf6331868b0282)) (q (w 0x167414581291db1 0x4e4022873f0c2a 0x1b0c130878a810b 0x1434074848b14b6) (w 0x140c084db1c06 0x3be022864d0b3a 0x28a407ac555085d 0x2a7c21e89210972))) (q (q (w 0x282423384a5143e 0x1364500889d0a1a 0x1d2c0c781f681ef 0x4e426c80f70306) (w 0x1d140778ed90e86 0x1854326859d0ed6 0x1cf404280450e7e 0x1e2a042cec5000a)) (q (w 0x3be00284ef08b6 0xe3c04782591c45 0x135c38183931df6 0x299c6898a1d15a6) (w 0xe6207cc415002a 0x3ee26c856b01e6 0x2cc08ece070725 0x1d5407780f68167)))))) (q (q (q (q (q (w 0x193409c873f0c1e 0x2140ad8133132a 0x112042cec5008a 0x1ce4002808500aa) (w 0x117c04682a0808b 0x2dc0a940858756 0x121c4be40ef8222 0x3bc00689770112)) (q (w 0x32077c015000a 0x6a07bcf7703e2 0x114094c0ef086a 0x2ba450e41379d8a) (w 0x4e66cc85b10ad6 0x3dc12c8ce502ad 0x14e209dc005011a 0x45600581150762))) (q (q (w 0x1d2c248831510a5 0x34cc36786d1108e 0x1d14254874f0922 0x4dc4ca87430516) (w 0x34841aa413d9d8a 0xfec145874506ca 0x4f43da880f103a 0x1d2409b89950e86)) (q (w 0x4f64ca84990c9a 0x164a078c0f102dd 0x76c6808b7104ca 0x3c62b580f103ce) (w 0x4dc4ca813d1db2 0x2684258801a827b 0x3b2409e8137008a 0x139414d4137827a)))) (q (q (q (w 0x159c6108632827b 0x1cec2c085bf011a 0x1d4c1498537117e 0x1d2c28286d3126a) (w 0x5dc3a78ec50756 0xa2c6908499026e 0x5dc0e58995008a 0x26544108137008a)) (q (w 0x5861b28354811b 0x1d1469087430e96 0x1ba439f81658516 0x23409b804502ee) (w 0x265424c864d132a 0x23661587491db2 0x32bc0e881490f55 0x9641948e1f1e02))) (q (q (w 0x3b12051c2070146 0x76c680834911f2 0x23402180a30a36 0x3b6409b804502ee) (w 0x472046cc2b0b3a 0x2c427f40a38516 0x4de145811d800a 0x48607b81211151)) (q (w 0x12e2077c0ef1d89 0x119c505845d01ea 0x44410c828f06be 0x9842868a09113a) (w 0x3b140bd800509b2 0x47608e8045026e 0x2e1209bc037032d 0x5267128b2514fa))))) (q (q (q (q (w 0x2c8c6bc88af1785 0x142c2a18a3882db 0x5be20a83a30d52 0x6e20c0c02d02ad) (w 0x85c0df4183842e 0x68e0d8873a831f 0x1cea0d8c1b50e75 0x21c39d41a98352)) (q (w 0x24e10b8092810f 0x7e2047c217011d 0x85c13541b3842e 0x6e60f6873a836b) (w 0x1cea040c0810e75 0x27cc39d407b80f6 0x72e4d6873a837f 0x1cea0e8c2171545))) (q (q (w 0x303c39d41d79206 0x39e073873a83db 0x1cea0fbcc5b0e75 0x324c39d41f998fe) (w 0x8be4c9873a840b 0x1cea11bcbeb0e75 0x241439d423f9946 0x93e6af873a8487)) (q (w 0x1cea12bcce50e75 0x36c439d42599112 0x97e66e873a84b7 0x1cea130cda50e75) (w 0xfdc39d426b9a32 0x9f66c4873a84f3 0x1cea147c2171d65 0x19fc39d4293905a)))) (q (q (q (w 0xa6e2e6873a852b 0x1f62103c217040d 0xea439d429f842e 0xaf63f2873a8543) (w 0x1cea165c9010e75 0x3c9439d42d98ba6 0xbd66f0873a85d3 0x2d0217bc21712b5)) (q (w 0x383c39d4315842e 0xcae6f9873a8653 0x353a161c2c30e75 0x2f4439d432f842e) (w 0xd26275873a868f 0x1cea1b1c9af0e75 0x22a439d438f8c4e 0xe8e10b8d688733))) (q (q (w 0x1cea1d4c4470e75 0x327c39d43bd9ee2 0xf1e59c873a878b 0x1cea1e7cd6b0e75) (w 0x85c38843f18866 0x9b610b826c87ef 0x1cea200ca490e75 0x280c39d4403947e)) (q (w 0x101e7c6873a880b 0x1cea206cf830e75 0xa0c39d44299e0a 0x10ce6f4873a8507) (w 0x1cea100c2010e75 0x2f3c39d443594b2 0x111e27a873a886f 0x1cea22ac2170d39)))))))) (q (q (q (q (q (q (q (w 0x1a9439d445f8d9a 0x121e2eb873a88ef 0x1cea267c54f0e75 0x199c39d422d845a) (w 0x139e721873a89c7 0x1cea275c6f30e75 0x14ac39d44f58d5a 0x141e37a873a8a0b)) (q (w 0xf5a04dc2170135 0x41c39d43d7842e 0x14a6451873a820f 0x1cea0dbc1b70e75) (w 0x7c439d43bb8776 0xcce199873a83e3 0x1cea0a5c14b0e75 0x53439d40eb81d6))) (q (q (w 0xb8e171873a829b 0x1cea1d7c3af0e75 0x85c07e41bd837a 0x95612a873a81fb) (w 0x1cea295cda30e75 0x1dc39d453598f6 0x92e125873a80ef 0x1cea0f7c1ef0e75)) (q (w 0xe4439d437586ea 0x216042873a8723 0x1fa09ac2170269 0x19439d407f842e) (w 0x85e7be873a80cb 0x1cea07bc0f70e75 0x93439d42398472 0xb7e16f873a849b)))) (q (q (q (w 0x1cea09dc13b0e75 0x4cc3a241218242 0x2340ad80ee8a87 0x4f40fe40ef808a) (w 0x131453d41fd82b6 0x4440a984bd0192 0x98c0b4454f888a 0x7c53d83d5098a)) (q (w 0x3403a81570192 0x1d3c1b283fb0a9e 0x30742a1813d0e86 0x1d244ca8dd502b6) (w 0x11404681331a42 0x3bc022808d03fa 0x7e76c8ec50e96 0x48c5b8826514c9))) (q (q (w 0x4ec10381db1a02 0x56c00284ff01e2 0x7c022808d0266 0xa00fc64d1db2) (w 0x56c09489a10962 0x2342a1801f008a 0x7e2ce801f10fa 0x552022c0e502a5)) (q (w 0x4cc0ad81530e1a 0x1400f873c811b 0x3be76c811d003f 0x3ba078cf3b1705) (w 0x1402a864d0b3a 0x280409b401f803e 0x14439c4055883a 0x114458f4051803e))))) (q (q (q (q (w 0x34cc27e8543015e 0x1c1c38986c11156 0x2be29b85ff0dfe 0x3472077c01f0e81) (w 0x4e4714411d8332 0x212414587a68247 0x7c15a83830f46 0x1b047bf41298f6a)) (q (w 0x25f4367899b06c2 0x12441d582971b96 0xae40648156826f 0x1c243b0868b02e2) (w 0x3a1c18682ed1da6 0xb3c29b8a8b0492 0x88c3fa84910c36 0x186c1458745026e))) (q (q (w 0x257c077873f132a 0x3bc07f874900a2 0x12444248222826f 0x22ac1458745052e) (w 0x1d3c167886f0d2e 0x4e609b80ef132a 0x233c32785a1057d 0x200461c883b047a)) (q (w 0x3bc16782b50272 0x1d4c07780ff026e 0x223408e8342826f 0x1c2417686990d16) (w 0x1d142488e871516 0x1ef208ec2cf0516 0x7bc3748111088a 0x47402e807b045e)))) (q (q (q (w 0x47616785370492 0x1f4c1fd899502c9 0x3bc39f811d026e 0x3b140288137132a) (w 0xdf208ec74f0e92 0x4763a9811d003e 0xa2c3dd849102c1 0x1f043df86450f72)) (q (w 0x308a09cc01f0f46 0x67c094886b05e6 0x21bc348884f047a 0xfec145821a8253) (w 0x1a5c45581290fa6 0x47409b899510de 0x265409c82cf0e9e 0x4a4400413b826e))) (q (q (w 0x4e4167813b0ffa 0x4a608e8137132a 0x1adc36580cf167d 0x1b9437183bf0d16) (w 0x249c30d804100d6 0x14dc0cf8c77034e 0x1f1432287b915f2 0x7c3d187c10f7e)) (q (w 0x4a4099854301fe 0x1d4c2a88137023a 0x1ae40a8be28083 0xafa067c01f14e9) (w 0x262c06784c50386 0x104467584b30616 0x15ac085806b12e2 0x144020828b0e8a)))))) (q (q (q (q (q (w 0x3a9c70f406b932a 0x12441aa83f307fa 0x1f043df87b915f2 0x2e52067c01f0f46) (w 0x1d2408ec49109f6 0x4a612e86971156 0x15ac03580cf059e 0x2654020828b0e8a)) (q (w 0x1a02035c01f06fa 0x346c0b040cf8216 0x1504210873307fa 0x3fc06787db0d02) (w 0x1ed43e48805101e 0x7c145874500d6 0x1ae020856b132a 0xa2c3a2811d057d))) (q (q (w 0xb3c2b589950216 0x3bc12e86971156 0x25d43e8410b8082 0x1d1408e87fd026f) (w 0x20bc455810b0ed6 0x97416786910d2e 0x1ac10385130ad6 0x25d2085c0ef0082)) (q (w 0x8cc3a282ef0dca 0x1f6c34081350516 0x42c3da880f019e 0x81c289899501de) (w 0x3bc07f804100d6 0x37c77c40419db2 0x5b4079406b82b6 0x6fa067cf6302ea)))) (q (q (q (w 0xb44d88a0b0ab2 0x3d8c4f689ff11a2 0x37e0ba80f712be 0x2a4c619839309ed) (w 0x3fe20a88a50a1e 0x482085c1031d89 0xf4441e4085810a 0x3b1426c8e071b96)) (q (w 0x1cfc30a828b0c2a 0x486020805112be 0x1d3c31b830b0449 0x1364504850d08ce) (w 0x313c7694135859e 0x1a5424589351ebe 0x14dc18686fd1516 0x4d477880a50ec2))) (q (q (w 0xa2c30d82cf0216 0x3bc090873f0c2a 0x12e209ac0510082 0x26c454f81398ab2) (w 0x21c29a84670862 0x122c360800d01da 0x227428686910222 0x249426c84531412)) (q (w 0x1d1409a82230fa6 0x7c439f86150516 0x104028810b056a 0x3c72076c12101de) (w 0x1ec43d2871f0a6e 0x2bfc11241118f5a 0x3b14167874f09b2 0x5e43a582cf0222))))) (q (q (q (q (w 0x42c077812101da 0x3682076c04100a2 0xfc05687b10a2a 0x87c15d82f30022) (w 0x213c0cf886b1442 0xd0c348882f0d06 0x1a642cd4011859e 0xb6c01fc53710de)) (q (w 0x2b47258010815b 0x3bc1678551033e 0x3b12008c0ed0e96 0x7c00880cf0116) (w 0x4676c80510082 0x2c9428e854d1685 0x212045c56b066a 0x4e44d8408581be))) (q (q (w 0x9ac319825908ba 0x28042338b5d094a 0x1364431850d1412 0x56c04281331d8a) (w 0xad402080510022 0x56c15a84ff0116 0x21602080110266 0x1fc46180a31d89)) (q (w 0x12e415280f480ff 0x117428e86370e2e 0x282410c835f08ce 0x7c26c81030a1a) (w 0x3b4c2458f5e803f 0x14dc1b2826910ba 0xb3c0cf807f1de2 0x7c11180a501de)))) (q (q (q (w 0x26542a1813302b6 0x1040288011010a 0x7c2b58148803f 0x46008815b0082) (w 0x8ec70b84270e55 0x4476c401f8466 0x2bc400640118ea6 0xc3c5598ef88083)) (q (w 0x42028c06b13de 0x2b2402340118c9a 0x132035c3ab089a 0x34ec33684bf00ba) (w 0x10c4298404d8756 0x196207806480ff 0x21612e88ad0239 0x42045c3ab0a71))) (q (q (w 0x8f42c140118b3a 0x2962e387448147 0x3c3a056c17f0b21 0x13a439a40cf80f6) (w 0x56c3c2815f02c6 0x460088c2a81bf 0x36145ae84ef1bbd 0x385a076c13302b6)) (q (w 0x32077c427081e 0x4439e40f58b52 0x42e03887488023 0x44649e8d2906fd) (w 0x23a46e5836d011d 0x11e00a83ab008e 0x23e1ed844f0185 0x143208ec39b0e85))))))) (q (q (q (q (q (q (w 0x4860bc8f2f0e06 0x127c25087031eb1 0x3bc18741218242 0x4676f801081df) (w 0x12d404f413585d6 0x2c041a280bd013f 0x8c06840bd8022 0x1bdc57c8e710cc6)) (q (w 0x291c53586d5092e 0x1d7476a87b91726 0x1f243df878d01c2 0xeac05e87c50ee2) (w 0x15942b38cf7073e 0x323428d83bd099e 0xa2c01041398022 0x4f63a0813b8022))) (q (q (w 0x11dc18883b10b75 0x22cc5c182610352 0x3234240868f032e 0x4f43a081498022) (w 0x12145ce41398272 0x2e0c02c87210466 0x14dc038810704fa 0x1d3c3e487bf0f82)) (q (w 0x446468139000a 0x17142e1881a80e3 0x24d46bf86710b02 0x14dc3498695108e) (w 0x1f5c3ed87d10a7e 0x146c1de85671d16 0x8c63741078022 0x1bb41b287130e8a)))) (q (q (q (w 0x4e629b8a4714d6 0xf7c6bf85c307e9 0x1964389884701a2 0x1d1434886930046) (w 0x1d8c33083910a7e 0x38409c87950ef2 0x41c3a980110672 0x15941cf83ab0e9e)) (q (w 0x33dc07083bd0ace 0xce4646851b099e 0x14fa068c01100e2 0x1d9416780018002) (w 0x1e5c40787d30ffa 0xeac070874f01a2 0x133c2b2861f19ee 0x32342a884a90a36))) (q (q (w 0x34600880710672 0xeac11c85630081 0x1060088c8d090e 0x1dcc1c8828b0f99) (w 0x10419c86010f1e 0x439b41078022 0x1544254873d059e 0x33dc30f87530022)) (q (w 0x1d24008874f191a 0x323467b80e1020e 0x4406880710672 0x14cc31287a08003) (w 0x22ac44c86710ada 0x1a5c32c882f126a 0x1d3c3a486910d2a 0x43411980e10682))))) (q (q (q (q (w 0xc04184830b081a 0x144c14584ab0e8a 0x3440208001099e 0x440388339191a) (w 0x1c61a8874e8003 0x1ff43e983fb0d61 0xeac02e823300e2 0x159c7b08b83073e)) (q (w 0x146c1de83af0aca 0x44000874f191a 0x102000c00107d6 0xeac2ae851b07d6) (w 0x247455040418022 0x1dc43df87c10a66 0x443dc878d0f8a 0x1e3c299877280e3))) (q (q (w 0x27c30c40d18022 0x304107409f8022 0x27e008809f17f6 0x1ba4006867b032d) (w 0x41e0088c8d07ba 0xd94676862f0281 0x196438980d1020e 0x46411983410d22)) (q (w 0xc2c190840d01d2 0x1c404f83010612 0x2f407085e30e8a 0x15941e28cf7073e) (w 0x146c1de84cf0542 0x440208001191a 0x42f280011042 0x6ec5798b6e8003)))) (q (q (q (w 0xc9c3248b0b09ca 0x42038c011021a 0xf4c00840d19796 0x39c35d8942820f) (w 0x4e60088bc90612 0x4209ec2850021 0xc5c008415f850e 0x58e190801082c3)) (q (w 0x420b2c31f0021 0x7cc008416983d6 0x5c6646801082db 0x420bac4410021) (w 0x464008411b8236 0x43608680108233 0x4208bc1170021 0xbfc00841138226))) (q (q (w 0x6fe17d8010834f 0x42084c1090021 0x43c00841018202 0x70e18d8010821f) (w 0x42082c1050021 0xc1400841eb8602 0x7ce183801083df 0x420fec3030021)) (q (w 0xc240084207864e 0x8664848010841f 0x420f2c1e50021 0xc7400841b98372) (w 0x96618c80108447 0x4212ec28d0021 0xbe400842658512 0x7a60f4801084d7)))))) (q (q (q (q (q (w 0x42142c3250021 0xbf400842878646 0xa3651e80108513 0x4214bca990021) (w 0x158c00842a595f6 0xafe5908010856b 0x4216dcb370021 0x75c00842eb8af2)) (q (w 0xbb62d3801083af 0x42177c9a90021 0x2fec00842dd85ba 0xbe6540801085e7) (w 0x42073c0e70021 0x32ec00842fb9602 0xbfe67c801085fb 0x420fbc1f70021))) (q (q (w 0x7e4008430190aa 0xc0e2d6801083f3 0x4211bc2370021 0x126c00843059ec2) (w 0xc2667d8010860f 0x42186ccf70021 0x255400843179832 0xc6e64880108633)) (q (w 0x4218ecb450021 0x2104008431f9b06 0xc8e64480108643 0x42192c6050021) (w 0x96c00843279b56 0x97e12f801084b7 0x421a2c3450021 0x16dc008426184c2)))) (q (q (q (w 0xd565bb801086a3 0x421b6c9a70021 0x22ec008427d84fa 0xe0e22c801086ff) (w 0x421dfcd970021 0xa7c00843c59d76 0xaf615e8010853f 0x42165c2cb0021)) (q (w 0x251400842298452 0xf2e1e5801087a3 0x421e9c53d0021 0x38fc00842d985b2) (w 0xba6174801087b7 0x421eecb270021 0xb0c00842f785ee 0xf7e77780108587))) (q (q (w 0x421fac5d90021 0x179c00840ab8156 0x1046355801087fb 0x421a3c3470021) (w 0x275400843118622 0x11064b680108843 0x421a4c3490021 0x361c008436386c6)) (q (w 0x113e6a68010889b 0x42228ca870021 0x200c00842d185a2 0xe3e1c7801088b3) (w 0x421d1c3a30021 0xb0400843a98752 0x11762fa80108583 0x421dec3bd0021))))) (q (q (q (q (w 0x219400843c7878e 0xfc61f8801088cf 0x42242c8970021 0x14fc00843f787ee) (w 0x12062408010892f 0x4224dc6110021 0x30bc00844038806 0x12c65e28010893f)) (q (w 0x42259cb0b0021 0x101c00844b9993a 0x10362068010880f 0x42214c4290021) (w 0x186400842838506 0x13ee546801089ef 0x4227ecc650021 0x3e1400840d381a6))) (q (q (w 0x14d631580108a2b 0x4229ecf790021 0x804008453f8caa 0x15064c680108403) (w 0x422a6c6570021 0xe14008454f8d3e 0x13362668010870b 0x42223c4470021)) (q (w 0x196c0084555958e 0x158e34780108abb 0x422b8c8f70021 0x121c008447788ee) (w 0x133e2678010890f 0x42116c22d0021 0x138c0084579952e 0x15fe6b9801089c7)))) (q (q (q (w 0x4219dc33b0021 0x13ac00840218042 0xace159801089d7 0x42282c5050021) (w 0xdec00845819792 0x160e5d9801086f7 0x422c8c9c50021 0x14a400843d787ae)) (q (w 0x164e42c80108a53 0x420dbc1b70021 0x89c00843bb8776 0x9061208010844f) (w 0x420a5c14b0021 0x3ac00841ab8356 0x5360a6801081d7 0x420fdc1fb0021))) (q (q (w 0xebc00842e385c6 0x166e4858010875f 0x422cec99d0021 0x62400845a191f6) (w 0x169e32480108313 0x42137c26f0021 0xe9400845338a66 0x16a64538010874b)) (q (w 0x421bac3750021 0x5f400843918722 0xf609a803c8023 0x81c2d384e510d9) (w 0x5f66f38196826b 0x478345a7860e 0x3054264863a8b5b 0x12cc27288c90376))))))))) (q (q (q (q (q (q (q (q (w 0x3262259c10d040e 0xa2c0ea85ab06de 0x2bc421981a91192 0x6c0068197034e) (w 0x16b400082b30a82 0x10ca0eac1b903ca 0xf2c2ae82d91456 0x14d21b7c10d0386)) (q (w 0xf2e2948175088a 0x15740cb88b30866 0x1f2a222c1b903ca 0x1be4235860b059e) (w 0x124425e8151098a 0xa2c3a284c101aa 0x69c21984450466 0x6c7ad800d032e))) (q (q (w 0x15047278e4d0efa 0x428c81d50566 0x20840dc81e50b5a 0x71421b41d58b5a) (w 0x250c2648cd0886f 0x79400d81a704d6 0x42d681b903aa 0x124409f8a5a88d7)) (q (w 0x1f543be8f5b0696 0x11ac7278e851c9a 0x16b40ea828b0e8a 0x4fe2d688210002) (w 0xa1410883bf0c71 0x2bc411c817d17b6 0xc342a0801b02ea 0x5409f85ad0002)))) (q (q (q (w 0xa2a0eac0011dce 0x2b6429842398b5a 0x131440783651542 0x1ad4367856d0aa6) (w 0x19641c3860111ba 0x29c452b865d0cbe 0xd9424a43bf81aa 0x1e3c3cc87910a6e)) (q (w 0x1d143cd879f0f2e 0xe0424880ae88d7 0x1dcc3bd87831e1a 0x2be452a40af8efe) (w 0x14841cf87b90c8a 0x7bc248830b13ba 0xefc06a80e90ea6 0x9dc254846b015e))) (q (q (w 0x7ba057c7450036 0x14844e6830b01d2 0x20143df866101aa 0x9dc05787950ef2) (w 0x8441087450036 0x4fc2d680010472 0x2be0008ee703aa 0x8477c84b30619)) (q (w 0xdbc765413f8266 0x4fc726877d10f6 0x4fe00085ad015e 0x4cc01080711df1) (w 0x7540008ee683ab 0x335209fc0af027e 0x4cc01080d10c16 0x409f89a30e9a))))) (q (q (q (q (w 0xb7c39c413f815e 0x35b4057813f1346 0x3d2c21940018002 0x203c5f687da815f) (w 0x19bc3c884910f06 0x28d41af413f8e8a 0x7565788971137a 0x3c1a11cc1710035)) (q (w 0x2dd43be42df82e2 0xdbe36486631c9e 0xb6405784c11285 0x69c13582df02ea) (w 0x40b881b90472 0x8e61e38c8a815f 0x4b405442d98a36 0x4be5768337025e))) (q (q (w 0x26426f838f09c5 0x2e0c0e7812f1a0e 0x304674819705de 0xd1c27b858106ae) (w 0xb64000412f84de 0x1e345388770839f 0xb6634c86630682 0x1de433083910f7d)) (q (w 0xb6436c848f0f2a 0x3d2c1b6828b0e8a 0x10341198f3b081e 0x83c18580e9021a) (w 0x11d41ef42ef83d6 0x6a423b8d0f063e 0x33a40cb8b83157a 0x73c177815f04ba)))) (q (q (q (w 0x2bc00081b70082 0xca41f28254839f 0x33a40cb817d0986 0x4e42c0820f0182) (w 0x65a12ac1b709ee 0x73c78342ef82c6 0xdbc09f8748877f 0xbe425f843114f2)) (q (w 0x121c14d804f0e8a 0x2f6c0d4805d001a 0x65c5c18abd03f2 0x6c0af825d19d2) (w 0x6dc05781cf077e 0xe3c4d140af8002 0x268a09fc15b0002 0x2bc0ad813f029a))) (q (q (w 0x265c11c40af8002 0x4fe05780011042 0x25c455a8c4307dd 0xaac5f089c703aa) (w 0x73e2f181e31192 0x2bc410813f1e0d 0xa0c28d83ae815f 0x4fe0b8831107ea)) (q (w 0x3419d81a30589 0x7ac1b683370636 0x4641308eaf063a 0xa4c226813f0236) (w 0x4fe6b6800502e2 0x24f2000c0af0002 0x2bc427380af805e 0x78e0008e2883ab)))))) (q (q (q (q (q (w 0x7e600081711d91 0x10d414281a9032d 0xb742c081ef001a 0x6a60f1848703f2) (w 0x80211cc0011d91 0x6a4141cec90956 0x16040008197041e 0x78c0fc81ef050a)) (q (w 0x40b88e368353 0x2bc42d341f98352 0xa6e16e8581001a 0x38dc155c4ab099d) (w 0x7e410781a90002 0x69c00d41a983c6 0x7e60d48171034f 0x88c1fe853d03ed))) (q (q (w 0x10d457880ae83ef 0x2be0f582f302ea 0x3ad432c8ca508dd 0x2bc41f6814306fe) (w 0x8b46288c6d00ba 0x38a4074813b1d92 0x65c25584b885f3 0x1fcc10381eb02be)) (q (w 0x50c02e8189090a 0x6401c431b81d2 0x58c142817d07da 0x1bea00cc1eb040e) (w 0x8cc1f783f31106 0x10d455e8af1005e 0x1b3c00c825d02ea 0x121c32f8659126a)))) (q (q (q (w 0x57c0be40398ea6 0xfb4126801906df 0x92434b87191156 0xe043b88537092e) (w 0x1d4c01c831b0ef6 0x2a2c16782d48033 0x7ac248830b18a6 0xa2c29b84ab0e8a)) (q (w 0x1d3c00c84cf18b2 0xbe471481f90ea6 0x6a00cc0010352 0x640578039837e) (w 0x121c0d480011c52 0xdbc0f5401983f2 0x16410383ed049a 0x572124c13b01c2))) (q (q (w 0x57657883ed06fe 0x75217cc1c3038d 0x16411481650816 0x405782f901c2) (w 0x7561168c52815f 0x924636815d02ce 0x7e400c8e29015e 0x660d48001090e)) (q (w 0x33c2057c97b046d 0x14cc2e5415d898e 0x1b5c67887b882cf 0x7e6185820708a6) (w 0x18ec02982e90765 0x11a4338856703ae 0x7e423381eb0466 0x196449a86910d9e))))) (q (q (q (q (w 0x2bc0b881670cbe 0x57c0f540538276 0x1214126836d032e 0x59e0b8805d0cca) (w 0x2aa40a184ad1c09 0x34b43c9878f02ce 0x119a029c0e900a6 0xbc4327830b0466)) (q (w 0x3c341c087710a6e 0x14c3b687730ef6 0x4ec3a7861f0aa2 0x1b3c05240538ea6) (w 0xdd432c828b194a 0x65c02e88b30286 0x3a42b1824b045a 0x1b3c0ae40a582e2))) (q (q (w 0xe4432c8601059e 0x314c145874514e2 0x314463682d5014a 0x6a4074800100a6) (w 0x476481e30032 0x1b14256864680a7 0x1ce406a878114f6 0x49c24883fb06ca)) (q (w 0xd9c16b8e9903ea 0x8463340a58a86 0x4cc39e80a5024f 0x66000801900a6) (w 0x1d22029ca2f099d 0x38a441040198032 0x2bc0738236814b 0x59e00080a482bb)))) (q (q (q (w 0x17413740198032 0x5060a0814501d2 0x2084083851b099d 0x5f42688a36820f) (w 0x15ac1f88451032e 0x13442cb414582e2 0x319a0d4cf3b045a 0x400c81b7028a)) (q (w 0x7742c483108033 0x15ac1f8851b0956 0x5720f1c171130e 0xea4188415d8a36) (w 0x9c10080990956 0xe3c1948cef0b2e 0x5c479d80f1045a 0x3822078c15d03c6))) (q (q (w 0x1a4413b84350d06 0xb3c1e981eb05e6 0x6600c823883eb 0x244a009c0131225) (w 0x7e60098237000e 0x146c0fc80011ea1 0x641f580190002 0x96a000c0191ada)) (q (w 0x200cc197050a 0x90427f400182ce 0x4420fcc00102cf 0x257c24381ed0302) (w 0x21c13741818482 0x3932114c1f108ee 0x62c78c81bb02a2 0x95c0e282331a42))))))) (q (q (q (q (q (q (w 0x14d40af8175032e 0x1114064802b0e82 0xa6c1cc8243060e 0x9043a2895f002a) (w 0x7e408b82290a32 0xd8c4a141518002 0x45c00d85410982 0x8e661882ca8377)) (q (w 0x7e408b82290375 0x8ba0a8c1510002 0x56c1cc81551342 0x408b822902a2) (w 0xb3c24b415183f2 0x1bec0db8144845f 0x111c5f183f301d6 0x8bc0ea81f112be))) (q (q (w 0x1b643698699126a 0x1cf40a882411102 0x8a40878abd0466 0x9e4642875303f2) (w 0x5c4138833b1bce 0x257c2238be307e6 0x7563a4800103e2 0x15cc7158f4d0c75)) (q (w 0x7ac0af8469032e 0x1a641e9422f86da 0x3dd462986d9059e 0x8b462581711dee) (w 0x21c242822f0996 0x2af40ea80af001a 0x7c41148101021e 0x9043a2873d02e2)))) (q (q (q (w 0x7560a881f90002 0x7560ea81511d91 0x5aa075c0eb06f9 0x21c0678175052e) (w 0x7e41958155052a 0x33e00081d502b6 0x3de0c0833b01ed 0x55c71b833b0311)) (q (w 0x33c080816b00f6 0x754075815b02a2 0x3dc0ab40cf8002 0x33c3a440eb92be) (w 0x101c09f810a819f 0x3d4207bc0cf0002 0x166a009c3eb0026 0x9bc18880870102))) (q (q (w 0x4c1618d6c8103 0x4e067800101ee 0x10428c82e31041 0x17042a540cf8026) (w 0x18c409684f91aba 0x2e425e819702a6 0x1ec35d8349077a 0x160428d85c909ee)) (q (w 0x8a41378311068e 0x45c009824102e2 0x8e40ba407b8002 0x4120801b1e0e) (w 0xc3205cc0cf00f6 0x15ec41040f7826a 0x45c00382410012 0x4c067807b0172))))) (q (q (q (q (w 0xb408840018002 0x121c121826f03da 0x8a2016c24112be 0x4a03dc02d02ba) (w 0x4c2f28001014a 0x4e28d82e28003 0x5c429484431285 0x1b6c0e28e34814b)) (q (w 0x65c048817309aa 0xef41a48443093e 0x13dc2c0826f188e 0x13fc07380a50272) (w 0x296009851b0002 0x2e626c8253097d 0x5c42bd80b10001 0x2400980e709ee))) (q (q (w 0x6341af40a5814a 0x10f425e40b191a2 0x2bc405840cf89aa 0x146414583cb1c0e) (w 0x33c00a80410536 0x11d415040b18002 0x11b411340e7863e 0x83467484e3099e)) (q (w 0x11dc0138b831456 0xd1c2c0828101ce 0x40b8826f0622 0x39e0dc83ca804f) (w 0x39c10782811dcd 0x405280270a32 0xbac135801a81cf 0x6a080c94309b2)))) (q (q (q (w 0x692085c0a5004e 0x393c78b80611b1a 0x10dc3be87d50696 0x10c4085815f032e) (w 0x1c08081e51286 0xa2c3a2802701ce 0x18600080a50162 0x250c03084c1041d)) (q (w 0x2c401380e7000e 0x350c27f4061814a 0x388a052c6310a16 0x133c67480e78652) (w 0xef42c084d1014a 0x57413783470aca 0xd32080c51b02e2 0x42e2ea82910546))) (q (q (w 0x38a2088c581032d 0x184764412d80c2 0x260414d413582e2 0xa140cb84ab0402) (w 0x9bc0f7820f0b02 0x4d410780610556 0x121c14d4139825a 0x18409c8ec8827f)) (q (w 0x33a41418cee8273 0x1604107813f0272 0x186030812d026a 0x4b6578837707dd) (w 0x121468780250911 0x27421682750716 0x13fc169850b0a1a 0x10400083c7017a)))))) (q (q (q (q (q (w 0xef41088c470aca 0x260c28540bd8a36 0x133c27a858d09fe 0x98425a84b7017a) (w 0x146c0008565077a 0xb7c0308f070232 0x1fcc0568274817b 0x2b60c48de70852)) (q (w 0x29428584ef0821 0x13fc6a180ad09a2 0x159426781f709d6 0x1222052c51b077a) (w 0x112c09583e71ac6 0x4b44c188c504e2 0x105427a84ff1a62 0x159462383bd014a))) (q (q (w 0x296243851b0002 0x1d02056c0bd1c51 0xa140be83ed07f2 0x5c409d830b02c6) (w 0x2f632c8691015a 0x47c01484ef0aa9 0x1ce208fc2f303d6 0x1d3c08f80bd0636)) (q (w 0x121c05680610002 0x395a05ec1710082 0x14e05e814100a6 0xcda08fc56304a1) (w 0xdfc08f812b8d1a 0x2e0c13c83ed041a 0x14dc2928199060a 0x197436f8c5918a2)))) (q (q (q (w 0x104056806100a6 0x133c28981710ea6 0x7d43a04053817a 0x7ac0af873d1456) (w 0x1d4c056805308ce 0x10405e8c6d02e2 0x2f60c280fe80a7 0x33a40af81eb02ca)) (q (w 0x51403280e71e76 0x5c40208053036e 0x182029c0ad0002 0x612032c053034e) (w 0xd7c034838d042e 0x4ec35e84d90ba2 0x158c515406984e6 0x1df41988e4e81ff))) (q (q (w 0x7ac13b84350332 0x381c3a280690072 0x408681190516 0x194056806101d2) (w 0xe60298ec900a6 0x39c674815f0035 0x402980650072 0x16bc3dc4039815a)) (q (w 0x395c5f28aef11c2 0x16141f9850b0916 0x14e3a282d90dee 0xa60f58029143d) (w 0x1bdc3bd8cf30f05 0xa418582d900a6 0x1d3c3a281dd0ace 0x409d828b09b2))))) (q (q (q (q (w 0x8cc01c80ad01d2 0x14e030817104c2 0x2f945778eff0f19 0x9f40cc80659cae) (w 0xc2c10683370d1a 0x9340e2819680d3 0x180455c870e823f 0x1d041cf83ff025b)) (q (w 0x15f424281d700ba 0x199209ac15f032e 0xe5a09cc14314e2 0x1b941a087c915f2) (w 0x295a0a2c74505b2 0x38ac1cf873d025a 0x11b453b811f026a 0x1a40f5827702be))) (q (q (w 0x1d3c267823302e2 0xcf2034c28b0e8a 0x13843b887850a6e 0x4b63bd87831132) (w 0xa2c3a7874500d2 0x133c00681490a26 0x464130823300a6 0x3a4000810d0236)) (q (w 0xe40b880ad00c2 0x1dec112877080a7 0x2e0c318819900ca 0xecc0e281d717ca) (w 0x12143a9804b0122 0xc2c103836d0fe6 0x12ac0ed81eb171e 0x409d828b0e9e)))) (q (q (q (w 0x2bc0b880ad01d2 0x12e01c806100a6 0x74c0a086590781 0x1a6056828a80cb) (w 0x101445983571579 0x92c2b1825f032e 0x2460b88001045a 0x33bc0828193066d)) (q (w 0x5c40de8467157a 0x3ad40d08600826b 0x9dc0af811f14ae 0x31640a2830b03d6) (w 0x197c32c86b50d22 0x1d3c3a281710a66 0x4d439e8c6d0466 0x144c02580690122))) (q (q (w 0x1840748053015e 0x143a025c039015a 0xef425a858d030a 0x103c79d810d0aca) (w 0x1e32029c17104c2 0x1ce45f2806515de 0x12ac0f5830b1cae 0x9841198f3b00a6)) (q (w 0xa2c0b8806101d2 0x19605680010096 0x5943f98d650311 0x7ac2078f4b032e) (w 0x78c07884ab026a 0x12c0db8065015e 0xe4056806102e2 0x13245a48a308097)))))))) (q (q (q (q (q (q (w 0x4345148a1f0c72 0x3b9c00d84d90236 0x18405680390096 0xe60258ec90002) (w 0x43413080ff1df1 0xe409984ff004e 0x294080404b82e2 0x12c0b8800102ba)) (q (w 0x12ac4c0823680c3 0x5c41378311027e 0xd4a032c0610096 0x158c12f81971166) (w 0xc3a034c1710496 0x2bc413c802f110e 0x40348ef906fe 0x1840b8803902b6))) (q (q (w 0x714187402f80ca 0x2960b8822f0123 0x5941438091032d 0x1cbc2ba812c815b) (w 0x33405785130a86 0x7ac0af811f19d2 0x2af411980a5015a 0x1a477c81050212)) (q (w 0x184032802f015e 0xe40ad81710096 0x3ba025cf07005f 0x107401b406182b6) (w 0x227426b8197149a 0x9642c9855d019e 0x8471b815b0a9a 0x201bc1330002)))) (q (q (q (w 0xdc77c815b1a5e 0x19601c804b005e 0x38dc1038057061d 0x3be4030806500af) (w 0xbc01c8001006e 0x6fc29d40378096 0x17cc17a80bf13f6 0x4cc017804b149a)) (q (w 0x43401c800102b6 0x12e0178ec9006e 0x3be4030810d00ad 0xe401780370096) (w 0x4bc0d4402f8002 0xbec79d84f501ce 0x92c1888565077a 0xbc0008171020e))) (q (q (w 0xbc4108f070a36 0x40298106806f 0xdc28d8f07005e 0xde01788211c52) (w 0x15941de809f099d 0x146c78381710622 0x5bc0e782548073 0x12e000802f0082)) (q (w 0xef44c384f5025d 0x6dc28d81710622 0xe601c8f070096 0xe5413a82050c0d) (w 0x1434316809d085a 0x27bc10880290a16 0xef42678abd096a 0x4640b88565188e))))) (q (q (q (q (w 0xbc00080131e0e 0x4e01c851b006e 0xe400980531e0d 0x2084714851b0002) (w 0x108c5264013805e 0x153c288850d0e06 0x28b4526402982b6 0x12844f787031df2)) (q (w 0xa60ad854f0052 0x6ea017c1670025 0x45c01780270162 0x14bc0f540278026) (w 0x9d416d81cb099e 0x10a45f18f49082a 0x5c42238305090a 0xde0bc817b12be))) (q (q (w 0xb401b81a708bd 0x4c000848701d6 0x8bc633402d804e 0x3455e8087090a) (w 0x7c41148237021e 0x9c017801302e2 0x9c764402d805a 0xc4400d4027805a)) (q (w 0x2a944e58c0c805b 0xd1c0818087013e 0x1ec1a4826f0622 0x1594710882103e2) (w 0x9c0098001132e 0xdc075402f82e2 0x265c0178117015e 0x4013801303e2)))) (q (q (q (w 0x4c15780268027 0x66c10282c48027 0x81c0b18d63032e 0x2f2013c17103d6) (w 0x133c14983ad0706 0xaf40f58213004e 0x17941de83cf0b36 0x1402083eb0a36)) (q (w 0x5c4009800100ee 0x166c28d8980804f 0x1dc137831107ea 0xbe0b880130002) (w 0x4c000807706a9 0x146c1f54001805e 0x9c0098001015e 0x35b40094001805e))) (q (q (w 0x153c77c40018002 0xbe0d1800c804f 0x400980811ad9 0x4c0b88d6c806f) (w 0xb0411f82a88073 0x1406d8087049e 0x12e08b8e288083 0x12c10c80410019)) (q (w 0x44c087802f0072 0x17940008013006e 0x16a477c40018026 0x1f14229881c8027) (w 0xb7c24c402f8f36 0x1c0c25e40378002 0x160424081968073 0x10601b80010a56)))))) (q (q (q (q (q (w 0x1d6c0e2836906ad 0x160413780010032 0x66016803709ee 0x1cf47408be518d5) (w 0x17413b85ed0e8a 0xb4000801904de 0x44200ccf070082 0xe9477c402d8a7e)) (q (w 0xdc7838581032e 0x1d6a029c0190082 0x10400c80530122 0x424c80370002) (w 0x14e238833e8033 0x62007c00f08a5 0x65a02bc171034e 0xd54714406582c2))) (q (q (w 0x15c00c80010802 0x1de1aa801880d3 0x1e543bc847d0f7d 0xb8203dc6e9172a) (w 0x1b6403d84d9030a 0x17b4185874505b2 0x7ec201868d07fa 0x984119810d01d2)) (q (w 0x1d4c02e85050032 0x402b81b11eaa 0x28aa03dc06900ee 0x206106812b02c2) (w 0x1964367848f1889 0x1cd2043c7390272 0x182447387dd1572 0x15f42b0839f0e72)))) (q (q (q (w 0xff40ca80870b16 0x1ec2f687450102 0x43413080770a0a 0x15c00c80e90002) (w 0x1204032407780d2 0x3c1c03b8e2880cb 0x15ac228819680ef 0x206185872880f7)) (q (w 0x9dc39e8be514ad 0x1ce409c808103d6 0x3cec20785ed0e8a 0x1dc00c80e904c2) (w 0x38a4034800100ae 0x97c032834e80d3 0x56c000852b0902 0x1a3405683fc80cb))) (q (q (w 0x4140848abd0776 0x19477c80650002 0x3c1c03480570032 0x166030805880cb) (w 0x2af203bc38f0299 0x164070840f020a 0x56c032807700c2 0x126402b801900d2)) (q (w 0x178400085ef0002 0x52c24c40198002 0x6441c1850680af 0x3c19640598a7e) (w 0x83413b8b830332 0xff4188873d0616 0x9040d5853f0ea6 0x400c8041006e))))) (q (q (q (w 0x3614173400f9e0e 0x54c14a8aa50622 0x164007815b0656 0x10412081ab0a7e) (w 0x6400080370666 0xb741b1800c801f 0x401b8333001e 0x65402b400f8032)) (q (w 0x3e00c8001001e 0x40f283330019 0x15c00c810f0226 0x178400c8001001e) (w 0x600085ef0002 0x6cc2ac83231c51 0x88c00085b30416 0x8414885e30016))) (q (q (w 0x322a007cc8b0ae2 0x30a2007c00f05f6 0x427f87410046 0x784185826b0026) (w 0x1d1401182208033 0xe1c3488053109e 0x1e6c794802f0f8a 0x9ac00980190efe)) (w 0x4e0f080010616 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,15704932439),(2,1581239),(7,869294795721490547),(8,986394431803498610),(9,344406966260206872746880327924825652936819),(10,14698537099),(11,130868618266211813188427790),(13,1917106),(14,72846340893923491622494343),(15,596756620471936598868056481839),(16,16980295873),(17,14429347855),(19,8302021227051547344929),(20,1121520016971513889),(21,14161666199),(22,9334872249898978459763),(28,1013430326776103066),(29,68009751991583458383241356),(30,1072090532207275337998464704534),(31,2454456322406842484918067816349728),(33,139104395567159),(34,64684246684888853013217414),(35,626468692793686942745235603503),(36,111611974123661),(37,10671579251),(38,4766908537162942745316768503562271),(40,9335174021312192692257),(42,41210631941395630689699694956866928785),(53,9298240006267967594703),(55,139103052914721),(56,9335169514414970069149),(57,240186966941230172021448769553),(61,9335137998011389788328),(63,63774047033422727061168154),(65,11437499269896189689875),(66,344405803104593280469449782231131922817056),(69,71032472540147878844317811),(70,819742553691799585),(71,9335174030111171854543),(73,7600707155339020124207),(77,557137702810698346883380805679),(80,9335115471219240435867),(81,13577312604388730609711),(83,15101255872),(85,87421711728785),(89,71032878418063697452327072),(90,1042382087327481035551121268758),(91,1058466322848080019),(92,5132063715993516147978562578890867),(97,9335174030111171772494),(98,1843286),(99,606657117106701645274896547980),(103,1013430326977052786),(104,120409476645021),(105,1013430877135839391),(111,623997043734002280382778056737),(113,132506319429747),(118,5132063720527209305414868398514209),(121,9335169526511544508630),(122,8117553767071521751154),(123,139102919442589),(124,72846451614926377840025758),(125,626472622171607639257981304946),(126,7600882804521855770671),(129,123709756268701),(133,7121262966002171396211),(134,14698127515),(136,94569409872026),(138,8670956120620299018355),(139,14698143899),(140,14698111123),(141,14698111115),(142,510065451919045489337372631072),(144,1121520016971522193),(145,1139543212648161395),(146,2535600811265664009480567834206240),(147,14631485633),(148,344405803104593311600175081023371229978656),(152,594279228830492691171216851059),(153,1761313),(155,7261657297508378042974403312410671),(157,16980123762),(158,12148170899),(167,66801158357498784466034839),(175,12148170866),(176,12953559221),(177,16980091061),(180,15772000427),(182,15771984011),(185,1139534415481421978),(186,98415552807026),(193,1035927981128998959),(195,1085491219147604110),(199,1035927981061619759),(206,9298194926832661831741),(214,1695927),(217,1053936882281431087),(218,7084346956007787855919),(223,12685041819),(224,1499200),(225,12953559197),(227,123155906789409),(228,68457675951880885720917222853313921056),(230,59489240974877389944358554225391034390),(232,851278747340455983),(237,16443531378),(243,9335137998015014060238),(244,11611234443),(247,12617859226),(249,103366039781530),(253,16980435137),(254,12617924762),(257,9298167925029865488417),(259,16980091037),(263,11946770586),(266,76472638710391065552306209),(269,871584749544235018415329902624),(273,16980123837),(277,542281209981927381692559122446),(280,1139543212646965297),(282,277330306866150151540777033775),(290,8117553800061971415155),(291,11806425149669825126432),(302,12013690994),(306,12282388627),(308,34155954825249060334985233),(310,1080969475833339951),(319,11437445227251558113302),(324,12684976283),(325,1761394),(326,8670992152169519923359),(327,1080963428250681391),(328,819754100241612915),(334,569469042572393745457619320846),(335,57128497300358411217584175),(338,129207382007947),(344,616564265563687257995042103411),(345,1917075),(346,120410080436338),(351,129205569691802),(358,76473745654670720167706769),(360,1058466322848481437),(370,8670983144970063683718),(374,1139534965237260402),(375,139100905898152),(379,1053940179675463727),(381,139101174317210),(382,120409141100703),(383,139101174431920),(384,103364831731866),(385,6936809037711749038195),(388,139104932954293),(390,139102919147677),(391,105563720646689),(394,7084346955458032042031),(395,118208238706835),(396,12416622746),(398,100617327837352),(399,129207314825355),(400,12617703571),(401,120410080772243),(402,139104597409985),(403,139100369076378),(407,70730646913613844368941103),(410,76473708761182573151199346),(418,139101174382762),(424,120960977100914),(430,2454451367623817491130020786528303),(437,954876934013198478),(438,16980091048),(441,8560329705973458714759),(444,8671010166567827783815),(445,8080637785668333068403),(446,15033958433),(450,139100905783329),(451,9150666030035837517881),(452,255032575083620988169172074518),(457,1058466323519627468),(461,279803768576604373966018437152),(462,1116998823077904544),(464,1139543212648005808),(465,1053945678844493871),(475,7896138808736783483019),(476,57128275416953138807308302),(481,307044495029346623428428890164),(482,106114483224721),(484,131954280636463),(486,626470204061646431275632189554),(488,846777345595490438),(490,435806883542358030672054009992),(491,66196326422718761686712367),(492,120410953375858),(493,9298023803246062305434),(494,12953313437),(496,100949106403997718168330257),(497,5801311425435917693062990772035606),(500,1013430327178698897),(501,1499250),(507,1053962723153567791),(510,846776797584769139),(516,101249935685653398408126478),(525,9335169517713907490961),(526,123709286916241),(527,76473745654671269923790993),(528,139104597278913),(530,76473450479735144071774322),(535,1099002567986659442),(541,2454456322406842629050850762940448),(542,120410819158130),(543,9335038901779036364947),(544,120960977617055),(548,963886882650996851),(551,120409141018783),(552,139104060088490),(554,5132063720829809704225341080231983),(555,8855364983772758269967),(556,1139534415481012383),(557,1139531664151781490),(558,134704872505458),(560,626472622171607635956560248947),(561,12987503189936136970272),(562,9298276029016866521177),(570,15235440754),(575,716157013214765191),(577,968361341395017863),(588,1892466),(589,8670789457197181001843),(590,1058466319291236430),(591,120960977658003),(593,136354476007638),(595,1013430876330262673),(599,4766908537161725260207902129643542),(600,120410617757855),(605,15705227457),(614,1099007516392710258),(617,1053968771272007719),(624,7084369466306188484638),(628,1121520013012082833),(630,7464223873909382567510261274902572),(632,1139527816330846322),(633,9335137998013873062076),(635,819748601005752435),(637,139100167594141),(638,132506923581613),(639,1117019165787865203),(644,1932165742687092768),(650,53801368292831764477640735),(651,1103499570611110003),(653,15436898419),(654,1139540463198052466),(657,5131994359914411147643331310567456),(659,108202698242195238399959087),(666,8338914725095779025010),(668,8080637785666051260531),(672,1917109),(673,704545),(682,139104597278877),(683,123709554925713),(687,115462613713011),(689,106115020177522),(692,76473450479741741410123921),(695,26296202859673312393682958),(696,139101174382746),(699,123707272192023),(700,120409476710557),(703,139104395952301),(705,139098959634589),(712,120408470012063),(716,1139540460714762354),(717,100617327558790),(718,120410953302163),(720,120407194779790),(722,9335169523761758806131),(729,9335169523759611019379),(730,986406527370879090),(732,8523409193480704614602),(734,1139543209829310579),(740,8670987648570161209459),(743,1139547609620979900),(750,1135043461982658740),(756,626470506330017346576241139827),(757,1103481976277581939),(761,70730462473201303516487794),(768,9150512907648506642489),(777,5111523784331150422737993079275552),(798,106390084357094681826557981),(807,34155991687204313848217632),(808,3514655),(809,67703240495681301704474656),(812,3383583),(816,9150593972441799458873),(822,1058466323049865370),(825,19647258394225192691089440),(827,3481903),(833,3383607),(848,1058466322847948881),(861,950359589014364275),(862,9335106467318923386994),(864,3383639),(867,3514711),(879,3449191),(888,299615645646426766220542205984),(905,3383631),(964,1080969473349263407),(1012,1058466873409659027),(1016,70730241089747271422132338),(1019,16624574865262352122691598),(1030,76473708761179823500034248),(1040,2039922),(1045,8154433776309922652310),(1047,3383655),(1048,2941249),(1050,1445673074652561430),(1059,3449209),(1060,299615645461891771489036132384),(1061,299616552525263421529146122272),(1062,596758433233301089616807788576),(1063,3383599),(1071,3481959),(1077,11142297321521979711530),(1079,11806425149669892284448),(1096,14508844018487257410519054),(1100,7261716728910819167369514036420638),(1103,1139543212648317130),(1104,19647258394216945615552526),(1109,3514721),(1112,24181431311148993462222862),(1115,3449143),(1120,1013431426891784399),(1121,1139534415280070816),(1127,34154552733070276633559054),(1128,123709286916303),(1132,195611453197918226425913270294),(1134,3449175),(1136,26599578080260235488083990),(1138,106115020226720),(1139,138554572169328),(1159,19647258394225192422604814),(1169,9335137998013872963760),(1172,19647110820264355939139598),(1173,14508844000472858901004302),(1174,9150670557827942449320),(1177,8892344074404670046384),(1178,3481969),(1183,9335169526511208890573),(1188,932332543839166602),(1190,968387732895285383),(1193,1139534415481356442),(1195,98967926169768),(1200,19647258394225192691040270),(1201,100615985488010),(1203,76170591763467142023053466),(1205,136343804387383),(1208,132505379938511),(1210,108202661326189092844003375),(1213,129207784136843),(1214,1058466322848465038),(1219,1139543212648317098),(1221,1139544862318485724),(1223,8265136746105329164432),(1224,9335110971469111836861),(1227,2040035),(1229,1139531116342493384),(1233,123158188507169),(1237,139104060407989),(1245,76171182131347190535807123),(1249,1085497268072218825),(1252,1139543212782157992),(1253,1013416029702013078),(1256,1085491220020134095),(1265,9150670557827942711496),(1268,123709622509772),(1276,1135043461982617789),(1277,136355885326525),(1280,1117016417008984224),(1286,126447528566823),(1287,1013397337668722827),(1292,1139539913039519898),(1294,1058466322915647686),(1296,36572404367797585294180384),(1305,16926990841650492131688462),(1307,1139543212648169641),(1318,86871888756769),(1321,1139539913509298381),(1335,42041784819369028507202486142413168672),(1336,10551929453568162258970),(1353,123709354016928),(1354,8670983144970466771151),(1362,98416425255046),(1371,596758433233301074223644999712),(1382,8301976199303757439023),(1387,9335174027361318961352),(1391,139102986346675),(1392,8670956116774760267930),(1401,130305953980587),(1445,986403230916870298),(1451,932333094467485841),(1452,8486479672687237652682),(1466,10551929453568162258958),(1470,96718677764131256539545629),(1471,1008911873942495263),(1489,15827815375333176762400),(1490,824246703410593939),(1492,1139543211977072800),(1496,132504104632497),(1499,9335137992516986142927),(1500,57124143269719434202447886),(1522,136352328237113),(1531,869295894964723857),(1535,136355885244596),(1536,138555109081203),(1541,986406526565638286),(1551,1058470171944542378),(1558,986404327542382734),(1560,117659959222411),(1562,824246153319137418),(1564,8486511180284925698087),(1568,1049465171377447046),(1572,927828394320977935),(1574,12322888959833724805134),(1582,1058469622188712090),(1587,2064602),(1589,26296202859679909463449614),(1593,8855365002462174257199),(1596,7600923336362504347663),(1605,2064499),(1626,7932816108707785031814),(1630,968383331963191431),(1635,57128054056024804384047118),(1648,1121502421430042769),(1663,1085491220020134100),(1664,1139544862318485692),(1677,136354474958935),(1680,136354475982937),(1693,1058466322848104590),(1695,9298086833846011830353),(1718,1917111),(1723,1139540463198101692),(1730,85771571175457),(1743,76473450479735145682534568),(1751,19647258430254539801411598),(1753,8486430115490425069607),(1763,9150620988537844391975),(1764,1085481323140030609),(1765,1058466322848489614),(1767,100949106358957323512569887),(1769,6125438744705404038538038238920710),(1771,11806425149670160719904),(1774,2398328957001978265617),(1781,1013416029702013070),(1787,1058466322915647623),(1792,932332544376094855),(1797,9335137998015349260457),(1798,968387730009702535),(1807,1139543212648169648),(1810,1139543211977146528),(1811,14508844018487257410486286),(1812,1785971),(1817,1085497268072161425),(1819,16913350874),(1829,131945757810735),(1832,1121528812259319953),(1833,136351656190009),(1835,117659959279639),(1836,10551893420373096783894),(1846,869298094189404320),(1847,279803768724178326555694850080),(1854,123155906691105),(1861,9150512902143969075257),(1867,8892393606853006991505),(1877,136355147104376),(1878,128658297274470),(1892,1917146),(1901,9298275991627162722397),(1905,113252852031503),(1907,2064618),(1916,105563720744993),(1920,1139543212648112304),(1921,138552827338838),(1923,1917043),(1928,128657894621280),(1935,8486322008206566809616),(1940,8855473083357954695207),(1941,72544035498842526474166311),(1947,1121528814205796521),(1952,1932097572630626336),(1967,1139534415279677585),(1974,72844864978737964850069660),(1987,1139531116678127770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc8c3368af30b65 0x4c0fe82910d76 0x322c7838e29001e 0x6600787408027) (w 0x41678a0d119d 0x243c18583fc805f 0x411e802f1b8e 0x4c7148c1f1dc6)) (q (w 0x1cf400080190a36 0x13840cf803e805f 0xbc3bd876d0f06 0x1d3c000800f0032) (w 0x1aec107402f9e0e 0x3c0178e29042a 0x1272009cc8b0026 0x2dd4017c05d00da))) (q (q (w 0x19e432885e30e8a 0x1d2c000823d10d6 0x3c1c714801303c2 0xc2c0f740378032) (w 0x8f47718001121e 0xdc60f8a0d0002 0x647838e290a36 0x1d3c39c873d0002)) (q (w 0x9ec16482b68033 0xfe02889a2806f 0xfc3e580df0405 0x3c00980190c12) (w 0xe8400581b2801f 0x88c2de8bb10522 0x1cd2009c2fb0ae2 0x660cb87dd1ca2)))) (q (q (q (w 0x1d02009c0131915 0x11840f085b30772 0x146c00089870ad6 0x3c1c7148c8b0083) (w 0x14c01184fe80a7 0xfcc11988b080a7 0x65c79b839f1e02 0x30c44f8ad703c2)) (q (w 0x13f400089870ad6 0x3c1c0718e291916 0x17c061801880af 0x4c029805700da) (w 0x13f430480e30002 0x3c39c851b1e0e 0x322c01f84fe8033 0x3c00c81330026))) (q (q (w 0x32c041400f8002 0x32404b80308027 0x389c1478371006a 0x5b41a6835f001a) (w 0x3e1c09e8e6d03c2 0x842b882fb0632 0x6650c81630002 0xc9a018c31905fd)) (q (w 0x322c0b18d01054e 0x178c3a940359e0e 0x1d143a08343059e 0x6442780d50d22) (w 0x67c645821f1256 0xbc7838e290002 0x3c1c71481930306 0x1d2c01a87390002))))) (q (q (q (q (w 0x58c1d04019801e 0x1d02017cf071916 0x472582330062 0x8cc007802f1916) (w 0x7ca00cc73d0032 0x58c56f89ab0ab2 0x322c714806f097e 0x3e7838019001e)) (q (w 0x3200cc1cd08f5 0x25ec08c83ab129a 0xbfc1568bfe805f 0x20ac24482330842) (w 0xbc1bb8891004a 0x3a401085e30046 0x46460f800d03c2 0x86a018ce290236))) (q (q (w 0x88401785cf033e 0x19dc367807906d6 0x197c32c8789159a 0x227c07481431122) (w 0xfcc14481e10756 0x46460f800d1bee 0x266a017c0010236 0x372c3a2836100fe)) (q (w 0xbc02e802312fa 0x294c1d583930062 0x38a4074851b0002 0x7840858344805f) (w 0x283410f82210466 0x8c0a1865f0cee 0x46407480010042 0xa2405040319c52)))) (q (q (q (w 0xd64c3856b113e 0x91c01b80131ba5 0x31e46d98dd7047a 0x4e036806708ae) (w 0xde0cf83c9043d 0x1fdc63985a312e9 0x43a5819f043e 0x38a401a8031005e)) (q (w 0x1b7c06a851b1916 0x29c432f86770cba 0x1a44009800f01d2 0x197c32c88b70cee) (w 0x3a40008a710cba 0x38a401a8031005e 0x4e28d800f1916 0x197c33b80370e95))) (q (q (w 0x4c3a280230286 0x47148031006a 0x322c00780e90a36 0x4e01a81e6801f) (w 0x3c1c39e800f0e71 0xbe0fd8740801f 0x248a018c379008d 0xd67058e1f05de)) (q (w 0xde4948231067d 0x784185845107f9 0xd4119821d1142 0x3545ba865f0cee) (w 0x10c00085ed0e8a 0x5b42b040358ad6 0xd4017403f8762 0xd67838739001e)))))) (q (q (q (q (q (w 0x340427985bf1099 0x58c2b440478ad6 0x1f6c3008e33008e 0xd40368c791892) (w 0x1ce400781fb0002 0x1784783856b0086 0x17b40074035801e 0x17ec2498234808f)) (q (w 0x167c13d881d0bfa 0x354635892910de 0x1964348865d108e 0x159c6bb405396ea) (w 0x7fc0e484ed100a 0x8f46eb8e270616 0x3a2c1c382cf0592 0x196449a869100a6))) (q (q (w 0x1d1406a8b750cbe 0x7ec28f8e29008e 0x401a8739001e 0x15e017800e806b) (w 0x3b8c0078035005d 0x3c2f080010e72 0xd62f0800e805f 0xd428f896b00a5)) (q (w 0x11c3a2873900ae 0x38a201ac001001e 0x401a805d0062 0x48c017800f1e0e) (w 0x322c39e8f07005e 0x343508502801f 0xbe00a84af1db6 0x3a018c0710619)))) (q (q (q (w 0x17bc00740358382 0x14e2f8800e808f 0x46c01f863103dd 0x3a01fc16d054a) (w 0x124421d40578bca 0x1ee43e487bf0f76 0x29ba02cc7c10f8a 0x8ac28b844909ba)) (q (w 0x9940368d210e92 0x1d0c0008e290a2a 0x3c3a7800500b2 0x16602b8053008e) (w 0x1f74232843b100d 0x239c6008f031022 0x14c02b80590c12 0x9142854059808e))) (q (q (w 0x373c626839f07e6 0xfcc2d2850a80bf 0x1bdc05185870ace 0x1fac3f18537002e) (w 0x102402f4061847a 0x136403680610e96 0x1d0c000823d1c52 0x15c0298047006a)) (q (w 0x392c00b406180b2 0x1f9c405805f0d72 0x18422b87d70f8a 0x3c0028e2909b2) (w 0x16402980470002 0x7f200bc7391916 0xfcc1858a37063a 0x78411988b112c2))))) (q (q (q (q (w 0x261c0098461073e 0x79c27e8001113e 0x146c000806d0eaa 0x65c18e832680a7) (w 0x16cc6248bb880b3 0x8cc02c819304ce 0x15ac0f3846103c2 0x14c3ee89870026)) (q (w 0x15c00b800f09fa 0xd400080470a36 0x6b439c86091e0e 0x122c2ab400f801e) (w 0x4cc0108b7e8027 0x5e304800f0eaa 0x4cc0ad8021004d 0x5c3aa8027801e))) (q (q (w 0x268a00bce290c12 0xce4645800f004e 0x39b2007ce29002e 0x5e2bc80d10386) (w 0x1ce2013c0211915 0x178c3a2400f801e 0x54c0128092806b 0x14e0c5804782aa)) (q (w 0x40498aa502b1 0x30e45d18db280af 0x19cc26280598d2e 0xc2c22081e10682) (w 0x2a9419080bb0b22 0x7f202fc001047a 0x36ca030c591198e 0xb1c032cc391cde)))) (q (q (q (w 0xc2c2a481df121e 0xb611e83fd005a 0x18d42a4860303bd 0x5a40e88af3032e) (w 0x110425884c5005a 0x8f4030849b0d76 0x25404b8061027a 0x17c0ac815300ba)) (q (w 0x1d3c21f8741047a 0x1784000818f001a 0xb650c800f0936 0x8f46eb80590ce5) (w 0xc2c22084c50e9e 0xa441ad81fd0892 0x784579830915ae 0x2427b85390e82))) (q (q (w 0x3c0008a19005a 0x38a42f0803508e6 0xb60078f070096 0x11c02b84fb0315) (w 0x62a01ac001001e 0x11c714805981ee 0x3c1c00780010936 0x1794007804b005a)) (q (w 0x6540d9402d9916 0x17e17b84f70522 0x126c00080931969 0x1740304067801e) (w 0x2df439b40698182 0xcba037c7550e9e 0x3427b849b03d2 0xb400780010bc6))))))) (q (q (q (q (q (q (w 0x26ec78340718bc2 0x26441eb40779c52 0x2dc0b483ab0fd2 0x1e67148f07183e) (w 0x3c000807100ee 0x1c62f0851b005a 0x1de700802b0abd 0x12c016800f00e2)) (q (w 0x6b40164071801e 0x126c006402d80e2 0xb61be802c80e3 0x3c006849b1e0d) (w 0x2f9403288ce80ff 0x302c262805d0e82 0x3c00085ed093e 0x346c5f2811c80cb))) (q (q (w 0xb43a087490103 0x38a2041c0010e9e 0x1d3c041874500ca 0x62a032c02d00fe) (w 0x322c0a980318062 0x20e00780dd0906 0x2d2040c0810e81 0x1740ac80c91a36)) (q (w 0x1a44349884f043a 0x2014330879510de 0x8f404187450102 0x78401687410002) (w 0x3c032800909ee 0x34ea032ce290e9e 0x4783855f00d2 0x343a7823d001e)))) (q (q (q (w 0x1d047148001002a 0x3c032807700ca 0x704032c00f0096 0xfc2cd806080d3) (w 0x3c0008c8b0046 0x17461a40239e0e 0x8c08a859b00c2 0x392c783800f0002)) (q (w 0x38a403280690002 0x38a40188c8a8047 0x36c23f81531c02 0x194016800f0046) (w 0x8e1be800f0096 0xb34193826712ad 0x3c55285911916 0x2bcc088402d8016))) (q (q (w 0xb342ca854512ce 0x2ac04c80970b2e 0x13f4016815902a6 0x41fb89970b92) (w 0xd43aa402d801e 0x8c0058609005a 0xc2451b8956805b 0xb342b58987083e)) (q (w 0x1fc2f1802c8063 0x9fc3a5402d9c52 0x1c4007403f8e7a 0x322c70f8f0680c3) (w 0x5640498099012e 0x19600580d9062e 0x15ac50c8e33087d 0x2c011800f006a))))) (q (q (q (q (w 0x3c1c714807f1916 0xb4011806509fe 0x2e000800f00fe 0x407b803100a5) (w 0x8c0038c8b132e 0xb6714800f0016 0x118402081930369 0x56402e80010bda)) (q (w 0x3742418c8b001e 0x3c00484f702d2 0x99c7198d9e8063 0x10ac0d78372806b) (w 0xd422a81b50b1e 0x8c000846109fe 0x15642ad83a702d2 0xd600484f70a72))) (q (q (w 0x1f7439a8d3f00e5 0x322a020c60908ca 0x8c0058031006a 0x402f8e29005a) (w 0x2e0058009000e 0x26451b402d8be2 0x5640c5819707b6 0x3f42c8829f0412)) (q (w 0x166c1e88ba501ae 0x54a018c001001a 0xe7c020800f00b2 0x2406d847f0a72) (w 0x401681150062 0x2c011800f0bca 0x2e78387491c52 0xc8c03e898f02a5)))) (q (q (q (w 0x34ec05b83ab0fd2 0x2c00780611c52 0x22469d8e288047 0x3c1c005800f0046) (w 0x62005c00b035a 0x12c005401986ca 0xc5a005c37d001e 0x184007806702ee)) (q (w 0x9c0054023800a 0x8e783800b0046 0xc0c1a6828f0521 0x322c00282230ae2) (w 0x8c00080090906 0xc92016c00b001e 0x142b585710bd6 0x402f802d1916))) (q (q (w 0x24003800b000a 0x1d40aa40238046 0x2c0118026805b 0x1e2011c00f0096) (w 0x1672013c1fb0a36 0x9c64540318756 0x2c002800100c2 0x3c1c00780231c1a)) (q (w 0x146a013c00f0096 0xd642e48ae10a5a 0x38a401083ab12ce 0x2c1ee8023004e) (w 0x22c714400b801e 0x9e00283b68047 0x3c025800b1e0d 0x19c0bc83168017)))))) (q (q (q (q (q (w 0x17c4005800f00c2 0x24c0bc8152806b 0x14e61680bb0083 0x64c4e1826d0075) (w 0x5a42ac805b09fe 0x54c552820f07b6 0x31740bc8121083a 0x12c401c835b02e6)) (q (w 0xd408a806100a6 0xee00780010016 0x18243e586130fb9 0x7f4107830b03c2) (w 0x14c0b9803b00ae 0x454005800100c2 0x56201dc00f006a 0x45401d89630082))) (q (q (w 0x2c0078001006a 0x40c71440359c52 0xd601a800b001e 0x38a201dc17916ad) (w 0x13643f440318062 0xac2020c00b1c52 0x13fc50e83191882 0x16e4460815307b6)) (q (w 0x1fa405b80c106f6 0x2c007866d0756 0xc40208e2900c2 0x38a2018c03500c2) (w 0x2c01a803105ca 0xc67838035035a 0x122421c80b91915 0x38347148c5d13d2)))) (q (q (q (w 0x4003805f197a 0x3742f1800909ee 0xd6018800b001e 0x38a2016c1790059) (w 0x14e098804182e6 0x17a431985170081 0x2401a80530ad6 0xc40168007008e)) (q (w 0x322c000800f0016 0xd401880090046 0x262c09840079e0e 0x38a40b984d90a2e) (w 0xb400485f11916 0xc400380db1c02 0x1e783800f0016 0x2a421180391c51))) (q (q (w 0x2fdc50081d900b6 0xf7424d826319c2 0xc040b081970176 0x940308317057e) (w 0x2c0bd89cb1bd6 0x26a004c005001e 0xc5c05d80090abe 0x5ec002800100c2)) (q (w 0x3c4e58deb004a 0x38a2004cf070016 0x1c0ad800b08b2 0x12c645800f0012) (w 0x264108007801e 0xa2a005c00707d5 0x3ca42b7400f800e 0xe6c3bf84570f36))))) (q (q (q (q (w 0x2f943a087490e86 0x1d1469084991346 0x240038001001e 0x196434880368047) (w 0x1ce43a18e5900da 0x8c0078e570e82 0x245f280011346 0xc600384988047)) (q (w 0x24a201ac0a70045 0x1cf403688d91e56 0x24a201bc7390e86 0x1d0201cc23d1dc6) (w 0x106a01bcbe5006e 0x3be4187838509e2 0x3db40cb4041800e 0x389467f859909de))) (q (q (w 0x3cc28e836d125a 0x10401b856b066a 0x8c01880351cae 0xfac00480070002) (w 0x283446c4023800e 0x208472940358e7a 0x401a8742806f 0x643a540358e72)) (q (w 0x1b7c46e88b70002 0x396432e873d0033 0x1d0c39c8e530002 0x3c3a28e57006a) (w 0xd601889a30e82 0x3c7c0ce817f003d 0x1cf446c8f29033e 0x24a432c8691067e)))) (q (q (q (w 0x1b472c80391bba 0x8c3a180010aee 0x1ce401880350e82 0x1cf400c80c4803f) (w 0x394c0008e590cba 0x1d0400f87430aee 0x6639c80350062 0x1a24363801308f1)) (q (w 0x1d2c0cf83650576 0x1d0c72b84e917ca 0x150c77c873d061e 0xd400c815b0266) (w 0x1c1f580010062 0x6605380348027 0x1b400380371465 0x1cf4000800304ee))) (q (q (w 0x1d1400987410e86 0x3b9a00cc0191cae 0x3be418784e90082 0xd4009801902b6) (w 0x4e0098d6d0e72 0x6608b83d902e5 0x1d241be811d0e9d 0x245f2800f1a42)) (q (w 0x1fc200fc0010e82 0x8e08b82fd0b6a 0x262c18584c50ca5 0x11741be82331a02) (w 0x34843a08007084a 0x45c00f8009001e 0x4943a940358026 0x1d043a4837d0eaa)))))))) (q (q (q (q (q (q (w 0x3c690874517ca 0xd639e80350012 0x22ac28081370435 0x1a4434b83f3105e) (w 0xdb4262833f146e 0x34044c5837d0616 0x40f3851303b6 0x319c6908741000e)) (q (w 0x3c018874517ca 0x1cf401a801f0012 0x13147a08688803f 0x1d2c0cf8523056e) (w 0xc13b80010ea6 0xc469087450e92 0x2f94007801f06fa 0x7c77387410012))) (q (q (w 0x9a438a401f8e7a 0x43a787430e96 0xde053801e806b 0x3401cc9f90999) (w 0x283c0168459089e 0x45c067803502f2 0xc4003828b0e8a 0xd6009801f0012)) (q (w 0xb60bc802d0089 0x8ec6d780630e85 0x1cdc38a8313033e 0x133401687550e96) (w 0xd407d810308ba 0x408b828b0062 0x7c3a08013000e 0x149a01ac00917ca)))) (q (q (q (w 0x1d2c29b886f1062 0x43a187530e9e 0x24b47af8314808b 0xcd4079804300f6) (w 0x11e00380010ad6 0x1d14022804b98ce 0x1c01a8499006e 0x4c5f2801f0e82)) (q (w 0xe404640358012 0x45c22c844f019e 0x1d2a01bc15b000e 0x1d4c245874306ba) (w 0x4c0768f5f0e9e 0x319c00085430e82 0x12640258be5003e 0x1c01a8133006e))) (q (q (w 0x1cf4004801f0026 0x1d141e68002806b 0x6426c895302e6 0x45c01a801f000e) (w 0xde01a8ee70026 0xed4618804f0b41 0x254c67f84a506b2 0x45c067801909b2)) (q (w 0x2401b8ee7000e 0x4e01a801f0026 0x2c00980351d91 0x1a44341803e8017) (w 0x2f943a08e5710de 0x400780090e9e 0x4e018800707d6 0x1db43bc80850f05))))) (q (q (q (q (w 0x106455b40198ad6 0x646ee87530e2a 0x1d142b58d210e82 0x61200ccbe51cae) (w 0x27444f18e9709de 0x3cc00c84151752 0x4c2b5800f011e 0x2c1f580010062)) (q (w 0x151c00e4019800e 0xc2a0819702ea 0x272200ec0070086 0x1c7455b8dc90a82) (w 0x46ee801d0f3e 0x1ce400a800707d6 0xbb44b8880d0e82 0x14640098e570e8a))) (q (q (w 0xfac5f280310032 0x128c69080070016 0x118a00ec009001e 0x9dc01e85230db2) (w 0x3ab42698eab1e22 0x1cf400080070006 0x348400e87410e72 0xc400c8e570e8a)) (q (w 0x1c1f58009001e 0x116c06385548007 0x6140248207021a 0xd441c683ef012e) (w 0x2d64252857f1266 0x3c5db82ed09b2 0x1af449f8ba90a32 0x2c00380190006)))) (q (q (q (w 0x3b2400980090062 0x14402040038032 0x20d2001c0031346 0xb445a5806f01d2) (w 0xad40068df70002 0x4e00a80070756 0x104c02e87890539 0x37dc00080131b96)) (q (w 0x1c1d582b5001a 0x2382009c00b002a 0x61c07483611a42 0xeac3a28d3b12fa) (w 0x174506856e8033 0x2f9400080130032 0x1c00583eb0e8a 0x319c00383eb0e7a))) (q (q (w 0x3c72b80310006 0x1d0400383eb0012 0x4e39c80031dce 0x1c00a84db01e9) (w 0xc6338ee71bee 0x268c18784171df2 0x2522001c00b0026 0x4e1d58d3b056a)) (q (w 0x319c0038117002a 0x3200cc00b0006 0x7608b80151c02 0x45c00a8e0d02e9) (w 0x7e0038ec90036 0x193c42582990785 0x14dc5108493091a 0x8f40cf86f11092)))))) (q (q (q (q (q (w 0x1d143a9874f0e96 0x2f940188001001e 0x1d0400383eb0012 0x4a43a940358c3e) (w 0xa2c023856b0e8a 0xc40048be50006 0xd43a0800707d6 0xd600383eb0e7a)) (q (w 0x1a2469085090e91 0xac15c81730882 0x9dc08b801d0192 0x7c00d82b31d92) (w 0xfac0048be50006 0x1cf401a80070016 0x6400dc00707d6 0x1c08b8012803b))) (q (q (w 0x7400d8ee68027 0xacc08b808c8037 0x105c0a78156803b 0x361403e803b094e) (w 0x1d040ad85831186 0x2c001801b06fa 0x38da00cc0190017 0x1c1f58019003a)) (q (w 0xe005801b0006 0x2e00180070275 0x1b9423c85f70a4d 0xd9401e856f0d92) (w 0x1d4c3a5806d033e 0x1d1400380010e86 0xc002800f1cae 0x1cf439c80090062)))) (q (q (q (w 0x3b9a00cc003000a 0x1b3c017401b8016 0x1341f1810d0cb2 0x1d2400383ab056a) (w 0x395c3a2800b0032 0x246908003000a 0x3b9c007800b18ce 0x23446fb401d8016)) (q (w 0xad423a800d152a 0x5407c83ab00d6 0x746338015800e 0x3b9c00180190016) (w 0x1439e87390016 0x5dc0a9400b8006 0xf8423c87150192 0x18f436787130d82))) (q (q (w 0x1d4c3a5873706ca 0xf7400087430eaa 0xc3a280210062 0x45c004800f1a42) (w 0x4a00cc7490016 0xc08b8019004e 0x84633800f0016 0x3b9a009c003001e)) (q (w 0x2c00f80230446 0xc0098ec9000e 0x4e00180130976 0x26c4fd84cd0059) (w 0x45c06980b3089e 0x12640bd80050002 0x846338003000e 0x260018009001e))))) (q (q (q (q (w 0x37ac012828b01c9 0x3b2415981171396 0x2c00280130012 0x319a004c003000e) (w 0x4cc01080070022 0xc00481c71cfa 0x840148c668017 0xc00580090266)) (q (w 0xf140998055001f 0x240ad8017149a 0x2262008c0030016 0x1a2442f8651028e) (w 0x17416382bb0d0e 0xcc13183d506a6 0x10bc289800d032e 0x33c18f80e9037e))) (q (q (w 0x177400884cd087a 0x3c72b8543073a 0xfa40998021002a 0x1d2c0cf8a4d078a) (w 0x1c24c815b002e 0x14004873d0016 0xe22006c0010006 0xd3c11981e1058e)) (q (w 0x1c0b088e50ac6 0x67c0998e5702b6 0xc00280090e7a 0x109c549400f8002) (w 0x1d2c0078011001a 0x240ad8017149a 0xc00580070932 0x3e0998126801b)))) (q (q (w 0x3600680030012 0x440af81610745 0x29341e285f309aa 0x56c0038001002e) (w 0x34001800b0012 0x14d2000c00d1d92 0x54c12e80bb051a 0x3c0ad8117011a)) (q (w 0xc00280090002 0x1b000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h12 h61 h76 h95 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2546950 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4137,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1087 18),Z2025,(R u123 Z3099 123)⟩,⟨Z340,(R Z1260 u17 17),(R u123 Z2204 123),Z3560⟩,⟨Z647,(R (R Z1495 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3860⟩,⟨Z819,Z1799,(R (R Z2880 u55 55) u64 64),Z3978⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4165,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1155 u31 31) u55 55),Z2054,(R u61 Z3183 61)⟩,⟨Z401,(R u18 Z1306 18),Z2266,Z3635⟩,⟨Z669,Z1533,Z2604,Z3903⟩,⟨Z936,(R Z1877 u33 33),Z2922,Z4049⟩⟩,⟨⟨(R u1 Z207 1),Z1196,Z2102,Z3318⟩,⟨(R u65 Z452 65),(R u123 Z1371 123),(R Z2327 u125 125),Z3716⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),Z2680,(R (R Z3925 u12 12) u76 76)⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z2966,Z4073⟩⟩,⟨⟨Z309,Z1224,(R u98 Z2151 98),Z3465⟩,⟨(R Z560 u76 76),Z1438,Z2363,Z3789⟩,⟨Z781,Z1746,(R (R Z2750 u119 119) u125 125),Z3951⟩,⟨Z1023,(R (R Z1983 u47 47) u55 55),(R u127 (R u123 Z3049 123) 127),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),Z2039,(R u63 (R u61 Z3125 61) 63)⟩,⟨Z344,Z1273,(R Z2218 u111 111),Z3578⟩,⟨Z652,(R (R Z1499 u95 95) u125 125),Z2476,Z3864⟩,⟨(R Z826 u76 76),(R u34 Z1813 34),Z2897,Z4030⟩⟩,⟨⟨(R u65 Z127 65),(R Z1176 u95 95),Z2058,Z3195⟩,⟨Z405,(R u82 Z1325 82),Z2276,Z3649⟩,⟨Z700,Z1539,(R (R Z2620 u55 55) u59 59),Z3909⟩,⟨Z949,Z1887,(R u123 Z2940 123),Z4055⟩⟩,⟨⟨(R u65 Z227 65),Z1202,(R Z2114 u97 97),Z3327⟩,⟨Z512,Z1395,Z2333,Z3724⟩,⟨Z751,Z1646,Z2693,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z2992,Z4077⟩⟩,⟨⟨Z318,Z1228,(R u98 Z2158 98),Z3493⟩,⟨Z618,(R Z1446 u76 76),Z2368,Z3800⟩,⟨Z791,(R Z1770 u33 33),(R Z2778 u50 50),Z3959⟩,⟨Z1057,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3056 123) 127),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4157,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1115 82),Z2043,(R u63 (R u61 Z3135 61) 63)⟩,⟨Z348,(R Z1285 u81 81),Z2229,Z3614⟩,⟨Z657,Z1514,(R (R Z2486 u111 111) u128 128),Z3875⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),Z4039⟩⟩,⟨⟨Z139,(R (R Z1181 u95 95) u119 119),Z2064,Z3223⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),Z2307,Z3680⟩,⟨Z719,Z1545,(R u123 Z2640 123),Z3915⟩,⟨Z960,Z1898,Z2947,Z4061⟩⟩,⟨⟨(R u65 Z237 65),Z1213,(R u34 Z2122 34),Z3337⟩,⟨Z529,Z1403,Z2345,Z3760⟩,⟨(R Z772 u111 111),(R (R Z1656 u95 95) u128 128),Z2700,(R (R Z3937 u12 12) u76 76)⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z3004,Z4105⟩⟩,⟨⟨Z329,Z1232,Z2166,Z3506⟩,⟨Z622,(R u61 Z1457 61),Z2374,Z3829⟩,⟨Z805,Z1781,Z2787,Z3966⟩,⟨Z1065,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3063 123) 127),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4161,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1135,Z2047,(R u63 (R u61 Z3139 61) 63)⟩,⟨Z388,(R u18 Z1297 18),Z2250,Z3619⟩,⟨Z663,Z1528,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3897⟩,⟨Z917,(R u98 Z1840 98),Z2912,Z4045⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1189,Z2091,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z446 65),(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3688⟩,⟨Z724,Z1606,(R Z2670 u50 50),(R (R Z3919 u12 12) u76 76)⟩,⟨(R Z965 u81 81),Z1905,(R u123 Z2954 123),Z4067⟩⟩,⟨⟨(R Z296 u66 66),Z1217,(R u34 Z2132 34),Z3460⟩,⟨Z551,Z1424,Z2358,Z3764⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1735 98),Z2736,Z3944⟩,⟨(R u82 Z1010 82),(R u98 Z1950 98),(R Z3015 u114 114),Z4111⟩⟩,⟨⟨Z333,Z1236,(R (R Z2195 u47 47) u59 59),Z3542⟩,⟨Z634,Z1478,Z2381,Z3848⟩,⟨Z812,Z1791,(R Z2802 u114 114),Z3972⟩,⟨(R Z1072 u81 81),Z2017,(R (R Z3092 u59 59) u64 64),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4138,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1088 18),Z2028,(R u123 Z3101 123)⟩,⟨Z341,Z1262,Z2211,Z3572⟩,⟨Z648,(R (R Z1496 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3861⟩,⟨Z823,(R u34 Z1802 34),(R (R Z2881 u55 55) u64 64),Z3979⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4166,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1156,Z2055,(R u61 Z3184 61)⟩,⟨Z402,(R u82 Z1316 82),(R Z2272 u76 76),Z3639⟩,⟨Z671,Z1534,(R (R Z2615 u55 55) u59 59),Z3906⟩,⟨Z937,Z1880,(R u61 Z2930 61),Z4050⟩⟩,⟨⟨(R u1 Z211 1),Z1197,Z2103,Z3321⟩,⟨Z455,(R u123 Z1383 123),(R (R Z2328 u111 111) u125 125),Z3719⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2690,(R (R Z3928 u12 12) u76 76)⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z2968,Z4074⟩⟩,⟨⟨Z310,Z1225,(R u98 Z2152 98),Z3467⟩,⟨(R Z561 u76 76),(R Z1443 u76 76),Z2364,Z3791⟩,⟨Z785,Z1751,(R Z2751 u125 125),Z3952⟩,⟨Z1038,(R (R Z1984 u47 47) u55 55),(R u127 (R u123 Z3050 123) 127),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),Z2040,(R u63 (R u61 Z3126 61) 63)⟩,⟨Z345,Z1274,Z2223,Z3579⟩,⟨Z653,Z1500,(R (R Z2482 u111 111) u128 128),Z3866⟩,⟨(R Z829 u76 76),(R u98 Z1826 98),Z2898,Z4034⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1177 u95 95) u119 119),Z2059,Z3220⟩,⟨(R u1 Z417 1),(R u82 Z1328 82),(R u61 Z2282 61),Z3651⟩,⟨Z701,Z1540,Z2630,Z3912⟩,⟨Z950,Z1892,(R u123 Z2941 123),Z4056⟩⟩,⟨⟨(R u65 Z231 65),Z1210,(R Z2115 u97 97),Z3328⟩,⟨Z524,Z1398,Z2339,Z3745⟩,⟨Z752,Z1649,(R Z2694 u114 114),(R (R Z3934 u12 12) u76 76)⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z2997,Z4078⟩⟩,⟨⟨Z319,Z1229,(R u98 Z2160 98),Z3495⟩,⟨Z619,Z1447,Z2369,Z3813⟩,⟨Z792,Z1777,Z2781,Z3960⟩,⟨Z1058,(R Z2006 u111 111),(R u127 (R u123 Z3057 123) 127),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4158,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),Z2044,(R u63 (R u61 Z3136 61) 63)⟩,⟨Z349,(R Z1286 u81 81),Z2231,Z3616⟩,⟨Z658,Z1516,Z2488,Z3881⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R (R Z2907 u119 119) u128 128),Z4040⟩⟩,⟨⟨Z173,Z1182,Z2068,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z426 1),Z1337,Z2309,Z3683⟩,⟨Z721,Z1546,(R Z2643 u119 119),Z3916⟩,⟨Z961,(R Z1900 u97 97),Z2948,Z4062⟩⟩,⟨⟨(R u65 Z238 65),Z1214,(R u34 Z2125 34),Z3339⟩,⟨Z530,Z1407,Z2354,Z3761⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1657 u95 95) u128 128),(R u61 Z2708 61),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),Z3010,Z4108⟩⟩,⟨⟨Z330,Z1233,Z2170,Z3536⟩,⟨Z628,(R u61 Z1465 61),Z2375,Z3830⟩,⟨Z806,Z1782,Z2788,Z3969⟩,⟨Z1069,Z2011,(R u123 Z3068 123),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4162,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1151 u31 31) u55 55),Z2051,(R u63 (R u61 Z3140 61) 63)⟩,⟨Z396,(R u18 Z1299 18),Z2254,Z3620⟩,⟨Z664,Z1529,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3900⟩,⟨Z922,(R u98 Z1841 98),(R u61 Z2917 61),Z4046⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1190,Z2093,(R Z3228 u125 125)⟩,⟨(R u65 Z447 65),(R (R Z1366 u31 31) u59 59),(R Z2324 u111 111),Z3690⟩,⟨Z725,Z1623,(R Z2671 u50 50),(R (R Z3922 u12 12) u76 76)⟩,⟨(R Z966 u81 81),(R u34 Z1906 34),Z2958,Z4068⟩⟩,⟨⟨(R Z298 u66 66),Z1218,(R u34 Z2134 34),Z3462⟩,⟨Z555,Z1425,Z2359,Z3774⟩,⟨Z777,(R u98 Z1736 98),Z2745,Z3945⟩,⟨(R u82 Z1011 82),Z1958,(R Z3016 u114 114),Z4112⟩⟩,⟨⟨Z334,Z1239,(R (R Z2196 u47 47) u59 59),Z3543⟩,⟨Z643,Z1479,Z2435,Z3849⟩,⟨Z813,(R Z1793 u97 97),(R Z2804 u114 114),Z3975⟩,⟨(R Z1074 u81 81),Z2019,(R (R Z3093 u59 59) u64 64),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4139,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1089 18),Z2031,(R u123 Z3106 123)⟩,⟨Z342,Z1267,(R u123 Z2212 123),Z3575⟩,⟨Z650,(R (R Z1497 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3862⟩,⟨(R Z824 u76 76),(R u34 Z1810 34),(R (R Z2883 u55 55) u64 64),Z3980⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1158,Z2056,(R u61 Z3185 61)⟩,⟨Z403,(R u82 Z1319 82),(R Z2273 u76 76),Z3641⟩,⟨Z694,Z1535,(R (R Z2616 u55 55) u59 59),Z3907⟩,⟨(R Z940 u17 17),Z1881,(R u61 Z2931 61),Z4053⟩⟩,⟨⟨(R u1 Z212 1),Z1199,Z2109,Z3324⟩,⟨(R (R Z507 u66 66) u76 76),(R Z1388 u95 95),Z2329,Z3721⟩,⟨(R (R Z749 u31 31) u47 47),Z1643,Z2691,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),Z2969,Z4075⟩⟩,⟨⟨Z314,Z1226,(R u98 Z2154 98),Z3488⟩,⟨(R Z562 u76 76),(R Z1444 u76 76),Z2365,Z3792⟩,⟨Z786,Z1763,(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨Z1051,Z1988,(R u127 (R u123 Z3051 123) 127),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4155,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1113 82),Z2041,(R u63 (R u61 Z3127 61) 63)⟩,⟨Z346,Z1280,Z2226,Z3602⟩,⟨Z654,Z1503,(R (R Z2484 u111 111) u128 128),Z3868⟩,⟨(R u18 Z891 18),(R u98 Z1827 98),Z2901,Z4035⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1179 u95 95) u119 119),Z2060,Z3221⟩,⟨(R u1 Z420 1),(R u82 Z1329 82),(R u61 Z2284 61),Z3661⟩,⟨Z713,Z1541,(R u123 Z2634 123),Z3913⟩,⟨Z951,Z1893,(R u123 Z2942 123),Z4059⟩⟩,⟨⟨(R u65 Z232 65),Z1211,(R Z2116 u97 97),Z3333⟩,⟨Z525,Z1399,Z2342,Z3756⟩,⟨Z755,(R (R Z1654 u95 95) u128 128),(R Z2697 u114 114),(R (R Z3935 u12 12) u76 76)⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z2998,Z4103⟩⟩,⟨⟨Z320,Z1230,(R u98 Z2161 98),Z3496⟩,⟨Z620,(R u61 Z1454 61),Z2370,Z3826⟩,⟨Z793,Z1778,Z2782,Z3964⟩,⟨Z1063,(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3061 123) 127),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4159,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1126,Z2045,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z384,(R u18 Z1290 18),Z2235,Z3617⟩,⟨Z659,Z1525,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128),Z4041⟩⟩,⟨⟨Z174,Z1184,Z2076,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z437 65),Z1341,Z2311,Z3684⟩,⟨Z722,Z1547,Z2647,Z3917⟩,⟨Z962,(R Z1901 u97 97),(R u123 Z2952 123),Z4063⟩⟩,⟨⟨(R u65 Z239 65),Z1215,(R u34 Z2128 34),Z3445⟩,⟨Z531,Z1412,Z2356,Z3762⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1723 34),Z2732,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),(R Z3012 u114 114),Z4109⟩⟩,⟨⟨Z331,Z1234,(R (R Z2191 u47 47) u59 59),Z3539⟩,⟨Z630,(R u61 Z1466 61),Z2377,Z3831⟩,⟨Z807,Z1789,Z2793,Z3970⟩,⟨(R Z1070 u81 81),Z2014,Z3071,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4163,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1153 u31 31) u55 55),Z2052,(R u61 Z3149 61)⟩,⟨Z399,(R u18 Z1302 18),Z2255,Z3632⟩,⟨Z665,Z1530,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3901⟩,⟨Z924,Z1850,(R u61 Z2918 61),Z4047⟩⟩,⟨⟨(R u1 Z205 1),Z1191,Z2096,(R Z3229 u128 128)⟩,⟨(R u65 Z449 65),(R (R Z1367 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3697⟩,⟨Z726,(R (R Z1628 u31 31) u64 64),Z2678,(R (R Z3923 u12 12) u76 76)⟩,⟨(R Z967 u81 81),(R u34 Z1910 34),(R Z2963 u125 125),Z4069⟩⟩,⟨⟨Z300,Z1222,(R u98 Z2145 98),Z3463⟩,⟨Z556,Z1427,Z2361,Z3784⟩,⟨Z779,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3946⟩,⟨(R u82 Z1012 82),(R (R Z1979 u47 47) u55 55),(R Z3017 u114 114),Z4113⟩⟩,⟨⟨Z335,Z1247,(R u123 Z2199 123),Z3553⟩,⟨Z645,Z1481,(R (R Z2456 u47 47) u64 64),Z3854⟩,⟨Z817,(R Z1794 u97 97),(R Z2805 u114 114),Z3976⟩,⟨Z1076,Z2020,(R (R Z3094 u59 59) u64 64),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4140,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),Z2034,(R Z3123 u128 128)⟩,⟨Z343,Z1268,(R u123 Z2216 123),Z3577⟩,⟨Z651,(R Z1498 u125 125),Z2474,Z3863⟩,⟨(R Z825 u76 76),(R u34 Z1811 34),(R (R Z2884 u55 55) u64 64),Z4019⟩⟩,⟨⟨(R u65 Z126 65),Z1167,Z2057,(R u61 Z3187 61)⟩,⟨Z404,(R u82 Z1323 82),(R Z2274 u76 76),Z3642⟩,⟨Z695,Z1536,(R (R Z2619 u55 55) u59 59),Z3908⟩,⟨Z948,Z1886,Z2932,Z4054⟩⟩,⟨⟨(R u65 Z221 65),Z1200,(R Z2112 u97 97),Z3325⟩,⟨(R (R Z509 u66 66) u76 76),Z1394,Z2332,Z3722⟩,⟨(R (R Z750 u31 31) u47 47),Z1644,Z2692,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),(R Z2990 u50 50),Z4076⟩⟩,⟨⟨Z317,Z1227,(R u98 Z2157 98),Z3489⟩,⟨(R Z563 u76 76),(R Z1445 u76 76),Z2367,Z3794⟩,⟨Z787,(R Z1769 u33 33),Z2753,Z3957⟩,⟨Z1053,Z1997,(R u127 (R u123 Z3055 123) 127),Z4120⟩⟩⟩,⟨⟨⟨⟨Z88,Z4156,Z88,Z88⟩,(R u82 Z1114 82),Z2042,(R u63 (R u61 Z3128 61) 63)⟩,⟨Z347,(R Z1282 u81 81),Z2228,Z3613⟩,⟨Z656,Z1512,(R (R Z2485 u111 111) u128 128),Z3872⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1828 98),Z2904,Z4038⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1180 u95 95) u119 119),Z2063,Z3222⟩,⟨(R u1 Z421 1),(R u82 Z1331 82),(R u61 Z2295 61),Z3670⟩,⟨Z717,Z1542,(R u123 Z2635 123),Z3914⟩,⟨Z953,Z1894,Z2946,Z4060⟩⟩,⟨⟨(R u65 Z233 65),Z1212,(R u34 Z2119 34),Z3335⟩,⟨Z528,Z1401,Z2344,Z3758⟩,⟨Z761,(R (R Z1655 u95 95) u128 128),(R Z2699 u114 114),(R (R Z3936 u12 12) u76 76)⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z3003,Z4104⟩⟩,⟨⟨Z328,Z1231,(R u98 Z2163 98),Z3505⟩,⟨Z621,(R u61 Z1456 61),Z2371,Z3828⟩,⟨Z797,Z1779,Z2783,Z3965⟩,⟨Z1064,(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4160,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,Z2046,(R u63 (R u61 Z3138 61) 63)⟩,⟨Z387,(R u18 Z1293 18),Z2240,Z3618⟩,⟨Z660,Z1527,Z2525,Z3896⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),Z4044⟩⟩,⟨⟨Z186,Z1186,(R Z2089 u33 33),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z443 65),(R (R Z1363 u31 31) u59 59),Z2320,Z3686⟩,⟨Z723,Z1552,Z2652,(R (R Z3918 u12 12) u76 76)⟩,⟨(R Z964 u81 81),(R Z1903 u97 97),(R u123 Z2953 123),Z4064⟩⟩,⟨⟨Z287,Z1216,(R u34 Z2131 34),Z3452⟩,⟨Z550,Z1421,Z2357,Z3763⟩,⟨(R (R Z775 u95 95) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2733,Z3940⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R Z3013 u114 114),Z4110⟩⟩,⟨⟨Z332,Z1235,(R (R Z2193 u47 47) u59 59),Z3540⟩,⟨Z632,(R u61 Z1467 61),Z2380,Z3832⟩,⟨Z811,Z1790,Z2794,Z3971⟩,⟨(R Z1071 u81 81),Z2016,Z3091,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4164,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1154 u31 31) u55 55),Z2053,Z3177⟩,⟨Z400,(R u18 Z1303 18),Z2261,Z3633⟩,⟨Z666,Z1532,Z2594,Z3902⟩,⟨Z935,Z1852,(R u61 Z2919 61),Z4048⟩⟩,⟨⟨(R u1 Z206 1),Z1192,Z2097,Z3317⟩,⟨(R u65 Z450 65),Z1369,(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z735,(R (R Z1629 u31 31) u64 64),Z2679,(R (R Z3924 u12 12) u76 76)⟩,⟨(R Z969 u81 81),(R u34 Z1911 34),Z2965,Z4070⟩⟩,⟨⟨Z308,Z1223,(R u98 Z2148 98),Z3464⟩,⟨Z557,Z1433,Z2362,Z3787⟩,⟨Z780,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2748 u119 119) u125 125),Z3949⟩,⟨Z1021,(R (R Z1982 u47 47) u55 55),(R u127 (R u123 Z3045 123) 127),Z4114⟩⟩,⟨⟨Z336,Z1251,Z2200,Z3559⟩,⟨Z646,Z1490,(R Z2457 u47 47),Z3858⟩,⟨Z818,(R Z1796 u97 97),Z2859,Z3977⟩,⟨(R u18 Z1081 18),Z2021,(R (R Z3096 u59 59) u64 64),Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
