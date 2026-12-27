import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2573637 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3178789) (lf 90119) (lf 90119)) (lf 86322065875085) (lf 103916399648923) (lf 8265118743802991411352)) (node (node (lf 15944059559947) (lf 3473755) (lf 15944059559947) (lf 15944059559947)) (lf 123705863938201) (lf 127008023109831) (lf 194621209362531)) (node (node (lf 7674566190327676371080) (lf 113259898847256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102816082649227) (lf 14832738445) (lf 1135037413930401964)) (node (node (lf 84628054252200188107210760) (lf 128656685744206) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 132503030833297) (lf 1089990970954113170) (lf 1121530463204868280))) (node (node (node (lf 4764917767) (lf 3506479) (lf 4764917767) (lf 4764917767)) (lf 8117414157133615890572) (lf 68723839311925) (lf 1810525)) (node (node (lf 43432789811215) (lf 3309929) (lf 43432789811215) (lf 43432789811215)) (lf 1368103) (lf 14027399367) (lf 1044962122311188646)) (node (node (lf 10403094675) (lf 138548935098396) (lf 10403094675) (lf 10403094675)) (lf 7315365933) (lf 53331750412365) (lf 7852679267)) (node (node (lf 7969714099905612644488) (lf 138553498501216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1482805) (lf 16443449557) (lf 2040049))) (node (node (node (lf 40133315338247) (lf 3375425) (lf 40133315338247) (lf 40133315338247)) (lf 1318945) (lf 9298023808193998979228) (lf 139103053766869)) (node (node (lf 113811198713999) (lf 3309941) (lf 113811198713999) (lf 113811198713999)) (lf 7046766631) (lf 12175328519691929477130) (lf 128108608430249)) (node (node (lf 10182981059645553156114) (lf 131953073193006) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1360112928808026126) (lf 114912858284177) (lf 68727329415253)) (node (lf 50031738740763) (lf 12685090997) (lf 118761685926086) (lf 3350935))) (node (node (node (lf 1812062219) (lf 3424585) (lf 1812062219) (lf 1812062219)) (lf 53330676293661) (lf 178126521466952) (lf 9298154428528259072156)) (node (node (lf 26939175837705) (lf 86871082516496) (lf 26939175837705) (lf 26939175837705)) (lf 1400875) (lf 1679437) (lf 1941613)) (node (node (lf 87421443301511) (lf 123157785346106) (lf 87421443301511) (lf 87421443301511)) (lf 62126769446957) (lf 63228026216531) (lf 942167)) (node (lf 102815008776331) (lf 136901614280857) (lf 66526426767385) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (lf 121506572230797) (lf 103366643826842) (lf 1558296054712647754)) (node (node (lf 86321394720907) (lf 3318163) (lf 86321394720907) (lf 86321394720907)) (lf 106113677861009) (lf 963883583378350214) (lf 16242262243)) (node (node (lf 7674638256168252833928) (lf 126454038577176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 837765199746654346) (lf 1504246261309063238) (lf 1657386792527921232)) (node (node (lf 119307280507029) (lf 123159664394326) (lf 119307280507029) (lf 119307280507029)) (lf 8855301943827497320592) (lf 6241853525) (lf 1711436585662906428))) (node (node (node (lf 11208302727) (lf 3277107) (lf 11208302727) (lf 11208302727)) (lf 10551681742394114621454) (lf 106115557187765) (lf 53332555816989)) (node (node (lf 25840603750407) (lf 3457387) (lf 25840603750407) (lf 25840603750407)) (lf 1324114368224616454) (lf 14564335817) (lf 66528037642343)) (node (node (lf 12013723795) (lf 113260301500446) (lf 12013723795) (lf 12013723795)) (lf 15906218155) (lf 53331750412305) (lf 7718330451)) (node (node (lf 7969822190145161560200) (lf 131957099724906) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7852171315) (lf 9003002018649834406036) (lf 1974465))) (node (node (node (lf 84122371432583) (lf 3506497) (lf 84122371432583) (lf 84122371432583)) (lf 53328528793629) (lf 1441187618913452080) (lf 139103053766813)) (node (node (lf 96217938911367) (lf 3449251) (lf 96217938911367) (lf 96217938911367)) (lf 3825541129) (lf 129207314784459) (lf 59930564976683)) (node (node (lf 117108525703317) (lf 1753174) (lf 117108525703317) (lf 117108525703317)) (lf 792729753094504590) (lf 123709085556881) (lf 13724918087124272185396)) (node (lf 85232590831888008332066826) (lf 16443220149) (lf 1777753) (lf 3547567))) (node (node (node (lf 9597722763) (lf 3359055) (lf 9597722763) (lf 9597722763)) (lf 53330676293649) (lf 14228750536) (lf 1585320401323098144)) (node (node (lf 82209907429036952849055752) (lf 105562780467216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 58827831894059) (lf 5436448781) (lf 68726792478797)) (node (node (lf 118208171532423) (lf 138550948364346) (lf 118208171532423) (lf 118208171532423)) (lf 62125695639569) (lf 120410953392339) (lf 8121131097)) (node (lf 120409073868939) (lf 1116998273120764072) (lf 123709622509769) (lf 3424537)))) (node (node (node (node (lf 1006706695) (lf 3309863) (lf 1006706695) (lf 1006706695)) (lf 121506572181645) (lf 1548349) (lf 121510733439179)) (node (node (lf 774704907479523466) (lf 3473761) (lf 774704907479523466) (lf 774704907479523466)) (lf 8265006124671624741008) (lf 7047028807) (lf 7047274535)) (node (node (lf 5570207763) (lf 138548666662936) (lf 5570207763) (lf 5570207763)) (lf 3288703019) (lf 114912858267791) (lf 16175177961)) (node (node (lf 119307817394325) (lf 128657491050586) (lf 119307817394325) (lf 119307817394325)) (lf 32439150206995) (lf 6241820693) (lf 16980484317))) (node (node (node (lf 13355835527) (lf 3473717) (lf 13355835527) (lf 13355835527)) (lf 88521357615255) (lf 139100906021045) (lf 68725987057741)) (node (node (lf 87420906365067) (lf 3309933) (lf 87420906365067) (lf 87420906365067)) (lf 127005338427527) (lf 15638012041) (lf 66528037642281)) (node (node (lf 14161436819) (lf 128653464518686) (lf 14161436819) (lf 14161436819)) (lf 12684992653) (lf 62128917192777) (lf 134706483585203)) (node (node (lf 50029859676187) (lf 138554572243056) (lf 50029859676187) (lf 50029859676187)) (lf 4094074901) (lf 5973401623) (lf 3187075))) (node (node (node (lf 900803498022609030) (lf 3195205) (lf 900803498022609030) (lf 900803498022609030)) (lf 35736342749201) (lf 11806208974138999439392) (lf 123709890863261)) (node (node (lf 6420178585566483398790) (lf 3391869) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11342766217) (lf 120410416439435) (lf 1630361895557480490)) (node (node (lf 17044108140563) (lf 1917034) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 8855446076609906966728) (lf 139104664576213)) (node (lf 120407194837147) (lf 35737953542169) (lf 53332287348761) (lf 3195149))) (node (node (node (lf 10403045515) (lf 3539279) (lf 10403045515) (lf 10403045515)) (lf 123705863954589) (lf 56630687948871) (lf 123709890961617)) (node (node (lf 114908697059465) (lf 128652524994576) (lf 114908697059465) (lf 114908697059465)) (lf 10994736874783114616842) (lf 14027432139) (lf 13429734148749316948012)) (node (node (lf 963857191810515078) (lf 126456722931776) (lf 963857191810515078) (lf 963857191810515078)) (lf 97318524526737) (lf 133604958691475) (lf 8120901689)) (node (lf 1286173) (lf 1531963) (lf 119311441666201) (lf 3375389)))) (node (node (node (node (lf 1543626759) (lf 3326251) (lf 1543626759) (lf 1543626759)) (lf 8117288054694580748428) (lf 68723839311931) (lf 120960977617098)) (node (node (lf 43431850270731) (lf 3162467) (lf 43431850270731) (lf 43431850270731)) (lf 1417385) (lf 7047159881) (lf 128108608643239)) (node (node (lf 3422773267) (lf 105563585773596) (lf 3422773267) (lf 3422773267)) (lf 4094042157) (lf 114363102478478) (lf 132506789224625)) (node (node (lf 119307817394313) (lf 126458870415456) (lf 119307817394313) (lf 119307817394313)) (lf 133602810945683) (lf 14832804051) (lf 2072825))) (node (node (node (lf 7305658333200028598407) (lf 3473723) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 87971601793174) (lf 106115557138589) (lf 123709890978005)) (node (node (lf 96216999387271) (lf 3457393) (lf 96216999387271) (lf 96216999387271)) (lf 1384489) (lf 58829979639883) (lf 132506789404873)) (node (node (lf 46731190542357) (lf 1425454) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 132505178595533) (lf 134156727763122)) (node (lf 32437673615379) (lf 12416622771) (lf 119311441748167) (lf 3260675))) (node (node (node (lf 1006739467) (lf 3342661) (lf 1006739467) (lf 1006739467)) (lf 35736342732825) (lf 12953526433) (lf 9298167940976811344076)) (node (node (lf 7600842271574581174406) (lf 3539325) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 15637815465) (lf 981897982156300426) (lf 129758144512170)) (node (node (lf 47830836371463) (lf 2064508) (lf 47830836371463) (lf 47830836371463)) (lf 35737416622097) (lf 8855446076609772716176) (lf 991347)) (node (lf 120407060603019) (lf 66524816023577) (lf 66526426865689) (lf 3457297))) (node (node (node (lf 13624369291) (lf 3424597) (lf 13624369291) (lf 13624369291)) (lf 106113677910161) (lf 127007486189767) (lf 15101272225)) (node (node (lf 114910844559501) (lf 86871619387416) (lf 114910844559501) (lf 114910844559501)) (lf 129204361732267) (lf 14832771277) (lf 139104127639757)) (node (node (lf 48932092846101) (lf 138551351017536) (lf 48932092846101) (lf 48932092846101)) (lf 132503030849705) (lf 133605361344659) (lf 16712114393)) (node (lf 51129237020685) (lf 1414163272302936090) (lf 123709622395033) (lf 3408159))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (lf 103914386186389) (lf 103916399583387) (lf 9150593986187708924056)) (node (node (lf 24740957921293) (lf 3490139) (lf 24740957921293) (lf 24740957921293)) (lf 106113677893777) (lf 118211393151111) (lf 133606435250403)) (node (node (lf 7674638247921714299016) (lf 117657945423896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 129205167055019) (lf 15906480269) (lf 1135039063399170220)) (node (node (lf 88520954929301) (lf 131955220676686) (lf 88520954929301) (lf 88520954929301)) (lf 106114751733905) (lf 5973385299) (lf 2072701))) (node (node (node (lf 4765048839) (lf 3522863) (lf 4765048839) (lf 4765048839)) (lf 1302559) (lf 68723839311917) (lf 53332555817045)) (node (node (lf 43433863553039) (lf 3342697) (lf 43433863553039) (lf 43433863553039)) (lf 25841275035655) (lf 14564270279) (lf 127558852591782)) (node (node (lf 12013707411) (lf 1294366) (lf 12013707411) (lf 12013707411)) (lf 7315234829) (lf 62127843434573) (lf 7852679251)) (node (node (lf 7969822190145161576596) (lf 128658296356966) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825639475) (lf 16443482325) (lf 2040033))) (node (node (node (lf 22541666230281) (lf 3408193) (lf 22541666230281) (lf 22541666230281)) (lf 18144022470681) (lf 1581121) (lf 121510733455517)) (node (node (lf 96217938911371) (lf 3342709) (lf 96217938911371) (lf 96217938911371)) (lf 3825606697) (lf 120410416455883) (lf 1117024664621465800)) (node (node (lf 86321931657363) (lf 1523770) (lf 86321931657363) (lf 86321931657363)) (lf 97318524477583) (lf 132506252353743) (lf 68727329415221)) (node (lf 50031738707987) (lf 12416622741) (lf 118761685926038) (lf 3416479))) (node (node (node (lf 2885902347) (lf 3162443) (lf 2885902347) (lf 2885902347)) (lf 35736342700049) (lf 1679561) (lf 9298167940976408625308)) (node (node (lf 44531361882121) (lf 95667175669776) (lf 44531361882121) (lf 44531361882121)) (lf 32438747504683) (lf 5436448843) (lf 68727060930667)) (node (node (lf 118208171548823) (lf 128655343566906) (lf 118208171548823) (lf 118208171548823)) (lf 62125695672337) (lf 50033618214931) (lf 843863)) (node (lf 120407194820747) (lf 106115288604825) (lf 123709622509781) (lf 3277077)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (lf 121508719730843) (lf 103366643761306) (lf 1558296054712647706)) (node (node (lf 95118293082253) (lf 3375457) (lf 95118293082253) (lf 95118293082253)) (lf 123705863905425) (lf 1035941177416278150) (lf 1892455)) (node (node (lf 1204243) (lf 128653061865496) (lf 1204243) (lf 1204243)) (lf 1053937981860438154) (lf 1504246261309063182) (lf 1657386792527921200)) (node (node (lf 101715631349911) (lf 128657222615126) (lf 101715631349911) (lf 101715631349911)) (lf 8855301943827497287824) (lf 7852466261) (lf 1711436585126035516))) (node (node (node (lf 13355786375) (lf 3309875) (lf 13355786375) (lf 13355786375)) (lf 1288047087694594070) (lf 106115557187757) (lf 68725718605853)) (node (node (lf 43432789794823) (lf 3506539) (lf 43432789794823) (lf 43432789794823)) (lf 96218610196615) (lf 15638077641) (lf 62129454243913)) (node (node (lf 14161207443) (lf 119857371365406) (lf 14161207443) (lf 14161207443)) (lf 12685025453) (lf 62127843434513) (lf 7718199347)) (node (node (lf 1269787) (lf 136355146301546) (lf 1269787) (lf 1269787)) (lf 4094107701) (lf 1761367) (lf 1843393))) (node (node (node (lf 92919001391241) (lf 3522881) (lf 92919001391241) (lf 92919001391241)) (lf 18144022437905) (lf 1441187618913452064) (lf 139103322218709)) (node (node (lf 113810124955783) (lf 3187075) (lf 113810124955783) (lf 113810124955783)) (lf 7046897705) (lf 120410282221707) (lf 1630362445917470794)) (node (node (lf 954862087250813074) (lf 1785946) (lf 954862087250813074) (lf 954862087250813074)) (lf 96768768688270) (lf 132505178579089) (lf 139104933028083)) (node (lf 87421711769747) (lf 16443154581) (lf 53332287348821) (lf 3383707))) (node (node (node (lf 10403029131) (lf 3408207) (lf 10403029131) (lf 10403029131)) (lf 88521357631641) (lf 1630279) (lf 1585320401323032608)) (node (node (lf 79724190736521) (lf 113259361976336) (lf 79724190736521) (lf 79724190736521)) (lf 58827026554891) (lf 7315628109) (lf 68726792478765)) (node (node (lf 711652314142883974) (lf 113262583201856) (lf 711652314142883974) (lf 711652314142883974)) (lf 62126769446929) (lf 133605092925651) (lf 8121131065)) (node (lf 6862900449933387776138) (lf 1116998273120764056) (lf 136904298930391) (lf 3522841)))) (node (node (node (node (lf 1543577607) (lf 3326247) (lf 1543577607) (lf 1543577607)) (lf 121508719730837) (lf 35738222026805) (lf 121510733439131)) (node (node (lf 918828892453707914) (lf 3490145) (lf 918828892453707914) (lf 918828892453707914)) (lf 8265006124671490523280) (lf 4899528713) (lf 6913024039)) (node (node (lf 1812127763) (lf 86871887822876) (lf 1812127763) (lf 1812127763)) (lf 4094009387) (lf 113813078204559) (lf 16175177905)) (node (node (lf 101715094446217) (lf 131956025983066) (lf 101715094446217) (lf 101715094446217)) (lf 1378164161628233746) (lf 7852433429) (lf 16980484285))) (node (node (node (lf 11208417415) (lf 3211577) (lf 11208417415) (lf 11208417415)) (lf 88521357615247) (lf 103916399599773) (lf 68725987057693)) (node (node (lf 96216999387275) (lf 3285391) (lf 96216999387275) (lf 96216999387275)) (lf 95668787273862) (lf 8560262142083443769480) (lf 62129453998121)) (node (node (lf 1220629) (lf 131951999451166) (lf 1220629) (lf 1220629)) (lf 15906349229) (lf 62128917192721) (lf 133605898215603)) (node (lf 32437539397651) (lf 7852236853) (lf 5839151127) (lf 3195139))) (node (node (node (lf 900812294115631238) (lf 3227973) (lf 900812294115631238) (lf 900812294115631238)) (lf 53328528793617) (lf 12953559217) (lf 139103322218653)) (node (node (lf 7600770206283894702214) (lf 3416479) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15637749927) (lf 129206509461643) (lf 130307900137643)) (node (node (lf 17044108140551) (lf 1966192) (lf 17044108140551) (lf 17044108140551)) (lf 35737416622125) (lf 8265082710607389065360) (lf 139104664576181)) (node (lf 102814874558611) (lf 66524816023605) (lf 66526426882073) (lf 3244301))) (node (node (node (lf 11476787339) (lf 3342673) (lf 11476787339) (lf 11476787339)) (lf 88521357598865) (lf 47834057990151) (lf 15101305049)) (node (node (lf 114910844559503) (lf 131951059927056) (lf 114910844559503) (lf 114910844559503)) (lf 10994736881380184383498) (lf 14832738507) (lf 13429788191944845393964)) (node (node (lf 1253401) (lf 128655746220096) (lf 1253401) (lf 1253401)) (lf 132503030849709) (lf 133605361377491) (lf 66528306077785)) (node (lf 15944730714125) (lf 33539064422427) (lf 136903762043033) (lf 3490077)))) (node (node (node (node (lf 2617368583) (lf 3359023) (lf 2617368583) (lf 2617368583)) (lf 8117414157133615939732) (lf 68723570860085) (lf 120960977617050)) (node (node (lf 17043571204103) (lf 3309923) (lf 17043571204103) (lf 17043571204103)) (lf 1482921) (lf 5973286921) (lf 127008828350631)) (node (node (lf 5570256915) (lf 119857237147676) (lf 5570256915) (lf 5570256915)) (lf 3288702989) (lf 114363102445710) (lf 16174948529)) (node (node (lf 119309428072601) (lf 128657893703776) (lf 119309428072601) (lf 119309428072601)) (lf 133603213598867) (lf 16443416787) (lf 2072817))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (lf 87971601793166) (lf 106115557073053) (lf 123709890977997)) (node (node (lf 113809185431687) (lf 3482023) (lf 113809185431687) (lf 113809185431687)) (lf 3288670247) (lf 50033081278475) (lf 132506789404841)) (node (node (lf 10182836931263069331474) (lf 105564793733166) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1360113478899417126) (lf 114912858316945) (lf 133605831098546)) (node (lf 50029859659795) (lf 12685058227) (lf 119311441748119) (lf 3285391))) (node (node (node (lf 1812045835) (lf 3162439) (lf 1812045835) (lf 1812045835)) (lf 53328528777241) (lf 12953460897) (lf 8265136760400524181660)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (lf 15637881001) (lf 1053955576194228362) (lf 1062978719843958954)) (node (node (lf 10256777027746147745798) (lf 105565599039546) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 62126769446959) (lf 1728595) (lf 991335)) (node (lf 120409073885339) (lf 66524279021593) (lf 66526963769417) (lf 3490065))) (node (node (node (lf 13624500363) (lf 3359063) (lf 13624500363) (lf 13624500363)) (lf 123705863954577) (lf 127008023060679) (lf 15101206689)) (node (node (lf 114910844559497) (lf 1245208) (lf 114910844559497) (lf 114910844559497)) (lf 102815948431499) (lf 15906513101) (lf 139104127639725)) (node (node (lf 84626873552489231146975240) (lf 119860592590926) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106114751783057) (lf 981902380739747986) (lf 16712114361)) (node (lf 85837127663781805736280084) (lf 11584825526706189451290) (lf 136904298930329) (lf 3473695))))) (node (node (node (node (node (lf 141838208024582) (lf 3227941) (lf 141838208024582) (lf 141838208024582)) (lf 121506572230805) (lf 102816351084699) (lf 1794139)) (node (node (lf 42333143965709) (lf 3539291) (lf 42333143965709) (lf 42333143965709)) (lf 123705863938193) (lf 127007486173319) (lf 15705358563)) (node (node (lf 7674638256168252850316) (lf 119856968712216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 129204361715851) (lf 8707854109071898132620) (lf 1974385)) (node (node (lf 84122774184073) (lf 136353267253326) (lf 84122774184073) (lf 84122774184073)) (lf 132503030800529) (lf 7852433491) (lf 1711436585663037532))) (node (node (node (lf 9597689991) (lf 3211569) (lf 9597689991) (lf 9597689991)) (lf 17044242358287) (lf 68723839311901) (lf 53332555817037)) (node (node (lf 25840603750411) (lf 3359083) (lf 25840603750411) (lf 25840603750411)) (lf 56628003282983) (lf 15638012103) (lf 127008761233574)) (node (node (lf 14161191059) (lf 102265185058846) (lf 14161191059) (lf 14161191059)) (lf 11879686315) (lf 53331750412361) (lf 7852679219)) (node (node (lf 7969822186296669536392) (lf 131956831289446) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094074931) (lf 14832803989) (lf 2040001))) (node (node (node (lf 40133852274697) (lf 3440961) (lf 40133852274697) (lf 40133852274697)) (lf 18144022470673) (lf 35738222010417) (lf 139103053766861)) (node (node (lf 113810124955787) (lf 3252619) (lf 113810124955787) (lf 113810124955787)) (lf 3288670217) (lf 129206509478091) (lf 1117024664621220008)) (node (node (lf 99516339626131) (lf 1572928) (lf 99516339626131) (lf 99516339626131)) (lf 96218744414351) (lf 123709085573265) (lf 68727597867093)) (node (lf 50031738707979) (lf 16443187381) (lf 118761685827734) (lf 3482023))) (node (node (node (lf 5033385995) (lf 3244363) (lf 5033385995) (lf 5033385995)) (lf 53328528744465) (lf 1745097) (lf 1843297)) (node (node (lf 82209907429036952849072140) (lf 1179664) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 58827026571307) (lf 5167996941) (lf 62129722712141)) (node (node (lf 118207768879239) (lf 131953878499386) (lf 118207768879239) (lf 118207768879239)) (lf 35737416572945) (lf 63228026183699) (lf 2039929)) (node (lf 120409073901723) (lf 136902151184537) (lf 136903762043093) (lf 3211543)))) (node (node (node (node (lf 9799024774) (lf 3162407) (lf 9799024774) (lf 9799024774)) (lf 121508719763613) (lf 846779546229620890) (lf 1558296054712582170)) (node (node (lf 112710479126669) (lf 3408225) (lf 112710479126669) (lf 112710479126669)) (lf 8265006124671624773784) (lf 1035945575462789254) (lf 7047274595)) (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 1053944578930204810) (lf 1504246261309030414) (lf 1657386792527724592)) (node (node (lf 101715094462601) (lf 136353804124246) (lf 101715094462601) (lf 101715094462601)) (lf 8855301943827363070096) (lf 5973385237) (lf 16980549869))) (node (node (node (lf 10134610055) (lf 3326259) (lf 10134610055) (lf 10134610055)) (lf 1288047087694594062) (lf 106115557187741) (lf 68725987057749)) (node (node (lf 43433863667727) (lf 3539307) (lf 43433863667727) (lf 43433863667727)) (lf 127005338443943) (lf 15638143177) (lf 62129454243881)) (node (node (lf 12013756563) (lf 123155906297886) (lf 12013756563) (lf 12013756563)) (lf 11879686285) (lf 62128917192781) (lf 134706483716307)) (node (node (lf 17044376608787) (lf 138554169589866) (lf 17044376608787) (lf 17044376608787)) (lf 3825639445) (lf 5973401683) (lf 1135043461647171776))) (node (node (node (lf 110511187435657) (lf 3547567) (lf 110511187435657) (lf 110511187435657)) (lf 35736342749209) (lf 1441187618913386528) (lf 123709890928797)) (node (node (lf 113811198697607) (lf 3219847) (lf 113811198697607) (lf 113811198697607)) (lf 11879653543) (lf 129206375243915) (lf 1630362445917470762)) (node (node (lf 954862087519248530) (lf 1835104) (lf 954862087519248530) (lf 954862087519248530)) (lf 96768768655502) (lf 123709085524113) (lf 136905641320661)) (node (lf 87421711769739) (lf 9002857885867424759956) (lf 53332287348809) (lf 3211529))) (node (node (node (lf 11476770955) (lf 3457359) (lf 11476770955) (lf 11476770955)) (lf 88521357631633) (lf 47834058006599) (lf 1585320401054597152)) (node (node (lf 114908697059469) (lf 119856431841296) (lf 114908697059469) (lf 114908697059469)) (lf 58827831861259) (lf 6241755149) (lf 68727060930637)) (node (node (lf 963857191877664914) (lf 119859653066816) (lf 963857191877664914) (lf 963857191877664914)) (lf 91882494582086001678942224) (lf 118211795902611) (lf 8121032793)) (node (lf 8043492070650799079562) (lf 1116994424494424216) (lf 123709622509721) (lf 3162395)))) (node (node (node (node (lf 2617319431) (lf 3244331) (lf 2617319431) (lf 2617319431)) (lf 121508719730829) (lf 35738222026797) (lf 121510733373595)) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (lf 434221) (lf 5973352521) (lf 6912794663)) (node (node (lf 3422740499) (lf 1277980) (lf 3422740499) (lf 3422740499)) (lf 3020251149) (lf 114363102478534) (lf 16175145169)) (node (node (lf 119307280490633) (lf 136354072559706) (lf 119307280490633) (lf 119307280490633)) (lf 102816485367955) (lf 102762974726248130400632852) (lf 139104664395965))) (node (node (node (lf 13355901063) (lf 3359035) (lf 13355901063) (lf 13355901063)) (lf 87421577519247) (lf 139100906021037) (lf 68725718491165)) (node (node (lf 113809185431691) (lf 3375473) (lf 113809185431691) (lf 113809185431691)) (lf 126455112851590) (lf 1663051) (lf 13282160193960348811304)) (node (node (lf 15944596496403) (lf 136350046027806) (lf 15944596496403) (lf 15944596496403)) (lf 15906218125) (lf 101553310987325458780586000) (lf 134156727894226)) (node (lf 32437539397643) (lf 7852171285) (lf 5839052823) (lf 3227907))) (node (node (node (lf 900812294652502150) (lf 3260741) (lf 900812294652502150) (lf 900812294652502150)) (lf 53330676293663) (lf 12953559201) (lf 139103053717661)) (node (node (lf 7600842263877932630150) (lf 3473789) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12416589993) (lf 129207314768011) (lf 129207851638955)) (node (node (lf 47830836387863) (lf 1982578) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622121) (lf 8855446076609906966672) (lf 1117027414004367540)) (node (lf 120407060603027) (lf 35737953443865) (lf 66526963769429) (lf 3326221))) (node (node (node (lf 13624270987) (lf 3162451) (lf 13624270987) (lf 13624270987)) (lf 106113677910169) (lf 12027736550504451858438) (lf 15101304993)) (node (node (lf 97316510998665) (lf 138548129792016) (lf 97316510998665) (lf 97316510998665)) (lf 102816082665643) (lf 15906480331) (lf 132507057873101)) (node (node (lf 48929945346057) (lf 131954281152576) (lf 48929945346057) (lf 48929945346057)) (lf 106114751783081) (lf 120410953375891) (lf 66527500640313)) (node (lf 51129237069837) (lf 1414163272303001642) (lf 123709622493337) (lf 3522845)))) (node (node (node (node (lf 4764852231) (lf 3408175) (lf 4764852231) (lf 4764852231)) (lf 8117414157133615939724) (lf 68723570860077) (lf 120960977551514)) (node (node (lf 43431850270727) (lf 3342691) (lf 43431850270727) (lf 43431850270727)) (lf 1482925) (lf 7047028745) (lf 127558852821190)) (node (node (lf 5570453523) (lf 123155772080156) (lf 5570453523) (lf 5570453523)) (lf 7315267629) (lf 113813011087502) (lf 1085497268139327664)) (node (node (lf 119309428007049) (lf 131956428636256) (lf 119309428007049) (lf 119309428007049)) (lf 102266662445202) (lf 14295916693) (lf 2072801))) (node (node (node (lf 13745036271623) (lf 3522875) (lf 13745036271623) (lf 13745036271623)) (lf 87971601760398) (lf 139101174472861) (lf 139103322218715)) (node (node (lf 96217938927759) (lf 3506545) (lf 96217938927759) (lf 96217938927759)) (lf 3825541159) (lf 12175256455500821782538) (lf 136904835915977)) (node (node (lf 10182981046451145187346) (lf 113261375242286) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1360113478899417102) (lf 123709085573321) (lf 2007157)) (node (lf 32437673615371) (lf 12148170901) (lf 119311441649815) (lf 3293443))) (node (node (node (lf 2885787659) (lf 3211591) (lf 2885787659) (lf 2885787659)) (lf 35736342732817) (lf 869298094524989600) (lf 9298167940976811344028)) (node (node (lf 26939175854093) (lf 83572547584016) (lf 26939175854093) (lf 26939175854093)) (lf 15637749897) (lf 1053962173263995018) (lf 129758144315562)) (node (node (lf 87421443301523) (lf 113262180548666) (lf 87421443301523) (lf 87421443301523)) (lf 62125695688721) (lf 50033618231379) (lf 991319)) (node (lf 102815008776339) (lf 11511308765289616048152) (lf 53332287234073) (lf 3522833))) (node (node (node (lf 7453250302387237781643) (lf 3359067) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 88521223381137) (lf 118210990497927) (lf 1013430876934635680)) (node (node (lf 114910844690577) (lf 102264782405656) (lf 114910844690577) (lf 114910844690577)) (lf 129205167038635) (lf 14027432077) (lf 130307900154029)) (node (node (lf 84628054144109948558278664) (lf 123159127523406) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 132503030849681) (lf 1089988771796639890) (lf 16712016089)) (node (lf 85837127663781805736280076) (lf 1414162721943142426) (lf 136903761928345) (lf 3490079))))) (node (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (lf 103914386186381) (lf 103366643826858) (lf 51133398212635)) (node (node (lf 9887797121271134789642) (lf 3244381) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 123708011454621) (lf 127008023044231) (lf 16242229475)) (node (node (lf 7674638256168252850312) (lf 123155503644696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 129205167022219) (lf 1695823) (lf 62129722499121)) (node (node (lf 101715094462613) (lf 138552290541646) (lf 101715094462613) (lf 101715094462613)) (lf 8855301943827497320616) (lf 5704933397) (lf 1711436585663037500))) (node (node (node (lf 10134560903) (lf 3162419) (lf 10134560903) (lf 10134560903)) (lf 10551681742394114621454) (lf 68723570810909) (lf 68725987057755)) (node (node (lf 43432789794827) (lf 3391851) (lf 43432789794827) (lf 43432789794827)) (lf 56628003266567) (lf 13490512009) (lf 1908841)) (node (node (lf 10403111059) (lf 105563719991326) (lf 10403111059) (lf 10403111059)) (lf 12684992683) (lf 62128917192783) (lf 64329148424243)) (node (node (lf 7969822190145161576584) (lf 136354877866086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3557187605) (lf 16443416725) (lf 1974497))) (node (node (node (lf 9740205152083657170950) (lf 3473729) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 35736342749213) (lf 35738221944865) (lf 121510733389981)) (node (node (lf 113811198697611) (lf 3424633) (lf 113811198697611) (lf 113811198697611)) (lf 7046832169) (lf 113813212455051) (lf 1925227)) (node (node (lf 99516339658901) (lf 1687630) (lf 99516339658901) (lf 99516339658901)) (lf 96768768688294) (lf 132505178595473) (lf 68727597867061)) (node (lf 85231410240267290920763402) (lf 12685058197) (lf 118211594469526) (lf 3514795))) (node (node (node (lf 5033517067) (lf 3342667) (lf 5033517067) (lf 5033517067)) (lf 53330676293657) (lf 1745101) (lf 1585320401323098192)) (node (node (lf 82209907429036952849072136) (lf 102264245534736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 58827831877675) (lf 7315529805) (lf 62129722712109)) (node (node (lf 118208171532435) (lf 136351925076026) (lf 118208171532435) (lf 118208171532435)) (lf 62126769446953) (lf 12470512451469814947858) (lf 8121131113)) (node (lf 120409073868947) (lf 136901614182553) (lf 119311441764505) (lf 3277079)))) (node (node (node (node (lf 1105927) (lf 3211559) (lf 1105927) (lf 1105927)) (lf 103914386137229) (lf 102816283967642) (lf 1558295504352788506)) (node (node (lf 112711552966797) (lf 3440993) (lf 112711552966797) (lf 112711552966797)) (lf 8265006124671624773776) (lf 1646665) (lf 7047274567)) (node (node (lf 1812111379) (lf 136349643374616) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 1504245711217672206) (lf 1657386792259289136)) (node (node (lf 119309428007063) (lf 123159932829786) (lf 119309428007063) (lf 119309428007063)) (lf 1466419) (lf 7852499029) (lf 16980549821))) (node (node (node (lf 11208351879) (lf 3391797) (lf 11208351879) (lf 11208351879)) (lf 1288047087694561294) (lf 103916399665309) (lf 53332555767837)) (node (node (lf 81605370723237347941498886) (lf 3244397) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 127004935774343) (lf 14564270217) (lf 66528037642313)) (node (node (lf 14161240211) (lf 126454441230366) (lf 14161240211) (lf 14161240211)) (lf 15906250925) (lf 53331750395921) (lf 134706483716275)) (node (node (lf 32437673631771) (lf 136355548954736) (lf 32437673631771) (lf 32437673631771)) (lf 7852204085) (lf 5973401671) (lf 3162371))) (node (node (node (lf 110512261243017) (lf 3178821) (lf 110512261243017) (lf 110512261243017)) (lf 53328528793625) (lf 1441187618644951072) (lf 139103322218701)) (node (node (lf 113811198828687) (lf 3375485) (lf 113811198828687) (lf 113811198828687)) (lf 12416524455) (lf 129207314800843) (lf 1630362445917274154)) (node (node (lf 1237015) (lf 1884262) (lf 1237015) (lf 1237015)) (lf 96218677297294) (lf 132505178546321) (lf 136905641320629)) (node (lf 102815008792731) (lf 1515577) (lf 66526963769431) (lf 3178765))) (node (node (node (lf 13624254603) (lf 3490127) (lf 13624254603) (lf 13624254603)) (lf 106113677910173) (lf 56629748359175) (lf 12986944727638820388896)) (node (node (lf 97316511015049) (lf 123154966773776) (lf 97316511015049) (lf 97316511015049)) (lf 10994520702001000833034) (lf 7315496973) (lf 68727060930605)) (node (node (lf 963857191877664902) (lf 123158187999296) (lf 963857191877664902) (lf 963857191877664902)) (lf 106114751783085) (lf 133605361361107) (lf 8121032761)) (node (lf 8043618171440365453450) (lf 1116998273120665752) (lf 136903762043081) (lf 3244315)))) (node (node (node (node (lf 4764803079) (lf 3309867) (lf 4764803079) (lf 4764803079)) (lf 6936696433977169445004) (lf 35738222026781) (lf 120410684874907)) (node (node (lf 17043571204107) (lf 3539297) (lf 17043571204107) (lf 17043571204107)) (lf 160532187676712) (lf 7047094345) (lf 128108608643271)) (node (node (lf 5570224147) (lf 102265050841116) (lf 5570224147) (lf 5570224147)) (lf 7315234859) (lf 936862535504150670) (lf 16175145137)) (node (node (lf 119309428007061) (lf 138553095848026) (lf 119309428007061) (lf 119309428007061)) (lf 133603213615283) (lf 14564368595) (lf 1139544861982818492))) (node (node (node (lf 13356032135) (lf 3391803) (lf 13356032135) (lf 13356032135)) (lf 720663361889681550) (lf 139100906021021) (lf 105180088500219139439820828)) (node (node (lf 87420906365063) (lf 3408241) (lf 87420906365063) (lf 87420906365063)) (lf 126455515504774) (lf 50033081294923) (lf 13282196222757367775272)) (node (node (lf 29139004497941) (lf 138549069316126) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486540) (lf 123709085573325) (lf 134156727894194)) (node (lf 50031738724379) (lf 93091568025198314593337364) (lf 12617969311018801217558) (lf 3252619))) (node (node (node (lf 1138699) (lf 3293509) (lf 1138699) (lf 1138699)) (lf 18143888220177) (lf 12953526449) (lf 139103053652125)) (node (node (lf 7600842271574581174410) (lf 3506557) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11879653513) (lf 1053962173398221003) (lf 129758144512202)) (node (node (lf 47830836371475) (lf 2031736) (lf 47830836371475) (lf 47830836371475)) (lf 62125695688745) (lf 8855446076609906933904) (lf 1135043461982617780)) (node (lf 102814874558603) (lf 66524816023593) (lf 53332287332377) (lf 3244303))) (node (node (node (lf 11476885643) (lf 3277139) (lf 11476885643) (lf 11476885643)) (lf 123705863954585) (lf 118211393167559) (lf 15101272273)) (node (node (lf 114908697043081) (lf 85772107743256) (lf 114908697043081) (lf 114908697043081)) (lf 96218878664843) (lf 13758980237) (lf 132507057873069)) (node (node (lf 48932092846103) (lf 136352327729216) (lf 48932092846103) (lf 48932092846103)) (lf 97318524493969) (lf 133605092909203) (lf 13872496542763149099064)) (node (lf 33537050976269) (lf 1414163272303001626) (lf 136903762026649) (lf 3359007)))) (node (node (node (node (lf 2617434119) (lf 3457327) (lf 2617434119) (lf 2617434119)) (lf 8117414155484147122316) (lf 68723570860061) (lf 120410617757850)) (node (node (lf 25840603766799) (lf 3211625) (lf 25840603766799) (lf 25840603766799)) (lf 12081004712) (lf 99135754527527676485877768) (lf 127558852821158)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (lf 4094009357) (lf 1712209) (lf 1990771)) (node (node (lf 6789122479188201341064) (lf 136354475212896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 133052988022930) (lf 14832836821) (lf 2072769))) (node (node (node (lf 22541129293831) (lf 3350935) (lf 22541129293831) (lf 22541129293831)) (lf 87421510402190) (lf 9298023808194401697964) (lf 123709890977949)) (node (node (lf 113810124972175) (lf 3539313) (lf 113810124972175) (lf 113810124972175)) (lf 2751782921) (lf 12175328513094859710474) (lf 136904835915945)) (node (node (lf 10182981059645284720658) (lf 123156980039726) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1360113478899384334) (lf 132505178595529) (lf 68727597867123)) (node (lf 50029859659787) (lf 16443154611) (lf 118211661586583) (lf 3326211))) (node (node (node (lf 5033271307) (lf 3342663) (lf 5033271307) (lf 5033271307)) (lf 53328528777233) (lf 696397) (lf 9298167940976811278492)) (node (node (lf 18143082815497) (lf 85771570872336) (lf 18143082815497) (lf 18143082815497)) (lf 8560118009301034123400) (lf 1053962173398212746) (lf 129207784521898)) (node (node (lf 118207768879251) (lf 119859250413626) (lf 118207768879251) (lf 118207768879251)) (lf 35737416605713) (lf 63228026200147) (lf 942183)) (node (lf 120407194820755) (lf 106115288703129) (lf 66526963769369) (lf 3178773))) (node (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (lf 106113677893785) (lf 127007083520135) (lf 1859683)) (node (node (lf 6493974569610265067656) (lf 105563317338136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 129204227498123) (lf 15906611405) (lf 1135039063399415980)) (node (node (lf 84628054252200188107210772) (lf 126457662455886) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106114751766673) (lf 1089990970819895442) (lf 16712016057)) (node (lf 121506840682651) (lf 103916399648939) (lf 9150593986187843240136) (lf 3522847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fe477835d127d 0x24ee1ae836b1275 0x24ec471835b11d1 0x24ee293850891c7) (w 0x26be4d7899f130a 0x14624d9c4a908d1 0x324dac51d0942 0x238c38749b782ca)) (q (w 0x26ee04f833c9373 0x255c4dec75b129d 0x1fda4e0c799137f 0x271642089c391b6) (w 0x2102484c5df1211 0x271422649c791b6 0x272e03980d09393 0x3044e6c53b0a31))) (q (q (w 0x27463e4884a939f 0x177c47d49d3889e 0x24244cc49d592ae 0x1f1c4244909934e) (w 0x231a4d3c7fd089e 0xdac22748c79192 0x2766341869c93af 0x206a4edc5f108d1)) (q (w 0x95433649dd91b6 0x2786016800c93bf 0x8bc4f1c9c31115 0x279e3ad895693cb) (w 0x222c4f4c8db1069 0x24cc29988e093d7 0x27be01782b293db 0x27824f8c9c71035)))) (q (q (q (w 0x133c30c49f380e6 0x27de16986c493eb 0x26ca4fcc02d0a35 0x27f628d89fb89e2) (w 0x11a24ffc8db1169 0x11a2500c53b0a82 0x131c2344a038a0a 0x14744da848c940b)) (q (w 0x1ffe3e487fe891b 0x1bcc42988c5115d 0x22543ed46f388c2 0xd3a457c8bd0fb7) (w 0x277445a4a078606 0x282e1ad844e9413 0x283640f88bb0ff5 0x283e11e81270475))) (q (q (w 0x1e64508c75d12ad 0x14cc132866c9427 0x285e0b285c4942b 0x8b250cc1df0c35) (w 0x287612a8a1b8382 0x147250fca111291 0x1aa44dc49fd93fa 0x2886174833c9373)) (q (w 0x288e12a825111dd 0x113c33687750e1d 0x1dd6420888b116a 0x32512c2b10d45) (w 0x151428d4a278736 0x28ae13d823c9453 0x2004413c8cb104d 0x1d5a516c2970726))))) (q (q (q (q (w 0x1ac438543c5878a 0xa402a435786ae 0x128425485c4945f 0x28ce506822c9463) (w 0x210251ac3b90739 0x201c14b4a3793d2 0x28e63f188078f76 0x25ba51dc0030276)) (q (w 0x25e251ec27f0502 0x28fe4b6896f0c7a 0x10f44cb863f1341 0x28f410b8219147e) (w 0x29063d588fe947f 0x290e3e2881f067d 0x1f82522c22f0ff6 0x117c09e4a47918a))) (q (q (w 0x43e787df010e 0x10f410e445f8006 0x23fc488863f050e 0x28fe51f8905120e) (w 0x2482524c59713f5 0x28fc525c91d0f3a 0x4f45238886947f 0x18de2c884ed0c6e)) (q (w 0x28ea443c28711fd 0x1e143c583b3063e 0xec41da8788948f 0x291e52383231476) (w 0xc7e18f83b11475 0x293631f82810431 0x293e22689c5045d 0x1f7c22f82950275)))) (q (q (q (w 0x291c51f413b8006 0x6ac099807f0c6e 0x118222fc1f30006 0x1f8c31bc7bb10aa) (w 0x164427687bb827a 0x19ac22f44ed8006 0xc7c07180e1149e 0x1fdc3e588cf1116)) (q (w 0x44009822f09da 0x10401f81f301be 0x10b44b4445f807a 0x10f44b7459192f2) (w 0x85c10c85910ca6 0x28f44438906947f 0xf7c14f4887947e 0x221e4438a4a947f))) (q (q (w 0x250a525c7a712e9 0x4f2525ca4b085a 0x18243db85870fc2 0x1b8c04384bf0fa6) (w 0x4386832309de 0x4ec3d888630006 0x25bc2168960827b 0x22dc286813d1496)) (q (w 0x1f2c3e1886910fa 0x188452388cf11a2 0x5c51e82170432 0xc7c527888701c6) (w 0x4407080df007e 0x6ac0f981c10026 0x117c03f803d0266 0xa1c2168216802f)))))) (q (q (q (q (q (w 0x241c47f88fd027b 0x6ac099807f002e 0xc7c22f8a4f0382 0x37c01e803f03e6) (w 0x5e009801101c2 0xa1e3f188b310a9 0x5e0f980171229 0x164421e843712b5)) (q (w 0x1ede180800c8b23 0x85c4a2827f11f5 0x234c44647d38b22 0x291c33587e191a2) (w 0x1eea42ac6270fc7 0x221e00186230c4a 0x5c42a87d31229 0x1fc0088013149e))) (q (q (w 0x4cc07180df01c2 0xfc0f9831f0356 0x5e22f81c1007a 0x85a22fc4370811) (w 0x58c11e47d3887a 0x8e40b189489497 0x294e1f181a894a3 0x295613582811259)) (q (w 0x294a52bc0c30019 0x294e234829f0bf2 0x33e49c80cf128d 0x233a52bca571271) (w 0x10ec5294a598f96 0x85c52dc03b0872 0x6ac10c864d0ca2 0x25344a2813300fe)))) (q (q (q (w 0x194c4ac4a5d947a 0x1884523894d14bf 0x6ac099807f0432 0x113442187c311a2) (w 0x7cc18f8a5d01be 0x2954070803d007e 0x11345204a55802e 0x291c46887c31086)) (q (w 0x86431086531222 0x295448388f904e2 0x4cc06f80e100fe 0xf401f831f0356) (w 0x2562520c01703e6 0x21242268945087a 0x188433588930f8e 0x224a52ac2170432))) (q (q (w 0x29864248a5d912a 0x29962268a638cd6 0x9ac13f8927110e 0x1f4a533c13314aa) (w 0x212422688ff04de 0x221c33588930f8e 0x215453388f91222 0x104070807f1482)) (q (w 0x6ac09980e301be 0x1fb40e4803f063e 0xc01e813b0f62 0x600b81f30002) (w 0x245200bc8bb10d9 0x21ba000c1f30002 0x236209dc821112a 0x11344258a470f92))))) (q (q (q (q (w 0x29643fb41c9863e 0x4c0f9c227148e 0x37c01f803d0022 0x4cc52d47d38002) (w 0x4c0f989788fdb 0x37c01f803d0022 0x2724113484b8002 0x19343f6884a90db)) (q (w 0x188410b86530ca2 0x21b4099807f0432 0xf401f81f1063e 0x4407080df0002) (w 0x278c33547ed8026 0x2682114c2291097 0x8a40f8843d0fa6 0x4406f80e30002))) (q (q (w 0x1fb4114896f0026 0x864310892310da 0x1fc0088013042e 0x4cc07180df01c2) (w 0xfc0f8831f0002 0x234c42147d3807a 0x21be22687ed91a2 0xfe41d383151475)) (q (w 0x1f2c41a831587ee 0x221e18f844d1082 0x21b451e84ed0451 0x4400987d31246) (w 0x38c06f804101c2 0xfc0f8831f0002 0x76400647d3807a 0x161c3dd4a3b83aa)))) (q (q (q (w 0xc306860b09ca 0x75c00647bb89da 0x236c43e4a4183a6 0xc5252dc88b14b3) (w 0x10f41104315863e 0x20dc18a4a698ca6 0x29ae11387f90f86 0xfc01e80110026)) (q (w 0x29b60f8800101be 0x3c52081f312d1 0xfc01e80110026 0x29b40f8800101be) (w 0x29be3e3883a83e7 0x29a45208a6b12c1 0x1fc0088013001e 0x4cc06f803f007a))) (q (q (w 0x20da534c1f10002 0x29c63fc883791a6 0x29a45208a6b12b5 0x21b411481f3147a) (w 0x4c00787d31246 0x38c06f80e10022 0xfc276831f0002 0x7ce01e804103e2)) (q (w 0x26823e9ca6f1105 0x294a51ec961086e 0x10e410c86510c9a 0x2532529c2170876) (w 0x1f0c534c88d0cd6 0x29544d04a6b91a2 0xec5298a6b148e 0xc7c07180df01c2))))))) (q (q (q (q (q (q (w 0x1040f8803f09da 0x4cc10b843d007a 0x294e03f81f304d6 0x1eec52aca59119d) (w 0x194c4bc8a6b948e 0x299a537c1f109da 0x104537896f10aa 0x864111831f01c6)) (q (w 0x4cc03f81f304d6 0x40f8888714a6 0x38401e803f01be 0x25bc3f1897890ab) (w 0x21544b68a4d0c92 0x38c06f80e1110e 0x7c401f84ed0002 0x9ac10c803d0082))) (q (q (w 0x294c099807f03e6 0x294e2768a6a90ab 0x1040f8800114be 0x9ac10c803d007e) (w 0x252c099807f03e6 0x293603f8133149a 0x224c3e388490899 0x16445328a3c94bf)) (q (w 0x29a43e188d1148e 0x38c06f80e1149a 0x7c401f84ed063e 0x9ac10b803d0082) (w 0x2154099807f03e6 0x21560e6800c8b23 0x3c2c88a3d8396 0x20d418a41f383e6)))) (q (q (q (w 0x244452388cf0f96 0x23fc1378217087a 0x13b4099807f110e 0x29b447c8a3d03e2) (w 0xfc02080e1001e 0xf40f9800101be 0x23fc09e8906862b 0x241209ec86d0452)) (q (w 0x10dc31f891114a6 0x1fc13882170432 0x3c52081f10266 0x10dc3f18910887b) (w 0x21f43dd459183e2 0x2414335888b0f96 0x87c3f189110c92 0x23e421e89070b22))) (q (q (w 0xc5447e8a41027a 0x1fc0088013001e 0x4cc07180df01c2 0xfc276831f0002) (w 0xf40f9804103e2 0x7ce51c813e827b 0xfdc30583a70b0e 0xc56001883510fa)) (q (w 0xed42308287027d 0x2162143c0030b26 0x10f640584610f82 0x14522c3c53d08d1) (w 0x18ec2c345918902 0x186c2ba800c8b0f 0x193c32584688f77 0x1f8e1f18a3e8c97))))) (q (q (q (q (w 0x276a436c4c30c39 0x8a44a648878bce 0x8a600880131246 0x295a482c5730b81) (w 0x1e2240dc81b067e 0x2143e1828711a2 0x21622681c91086 0x207a0e4c1f909d9)) (q (w 0x290c42341f98f8a 0x7de0fb831e850f 0x11a218fc44d1289 0x78c00644ed8a6e) (w 0x38c06f82288a6f 0xf402081c90002 0x1f0e1c783f68453 0x248a40fc12702e1))) (q (q (w 0x236c43d4227844e 0x244628e894690f7 0xc563e583151295 0x2562411c7c91045) (w 0x37c0708945010a 0xfc0fb80410392 0x2163ce87ab007a 0x11a22fdc5fb143d)) (q (w 0x21411449db8c8a 0x25242e789569473 0x21ec4454a3f929a 0x234646988d090f7) (w 0xc523fec7c70ff9 0x20c006888b03be 0x3c4a689150cd6 0x8e411e807103ee)))) (q (q (q (w 0x37c51c827502c6 0x72409e800101c6 0x21401e803f0082 0x28e6169829e862b) (w 0x20d41fb83a71459 0x20c3b0888b0f96 0x253448a89490cd6 0x38c06f83150006)) (q (w 0x1040e4813d0002 0x21401e803f03ee 0x1f1c424831e827b 0xc564a6866b1126) (w 0x7240fb8085027a 0x38c01e8041007e 0x200a042c0e101be 0x4f614b8833119a))) (q (q (w 0x2562113c7f7044d 0xdbc14f47c78f3a 0x8ec0f0800c8fef 0x118240dc81b1286) (w 0x17b42fd4835909e 0xa5c3e0880a8bf7 0x11841d688590f83 0x290e268861c9017)) (q (w 0xc7a523c0c30475 0x89e11387cb1082 0xc7e0ee815d0471 0x21043e589431036) (w 0x89c13b8945089a 0x540088013001e 0x7dc00080df01c2 0x1eac042803d007e)))))) (q (q (q (q (q (w 0x89e18f800c8003 0xa5a18fc3750fed 0x1dc20347f79006 0x411448038812) (w 0x7840ee800c8453 0x29364ee888a9037 0x58c529c7a5143d 0x9d4099803b033e)) (q (w 0x89c4a1403b8452 0x58c11e823900e2 0x9d401d83e5143e 0xee042800f0452) (w 0xf72042c3030db9 0xec18a4133827a 0xfc0e481f70002 0x37c071803d0082))) (q (q (w 0x4b4006400181c2 0xf400088fa8077 0xfe03b800c8003 0x1132020c6830db1) (w 0x236c43440df850e 0x1434071c88b01c3 0x21fa0e4c66b027b 0x1a0c39d41f791a6)) (q (w 0x8a623b851a844f 0x1a8a533c0170ff5 0x342534c2ad0d76 0x29ae28d851500ea) (w 0x1862536c2030299 0x105c4904a6f89a2 0x269c1174a738832 0x29de1de814c94eb)))) (q (q (q (w 0x31c53cc3010695 0xbe437e86da94f7 0x15b42e146db898a 0x13c42ac456d8bce) (w 0x1bf628d851d0952 0x1c3c53ec7c51171 0x2684315898e94ff 0x13ec3814a81923a)) (q (w 0x119423385589507 0x236e46d88a4950b 0xfe2543c4850a35 0xfaa544c41f05d2) (w 0xfb21f5c3ef0536 0x113a1f6c299053a 0xa1c22743ef86b2 0x102c096839e9517))) (q (q (w 0x13c426e4a8d880e 0x1c2c4ff88a4951f 0x9ac11c4a918d9a 0x271c4524a9382c6) (w 0xa6414e83e8914b 0x187c27984da938f 0x1fb42254a958c36 0x2a6646d88ce952f)) (q (w 0x8e254dc56908d1 0x59c0064a9d8396 0x14de0b48536953f 0x102420783270615) (w 0x2a8e46587ae9543 0x2a9614b80051002 0x14a553c2e505d6 0x27c42264aa9895e))))) (q (q (q (q (w 0x1ebc0024aab867a 0x234445b47af8f62 0x2ab601a851a8f63 0xd3c1a683250619) (w 0x28de51b83f8861b 0x11a2557c1e50c35 0x49c0064ab18a7e 0x1f263e4883c9567)) (q (w 0x1b7a41ec9e9119d 0x147255ac07700f2 0x1d436f4ab7899e 0x27fc4344ab980e6) (w 0x1f163e2884690d3 0xd2a4ffc2e1069d 0x1f1445c4abb8606 0x22e6064800c8f8b))) (q (q (w 0x18644edc64113b5 0x79c2ba861e957b 0x2b060f3861a957f 0xd2a561c8bb1151) (w 0xd2a193c3270656 0x234c4534ac5859a 0x2b1e1dd839c914f 0x584564c15d0019)) (q (w 0x2826504833c9597 0x21d2566c3cd053d 0x218a43ac84f1196 0x12f442788639196) (w 0x18e42c344bd88c2 0x129c25282de8b0f 0x25041ac88f2959f 0x2b4619c835b1283)))) (q (q (q (w 0x1e2a4a0c8e31281 0x4bc0064ad38dc6 0x2b5e2b9861e95ab 0x147256cc6e30e19) (w 0x11dc2344adb8902 0x2b7e31d846895bb 0x171a570c41f1231 0x11a2571c033006e)) (q (w 0x11dc28a4ae58b3e 0x2ba614e838c95cf 0x2bae2f185e908d1 0x8e2576c4830b8d) (w 0xeec1cf4aef8cf2 0x11a2578c40f0816 0x18e456f4af38b32 0xe2c14c838895eb))) (q (q (w 0xe2e29e84ec8713 0x1e2a276ca090e19 0x213a3e5c7cb119e 0x213e23080051546) (w 0x4e409a8045007a 0x4e612b817f0302 0x1e5412bc3c90ead 0x2a8e058823a8f2b)) (q (w 0xa5a2a6c54d08d1 0x9ec11d443d887a 0x128c2444af78162 0x2bee52f866895f3) (w 0x197632e84670cbd 0x147232fc5330cd9 0x225445e4afd80f2 0x2c062b985c295ff)))))))) (q (q (q (q (q (q (q (w 0x1cd250bc887142d 0x15bc30d8b038b46 0x2c1e017800c960b 0x133c28a4b0980e2) (w 0x171c25185c29617 0x2c3e04f88e4961b 0x14040814b119272 0x16843ab4b1389f2)) (q (w 0x13bc191843c962b 0x1e2c1e983d70b26 0x112c0fd81fd0f12 0x13be42087f1119e) (w 0x2c5e30f84f30c35 0x1a1a58cc1550455 0x234c3fc4b1b8d36 0xfdc538822c963b))) (q (q (w 0x60258fc41904a2 0x213a021c04307b6 0x1a8a1edc4b70976 0x170a590c4ab0942) (w 0x1e426d4b238bd6 0x112a592c61b0c32 0x1cc43aa4b27884a 0x13fc3804755877e)) (q (w 0x18243e5887c9653 0x142c07186668f97 0x1b8c365487d8a4e 0xac25380549657) (w 0x2cbe0e0822a965b 0x2562598c5b10cd1 0x1e943cc89450832 0x21fe58e887e9667)))) (q (q (q (w 0x2c760e0860d165e 0x2cd62b1855d109d 0x17e62fc85f508d1 0x2cde25c81b10c19) (w 0x182445488bb1101 0xa7a454c4b90da2 0xac4156800d05ee 0xefc1e484069673)) (q (w 0x2cf64f1866c9677 0x6bc1154b3f845a 0x2d0e1368a0e9683 0x424082802500a9) (w 0x2d1e24085c6968b 0xd3a5a4c6270c19 0x1e742204ac5958a 0x1c428c4b4b8f56))) (q (q (w 0x9544a24b4d80f2 0x182c52d8668969f 0x1efc41f886696a3 0x1b5a5a9c005097e) (w 0x9cc11e4b558df2 0x224e57f889296af 0x2bfe35883670e15 0xaca5acc1d10475)) (q (w 0x2d6e34e86a505a6 0x19b45aec0e30a11 0x2d8659e822a96bf 0x19b25b1c5270e11) (w 0x22343344b658a4a 0x2da6194830896cf 0x1e2a42cc85908c1 0xc1c5134b6b8fda))))) (q (q (q (q (w 0xe74005830896db 0x278e4f1822a96df 0x2c9a5b8c4d30019 0x170a5b9c89713a2) (w 0x14525bac5c1006a 0x14725bbc5190062 0x2de65768483005a 0x199a5bdc41f07ed)) (q (w 0x17025bec7091126 0x1c325bfcb750916 0x296c3354b818a4e 0x214e42984609707) (w 0x12225c2c88b0ccd 0x1a745c3c69f006e 0x2e2e24286a49713 0x27de34e89f70d49))) (q (q (w 0x18325c6c1c107f9 0x215c2304b8f8382 0x2e46264861890af 0x1cd439d83bf0ead) (w 0x230646087489727 0x2e5628580e30cd5 0x21d42304b978142 0x2e6609e866c90eb)) (q (w 0x187a441c8951105 0x5242d44b9b83d2 0x2dce5b986688b53 0x1b6436b807b09b1) (w 0xe141c0829e973b 0xe1631c89f48703 0x324fac42d0811 0x12042e04b9f8252)))) (q (q (q (w 0x2e8e5cf85c29743 0x8b25d2c83d0f11 0x11ac2864ba78142 0x28be1688a2e9753) (w 0x250253bc12314ed 0x168c3ca49418886 0x15b60af856c8f2b 0x123dec7bd0009)) (q (w 0x1ecc00247bf8f7e 0x1ed63da80048f67 0xa5a002c7b90009 0x201414b47b99002) (w 0xa5e40482969003 0xeda402c82f076d 0x214423043b79062 0x127e430849e88c3))) (q (q (w 0x20122cac8790b29 0x23243f4480591a6 0x127e464849e8fd3 0x1f622cac8c90b29) (w 0x22543f947d99176 0x1f7642687dc8fe7 0x1fd23f5c84d0fd5 0x232c44c47f5909a)) (q (w 0x20be465885a9013 0x1f42406c8cb1019 0x23343d947d1919a 0x1fde46687f68f67) (w 0x1ed2230c8cd08c1 0x231440047b5918a 0x20c646288529003 0x1ef2002c8b30009)))))) (q (q (q (q (q (w 0x222442b47bd9112 0x1f5641f87d4909b 0x2062409c83f1025 0x20fc4164819907e) (w 0x1efe41f87be905b 0x21aa3aac59b0ea9 0x6dc5bd483f83ee 0x214e03b830a90a3)) (q (w 0x215e005812f1541 0x1b3a42dc9d10899 0x1f1438643f387e6 0x21e62cc8b0290c3) (w 0x222639b859b0e75 0x143c44aca670459 0x22ce0d5823a9133 0x145445dc07509b9))) (q (q (w 0x108c3e048c58a36 0x1e2c52a860c9193 0x232e20f862b036e 0x2336239846d109d) (w 0x234e20c87c50899 0x112a581c4850019 0x18ac59b4b7b87b2 0x2eb65618b2a9757)) (q (w 0x1b2a5d7ca7d0e19 0x4ac2bd4bb18cfe 0x2ed633f8b2a9767 0x1cea5dbc1310af5) (w 0x1cc1854bb98cfe 0x2ef6430844c9777 0x142a5dfc55b0e71 0x2842958895912a)))) (q (q (q (w 0xe3c2ad8bb89783 0x2f0e243800c9773 0x1f2a5e2c4870b8d 0x182a5e3c6e30972) (w 0x5c2874bc990fe 0x109443787889797 0x974437c73f0c56 0x2f3e1948702979b)) (q (w 0x2f4e36b8bd18dbe 0x325eac14f0b89 0x22825ebc0b70162 0x213445848a1909a) (w 0x2f6e1908bd98de2 0x325eec0b70479 0x9dc5254bdf96ee 0x2f8e21c829e97c3))) (q (q (w 0x10f25f2c3830656 0x1c225f3c6ef0dda 0x2e944284be98dc6 0x2146315872b0e46) (w 0x2f4a5d2c3c1053d 0x156c2e14bd3899e 0x113c3e2870e97d7 0x2fbe093816a97db)) (q (w 0x2fc60d8862b0c15 0x88410e81210295 0x2fd601885c697e7 0xa7a5fbc26115f5) (w 0x21d42b34bf98656 0x2fee292852110eb 0x199a5fec01d08e9 0x58c2e14bff94ba))))) (q (q (q (q (w 0x195432b84689803 0x30162ad86089807 0x21c2603c3d3052d 0x23443c24c0993a2) (w 0x30360e5800c9817 0x1824235855b0b81 0x4ac2bf4c0f9276 0xaca608c5c50b82)) (q (w 0x11ec34e4c138066 0x305e0b185c4982b 0x2ff62858bfd0a11 0x1b5a60cc6831725) (w 0x15ac39a4c1b8d06 0x1d4c39b4c1d8ea2 0x136e27a84da8ea7 0x171a60fc12b0019))) (q (q (w 0x402610c48702ca 0x1f044514c2389ee 0x309e23d85c0984b 0x1e24614c7e10cd1) (w 0x112c53086689857 0x30be16682b2985b 0xe72618c1d915ad 0x129434f4c33877e)) (q (w 0x76c2044c358d4a 0x2fde20b8bf6986f 0x1a0c60d84f31739 0x30ee24385c49873) (w 0x102a61ec84b0455 0x31061838c3f83ae 0x310e0b2815f0019 0x311630e812f0af9)))) (q (q (q (w 0x186c39c81ab0f85 0x312601b82b2988f 0x1e2242bc13110ad 0xbf42054c4b8822) (w 0x11ec6084c4d8856 0x47c0a64c4f88ca 0x3208fc1a70352 0x2f241154c5182d2)) (q (w 0x314e3e088c29793 0x11a262ac02d183d 0x2b2262bc6470c86 0x13fc5e74ac98162) (w 0xbc25e7c6d70dbe 0x30ea400c801102a 0x228435b481582d2 0x19ac3f0878a9143))) (q (q (w 0x1a7262cc633083e 0xe7a624c69f1892 0x2545d44c5b8262 0x1b5a62ec23f0b8a) (w 0x17942344c5f8dea 0x1af434e4c618bde 0x305635e8c1498c7 0x17f62fe85f708d1)) (q (w 0x26ce2cf84f91365 0xa7a622cc450c31 0x5d41174c6587ce 0x1064225417581ce) (w 0x7560ea861a98cf 0x2042634c4190899 0x13245aa4c6b8f7a 0x31b63df886696ab))))))) (q (q (q (q (q (q (w 0x3002637c6a70d39 0x234c3874c718ab6 0x31ce39086ca91a7 0x1e2263ac41915f5) (w 0x15e439d4a97952e 0x31e61338c7498ef 0x303e0708a59181d 0x2f8a63dc14f0b8d)) (q (w 0x13e4234443b8876 0x2fa62938be897c7 0x31f63a783970e71 0x130263fc29b0739) (w 0x22c07f4c6d98da 0x1cd45db87369903 0x2fc136823a976f 0x3216240869c9907))) (q (q (w 0x11a2622c4c31889 0x27e42e24c87898a 0x2d428e49f98906 0x2ec05a800c9913) (w 0x20d443184be9917 0x218e2338c44906b 0x21565a188550475 0x18725a1c8930e19)) (q (w 0x1d543cb4c4598ae 0x317e2628c5e991b 0x1e22647c7e10f11 0x119432d4c918e7e) (w 0xd841b387c09927 0x325e1d18a2c992b 0x230264cc4b50a31 0x1d3c14f48c1909a)))) (q (q (q (w 0x32762798ae49937 0x1d2264fc6a70d45 0x162c4604c5398a6 0x134c28c43b38766) (w 0x32863a687349183 0xecc3c24ca38ad6 0x79c30f43b38f16 0x13144e64ca58af2)) (q (w 0x312e39e8c4a939b 0x2ac2653c4c50a29 0x14fc5734ab18a72 0x32ae2bb85c29953) (w 0x146a4e9c9d3112d 0x22ee24085911176 0x32b623184670bfd 0x32be28e80790475))) (q (q (w 0x2312658c4ad0bfd 0x10643c44cb388ee 0x32de39e8738996b 0x2bca65cc39b081d) (w 0x312c39c4cbb89e6 0x224c3364c4b8812 0x147265fc709197b 0x15e40ea4cc1890a)) (q (w 0x330e24286a283ab 0x2e82662c5970afd 0x331e24085c50256 0x33260978127168d) (w 0x1a742e282d31825 0x1a7425689f69827 0x318e23c8c629997 0x1c3a666c4fb08d1))))) (q (q (q (q (w 0x14cc32f8ccf9126 0x12044438c1699a3 0x334e354870e982f 0xfe266aca270811) (w 0x11dc2e04cd78fa6 0x2d0c32f4cd98ae6 0xdfc14f4b438a66 0x97c6154cdb8706)) (q (w 0x2d345594cdd8c66 0x12b416c86c499bf 0x1d1c3a28be699c3 0x33962ce814c99c7) (w 0x1c0a673c68313ed 0x1e363c68757053a 0x1a1260fc033183d 0x33a6181834d0562))) (q (q (w 0x2532675c169047d 0x334c4a74ced8f46 0x28fc4a98c3b19a7 0x25643cc879b12ae) (w 0x19ac33686330b92 0x211c53e89470a52 0x33be4a6884914ba 0x1bf461d8a3f0cbd)) (q (w 0x255c354894f090a 0x1c3c38288e5129a 0x19ac31989590f32 0x29744238a7d0a66) (w 0x2394677894d1092 0x120c51f8afa99e3 0x18cc335851f0a36 0x254c3cd87a112b2)))) (q (q (q (w 0x25344728cef19e2 0x212452e827704e6 0x28fc3344cef889a 0x19ac28f851b0906) (w 0x1e844a689590c66 0x2552678c7a70f36 0x1d8c4a44cf38e6a 0x12142418cf5929e)) (q (w 0xd3449c4cf78a36 0x33ee1a8835b19f3 0x1aa467ec6a3129d 0x29f438786a719ff) (w 0x255c51f866d1122 0x2b2442a4d01929a 0x239448a892311f6 0x9a4130825504ce))) (q (q (w 0x89c4aa4ac98482 0x12e44a88761044f 0x12d44a7861f1296 0x384286850b08e2) (w 0x287a681c66d1116 0x149c682c9530f42 0x252447d85d11a06 0x4ac0b3812902ba)) (q (w 0x2fc0588947001a 0x8d65648095046a 0x1e6c48a863312b1 0x149c472895304da) (w 0x15cc4aa4d038a52 0x342620589429a0f 0x10dc48a4d0b8822 0x3436313862912b2)))))) (q (q (q (q (q (w 0xd6c49c8a570695 0x343457d4d0f86a2 0x31d2688c40b0822 0x306c4aa4c758c4e) (w 0x287c24089be9a27 0x1b8c62089509a2b 0x10442128943122a 0xd6c2268c690e1a)) (q (w 0x1e843cc895312b2 0x146428e851f1a2a 0x224453e889713a2 0x25643138afa9a2f) (w 0x19b268cc7991666 0x147c68dc3d913a6 0x26fc60b88bb11f6 0x250c68c8957143e))) (q (q (w 0x22ea60bc94b1a22 0x287c4df88e50a8e 0x254c49c87a106b2 0x305c1a88d0f0696) (w 0x1e426384d109a6 0x245260bc00d00f6 0x254464186e318b2 0x1dc18288e51286)) (q (w 0xd44687836b14f6 0xc042054c83801a 0x31a4208894303c2 0x274449c8c83089a) (w 0x225c68b895312b2 0x345433687a10f32 0x305c28c851d0a3e 0x254260bc00d018a)))) (q (q (q (w 0x1b8c0f0840b060e 0x1e6459989591286 0x1c34208876f12ae 0x320e226844f0e1e) (w 0x1c944ac86210f11 0x252c51687990c3a 0xf640db81b312ae 0x112c1fc83f507a2)) (q (w 0x250c48a88fb082e 0x8ec180826d04e6 0x1dc03d893911ca 0xd841b382e100e6) (w 0x320c687835b06d6 0x27443e48a7d11a2 0x19b444b8891111a 0x305c4a3800d0a4e))) (q (q (w 0x8e411a823a8367 0x19a42948d0311ca 0x320e60b89470cda 0x255c225876b0f11) (w 0x1e844e888d112b2 0x254c44b888d0f36 0x250c20b81b30cd2 0x78c4a5862903c2)) (q (w 0x344600681cd122a 0x16341d6811103e5 0x182c161831b02f2 0x112c22681fd03f6) (w 0x222c4e887f514b2 0x182a088c417112e 0x177c52c88fb18e2 0x25644ab8a3f09de))))) (q (q (q (q (w 0x149c4a9879b0f42 0x147c24a8b4d128e 0x34442e481110cd6 0x250c4a584170c52) (w 0x7340f081e3122a 0x5e600686650356 0x25641d183a9152d 0x20a42b087990726)) (q (w 0x300431b8949147e 0x474271855b0b06 0x29641fb860d0c16 0x7ce24a85c913d2) (w 0xc6c274858d1015 0x11340fe81fb0586 0x7cc42087f10896 0x25620f9c495036e))) (q (q (w 0x58442a431b8f36 0x2b2454e43ad847a 0xeb405880b7001a 0x239448a892311f6) (w 0x9a4130825504ce 0x1c460643ad8482 0x1b8c36e89508b1b 0x31a468546378dc2)) (q (w 0x18dc430880b889a 0x1e843cc895312b2 0x20a61d683591422 0x21864a287a51421) (w 0x284254ec5291052 0x30364a68ac98f46 0x1d40398947153a 0x57452b800d018a)))) (q (q (q (w 0x9ac2c68a510472 0x142c25a86368b1b 0x2a7653e80170e1a 0x1712638c2e10679) (w 0x8f40188a1f0bda 0x202a685c7a302c2 0x31c64e8882318e2 0xd644a987a91289)) (q (w 0x34044a94d1186ba 0x347e3d287a91a3b 0x1884313861d1295 0x142c33584b51a43) (w 0x25146388871112e 0x253411c82411a3e 0x14342d7866c9a47 0x349643888970b5f))) (q (q (w 0x250c21281cf1229 0x34944e88c69089a 0x348c4308d27875a 0x3402691c94d0b56) (w 0x1e7c4a98945075a 0x348c4ac87990f36 0x2b244a685291a22 0xc44a3893911ca)) (q (w 0x32c06480b7005e 0x348e2d58095005a 0x1c460685291051 0x141c06a807500e6) (w 0x20a606d83391a46 0x18cc47d858d1229 0x14cc32f866b0ba2 0x225c50f87a112a6))))))))) (q (q (q (q (q (q (q (q (w 0x34442d5809518e2 0x2b244a683ad1a46 0x34a450989589a53 0x29642d6860a9a53) (w 0x18a42268afb1082 0x24544a58943082e 0x6ac0e581df03ba 0x2b244a683ad1a52)) (q (w 0x20a44a380c5001a 0x349a414cd231a22 0x254c4a689590a4e 0x28443d087a30f32) (w 0x34a63d08a109a4f 0x349e693835b12a6 0xf645b9c63316e5 0x9cc13688fb122a))) (q (q (w 0x255c1d682350472 0x1e844a68a3f12b2 0x348c2d587a70f36 0x105c1708d089a57) (w 0x208c226833d0822 0x1744336889713a2 0x9cc13688fb122a 0xeb411a85270472)) (q (w 0x349c695895306b6 0x25405f89471a46 0x255211ac82911ca 0x342639e88298e72) (w 0x2bea11ac2351819 0x2542693c4250c66 0x2d0c37086e31836 0x253c4aa895306d6)))) (q (q (q (w 0x1d8c3b084b50f42 0x222c070850b143e 0x16ac29483ad0cda 0x17c5524d2b981a) (w 0x11cc1e983d70642 0x142c227844d01ca 0x3844e887dd0a1a 0x19b45a18775112e)) (q (w 0x2534299836b075a 0x1e6c3ce895712a6 0x42c69589590f32 0x1e643ce8a3e88e7) (w 0x113421289149a57 0x349447d89d10b1a 0x14cc1b583ad0ba2 0x1e843d18953129a))) (q (q (w 0x11cc69589591422 0x348c52b85ab012a 0x24e405e88e5019e 0xc0c4a84235846a) (w 0x8d611a886088e7 0x104420c84091285 0x43a0859490c3 0x1b8c24e8b53106a)) (q (w 0x14e44a98b430e1e 0x394073846909ca 0x1942c8851f1462 0x296453e8609096a) (w 0x222c448888f0fba 0x189c5a88669112e 0x15dc2ba89551296 0x331c5a385970ab6))))) (q (q (q (q (w 0x250a000c5070216 0x25146348c7103ba 0x1c3c35489570f4a 0x225c44889d114fa) (w 0x44a785330cbe 0xce400480db01aa 0x25240b38d110016 0x26fa272c095046a)) (q (w 0x16564a985398f42 0x59c04a800109ca 0x35468882351292 0x2c19c800901b6) (w 0x8e40e589148003 0x4272c24104be 0x611a894902ce 0x1e843a0c3d912ad))) (q (q (w 0xd6c4e88953164e 0x18cc3348afb112e 0x23ec48a8945084a 0x20d6139826d04f2) (w 0x23444aa8cb70f11 0x19a45a8888d10a2 0x252c4a18633083e 0x4b40ee812f122a)) (q (w 0x8e40d581cb03be 0x4f43334851906a 0x254c319846b0a4e 0x4bc3d489150b8e) (w 0xeb411c89450396 0x2fc4a388510482 0x59c04a800111ca 0xa5a000c2351292)))) (q (q (q (w 0x1ef419083d70756 0x8c226844f0e1a 0x142c4e88a7d00ce 0x224419e833f0a1a) (w 0x19b44ee80e1112e 0xd6c4a385270eea 0x17400a8aa48047 0x39407383d70756)) (q (w 0x1f7418b844d089e 0x225c19e833f13a2 0x1dd45a1865f13ba 0x2fc472853306b6) (w 0x254c4a283ad0046 0x1e643cd879f12ae 0x42c04a800112b2 0x1e9413a89d48003))) (q (q (w 0x1763af894e8047 0x2419c80d5198e 0x170c2bb89550016 0x8d44a481670b92) (w 0x225c33540678002 0x25641ad852718e2 0x255c3d0879912a6 0x23ec48a85df0c52)) (q (w 0x2fc139826d128e 0x904011894500ce 0x4bc2ba82391296 0x25400085c90b86) (w 0x611a894902ce 0x15d44aa8bcd1295 0x170c47289150aee 0x8e4577827b04e2)))))) (q (q (q (q (q (w 0x25643d5894502ce 0x19e3d189570f3a 0x21bc09ecd09152d 0x17b447d825907b2) (w 0x252c2e184250c56 0x77c096812f122a 0x254c1ad80670396 0x1e9c4a2895912ae)) (q (w 0x25343d5879d0f46 0x8d44a481670002 0x26e43538cfc8003 0x113c4238a7d0e1e) (w 0x23941ec852b04c6 0xbc01888fb128e 0x3468580cb016e 0x419c80710466))) (q (q (w 0x254c1ad87a312ae 0x21463d589450f4e 0x251c31b852b0e19 0x1712437c0c500ea) (w 0x2756016803115de 0x98c528ca5111f5 0x21bc45f8c710482 0x3457b88e500e6)) (q (w 0x254c1ad885113aa 0x1e743d3894512b2 0x8d44a480950f56 0x348433548518002) (w 0x21be1d68c71112e 0x31744eac16311f5 0x6cc07085c90bbe 0x1e6c4ab89530eea)))) (q (q (q (w 0xeb443789590f32 0x1d411a8949012a 0x251c2948d1100e2 0x2394428894d018a) (w 0x2bbe000800d0162 0x255c2ef802314a1 0x90452840238f4a 0x22440118b43142a)) (q (w 0x25644a98637153a 0x2bbc4a2879f0f52 0x23944a38d110a52 0x31403a807300e2) (w 0x8d404a800d0162 0x8e0008851129a 0x180c38784ad19fd 0x1ea413a895712a6))) (q (q (w 0x26e423a4a158f4a 0x1ee44ab8953105e 0xeac15e87990f36 0xcf419f89590626) (w 0x2514437844d089e 0x142c24984b5142a 0x38453e80e70a1a 0x22444e888230fba)) (q (w 0x90433688971116 0x3c19c80950472 0x17142cb85c9005e 0x8d44a4802d0b8e) (w 0x32c4a385290062 0x23946888851129a 0x11d24dcc023016e 0x124c3dc882f0d2a))))) (q (q (q (q (w 0x143418983ab057a 0x113c19e833f01ce 0x208c3ee80e1089a 0x19b444b888b13a2) (w 0x124e6888529075a 0x124c4a287a513cd 0x252401685c50b92 0x251c05b88e50062)) (q (w 0x2534011800f0196 0x20be04a823510a2 0xf8c22e8a6d033d 0x12b430186c50536) (w 0x20bc4a786a319c2 0x124c4a287a50f52 0x17242cb89b90466 0x171c2e2894711ca))) (q (q (w 0x2dc01780250062 0x8c007802d0196 0x2540008851129a 0x722000c2351292) (w 0x252c2e3862908d6 0x72c0ef812f122a 0x13940678529012a 0x239411a894902ce)) (q (w 0x24e40648a57017a 0x11ac5cc40238002 0x32e2e185c70b92 0x250c0e4c303081d) (w 0x182c25c81b712a2 0x222c0708a590a16 0x254a119c6290cd6 0x255c3d08d1906d6)))) (q (q (q (w 0x25440e489430eb2 0x142c62e84b90b92 0x9bc4a2888b01c2 0x15dc4aa8233122a) (w 0x156c09885751296 0x239429484e50196 0x8e404a80cf017a 0x32452b81670046)) (q (w 0x8d44a480011272 0x21463cc8958905f 0x177c31389b992ae 0x23ec417866d0cd6) (w 0x252c11989150b1a 0x32c2ad81310aea 0x25429484e50046 0x59c05e88e5019e))) (q (q (w 0x449c80c914ae 0x295a011c2351292 0x8d44a480c900ce 0x254c3d5894506d6) (w 0x2394011894d0f4e 0x19e0008939017a 0x11ac42080e10a19 0x250c2e3825d18d2)) (q (w 0x72c0ee812f122a 0x254c1b5852b00ce 0x1e743d3894512b2 0x59c011894d0f56) (w 0x2f406488e514ae 0x25240008939019e 0x1c3a000c095046a 0x1bc43dc88590d66))))))) (q (q (q (q (q (q (w 0xc8c1da858501ba 0x316466e81fd03f6 0x29f444b87f5083e 0x1132011c66d1122) (w 0x254c4a2836b082e 0x8c4ac879b0f3e 0x1ebc3df89d11162 0x225c25c84b70f7a)) (q (w 0x2d7c04e809916a2 0x253406586290cda 0x171c2e4867908d6 0x24544a589430b86) (w 0x72c0ef81dd025e 0x8f412081ab0216 0x1aa453f40238002 0x121c336894f1122))) (q (q (w 0x19e5ba85c70b92 0x22441588a7d19a5 0x16e40cc866d0072 0x69204cc2410b92) (w 0xe3414d82d519ca 0xac1a7834d064a 0x19c04c85c5006e 0x411e824112a6)) (q (w 0x3845d485c48133 0x28c24987750b92 0x5e400780991272 0x25344a2829306d6) (w 0x1e743cf895712a6 0x8f412087990f36 0x8c2d580db0002 0x1cfc3d289568133)))) (q (q (q (w 0x107c6348789128a 0x7942b9894312aa 0x6ac2ad860b1296 0xd2c033803e819f) (w 0x1ea422d895712a6 0x2b3201fc2410f4a 0xbd4201873d06f2 0x1eb41a7834d080a)) (q (w 0x644571894319ba 0x31a421285f30336 0xfc4a2829302f2 0x32c2e480a31272) (w 0x296446880cf0b86 0x225c445888d13a2 0x9044a686330cd6 0x8c06d8001047a))) (q (q (w 0xfe04c8959122a 0x1aa403b8bc3129d 0x1c3438784b50c6e 0x211c0708a7d0a12) (w 0xf6423584511082 0x254c47d85c5084a 0x9dc33c894512ae 0xfc3d587a30f4e)) (q (w 0x8c000823d0482 0xfe04c8959122a 0x252c2b9875f12a9 0x19e44a6863316a2) (w 0x156c2e2894f0b92 0x3457180370562 0x24e41a5834d00ee 0x256401f83511a22))))) (q (q (q (q (w 0x9040d589150132 0xfe0118001047a 0xd343d082b1137d 0x34441b5893912a6) (w 0x298c634406786a2 0x177c68d40998c4e 0x2644ac879912ae 0x252c4a188fb00ce)) (q (w 0x9ac4a68945001a 0x9bc0e681d1039e 0x904011803f04e2 0x252a011c001047a) (w 0x3201fc91503a2 0xd2c1a680770066 0x19e1a88d111272 0x33e47d8163143d))) (q (q (w 0x235c52e866904b6 0x107c31b878a81bb 0x3743cf89590323 0x25143d287a912a6) (w 0x177c4ea40dd97ee 0x6663328957147e 0x66e4a283ad02f1 0x18a406e81990f4a)) (q (w 0x245403c8007024e 0x250c0f1894b039a 0x1b7a06ec1e100ee 0x96406742338d06) (w 0x1e2c46c89d118d2 0x29cc4a9862b0c6e 0x1e8c3d3894512b2 0x3744a687ab0f3a)))) (q (q (q (w 0x78c4a189151296 0x7840e6807700f2 0x3763d18a1e819f 0x2bec3198b591229) (w 0x346459989591296 0x99c2e88a1f0f32 0x8c400080dd129a 0x58447d81691292)) (q (w 0x8d609380cf001a 0x2bec249c42512b1 0x174450f86290f32 0x252c60682591292) (w 0x250c0e781e5122a 0x23ec0b48949046a 0x49c067800d02c2 0x12de5298944846b))) (q (q (w 0x33c0068169046a 0x12e448840cf824e 0x14ec26e4235896a 0x14ee28d84e58a3a) (w 0x18a431587c71299 0x3403b8d0e8b1b 0x25144a98cfb0066 0x49c00087ab0f4e)) (q (w 0x1bc63d289448d67 0x19ac33383ad0332 0x9c035800c905f 0x1ae0938107020a) (w 0xcc4a98cfb1289 0x256442a879b0f3e 0x43148627122a 0x467d8d049163)))))) (q (q (q (q (q (w 0x5a401984b71223 0x279e20f878a93ab 0x1ea44ac819112a5 0x1e44a1819b0f3e) (w 0x3448a81e100ee 0x223446889d510aa 0x1ac28f8127105e 0x2534458800106a2)) (q (w 0x11720c8c2310d66 0x24444a287a507da 0x3fc27e80930662 0x5a40b08033004e) (w 0x252c5ac81e3001a 0x33c1a8806b0322 0x23940008231024e 0xfe4170834a80d7))) (q (q (w 0x254c1ad80cf9272 0x112c1ec89570f42 0x9040d589d10f92 0x105c1a8827311f6) (w 0x251413689151286 0x4035823d04f2 0x18cc4dc419191ca 0x66e336866b0bbe)) (q (w 0x256438386330f15 0x25343d0879912a6 0x24544a184171456 0x8f413c894504da) (w 0x2364472800100d6 0x33dc4a343ed8322 0x255c2ef86691a06 0x23ec0cd851f07da)))) (q (q (q (w 0x25340ef817904e6 0x9b448a82411456 0x1ac11e8279128a 0x64444b88e50002) (w 0x165c4fe46b383ca 0x1c1e57684830b8a 0x254c1ad8abb1271 0xd4428d853b0a8e)) (q (w 0x254c41a831a8a77 0xdc1a68cfb1272 0x1c1c4a485d10a76 0x23ec13c89450482) (w 0x25341a8823d04e6 0xc6e00380011456 0x25644ab85df1069 0x24e44a9879b0f42))) (q (q (w 0x904000834d19f6 0x9cc47d8279128a 0x101439d453b86a2 0x24e44aa834b19d2) (w 0x2d4441a87590ab6 0x1e844ac89570bbe 0x23ec12081ab0f36 0x28ac4a6835104e6)) (q (w 0x7bc48a894b0b1a 0x1ac11e826d000e 0x2435988e50002 0x254411a860c905f) (w 0xd2c445830314b2 0xd6c29389390336 0x251c01b882f12a6 0x1c00481ef0636))))) (q (q (q (q (w 0x9e44a282410356 0x16341a8827311f6 0x252c29d826d122a 0x8f4515894d0d66) (w 0xc6e472800100d6 0x19a41f685df12ad 0x7740c888970336 0x252c2c6831b02f2)) (q (w 0x28ac4a682410d66 0x9cc47d8279128a 0x1ac11e826d122a 0x25220c8c8e50002) (w 0x2fdc2e485d10b86 0x4bc4a589430b1a 0x28ac4a681df03ba 0x9cc47d8279128a))) (q (q (w 0x1ac11e826d122a 0xc6e0c888e50002 0x149c3058a5b0335 0x170c4a989470ab6) (w 0x255c4a487a10e0e 0x6ac2e485df0ba2 0xc6c0bc827311f6 0x28ac4a68279128a)) (q (w 0x9b448a858d0482 0x2394000806b047a 0x1ace1ec844e87db 0x24e437184730c6d) (w 0x109441a878b08e7 0x1e843cc895312b2 0x183425a86b312ae 0x22344e88a5911a2)))) (q (q (q (w 0xfb433488971116 0x6ac302858d03de 0x9b448a827311f6 0xc6c0bc80070322) (w 0x28ac4a68279128a 0x1ac11e824111ca 0x1e844ab43ed8002 0x2fdc4a985df0d67)) (q (w 0x33dc4a38d030a4e 0x212452e819b0a3e 0x7944a18417089a 0x9cc47d83ed1296) (w 0x5e40c8826d122a 0x253413c89450636 0x8f412088e51456 0x33a035c00100d6))) (q (q (w 0x225c1a88d110f92 0x33e20b866917ee 0x33c0f981110cd5 0x252c4a1858d082e) (w 0x77c0ee89150526 0x36c0d580010396 0x33e221866500d6 0x14a44a98cf1128d)) (q (w 0x28fa088c66b0a66 0x254c4a387a10e0e 0x64633285330a52 0x43838023128d) (w 0x1bb459a419b80d6 0x1e2c30581fd00be 0x296446884251692 0x225c445888d0fea)))))))) (q (q (q (q (q (q (w 0x250a0f9c00f0222 0x7cc04c8915039e 0x1e844ac895306d6 0x252451f8d2b0b9a) (w 0x6ac00081910336 0x5e4118866500d6 0xea45164191819e 0x1e241fb835f06ca)) (q (w 0x275a0cdc41918f2 0x1e6c4ab895307b2 0x15840cd89590f32 0x250c47d8b510ac6) (w 0x1ac0d581cf04d6 0x234444b87c913a2 0x66e0c88669111a 0x4fa0f9c799143d))) (q (q (w 0x33741da87af0fbe 0x7ec5a885630aba 0x225c3fa81fd0102 0x7cc4ac84250cd2) (w 0x66c48a829302e6 0x1ac06d81ab1292 0x5e400784430cca 0x8a09fc191019e)) (q (w 0x4fc38389470a52 0x5e4118806b0002 0x274c32f4023819e 0x177c1ec836b027f) (w 0x1e6c47d895712a6 0x24544ac826b0f32 0x1ac01186290c4e 0xfe44f581108047)))) (q (q (q (w 0x1e6c17089590c66 0xdac49c89530696 0x105c67783511a22 0x7444a189150526) (w 0x5e4011894b03ca 0x6ac0008231019e 0x110c332806b01b6 0x24545fb89428047)) (q (w 0x8f40338b5903ca 0x33e000806b141e 0xf540a08083052d 0x3a40c0817d07a2) (w 0x1ef43d780450fbe 0x251c29484bb07b6 0x158c2ae84b50a3a 0x33c4a58b510c1a))) (q (q (w 0x222c3ee87eb14b2 0x53c0d58669112e 0xd4007806b00ce 0x23ec0b489490ba2) (w 0x8f4507817902c2 0x4fa041c0010046 0x1e6c4ab895307b2 0x19c31389590f32)) (q (w 0x5a44a485d100d6 0x283c0bc816111f6 0x20c0008023047a 0x254c52e865e819f) (w 0x2564226879b1092 0x24544a18633082e 0x33c4a58b5903ca 0x252447d85d10106))))) (q (q (q (q (w 0x19c0bc816902c2 0x4011823d141e 0x189c01f402380d6 0x1ac45f3403f8c66) (w 0x4d447d40838d5e 0x8f414b82750f7a 0x20c387806706d2 0xc8c0408593076a)) (q (w 0x31640fe81fb0f12 0x250c48a800f083e 0x78c0f281d1001a 0x255c0d5800103be) (w 0x29f444b87f50f4a 0x19ac44688d11122 0x14cc3cf8959007e 0x8c4a287a912a6))) (q (q (w 0x1c9c516400f80d6 0x7ec3c4811d074e 0x8d2040c41f07f6 0xc0c0068951006e) (w 0x1dc040894303ba 0x24e41a6834b05c2 0xd44688836306d2 0x225c3e487f50002)) (q (w 0x182c306888d11a2 0x29640d5800f1296 0x254c299866b1116 0x256401f806b0f52) (w 0x20601189450f3e 0x109c4aa855f0105 0x338c4a787891836 0x1c3c37086af0d52)))) (q (q (q (w 0x1ac456c89510e1a 0x1e944ab80810e1e 0x2234468889114fa 0x252c305860d096a) (w 0x222c52c81ab001e 0x1ea44a985330cd6 0x1e7c4ac803f00d6 0x3402007c023128a)) (q (w 0x19c0b48033006a 0x7340e5823d001a 0x4007891504de 0x254c29987a50cca) (w 0x8c4a2806b0f52 0x185c31b870c801f 0x19e44a38b750a56 0x40b4823d0e0e))) (q (q (w 0x254c1b5879d12b2 0x1eac4a2806b0f4e 0x287c0f181df001a 0x27a453e83f905c2) (w 0x105c6348841108e 0x7940e88943122a 0x1e744ac87a30356 0x1ac3d3895306d6)) (q (w 0x3c4a687ab128a 0x18dc20287388047 0x1e2c25a855b0e7a 0x2344306860b0f12) (w 0x2104421895514b2 0xdac0d5844d179a 0x7c40f784250b1a 0x1e744ac87a312ae)))))) (q (q (q (q (q (w 0x251403587a712a6 0x252c007894d0f56 0xfe00480070046 0x9c411e8169143d) (w 0x1e8c000803f122a 0x31a201fc00f129a 0x1e44a1863716d6 0x254c1b581e100ee)) (q (w 0x252c2c6806b0f4e 0x1eac4a284250046 0x3c4a6879d12b2 0x2f341ec813c80cf) (w 0x4b4097827711f6 0x1094033800d141e 0x451e89150b1a 0x1e744ac87a312ae))) (q (q (w 0x1ac3d3895306d6 0x3c4a687ab128a 0x3e01f80231296 0x2514011c7ab1299) (w 0x19e1318265007f 0x245412e825f007d 0x19c47d8161147a 0x1ac0078241047a)) (q (w 0x1cfc414400f8002 0x250c20f8cdd0e7a 0x115409581290812 0x23944ab879f12b2) (w 0x8ec137891504f2 0x8fc3d5894d0332 0xfe3d28001001e 0x339c3de846f129d)))) (q (q (q (w 0x127c0be846b026a 0x254414b848f008a 0x1bbc67189550106 0x1d1439f87470dc6) (w 0x23444478cdd0f16 0x225c3f58043111a 0x1ea44a985330cde 0x256413789150c66)) (q (w 0x53c13a88fb0f3e 0x6644ab827911ca 0x1e9411f87ab129a 0x4007823b0482) (w 0x24e46888ad88087 0x102c183830112a2 0x250c20f8042808b 0xfc0068057008a))) (q (q (w 0x19bc4488a7d08aa 0x23943d489530a66 0x9bc48a863304f2 0x8fc0cc879f12b2) (w 0x3c11d82410f4a 0xfe3d5894d0002 0xd3449c8d111a3d 0xfc0b48033006a)) (q (w 0x25344a988e50a66 0x1eac3d4827908b6 0x3c11d8241047e 0x1d8c4a7403f8002) (w 0xcc38786a70d46 0xfc4a2836b006a 0x197c4488a7d0a66 0x23ec2e8823b0482))))) (q (q (q (q (w 0x8fc0b4894902c2 0x5a46828001001e 0x10e000800f047e 0x274421283d908a1) (w 0x1e8444b895912ae 0x340c4a986690f36 0x147c28d89470a4e 0xd401f89450482)) (q (w 0x14ec0b088fb0ba2 0x8fc01981691292 0x10c472826d122a 0x19e000800f0476) (w 0x251431984250629 0xcc29d8665007e 0x10c472826d122a 0x8fc11d824100ce))) (q (q (w 0x3472035c001001e 0x1ac4ac87990f36 0x10c472853b00ce 0xcc11d82410cca) (w 0x3c11f8169006a 0x3744a640438002 0x3c11f81690086 0x1bb43c540438002)) (q (w 0xc1c20740678c6a 0xe3c3df83911286 0x4dc0bd8805007a 0x1c3438787730106) (w 0x4e42f085d910b2 0x53c56c895100ce 0x21143f4884311a2 0xf64228884714fa)))) (q (q (q (w 0x9dc47d87a312ae 0x23943d3895306d6 0x2564212824104f6 0x245401f89450f3a) (w 0x3402b823b04e2 0x3c11f80dd02ce 0x146a01ec0430002 0x14ac4a380679a2a)) (q (w 0x19ec4a988e5007a 0x8ec3d187a704f6 0x21d201ec001001e 0x46c39485310a5a) (w 0x2cac56c85830b5a 0x236c53e8b490c12 0x189c420884714b2 0x254c4ac8d0f1016))) (q (w 0x252c0cc87a10f32 0x2c03d84d1182e 0x3c11d8241047e 0x10c01f89450002) (w 0x1ae25a803d129a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1302671),(2,220453289410566),(7,1302683),(11,3481935),(17,1581152),(29,98416693690502),(30,1843359),(31,1581215),(32,1094504467595583658),(33,1302663),(34,7464392256121550309223642268565521),(46,1884275),(51,136353402183822),(53,932356733967360107),(66,1062978718233223343),(76,309514329630138468605683433504),(101,532377691032703401500782886926),(111,19647258394225192422604814),(112,3383631),(113,2892111),(143,534854176828936409132123234440),(153,4427475311459307946008),(157,2744623),(186,47525417885100442990887960881211252750),(204,1116980128896524377),(217,393709063229403233227071037472),(228,1058448728716075162),(234,1094495670428213395),(249,2072790),(251,3416411),(252,3481903),(275,1058472920119394418),(276,968388282987126926),(281,1094503917571096746),(299,1135043461982617789),(323,1445681871819423758),(331,222104838832168),(390,8633913992245169733770),(399,106114953126063),(403,103915594293390),(427,13577348635934796931113),(448,132503232192657),(450,8670983144970466771151),(452,1080969475564880016),(453,123709286916303),(470,6510092321),(473,7707625170669437038695704552898632),(475,128150416794022560659816468),(482,1135043461982617785),(501,136352328261784),(503,11806208971939372072977),(505,109411771653769707727052827),(541,106115557032093),(542,3099395317540793450536),(559,1139513522008596634),(560,216059672625224),(569,7453326847636038066222),(582,8486466158039661658246),(585,138542827675677),(603,1753152),(606,27203930345656097046069258),(621,1067481768373346442),(626,579421832554398342737652990090),(630,34156139261147557071765518),(631,68457777383732921370886133584905871386),(667,8080642265626245783698),(668,1974502),(678,1013426478418329745),(694,118211795427475),(707,1013431426891784399),(712,1040449725382910154),(714,1884272),(724,73752592536779443454320793),(727,871610736541905742518072639502),(764,123709622419609),(765,15101272217),(766,136903761952921),(805,139103322218696),(814,1135030266232520860),(815,12987016787981636993041),(857,1974392),(877,8670987641972487217325),(888,2039872),(889,37480722275689318188646444),(894,72543814295617704243101838),(899,968387729405624455),(928,136343804387353),(937,1139544311555596466),(938,136355885244595),(954,1020099166546597742856454406176),(966,9150688574425945243852),(970,136355885326525),(983,213856219643910),(984,3121521),(985,216055242899462),(986,218254266155014),(987,842269349062525062),(988,213308745809960),(989,8117553798958432731270),(990,222652312666118),(991,224851335921670),(992,224853617901608),(993,1414228693312036890),(994,3023169),(995,1843324),(996,3547451),(997,37782916774058281973399612),(1000,3219725),(1001,2842939),(1002,3350797),(1004,3481873),(1005,3514641),(1006,3547409),(1008,3121505),(1009,106115288629401),(1013,3547417),(1014,3121473),(1017,3514653),(1019,216057524879400),(1022,3514655),(1023,3547423),(1024,32038452888361113923944458),(1025,103366643826827),(1027,220455571390504),(1028,3187043),(1030,3186983),(1033,3350823),(1034,1040450275608092807),(1036,3350827),(1037,102815008776326),(1039,963857192078991494),(1041,3547439),(1043,3186995),(1044,134154512908402),(1046,3350835),(1048,218258695880776),(1051,3416379),(1054,3121467),(1055,2842959),(1061,1292586425543950368),(1062,222656742391880),(1063,3099395317538511470598),(1064,2039932),(1065,1053937981860438171),(1067,1053958323832209555),(1068,224306009833544),(1069,1950094376806252576),(1072,801725404456427581),(1073,8929215044004330725581),(1076,3023183),(1078,990912328437964954),(1079,4097428063252248214393182591770638),(1082,34457559077345613054541842),(1084,133605831188693),(1085,2892119),(1086,34155733486843123370377230),(1087,2842911),(1089,3514715),(1091,119311441690777),(1092,133605831123122),(1097,3023201),(1098,24181431311140196295327758),(1100,23879015370781403396653070),(1104,36271648864107700828045352),(1106,2974017),(1107,3416427),(1108,32342381650910976496230442),(1111,3023121),(1113,87971601694747),(1116,788217355763310730),(1117,70730683825120790760251596),(1120,1058460275534053515),(1122,8634058125577939419334),(1123,3449209),(1124,15089999637986056503336),(1125,4612172457219889520669),(1126,26297235985448724523532298),(1128,3416445),(1129,309519165813032273038830600224),(1133,3383659),(1137,864786795631353905),(1154,1094495120471548102),(1156,9150621011629736509529),(1181,12322934001327489499206),(1183,8264925050529462878257),(1184,1080959577744744497),(1235,1292568830941724704),(1239,827018908498896205596313862214),(1241,14832836817),(1242,113813011112078),(1243,968358042658816138),(1245,11142049619144025038865),(1246,1884281),(1247,2031846),(1248,2072806),(1249,3383583),(1250,2629919),(1251,136352328261805),(1252,1292568831210160160),(1253,6420237140058287759494),(1254,1058459725644046478),(1255,932357836364963985),(1256,3547457),(1260,1094503917638443206),(1261,139103053766856),(1262,3383599),(1263,12986944725439260139551),(1264,83022926962826),(1265,1589788262728417302),(1266,1589788262728384526),(1267,14020088505352482938909),(1268,3383611),(1270,8855148803293056737310),(1271,95668787273871),(1272,2629935),(1273,94018378809487),(1274,869297544366366874),(1275,9150666051479267770566),(1276,972895730972352647),(1277,119311240405195),(1278,977397681265098894),(1279,96218408665131),(1280,116562259992721),(1281,71334740879533037279838348),(1282,954876934080757899),(1283,1058448728514674830),(1284,1661854653933240334),(1285,11806425149669892284448),(1286,2482463),(1288,2031703),(1289,2072663),(1291,968386083359498375),(1292,990912328638914707),(1293,10551947470165694996494),(1294,86441775180659589822799886),(1295,2031830),(1296,11142315338119512449038),(1297,1008885485730537503),(1298,1044962120431952007),(1299,1094477525801844870),(1300,1013423728900579470),(1302,4206091864026900660242),(1303,109962371203209),(1304,118211527385238),(1305,1364608281359892494),(1306,102266997989522),(1307,1445688469694529562),(1308,128105185640615),(1309,120407060603014),(1310,87421711769734),(1311,136354475982937),(1312,102814874558598),(1313,990912328437547147),(1314,14508844000472858901004302),(1315,788217906391629963),(1316,119311173296331),(1317,968361891486441614),(1318,2892079),(1319,19647258394216945615552526),(1322,3121499),(1324,3383643),(1325,2892123),(1326,3514721),(1327,1589806406616612896),(1328,2892097),(1330,29319845686888028388589600),(1331,2744607),(1332,1085494517078286505),(1333,62871780463815627174445190),(1335,990912328639307915),(1336,2580767),(1337,1134992872366907451),(1338,19647110820264355939139598),(1339,116560246309013),(1340,842269899086741643),(1341,932347939015483531),(1342,3481969),(1344,9298167939323382202461),(1345,1135039063399211180),(1346,1080987070167130256),(1347,1040445877024571527),(1348,94905289007684416478355482),(1349,19647110820272602746191886),(1350,1089974476467503274),(1351,1053962173599539338),(1352,34156139382775536758947882),(1353,968361341596418201),(1354,8634062630277010899082),(1355,37783211921949166198521888),(1356,3121515),(1357,986406530055766216),(1359,968361341193633926),(1360,8633918497494601515146),(1361,720663361889640587),(1362,1918659564040838266886),(1363,32340684347767820887670790),(1364,977373487780929670),(1365,19647258394225192691040270),(1366,936862532081139847),(1367,990912328639144095),(1368,132505379938511),(1369,85222285721734),(1370,129207784136843),(1371,1058466322848465038),(1372,129207784038539),(1374,1139531116342493384),(1375,986406529451647123),(1376,990912328639144083),(1377,3481963),(1378,96218677321870),(1379,103916332540050),(1380,1843287),(1381,87421443301514),(1382,73751411801024293963628692),(1383,7416487435123968778406),(1384,1080943079768596527),(1385,14020088508102268911676),(1386,116008879734918),(1387,1094495120404332698),(1388,13577366650333239574576),(1389,1040449725315760270),(1390,968390482010407111),(1391,1013431426891808968),(1392,7084252354570109820987),(1393,118211594215559),(1394,121510599164104),(1395,968388282987135177),(1396,8855301946026721869968),(1397,123709622509772),(1398,968389382498336903),(1400,1089973925570625682),(1401,121510196510920),(1402,123709890977992),(1403,1013397337668722827),(1404,977398780709625990),(1405,29319845722916825407553568),(1406,932353984919879819),(1407,13577348635934797078569),(1408,1094495120471548054),(1409,1040445326731919498),(1410,1094498968963555482),(1411,91819019985034),(1412,91819623989391),(1413,1058466322915647686),(1414,118211594494102),(1415,79167991570447),(1416,95667175546895),(1417,8154384215269987958920),(1418,1135043461982658740),(1419,120410617782426),(1420,10551929440923711389721),(1421,133056142303399),(1422,27808651491856696322809878),(1423,309504657042854804172140847118),(1424,127007620407462),(1425,1121520016703504534),(1426,8634067138824709456076),(1427,11806479192865420607517),(1428,1135037413930541228),(1429,13356005721448725102666),(1430,109412682498185),(1431,10551947470165694996502),(1432,12986944727638752886807),(1435,104576031414278396255133725),(1436,8523206506205483950226),(1437,134702725243050),(1438,1292586425275514912),(1439,29319698112917294823981070),(1440,10551803340134145040406),(1441,34156139337730741036646417),(1442,515043509127709532471063355532),(1443,1040449725517127830),(1444,12765709902292852490266),(1445,1013413832088191132),(1446,114363102093451),(1447,105559626096671),(1448,29319845736440270149648410),(1450,1139539913509396685),(1451,716156463458951310),(1453,1040455772025503878),(1454,1589814654229102662),(1455,29319698112943136233275424),(1456,29319698112917294823981078),(1457,13577312604388730871887),(1458,12986944725439193096224),(1459,1873550777474809888),(1460,1067455377946534026),(1462,8966176068551625236614),(1463,6862999541770848927915),(1464,1058459725509836934),(1465,37782510927659966457446429),(1466,118761685926023),(1467,114363102478471),(1468,968389382498762887),(1469,11806461178467179560985),(1470,34156139369260889183813712),(1471,8486475169637500305608),(1472,13577312604388260962352),(1473,1562802403186180128),(1474,1855536378965327952),(1475,70126220951341723301773511),(1476,8560329705974331457736),(1477,1040455772629418119),(1478,11584965138294637936671),(1479,12765561280205473407007),(1480,1058466873409683661),(1481,9298276039463033012434),(1482,29319845686895725909377038),(1483,240188175867049786649616834577),(1484,29319698112943135964528654),(1485,986403780672577675),(1486,8707921672962785788108),(1487,98416425255046),(1488,1040450275608510671),(1489,7969961829223145488518),(1490,103916265373864),(1491,10551893412126692425745),(1492,1504311682318065678),(1493,104576695564619044209549341),(1494,15680295474736128606282),(1495,1914091971287842864),(1496,1630427866926506058),(1497,981902380739747991),(1498,13356465095208189386826),(1499,9003105606939157643476),(1500,133597307232307),(1501,1053937981860438159),(1502,34156139261156903793066016),(1503,134156727500883),(1504,34155069322960886986653713),(1506,1040449725516660871),(1507,309519165923766794971811274812),(1508,27808651527870649867649046),(1509,1914073277308387342),(1511,9298240006267967611082),(1512,76171182140359338062610634),(1513,76171182131347190535807180),(1514,118761685827607),(1515,87420973490319),(1516,33853944816845430664527916),(1517,33853944816845430664527933),(1518,720663361621205127),(1519,936862535503724682),(1520,1013428124329910414),(1521,121510263660744),(1522,869298643810885777),(1523,37783101318056363772248104),(1524,111225787599529900205940815),(1525,118761685434451),(1526,34155991687204313848217632),(1527,711653963477475462),(1528,12765709898993713274909),(1529,544757697290793403921059741836),(1530,968389378673074311),(1532,103915929870504),(1533,282279648581410686116397965330),(1534,827042477460455760500823244872),(1535,1932097572630626384),(1536,972895731106177177),(1537,139103053611165),(1538,1558361475721683018),(1539,14905514182850183004200),(1540,2744641),(1541,1878069771875745884),(1543,8377170021389043374715695199281226),(1544,8929206035155875692742),(1545,69823804983961881857605799),(1546,1121523315976626377),(1547,512555236452529920523408777248),(1548,76171477315286115515269330),(1549,1094504467595583690),(1550,1139544311555875029),(1551,116009685147786),(1552,1040449725516685447),(1553,62871706699349633019265160),(1554,198465338834984),(1555,1040450275608510665),(1556,1715924790516842528),(1557,37783211944482009621430304),(1558,29319845722916825407619104),(1559,97318457368710),(1560,8966104026352293486731),(1561,134702658117778),(1562,127008761258150),(1563,986391685037965469),(1564,73450951463264434129682638),(1565,1040450275608019079),(1566,29319845686869884500394006),(1567,846779545692643467),(1568,1058449279075721355),(1569,118207768879242),(1570,986399382491603098),(1571,777500098112323837167787278395),(1572,1044962122310992040),(1573,940907879848905379600898433116),(1574,1058452027854921882),(1575,8929264583050610270409),(1576,968361341193699466),(1577,36272091640008663774887976),(1578,116008611340426),(1579,121510733349021),(1580,37782916796570231252451357),(1581,133055068405939),(1583,1085496717980852429),(1584,136903762043084),(1585,1121523315976560841),(1586,1121498024121827481),(1587,11806479192865622130720),(1588,11806479192865622065184),(1589,162179173138438),(1590,32039854976035745423245318),(1591,127008761233513),(1592,1072102622277173260080468197390),(1593,13355969693751284949066),(1594,309514329630174497402702397472),(1595,1094498968963268755),(1597,118211594469399),(1598,1121529911972421813),(1599,102266595254418),(1600,53199119357155448965939336),(1601,7139801891966911848125279077146656),(1602,1044962122311327951),(1603,1058462474557808840),(1604,932356186828841099),(1605,113809252556943),(1606,76473708738656327737770163),(1607,1589839395723903036),(1608,14020088512500852293692),(1609,8265136760399987286172),(1610,1842034374364004401),(1611,4206114382025037512722),(1612,114363101986891),(1613,1121531013698519208),(1614,121510599155912),(1615,127006881923177),(1616,1121529913046376658),(1617,1121529913046393045),(1618,1094495119531794579),(1619,1058460275534569670),(1620,1085485721589465289),(1621,1094493471136465043),(1622,1117015867454570701),(1623,7637843847213575422091),(1624,9150634522432981614804),(1625,70730204196260227071967433),(1626,14020088509750529499195),(1628,1094477525197996179),(1629,121510196502728),(1630,1661881594719895584),(1631,34156139369260888915312672),(1632,1040445326933213319),(1633,1044962121035858055),(1634,1089990971155439762),(1635,1040450275608486035),(1636,1040449725315375251),(1637,9150666051479267909830),(1638,130306356682952),(1639,1589832797848731696),(1640,34155991763778151360233489),(1642,8965964399367460831366),(1643,1562782060006162458),(1644,8966104026902922125513),(1645,106114953126033),(1647,936862532349649030),(1648,1117024664621359281),(1651,74962367014719950362837190),(1652,68613440138143526198296711),(1653,968361341394993287),(1654,2039904),(1657,134155586912370),(1658,1884374),(1660,96768164479022),(1661,747675611052908593),(1667,120410953375858),(1670,851283140420542555),(1672,3288719377),(1673,1062978720179503218),(1674,16644694215),(1675,874048237099767724484738801696),(1680,909811795513581661),(1683,37782510927659965920575517),(1684,1974359),(1685,16980295769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573637,get4 s2573637 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573637 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18843138a191295 0x8fc095803d129a 0x1cea040c001001e 0x1e844aa8953176a) (w 0x222c46d8a1f0ec2 0x8ec12080810cd2 0x25242e881290256 0x23ec01e894d02ce)) (q (w 0x4007823f02ba 0x25643cc8d148107 0x10c035800d0106 0x428c84b50a36) (w 0x1d84113894e80d7 0x4a40b389490ec6 0x230400680838256 0x3c11f806b12a2))) (q (q (w 0x250a035c0430002 0x1ce4625873d196a 0x33e01f8945001e 0xfc4a2800f10c1) (w 0x3a6359895281bb 0x33c088c76112a9 0x204446894911a2 0x19b4095812902ce)) (q (w 0x8ec120823f182e 0xfc4a28001001e 0x147c01e894d0086 0x17444a440cf80d6) (w 0x4d60ae816711f6 0x24541b5863314c9 0x904139826b11ca 0xf445f3878a826f)))) (q (q (q (w 0x2344225844d0586 0x19ac44b888d13a2 0x253409b88fb0482 0x8ec01f8945007a) (w 0x252a09cc001001e 0x3c31086271486 0x4e209ec03d129a 0x4dc47d85dd0bae)) (q (w 0x6643d089530476 0x411f803d129a 0x4de01f8945001e 0x250c136804511c9) (w 0x10442128419122a 0x19ac4488a7d026e 0x254c09a800d027a 0x8fc06781990f42))) (q (q (w 0x4007823b0482 0x2534021803f128a 0x116035851f007a 0x66460b8167143d) (w 0x8fc02289590f32 0x4007823b0482 0x2534021803f128a 0x59c0f94045807a)) (q (w 0x1ae000800f047e 0x40078083047d 0x33e56989508107 0x234409480dd0106) (w 0x25640408669111a 0x90411f813500d6 0x2534000800f0476 0x2dec4ab4083807a))))) (q (q (q (q (w 0x274404189530f42 0x20406e8669112e 0x4d447d806b12b2 0x90411f815d0252) (w 0x2514000800f0476 0x1ae01e894d007e 0x58c4e88b7b11f5 0x28446418949112e)) (q (w 0x90411f89570332 0xf44a680010476 0xfc4a2800f00d6 0x1f1456c40818086) (w 0x254406ec44d0107 0x187447284d506d6 0x189c48a894b04da 0x3409b86210c66))) (q (q (w 0x8ec120806b0366 0xfc4a28001001e 0x1e844a985270086 0x253402289470102) (w 0x2060408851007a 0x1e6c0cc81b312a5 0x8ec120823f0f32 0xfc4a28001001e)) (q (w 0x1ac01e894d0086 0x3444051886e826b 0x1ec18085291272 0x250c136840b11ca) (w 0x25642128419122a 0x340408411026a 0x2534022894700d6 0xfc4a28043007a)))) (q (q (q (w 0x6000800f0476 0x19ac0568d17128d 0x449183ad10de 0x3484180893900e6) (w 0x75c208840b00f6 0x10644a18425122a 0x255c3b8844e801f 0x225c3d088410cd2)) (q (w 0xcf4638895313ba 0x14644a380ad0a4e 0x248c1d6800f0a3e 0x24e403982e10002) (w 0x102c03d8d210602 0x109448a81d70822 0x1dda007c4191286 0x223c3ad88c70d6a))) (q (q (w 0x21342ef87450cd2 0x9f4292852111f6 0x147c28c8105128e 0xf64a987a112ae) (w 0x142c56b84b91295 0x1d644a38955015a 0x222c0708a1f1a2e 0x228c4ab803d0cd6)) (q (w 0x254c14b87c10f42 0xd6c222835511ca 0x3484007835106b2 0x1ec03683011272) (w 0x3104205895100e6 0x106448a894303ae 0x104421284210846 0x3e0008923075a)))))) (q (q (q (q (q (w 0x844ab87bd180d 0x8b411787a10226 0xd6c05689530a1a 0x449183ad06a6) (w 0x843de403d8586 0x2e9c286822f0226 0x1fdc412836d0142 0xc743c5403f852e)) (q (w 0x1e841e989568087 0x248c1d68953007e 0xfe01e82c30002 0x2cc1a58305019d) (w 0x10c01f836b11ca 0x1ffc02b803d1272 0x2234468888b01c2 0x274422683510896))) (q (q (w 0xeb4007866b112e 0x2d42a38518807b 0xd641ad88e512a6 0xebc08c8a2c807f) (w 0x1e241fa83f90e4a 0x31c4a1834b05c2 0xfc49c8a7b0086 0xd44161803d128e)) (q (w 0x1f24468844d0896 0x19ac44b888d13a2 0x1462021c00f075a 0x27a42774045818e) (w 0x1c72035c1af07f2 0x28bc23184b10e02 0x250c035891504fa 0xbdc18281050206)))) (q (q (q (w 0x255c170806d0602 0x1e841be834b069a 0x149447289530166 0x1144a385290a4e) (w 0xeb43c180011246 0x116021851f001e 0x2062ef83d91859 0x21342ea87451855)) (q (w 0xbec14f83a1052e 0x12c48a806b1286 0xd54082810304fa 0x1b4555835106a6) (w 0x20447d82e100e6 0x449183ad001e 0x44c00f8aa480d7 0xd04116822f07a6))) (q (q (w 0x274441187ff0896 0x33e555835506a6 0x213414b87470f11 0x225c46c86690baa) (w 0x2aac1a98355019e 0xf4c3a38a96819f 0x44c15187be826b 0x270c4ee822d067e)) (q (w 0xd542268a4f1082 0x1ccc1cf4137815a 0x103c20585c30776 0x293c4a186df029e) (w 0xb9418882e312a2 0x216409a8137052e 0x172451f85d5109a 0x14a4472806b0cca))))) (q (q (q (q (w 0x1e844ab80cf0a3e 0x149429080ad12a6 0x11449c80430a4e 0xeb402b800f1a42) (w 0x1e22035c0011246 0xf4c14b884d0e8a 0x22344e888d10896 0x19a41a98355112e)) (q (w 0x1e844ab806b15f6 0x149c292852112a6 0x24e4021800f075a 0xcfa035cd21008a) (w 0x21644a787bf054e 0x255c51f85d50b22 0x8b44a981130f42 0x270c4ee85330a5e))) (q (q (w 0x210424a8a4f11ca 0x113457d8095016a 0x1ac4a3803f0a32 0x10c28f80451272) (w 0x248c1d686651a42 0xfe00780570002 0x160c2d6872310e9 0x2d2430487890376)) (q (w 0x21044218a5911a2 0x1ae313844d15f6 0x254c3d0854700cd 0x1ac1ac835b11ca) (w 0x248c1d684d11296 0x1d425a800f0002 0xf4c2ea843c80cf 0x2104445844b0cd2)))) (q (q (q (w 0x1ef409a829680d7 0x8bc28781ad0042 0x1ac4e180e1045a 0x23ec082827d122a) (w 0xeb401e80810a3e 0x1d425a800f00ae 0x19c4a380ad00de 0xd4c1a880011246)) (q (w 0x255c1ac88e506aa 0x2061ad89530f42 0x2c9450f87591a0d 0x189c4a584cb09aa) (w 0x1e844ab80810c42 0x206033835b12a6 0x255c2ea862d15f5 0x254c3df87a110b2))) (q (q (w 0x8b401085270226 0x21c44e1850f0a16 0x11346388a4f1082 0x19c4a380ad0102) (w 0x15c0008923075a 0x1e2a033c4b5001e 0x234452e866b09ce 0x20631888431092)) (q (w 0x13442a38d151189 0x33e3d084e109a6 0x33c4a385210079 0xd641ad88e512a6) (w 0xeb43188081089a 0x149401e4081801e 0xd6c3b580e8807b 0x2344226844b0f12))))))) (q (q (q (q (q (q (w 0x19ac44b888d13a2 0x1e8468a40cf875a 0x147c298851b12a6 0x3c01e8947019e) (w 0x11b45af40cf80ea 0x15a429289490b9a 0x1354592894708d2 0x189c4a584d10996)) (q (w 0x19c24780cf0c42 0x19e25a83ad0102 0x254c050837d11c9 0x44918ad90a16) (w 0xdf44a9408186a2 0x204294852711ca 0x134426a894712a2 0x1ec03a834b096a))) (q (q (w 0x10cc217829e8103 0x24544a1840b019f 0x252c5a481b10382 0x38452c8a7d0102) (w 0xb342268841108e 0x24e41a5834f06a2 0x12d403a807b00ce 0xeb40008923007e)) (q (w 0x7644a5403f801e 0x19e3198627122a 0x11341a9835500d5 0x270c3d0884112ae) (w 0xf4293822d12a6 0x14644a38521015a 0x10c022851f1272 0x6ac038807900ce)))) (q (q (q (w 0x248c1d6800f007e 0x6f43df400f8002 0x1084225403d8372 0x112c1d78788807f) (w 0xd543dc40438842 0x28dc634404586a6 0x2b742e240678832 0x206181893880d7)) (q (w 0x1ef2074c483142d 0x11a209ac1bb037e 0x112a09bc6510c9a 0xa5a09cc41307a2) (w 0x273a09ec35306aa 0xeec207413f898a 0x124c48a41418816 0x5ee328864f02f3))) (q (q (w 0x102a0bec7a712a5 0x1e844a9419183b6 0xbc1a18c2e8337 0x6ce33f8c6e835b) (w 0x7be2d085970e69 0xd32007c00b001d 0x1e9c4a642278172 0x8d6181840a8463)) (q (w 0x7ba135c0c11271 0x33400642718d06 0x31c28e4273818e 0x9ee2cb857a84f3) (w 0xd2a149c4fb0db9 0xad41a742a38e36 0x7bc4aa42a7958a 0xc56000892285ef))))) (q (q (q (q (w 0xab414f431b84a6 0xd8e38f8b1a8687 0x18621b4c59f15bd 0x25521b6c61d025e) (w 0xab434f43918732 0xe7e2cb8bb28733 0x19a41d0ca5b0c11 0xebe1cb8406874f)) (q (w 0x1b7c36c84f509b1 0xf6e071850a876b 0x1024205812913e5 0x10221f6c2390476) (w 0x74c10d43fb8736 0x41416b8b2c884f 0x514213443d8202 0xb742588b44828b))) (q (q (w 0x1a0c5e844278212 0x289c63b44519836 0x1d3c39b4455801a 0x1dcc3c2446d872e) (w 0x124e156834688df 0x127e205812d080d 0x11a225dc1b10459 0x1c400644ef88f2)) (q (w 0x157612f89128a77 0x107c544883d15a5 0x158e559861e8abf 0x163624180bb0a35) (w 0x17122ecc2a1067d 0x28222f0c5c1183e 0x14ea31acad905d2 0x167c30d4637805a)))) (q (q (q (w 0xeec220464f88d2 0x2f8a33dc32b0cf3 0x1abe30f861d0b32 0x1ac639d8c330e69) (w 0x171235aca8f0a35 0x1cea393c51b1492 0xefc39d47298ae6 0x2a921dfc5730e6a)) (q (w 0xe7439d47458626 0x2bc23b9c573077e 0x2c5c32747778602 0xdac0418c688c9f) (w 0x1f7e25086ae8107 0x2d6a3f4c0c5195d 0x2da436b47f588f6 0x59c11c48058dbe))) (q (q (w 0x209625686a29017 0x1a92417ca9f1205 0x1f7c28c48358902 0x11ec23447df8a3a) (w 0x21362408b5a908b 0x19be56c88930cdd 0x2d1a42ac35d11cd 0x1c9e2408adb0e4e)) (q (w 0x1a8a430c9f10675 0xccc381486f8902 0xbc01886a4911f 0x170c23d864e9147) (w 0x11ec2e2464f8b8e 0x118c5188cb29163 0x244601a86a4918f 0x15f24dcc51f1931)))))) (q (q (q (q (q (w 0x4ac39c457d8b32 0x274e2798518939f 0x275636c84f50dbd 0x275e05180ad11c1) (w 0x275c494809f11d5 0x27ae295870e93af 0x19b24f8c527197d 0x248a1edc52707b6)) (q (w 0x19a24f9c9451446 0x1bdc36c4a098c66 0x283e1ad89528def 0x102a50ac5270a15) (w 0x223e4ea86d9111e 0x285e25484ab0f01 0x28664b580ad124d 0x288e17787bd102d))) (q (q (w 0xd1a41fc83f0a15 0x127c515c34b1612 0x292617a8a378816 0x22e2528c2f5053d) (w 0x129c35148b98186 0x1a0c3524a538962 0x298e341869e94af 0xd1a532c3c1080d)) (q (w 0x1b62536c2d5059e 0xc9c20546fb8df6 0xee45324a7f85ea 0x14a429989828773) (w 0x189c314892094cb 0x2a76070850a951f 0x2a7e3e0889d0d01 0x142a55dc4b90a11)))) (q (q (q (w 0x72c4054add8972 0x7760ee880a95bf 0x3260b480c9047d 0x18242358bcb1101) (w 0x2bbe31389589017 0x2a3c48d8633132d 0x2c2603a8ad6951f 0xed245cc8b90475)) (q (w 0x1cec4aa43b58606 0x2cb639e8bbe9637 0x1982599ca6d053d 0x2a0259ac46308ca) (w 0x4c42044a81951e 0x2552098c1e70c3e 0x4bc39c4a8f8736 0x1e7c4ac4b4587f6))) (q (q (w 0x170c5ba816a96a7 0x2da6158834c96b3 0xaac1134b6b9146 0x15362a4854c8557) (w 0x2dee01680330699 0xa7a5d9c329053d 0x29225dac37906e6 0x18725dfc333065e)) (q (w 0x1b5a5e1c4d503b2 0x11a5e5c6d900f6 0x155a00ac49b002a 0x154a023c55508c6) (w 0x149c335455388ce 0x155e21b81908aab 0x18325e6c07903d5 0x153c2344bd18972))))) (q (q (q (q (w 0x2f8e0ed861a8a9f 0xfe25f3c4ad0d89 0x27744f4833d00c2 0x128c4ec4bf785d2) (w 0x1afc34f4c07895a 0x305e208821e981b 0x312260dc6bb0e39 0xa6417c8c2f8d8a)) (q (w 0x1224004857a85f3 0x312e14d8c2e9867 0x102a62ec2cd1891 0x12ac3624c6f8856) (w 0x173c2e9890698e3 0x243c2e8899e8ba7 0x177c48145d38ba6 0x240e2e9898d1312))) (q (q (w 0x2dfa487c4b91359 0xd1a4c4c5c1094a 0xd324c6c34d00e6 0xa8a63cc2d905a6) (w 0x1a12151cb4d00ee 0xb044504c838686 0x326625380529143 0x32be4a98527128d)) (q (w 0x2552659c2e10db9 0x2b44a34cb58082 0x32fe4ec8954996f 0xe7a1b4c5e906d1) (w 0xafc00a439f8b76 0x5162178144802b 0x362669c2611a4d 0x5ba06bc0d7000e)))) (q (q (q (w 0x2d1206cc16d0012 0x2c3bb416d8736 0x1ed43eb80ae82df 0x22243ab8736815f) (w 0x1f5e0168bf48eef 0x27664ec8683170d 0x23d25a2ca5d0cd1 0x13625c3c9870a52)) (q (w 0x23445694bf589e2 0x1b8c3664cdd911a 0x339603b8a2a99c7 0x33be34f8c350d89) (w 0xc22648ca551921 0xc2636c86d700f6 0x25f2612cc250d6d 0x32678c8ef0a56))) (q (q (w 0x27543814cf7818e 0x134c2464cfd8db2 0x1ccc30f4cff800e 0x12e43684d018d12) (w 0x34161818a369a07 0x34a684c12703d9 0x49c2044d0b80e2 0x34463288aea9a1f)) (q (w 0xf32457c8af01cd 0x7b22cdc59d0b36 0x345e24f840b00f2 0x2542660c0cd1981) (w 0x15cc39a4d059a0a 0x346e2b98b749a33 0x1efa66eccdd0aa9 0x76c30e4d1d82a6)))))))) (q (q (q (q (q (q (q (w 0x348626a8b9a9a3f 0x1ec656987b115b1 0x2b92691c0b9069d 0x34962e185c70946) (w 0x349e34284870d45 0x101c2078071064d 0x33f419786d89a5b 0x34c61ae88e09a5f)) (q (w 0x2cb63058b2d0f11 0x28aa699c3750925 0xee45994d3583ce 0x34de21884089667) (w 0x34e603b807b15ad 0x20ba663ccc70019 0x8ba417c5ab02d2 0xbd424f4d3b8b6a))) (q (q (w 0x34fe0d7891a9a7b 0x263a6a0c22d1436 0x34fa6a1c97d0972 0x12e458e4d3f8382) (w 0x2bce5798b749a8b 0x351e0db81c11225 0x248c47d81551291 0x254456e89469a93)) (q (w 0x92c12788ee9a97 0xcf45068a1a9a9b 0x2936526833c9a9f 0x354619e813b0a15) (w 0x186a6a7c09f1a9d 0x354e2b98b171a4a 0x129625284ad1209 0x128625084a91209)))) (q (q (q (w 0x4a400684d11311 0x346c48287390d2e 0x11a464e85a310f2 0x2c5c6a98ad7094a) (w 0x2792254c5730c36 0x170a4c4c555015a 0xe5c3a94ab39566 0x1bee17e86fa9aab)) (q (w 0x355e11d802d0471 0x34ba6acc35b0899 0x273a389c6d90e26 0x140c38149cf973e) (w 0x1a4416086b69ab7 0x1ade0568a448583 0x35761ac809f14e9 0xe4c3a4882d1185))) (q (q (w 0x238c4ba43a98752 0xb541c3474995a2 0x40416b8386905b 0xf8463242d7820a) (w 0x230e09485c2870f 0x353a471c4710a19 0x10844644ad185d2 0x31961cd8c769193)) (q (w 0x31de1b88377053d 0x353e318862d10b1 0x2d926afc4d50dbd 0x1d1c54f4b658bb6) (w 0xac45c5473f8e7e 0xb2e1658c248e8f 0xcec19e801b0551 0x74c1ca84088037))))) (q (q (q (q (w 0x1c2424c866c953f 0x31e46774b8b8a62 0x11bc3334d618d3e 0x18b429384bc88df) (w 0x34b225ec6270c62 0x2e2c25e4d2d8602 0x29f452e8ad315b2 0x210c423884911a2)) (q (w 0x3225ec6e3089a 0x22410b4b8b83a6 0x35960e984089ac7 0x6e3dc880d0035) (w 0x2a1a6b3c5791581 0x13ac3794d698176 0x35ae182834a8de7 0x2cc53c4d6d9572))) (q (q (w 0x35be313866a94f3 0x11d26b8c0c70695 0x1a7a23ac7bf10be 0x2a8a42fc71718ba) (w 0x134460f4aa3839a 0x35ce2678b7698bb 0x2a5c46b87711689 0x1da46164a978f12)) (q (w 0x1eba54bca970ed6 0xab460641bd837a 0x27aa616c683181b 0x22242bd49eb86d6) (w 0x1b243064d758e76 0x7dc596460d8f16 0x222c2aa4b2d91a2 0x35be2998d6e9aef)))) (q (q (q (w 0x43400c8495109d 0x1e2427480590b26 0x8b411586690cd6 0x297446781fd03f6) (w 0x20ec4f487f30ffa 0x107c0d7863307ee 0x7043138c3c80b3 0x6f60dc81bc89d3)) (q (w 0x29605480a50f79 0x2cb23f9ca0d0679 0x1f7a427c6270382 0x283636f8ab900ee) (w 0x213e0e087c3109d 0x1b3a6bcc4b9171d 0xba43718bf7097a 0xd6c226884111b6))) (q (q (w 0x152c2a744bd8832 0x153e17483f48a97 0xfe41fa8119192d 0x2fde3b7870a8233) (w 0x286a0dec01f0379 0xab40674d7b815a 0x225c208885a9afb 0x30fa42dc66d0816)) (q (w 0x289c4aa4c3f8602 0x3606066834c9aff 0x2da26c1c35911c9 0x28ac49c4b69819a) (w 0x19a42d989e29b0b 0x16c45e44d8796a2 0x2b125e4cd870b5a 0x189c3c44d87818e)))))) (q (q (q (q (q (w 0x362e04f8a4e9b13 0x348a6c6ca7f1271 0x12e44a84d238606 0x3646066834e9b1f) (w 0x23ca6c5c3591b15 0x299653288eb0a4e 0x25526c9c6bf0d45 0x2a409a4d95872e)) (q (w 0xbd41b8834a9b2f 0x366e65b89229b33 0x8ba3a0c74111f5 0x5560aa8d9d815a) (w 0x1f926cfcc870dad 0x2aaa6d0c15b0f66 0x1fea6d1c3590146 0x1b4c26d4da5975e))) (q (q (w 0xd6c5c044db80f6 0x369e26a86dc9703 0x36a65c088930aa9 0x2d8e2aa889316c5) (w 0x15526d5c35b1431 0x23b26d6c527199e 0x29da6d7c8f50c4e 0x10944d84db18b4e)) (q (w 0x1c40f64db3923e 0x15545308a0a9b6b 0x36de3ff84ba94c3 0x1ee25e4c1c11791) (w 0x2f6a164c7af0592 0x2f6e3c2878909ce 0x7b26dcc51f0201 0x3fa6ddc0070012)))) (q (q (q (w 0x108c0994dbd8096 0x2d1441041338756 0x36fe0e08942968b 0x12fa6e0c08d0431) (w 0x22408044bf80ca 0xb3e167869e9b87 0x46c3da87ef038d 0x71e2aa89528237)) (q (w 0x260a3dac3970811 0x8623f7c9810dc6 0x98448a4dc59366 0x37260a481a89b8f) (w 0x372e49a875b125d 0x37362fb81490345 0x373e23486f91b3d 0x2e326e8c2491231))) (q (q (w 0x18a459b4b8d85d2 0x375652a87849ba7 0x22126ebc05d12a9 0x374c1248db79b6e) (w 0x12e40d88bc09ba7 0xb64166869e9783 0x92412988de9bb3 0x37761598cee9bb7)) (q (w 0x26a2698cd311265 0x2eaa6efc96505d2 0x15744704db79b6e 0x2b4492455d9bb6) (w 0x21544b24ddb92ba 0x378615082de90ab 0x13b617086e109d9 0x25d26f1c2451239))))) (q (q (q (q (w 0x23fa486c90d04ce 0x23e26f2c255049e 0x23da6f3c25504ce 0x244a6f4c24f0492) (w 0x37a66f488f904b6 0x5d26f5c5df12cd 0x23f20bac7ff0fba 0x99447c4deb9bd6)) (q (w 0x93c46e4ded84a6 0x1e2a6f6cded11c2 0x52a6f7c9870fde 0x37c610b821d0b4a) (w 0x171a6f9c1ef1725 0x332c2e24df58d36 0x37e627c86589bef 0x27c47681c111cd))) (q (q (w 0x180a6fdc22f0456 0x2b41ed4dfd88ce 0x37de2408df687b7 0x146a644c4d31911) (w 0x31742c84dff98e2 0x27dc6388ba1189e 0x33bc2408c851996 0x10b4141845c989f)) (q (w 0x380654186dc98bb 0x2a7644585291539 0x1b7a701c4810b89 0x12e41ed4e05860e) (w 0x376c0e0897a9c0f 0x3826117822b015a 0x2f52705c48113f9 0x16f457c4e0d88f6)))) (q (q (q (w 0x14cc56c4e0f806a 0x33461ae8cd09c23 0x1172519ca330679 0x247a709c42d04fe) (w 0x264a70ac8df0a66 0x1d6c4d54e1795a6 0xcd619a8d5a9357 0x20ba3a4c3390e91)) (q (w 0x10bc54f482f82c6 0x2a8e1368aa2953f 0x273a687c1291a1d 0x9446c549cf8012) (w 0x35761288d5c9ab7 0x162122c2451781 0x92c0ba40598492 0x2f06341873482eb))) (q (q (w 0x18da13ac2751495 0x31c1514637824e 0x292e1308b728547 0x154a5b9c5290a15) (w 0x1b8c4cd455388ca 0x377c1ae88f09b17 0x2a8c0064ddf85d2 0x64621681909c33)) (q (w 0x24b270dc2431681 0x15762ae88ef1bc6 0x2f5248ec2431239 0x29645f84bd588d6) (w 0x387617083f89bc7 0x20d46fb82d3189d 0x15cc30c4c4f990a 0x309e61384689bef))))))) (q (q (q (q (q (q (w 0x2e4a5f5c5c917d5 0xc1544e1f90f2 0xaec3fb8a2d101e 0xfe41a08319074a) (w 0x7e41748a21171a 0x7043fc87fb106e 0x155452d8bd08007 0x35ea0dbc1b70c52)) (q (w 0x230215dc0ad0006 0x2c221d2c4d31c02 0x203e69c834b1456 0x249a515c0b31ad5) (w 0xd02584cde51bce 0x23f25c6c33b1b56 0x2d5a6b5c95b04ce 0x30a46c44b57817a))) (q (q (w 0x2f3c1b64dab8c4e 0x149c55d4de5899e 0x358e13e8d629c03 0x216a710c1cf07d9) (w 0x216e062807314ca 0x102417084111555 0x75c4894e23881e 0x21842264e2583c2)) (q (w 0x389e4e88a0a90c3 0x230265eccbd0e1d 0x1dbc71348c1816a 0xd6c3368cbd112e) (w 0x1c3c3e28a0a9c4f 0x38a61ad876d0ee2 0x38ae0a1827d033d 0x357a6e8cdd1124d)))) (q (q (q (w 0x9f410b4d5f860a 0x98412a89129c5b 0x9544944dd19ba2 0x192430d4e2f92d6) (w 0x25c412a892e9c63 0x68c554819e925f 0x2aa6026810092e3 0x2a5a10fc3bd043d)) (q (w 0x35b2719c6270832 0x14526b6c3050e26 0x4bc39d4e359562 0x99c46e4e37825a) (w 0x21e432c4e3984d2 0x20dc20c884e9c77 0xd3c16a8a509c7b 0xc042074e3f869a))) (q (q (w 0x390e03a851a9c83 0x24e2722c4cb0c31 0x16e430c4e478696 0x132c0f4861c8b73) (w 0x282c1ad82869c93 0x2b062ba8ac0850f 0x2e82722ce451649 0x2acc30d4e4b8ad6)) (q (w 0x39362628aea9567 0x302a5e2c14f1789 0x13cc45d4c0b8dc6 0x32ec5e74e4f8b22) (w 0x2372728c8791726 0x5a45ee4e5384ba 0x96413188de97bb 0x32ae0b38caa91bf))))) (q (q (q (q (w 0x1ec2729ce5311ed 0xcb40494e5586d6 0x2b4a72bc101020e 0x2b4c4a94e59884a) (w 0x2f7e2678bde9cb7 0x241272ec7ab1289 0x27ac4a94e5f908a 0x25a24f5c94711ca)) (q (w 0x245c4b189651cb2 0x245472c89529cc3 0x210c468895912a2 0x399640d83ec9cc7) (w 0x250a733c301054d 0x52a734c8e50106 0x78457b4e6b824a 0x39b619a86dc83c3))) (q (q (w 0x25644a988d31285 0x69c1e1814c91a7 0x13ec36b4e6f8342 0x394e46f8e529ce3) (w 0x254448a855f12a5 0x2f444cb455f92b2 0x135a739c9ad130e 0x385c4c844d789e6)) (q (w 0x7dc739860b1c2f 0xb0c4034e7391a2 0x31a4021831110ee 0x112c3c485850ace) (w 0xc401685c48acf 0xfdc08e8566900f 0x239243bc3f91ce6 0x182a73ac9470142)))) (q (q (q (w 0x1d6c4bf4e778382 0x21fc73b497f930a 0x154c6fc4985965e 0x37e6120866a8aa7) (w 0x26844bc82690cd5 0x241c6a6892c9cf3 0x38bc4be4d4d9bda 0x39ee5a7894c9c5f)) (q (w 0x39f64cd825512e5 0x248a73fc25512d9 0x9a44754e7b9cf6 0x3952740c97d12d6) (w 0x266c477841919e2 0x25b272ac96f133a 0x28b2134c8ed04d2 0xb0c1b083a3022a))) (q (q (w 0x31a42258b2f07ee 0x23644e887ff0f92 0x25ac0e084191bde 0x23b6494898312f6) (w 0x10645c78a5515a5 0x263c4cd8d43125a 0x24aa6a1c96f133a 0x39f44984e7f9cfe)) (q (w 0x3a0e52c8bd09cfb 0x396e52c88cf1cb5 0x90c4934e8597a2 0x23da121c91911fe) (w 0x99c4a24919849a 0x99c4854e8791f6 0x149c3374e8992e6 0x314a337cc7512ea)))))) (q (q (q (q (q (w 0x1e2c16185850dd6 0x10640218c671b12 0x2b4c37183f28b0b 0x1824337858512ea) (w 0x225c4e88bd10972 0x234444588db14b2 0x385a2c2c669111a 0x235a337c96d0832)) (q (w 0x19bc2938bff97fe 0x38bc4764c759326 0x38cc49348ed930e 0x296425c8585171e) (w 0x159a70bc6691116 0x39dc20c83f9022e 0x24c44b981c1165e 0x1f2452c88d11c2e))) (q (q (w 0x222c44689d10ffe 0x2b4a2b3c669112e 0x954499852717fe 0x296c3334bff8832) (w 0x25d44938527171e 0x159c73e84b917fe 0x35422b3c66518ea 0x35e44994bff8146)) (q (w 0xfcc5e84d519326 0xfce46d8a590972 0x1a0c27f88790cc1 0x1f0c5964e179872) (w 0x118c23286588f87 0x1b445dc8608965b 0x27a425c82e90a9e 0x352174c8db14b2)))) (q (q (q (w 0x2a7433540d5900e 0x3012368c5290146 0x23fc4358c0103ee 0x21ae051826516e6) (w 0x38e4483826311dd 0x8f40e680d4953b 0x90454e81630472 0x2e1c73c88f481ab)) (q (w 0x21fc5e84b879342 0x1a0c27f8e3a9773 0x27a43e14c059872 0x25323e1c8411086) (w 0x212c5d34e3384aa 0x2a5c4ab484b8a52 0x248a71cc419129a 0x188471c8e339c66))) (q (q (w 0x39da71cc7a1128a 0x38e266bc1c119ae 0x387a71cc7a70002 0x1ea471c4e1f8cfe) (w 0x10646f74e3992b2 0x19444224e3b92d6 0x156c48a85c10c9a 0x12e43718bc71196)) (q (w 0x25144a9841912a2 0x26fc71c89470c42 0x11ac55d4e799296 0x233c2e080e11cfb) (w 0x149c5e38ad30ab6 0x25344a989511d17 0x3a3e20c86211d1b 0x248c4a88e5b1af1))))) (q (q (q (q (w 0x251474789469af3 0x29f43b68be89cb7 0x26544c88c7511aa 0x263c4bd89930cde) (w 0x38e43108e791cb6 0x11bc612466f8f56 0x1c2456c8499058e 0x222c45a88cf0cce)) (q (w 0x149c34586e307e6 0x254c4a8841b083a 0x251c746894d137e 0x252c71c86210cde) (w 0x156c25a87ca8cdf 0x264620c89448f97 0x19bc4cace17137d 0x114437087ca9c2f))) (q (q (w 0x26fc3108c39184e 0x19bc70b864d0ca2 0x15523e5c9911c72 0x30144df4e17911a) (w 0x1eac33787cb1cb7 0x19be4a5866f1cb6 0x19ba3e5cbd112a1 0x12646124e798f46)) (q (w 0x22343e48876984b 0x15543f08555112e 0x19ac292887490ef 0x212452c8a5d0c12) (w 0xb0c6294e8d9082 0x3a346338c690086 0x1bac25c85850b16 0x1ba63c587890dd2)))) (q (q (q (w 0x19ac375c58317f5 0x235c52c8a5d0c12 0x12e42c286e9119e 0x2fa41638c248dd3) (w 0x222c45a8ad90cce 0x25bc37183f30a4e 0x10744b5897512e6 0xfda163c4190836)) (q (w 0x2cbc37487c9022a 0x38f412a88850ff2 0x1c7c4998d510382 0x106e2d58e8b12ea) (w 0x70412a87c310ed 0x1c7c4d489731262 0x2fa423581b2883b 0x236c53e8abb0d96))) (q (q (w 0x149c46788d501c2 0x6ce25c8ad30dc6 0x23b420dc41b0839 0x301416380011a86) (w 0x18842d5868b1cf2 0x19bc3b28e390e3e 0x1b8c6ea8bd0858f 0x68c1088104883b)) (q (w 0x23ac28f890104fa 0xd4404a814f02ee 0x19a46b7866b079e 0x319c6348a1d165e) (w 0x38f43e187f9111a 0x24a471784190382 0x18844be898312d6 0x16ac20d8d428dd3))))))))) (q (q (q (q (q (q (q (q (w 0x335c491441b8eca 0x13fc27986dd05c2 0x2dfc2ad85990cb2 0xb1c33786210836) (w 0x197400086e9165a 0x2f42163ce391cf2 0xb1a20dcad314aa 0x20dc42742c79322)) (q (w 0xb1a3e1c7f90dd3 0x25644a5866f0f4a 0x9545c18b8e858f 0x213e12389188cdf) (w 0x350a43bc673058d 0x2a5c4a645678ace 0xeb44a648eb8832 0x23ae4a288eb11db))) (q (q (w 0x24d471e825516cd 0x44758977133e 0xb1c43b86210b92 0x99c61448eb9296) (w 0x25f44b589011c76 0x24666c5899c9203 0x22ca49acc75131d 0x266c20d826d017a)) (q (w 0x159a05ec99d1caa 0x17cc3d089010002 0x18842d58c0511d6 0x21dc16385c90e3e) (w 0x38bc71e8b669167 0x1e8448049779252 0x18243e9854e9203 0x1cd439b855b071e)))) (q (q (q (w 0xba446787890e7a 0x25bc4cd84190972 0x106405e893885d3 0x254205ec96f05d2) (w 0x188474387650b0a 0x2f42f985c90e3e 0x1a14480865d0f42 0x21dc47585f31166)) (q (w 0x2f631082c70b92 0x240405e87a11269 0x17cc43b85c90c42 0x25aa05ec2c711d6) (w 0xba64be897b12ee 0x2f417487a10acd 0x172438f86210b56 0x2f616388eb10ee))) (q (q (w 0xb0c18e8cb30231 0x1f244688c670f16 0x2bec44b888d13a2 0x188474384190cd2) (w 0x25344a285f30b92 0x13cc47580bd0e3e 0x167c43b865909fe 0x156c3eb40bd858e)) (q (w 0x254a174c60b001a 0x222c33385270f52 0x252c4a382e914b2 0x8e40d581cd0396) (w 0x9d613f827502c6 0x2e12174c7a90179 0x35e4371852707e6 0x251c174895312a2))))) (q (q (q (q (w 0x2cb42cf860304ea 0x21dc32e80bd129a 0x252c31082c70b92 0xb1e3e8889e84eb) (w 0x9d605e87a504e9 0x3014174c7a5137d 0x2f605e827510ee 0x256213ac4b91655)) (q (w 0x261449440bd817a 0x26ac4d1431d92f6 0x153e3ce80bc87e7 0x159e4a68dc71289) (w 0x2f22c2ce891335 0x6dc4a647d18f36 0x251c4a9891512a2 0x153c2b3894b036f))) (q (q (w 0x303c44547d38fa2 0x253425c88778aaa 0x1712459c95312a2 0x199c49d846b0332) (w 0x303c440888b002e 0x253429384b90c12 0x156c310895312a2 0x251c32b8655184e)) (q (w 0x1f4c3e8854f1296 0x2532475c9bf017a 0x252c0db89019ba2 0x6de475854f0fa2) (w 0x188418e8e0d1805 0x1954613855b1166 0xc7631080bd0cae 0x1d6c4cc893b1349)))) (q (q (q (w 0x171400b846b135e 0x35145e8814f1102 0x372c1f981c10972 0xc76310831d12fe) (w 0xc721f9cb4f1245 0x6dc475854f1cf6 0xd320dbc94b0fa2 0x57c0d0431d86fa)) (q (w 0x1fd4234454f8286 0x26fc3c88c388cab 0x25320dbc1b7017a 0x307432d47f58ca6) (w 0x23ae61c868309fe 0x26fa494c4631925 0xf4c3dc493591d6 0x25de52c8d7687a7))) (q (q (w 0x6da4bdcb091299 0x248a0dbc0bd0f32 0x264648a897f8492 0x266623d8c131869) (w 0x1e7c0db499f8d06 0x17a432541b7817a 0x192c49a87d28c97 0x1fd4325c1b7017a)) (q (w 0x70c3d947d3817a 0x2f4400e885d038a 0x38452c893b17fa 0x149c43e86671116) (w 0x251c4a9868b0972 0x180c24789bf12a2 0x167c2e486210b56 0x194c3e881b7110e)))))) (q (q (q (q (q (w 0x1f4c05e864b0cae 0x180c60389be8387 0x6dc0e188870b3e 0x2f432586570ca6) (w 0x1d0422741b79296 0x2f43cf81b68387 0x6dc3cc80bc836f 0x6de0d88914817b)) (q (w 0x23e20e2c17b1289 0x90c427891504b2 0x192e3d3865c8487 0x236c5c9867f04e9) (w 0x39845e388cf0ab6 0x245c4ad8965084a 0x195e4ae896312d2 0x25143a08e630895))) (q (q (w 0x23720e2c1c50fa3 0x96412e800d03c2 0x389457b88de83c3 0x88c0f088f7001a) (w 0x8f405b8e5283c3 0x25140ee81e102d2 0x1f442088e6483c3 0x18840e24259902a)) (q (w 0x71632e864b0cc2 0x19d40e281e10485 0x2f432586570cba 0x201c40d41c58c42) (w 0x9dc0b18be10472 0x3a144a842438bda 0x248c0db894712b2 0x18844a2817b036f)))) (q (q (q (w 0x198432e82430cba 0x192c05e8657038a 0x91c491417b8c42 0x39620e2c945122a) (w 0x256c4b282751532 0x25744b18969122e 0x25140bc81b684bb 0x6de33a865c82f3)) (q (w 0x5e212cc25916b1 0x7820bcc2590486 0x6dc0bc81c51802 0x1ce433f812904ba) (w 0x21e42f18d2516fe 0x5ec23385990b46 0x2cd405e86210c96 0x2f44a141798cba))) (q (q (w 0x252c4ca817882f7 0x2ffa0bcc65d0f56 0x25d447484b90a56 0x35620dbc74912e6) (w 0x1e8c0bc41e18fda 0x30c03e41798cba 0x90e25c86d08187 0x258c49c88e712c2)) (q (w 0x1e84301425992ba 0x294212ecb2d0b3e 0x14a45cb4277872e 0x195e4618b588c97) (w 0x19766218c3b144d 0xa444a18c3f0812 0x1b465bd8c3a8cc3 0x250c3e8cc3f19a9))))) (q (q (q (q (w 0x2f4330837d0da2 0x5e43d381ff041a 0x29a414f46618002 0x1f4417a8397090e) (w 0x30ea3e9c40b0812 0x54c09a47ed82ca 0x113c704822d027a 0x19a444b89d10ffe)) (q (w 0x2a5c6f583d90842 0x376c4b088fd12ce 0x248a09ec95b124a 0x1ff40a783d9845e) (w 0xcf439988210b86 0x1fd649c835110be 0xbec5948c1b053d 0xb841cb87f50cba))) (q (q (w 0x275c12c840b0812 0x2f431085530522 0x1e9c0ff820d0482 0x154e000893902f2) (w 0x233c22780430089 0x221452c880913a2 0x12e445486090d02 0x251c2ad874112a2)) (q (w 0x10241708657128a 0x154c13e813d0816 0x1a2c05e871f0c42 0x1e840ff820d0482) (w 0x449c81790f4e 0x250a09ec94b0cc2 0x7fc10680bd0fa6 0x19a44a6455382f2)))) (q (q (q (w 0xcf232ec82114ba 0x197420582e11b06 0x17243108259128a 0x24e44eb894b1272) (w 0x4f412e827d0aa6 0x7fc1068241017a 0x256400081790f4e 0x18404e811a827b)) (q (w 0x2964285860917a2 0x14a4335888b01c2 0x291c006409d8972 0x73c0ee88b88237) (w 0x24c404e88e084b3 0x23946c7864a813b 0x154e4a68947013a 0x9de20582770811))) (q (q (w 0x9640f886210aa5 0x5e43d3813d02f6 0xac4113465d817a 0x342bb8738844f) (w 0xab4249898d07fe 0x10cc2178795053e 0x89c3d08a410fa2 0x5ec32e866186fa)) (q (w 0x19844f9465d82f2 0x4f40bd82590cba 0x9664a581790f4e 0x212c1168bb911e1) (w 0x25cc12188e88cbb 0x42a9424392d6 0x2f431087a703e2 0x2ee4116455382f2))))))) (q (q (q (q (q (q (w 0x1f4e5138aa08cc3 0x1fd60e78d571546 0x2026044808b0615 0x4140848025144d) (w 0x169432c84f9001e 0xe5c1c08809042e 0x2a5c20884090816 0x2b44a886610356)) (q (w 0x19a2007c6211272 0x222c304850b0dd6 0x1fec4e181f7002e 0x156c40546eb8ff2) (w 0x255a405c5c30b8a 0x25344a38923001e 0x1e9c09e85530fea 0x25140bc825902f6))) (q (q (w 0x3e4a587a112b2 0x1fd411c81631539 0x38bc3fa8e808aa7 0x12e412e886a9037) (w 0x8e44b988e902c6 0x18840e787f50aa6 0x96400787a71036 0x8c41f98179027a)) (q (w 0x3c05e89431272 0x1fd4134423184b2 0x8c44af898f1cfe 0x4f412c800f0f4e) (w 0x1e844df8179017a 0x4f60e78a92801f 0x8c6216826f1c41 0x1cfa007c7a9001d)))) (q (q (q (w 0x233c13a878515fe 0x220452c8a7d1586 0x12e45e386090846 0x344461342598dc6) (w 0x2fa212ec64d0ca2 0x297445a88cf08de 0x149c37188ab11b6 0x9a470f827484d3)) (q (w 0x9642ad825d12c2 0x25a44ad896512ce 0x1a2c310895d12c6 0x73c40a811a84b3) (w 0x220456182748237 0x12e4304895307e7 0x19fc4a3895912a2 0x30fa237c55b0c42))) (q (q (w 0x30d42f082ad019e 0x11bc339813708f6 0x19443268673184e 0x976237825c8aa7) (w 0x154c6888999026d 0x2e2c3e8425d84ba 0x22a44a8446f987e 0x101c39fc2e10aa7)) (q (w 0x1eb23e8c55b0e66 0x5e4007825904ba 0x149c4d44259817a 0x15542238ad884bb) (w 0x22ac46d8a5d116a 0x3a0c45a44478a4e 0x32541778ad900c6 0x1b3c340889d1032))))) (q (q (q (q (w 0x108c21084471656 0x12e40d986e30a4e 0x25a44ad896512c2 0xce4345895d12c6) (w 0x46c106846e8feb 0x2b4a08dccab102a 0x266c4ce82751532 0x1bac117481b9342)) (q (w 0xd3400680950216 0x192c479837714f2 0x1c7c2d588771266 0x1cf471f87808dd7) (w 0x23441178d89012a 0x155444b888d0ffe 0x12e44d689311352 0x12c0d446eb8dd6))) (q (q (w 0x27cc584884f87ce 0x83414f881b0dd6 0x1a5c20882130866 0x17040a7846f0d36) (w 0x188463e85c316ea 0x46e08d867f0f46 0xbd43bf86bf1599 0x101c2438a25040a)) (q (w 0x1cb4399846f0812 0x1afc693800c840b 0x103c14f83011672 0x814105842f0866) (w 0x251a102c5770e66 0x1e8c3fa82050236 0x289208dc6210e3e 0x73c06146eb890e)))) (q (q (q (w 0x25453280ca8187 0x5ac584807d06ee 0x82c14f881b0926 0x104421983ff0186) (w 0x251c375846f001a 0x1df428087390736 0x46c2f98c610ef2 0x1fd41028c7d0cfe)) (q (w 0x30e310871f0f46 0x261c4c087ef0d99 0x253432e809c8237 0x19761568d92840b) (w 0x1dfe24382b10d49 0x10cc3f7cc0d053d 0x30c236877f08de 0x2f438f86210fea))) (q (q (w 0x9643d1800f09ae 0x111c3d840c382f2 0x24e413a835b0a4e 0x25a44ad896512c2) (w 0x289a223c95d12c6 0x1fd6203840b03ae 0x28c4798a6111dd 0x113c42089dd067a)) (q (w 0x2a8c1208749036e 0xf3c1f38b591be2 0x200c036872f0f02 0xa7c687830b03ae) (w 0xb8449c85c318fa 0x289c6b2800c8617 0x2dd43fa830b05f6 0x111c2e08697128e)))))) (q (q (q (q (q (w 0x5e43d180c30cfe 0x96431080bd001e 0x236c68189508617 0x9044a686691116) (w 0x75c2058df105c2 0x1fd62e4867f001a 0x1fd63fa81d307f5 0x143c28684b904b9)) (q (w 0x97409d833c84bb 0x18843fa894690bb 0x14042f98c7d0f46 0x275c10247f598c2) (w 0x6ac0ff810113e6 0x24ca102c1f10c42 0x217e49b893104ea 0x222c3ff88db1b3a))) (q (q (w 0x9044a68669112e 0x24e44a382051be2 0x171c0a78169004e 0x1fd400484870fae) (w 0x17cc63089b30a02 0x111c63e830b0b92 0x9643d180c30cfe 0x188405e800f02f2)) (q (w 0xb842a98946840b 0xc2e33f8a41081a 0x1ffc116809d1259 0x40444289f313ae) (w 0x18840d581ff0c16 0x9c4a3840903e2 0x24e440a8c3b100e 0x266c2c286688aa7)))) (q (q (q (w 0x205648c89a08feb 0x1b2c40a8b090cd1 0x2b0c44587f50972 0x73c305888114b2) (w 0x1cfc20647f58356 0x17242f989470fea 0x13e4280830b0aa6 0x156c2cc87330cb2)) (q (w 0x30c33f8447040a 0x3c0bc82590f46 0x20ba102c621017a 0x38bc13382391546) (w 0x1ec44e88a651ab2 0x24f46f7835b11b2 0x261c4b589811306 0x3a2c4ba426792fa))) (q (q (w 0x222c2248b8712e6 0x97443880e113a2 0x17043c0846b079e 0x103c3a487330e5e) (w 0x3404a8bbb1546 0x19fc40d8cab0476 0x2c550430b9272 0x2aaa2a9cb590cae)) (q (w 0xb5c4b9874913ae 0x13e417080731152 0x1ccc0068659081e 0x154c2ad85770b32) (w 0x2c2449c80bd088e 0x1cfe310867f1036 0x27cc4eb8e230485 0x6a4397804b0e92))))) (q (q (q (q (w 0xc2c39f83e70f02 0x99c40d86bf1272 0x188433f80bd088e 0x222c0708d4a84cf) (w 0x2545518a650cce 0xc2e0ee823b001a 0x1cf46818c2b1359 0x236c207873905c2)) (q (w 0x972333c6691116 0x1f42e3809508d6 0xe6c51383ff02d6 0x222c07084110cce) (w 0x35644d4425d8cd2 0x156c1d384b912e6 0x19a444b89d104ba 0x104433f830b1612))) (q (q (w 0x25e46ac89b084bb 0x251c12e881a8617 0x135c13385c90be6 0x84c10a820b0822) (w 0x10bc14f8939041a 0x19fc22382050866 0x2f400781790f46 0x97606182590c42)) (q (w 0x97424382af0d45 0x10bc219829f0d7e 0x188433f8447040a 0x9643d1800f017a) (w 0x303a102c0c302f2 0x36a445a8d6b0be6 0xd6c29386e315b2 0x25944b089390972)))) (q (q (q (w 0x25744b1896912b6 0x7860f08ad284bb 0x23bc25c8cf117fd 0x3782133c99b133a) (w 0x208c227833b079e 0x29946fc889713a2 0x6dc14f86bf04ce 0x14451382e105f6)) (q (w 0x102c12083890e92 0x4f41f6826d0812 0xb5a028c939039e 0x1cc17d826704fa) (w 0x102c006816b05c2 0x26741ad8a4107f6 0x2b4405896f1272 0x24e44cd892d0972))) (q (q (w 0x1cc416787808713 0x272167c6bf16b2 0x53c3a489f30d6e 0xb3416885c31626) (w 0x1e0434f87310542 0xa7c35f82cf07ce 0x102c513807305f6 0x188452083fb0812)) (q (w 0x27623687a303e2 0xe221f3c35b1b59 0x140427c8051013a 0x1e8c12e894708da) (w 0x1a9204ec9390c42 0x27400384870bc2 0x267406a81e0813b 0x3564d0899b12de)))))))) (q (q (q (q (q (q (q (w 0x90e3358a5f0485 0x24342c28e8b12f1 0x3545328243153a 0x103c5138aa30e92) (w 0x24e409e823b1776 0x27cc427855281ab 0xa7c5e381e10ab6 0x26844cd896f133a)) (q (w 0x3a2c47a413d9272 0x368c16b88f311e2 0x35a121c2e100e6 0x103c03e82cf109e) (w 0x27cc12142cf8016 0xb8403982d7036e 0x4f43e9829f059e 0x104406a893908da))) (q (q (w 0x1afc35040d58866 0x1c243829f0bc2 0x84c219820d01aa 0x13e44a3809d0416) (w 0x1e8c12e846d0a02 0x29043e9409d8c42 0xeac190801a81ab 0xd6c5308da91ab2)) (q (w 0x1a8473e8972827b 0x149c5c682a1027a 0x274441180e112a6 0x253433488971116) (w 0x90414f82b90d7e 0x102c6f882e105f6 0x1a2c06a8a410016 0x172449c894708da)))) (q (q (q (w 0x11b44a380510be6 0x19a452d87ca80a3 0x6ac0e7894d1612 0xcf209ec5c9128e) (w 0xb8404a8267168a 0x5a42058749047e 0x352a0dbc24104da 0x254c2938923015a)) (q (w 0x2534334888b01c2 0x4f46f88241036e 0x1440048939128e 0x11b428087a30c42) (w 0x2e1a028c5f30b92 0x20844688a5d0f12 0x1a84150833f103a 0x1cd43a486bf0e7a))) (q (q (w 0x16f41cf8aa3053e 0x8ec11c87d3012a 0x25ca09ec93908da 0xc2c4a98d5915a6) (w 0x225c44689d111a2 0x4f44a68b090cd2 0x4f62f985c91272 0xa7c35f82af0d41)) (q (w 0x10cc106813d090e 0x27402884110416 0x21e432c825d08da 0x1e8c59680c3040a) (w 0x5e405e862104b2 0x1464a5800f09ae 0x2064006805705dd 0x2e4c3bf889d0aee))))) (q (q (q (q (w 0x19fc340831310f2 0x6cc1348b2b0d9e 0x259c4b084b90dc6 0x25744b1896912ca) (w 0xce4345871f0c42 0x102439987d680af 0x31e416d845d03fe 0x1dfc35186c506ea)) (q (w 0x10b423784870562 0x217202bc7ab00ae 0x384c1a8838313ae 0x154c2e083e308d6) (w 0x24e4216840b05c2 0x275c235885c813b 0x6241a883830b8e 0x9fc1f182171c26))) (q (q (w 0x253404e859f0c06 0xb842048733128e 0x27649c842d0816 0x384a061c2411165) (w 0xfec6f883e31bb2 0xe5c06a840b00da 0x4f62168a410812 0x4f413f86030185)) (q (w 0x188404e8879128e 0x290406a840b00da 0xbec14f842d0462 0x10241cb80d50816) (w 0x15c4a1842d1482 0x2f400787ab165a 0x37b202bc17900a2 0x59401388b30202)))) (q (q (q (w 0x2bcc61d880709f2 0x276310894d165a 0x180c0b287d10b8d 0x7fc104809d0b3e) (w 0x18844a38487165a 0x594301409d8cfe 0x30e5ba85c70b3e 0x121c216809d13ed)) (q (w 0x1ccc4fb409d965a 0x250c216809d0812 0x2cb424380c3017a 0x5e43d589430462) (w 0x15c05e800f00a2 0x94c32540579296 0x1443d28056813b 0x33aa02bc9bf00a3))) (q (q (w 0x73c06440bd839e 0x326513840e8187 0x24ba06ac7a300ad 0x2aec384866b0d1e) (w 0x149c53e80171116 0x254c4408a590dc6 0x223209ec4b90c12 0x172433489531816)) (q (w 0x156c39a8b7f0e7a 0x39ec4ac8951027a 0x251c342894d0002 0x14406a8b2d0c42) (w 0x252c02b87a5001e 0x30c52380c8801f 0x1ccc1da4051839e 0x11bc61f840716ea)))))) (q (q (q (q (q (w 0x13c0d440578606 0xa7c59987330cae 0x84c219888f081e 0x14402b820b085e) (w 0x1e9c57584690cea 0xc0c0bc864d0ca2 0x13cc042404f801e 0x9542aa405189fe)) (q (w 0x16642cf8b7e80af 0x301402886590187 0x5ec007804f165a 0x3944688899e809f) (w 0x13c3d389bf0d06 0x3c72d8179001e 0x253402b8922809f 0x13a02bc94712a6))) (q (q (w 0x83468740c98f46 0x2f411d823f001a 0x216c4a640d5839e 0x5a40068aa3153a) (w 0x32e410682390476 0x4f60e785c90816 0x6ce12085551299 0x6cc11c81dd18a1)) (q (w 0x25419e882114ba 0x4f4170830701aa 0x73c49c862106b6 0x293206ac953128a) (w 0x6ac519413d815a 0x248c05682551c46 0x251c4a9835b129a 0x3440380bd128a)))) (q (q (q (w 0x24e45bf85770e66 0x155205ec30705c2 0xd6c6f38923027a 0x3544a98945129a) (w 0x188405e85f3128e 0x1b5c36e82e11272 0x5e40bd80510f42 0x196427984ff009e)) (q (w 0x2cb40078c050186 0x3e02787a50192 0x2cdc18a404f8f3a 0x254c2aa888b14b2) (w 0x25444a282610f36 0x252c4a38915129a 0x2f6027800f0c42 0x326007879d11d5))) (q (q (w 0x253c4a986a907cd 0x18844a38957129a 0x14449c879b0ace 0x13c49480c30cb6) (w 0x5ec05e800f0192 0x3884719404f928a 0x4041c640bd8482 0xd3c19281ff0412)) (q (w 0x12c440386d104ee 0x1bac59084ad0d82 0x389a061c46f0562 0x30c60789390b92) (w 0x12e460185271116 0x2544000895300ae 0x252c4a38957129a 0x5ec21b86211872))))) (q (q (q (q (w 0x1e443cd804f0ca6 0x10dc05e89bf001e 0x3c027865302f6 0x1e64007879f128a) (w 0x20fc304400f801e 0x1d644ab404f8972 0x2eda05ec95500af 0x28411740c39936)) (q (w 0xc0c68b86de8193 0x4f604f822e81ab 0x1e220bcc4c30b21 0x1ffc064417b884a) (w 0x6de5ea850c8367 0x21620eec0890431 0x319a0ffc5d70bba 0x1432102ca1b138a))) (q (q (w 0x2d428d413b8276 0x160c2d688748413 0x19ac275870c841b 0x8c6296888b116a) (w 0x154211dc0ad0a19 0x299c50a424389e2 0x9760d7822c84b3 0x2cf2133c7f3045d)) (q (w 0xb22134cd9d0a4e 0xaf43a240138026 0xcf40898063003e 0x208c117822d067e) (w 0x1efa164c3ab0ffe 0xcf4089801f00c6 0x27746ce822d067e 0x8e2167c0ad1386)))) (q (q (q (w 0x389a0e7c1cf04da 0xb2422642d79c52 0x8aa164c9d1089e 0x43e0a8817f021e) (w 0x6a2177c7e308b9 0x42217dc2191366 0x882185c1a11366 0x2d46e1432581f2)) (q (w 0xcd4199822086eb 0x2c67243838e06 0x8640ca81088713 0x2240e68218873f) (w 0xfb62938b9887cf 0x2f3a223c4251ab1 0xd744dd44ad8c22 0x13ae6c88cf689af))) (q (q (w 0x2a522a9c6b50a39 0x2eaa2b3c1e70256 0x1dec39c43f387e6 0x16162088ad28b07) (w 0x4222eec8690a15 0x24e2198c32b0662 0x21fc307461186f2 0x266c568892c8c97)) (q (w 0xd1c49c465391de 0xc8418b83f8868f 0x199e3a089448643 0x21c2360ca071271) (w 0x2ed449c41b38366 0x142c5338ba68e63 0x7043258a1a8e7f 0x1e4653883f88e8b))))))) (q (q (q (q (q (w 0x19aa3d8c3731491 0xdac38647cb8c42 0x1fce1268b188fa3 0x187a3fac5b30455) (w 0x19446e04815899e 0x206e31386689033 0x41c100802d0341 0x30f2417c0490212)) (q (w 0x20fe0a7802d1b72 0x371204ec4b90139 0x10b4205484f81da 0x217656a8c7c90b7) (w 0xfec32e83011605 0x28da435c2770816 0xdbe17a842b06de 0xb6404a8ba90d45))) (q (q (w 0x10ae1568493069e 0x13ba43ac6270aa9 0x280428c851b0986 0x21f6299866a90ef) (w 0x3642440c5270cd9 0xdac708489d8562 0x22e60d6851a9167 0x214e2048853080d)) (q (w 0x1664309812f0af5 0x237e4f589449187 0x8b2473c4b90c1d 0x2b2c11c48eb812a) (w 0x23ec48a81d10fd2 0x94c132825f1246 0x190c4c841d18482 0x7444728a01017e)))) (q (q (q (w 0x2c820e8c587129a 0x225c411833f0542 0x254c4a6835d0cd6 0x14fc29e862103a2) (w 0x24e447286af0c3a 0x147c06380b500e2 0x74628e80950a2a 0x187c5908579160d)) (q (w 0x168c50042398d5e 0x77c09680d10e72 0x147411c8613001a 0x1c542ac42398a2a) (w 0xbc2c38b210d46 0x13e428e82390176 0x377c42a42398a2a 0x8e212fc33f0682))) (q (q (w 0x173442c41d183a2 0x28439f42398b96 0xc641d88aa484cb 0x43c0bf82c50022) (w 0x461178181089e 0x43e3338d4914e9 0x112c1af836507a5 0x1f64448417f889a)) (q (w 0x32720c0c0e50cda 0xb1628c851b0946 0xc6630c8bcd0c35 0x19f2008c0110895) (w 0x7044b243b18bf2 0x15cc6eb43d39326 0xcee1ad833a8a7b 0x325229fc3790925))))) (q (q (q (w 0x1f145c045598826 0x134c18286de8b9b 0x14cc6d2822c8e7f 0x133c50647c5813e) (w 0x17762ee870c8fb3 0x2a523f4c4f11845 0x215600581e710ae 0x24e22e6c5cd1ab1)) (q (w 0xb345034857869e 0xed2478c3030696 0x30405984930d0e 0xed6478830306ee) (w 0x2b92479c12d1b69 0x12be0cf81a3095e 0x35a260c5230981 0x85a06bc54b1562))) (w 0x3f4192452383a6 0x23de056850e864b 0x47ec09f1489 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,159),(1,5821333838919515698717910129434638),(2,220453289410566),(7,1094496220117393614),(8,435608955238943130092068502454892681674762),(9,17229111589063160728993801),(10,1188999232510689289),(11,3481935),(13,747746613255447441372409577512),(17,1581152),(29,98416693690502),(30,1842004685268148230),(31,11806479192865420779552),(32,1094504467595583658),(33,114859759342597481028821024),(34,1747432393037717551),(35,1080987069898670224),(39,32342160285473544417697806),(40,1058467422225785007),(43,2031731),(44,4612122900030191558685),(46,1884275),(51,37781330205425513064038426),(53,7969961830324536705174),(64,129205167022126),(65,309519165923712737481087778833),(66,1062978718233223343),(76,309514329630138468605683433504),(78,32342344757422828875407377),(82,1823983689688825871),(87,23575750664013640577925126),(94,2031858),(97,616567590146571189319584022696),(100,10551893412126692392977),(101,532377691032703401500782886926),(103,103916399558813),(106,581900130816564151434351984796),(107,8892285521559649763471),(108,117658348617879),(110,309519165923712737481155018784),(111,19647258394225192422604814),(112,3383631),(113,2892111),(116,968387733029593223),(135,41210408780404306781052505768040062990),(136,1982551),(140,777460801270952862130324717608),(141,896344759624742151614636867626),(143,534854176828936409132123234440),(152,986399381686542483),(153,37783359374302366711218200),(154,1824007878944710662),(155,123709890822301),(156,11806208973589042167833),(157,1364634672860545038),(158,10551749296938616537105),(159,1058459725644292241),(160,102816485294234),(162,8117409665079062012051),(170,86441406191725022686732313),(182,1099011912359174291),(183,1089973925906169995),(186,1072082975572320985181528924174),(188,8523382168583667310797),(189,14020088509750529499165),(190,1843312),(191,117277610963797497126060049),(192,240186966941090537341242687500),(200,986394433816969373),(204,1116980128896524377),(205,2039920),(214,11879637135),(217,12359674331350228451345),(219,100953275899579284265820174),(222,14351832623166603354135),(225,11807033183448947097632),(226,105563720744993),(227,12987588745134581866528),(228,1058448728716075162),(231,842260552030011537),(232,601708682713224841146840694958),(234,1094495670428213395),(238,66496823744058005491163275),(240,309519165923766780676683456544),(247,133605831155925),(249,2072790),(251,3416411),(252,3481903),(255,1837521980254421017),(258,309512515282083774287235506190),(260,936862535235281035),(262,4206258514807447158802),(271,66497856869826268782346380),(275,1040428282691068039),(276,968388282987126926),(280,15200626076826045120544),(281,1094503917571096746),(282,1058449279075868826),(284,1837521980254511180),(285,12322785372643577421855),(289,8855446076609906958536),(290,34156102417216046910119953),(299,1135043461982617789),(300,10588940058398791647246),(302,10551803340134145040398),(303,747788327911460538984306098190),(306,24181431311140196295327761),(307,14508844018487257410486286),(308,279803768576604364068803043350),(309,113809185431598),(312,1094503917571219669),(313,113811198722191),(314,109412398870107956041179215),(315,8965964399368870363290),(316,932356186829086859),(317,981904030141407378),(323,34154552733070276633559054),(329,1058460825156141226),(331,222104838832168),(337,1085481321395085451),(339,1035924132972314758),(341,792729753027223687),(349,2312459644815663563120083462258719),(352,1621361843598065703),(354,995414828620832910),(355,2957581),(356,130868618266211813188427790),(357,36271648864101102483046444),(359,124836680667673518697349151),(363,36574175444396339576037408),(372,1884353),(375,7121289985950399856793),(379,124259378307186),(380,614090803705735664516096958635),(381,4239479217460481894408915371786376),(388,8707921672960638042284),(389,4482848325663525781442146834940040),(390,8633913992245169733770),(394,30),(396,66499000698567076326113426),(397,6509830161),(398,1085463728604979342),(399,106114953126063),(400,1414190210337841178),(402,66498631664601462463430801),(403,103915594293390),(408,7674696810111240904840),(410,138554573168781),(413,11142342363015744405542),(417,1040430481714544807),(419,96768433111086),(427,13577348635934796931113),(433,124807925784691),(436,1013431426891849943),(438,120960977551507),(439,106115422871725),(442,62871780292669494613074056),(448,132503232192657),(449,623994324093756131316914692244),(450,8670983144970466771151),(451,136901614207129),(452,96768768565387),(453,123709286916303),(456,99517816004722),(460,1044962122311000233),(463,36558171682005433899783182154179158156),(464,1589821252104241226),(466,623994324019910590635405590667),(467,29319845736440270149992480),(468,4427745561524495081490),(470,6510092321),(471,1094478076094881962),(472,8302025739450220544153),(473,7707625170669437038695704552898632),(474,73148683038287243408384145),(475,128150416794022560659816468),(476,102816753819818),(479,1094498968963571893),(482,1135043461982617785),(489,8855419042361449373723),(492,1288116356994220046),(493,279803768576604378913216659487),(499,66496823753066854013345931),(501,136352328261784),(502,34155733468823776454246414),(503,11806208971939372072977),(505,309519165923793816569373777949),(509,1094478076094660755),(525,309519165923766794971609792538),(526,309520072839559989372977274906),(531,70427603630808318149271692),(533,100953829121806994521063503),(541,106115557032093),(542,62871485144761566481203340),(547,96718677764131256539545629),(552,76171292834334579537576138),(554,8966135553747701547142),(559,1139513522008596634),(560,216059672625224),(566,1121529913046163637),(567,8965964399368870273158),(569,7453326847636038066222),(570,30830781564451929039388678),(582,8486466158039661658246),(585,1040428282691272873),(591,103366643761299),(592,1094495120404390089),(594,1094502817254269129),(596,1094502817254269082),(598,76171182131347190670123219),(599,66800678634040638034854036),(603,1753152),(605,10551947455322220896270),(606,309519165923789298674753200160),(607,12175328513094859710491),(608,817074581993870206836018864138),(619,11142342353119804121105),(621,130305953980587),(626,579421832554398342737652990090),(628,309514329630138465305336471574),(629,7637740269920173834383),(630,71635164107590728847581198),(631,1040448076048335047),(657,56826413324833400558870668),(667,8080642265626245783698),(668,1974502),(669,85221950218374),(670,126458535796947),(671,1085494515534741673),(677,132505379938449),(678,123709286916241),(679,65289927079803932852248712),(681,8634058125027579117706),(682,12987016787981905813536),(683,1139531114798727325),(684,15089945594790528114737),(686,1008893188419747873),(687,623994323982787374919075618842),(689,8080619771267340386438),(691,70730241049204429214081162),(694,118211795427475),(702,1089992620221554834),(705,1121529911972405426),(706,14020376745075893166172),(707,1013431426891784399),(710,968388282986668167),(712,1040449725382910154),(714,1884272),(717,7859263338288086687922),(724,73752592536779443454320793),(727,871610736541905742518072639502),(732,8117553800062038524103),(742,279807093454649707523289243680),(745,1117015863091470423),(748,1360178899908419598),(750,34156139261164601313984526),(752,972895730300936330),(764,123709622419609),(765,15101272217),(766,136903761952921),(774,7708172341677700124820318760296474),(776,132503030800430),(794,309519165923712734181814820878),(795,10403111055),(805,1292583126337929242),(807,8523382168583801094294),(809,38884462527692584542482336373040078880),(810,69823804979456633365446790),(811,7969961829223145652376),(814,1121523314097250473),(815,12987016787981636993041),(816,264946977058585738679398121486),(819,136352327991353),(823,240188176272882659873069162527),(828,9298023808193931870364),(829,9298023808193931911324),(855,986403230916870298),(856,1094498968359354514),(857,1974392),(858,70730204160228680669446282),(859,23878056036510077672480790),(864,1058448727910498350),(872,8523368657782637453447),(877,8670987641972487217325),(884,1032515439619671655611281924127),(885,1044962121572802695),(888,2039872),(889,37480722275694266527842348),(891,1085496717980573866),(893,1139539913509134509),(894,72543814295617704243101838),(899,968387729405624455),(905,1135036313881682090),(915,1040449725315334286),(916,1094498968963571890),(920,132503232192558),(927,1058470171138973835),(928,136349642924089),(930,27506087995559712257204238),(931,1040455772629491847),(932,1080969473349263407),(937,1139544311555596466),(938,136355885244595),(953,8966135553749580988562),(954,1020099166546597742856454406176),(955,9298276039463032750258),(959,1040455773166362759),(966,9150688574425945243852),(968,1292566082363932698),(970,136355885326525),(983,213856219643910),(984,1085470876840091821),(985,216055242899462),(986,1094478076094881946),(987,842269349062525062),(988,213308745809960),(989,8117553798958432731270),(990,222652312666118),(991,224851335921670),(992,224853617901608),(993,710651029405472784137509625887),(994,2292179709579346624818027962777617),(995,1843324),(996,3547451),(997,1585388571379499040),(1000,13577312604387119996945),(1001,73450877460084016599351430),(1002,3350797),(1003,118211594018951),(1004,1058470171944542347),(1005,3514641),(1006,3547409),(1007,986402131404865678),(1008,3121505),(1009,106115288629401),(1012,7564079388915934544008),(1013,3547417),(1014,1040450275608043655),(1015,9187519004478174257324),(1017,10551929459065653248025),(1018,10551929468961325047834),(1019,216057524879400),(1022,3514655),(1023,3547423),(1024,32038452888361113923944458),(1025,103366643826827),(1026,8670987639222433071242),(1027,118761685377159),(1028,8633859946850014077069),(1029,534855082268526168386226962446),(1030,3186983),(1031,73450324183863695800156299),(1033,3350823),(1034,1058466323049865370),(1036,68009641239055374371422353),(1037,12987070831177367224352),(1039,963857192078991494),(1041,3547439),(1042,1040450824424702118),(1043,3186995),(1044,134154512908402),(1046,8855301948225745174700),(1047,4381515510643743258064598974210183),(1048,218258695880776),(1050,1040455773166624934),(1051,3416379),(1054,3121467),(1055,217805806949117113752611850760954694590490),(1058,1040449725651321031),(1061,29319845682366284873023505),(1062,8523413693780991524998),(1063,537329149327595157081480634511),(1064,2039932),(1065,8633923006042299809964),(1066,8634062628076712738963),(1067,93469629595694),(1068,224306009833544),(1069,869297543829495962),(1070,75264598230903135491145862),(1071,7342856270845887489854323978526750),(1072,19647258394225192691089440),(1073,8929215044004330725581),(1076,3023183),(1077,616567590330989076165449605274),(1078,990912328437964954),(1079,1044962121573064870),(1082,106390084321065885076414496),(1083,8523382166934332252302),(1084,133605831188693),(1085,2892119),(1086,12987016787981905428497),(1087,2842911),(1088,12987016787981637378080),(1089,3514715),(1091,119311441690777),(1092,133605831123122),(1095,76171182131347188388020378),(1097,3023201),(1098,24181431311140196295327758),(1100,23879015370781403396653070),(1102,1040445325121503367),(1104,36271648864107700828045351),(1105,127008760782983),(1106,2974017),(1107,3416427),(1108,32342381650910976496230442),(1111,111526358554691710335696904),(1112,1040450275608436886),(1113,111225787599529899735916561),(1116,936862535235543207),(1117,70730683825120790760251596),(1120,1058460275534078091),(1121,121510397894811),(1122,8634058125577939419334),(1123,8634058129426230091926),(1124,1842040971433844776),(1125,4612172457219889520669),(1126,26297235985448724523532298),(1128,3416445),(1129,623994322211665750065668292640),(1133,3383659),(1135,13577884615423382650984),(1137,12322888959833724805134),(1139,12765628834200420999194),(1141,1288108110657085466),(1142,15032918049),(1144,1058448728514699406),(1145,8043586647342552670351),(1147,12322780866295170981919),(1150,14508844000472858901004305),(1152,1008911880251736097),(1153,1117015867252736089),(1154,1094495120471548102),(1156,9150621011629736509529),(1159,9298212923638247186507),(1160,1040455769877831815),(1166,8264843959342521901081),(1181,12322934001327489499206),(1183,8264925050529462878257),(1184,1080959577744744497),(1208,455612715245090992391564951686),(1211,12802549347244810297376),(1213,1008911880251703329),(1215,86867928424477),(1218,27808651527885493341773846),(1220,279803768724178316658479456278),(1235,1292568830941724704),(1241,14832836817),(1242,113813011112078),(1243,968358042658816138),(1244,113808983597131),(1246,1884281),(1247,2031846),(1248,2072806),(1249,3383583),(1250,2629919),(1251,136352328261805),(1252,1292568831210160160),(1253,6420237140058287759494),(1254,1058459725644046478),(1255,1099011909875818634),(1256,3547457),(1257,995409880751382670),(1258,129207784546474),(1259,927828394320977935),(1260,73450914556265487358607560),(1261,139103053766856),(1262,3383599),(1263,12986944725439260139551),(1264,83022926962826),(1265,1589788262728417302),(1266,1589788262728384526),(1267,14020088505352482938909),(1268,3383611),(1270,8855148803293056737310),(1271,95668787273871),(1272,34156139369260888915304480),(1273,1008911880251637793),(1274,869297544366366874),(1276,972895730972352647),(1277,119311240405195),(1278,977397681265098894),(1279,96218408665131),(1280,116562259992721),(1281,71334740879533037279838348),(1282,954876934080757899),(1283,1058448728514674830),(1284,12987070831177165439005),(1285,11806425149669892284448),(1287,131945757810735),(1288,2031703),(1289,2072663),(1290,12322934001327489499150),(1291,1121530461661241528),(1292,7600923336362504347663),(1293,10551947470165694996494),(1294,86441775180659589822799886),(1295,2031830),(1296,11142315338119512449038),(1297,17531121683048928624328710),(1298,1044962120431952007),(1299,1094477525801844870),(1300,1013423728900579470),(1301,1058442681200550027),(1302,4206091864026900660242),(1303,109962371203209),(1304,118211527385238),(1305,14508844018487257410519054),(1306,102266997989522),(1307,846779546095444138),(1308,128105185640615),(1309,120407060603014),(1310,87421711769734),(1311,136354475982937),(1312,102814874558598),(1313,990912328437547147),(1314,14508844000472858901004302),(1315,788217906391629963),(1317,4612122915974116999197),(1319,19647258394216945615552526),(1321,127007083249801),(1323,1094503917571063974),(1324,3383643),(1326,3514721),(1327,1589806406616612896),(1329,1094503917638443174),(1330,1080977169931051089),(1331,2744607),(1332,1085494517078286505),(1333,62871780463815627174445190),(1334,101716571013289),(1335,990912328639307915),(1337,1134992872366907451),(1338,19647110820264355939139598),(1339,116560246309013),(1340,842269899086766219),(1341,932347939015483531),(1342,3481969),(1343,842269349196808334),(1344,1135030266030686301),(1345,1135039063399211180),(1346,1080987070167130256),(1347,1040445877024571527),(1348,94905289007684416478355482),(1349,19647110820272602746191886),(1350,1089974476467503274),(1351,102816350888050),(1352,34156139382775536758947882),(1354,8634062630277010899082),(1355,37783396411922745173442592),(1357,986406530055766216),(1359,102816485187731),(1361,87421711687819),(1363,32340684347767820887670790),(1364,62871558931738411075223692),(1365,19647258394225192691040270),(1366,936862532081139847),(1367,990912328639144095),(1368,132505379938511),(1369,66499000725604620498452614),(1370,129207784136843),(1371,1058466322848465038),(1372,129207784038539),(1373,12322906976431257542726),(1374,1139531116342493384),(1375,986406529451647123),(1376,990912328974688403),(1378,96218677321870),(1379,103916332540050),(1380,1843287),(1381,87421443301514),(1383,7416487435123968778406),(1385,14020088508102268911676),(1387,1094495120404332698),(1388,13577366650333239574576),(1389,1040449725315760270),(1390,12322906976431257542670),(1391,968361891486474387),(1392,7084252354570109820987),(1393,118211594215559),(1395,968388282987135177),(1396,8855301946026721869968),(1397,123709622509772),(1398,968389382498336903),(1399,138544975421531),(1400,1089973925570625682),(1402,123709890977992),(1404,977398780709625990),(1406,932353984919879819),(1408,1094495120471548054),(1410,1094498968963555482),(1413,1058466322915647686),(1414,118211594494102),(1415,79167991570447),(1416,95667175546895),(1418,1135043461982658740),(1419,120410617782426),(1421,124258908258418),(1422,27808651491856696322809878),(1423,309504657042854804172140847118),(1424,127007620407462),(1425,1121520016703504534),(1426,8634067138824709456076),(1427,11806479192865420607517),(1429,13356005721448725102666),(1431,10551947470165694996502),(1432,12986944727638752886807),(1437,134702725243050),(1438,1292586425275514912),(1439,29319698112917294823981070),(1440,10551803340134145040406),(1441,34156139337730741036646417),(1443,1040449725517127830),(1444,12765709902292852490266),(1445,1013413832088191132),(1446,114363102093451),(1448,29319845736440270149648410),(1449,1581180),(1450,1139539913509396685),(1451,788217356233130129),(1452,7969961829221736317074),(1453,1040455772025503878),(1454,1589814654229102662),(1455,29319698112943136233275424),(1456,29319698112917294823981078),(1457,34156139369260889183739936),(1458,12987052816778052313120),(1460,1040445325188653191),(1461,1040455770549117063),(1462,8966176068551625236614),(1463,6862999541770848927915),(1464,1058459725509836934),(1465,12322861933837510909966),(1466,118761685926023),(1467,114363102478471),(1468,968389382498762887),(1469,96768768532615),(1470,34156139369260889183813712),(1476,8560329705974331457736),(1480,1058466873409683661),(1481,9298276039463033012434),(1482,29319845686895725909377038),(1484,29319698112943135964528654),(1485,986403780672577675),(1486,8707921672962785788108),(1487,98416425255046),(1488,1040450275608510671),(1489,7969961829223145488518),(1490,103916265373864),(1491,10551893412126692425745),(1493,104576695564619044209549341),(1494,15680295474736128606282),(1495,1914091971287842864),(1496,1630427866926506058),(1497,130304208887976),(1499,9003105606939157643476),(1502,34156139261156903793066016),(1503,130304678682797),(1504,1099011915513651410),(1505,1058466873409249419),(1506,1040449725516537879),(1508,29319845736439718850330655),(1509,129758144512139),(1512,12765628834750780792858),(1513,76171182131347190535807180),(1515,87420973490319),(1516,33853944816845430664527916),(1517,7707625169460437423097580949741640),(1518,968361891486376071),(1519,8670956117324985417866),(1521,990912328639144093),(1522,869298643810885777),(1523,1117024664621359272),(1525,118207567044691),(1526,34155991687204313848217632),(1527,711653963477475462),(1528,12765709898993713274909),(1529,544757697290793403921059741836),(1530,981899631557959818),(1531,13577348635934797013040),(1532,103915929870504),(1539,1094503917571219657),(1540,2744641),(1542,1121523315976298665),(1544,8929206035155875692742),(1546,1121523315976626377),(1547,8117274542246028476477),(1548,76171477315286115515269330),(1550,1139544311555875029),(1551,116009685147786),(1552,1040449725516685447),(1557,37783211944482009621430304),(1558,9187573052624927580329),(1559,74962256293718161576280232),(1560,8966104026352293486731),(1561,65894353330339971014918343),(1562,127008761258150),(1563,986391685037965469),(1565,1040450275608019079),(1566,29319845686869884500394006),(1568,1058449279075721355),(1569,118207768879242),(1570,986399382491603098),(1571,777500098112323837167787278395),(1572,1044962122310992040),(1573,74962256293718161576337582),(1574,1058452027854921882),(1575,74962330121229603585056975),(1577,36272091640008663774887976),(1578,116008611340426),(1579,121510733349021),(1580,37782916796570231252451357),(1581,133055068405939),(1582,7121285486749087408273),(1583,1085496717980852429),(1584,136903762043084),(1585,1121523315976560841),(1586,1094498968963342483),(1587,11806479192865622130720),(1588,11806479192865622065184),(1589,162179173138438),(1590,32039854976035745423245318),(1591,869297544030929050),(1592,1117024664621293736),(1593,13355969693751284949066),(1595,98967926202513),(1596,128104850071694),(1597,118211594469399),(1598,1121529911972421813),(1599,102266595254418),(1600,53199119357155448965939336),(1601,8634098642579275219111),(1602,1044962122311327951),(1603,1058462474557808840),(1604,1058459725174284427),(1605,113809252556943),(1606,76473708738656327737770163),(1607,1589839395723903036),(1608,12802603403636021887036),(1610,1842034374364004401),(1611,4206114382025037512722),(1612,896308694488260742),(1614,121510599155912),(1615,127006881923177),(1616,1121529913046376658),(1617,1121529913046393045),(1618,1094495119531794579),(1619,1058460275534569670),(1620,1085485721589465289),(1622,1117015867454570701),(1623,131955220553809),(1624,9150634522432981614804),(1626,1062978720179241074),(1627,113252852031503),(1628,1094477525197996179),(1629,121510196502728),(1630,34155991763778153507848224),(1631,1058473471284658290),(1632,1040445326933483655),(1633,1044962121035858055),(1634,1089990971155439762),(1635,8523368657784717525126),(1636,1040449725315375251),(1637,9150666051479267909830),(1638,130306356682952),(1639,1589832797848731696),(1640,34155991763778151293124625),(1641,4612122915974116933661),(1644,8966104026902922125513),(1645,106114953126033),(1646,309519165923789313519502458912),(1647,936862532349649030),(1648,1117024664621359281),(1649,13356005721448725102634),(1651,74962367014719950362837190),(1652,68613440138143526198296711),(1654,2039904),(1655,9150666051479267508390),(1656,8265069165717538734161),(1657,134155586912370),(1658,1884374),(1660,96768164479022),(1661,747675611052908593),(1662,9298240006267967209642),(1663,8671005660219421343883),(1664,8634098664021563957402),(1665,13355924648408021327914),(1666,846779546095444074),(1667,120410953375858),(1668,8043492070650799120522),(1669,7600770212331275804806),(1670,851283140420542555),(1671,103366643605651),(1673,1062978720179503218),(1674,16644694215),(1675,65893947393870761792094364),(1676,1099011914909573335),(1677,1094495120471548039),(1678,15089576277628300705802),(1679,990912328102273181),(1680,1058466323049701515),(1681,8670811983992216232071),(1682,995413729243398294),(1683,8634121186418619629703),(1684,1974359),(1685,16980295769),(1686,842270998598623371),(1687,9298240006267967250602),(1688,8855148803289835233310),(1689,1040437628540108969),(1690,8080516174183870578843),(1691,1139513522210095258),(1692,1094495120404078731),(1693,10551929462364255281166),(1694,846779546028318867),(1695,981870484633411611),(1696,86446239585456102966550542),(1699,711654509138894875),(1700,117658348617751),(1701,12323478996806590398478),(1702,1008893188151312417),(1703,1837537373954220104),(1705,1094495120403939478),(1706,1139544311555645621),(1708,11806425149670160719904),(1709,2398346971400487747601),(1710,2398328957001978265617),(1711,1058470171944280203),(1712,74962256293718159898493070),(1713,56825306493165181198278795),(1715,1094495670428459155),(1716,1040445877024596103),(1718,1135036313881665675),(1719,106390084321065885076029457),(1720,932341891634380939),(1721,1058466322915647623),(1722,8966135553199758000274),(1725,86441553765684210439553055),(1726,8523247045199468486813),(1727,842271545871089778),(1728,932341891634348167),(1730,792727003308638254),(1731,932341341543014539),(1734,842268248410013742),(1738,102816485367922),(1739,14942272553111431372815),(1740,842269349196734606),(1741,113260301246479),(1742,10551893420373096783894),(1743,8707921672962383143112),(1744,3172948079714691530758),(1747,1062978719373934731),(1748,279807093454708262015361998880),(1749,37783211944481459865616416),(1750,34155991763780352463994912),(1751,9298140877039728304144),(1752,134702188167317),(1753,9298239962829606625341),(1755,309517351944682983435171766286),(1757,981871590655615111),(1758,53198971783200660266270860),(1759,102260688543771),(1764,65289853400915678606860424),(1766,75263491412736369298186390),(1767,9335110971468507898056),(1769,32342344752912628957028366),(1774,74962256293718159831400582),(1777,15237573604870793191453),(1778,76171182131347190535807123),(1780,711654513232846881),(1785,9298276039463033053394),(1786,8523418197380820164758),(1787,1094495670428688586),(1789,708167595791243854139286085654),(1790,9150593986187239162008),(1791,74962256302714915336290446),(1792,100949475383920686996774982),(1793,1040450275608486038),(1794,1058470170803527819),(1795,2292177233700854658721241505202207),(1797,8523373161384681005198),(1799,119310837670039),(1802,8855139796093801996316),(1803,15348200029416728420384),(1804,716158662213771398),(1805,10551803339584254976022),(1806,1414224295265525786),(1813,55616380669045303061651592),(1814,56825306493165181198278796),(1816,1139531116342124698),(1817,123155906043937),(1818,1085484072322023622),(1819,133605830647955),(1824,842270998598467723),(1825,936862535571259531),(1826,8634067138824709456011),(1827,96768432914478),(1828,990912328303599755),(1829,8966158070098450620623),(1830,8670983143871089336523),(1831,70730683838633239379574991),(1835,515044717463179285298995609736),(1836,114852565058373786924490781),(1838,1843264),(1839,73450766923757856256327884),(1843,8486344543253510054022),(1844,460557220555862572927285731360),(1845,954879131560116373),(1846,9298240006266356580493),(1847,534854175943384603354314457224),(1848,1058470171273437386),(1849,69291121041790809157195973726378098714),(1850,113259361591311),(1851,12765561280206010277919),(1853,123158188507169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573637 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b6209ec2510279 0x13c4149490d86b6 0x25d46d9844c8527 0x26c41ad89789233) (w 0x367453388f69253 0x2994678899c925f 0x90e2558242926b 0x24f612080ff13e5)) (q (w 0x25760f481d71501 0x20d456d84d30d11 0x259618186d892c7 0x25ca04ec6270139) (w 0x1c24494835b0dc6 0x1fd45f847098e1e 0x1fd652c89c30362 0x314a494c8411246))) (q (q (w 0x10c3c583230b26 0x233c0fe81fb02f6 0x248c0d887f50fe2 0xb0c315875d0ec2) (w 0x25145938425089a 0x189c5e441fb9252 0x24e43d8895283fb 0x320447283ef06d6)) (q (w 0xc8e219844f06a2 0x9dc10b808b1621 0xa64115822f0356 0x22c06845938866) (w 0x11bc0b8800b0a46 0x270c4208323005a 0x62c0c3818d0b26 0x53c2198923079e)))) (q (q (q (w 0x19c44a6418b81b2 0x9c41f81010352 0x6ac40f8621005a 0x9f449182170442) (w 0xdc449c402781b2 0x251c31389890647 0x4042a68a01129a 0x5c44a9802d01fe)) (q (w 0x5240a181850f42 0x248c045827d004e 0x24e2013c0d9029e 0x6ac3ff8277027a) (w 0x35bc2998c3d112e 0x254c67680d98c4e 0x53c21982990f42 0x62c01388e51246))) (q (q (w 0x1d744ab84330222 0x3644a940278b56 0x12fa06cc2990f42 0x182430586e310ca) (w 0x172c2d683b31062 0x19a42aa852d0a62 0x221444b88d90cd6 0x4f6313875d0ec2)) (q (w 0x87450089d30cb1 0xf5447d827d1b9a 0x251c1e783ab052e 0x26245058d59014a) (w 0x6ec04a82771272 0x1ffc115822f0356 0x1e844a9813d13a2 0x181406c88e50116))))) (q (q (q (q (w 0xc3c14c81110f06 0x10cc3ae89571246 0x25140fd8915004e 0xb22013c94d0c4e) (w 0x10c3dc893906aa 0x274446887af04ee 0x223403281ab044a 0x2cc41d38b51112e)) (q (w 0x55c2d881590b66 0x25144a68627004e 0x248c18782990222 0x9e0fd89150866) (w 0xb2a06cc52b0a19 0x9a0c5c70b092e 0x9e3ae89570f46 0x255a187c46d0fdd))) (q (q (w 0x161443544978f46 0xfb4446894711a2 0x34ec2d88b310356 0x4f43ff822f045a) (w 0x444564894d0c4e 0x16ac67a875d12ae 0xc3c34189510336 0x33d43ae89570222)) (q (w 0x4f467644bf8b56 0x254c1ad82c90a47 0x12fc49c89231a52 0x12fe3ae89571246) (w 0x1214226841108dd 0x284456894713a2 0xddc17088e519c6 0xd341a7895106a2)))) (q (q (q (w 0xab4478865d0cfe 0x254c04a8111061e 0x255c2d58cf50f42 0x55c115430f8eba) (w 0x6c14b8aa7026a 0x1ffc22684210846 0x148c00dc9d11046 0x1d8c0888a6312a2)) (q (w 0x254c1ad875d12ae 0x41a291c5ab19ea 0x24344a6851f050a 0x1d8c00d88bf027a) (w 0x13fc60b401b86b6 0x74c0928469066a 0x1cec4448d9f10c2 0x318c1708307001a))) (q (q (w 0x25443418cfd16da 0xb3415782d10036 0xd6c4a385230542 0x24e458880ad0152) (w 0x1afc3d08953061e 0x255c08887830572 0x2542d58cf50eba 0x1a0c1cb88528037)) (q (w 0x2294671413d88da 0xd441e78953089e 0xb84674859b0f42 0x11bc0b684070af6) (w 0x19fc3418951027a 0x1d3c1cb846d18fa 0x25400d829f019e 0x255c48a8cf5097e)))))) (q (q (q (q (q (w 0x18143ae85ab1246 0x25140fd80270222 0x9e04a89e48037 0x255200dc01b1285) (w 0x3f45a641119972 0x13c428d413d8712 0x291449641fb8a3a 0xa3215cc99d127e)) (q (w 0xc3e08281030092 0x1ca42b98df50d09 0xe5e1048a6a866b 0x273a25fc437186d) (w 0x1d2c39a45238016 0x164e17e86f68b0b 0x20621f3c26d07cd 0x29bc722459b850a))) (q (q (w 0x159e00585668b5b 0x212a2d9cbbf12c9 0x9f4417425384a6 0xe5e00383968b97) (w 0x203a338c35d0f89 0x17b468d46f78016 0xd644e4822c8e97 0x17cc68d4763813e)) (q (w 0x1c0619987008f07 0x37fa3d8c1e91c81 0x28945b482d9019a 0x96411747c5890a) (w 0x1fbe440895284b3 0x16323f8c9b30b21 0x382c2f047f59402 0x20d44518481000e)))) (q (q (q (w 0x333428c480f909a 0x1b8c62c4819936a 0x1aba418c527105f 0x241a41fc07100ea) (w 0x8b2425cde9123a 0x182a429c60b10fe 0x1f0c50e48618ab6 0x38044a947c38832)) (q (w 0x14a432c94712a2 0x21ae0d281a30512 0x124a43fc43708dd 0x24e2483c39905b2) (w 0x25dc305491d9b32 0x239e0e088e69253 0x259669f87911a81 0x1cea384c70912a5))) (q (q (w 0x34a39dc5770736 0x265a4b3c0090016 0x33c4132490f921e 0x24b44be899d11de) (w 0x263c4be899b0972 0x275c3a48a3292ef 0x254425c86ca92fb 0x28aa4c0c94b128e)) (q (w 0xdac470437186e2 0x38aa4c6c9271266 0x9f42a7499182be 0x24cc05689828a9f) (w 0x274422789449307 0x22944c04993912e 0x26fc4a286830896 0x10944b448a58cfe))))) (q (q (q (q (w 0xd3a4b4ca73122e 0x15f430f44eb89d6 0x2ecc36f457d8c3a 0x1e6c4bc49818dae) (w 0xde416f49958c4e 0x4b451a4999855a 0x12b625687349337 0x267e4ba852712d5)) (q (w 0x2aca4d0c4d51861 0x37dc2b98b7509aa 0x19b42928d4e9347 0x31cc3c345258cd2) (w 0x20024d2c8d1114e 0xfdc1fa80630622 0x2ac47218ca89353 0x2fdc22449ab88ee))) (q (q (w 0x236446a89d114fa 0x1e2c41e83f88893 0x238c434870e91ab 0x9144a848698d52) (w 0x9164a9891511ca 0xf0e0d383c30341 0x23ce20588f3080d 0x6c60d88d47122d)) (q (w 0x257a48bc2351271 0x24e20d8cd3f0362 0x36fc4a544938926 0x26be63c8938935b) (w 0x1f424ddc8f11271 0x1d466347d18a56 0x27264fc85910a36 0x1b2a4e7cad7001d)))) (q (q (q (w 0x26c2273c4e309ce 0x270c299888b1412 0x27c0d7825d167e 0x6f43e746cb9246) (w 0x16c043833f045e 0x60459f88230ffe 0x27c44b86ef0dda 0x248432f835d1686)) (q (w 0x1b2c48f8e151226 0x60606d855d129a 0x162c297849517b1 0x279c3c4866b05c6) (w 0x18cc54483f910fa 0x234441b81af083e 0x9744e1888b0ff2 0x126437941bd813e))) (q (q (w 0x1c3c51083210c5e 0x14cc1ae867110fa 0x7e444581bd1362 0x1fec4e1883714fa) (w 0x27c0d7825d0ff2 0x25340c089151246 0xb020c0c0db0aba 0x22bc38741bd8eda)) (q (w 0x38da12ec4990936 0x179c2e142e38d06 0x178461a43218ad6 0x1256341847b180e) (w 0x15ac44481ef1745 0x126e066893883df 0x722297c5730fad 0x138c636458b944e))))))) (q (q (q (q (q (q (w 0x10a43da44e380ca 0xebe21483ae8c5f 0x1842b0856508e9 0x14245e88609003a) (w 0x12e40708a5915ba 0x1b5c27686de803b 0x239412889228853 0x134c13c44ed928a)) (q (w 0x182666384810acb 0x19c634e877d1995 0x9c61388c0708d1 0x8da027c627009d) (w 0x24e205bc0b702c2 0x27c16446cb863a 0x1fcc48546df86b2 0x10fa379c98b1262))) (q (q (w 0x131440243318662 0x1f3e0168aac8f6b 0x23c19b84ff0439 0xcde1ad8cbc811f) (w 0x1fce09581271029 0x201600380c71ccd 0x24e2457c0b91271 0xd6c723490b8712)) (q (w 0xa6c574491386a2 0x1e4c03c840a923f 0x1a7a020c0410466 0xac4451834d0e2e) (w 0x24866f98b748f27 0x3582488c0331221 0x33ba4c5c8a30562 0x1b124d8c69f05b6)))) (q (q (q (w 0x33f2258c4b105ba 0x20c49345b38b66 0x54c1ee40839266 0x28b43de88330eb2) (w 0x4541d182970fee 0x1ebc0bf86b287bb 0x1c9c29c417f8832 0x5fe0bf81571292)) (q (w 0x26c4f489471082 0x2c7c1fb80950142 0x53c20c82ed07ba 0x5fa1afc35f06ca) (w 0x251c04a80970136 0x1ff44208ba7045a 0xd7c1fc883b13d2 0x56a04bc14f0832))) (q (q (w 0x20ac3f283930ec2 0xf743de87b307aa 0xfdc04d81150746 0xb9c4e189e9045a) (w 0x1134033884105da 0xa9a033c419012e 0x34a44a487070e4e 0x1c2c3b383a8812f)) (q (w 0x1e1c392858f06d6 0x25c4a986e315a6 0x251c04a82e1022a 0x2e9c11683f907ee) (w 0x270c4f488d114fa 0x24e44208843108e 0x25e0a784190ec6 0x112c1b5806712a5))))) (q (q (q (q (w 0x19e20c809718d2 0x25e38f87a10179 0x3415887d70691 0x183c4a585730b5a) (w 0x1e1c3c486c90c42 0x255c50f89bf0ed6 0xe4c085811d0f42 0x254c413809712aa)) (q (w 0xd441b2836b0f72 0x112c17082e70746 0x21041fc83f718d2 0x270c41b81f711a2) (w 0x1b1c033822b0ff2 0x19e20c87631272 0x1ac468c87950815 0x2f0204dc5730c36))) (q (q (w 0x1e8c49a40bd8ef2 0x1c3c160833e82ff 0x1c6445c42c186ba 0xb9e2408c85106a) (w 0x21344f780330e0d 0x7ec2344349906a 0x393c6038c9c86bf 0x3c24085151392)) (q (w 0x2ac44d98e4a86cb 0x87a1b2c00f06ca 0x1baa10fc39d158e 0x12041af43a98efa) (w 0x171a1afcba10ad6 0x1cd439c86970252 0x9be1378ade87bb 0x16ca2b9cccf0cd5)))) (q (q (q (w 0x1ecc3e6458f8606 0x183e3248d1e8b67 0x6a2222c4450231 0x9f41cf46b38422) (w 0x12d43108b94873f 0x1862364c61f0c36 0x270c25a888b0f96 0x1b240d5822d112a)) (q (w 0x44c0df80128e33 0x8b407380430846 0x23441f7844d045e 0x22344e887ff0fba) (w 0xd64313866b112e 0x7345234013813e 0xcc0168a068087 0xd661f083cc839b))) (q (q (w 0xd621e6c3031675 0x1ec2a94359828e 0x2f0c00643e18a3a 0x1a8a1f7cc570aea) (w 0x348a39ac2d9059a 0x199c59347398562 0x1dae23289aa8ec7 0x24e23cac4811391)) (q (w 0x1d9c38547af839a 0x1124423878714fa 0x6dc0644449889a 0x295c4aa47b38142) (w 0x1f36046843c8f97 0x2552394c72912a9 0xf041f446e98dd2 0x1f962d082568faf)))))) (q (q (q (q (q (w 0x5044788a7f053d 0x153c50f47f78606 0xfec3c782568a9f 0xe6c71b87371112) (w 0x1b1416d81a88737 0x72449c48278962 0x20ce05989388393 0x238449282630105)) (q (w 0x20e47c8927126e 0x20ee470824d11b9 0x20ec131825111f1 0x70420c83f684a3) (w 0x926124882e84c7 0x25523a7c74f12a9 0x1a0c4aa47378e6e 0x1a2638f86888d07))) (q (q (w 0x2552397c72f12a9 0x1cb44aa47338e66 0x15fe38f857e8e5b 0x25523a8c75112a9) (w 0x15bc4aa456b8ad6 0x15c62b889548adf 0x25522c0c71f0b01 0x15dc4aa45798af2)) (q (w 0x1d363a689548aef 0x1a1a41dcad712a9 0x2c144aa46878e3e 0x23765c989549173) (w 0x255247ccb6d12a9 0x1c7c60849259832 0x279660e89549357 0x255243cc87912a9)))) (q (q (q (w 0x328c4aa48899112 0x2416482895493d7 0x25524f7cc4712a9 0x32944aa49f7976e) (w 0x28766738954941b 0x2552510ccd912a9 0x1dcc4aa41d583aa 0xefe1df89548ee7)) (q (w 0x2552228c45112a9 0x1c7c0b7446d88da 0x115622a895482df 0x25521fdc3fb12a9) (w 0x1ddc4aa416d82da 0x27664ec89548eef 0x2552513cd1b12a9 0x31f44aa47538ea6))) (q (q (w 0x1ac635889549457 0x2552516cd3912a9 0x12844aa44a98952 0x28d66a989548943) (w 0x2552523cd5512a9 0x148c4aa4a4998ca 0x129625289548a47 0x2552526cd7512a9)) (q (w 0x359c4aa42338466 0x2956616895494a3 0x255252bc71f189d 0x38dc4aa46f78dee) (w 0x3e007895494b7 0x2552237c46f12a9 0x9dc4aa4a619bee 0x299672f895484ef))))) (q (q (q (q (w 0x2a323e9c7d312a9 0x160c4aa4a678e3e 0x30e06189548b07 0x25522c2c58512a9) (w 0x1c7c1da485d90ba 0x298e5318954876b 0x218a0e8c1d112a9 0x1c7c57848638e3e)) (q (w 0x29c638f8cc494df 0x255219ac33512a9 0x1c7c4b147838f06 0x29ce650895492c7) (w 0x25522bec71f0af9 0x268c4aa487f90fe 0x273e4e789549347 0x2552452c8a512a9))) (q (q (w 0x1cec4aa49a19342 0x12b625689548e77 0x25523e1c7c312a9 0x1044aa436586ca) (w 0x125624a89548083 0x2552317c62f12a9 0xb8c4aa43af875e 0xf761ee895485c7)) (q (w 0x2552138c27112a9 0xd7c4aa474b8e96 0x162e2c5895486bf 0x25520f7c1ef12a9) (w 0xc844aa4a899602 0x1c7e38f8c5a8643 0x2552490c92112a9 0x2f44aa409b8136)))) (q (q (q (w 0x14be2978954817b 0x252a1cdc39b12a9 0x102a4aaca590c16 0x2aea1fdc3fb0f6e) (w 0x2d8c070801d0922 0x256433586e31116 0x251c4a5895312a2 0x2a5200ec75f129a)) (q (w 0x1f2470e475f9a0e 0x20f641e8786951b 0x1c32549c55b11cd 0x27b6499892d13da) (w 0x2d7a0c5c18b0e19 0x111c3784a998a4e 0x1460288a9d9272 0x1444a88e590de1))) (q (q (w 0x31844ac87a112a6 0x2234468889713a2 0x17cc47d825b0cd2 0x25342e48621122a) (w 0x14602b87990bd6 0x252a3c3c6e10f0d 0x89c5f8800d1582 0x23943918a5914f2)) (q (w 0xd441b58c2b1116 0x109466986331412 0x172402e879912b2 0x17cc4258051122a) (w 0x17ac4a680011246 0x1bc402b819b00ae 0x2a740cd405180ae 0x2564504889713a2)))))))) (q (q (q (q (q (q (q (w 0x23ec4a6825b0f32 0x24542e485f30bd6 0x15a028c05700a2 0x212e4ac825b8f32) (w 0xd8456981b51001 0x23441fa83f706b6 0x1d0c39289530f92 0xb0c3d08897111a)) (q (w 0x334c02b8a091856 0x172413086331496 0x1444a18915082e 0x17ac02b40519096) (w 0x37f2028c051129a 0x1e9402b41b588c6 0x146028894504c3 0x25121fac5f300ad))) (q (q (w 0x1d844a444178f3e 0x125a028c0510e87 0xef420444978eb2 0x76c10d81250296) (w 0x31820a5c59700a2 0x39ac10c805709ee 0x2f8c2cb814b085e 0x52e02881db1a3e)) (q (w 0x52c62b85ef00ad 0x1d0c1fa80510e86 0xef63138b528297 0x34121fac3f50e85) (w 0x1e844a9891f1166 0x256447286df1272 0x322cbc7a5128a 0x6ac0eb822b178a)))) (q (q (q (w 0x29c42cb808d043a 0x1ffc02e8051028a 0x206c4488a7d112e 0x252c4ac805718c2) (w 0x125c4a685c90296 0x2144a08944828b 0x7473a87a501ca 0x1e842c888e502fe)) (q (w 0x13dc28184fd011a 0x1440a28bf300fe 0x225c3ee805d0c4e 0x15c2f28c611036) (w 0x93c2e4825b12b2 0x252c47d87611292 0x1fe24b894d0296 0x254c25a8d5908e5))) (q (q (w 0x251439187a1074e 0x10442168dab0f16 0x225c4e880570c4e 0x51640d888d11a2) (w 0x239415084270d45 0x135c1a0846b06a2 0xb84056823b067a 0x7404286dd1272)) (q (w 0x16444a989470a4e 0x13fc27985010f42 0x31840a2807f1366 0x17402b882301c2) (w 0x189c40d88971116 0x1d844a4825b12b2 0x252c1fa88fb049e 0x253402885c90296))))) (q (q (q (q (w 0x171a00ec923092e 0x39d40a7855b087a 0x286c5978e77012a 0x13cc280894b0b22) (w 0x29642f98c610c8e 0x225c44589490ffe 0x1442e486690ec2 0x250c4918497129a)) (q (w 0x1fe4d98621003a 0x172042c2550de1 0x125c4a6808500fe 0xc5203fc0571246) (w 0x174459e4145849e 0x9bc70c414b82aa 0xc6c4a6415597ba 0x4040448aca82ff))) (q (q (w 0x38cc20b423b846e 0x253212ac0010f3a 0x1eac000826f92fe 0x1694257431b922a) (w 0x91c18a441788ce 0x91e48a831b128a 0xc6e2fc86b30cf9 0x6a444385fd143d)) (q (w 0x39ea281c241084f 0x51c1008cdb0476 0x41c046831b0a06 0x8ee12382410202) (w 0x344a280b71c65 0x83c100814308ba 0x83e12380890482 0x3e427e8241084e)))) (q (q (q (w 0x17e46e4854c884f 0x91c12084fd084e 0x153433b8dc8884f 0x38cc1f38aca8a07) (w 0x26cc1928be5128a 0x91c12081a9033e 0xeb61d6894487cf 0x25341f3814719b6)) (q (w 0x8ec21380ff0a06 0x254211dc2470482 0x28744a5855b009e 0x15c3618a610b8e) (w 0x69c25582431962 0xbc018802d05be 0x147c04a825512b2 0x91c21d8947129a))) (q (q (w 0x904719894508ba 0x254411989be805f 0x189c0e0841b0eb2 0x1cc03a861d1296) (w 0x250c4ab802f001a 0x1e9420882130406 0x38cc4a2845d18ba 0x251c4a98bd71246)) (q (w 0x5240a18a010a96 0x8ec079825512b2 0x9041238503129a 0xbec31b819e805f) (w 0x91c1208427005e 0x166c2fc402f8476 0x13c71984b6809f 0x2b2c0068991024e)))))) (q (q (q (q (q (w 0x67c01681a9048e 0x273a027c23b0482 0x1c40b8821900fe 0x2c404480b500ea) (w 0x67c016804f0016 0x8ec12382410352 0x255c3ac89ce809f 0x38cc3d1867d00ff)) (q (w 0x1c40848cdb128a 0x5c4006808900ea 0xbc120802d0312 0x50c6458bd7028e) (w 0x3ce11d8247009e 0x424046831b041d 0x13c01782470482 0x25142fd8e32805f))) (q (q (w 0xbc123814719b6 0x50c5eb80f3034e 0x91c120823b009e 0x10ec1858220805f) (w 0x9041ef83e319b6 0x13e0cb818f048e 0x3fc080854b1059 0x213c1e0833081e7)) (q (w 0x73c0e582371c5a 0x20a20c4c197031e 0xf140d4c12f025a 0x38cc3d1859b092e) (w 0x91c12a82410312 0x119c4a2802f032e 0x73e16a8ba48397 0x19444e381090442)))) (q (q (q (w 0x91c12087a30a9a 0xcac192420f88ce 0x3fc08080f31366 0x83c7198b5717ae) (w 0x91c12084670396 0x25140178197031e 0x6245eb823c832f 0x9040cb85f91c66)) (q (w 0xbc0c7824704aa 0x17e44764189928a 0x91c4a28189011a 0x1f8c045804e8313) (w 0x13e01782470312 0x50c10080b70019 0x13c1208acb0342 0x19f205bc2470112))) (q (q (w 0x52410881898a9a 0x65e0b28a1e831f 0x10640e08c910c15 0x148c4a489430ac2) (w 0x65c006815f1a1e 0x188410a863f1296 0x25642a683c50cfa 0x1f8c4a2808904aa)) (q (w 0x63c0d089570116 0x91a0cbc241048e 0x366c43441cb8a9e 0x1a8c4a48939129e) (w 0xcc0b28b7b19f6 0x251c0e5800d006a 0x147c07680f90a8a 0x119432688270cfa))))) (q (q (q (q (w 0x254c0c781a1032e 0x38cc3d187a712ae 0x1f8c4a280b71246 0x91c12080890116) (w 0x3fa05bc04f005e 0x10fc16a81d713c2 0x88409383c1053e 0x1e8c32689c70432)) (q (w 0x3b612382550482 0x3b47198aa31595 0x61c05b82470886 0x18dc10b40ed805e) (w 0xf8c66d843b01fe 0x61c123824107be 0x271c0e7810881f3 0x49c3d1854d1c5a))) (q (q (w 0x904565800d1c66 0x25140768187048e 0x63e01780b701f2 0x5c410c87a300fd) (w 0x2d403a80711c66 0xb40c7800b0162 0x25140c382470482 0x1fe01780b701f2)) (q (w 0x10c716832b01e5 0x38cc5658161147a 0x1fc07f81010a9a 0x61c07c894501da) (w 0x2dc01782470482 0x153411e8e328087 0x6840a480b70202 0x91c02782410086)))) (q (q (q (w 0xfa416a810880ff 0x2f5c71987a30a9a 0x2dc017844300fe 0x6840a181490786) (w 0x91c02782410086 0x2c64038a1e80ff 0x336c07f802f07ca 0x2dc1e1807f128a)) (q (w 0x3b602782410086 0x28c4079c75d1291 0x1cc038808f08d2 0x42407f80ed001a) (w 0x1f8c66d89570876 0x1fc4a283e507c6 0x6841e181490286 0xbc02780b70086))) (q (q (w 0x862017c2470482 0x2f5c51a8143001e 0x1d644a28e3302c6 0x10e12382410876) (w 0x11a40068073011d 0x90410b81490286 0x10c656404f848e 0x1fe21d83ac8087)) (q (w 0x13e4a68247009e 0x5740d18043095d 0x25147198bd7017e 0x38b410c83c10872) (w 0x904027829f028e 0x287a021c957048e 0x10ec22e819d0b86 0x344a28127025e))))))) (q (q (q (q (q (q (w 0x10c51e80711c66 0x12402682470482 0xbc07580ef0096 0x10c3d283ac8087) (w 0x6a40064043929a 0x17d4110807104ae 0x19f40ca8057073e 0x3ac02187a3026e)) (q (w 0x95412080f101de 0xbc024804d048e 0x366c31a89508087 0x1e449c89130dba) (w 0x49c006838900ee 0x15142a483830346 0x904082851f0cee 0x4123825512b2))) (q (q (w 0x13e3d5894512a6 0x4bc00681d904f5 0x17b41e483bb1052 0xcac33e829f00ae) (w 0x250c3eb804f01f6 0x12c0248203019e 0x1e9c12087a30086 0x1eac017804d026e)) (q (w 0x6540c4404f848e 0x23e02681370292 0x4dc04680f70761 0x13c10c40b7809a) (w 0x4dc04780b70442 0xbc02682470482 0x12c03f8246809f 0x1fe027894d005e)))) (q (q (q (w 0x8dc0c28d631595 0x1241238241147a 0x23e03f8043005e 0x337c40f8759001d) (w 0x117407d80f5042e 0x2514024818d030a 0x248c04289571c66 0x904027894d011e)) (q (w 0x1341238c5700fe 0x21402b40b7805e 0x13c4a6808f1246 0x20a4520899a817f) (w 0x41427c84690b46 0x91c12087e306fe 0x21ac20b85fe81d7 0x91c10b88c301d6))) (q (q (w 0x28044e940eb8482 0x3ac007832108d2 0x10c0258049017e 0x1fc4a68923010a) (w 0x13c0478e33128a 0xbc026824718ae 0x1f8c2574043816e 0x904021808d0116)) (q (w 0x23c7198945048e 0x1172021c0b7009e 0x9040a3819319b6 0x3d4177404b848e) (w 0x12c02182210116 0x1fc0478e33128a 0x91c120802f009e 0x23943d5817e805f))))) (q (q (q (q (w 0x42764043805e 0x1772017c02f0086 0x3972021c6e30972 0x23ec0008923049a) (w 0xe3c414404b805e 0x12c0a2894c809b 0x42017c02f11f6 0x8d2008c9450cce)) (q (w 0x199c633404b819e 0xe2a027c02f128a 0x1fe2e089c90ad6 0xdac6a58c090385) (w 0xbc4a98a1d0a56 0x28f411b4085928e 0x287c02b800e8117 0x270c07087b2811f))) (q (q (w 0x704436894a816f 0x18fc00740bf8356 0x287c68a807e81d7 0x1e8c24b85fb137e) (w 0x382c05f88ea81db 0x1fc3398aeb0bc6 0x26fc50f8d151386 0xbc076804f1082)) (q (w 0x1eac24b80011246 0x1e8c3ce89591286 0x3b61708912817f 0x9d41c9829505e1) (w 0x27a446d826307f2 0x56c0b9804f1082 0x205c41587e70d02 0x10643de80051136)))) (q (q (q (w 0x622002c1c1128a 0x54447d85fb0642 0x23c50f8a11000a 0xa143d389530eb6) (w 0x39d405380ab029e 0x18146bd8a1b165e 0x125c0008923005e 0x251c3d189571286)) (q (w 0x1f345754005817e 0x1d2c14285c70cee 0x23940a78095144e 0x2e9c115822d001a) (w 0x341c30d81ab03b2 0x4491802f1292 0x284424b863f03aa 0x251c3d180051296))) (q (q (w 0x3c44894005817e 0x2394222850305c2 0x19f44a9836b06c2 0x252407585ed0f4e) (w 0xf3c1eb82811592 0x21046338c69009e 0x143fc89c3106e 0x255c24b802f128a)) (q (w 0x1eac4a180bf0f46 0x163c62440058f8e 0x142c6a481b2817f 0x347c5f184b51a0e) (w 0x252c235808481df 0x3bc4a780d90bd2 0x3ac35480e1016e 0x70c0878bed1082)))))) (q (q (q (q (q (w 0x1424b802f0cce 0x25141b587a312ae 0x248c05085070f56 0x1e9c4a9852b0002) (w 0x344c4d18bf4810b 0x1b844a88c41129e 0x1f4456c84110d52 0x210445a844d11be)) (q (w 0xbc2f680b70cfa 0x125c00280011246 0x1e8c4ab879d12b2 0x1eac4a2836b01b6) (w 0x1e9c4a9852b0a0e 0x347a042c0850502 0x21450f40d98992 0x18fc04740858f46))) (q (q (w 0x2163d18507010a 0x23e4df8795143d 0x112206dc6830b1d 0x104406d89510dc6) (w 0x256401787c508de 0x143ce87a312ae 0x1eac4a2836b092e 0x2144a387a712a6)) (q (w 0x12d4595895081df 0x332c2c88ca70cfe 0x345403f867715d6 0x24e436f88ad143e) (w 0x251c3ad894f01de 0x4491802f010a 0x254c3d5894512b2 0x1e743d387a312ae)))) (q (q (q (w 0x39343e9407f892e 0x23c2c883971482 0x287c2a28d150b1a 0x203400f82a8810b) (w 0x1dbc3dc8a751516 0x1c2c1ab84210846 0xd6c16488bf0892 0x121c50e40ef805e)) (q (w 0x2f2c1cd8495001a 0x1b8437189510d06 0x2146cd40f592a6 0x4491833901de) (w 0x255c4a987ab128a 0x287c07a807f11ca 0x1e8c3ce8959129e 0x21624b80050f4e))) (q (q (w 0x1dfc6b08d7d08dd 0x1e8c3d38005092e 0x11241568cfa81df 0x25640178411019e) (w 0x255c4a987ab128a 0x143ce87a70f46 0x1a9c1708a9081ef 0x121c5128351069e)) (q (w 0x3dc23782270562 0x23944a980ef0cfe 0x256450f80f500fe 0x1e9c06d89510f46) (w 0x3be24b80050f3a 0x229412b856d0ccd 0xe6c2bb88290822 0x35fc075846f03aa))))) (q (q (q (q (w 0x2cc06080b9001a 0x3d4042893901de 0x1e8c3d5802f143e 0x143ce87a712b2) (w 0x253c03f88e5092e 0x163d189570eb6 0x209203fc0070ca9 0x49458d40858946)) (q (w 0x169c1e58db1029a 0x211c53e870a8167 0x26f2075cd5906b6 0x9c44df40ef94ca) (w 0x190432280ef01eb 0x4a451a40ef92ae 0x1dcc07bc72914b6 0x41663089be81f3))) (q (q (w 0x40a092cd07162e 0x14a44a988e50702 0x2d7433541378a4e 0x23720a2c02f026e) (w 0x5144a6863d0f46 0x129c4a3807500de 0x2414510800d08d6 0x12d42508125144e)) (q (w 0x20ec58b84690c42 0xefc68388b90c36 0x1a1407c8729151e 0x17ac3ce88dc824b) (w 0x26fa0a2c2f71a0e 0x161430184a50d42 0xcc482814505ee 0x186c0f4845502ca)))) (q (q (q (w 0x52668385c701f2 0x5244ac89e31411 0x2abc48a81ab1246 0x53c0178be30c36) (w 0x25342e48d070b8e 0x52607c8905028a 0x29940068d210249 0x341c58b8c61144e)) (q (w 0x56e07c8729151e 0x4040818cdb0519 0x171c576802b1cea 0x8ac116814f012a) (w 0x7944e18923005e 0x1e0c2e486691116 0x115427c8501144e 0x6ac0ed81e90cc6))) (q (q (w 0x341c01788dd02b6 0x188433280f9077e 0x53c115415d90f2 0x191444b8d250ffe) (w 0x5144a6815d0cd2 0x11544918a270b92 0x341c01781e903ca 0x4920aec62101f2)) (q (w 0x2b8c01a86a101de 0x56c46e8a350952 0x26a092cd0710f2 0x56c092800d145a) (w 0x21e407c8729151e 0x26c0d5815c8137 0x13dc09b8b5e8137 0x27ec2348947129a))))))))) (q (q (q (q (q (q (q (q (w 0xac2e482f7028a 0x14bc513847d0906 0x12d40f4846b08aa 0x26c530861b0292) (w 0x341c01783bf01f2 0x18cc2938c3c8057 0x1e643d0895912a6 0x248c01786650c06)) (q (w 0x1ea43b189448137 0x1f1c0178b2b12a6 0x1fe44e188a71082 0x25342f5802f0456) (w 0x171c0a781650136 0x251c4a88685090e 0x118c23384c30992 0x298425a802b0cfe))) (q (q (w 0x2454513861b0356 0x341c557892317c6 0x2a1c28f8b608137 0x186c0d58683164a) (w 0x1e6c5048958824b 0x9a44e189531116 0x7344a389391b3a 0x53c0928685099e)) (q (w 0x14bc530802b005e 0x248c5f189150b92 0x2bac4a68d07155e 0x226209bca270136) (w 0x2c9450389391b36 0x171c576846b128e 0x2abc491809b026e 0x6ac53084b5005e)))) (q (q (q (w 0x341c571852f0c36 0x41626481048137 0x341c2e384870d0a 0x4de5138a610056) (w 0x2b8c53087cb0209 0x341c09b8035144e 0x251c3d087ee820b 0x1a140928a87036a)) (q (w 0x222c5b0851f020a 0x8ac00289c3129a 0x5940b489230632 0x172404d8137029e) (w 0xbc004852f144e 0x341c30d81ab0056 0x366c18689388137 0x251c19a8899012a))) (q (q (w 0x168423484c30992 0x2a24414846b0946 0x49c09689230b8e 0x26c0068a5103be) (w 0x186c25a81ab00f2 0x26e683802f14c2 0x30ac1fb873d0099 0x25640178943083e)) (q (w 0x24e46918684809b 0xfb46cd84871cea 0x248c4a3802f08d6 0x248c5718c3d18f6) (w 0x28340f481e5001a 0x24544e781ab009a 0x341c62b89db193a 0x1f2429386210056))))) (q (q (q (q (w 0xda44a68881112e 0xbc2e489470136 0x345718d26820b 0x40b5412583d2) (w 0x159c092875f000e 0xac0f8866301de 0x17c425283690b3e 0x4142318d250bde)) (q (w 0x2542077cd070136 0x20ec25a8b2b01ea 0x245432481db12b2 0x236c015867f01de) (w 0xda44a688811116 0x118c01785c9128e 0x3be08285ef0136 0x2cac4df868312a1))) (q (q (w 0x3d64a9867f12b2 0x192448a8e1b0629 0x225c3ff802b01ea 0x2534440888b11b6) (w 0xbc2e4894706d2 0x53c2f888fb0bde 0x26c08284631a4a 0x254c07789431a0e)) (q (w 0x30f429b892281df 0x12d44e781ab024e 0x118c692814f01de 0xbc4a98527020a) (w 0xda44a686211a0e 0x2452077c9470136 0x34943238645009a 0x4491822b029e)))) (q (q (q (w 0x1f243ff8d070356 0xda44a68669112e 0x26c31085c9005e 0x1ea40278958809b) (w 0xbc5a089150c92 0x53c6308887062a 0x250c0268a35162e 0x225c3ff89d11a0e)) (q (w 0xbc1b4894d0cd2 0x3bc04d86210b92 0x1843d48010809b 0x53c47d822b045e) (w 0x13cc51a8c61110e 0x1fac3ff89d10c2a 0xda44a68669112e 0x26c31085c9005e))) (q (q (w 0x4607780011246 0x2b8c4728d9b0d95 0x34129822d0a5e 0x273c5068b9b0356) (w 0x13400089230022 0x1ffc683894701de 0xda44a68669112e 0x26c31085c9005e)) (q (w 0x53c0b383d88023 0x18542688a35001a 0x253433488970ffe 0x18842e4802f06d2) (w 0x14bc04a80110136 0x340ef8922809b 0x20ec0d58b4d045a 0xb1404a852f009a)))))) (q (q (q (q (q (w 0x19a444b87ff1366 0x17240178369129a 0x46008809b0c42 0x78c28f8c3d1245) (w 0x1fcc0d5800d19be 0x2bd4342894d102a 0x341c0178a211742 0x289c04d86210056)) (q (w 0x1360088a89029e 0x18f43cd81c71299 0x234444589e712b2 0x2d0437087f91386) (w 0x250c49189150dba 0x34840f189a1145a 0xbc30a8127001a 0x53c513809b0c42))) (q (q (w 0x4402689471512 0x1efc0ff404f9a0e 0x19a429080ab014e 0x5c44585090a1e) (w 0x2f6a030c7fb1386 0x19ac33485550bae 0x1652077c88b119e 0x256407780e11276)) (q (w 0x250c5a089150c92 0x1846ce89390b16 0x11ac04d8621005e 0x123c4a386c7029e) (w 0x13448286830916 0x57c47d810b096a 0xac00681671246 0x13545cf88290e7a)))) (q (q (q (w 0x289c544804f1076 0x1e22030cd070022 0x2d0420f87f911a2 0x24bc49c858b1286) (w 0x1431e891512b2 0x248c39e8061129a 0x345cf81671052 0x13c41d84b509aa)) (q (w 0x26c3108d07005e 0x53c482846b144e 0x1344a380111512 0x254c3d08198809f) (w 0x29745a085551246 0x30ac46c88d70ffe 0x53c310802f0f12 0x253402689471512))) (q (q (w 0x315c48a841f15ea 0x1a1423d89db12b2 0x26c00889050056 0xe3c02c831480c3) (w 0x250c030873d1052 0x253462b89151a0e 0x11ec4ed895915ea 0x44482802b0d0a)) (q (w 0x215a030c04f0136 0x28b425a8075125e 0x159c491800d1736 0x1a1434d80610002) (w 0xac683802f009e 0x53c482846b144e 0x1344a380111512 0xae1e78c668023))))) (q (q (q (q (w 0x2522026c09712a5 0x13e3b0805718c2 0x172030c5270335 0x329c344409b901e) (w 0x119c500809b0902 0x2f746cd40ef80ba 0x1a8c15082b3067e 0x3f439a8cbd0d4e)) (q (w 0x149c283893906a2 0xbc44088971046 0x28bc64f833681eb 0x9b40aa80ff128a) (w 0x141c01780951b36 0xb8414940fd8a4e 0x3f435182a10682 0x208c49c846301ea))) (q (q (w 0x13f40178881112e 0x366c136808a81eb 0x383c243850d012a 0x11c3be80f508d6) (w 0x17449c804f00a2 0x15c3b089490be6 0x38429385070e0a 0x125c4a688811116)) (q (w 0x22e2e4802f009a 0x10f40808a2f0d45 0x6b4517810881eb 0x2541f6846b0d46) (w 0xd6c16440f581ea 0x9b44a289231b36 0x2343be80f50506 0x220444b850708c6)))) (q (q (q (w 0xb0207ac5c9005e 0x1bbc02f8087058e 0x3940738b73093a 0x33441ae8b430146) (w 0x29f404580f511ca 0x224441187dd01c2 0x149c44088971116 0x1440f8802f0b92)) (q (w 0x13c2708497129a 0x17cc3b2884b1272 0x13402b87611292 0x1764437405f80ba) (w 0xd7444b86a71046 0x254472865f19a2 0xbc2e48e0b01de 0x13c2338497129a))) (q (q (w 0x1d844a4805d1272 0x2434378408b809a 0x17c448895114fa 0x22c4a385271102) (w 0x253401785c9009a 0x15c4258939092e 0x12d40678130809b 0x21945af800d1296)) (q (w 0x1a741a8846b14f2 0x1b8c4f886a715b2 0x2544344877f181a 0x29f444580e10a4e) (w 0x251c4a988811122 0x2904025405f805e 0x17c18187390856 0x149c440888b01c2))))))) (q (q (q (q (q (q (w 0x251c02e87a112a6 0x12e3cc8959005e 0x12c0608e0b00b9 0x6d430087a50522) (w 0x125c4a680510b92 0x134027846708c6 0x1844a3404b87ea 0x76025801c80bf)) (q (w 0xbc2025c62710a1 0x1cac1fb83fd0626 0x205c0258e7717a2 0x5443e48a590f7a) (w 0x22045b088971116 0x29c3d089530a4e 0x25470589470156 0x1740e08467005e))) (q (q (w 0x250c3a185f311f6 0x13c19c8923003a 0x1342e48497129a 0x23940608e0a8097) (w 0x254c2938533128e 0x1740258b3f0f42 0x253401785c90382 0x1340278467092e)) (q (w 0x1d0c00e89431246 0x147c0bc805e8097 0xbc63486f080bf 0x1c943c3850480c3) (w 0x22e4a889a90992 0x269433884b50b71 0x22c36386e30d12 0xd9c1b588e5011a)))) (q (q (q (w 0x1e944a281390832 0x23ec19c895900c2 0x1f2402886470be6 0x1e844a9888d11a2) (w 0x17c336889713a2 0xbc027804d0e86 0x17424b894d0b92 0x744a1804b1296)) (q (w 0xea451d401d8f32 0x17400e84f10d5e 0x13c028804d08c6 0x15c3a1804b1296) (w 0x24d2025c001003b 0x31e41cc404d8f42 0x2b844bc404f853e 0xc5c179405192d2))) (q (q (w 0x1861d0866a80bf 0x22e3b58a051c69 0x28e05a8a010a2d 0xd7a077c1c10c95) (w 0x2cba07ac9631642 0x15bc23440ef81de 0x1f3c0fd86891642 0x3f601686a5156e)) (q (w 0x24e207fc27d03b9 0x1d842b741019b02 0x1444b4895a820b 0xcc07e8cf480a3) (w 0x3f60958171006a 0x137401987cb19e9 0xb4003851d08ce 0x16042bd8171006a))))) (q (q (q (q (w 0x18207ec0fd0256 0x1f3c28e851f096a 0x3201ac02d006a 0x4ac50087f50412) (w 0x18607e856b0b7e 0x8bc3fd8baf12a5 0x18243418b5a8213 0x16ec2df8165137e)) (q (w 0x29d4491410b81fa 0xf944f98749128a 0x13ec2348a17079e 0x2ae404586dd0e5a) (w 0x34453589cb09a6 0x9cc04a856b1272 0x16fc095814f0216 0x34607e816500c2))) (q (q (w 0x5940688b710a39 0x34607e85bf0256 0x252c4ac86270069 0x27046a68035929a) (w 0xcc3e580610ab6 0x4ac068816b0b7e 0x1e6c01a406181fa 0x5ac6a689f9150a)) (q (w 0x1844d5812b0ab6 0x34607e85bb0b7e 0x42e4b789950cd5 0x42c4a6801312b1) (w 0x8bc28f89c31116 0x42e19c809f14d6 0x49630488050019 0x134c33580270a39)))) (q (q (q (w 0x147c00688ef1b5e 0x49449c8a6b0216 0x9fc10c40278f52 0x19ac4c289608217) (w 0x4b6577894c824b 0x270c28f888b024a 0x156c19c8dfb14d6 0x24e42b2800c824b)) (q (w 0x9e4a58027024a 0x9c5428b710a29 0x42a013c9231356 0x134c28e807100d2) (w 0x42e4f9855d001a 0x2a1428d827314d5 0x59408580270f36 0x1674095814f01a2))) (q (q (w 0x16fc03089ab0b32 0x26da013c0fd0b76 0xd2068c0fd0256 0x4ac068816b0ab6) (w 0x3224017806104b6 0x9e07e85bf004e 0x29f41178d3113d9 0x19ac44b88910ffe)) (q (w 0x2a0c324855d0572 0x1b8415082b30532 0x187436e8b210c42 0x1cc41f86871272) (w 0x133c3ec856500e2 0x2c2c28f8ab7012a 0xb471a8a01001a 0x15a455b84cf1616)))))) (q (q (q (q (q (w 0x4ac0a780271a0e 0x172013c0fd0b7e 0x18660f8035906a 0x3f40138d070d12) (w 0x34413c809a81a3 0x341c34485690b7e 0x18204dc02701fa 0x9c344809b09a2)) (q (w 0x250a030c0fd1a0e 0x35c204dc94b01de 0x213417380c707c2 0xf8415340d18d12) (w 0x178406882b7018e 0x42e42682b681a3 0x35c2092c03302de 0x49404d890106f6))) (q (q (w 0x1ec03c80ff0216 0x2a1405a851d096a 0xcc0b588c501a2 0x248c2ad814f0bc2) (w 0x119c01386890256 0x16fc4d585990b3a 0xd403080fd0b76 0xd601380fd0d12)) (q (w 0x216c166891f053d 0xf8453d8a7f01ea 0x26e4e481d7018e 0x34615088fd11c9) (w 0x1fec21b8a7d0e11 0x254039822f081a 0x34435180f50d4e 0x213439989f50e92)))) (q (q (q (w 0x272428f809b1272 0x75c07f856b0116 0xd4095800702d6 0x16fc03080271246) (w 0x42e0a780fd0b76 0x1b8c4a685330211 0x1e641ae809f12b2 0x26fc4a989511272)) (q (w 0x3fc08588e5100a 0x248c013814f03ae 0x3f42df856b0116 0xd4095800702d6) (w 0x2534445887c81ff 0x1e641178a811386 0x23944df8953013e 0x822084c8051272))) (q (q (w 0x1ccc207410b9402 0x1ec2558c85024b 0x4c64e4851d06be 0x31c03981251099) (w 0x2bf2092c131000e 0x42c084812500e2 0x1842dd814f01fe 0xd42b5808b1246)) (q (w 0x200a07fc0fd0b7e 0x15ac53b814d078e 0x874036840c8213 0x1d24068410b83ae) (w 0x293c4a240d19272 0x104406880f5012a 0x1ccc4fa87490216 0x272404d8939109a))))) (q (q (q (q (w 0x15ac04581d7000e 0x25146ad88e48137 0x34649c8411085a 0x34410e806d0815) (w 0x26e0eb809b100a 0x42404d8a0106e9 0x53c07f8183030a 0x18401385bf0b76)) (q (w 0x3f401a856b1246 0x26e095800702d6 0x22413e8aa91975 0x34650080b50146) (w 0x1fc03d87330819 0x21fc3cc89bf15b6 0x146c27c8659086e 0x1fe0eb856b000e))) (q (q (w 0x23944a9887d1299 0x3fe4e1888b01eb 0x34403f8095045e 0x1fe310856b0116) (w 0x196c26384f90a29 0x1840a7809b00fe 0x16fc01a856b1246 0x4ac003816b01fa)) (q (w 0x250c4c2894a80ff 0x1844a5409b8ab6 0x267449f865281a3 0x1c3c1ae88e48213) (w 0xa8443786a712a6 0x42e56d809504be 0x189c08589c112b1 0x7e413c89390212)))) (q (q (q (w 0x3bc3fd84b514fa 0x12d40514109965e 0x3444a180ef0212 0x26c2b5808b0ab6) (w 0x184491803500fe 0x53c07e85bf004e 0x252c3cc812c806b 0x26c01a851f011e)) (q (w 0x16ec030892300fe 0x11a201ac14f01fa 0x28c263806f1552 0xd203fca01016a) (w 0xb42a94035805e 0x1842df812b001a 0x9e07e8035004e 0x146c1c584970ad5))) (q (q (w 0x9c07e85bf18aa 0xe2c02b856a806b 0x3f42df87a3072e 0xa9a030c035004e) (w 0x15ac34487a314ae 0x146c03d838b0a86 0x1842b280c704f2 0x16fc0138035000e)) (q (w 0x1f7a013c00101fa 0x20bc4bc403589a2 0x25bc4b9897512b6 0x19b443d85b680c3) (w 0x23e16b89568117 0x26e56c88931add 0x26a051c53d19e9 0x179c4fe409b8a66)))))))) (q (q (q (q (q (w 0x13a44ac40d18b7a 0xbc4a6894b1286 0x1b473640ef9246 0x42612b882881fb) (w 0x119c323857f001d 0x8b40fa80868217 0x21e3ed87fd01ca 0x21c41081bd067d)) (q (w 0x216423087d5113e 0x1c3438786e70dca 0x21e1ae825d0b12 0x7c08985b30029) (w 0xcfc117822d01ce 0x208c3ff87dd02ea 0x197c3358087117e 0x1a44154401586ba))) (q (q (w 0x44c15f87bd1022 0x8b4073870f003e 0x1f7453e833f045e 0x225c44888230ffe) (w 0x39200ac35d002a 0x135c02d88210fb6 0x541ae82eb1466 0x9c7014015812a)) (q (w 0x21e630805b9742 0x3345b4871b150d 0x39e15787ca81cb 0x203a092c5eb00b5) (w 0x4ae341805b05ee 0x4b6066848313f9 0x291c37d8907053d 0x36e34180db0606)))) (q (q (q (w 0xd32098c88b0cd1 0x1fc402d413786f2 0x51604a8a748273 0x120402d85e313f9) (w 0x11942bd89248293 0x1e8c3388a1d0bc2 0x1c3e586830f4e 0x17820a6c79d0012)) (q (w 0x1e9c3ce86711ada 0x5343418b5b0f96 0x1b641a2851a82ab 0x11444fb84d90f1a) (w 0x1b14638846308ca 0x1e9c3d1879d1ada 0x2d6c3e58cbf05a6 0x5360aa814d0d06))) (q (q (w 0x15ec3ce87a31249 0x11e423d84d90016 0x1a0c4ea823308d2 0x134c4ec4155829a) (w 0x33bc3628037001a 0x1e9c34187030532 0x8cc65a85710ad6 0x554232814d13aa)) (q (w 0x1ac20adc7a30d06 0x1c0c14c86c5017e 0x11944ea8cb50f4e 0x56c3d1868302aa) (w 0xd2c14c8c2e817f 0x144c3d387031a5e 0x32d405f800b09b2 0x11940a689d50466))))) (q (q (q (q (w 0x1e743d1868302aa 0x55623c8c86817f 0x121c0adc5770019 0x118c3d189251866) (w 0x5343418155173a 0x2fc689807b0f3a 0xbe40278b6e82ab 0x23e400687a30722)) (q (w 0x2e743d38513090a 0x55423284671112 0x5343418d1300f6 0x1e9c228404f817e) (w 0x1b4c3ce846702ab 0x31220aec0bf009e 0x5861ce86830536 0x5860b08c7f0d89))) (q (q (w 0xc1c0b08c4b0eed 0x121c2bb800d1ada 0x1bd43d189251866 0x1e740a6868308d2) (w 0x58e0ae80bf009e 0x1b4c3ce846302a9 0x1d5a0aac0bf009e 0xd14159829b0f46)) (q (w 0x12044fb84850f3a 0x5540b188190d06 0x2fc02786d3029a 0x1afc3ab416582ba) (w 0x30c67741678536 0x5944fb869f02ce 0x11a40b18c5f0902 0x13c194815d02aa)))) (q (q (q (w 0x1a0c0a680bf0f3a 0x29c0df822c809f 0x5360a88d1c817f 0x11d209bc2ad026d) (w 0x44c010849100ca 0xf6c13483ed167e 0x112a010c527015a 0x8b2032c22b138a)) (q (w 0x39c46b94155934e 0x7aa0aecbd3099e 0xad20b1c61d06da 0x59649c8a0711e2) (w 0x8aa0b3c28d1cad 0x295449c41698f22 0x5fe35f8a6282eb 0x23fc474824b124d))) (q (q (w 0xddc49c418384a2 0x206c3f08784830b 0x2d5413841878c4e 0x22c20c6c6831512) (w 0x56a0c7c46904e2 0xe9a0adc5c31876 0x64e4a6894b15de 0x9043f4823d13e5)) (q (w 0x344c25a87a90326 0x1e6c0278a1d0dea 0x156c683877d143a 0x32fc3e585c70052) (w 0x228c24a85c904e2 0x1a0c0038c3b090e 0x53 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,159),(1,5821333838919515698717910129434638),(2,1843357),(7,995415378846400626),(8,14698602610),(9,2535541388330094334811160543748113),(10,2900664380113412069922025073008657),(11,3481935),(13,58034269075629479643529248),(14,14563917939),(16,18777475346039407842518329999451488287),(17,1581152),(19,14161666199),(20,8671010164364979265650),(21,11806749441829015871520),(23,33),(26,986402128183541899),(29,98416693690502),(30,1842004685268148230),(31,11806479192865420779552),(32,76473229100774268458852466),(33,309519165923762285324668370958),(34,1747432393037717551),(35,1080987069898670224),(37,1777779),(38,1121519466343170129),(39,1058472921126355058),(40,1135012671697158205),(43,2031731),(44,4612122900030191558685),(45,127008090284239),(46,1884275),(47,10994750418568285085706),(48,41875550224953371713215495445632253981),(50,19647258430245742634549270),(51,309517350985362219609727647761),(53,7969961830324536705174),(63,64080706283422559432220811),(64,129205167022126),(65,41875550120954922363425529164624166942),(66,127008157278374),(67,1121523315238363340),(69,240186967199498103152342990870),(71,74957570217160815872958496),(75,1974387),(76,309514329630138468605683433504),(77,309519165923789312967666040849),(78,37782879903088132489469969),(81,15436832979),(82,1823983689688825871),(87,23575750664013640577925126),(88,136353938530439),(89,1103506163989913714),(91,1022603762376443580140264611857),(94,9187537021627946123378),(95,10551947481160811274251),(97,616562451916671906465533198450),(100,10551893412126692392977),(101,532377691032703401500782886926),(103,103916399558813),(104,8006855315719552426126),(106,581900130816564151434351984796),(107,8892285521559649763471),(108,8670960626971792859293),(109,8855495628299160641650),(110,309519165923712737481155018784),(111,19647258394225192422604814),(112,3383631),(113,2892111),(114,1085494517682266247),(115,8671010155020405497970),(116,968387733029593223),(117,34156139369243294849949728),(118,639573273856057387),(119,76170591758953643837620246),(121,1753209),(122,12987588814957059997728),(123,1017933926738583666),(124,1017933926738903154),(126,9298240006266356342923),(127,10589512085374818287648),(128,932341891030114350),(130,120410819158103),(132,76171477175660780352585842),(133,66801084584032741841150098),(135,41210408780404306781052505768040062990),(136,842266599142613106),(140,777460801270952862130324717608),(141,896344759624742151614636867626),(143,534854176828936409132123234440),(146,1121523315909517519),(149,8671010164368804790386),(150,8006855318471955570823),(152,1855536378965327904),(153,37783359374302366711218200),(154,1824007878944710662),(155,1085494515534733454),(156,1040453024387555530),(157,1364634672860545038),(158,7637740264971633303691),(159,1058459725644292241),(160,102816485294234),(162,43221496380180544797007894),(164,1040455223410811022),(165,240186664709775253519741476889),(166,1841989291702673418),(170,19647110820264355939172366),(173,8523368657780892319858),(174,76171182131347190535807111),(176,41210936229538909770666637678907375730),(177,66499000662538279307149450),(178,8671005645371652227118),(179,304927564827138246954231443308949397389448),(180,18136064199188913963876374),(182,1098981675721973874),(183,842269347921617011),(186,9187537021624724111406),(188,8523382168583667310797),(189,14020088509750529499165),(190,1843312),(191,9187537021624724537458),(192,623994323613861535828511416337),(193,864778000075456545),(194,97318121644078),(195,37783211994024354503131168),(196,8302025743848803926161),(197,7464223873909382567510261274902572),(198,76473229100791863664885874),(199,71032915266511999635472498),(200,986394433816969373),(205,2039920),(216,8043618172539943247899),(218,1117015867454496920),(219,100953275899579284265820174),(226,105563720744993),(228,1058448728715903022),(232,571995099381985655736910594162),(234,990912325082046578),(240,309519165923766780676683456544),(247,8338896712343852466290),(249,2072790),(251,3416411),(253,113813212414094),(254,37782510941182860168790047),(255,1837521980254421017),(258,309512515282083774287235506190),(262,4206258514807447158802),(271,66497783073830679860101260),(275,1040428282691068039),(276,968388282987126926),(280,15200626076826045120544),(281,1058472919582457970),(284,1837521980254511180),(290,72544182955744959367077919),(292,309519165923789306921090277405),(299,1135043461982617789),(300,279803768244540444497489870862),(301,2072691),(304,1581171),(305,94905288935630121780789279),(306,24181431311140196295327761),(307,14508844018487257410486286),(308,279803768576604364068803043350),(309,113809185431598),(311,123155905781789),(312,1058472920589369458),(315,6936818041063652671602),(316,932356186829086859),(323,34154552733070276633559054),(331,222104838832168),(337,1085481321395085451),(339,1035924132972314758),(341,792729753027223687),(349,2312459644815663563120083462258719),(356,130868618266211813188427790),(357,36271648864101102483046444),(359,124836680667673518697349151),(363,36574175444396339576037408),(369,1058472916428152946),(372,1884353),(380,614090803705735664516096958635),(388,8707921672960638042284),(391,37222603098597377640277616519279640711),(394,30),(398,1085463728604979342),(399,106114953126063),(400,968391028141899890),(401,97318390079534),(403,103915594293390),(411,279805884528870633537433624608),(413,11142342363015744405542),(417,1040430481714544807),(419,96768433111086),(420,8523413693780991525032),(428,75264635128894884081279129),(433,124807925784691),(434,8892371096552592826482),(436,1013431426891849943),(439,106115422871725),(440,1058442131310518411),(450,8670983144970466771151),(451,136901614207129),(452,96768768565387),(453,123709286916303),(456,99517816004722),(459,7674777888649368551563),(461,1117016964952383602),(466,623994324019910590635405590667),(467,29319845736440270149992480),(471,869297544567799922),(473,7707625170669437038695704552898632),(474,71032435525044950306791539),(475,128150416794022560659816468),(476,102816753819818),(478,106109382402139),(481,7969808679346279465096),(482,1135043461982617785),(486,1103511113872875695),(489,8855419042361449373723),(494,73753072219680453824766066),(501,136352328261784),(503,71032472544653680582041734),(505,309519165923793816569373777949),(509,6936818041062712983666),(525,309519165923766794971609792538),(526,309520072839559989372977274906),(532,581900130225930512271197724686),(547,96718677764131256539545629),(554,8338914712448710787186),(559,1139513522008596634),(566,1121520564580032626),(567,6936818041062914310258),(569,7453326847636038066222),(582,8486466158039661658246),(585,1040428282355720238),(587,1843315),(589,113809051148334),(591,103366643761299),(598,623995533130323776481479319666),(600,136355549880457),(605,10551947455322220896270),(606,309519165923789298674753200160),(607,1139531114798792861),(608,817074581993870206836018864138),(621,130305953980587),(625,32039854998553744164143110),(626,579421832554398342737652990090),(627,1630361895557537869),(628,309514329630138465305336471574),(629,932341341542989970),(631,1040448076048335047),(658,123323420671523352985853984),(663,986406525491798130),(668,1974502),(669,85221950218374),(671,1085494515534741673),(681,8634058125027579117706),(682,12987016787981905813536),(683,1139531114798727325),(684,15089945594790528114737),(686,1008893188419747873),(687,623994323982787374919075618842),(689,8080619771267340386438),(693,118211795902578),(694,118211795427475),(695,120410819158130),(696,117112149532786),(697,34155991763780352531103776),(699,118211661160562),(700,120410684416114),(702,8080637785666051260531),(705,1121511768352768114),(707,1013431426891784399),(711,9298240006267967332527),(712,1040449725382910154),(713,1085496717980688557),(724,73752592536779443454320793),(726,1053963273782313099),(727,871610736541905742518072639502),(741,534852967607865303783185719431),(742,279807093454649707523289243680),(745,1117015863091470423),(752,972895730300936330),(765,15101272217),(766,136903761952921),(774,7708172341677700124820318760296474),(775,1139531115805499549),(776,132503030800430),(791,869297544567668850),(807,8523382168583801094294),(811,7969961829223145652376),(814,1121523314097250473),(816,264946977058585738679398121486),(819,136352327991353),(823,240188176272882659873069162527),(824,1080990919330308294),(828,9298023808193931870364),(829,9298023808193931911324),(833,129208120270962),(835,15436898419),(836,15705333875),(856,1017928976990093426),(858,70730204160228680669446282),(859,23878056036510077672480790),(864,1058448727910498350),(868,542281211494560396289652293646),(869,1085458779393343534),(872,8523368657782637453447),(877,8670987641972487217325),(879,15975173127648921772049),(884,1032479775902164654429017956383),(885,1044962121572802695),(889,708172432527603088907829780506),(891,8080642274973436698738),(893,1139539913509134509),(894,72543814295617704243101838),(896,1135037413930401981),(899,968387729405624455),(905,1135036313881682090),(908,542281209391555010140188172302),(911,116010557792371),(915,1040449725315334286),(916,1017933926738837618),(918,134705409843314),(919,134705409581170),(920,132503232192558),(921,124808731189362),(922,127006882013353),(923,134155586650226),(925,1017931725836279922),(927,1058470171138973835),(928,136349642924089),(929,1753203),(930,27506087995559712257204238),(931,1040455772629491847),(932,1080969473349263407),(933,8302021239695461113970),(934,136905641074802),(935,136905640812658),(936,139104664330354),(937,1139534962686836850),(938,136355885244595),(943,70730241089747271422132338),(954,1020099166546597742856454406176),(955,9298276030114096889970),(959,1040455773166362759),(969,1085494518957334663),(983,1058448726903808046),(984,986391134678147211),(986,71032730763038616022532234),(987,842269349062525062),(989,8117553798958432731270),(991,224851335921670),(992,224853617901608),(993,309519467786282299260091490318),(994,9150666051477992497287),(995,1843324),(996,3547451),(997,1058472919313989746),(1001,70729060313450380912541810),(1004,1058470171944542347),(1007,986402131404865678),(1009,106115288629401),(1010,1135043461982658749),(1014,1040450275608043655),(1019,1058448728514576526),(1023,3547423),(1025,103366643826827),(1026,1035941726299480203),(1027,118761685377159),(1028,8633859946850014077069),(1029,534855082268526168386226962446),(1030,3186983),(1033,3350823),(1037,12987070831177367224352),(1039,963857192078991494),(1041,3547439),(1044,134154512908402),(1048,309519165923789306371334471709),(1049,79724190720046),(1050,1040455773166624934),(1051,3416379),(1053,986406529451376754),(1054,1418702609883955260),(1058,1040449725651321031),(1065,27808651527870649867649038),(1066,8634062628076712738963),(1067,93469629595694),(1068,224306009833544),(1070,75262532168530987465097330),(1071,7342856270845887489854323978526750),(1072,1558361475721682970),(1073,8117553798412234236019),(1076,299615645461887276137289482254),(1079,1044962121573064870),(1082,106390084321065885076414496),(1083,8523382166934332252302),(1087,9334894770645156020338),(1088,12987016787981637378080),(1089,3514715),(1091,119311441690777),(1092,124259109585010),(1095,76171182131347188388020378),(1097,3023201),(1098,24181431311140196295327758),(1102,1040445325121503367),(1104,36271648864107700828045351),(1105,127008760782983),(1107,3416427),(1108,32342381650910976496230442),(1111,79724190687278),(1116,1017933926604423282),(1117,70730683825120790760251596),(1120,1058460275534078091),(1122,8634058125577939419334),(1123,8634058129426230091926),(1124,1842040971433844776),(1125,4612172457219889520669),(1126,26297235985448724523532298),(1128,3416445),(1129,623994322211665750065668292640),(1130,37782916774041237999403034),(1133,3383659),(1137,12322888959833724805134),(1139,104576031409769848825667615),(1141,1288108110657085466),(1144,1058448728514699406),(1145,65893393987035604224016527),(1147,12322780866295170981919),(1148,8670811986191574941810),(1152,1008911880251736097),(1153,1117015867252736089),(1155,1040455770481967273),(1156,9150621011629736509529),(1157,96767426256942),(1158,111225787599529898595065903),(1159,9298212975317508284491),(1160,127008760848519),(1163,1058449279075696686),(1164,792357796324581029851909455904),(1166,842268247806033966),(1167,1080969475833340048),(1168,76171477238713925323776114),(1170,76171477279255118197964914),(1172,279803768724232379098615513114),(1175,23879015370789649801011222),(1178,1080987069696835665),(1181,12322934001327489499206),(1182,554655172533157426116802183201),(1194,1860106499046129690),(1198,9298167922280885215325),(1202,539789007449265794708884676622),(1203,927828394523099279),(1208,455612715245090992391564951686),(1211,39881586512057762335782982190780121114),(1213,1008911880251703329),(1214,39881018525342561399556333858569052186),(1215,86867928424477),(1216,1058470170803470504),(1217,8855364983772758269967),(1220,279803768724178316658479456278),(1221,9150666051479267565703),(1222,8855301933380122583070),(1225,1589876225336541216),(1228,72846340961464289745772680),(1231,8855365002463449587776),(1238,119859249930267),(1239,128104447197230),(1240,9150666051479267647654),(1241,14832836817),(1242,113813011112078),(1244,113808983597131),(1245,1058448728111824942),(1247,2031846),(1248,2072806),(1249,3383583),(1254,1058459725644046478),(1255,8154429267762761384050),(1256,3547457),(1258,129207784546474),(1259,927828394320977935),(1262,3383599),(1263,12986944725439260139551),(1266,1139534964968824946),(1269,1121520566459342962),(1271,777500097263769101223275757627),(1272,34156139369260888915304480),(1273,1008911880251637793),(1274,869297544366366874),(1275,9003029041347177382002),(1279,96218408665131),(1280,116562259992721),(1281,71334740879533037279838348),(1285,11806425149669892284448),(1286,986399381619105906),(1287,131945757810735),(1288,2031703),(1289,2072663),(1290,12322934001327489499150),(1292,7600923336362504347663),(1293,10551947470165694996494),(1294,74962256311735308865028210),(1295,2031830),(1297,17531121683048928624328710),(1298,1044962120431952007),(1299,986407080079450226),(1300,1013423728900579470),(1301,1121511768487010418),(1302,986406527370879090),(1306,986406526230118514),(1307,846779546095444138),(1308,128105185640615),(1309,120407060603014),(1311,136354475982937),(1312,102814874558598),(1313,990912328437547147),(1314,14508844000472858901004302),(1315,1139534963089514610),(1316,1017933924859535474),(1318,8338910223695174844530),(1319,19647258394216945615552526),(1320,990912327095312498),(1321,127007083249801),(1323,74962256293718162583183475),(1324,3383643),(1325,124255217016946),(1326,3514721),(1327,1589806406616612896),(1328,990912328974811250),(1329,1058473471284396146),(1330,69823546729544850863652978),(1331,846779546363838579),(1332,1085494517078286505),(1334,101716571013289),(1335,842266599142604915),(1336,981904029939548275),(1337,1121520566325100658),(1338,19647110820264355939139598),(1339,116560246309013),(1341,932347939015483531),(1342,3481969),(1344,1135030266030686301),(1346,1080987070167130256),(1347,1040445877024571527),(1348,986407080079573106),(1349,19647110820272602746191886),(1350,1950152650922614810),(1351,102816350888050),(1352,34156139382775536758947882),(1353,104579868404599722252656671),(1354,8634062630277010899082),(1355,37783396411922745173442592),(1356,34155733468823776722993184),(1357,986406530055766216),(1359,102816485187731),(1363,32340684347767820887670790),(1365,19647258394225192691040270),(1368,132505379938511),(1370,129207784136843),(1372,129207784038539),(1374,1139531116342493384),(1375,986406529451647123),(1378,96218677321870),(1380,1843287),(1383,7416487435123968778406),(1385,14020088508102268911676),(1388,13577366650333239574576),(1389,1040449725315760270),(1390,12322906976431257542670),(1393,118211594215559),(1395,968388282987135177),(1402,123709890977992),(1404,977398780709625990),(1414,118211594494102),(1415,79167991570447),(1418,1135043461982658740),(1419,120410617782426),(1421,124258908258418),(1422,27808651491856696322809878),(1425,1121520016703504534),(1426,8634067138824709456076),(1427,11806479192865420607517),(1429,13356005721448725102666),(1431,10551947470165694996502),(1437,134702725243050),(1439,29319698112917294823981070),(1441,34156139337730741036646417),(1443,1040449725517127830),(1444,12765709902292852490266),(1445,1013413832088191132),(1446,114363102093451),(1448,29319845736440270149648410),(1450,1139539913509396685),(1452,7969961829221736317074),(1453,1040455772025503878),(1456,29319698112917294823981078),(1458,12987052816778052313120),(1461,1040455770549117063),(1466,118761685926023),(1467,114363102478471),(1468,968389382498762887),(1469,96768768532615),(1470,34156139369260889183813712),(1476,8560329705974331457736),(1480,1058466873409683661),(1484,29319698112943135964528654),(1485,986403780672577675),(1487,98416425255046),(1493,104576695564619044209549341),(1494,15680295474736128606282),(1496,1630427866926506058),(1502,34156139261156903793066016),(1519,8670956117324985417866),(1523,1117024664621359272),(1525,118207567044691),(1526,34155991687204313848217632),(1527,711653963477475462),(1532,103915929870504),(1542,1121523315976298665),(1546,1121523315976626377),(1552,1040449725516685447),(1562,127008761258150),(1565,1040450275608019079),(1566,29319845686869884500394006),(1569,118207768879242),(1570,986399382491603098),(1572,1044962122310992040),(1574,1058452027854921882),(1579,121510733349021),(1580,37782916796570231252451357),(1583,1085496717980852429),(1584,136903762043084),(1585,1121523315976560841),(1587,11806479192865622130720),(1588,11806479192865622065184),(1589,162179173138438),(1591,869297544030929050),(1592,1117024664621293736),(1595,98967926202513),(1601,8634098642579275219111),(1602,1044962122311327951),(1605,113809252556943),(1606,76473708738656327737770163),(1607,1589839395723903036),(1610,1842034374364004401),(1611,4206114382025037512722),(1612,896308694488260742),(1622,1117015867454570701),(1623,131955220553809),(1626,1062978720179241074),(1627,113252852031503),(1631,1058473471284658290),(1632,1040445326933483655),(1633,1044962121035858055),(1636,1040449725315375251),(1637,9150666051479267909830),(1641,4612122915974116933661),(1646,309519165923789313519502458912),(1648,1117024664621359281),(1649,13356005721448725102634),(1652,68613440138143526198296711),(1654,2039904),(1655,9150666051479267508390),(1657,134155586912370),(1658,1884374),(1660,96768164479022),(1661,747675611052908593),(1662,9298240006267967209642),(1663,8671005660219421343883),(1664,8634098664021563957402),(1665,13355924648408021327914),(1667,120410953375858),(1668,8043492070650799120522),(1669,7600770212331275804806),(1670,851283140420542555),(1673,1062978720179503218),(1674,16644694215),(1675,65893947393870761792094364),(1679,990912328102273181),(1680,1058466323049701515),(1685,16980295769),(1686,842270998598623371),(1689,1040437628540108969),(1690,8080516174183870578843),(1691,1139513522210095258),(1694,846779546028318867),(1700,117658348617751),(1703,1837537373954220104),(1709,2398346971400487747601),(1710,2398328957001978265617),(1711,1058470171944280203),(1716,1040445877024596103),(1727,842271545871089778),(1730,792727003308638254),(1731,932341341543014539),(1734,842268248410013742),(1738,102816485367922),(1739,14942272553111431372815),(1741,113260301246479),(1742,10551893420373096783894),(1744,3172948079714691530758),(1747,1062978719373934731),(1748,279807093454708262015361998880),(1749,37783211944481459865616416),(1750,34155991763780352463994912),(1755,309517351944682983435171766286),(1757,981871590655615111),(1758,53198971783200660266270860),(1767,9335110971468507898056),(1769,32342344752912628957028366),(1774,74962256293718159831400582),(1777,15237573604870793191453),(1778,76171182131347190535807123),(1794,1058470170803527819),(1795,2292177233700854658721241505202207),(1803,15348200029416728420384),(1816,1139531116342124698),(1828,990912328303599755),(1844,460557220555862572927285731360),(1847,534854175943384603354314457224),(1849,69291121041790809157195973726378098714),(1850,113259361591311),(1851,12765561280206010277919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573637 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c17c83430611 0x118c3cd82f88327 0x254c54c8946832b 0xb6c0cf8241129a) (w 0x65414f86bb05ba 0x48c235819314c6 0x1cec58d85c70722 0x340da85c90aee)) (q (w 0x1314266879902b6 0x275437c8d13096a 0x6340c7804f08c6 0x48e014868313ca) (w 0x2c2bb81ef1249 0xa6c6ee418d8d06 0x275418281610eee 0x1ac42b5818f08c6))) (q (q (w 0xa40c6800d0d06 0x63c2b585c282c3 0x38140b0418f84e2 0x1a0c37a800d09ea) (w 0x586014818d031e 0x25f44eb842907a5 0x344a0c9c9350e92 0x634006807b02c2)) (q (w 0x1a0c0c789d50052 0x24f40c9892280f7 0xb34168823f0206 0x13c14f87a502fe) (w 0x40e3418ab9156a 0x5864b2885312bd 0x58450c80eb1305 0x2a040e280510362)))) (q (q (q (w 0x1a9c11f821f1246 0x1e943a78c490e6e 0x1ac42ad81030536 0x24e437086f509f6) (w 0xc1c39389cf0dae 0x1b4266830505fe 0xb840058ab51572 0x13c341818f13aa)) (q (w 0x2f2036c12300f6 0x1b4006815b0aee 0x1b6091802900f6 0x28b451a803b0e51) (w 0xa40c789d500da 0x1ccc2e3403b8d06 0x1b661d84870ce2 0x1ee1178d970455))) (q (q (w 0x230205ec8710b5d 0x121c3e540eb9402 0x2b6a014c0290066 0x17cc52b41038d6a) (w 0xbf4533412380b6 0xed44b3415b8866 0x1e4447416191e2 0x5fe18382330d06)) (q (w 0x113422582c30231 0x24e208cc9d10f92 0x57c2e1418d88de 0x1061838040831f) (w 0x56a0a5c24f0295 0x29c45a3415b853a 0x1dc153419380b6 0x31c2688adb000e))))) (q (q (q (q (w 0x65606384d10fbe 0xf0c6a485d30115 0x116c18f894d0bfe 0x20a0cbc9490f4a) (w 0x69c6a486f30456 0x21043bc877b1386 0x14403087ad089a 0x284c147855d122a)) (q (w 0x65c48f839d0e6e 0x14c30c88630ab6 0x11a450084f90aba 0x146428f846b136a) (w 0x7a40ec81ab1292 0x2b1400581e302e2 0x1f641c483510546 0x9e403b834f0d36))) (q (q (w 0x1c0638195091a 0x41455e405389a2 0x248a041c9490f5a 0x21044e18d490456) (w 0x17f41e14105889a 0x1e640288061020a 0x31dc1bd89010106 0x119c542813d01f6)) (q (w 0x146428f89b500a6 0x78c0b881e90356 0x76448a82a30016 0x1a6c3ec838906a2) (w 0x123413c8077069e 0x134400380c7032a 0x1460ca89491592 0x25444ac8e6912a5)))) (q (q (q (w 0x9244a64053928a 0x25444a1891512b2 0x31c02887de80c3 0x43c4a2405189a2) (w 0x248c3a484a71cde 0x19cc33a87ab072e 0x1c0b887a70f46 0x25402889390016)) (q (w 0x2bd431f802f016a 0x31452186390b0e 0x2bd42c38ae7006a 0x172041c4d11486) (w 0x134441d861d0272 0x562998014820b 0x43e47281811285 0x4e626880a30c3d))) (q (q (w 0x34543d0801512a5 0x7444a688e512a2 0x2d402889390272 0x15f4041802f006a) (w 0x134430e81050016 0x5601a80c51246 0x5403982330145 0x414005857d0c3e)) (q (w 0x4200ac4d1006a 0x1c43ec8cff0d0e 0x3e467a4035802a 0x7a4342807380ba) (w 0x157a01ac035002a 0x2af42d687a10c42 0x1e6408740838ade 0x20c43b8ab10716)))))) (q (q (q (q (q (w 0x14449c8a1f1286 0x78c0f481d90356 0x1c456d8519136a 0x5403b84d10466) (w 0x2b6c4a48761006a 0x134400a8071006a 0xd6683861a802b 0x1432028c0cd0e0d)) (q (w 0x208c070833f0d2a 0xcfa03bc8bf116a 0x1c3c348868f0276 0xc4464b407780ee) (w 0x2e418e40838586 0x2d60ff881a8147 0x1c62062c6830d61 0xc146d340cd8a4e))) (q (q (w 0x4163be8ce081f3 0xb2a087c9991271 0x113c44083ab0932 0x4e6420888b089a) (w 0x225a09dce750459 0x2ac6d0413d8592 0x5c605f8a1b165e 0x6061c8874f1051)) (q (w 0x31220cac7c51271 0x34402d41978d06 0x132c62240d18e4e 0x144c28885048333) (w 0x6865868468833b 0x6a62b5874d1051 0x24e20d6c0270b81 0x121427241b186fa)))) (q (q (q (w 0x263a0d9c0071ad2 0x246c4b6899719a6 0x70e1b98938837b 0x24e20e3c36f1271) (w 0x197449c41cb85ea 0x73e20a844c839b 0x24e20e8c98b1271 0x36c49c41dd8fee)) (q (w 0x77e2b78a7281b7 0x78e11181fd0035 0x25c20f2c0051229 0x20c44a941eb851e) (w 0x251c4a1891512a2 0x1ffc44580bc83df 0x32405080bd9386 0x2e62050c8e50a52))) (q (q (w 0x14a4064c5b10b6a 0x2820f8c8e51cea 0x7d64a38e750192 0x10644a68627152d) (w 0x250c4a2895712b2 0x1e9c4a5802f0f36 0xe0018a1a83f3 0x156c100cc43168d)) (q (w 0x6d425a80950e8a 0x22ec2c883970a36 0x80e240805b0446 0x2522104c1f912a5) (w 0x4e4387420f80b6 0x156442c41398a4e 0x1dc42ed877500ca 0x2d844e186230c4a))))) (q (q (q (q (w 0x8460e08b2f187a 0x22045b281170419 0x270c0fb888b11ce 0x5c1db420d8ff2) (w 0x43464a893b0826 0x5c442c846b022a 0x177c2ed85c517da 0x17243b687690ee2)) (q (w 0x18943118211029e 0x171a00bc5270cde 0x222c2358a591526 0x83400b88811532) (w 0x254425c866f0c4a 0x255c108814f0076 0x287c50889430a4e 0x8244a5894d128e))) (q (q (w 0x1b8c465401780ae 0x1448a879d12b2 0x252c4a389430972 0x82400b804f12a2) (w 0x2c0b5401780ae 0x6cc39380d10206 0x14cc59f41038182 0x254c37e809511ca)) (q (w 0x4364a685c91a2a 0x24e4101851f011d 0x88c4a6810d0206 0x287c02d8d1512a6) (w 0x1f1a047c94b0382 0x17ec04a8667040a 0x332c341808f0292 0x287c4a18d1500b6)))) (q (q (q (w 0x5c02b81f91296 0x19aa00bc02f128a 0x1492047c5210c62 0xf443e0810383fe) (w 0x11ec1f7410d811e 0x5c62e28c3b0b86 0x21040e788b50271 0x11e42a085148273)) (q (w 0x186c0cc8a9a839f 0x1754292419983b2 0x7660478b6510b2 0x5c0fcc011143d) (w 0xda4532401780ae 0x21da0ffc6390c76 0x15c0fc40c18182 0x57400a800c8407))) (q (q (w 0x144a6415d9bca 0x8a42344205922a 0x14449c42099402 0x5e00b89be80a3) (w 0x319c63481150105 0x20dc420826307f2 0x70420c87f91386 0x238c271850e8107)) (q (w 0x2fac40d415982b2 0x270c0fb888b0c16 0x1aa0fbc6270ff2 0x1ba44a5406b910e) (w 0x13a44dc8b1c841b 0x1e8400b42118c4e 0x85661e894c8427 0x218210bc799002d))))))) (q (q (q (q (q (q (w 0x12c44585c314b2 0x13a44a4866b029e 0x252c0e081fd0c4e 0x2534657894312b2) (w 0x254210cc213042e 0x189c20d89490076 0x254c0a7841903fa 0x88c0778959128e)) (q (w 0x1e6465789430382 0x5c10982191296 0x6dc11741c1929a 0x222c07088970ffe) (w 0x7060e0805c836f 0x106431386e91c2d 0x1e644a3895312b2 0x704109894b1286))) (q (q (w 0x22fa0e0c94d002e 0x2b41ad870f0592 0x32405e822e83fb 0x6ac41e83f6817b) (w 0x33cc30d838f0e7a 0x8e404540c99636 0x6e4112803d119a 0xfda01ec0a70156)) (q (w 0x1fe464a88370746 0x2d8411580650472 0xdac05b813880cb 0xc1436a85628117) (w 0x170404a8363069e 0x1a2406685c316ea 0x3e41b88702816f 0x11a435e86eb001a)))) (q (q (q (w 0x225c0d78a8c8273 0x13fc2aa89150dba 0x42e4a386210216 0xcc05c89ff02d1) (w 0x6ac0b88a3b029e 0x316437080f88067 0x1874019891502c6 0x15a409c84c90216)) (q (w 0x106411180b70aea 0x32bc04588e512b2 0x250c4a3804b12a6 0xce34487650d16) (w 0x155424c862d1141 0x6dc01080df0dda 0x2b40fe835b0b9a 0x59a05bc4190b56))) (q (q (w 0x2c5c02a8c570aa2 0x254093815f0c36 0x342ba80cd0b86 0x1eea02ac2231abe) (w 0x18462b8a3b0332 0x3054606877f00aa 0x239405b89390066 0x25644a98caf0116)) (q (w 0x1d944a389430096 0x1a2c10b82130382 0x1ca019c743002e 0xce0e080330d0e) (w 0x15601980110381 0x1864a381f10141 0x13c403285cb1a91 0x186459281ab1476))))) (q (q (q (q (w 0x22e1a882230c36 0x1a9c4e8802b0f01 0x16c444089f1112e 0x156c396803d00ca) (w 0x188431686310116 0x7bc3718cdd177a 0x1064030868312a2 0x250c4a9879912b2)) (q (w 0x251c6578949017a 0x155439e8c8e8057 0x186a030c621095a 0x234a045c6b105c6) (w 0xac453186a719f6 0x1840458579001a 0x256420c89531abe 0x123c5c440619286))) (q (q (w 0x1efc4f88d4f0d4e 0xf403281570b62 0x18b431880c90ab6 0x1b8c66e8bbd0c42) (w 0x256420c806112a2 0x2544a189530f32 0x366c49c80a70156 0x251c6578949017a)) (q (w 0x3b408c403d8446 0x22045de889706c2 0xac4a885c90dc6 0x2f404a803d0d06) (w 0x256420c8caf1292 0x250c4a389530f32 0xcc0e080550426 0x4467a402b802e)))) (q (q (q (w 0x3bc3d48cae807b 0x156111879f129a 0xb843df811507f9 0x1f24445834b03b2) (w 0x296404a801906f6 0x198405f88e5110a 0x189c0fb809d1692 0x12e449c879f12b2)) (q (w 0x287c01d89510576 0x1540a787a512ae 0x252c3d5894d0d16 0x1564a189ad128e) (w 0x1e84313892912a5 0x152030c55b12b2 0x15a4422405584c2 0xa7a032c5c30b8a))) (q (q (w 0x9840fc408b855e 0x1d0a02ac7a500aa 0x29e02580a180b6 0x9e400640b780aa) (w 0xc25a89391982 0x2542ad85770e8a 0x1c9c5a3894b12a2 0x287c24080110076)) (q (w 0x2dc02a868b029e 0xef433440039286 0x222c011805b0b92 0x444a58b2f1386) (w 0x2dc02a8003143e 0x9c2001c7a51286 0x2e7c58d4023995a 0xbc0014055804e)))))) (q (q (q (q (q (w 0x6b4035400385d2 0x1ae2348477110e 0x2de4a58245128d 0x5e426184f914c1) (w 0x2f61ae809a8173 0x63a001c0030629 0x1a4419f40c98aea 0x172402d890881db)) (q (w 0xac449c40ef9206 0x42e512893881f3 0x24e208ac3011271 0xab449c40c7818e) (w 0x4e653d89388233 0x24e20abc6db1271 0x2b1449c415f864e 0x59e19c8c4882c7))) (q (q (w 0x24e20b4ca691271 0x33a449c413f827e 0x5be0b7893882e3 0x24e20bcc33916b5) (w 0x29b449c4199946e 0x6be1518938835b 0x24e20dccb7b1271 0x34b449c41d99906)) (q (w 0x7c669e893883df 0xc220fecd351271 0x361c49c42178672 0x87e13c89388433) (w 0x24e2110c6f71271 0x303449c422384ee 0x8ce19c87d28453 0x24e211ac77f1271)))) (q (q (q (w 0x1b4449c4227844e 0x8e619c8808846f 0x24e211dc6eb1271 0x1cfc49c40d581aa) (w 0x8fe19c8854847b 0x24e2121c53f1271 0x1ec449c4247913a 0x92e19c83968493)) (q (w 0x24e206bc33901ad 0xaac49c424d89d6 0x9464838938849f 0xd22129c3cd1271) (w 0x2dac49c42558672 0x97e402893884bb 0x1ed2136c58f1271 0x1e4c49c42738672))) (q (q (w 0x9de43f893884eb 0x24e213cc7b71271 0xfec49c427b8e8e 0x39607289388503) (w 0x24e2095c3390255 0x4b449c4137826e 0x5860b08938825b 0x24e2141cd331271)) (q (w 0xce40cb40a38146 0x3060608938832f 0x83e2e485d1041d 0x1aa142c62b0835) (w 0x254108428d8642 0xb440b342918f86 0x59e34184b114c6 0x1702149c35b0e15))))) (q (q (q (q (w 0x1b840c542958d2e 0xa9e2b88a728547 0xa9c061815708d1 0x8f400680550076) (w 0x318c0ae817504f6 0x9cc23440558d06 0x85a005c00b054e 0x15ec14e84670e06)) (q (w 0x2c0628a4d073a 0x1e640ae8c6300aa 0x108c0c5400b8d06 0x7ec04340c38dc6) (w 0x17cc02d40c58902 0x17dc2b785a882af 0x5d643b874d0c86 0x261c47a890f04c9))) (q (q (w 0x3e4661418b926e 0x85e62b81d483f7 0x400180171245 0x23ea132c799047b) (w 0x3d40bb813f051a 0x210c4468c671036 0xa4431386e9029e 0x17467a80111296)) (q (w 0x256420c8923129a 0xc4a2894304ca 0x98c08e8e7681eb 0x643e48a59015e) (w 0x286c46c88cf05da 0x19c0418ad311aa 0x252c4d682110c4e 0x1a144a880730dc6)))) (q (q (q (w 0x254c02e850701ea 0x256420c8923129a 0xc4a2894304ca 0x264008894a8033) (w 0x23941b5853319ea 0x9944ac801904d6 0x25144a18953129a 0x66000805d0006)) (q (w 0x1e6402a4067814e 0x12d45d6883880ab 0x245462b861913de 0x20a433f838f00b2) (w 0x11943a6856f03be 0x2394299805280b3 0x302029c9530006 0x25240f1894b00b2))) (q (q (w 0x1064029826b018a 0xc4a2826512b2 0x25444a689531286 0x8f400c806700aa) (w 0x5a00cc02f062a 0xc5400c80030f46 0xc1098922802f 0x83200bc001002e)) (q (w 0x31a467a88430022 0x1743cc89590832 0x248c0178943047a 0xc4a2895306b6) (w 0x4ac0054019802e 0x5c11e8019014e 0x12f413289588017 0x250c4a2800b12a2)))))))) (q (q (q (q (q (q (q (w 0x5c4a98003005e 0x8f2005c23d19da 0x2a42005c00b0f42 0xd6c19d86910d26) (w 0x661d98668802f 0x14c42968a5d11a2 0x1c2c2b988bd116e 0x1ec08b860a80a7)) (q (w 0x4d405289c314b2 0x8c400c40558152 0x30a00cc88b119e 0x15dc0c040598756) (w 0x2e000800a80cf 0x251449180331299 0xf2019c00b0006 0x248c4a681c10056))) (q (q (w 0xcc0058003128a 0x2e01089f08007 0xcda001c0010005 0x1e8c11e40218d52) (w 0x217c49540038006 0xe01780028057 0xa019c08f0205 0x136c646403d87e2)) (q (w 0x183c25f86491c62 0x1ce00181db086e 0xa041c1910005 0x3654001408f872a) (w 0x29621880028133 0xa053c42f0005 0xc1c00140a985fa 0x2060408002815f)))) (q (q (q (w 0xa060cd7f0005 0x79c00140c383d2 0x40e0ed800281eb 0xa08bc4050005) (w 0x75c001411d8802 0x6062168002827f 0xa0c8c1d30005 0x102c00141c1880e)) (q (w 0x75e204800283a7 0xa0edc40f0005 0x45400141cb8396 0x77e5478002822b) (w 0xa0f1c3ff0005 0x10cc00141e7886a 0x836201800283d3 0xa09cc1390005))) (q (q (w 0x23e400142119006 0x8f659d80028427 0xa131ca0d0005 0x5c40014265989a) (w 0x9ce686800282e3 0xa088c1110005 0x2e6c001428d893e 0xa9e23680028523)) (q (w 0x288a0b7c16f0005 0x115400142ab807a 0x6660cc8002855b 0xa158cc6f0005) (w 0x1b04001416d82da 0xad66c680028567 0xa15bc5570005 0x348400142b98772))))) (q (q (q (q (w 0xafe23980028577 0xa160cd170005 0x7bc00142c39456 0xb1669b800283df) (w 0xa0f8c1f10005 0x2a7c00142c7948e 0xb3652480028597 0xa0fec1fd0005)) (q (w 0x247400142d194a2 0xb6e520800285ab 0xa16ece490005 0x88c001418d831a) (w 0x8ce11980028447 0xa16fcd1f0005 0x299c00142e79c0a 0x35606a800285d3))) (q (q (w 0xa176c9170005 0x217400141c98392 0x33e067800285df 0xa178c9f50005) (w 0x8fc00142f39376 0x71e0e38002847f 0xa00dc03d0035 0x1bec00142498492)) (q (w 0xbde537800285eb 0xa17cc95d0005 0x23cc00142fb8b26 0xbfe39d800285fb) (w 0xa020c0410005 0xebc00143018c5e 0x94e12980028607 0xa12fc25f0005)))) (q (q (q (w 0x1ebc001426d84da 0xc1e1cd8002860b 0xa0a0c1410005 0x9e4001427784ee) (w 0xf601e805e84f3 0xa02fc2810005 0x36c00140d981b2 0xa0655f800281b7)) (q (w 0xa0b2c1650005 0x56c00141dd83ba 0x5860b0800282b7 0xa0bfc17f0005) (w 0x188416f400388be 0x58c14f4309896a 0x50415ac2b502c7 0x93e0c2824e8617))) (q (q (w 0x341c07b89210019 0x33d402e801081ef 0xc46052829e861b 0xad201bc0370aa5) (w 0x4440a0800d0936 0xbfc0288278856b 0x93424d8036862b 0xde0e0828d0182)) (q (w 0xaaa028c05102c9 0xc1416d42ab8626 0x23ac02843059a12 0x33d44ac894b03ee) (w 0x97c18281ab1246 0x27041868081056a 0x2dd2028c05d04be 0xc540068027025a)))))) (q (q (q (q (q (w 0x97c67a89eb05fe 0x674234412d8d0a 0x1bfc0b185c5118e 0x81c0f48779004e) (w 0x2c6c52688890416 0x296c08e81ed0e6e 0x4b415382b5006e 0x97c02e80510d0a)) (q (w 0x1464e089bf061a 0x8bc0d5809503b9 0x1ccc065412d8456 0x53c0d582250392) (w 0x59457182b28197 0x8b430580950ab6 0x1ffc52c812d0196 0x189c33588971116))) (q (q (w 0x251c4ac894b0a4e 0x174136895319ea 0x32e18689c100a2 0x1b3c05581bb0555) (w 0x236c05f8add1692 0x222c3ff80e114b2 0x189c3358cdd112e 0x252c29386e30972)) (q (w 0x254c4a3895112b2 0x270402889230196 0x14e44a6802f061a 0x2ae13582d480a3) (w 0x2fe14f81e703e1 0x2a52028c00100a1 0x32e04082790aea 0x24544ac84250899)))) (q (q (q (w 0x19e2096c945000a 0x2eac4a34165800a 0x144a8891512b2 0x2a220cec8831296) (w 0x6ee0a78d490bd6 0x14602887a3137d 0x320eecb271229 0x82e07a82078186)) (q (w 0x21bc2bb8b1507b9 0xc040ec8a1f00b6 0x76618381c90f3e 0x1e3c4148577143d) (w 0x1440eb81d90f5a 0x15dc2f1810883b3 0x7643ce8a1f00b6 0x15c0eb819504f2))) (q (q (w 0x3372084c1cb00a2 0x25644a5894704e6 0x25444bf81f912a6 0xbc43d58915129a) (w 0x75c20881c90f3e 0x252c31488a883b3 0x25344a889470ebe 0x1cdc2ad867f143e)) (q (w 0xc3c789151052 0x75c08a81c90f5a 0xb84084805703b2 0x7662bc8a948007) (w 0x12e4367819d1155 0x251c3af86e31296 0x287c4a9895912a2 0x45449180030f3a))))) (q (q (q (q (w 0xb8408480570392 0x1cd40dc400383b6 0x88c50f806d090e 0x4540f180570182) (w 0xa7a036c00300a2 0x742e14109838e 0x71e6db894a833b 0x25444a381f983f2)) (q (w 0x3409c892312b2 0x7a41a3891501f2 0x44406d81e70656 0x15c185809503a6) (w 0x248a0f3c05100da 0x9340c28277016e 0x3403a8d010232 0x44424987350062))) (q (q (w 0xa7c12880db0616 0x15c001809903ce 0x1eb205bc06d00a2 0xa7c14180b702ca) (w 0x74c001809903ce 0xbc028806d00ae 0x14400e805a8007 0x25ac04e896e803b)) (q (w 0x25cc4bc88e912da 0x16c3f2882880db 0x3043cd8a1f0aee 0x15c072827900be) (w 0x2de08a800300a2 0x44609b803102d1 0x2dc08a875f143d 0x280a0b2c0570102)))) (q (q (q (w 0x1ae438887150122 0x9e407c823b0146 0xf2441485770ad6 0x4540e58051014e) (w 0x1c74078810e8147 0x119c2b6870107d6 0x9e42bb882904ae 0x1aec308811101a6)) (q (w 0x3c051829f026e 0xc028879b0f52 0x137c02b81d70396 0x59450f8081022a) (w 0x44411140a3816e 0x45402881e30182 0x28e00180570146 0x253205bc22101e5))) (q (q (w 0x25444a3894b1ba6 0x4e405b80d39246 0x32d448a80f90182 0x255c19981e9068e) (w 0xc2c14f8731012a 0x90c0e9814103b6 0xc02b87a70146 0x332450f400380a2)) (q (w 0xc0ca82790147 0x10946d540b780a2 0x252c4a28a3f129a 0x2454078c73d12b2) (w 0x63407a8cc902da 0x1e9c3cd80e504f2 0xc10680b70f52 0x2f9a05bc05100ae))))))) (q (q (q (q (q (q (w 0x289c297823b135e 0x3d413c8a1f01cb 0x3ce02b80510006 0x22d404a8cfb0e1d) (w 0x340c25c88db112a 0x25444a3894b0a4e 0x1a9c4918945129a 0x3e40e8823b0cfe)) (q (w 0x252c25c8a98821f 0x11ac4a68951128e 0x4bc2e185c70b92 0x254c0878279024e) (w 0x20400182e10356 0x1443ce879f016e 0x9e2079ca1f01e6 0x39602880f501ca))) (q (q (w 0xd44116809502e1 0x1b8c4568a910ffe 0x248c4ac895119c6 0x74411d867f0d4e) (w 0x252a087c08105c2 0x2564088c94707e6 0x254209bc9511246 0x4da088c9590222)) (q (w 0x63452d89150cfe 0x254c072810f04f2 0x204001820d0356 0x3cc02b80b700a2) (w 0x1c5c0b840e5943e 0x287c13a852f0476 0x39400180f504f2 0x8b2079c05100ae)))) (q (q (q (w 0x25644a5894d03ee 0x5c40dc80951246 0x63413a823b0e2e 0x1e9c001820d0356) (w 0x14402b80e50f36 0x254069410f81e6 0x180c14d81eb0d96 0x168458a869b078a)) (q (w 0x5b458685c30b8e 0x245452d812f0242 0x43c6dd81ed1a12 0x204001820d022a) (w 0x1e6c3d387a9016e 0x3cc028805701ca 0x34e3138130816f 0x9ba05bc0b7143d))) (q (q (w 0x3960e289150f56 0x147205bc02f016d 0xbf4160824d06c6 0xe9206ac0d5051a) (w 0x3614006832b00e2 0xbca079c051048e 0x43e24981851a16 0x4c6093812f0b8d)) (q (w 0x215c01887170215 0x4e609d8922826f 0x4ee02882470415 0x1d0a0b2c3110331) (w 0xc0c0844169846a 0x1eb2084c0510506 0x1cdc052869b1452 0x58c04c823d0382))))) (q (q (q (q (w 0x656055826b10ae 0x36140b2829d017d 0x2d8205fc0510926 0x25344b885cf1a92) (w 0x252440f81ef14ee 0x58c1f4851f150a 0x1c410c8b4d15b6 0x255c12381ab00f2)) (q (w 0x20a20b2c28f1246 0x3401b812f0f1e 0x2fc48f81650182 0x4240ca82db0f3a) (w 0x36c05b82470416 0x2fe001805100ae 0x2dc00180a31b09 0x345410f40a380a2))) (q (q (w 0xcac5a5416580f2 0x28c48f8165006e 0x65410580bf0f5a 0x424001824705b6) (w 0x14402b80db016e 0x1a6c0988a1e806f 0x2dc1a38d8514b6 0x28e001805100ae)) (q (w 0x29433f811112a5 0x26411e81c10e6e 0x24540c28323053e 0x2dc051892305b6) (w 0x36c001820b006e 0x1702052c05100ae 0x11a45f7847b0be2 0x1e5c3aa87510342)))) (q (q (q (w 0x287c023800f0a0a 0x704197832d0f3a 0x46414f815f0582 0x424051891f10ae) (w 0xb6c01b80a51a16 0x15c00180510416 0x109414240a3816e 0x25444a3894b128a)) (q (w 0x2454051895312b2 0xc0d582db0416 0x14406d80b70212 0x2c201bc057006e) (w 0x215c01886a3020a 0xdc00480f91b0a 0xde02880b70006 0x1a8c1f48105034d))) (q (q (w 0x940c1891f0e6a 0x215c457802d0062 0x64416d8d8501f2 0xc01b824101ca) (w 0x2dc02b810900a2 0x1a0c3898d84804b 0x20a2016c05105c6 0x644097891501e2)) (q (w 0x4ec060800d1992 0x1e9c0848247035e 0x15c02880250f36 0x3c201bc003016e) (w 0x245434d88290b8e 0x296c0ef8127025e 0x7f41a38d8505b6 0x943cd87a70212)))))) (q (q (q (q (q (w 0xc05b805700a2 0x11344aa88408147 0x3412482f900da 0x20a4208855b025e) (w 0x26411e89230382 0xd440d881c3053e 0x90c08481ab0146 0x943cd802d0f4e)) (q (w 0xc05b805700a2 0x4dc6c2402d806e 0xde028800901f2 0xdc01682db01c9) (w 0xe00180b7004a 0x19c435285e10e85 0x2043448051022a 0x942408742804b))) (q (q (w 0x32c3a1402580a2 0x2532016c025022a 0x25444ac894719ba 0x15e540803792a6) (w 0x75c2088025005a 0x23c16287a30596 0x1a24114829f04f2 0x72c02880030102)) (q (w 0x25343138dac804b 0x254c4ac894b128e 0x1c8420e402d86a2 0x1a240b48050811f) (w 0xbc01240a38102 0x5a413c40258146 0x94040868901ea 0x1a9c01640a380a2)))) (q (q (q (w 0x3e413d825d0d3e 0xb604086890f32 0x49c097819d0e85 0x1e8c051802d04f2) (w 0xb60018051004a 0x1240a38911033d 0x25ec4f982db070e 0x1e8c01682411202)) (q (w 0x8a414f80250f4a 0x14404081cb0d12 0x193c3a140258006 0xbdc0ed81290e3e) (w 0xb601280510282 0x1260c9812302d5 0x2060af80c70019 0x28e14f81e903a5))) (q (q (w 0x24c4495809b11c1 0x24cc49b898d125a 0x7600e87428137 0x56c17b8161053d) (w 0x1a2412880a2814b 0xb40128051014a 0x171c3a140a3803a 0x2e7c33d834706c6)) (q (w 0x724176816f0e3e 0xc3cc87a504da 0xb52052c0a3004a 0x251c1228db7012a) (w 0x25444ac894b122a 0x944058c923053e 0x1e6405180a50d12 0xb401280510006))))) (q (q (q (q (w 0x760128141003a 0xb63a18cc90091 0x3540798cc90e85 0x9402880030f32) (w 0x12600e820b05b6 0x82c02486890059 0x1d0a016c01d00a2 0xd1c6c283630262)) (q (w 0xba4087829f0656 0xb4028879904da 0x1260018025003a 0x1a2412882db0161) (w 0xb402887990092 0xc012801d0416 0x1e0403082948093 0x252c4a3894d1292))) (q (q (w 0xae43d187610096 0x6ac3cc826d04a6 0x18ac04783f280c3 0x25644a58915128e) (w 0x184491895312a2 0xb4105804905b6 0xc3cc801d0356 0xba200ec02500a2)) (q (w 0x1e941c6891f0656 0xd1c4578031039a 0x58a016c0f910ae 0x72024c0ab04d6) (w 0xc012802d005e 0x61467c401d80a2 0x6c4a5402584d6 0x252410b801b92b2)))) (q (q (q (w 0x1e943cc84790902 0x14400e8003039a 0x252c1398036805b 0x7643d1894d0822) (w 0x9e402f8441005a 0x7406d87a50f32 0xc0e5829f022a 0x7d44a6402d80a2)) (q (w 0x248c3d1893500bf 0x17c04d40619292 0x121c030408f926a 0x7340168485049e) (w 0x14400181cb053e 0x31844e78504805b 0x6b4397878115f2 0x1bfc11481cd0d7e))) (q (q (w 0x74c3cc81e9019e 0x20cc023806900ea 0x76c06080c70f46 0xda030c0510616) (w 0x18402b861d0c42 0x1e6406080c700ea 0x76c06d80030f46 0xb418581d30822)) (q (w 0x2fe202bc01d00a2 0x3e40188347039a 0xb40e9830b00ae 0x8aa016c0510006) (w 0x2a040d18d4901fe 0xa3c2c187790136 0x4bc090816d01ea 0x9413c818d103e))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c3cc81fb0902 0x46410681ab0f4a 0x7406d81170d7e 0x960288003039a) (w 0x12240478185159d 0x160c3bc85c31292 0x49c097816d01ea 0x1e943d1879904f2)) (q (w 0x73408b820d01b6 0x9402881190006 0x17c4914057803a 0x93c24389351292) (w 0xa7c0e6802500ae 0x14400187a30396 0xb6c2204025805a 0x58c03880c10382))) (q (q (w 0x91c00187a50f32 0x7a40c6405780a2 0x332429d80c480c3 0x25640bd894480d3) (w 0x1cf411687f911a2 0x3d44148a810136 0x57c0408095025e 0x1e943d18799023a)) (q (w 0x18448a81ab01b6 0x2060288003003a 0x1dec08f8d490429 0x1a6c64c89f70ef2) (w 0x26c10f851f150a 0x30c03c8b4d05f2 0x2040f8800d049a 0xa64030828f00d2)))) (q (q (q (w 0x1e64123804900ae 0x36c00187a50f46 0xb40d58051003a 0x46442b4049804a) (w 0x704060829f00e2 0x297a02bc0510882 0x62c036866b084a 0x30c17c809b12ee)) (q (w 0xcac49a81f1001a 0xc3cc83510646 0x104401b40618356 0x1840fe81991502) (w 0x1e6416d891500ae 0x36c00187a50f46 0x124012802d00a2 0x7d44bb4037803a))) (q (q (w 0x246202bc9350136 0x270c53e88410e1e 0x15c08181390ff6 0x1a9c3be88071292) (w 0xc4457810b126a 0x3e46c2885706a2 0x9402480370012 0x1e8c3cc802d0356)) (q (w 0x7406d80030f4a 0x2522012c02f00a2 0x19c2bc801b8036 0xb0c3d28799001a) (w 0xc0128141022a 0x3ec48f402d803a 0x40454380270072 0x9e07c84850936))))) (q (q (q (q (w 0x254c4a68caf01b9 0x36c4a88959128a 0x252201bc2230822 0x42c3be880700be) (w 0x89c0268031131a 0x9c01b835102e2 0x1e8c3cc8141005a 0xa9c028829b0f4a)) (q (w 0x7400180250586 0x2d44226896e805b 0x39cc2e48843037a 0x1a6c34c851d0f02) (w 0xae442b83510822 0x1c4485821105f2 0xb6c13c820b00f2 0x1e943d1879905de))) (q (q (w 0x1d3c04c82a700a2 0xb0c09781ab0ab6 0x8ac015811a8063 0x22fc45a87ff11b6) (w 0x14140a7851f0e1e 0x1df42348c3b011a 0x15ac00786a70d7a 0xc3cc89530476)) (q (w 0x89c1a8800709be 0x247c11b402b80a2 0x6c11d802b0efa 0x29c08181c105c2) (w 0x1e6414e86ff0132 0x9c0d582a70cfe 0xb0c06d802d0062 0x14400187a5004a)))) (q (q (q (w 0xafc5de402b803a 0x10944a9894d195e 0x12ca01bc959128a 0x1af423f8a53010a) (w 0x11c048850508d2 0x184c01b8351044e 0x24540f6856f0c2e 0x1c07c80270056)) (q (w 0x1e8c016812f0062 0xa7437f82c30f4a 0x36c0018799004a 0xd62003c051003a) (w 0x1c072897b014e 0x1e9401280990e9e 0x1e84001801d0f46 0x23da001c0010006))) (q (q (w 0x219c235850d0982 0x53c03182cf0b8a 0x282c53a81551082 0x2a9c1a0400786b6) (w 0x32141698254803b 0xb7c48a4025906a 0x155431984b50c42 0x9e44b8871142a)) (q (w 0xaf4154811318d5 0x8b40038063003e 0x270c55580df149e 0x4b448a8841084a) (w 0x1814013894d000a 0xd6c164887112b2 0x270c25d4007928a 0x1409689151082)))))) (q (q (q (q (q (w 0x1c4a58875129a 0x1d841648949112e 0x2564025894506b6 0x251c345895304c2) (w 0x1e04b86c70006 0x34335862105b9 0x15d461d8065036e 0x36740a787611292)) (q (w 0x32bc06680270ffe 0x254c00189470096 0x7c24b894c803f 0xae0db8874803f) (w 0x2454002894d195e 0x252c3b08db71292 0x25640258953003e 0x25c0038951128e))) (q (q (w 0x248c02e80031b36 0x12c02e80a104b6 0x7e03982b6800f 0xd5408688c90895) (w 0x2104445803306a6 0xaa41758340805b 0xc60a98813029a 0x11440682a90039)) (q (w 0xf4401f401d86aa 0xcc44b89d1003a 0x44c0a983550062 0xb44e1822d1b3a) (w 0x7601689dd015a 0x202c07085c901a5 0xc605684b911ee 0xce089847102b1)))) (q (q (q (w 0x1a01bc4d305cd 0x73c6224007805e 0x2ec0d940398206 0x1e0008006807f) (w 0x116319842503c1 0x5e2023c4cf0501 0x1c001868308f6 0xec17f816a8093)) (q (w 0x1e644df804b8d06 0xa44df404d800e 0x287c0038799009a 0xa4025404d8f32) (w 0xd6c6cd8a748097 0x23fc4cf814a80a3 0x14202bc96f12d6 0x32d202ec9531a92))) (q (q (w 0xc4c1d58a7d0546 0x99c52787fb05c2 0x1a2c00380ad1b3a 0x251c4a9800306b6) (w 0x248c001805700ba 0x1c0258d491292 0x287c3b287a112f6 0x29d202bc0070096)) (q (w 0x251c00180ad141e 0x62202ec923128a 0x18fc06c88b904e2 0x9040e281830206) (w 0x17e003804f0d06 0x199c02f87a700b9 0x12c6a480570f46 0x32bc03b4057800e))))) (q (q (q (q (w 0xd6c056894d129e 0x248c4a3800312a6 0x14e402b805d928a 0x140ee405f80ae) (w 0x1440be406192b2 0x378c42040518006 0x252c2ad8063922a 0x6ec591800500c2)) (q (w 0x256467a8051029e 0x25140268007137e 0x136491805700be 0x251402687a30e81) (w 0xb5a026c02f00be 0x1e644a68957195e 0x25ec3cd89530006 0x10c4a54051928a))) (q (q (w 0x25644a68011195e 0x1c4a9835b12a2 0x206a02bc003015a 0x744a585df1326) (w 0x256447d801112ae 0x1e84333894d12a2 0x1a2c001800700ae 0x25144bd804d128e)) (q (w 0xb94086405780a2 0x29d4133888b07aa 0x2534117801d1386 0x25446cd894711f6) (w 0x14402b8d4912b2 0x25ec001804d0d16 0x1464e0801d928a 0x270c34a802d0d6d)))) (q (q (q (w 0xe9a016cd9d125e 0x11ac2e485c70ab6 0xb40a780311016 0x253c4a586270972) (w 0x25644a688fb0022 0x1c00180ad12a2 0x25ec0268051128e 0x7467a801d128a)) (q (w 0xb63ce801d9246 0x144a58db71229 0x2b44a889590022 0xb44a380070006) (w 0x66a016c01d009a 0x21043cc8959088e 0x1411789151386 0x35244a28a1f1b36))) (q (q (w 0xbc00e8003005a 0xd200ec0011246 0x5e2016c00703fe 0x373c23c8c350116) (w 0x1a0c3a9888905ea 0x39a018c0070006 0xbd4060829f090a 0x1a0c01882c7006e)) (q (w 0x744e08031800e 0xb44297800c806b 0x1884462824b0a36 0x297433686690a3e) (w 0x2514505894d1092 0x12040018953036a 0x74333805b0b92 0x1e643ce804d800e))))))) (q (q (q (q (q (q (w 0x7cc3cd89c1006a 0xd43ce897a806b 0x256409e881a806b 0x494001894b129a) (w 0x25400380870172 0x248c02d85c9018a 0xc4a9894506b6 0x572028c035003a)) (q (w 0x224c4ef40578d06 0x236c00c405f921a 0x19fc0ea8b2b0c42 0x14c46b482ad001a) (w 0xe425a805f0a3e 0x334c5a1891511ca 0x25641ad820f0dc6 0x23ec4a9894d12a2))) (q (q (w 0x1c02b80150eca 0xd44a289230006 0x14400d87a3003a 0x2de2028c7a1006a) (w 0x3467a80659a0e 0x1c267801504c6 0x2982033c01d00a2 0x14bc26185171366)) (q (w 0x2d640608c610906 0x1c68382ff0e52 0x19c3428cf5002a 0x6a2033c051003a) (w 0x3184104856b0cae 0x239404a8069939a 0x1c0018d5d14ea 0x225c11880b480db)))) (q (q (q (w 0x293c16489c31192 0x2c3a038c35b045e 0x1c001809500d2 0x1c4212820480d3) (w 0x1b41ea8069149e 0xd6c4ac88fb1296 0xf419e406d8006 0x4d44ee8293102e)) (q (w 0x5544208691037e 0xf61ad844f050e 0xf40bb881b19d9 0x1a41648897117e) (w 0x256447d8153129e 0x19c01a806d1296 0x254c1ad801d0d8e 0x248c0018051128a))) (q (q (w 0x108430381e0807b 0x1a3435682971656 0x1ec00b829305ca 0x277446d8a7d0456) (w 0x1b8c42088471386 0x154355801880d3 0xa5c313807100a6 0xf541e88423129a)) (q (w 0x1a4227844d025a 0x1b8c001835b000e 0x14d4316860c80d3 0x216404f82250842) (w 0x139c5458aa710e6 0x1a3434886ad029a 0x2b6414982eb0d56 0x236c4688a7d002e))))) (q (q (q (q (w 0x210c42389dd14b2 0x1b8c1ad844f1082 0xa4a036c15102a6 0x229c45a86cd0d1a) (w 0x2a9c00b881d13ba 0x54403683d507a2 0x1b8c4a7806902a6 0x25444ac88fb1296)) (q (w 0x248c001801d0a0e 0x251467a8953007a 0x19c0288765006a 0x222427740178f42) (w 0x1c00180c102f2 0x1f2c04c8a38807b 0x242428a4d197e 0x5140a44009807a))) (q (q (w 0x199c4a9804d06b6 0x1c0958945002e 0x6d201ec01d0006 0x23942a388bb0f4e) (w 0x25143338d5d007a 0x287c02d80030256 0x7400b8203000e 0x1840028062807b)) (q (w 0x231c2ad856b0c06 0x252c01e814f168e 0x2564095805b0406 0x199c01a8003143e) (w 0x740038945002e 0x194006401d9246 0x5c00e89be806b 0x1e7c00bc001005e)))) (q (q (q (w 0x254c134894c803b 0x1eac6a48903128e 0x1e9449187a90096 0xf600b80070006) (w 0x26fc025c7a5002d 0x252a01ec03d009b 0x2c00885c90056 0xc293814b1292)) (q (w 0x7e448a400b800e 0x1b8c005894d000a 0x23ec4ac895112a6 0xf400e8d9b128e) (w 0x1ea4345804b0006 0x26fc4918007002e 0x12ac28d400b8096 0x12144518cbf143a))) (q (q (w 0x5fc1838a4d0182 0xc095868300ae 0x1c3d287a90f3e 0x1d9c28f8b7c803b) (w 0x6d431381871176 0x287c101805b1296 0x25644a9894d0dc6 0x3bc00e895112ae)) (q (w 0x1e7c3d487a50f56 0x2e00580170d16 0x5426780470069 0x2c0264017800e) (w 0x302005c02f0002 0x341c39480290576 0x32015c0070d06 0x310c54440358576)))))) (q (q (q (q (q (w 0x1c68382bb0016 0xce019822c807b 0x9a023c6df11c9 0x366c4ac835b0592) (w 0x25144a68953128e 0x9e3cc80031246 0x15440d3830f051d 0x298c61a89b105b2)) (q (w 0xa7c48888a3055e 0x2d54163800d0126 0x8c02082cd05ea 0xc341802b02ce) (w 0x1eb400f800b000e 0x221c3228b90803f 0x2c0038d07007a 0xd6c6578868807b))) (q (q (w 0x254c4a3894f1b36 0x25244a2894d12ae 0x9c3d6801f007a 0x15c67a401f8006) (w 0x9e00f8007002e 0x253c695851f0041 0x25144a6895712a6 0x1e64018800d16ee)) (q (w 0x5400b8263004e 0x1c001801f099e 0x1e840158a1e803f 0x7c3d089bf003e) (w 0xa417f800c803f 0x6c010c0070d06 0x7c3cc800702fe 0x147c0d58c3c804f)))) (q (q (q (w 0x134c07e88c100fa 0x1ac0d482130182 0x4ca018c9cd01d2 0x29145278a75054a) (w 0xf600581730006 0xf404a8031161d 0xc00387650016 0x14cc0094031929e)) (q (w 0x15dc00680eb11ca 0x17142e183210906 0x25141ad8031029e 0x252c2f9805d0c4e) (w 0x33d44ac8953129a 0x1c00f800b0006 0x4e49180270f32 0x3423480af13a9))) (q (q (w 0xa417f89e50092 0x24ba013c0070d06 0x189c4c44031896a 0x9c0a7894712b2) (w 0x254c4a5803b0256 0xc4918a1f129a 0x26fc009801f000e 0x9e3d080138026)) (q (w 0x34235803105cd 0xa417f814f02f2 0xc50f89470076 0xa60038683004e) (w 0x9462f80370011 0xc34182fb0052 0x26fc009801f000e 0x1e8c004c923004e))))) (q (q (q (q (w 0x7e3ce80088027 0xb84677829919f9 0x109406f8aab0542 0x254c6cd891506b6) (w 0x15c4a28959000a 0x1c00186830f4e 0x9600f80130012 0xd2013c56f0709)) (q (w 0x1d2c2f68d070192 0xca014c00b000e 0xb2442088711386 0x10941ad8447149e) (w 0x366c4a3891502fa 0xc4ac8005129e 0xe2c5ef40058c0a 0x133c00a8263004e))) (q (q (w 0x25140148949000a 0x1b1c003801f004a 0x15dc0c740058012 0x26fa00fc0070016) (w 0x1c0098005009e 0x1601789230012 0x2b44c4830904b1 0x239404a81748013)) (q (w 0x1c0018d5b149e 0x5d458740138016 0x2c0038003012a 0xb2445f8058804b) (w 0x251c009802514ea 0xd6c34587650012 0x260018045122a 0x12d415688ad1761)))) (q (q (q (w 0x9401c8d690592 0x147c65788e5002a 0x242d8805f1686 0x25643718045122a) (w 0x25444a9879906b6 0x1c00889490006 0x253418689450f42 0x55c4a34009800a)) (q (w 0x189c3718da90036 0x2c4a9879912b2 0x144a8894b128a 0x3b2008c7a10006) (w 0x6414b89dd00aa 0x108421186ab0d5a 0x189c37181e100a6 0x254c3cc835b12b2))) (q (q (w 0xc4a58765000e 0x254400887a1129e 0x140048945129a 0x4610180099246) (w 0x322c6218577168d 0x1c2c880d100ea 0x239450f80138016 0xb5c28f8caf0a66)) (q (w 0x25144a6895712a6 0x1e6c00cc0030012 0x3444387ec8037 0x86c044808d0286) (w 0x23940d5827d043a 0x366c4a3809d0cc2 0x96313800b0006 0x206c0098047112d)))))))) (q (q (q (q (q (w 0x3442e485e701ae 0x1c1b2802500b6 0x287c001894b0016 0x2a5c2088425122a) (w 0x255c4ac894b0c4e 0x444a2894d12a2 0x2400280190036 0xbc4918009137e)) (q (w 0x22008c79d0013 0x81c01640138f46 0x2c2f687ed003e 0x660098009143e) (w 0x25644a380ad0085 0x147c1ad89511296 0xa2c3d3867d12a6 0x251400880050006))) (q (q (w 0x2c2f6805b001e 0x6e00380190012 0x25644a38db703c9 0x6c4eb89511296) (w 0x2c00185ed00b6 0x640088009000a 0x26fa002c013143e 0xbc49180050026)) (q (w 0x263cf80058002 0x115c0cb8c71020d 0x2c14481a707c6 0xc00387a902ce) (w 0x22544a34011800a 0x260413284b50356 0x69c1e183e30fc6 0x1ea40b389230016)))) (q (q (q (w 0x2444451801113ae 0xc00280070d06 0x33cc2b78a768027 0x11640d280b30e6e) (w 0x14005800704fe 0x157405480828033 0x640d380130fc6 0x24444518011126a)) (q (w 0xb34006802302ce 0x1a0c0bf802b0f4a 0x1ea4004800b0006 0x12008c007000a) (w 0x114c6de40138f4a 0xac403a806f053e 0x28b4148830103a6 0x341c610800d0186))) (q (q (w 0xa24001823f000e 0x287a00cc00b000a 0x4400c801b8026 0x253436489468033) (w 0x341c610800d0186 0x4411f800b005e 0x6449a800313ae 0x287c00380050f52)) (q (w 0x4c4df40118026 0x287a008c0110033 0x24003817f0042 0x7e00c80050f4a) (w 0x7c010c7a90009 0x25640e38946803f 0x7c4a88003196e 0x248c48a80110012))))) (q (q (q (w 0x74c11c821c8047 0x60400582890006 0x381c4a54025800a 0x343f685c9128e) (w 0x3c012813f0322 0x1c001800b12a6 0x4c4918951143e 0x25340118011003e)) (q (w 0x840178013137e 0x21d40718adc801f 0x25344ac89471296 0x2544008800912a6) (w 0x24d400189d7003e 0xbc00287a9001e 0x80434240018002 0x341c00b801301ee))) (q (q (w 0x54004800b000e 0x8ca007c01b0002 0x179c03f800d1992 0xa24001805b0902) (w 0x1400e80070016 0x74009803f143e 0x26fc00780050002 0x2f447240078026)) (q (w 0xc4a989591296 0x14000801d12a2 0x3c003894d0012 0x143d4802f0032) (w 0x50f56 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h55 h59 h61 h91 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2573637 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R u1 Z8 1),(R u1 Z8 1)⟩,Z702,Z1479,Z2271⟩,⟨⟨Z249,Z3738,Z249,Z249⟩,Z816,Z1789,(R (R (R Z2512 u17 17) u33 33) u50 50)⟩,⟨⟨Z401,Z3928,Z401,Z401⟩,Z1063,(R u98 Z1949 98),(R Z2804 u114 114)⟩,⟨⟨Z590,Z4109,Z590,Z590⟩,Z1224,(R Z2116 u97 97),(R Z3121 u123 123)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3542,(R u1 Z103 1),(R u1 Z103 1)⟩,Z723,Z1513,Z2329⟩,⟨⟨Z309,Z3799,Z309,Z309⟩,Z917,(R u98 Z1826 98),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z437 65),Z3960,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1094 18),Z2013,(R u59 Z2914 59)⟩,⟨⟨Z613,Z4140,Z613,Z613⟩,Z1288,(R u98 Z2157 98),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨⟨Z148,Z3614,Z148,Z148⟩,Z777,Z1552,Z2361⟩,⟨⟨Z336,Z3848,Z336,Z336⟩,(R u18 Z974 18),(R Z1877 u33 33),Z2683⟩,⟨⟨(R Z484 u2 2),Z4030,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1155 u31 31) u55 55),Z2044,Z2971⟩,⟨Z634,(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3328⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3654,(R u1 Z205 1),(R u1 Z205 1)⟩,Z793,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2380⟩,⟨⟨Z365,Z3897,Z365,Z365⟩,Z1023,Z1905,Z2753⟩,⟨⟨Z543,Z4056,Z543,Z543⟩,Z1197,Z2076,(R u63 (R u59 Z3030 59) 63)⟩,⟨Z658,Z1436,Z2243,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,Z706,(R (R Z1496 u95 95) u125 125),(R (R Z2297 u47 47) u61 61)⟩,⟨⟨Z275,Z3756,Z275,Z275⟩,Z820,(R Z1794 u97 97),(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨Z405,Z3934,Z405,Z405⟩,(R Z1070 u81 81),(R (R Z1979 u47 47) u55 55),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z595,Z4115,Z595,Z595⟩,Z1232,(R u34 Z2128 34),(R (R Z3200 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3559,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z746 u47 47),Z1527,Z2333⟩,⟨⟨Z317,Z3806,Z317,Z317⟩,(R (R Z941 u17 17) u27 27),(R u98 Z1836 98),Z2652⟩,⟨⟨(R u65 Z446 65),Z3969,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1109 82),Z2020,(R u59 Z2926 59)⟩,⟨⟨Z617,Z4158,Z617,Z617⟩,(R u18 Z1297 18),Z2166,(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨⟨Z172,Z3618,Z172,Z172⟩,Z781,(R (R Z1628 u31 31) u64 64),Z2365⟩,⟨⟨Z343,Z3861,Z343,Z343⟩,(R u18 Z984 18),Z1886,Z2710⟩,⟨⟨Z498,(R (R Z4039 u27 27) u91 91),Z498,Z498⟩,(R Z1178 u119 119),Z2052,(R Z2989 u50 50)⟩,⟨Z640,(R u82 Z1332 82),Z2223,Z3339⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3680,(R u65 Z221 65),(R u65 Z221 65)⟩,Z797,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z379,Z3903,Z379,Z379⟩,Z1038,(R u34 Z1918 34),Z2761⟩,⟨⟨Z556,Z4064,Z556,Z556⟩,Z1201,Z2091,(R u59 Z3074 59)⟩,⟨Z664,(R Z1442 u91 91),Z2254,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3505,(R u1 Z89 1),(R u1 Z89 1)⟩,Z715,Z1500,Z2307⟩,⟨⟨(R Z294 u66 66),Z3761,(R Z294 u66 66),(R Z294 u66 66)⟩,Z828,(R u34 Z1802 34),(R u59 Z2603 59)⟩,⟨⟨(R u1 Z415 1),Z3939,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1077 18),Z1991,(R u128 Z2896 128)⟩,⟨⟨Z604,Z4128,Z604,Z604⟩,Z1241,(R u34 Z2135 34),(R u128 Z3217 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3568,(R u65 Z127 65),(R u65 Z127 65)⟩,Z751,Z1533,Z2343⟩,⟨⟨Z328,Z3816,Z328,Z328⟩,Z962,(R u98 Z1841 98),Z2665⟩,⟨⟨(R u65 Z452 65),Z3976,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1119 82),Z2028,Z2948⟩,⟨⟨Z622,Z4164,Z622,Z622⟩,(R u18 Z1305 18),(R u59 Z2180 59),Z3318⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3633,(R Z189 u66 66),(R Z189 u66 66)⟩,Z785,(R Z1632 u64 64),Z2370⟩,⟨⟨Z347,Z3874,Z347,Z347⟩,(R u82 Z999 82),Z1893,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z513,(R (R Z4045 u27 27) u91 91),Z513,Z513⟩,Z1182,Z2058,Z2997⟩,⟨Z648,Z1406,Z2230,Z3373⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3688,(R u65 Z231 65),(R u65 Z231 65)⟩,Z807,Z1763,Z2472⟩,⟨⟨Z386,Z3913,Z386,Z386⟩,(R Z1046 u17 17),(R u98 Z1932 98),(R Z2776 u50 50)⟩,⟨⟨(R Z564 u91 91),Z4073,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1211,Z2100,(R u59 Z3081 59)⟩,⟨Z671,Z1447,Z2258,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3525,(R u1 Z99 1),(R u1 Z99 1)⟩,Z719,Z1504,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨Z304,Z3765,Z304,Z304⟩,(R u82 Z906 82),(R u34 Z1813 34),Z2624⟩,⟨⟨(R u1 Z423 1),Z3946,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),Z2904⟩,⟨⟨Z609,Z4135,Z609,Z609⟩,Z1271,(R u98 Z2148 98),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨⟨Z139,Z3594,Z139,Z139⟩,(R (R Z773 u95 95) u111 111),Z1538,Z2356⟩,⟨⟨Z332,Z3829,Z332,Z332⟩,Z970,Z1866,Z2679⟩,⟨⟨Z472,(R (R Z4017 u27 27) u91 91),Z472,Z472⟩,Z1129,Z2040,(R (R Z2961 u123 123) u125 125)⟩,⟨Z630,(R u82 Z1316 82),Z2198,Z3323⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3641,(R u1 Z195 1),(R u1 Z195 1)⟩,Z789,(R u128 Z1651 128),Z2376⟩,⟨⟨Z351,Z3879,Z351,Z351⟩,(R u82 Z1009 82),(R Z1900 u97 97),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z530,(R (R Z4049 u27 27) u91 91),Z530,Z530⟩,Z1190,Z2063,(R u63 (R u59 Z3019 59) 63)⟩,⟨Z653,Z1413,Z2239,Z3395⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3710,(R u65 Z238 65),(R u65 Z238 65)⟩,Z811,Z1778,(R u128 Z2480 128)⟩,⟨⟨Z395,Z3919,Z395,Z395⟩,Z1053,(R u98 Z1942 98),Z2787⟩,⟨⟨Z581,Z4078,Z581,Z581⟩,Z1215,Z2109,(R u128 Z3109 128)⟩,⟨Z689,(R (R Z1471 u31 31) u61 61),Z2267,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,Z703,Z1481,Z2275⟩,⟨⟨Z261,Z3739,Z261,Z261⟩,Z817,Z1790,Z2525⟩,⟨⟨Z402,Z3929,Z402,Z402⟩,Z1064,(R u98 Z1950 98),(R Z2805 u114 114)⟩,⟨⟨Z592,Z4110,Z592,Z592⟩,Z1225,(R u34 Z2119 34),Z3177⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,(R u1 Z104 1),(R u1 Z104 1)⟩,Z724,Z1515,Z2330⟩,⟨⟨Z310,Z3800,Z310,Z310⟩,Z923,(R u98 Z1827 98),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u65 Z440 65),(R (R Z3964 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1095 18),Z2014,(R u59 Z2915 59)⟩,⟨⟨Z614,Z4153,Z614,Z614⟩,(R u18 Z1290 18),(R u98 Z2160 98),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨⟨Z158,Z3615,Z158,Z158⟩,Z778,Z1606,Z2362⟩,⟨⟨Z340,Z3849,Z340,Z340⟩,(R u18 Z981 18),Z1880,(R Z2694 u114 114)⟩,⟨⟨Z486,(R (R Z4034 u27 27) u91 91),Z486,Z486⟩,Z1161,Z2045,Z2972⟩,⟨Z637,(R u82 Z1328 82),(R (R Z2219 u111 111) u123 123),Z3331⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3661,(R u1 Z211 1),(R u1 Z211 1)⟩,Z794,(R u98 Z1735 98),Z2381⟩,⟨⟨Z366,Z3900,Z366,Z366⟩,Z1025,(R u34 Z1906 34),Z2755⟩,⟨⟨Z545,Z4060,Z545,Z545⟩,Z1198,Z2077,(R u63 (R u59 Z3035 59) 63)⟩,⟨Z659,Z1437,Z2250,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,Z707,(R (R Z1497 u95 95) u125 125),(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z287,Z3758,Z287,Z287⟩,Z821,(R Z1795 u97 97),Z2594⟩,⟨⟨Z406,Z3935,Z406,Z406⟩,(R Z1072 u81 81),(R (R Z1982 u47 47) u55 55),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z597,Z4119,Z597,Z597⟩,Z1233,(R u34 Z2131 34),(R (R Z3201 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3560,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z747 u31 31) u47 47),Z1528,Z2339⟩,⟨⟨Z318,Z3808,Z318,Z318⟩,Z949,(R u98 Z1837 98),Z2653⟩,⟨⟨(R u65 Z447 65),Z3971,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1113 82),Z2021,(R u59 Z2928 59)⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,(R u18 Z1299 18),Z2170,(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨⟨Z184,Z3619,Z184,Z184⟩,Z782,(R (R Z1629 u31 31) u64 64),Z2367⟩,⟨⟨Z344,Z3866,Z344,Z344⟩,(R u18 Z985 18),Z1887,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R Z509 u66 66),(R (R Z4040 u27 27) u91 91),(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2053,Z2992⟩,⟨Z645,(R u82 Z1334 82),Z2224,Z3341⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3682,(R u65 Z225 65),(R u65 Z225 65)⟩,Z804,Z1746,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z380,Z3906,Z380,Z380⟩,Z1039,(R u34 Z1922 34),Z2762⟩,⟨⟨(R Z559 u91 91),Z4067,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1202,Z2093,(R u59 Z3075 59)⟩,⟨Z665,(R Z1443 u91 91),Z2255,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3506,(R u1 Z90 1),(R u1 Z90 1)⟩,Z716,Z1501,Z2309⟩,⟨⟨(R Z298 u66 66),Z3762,(R Z298 u66 66),(R Z298 u66 66)⟩,Z829,(R u34 Z1803 34),(R u59 Z2609 59)⟩,⟨⟨(R u1 Z417 1),Z3940,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1081 18),Z1997,(R u128 Z2900 128)⟩,⟨⟨Z605,Z4129,Z605,Z605⟩,(R (R Z1259 u17 17) u27 27),(R u34 Z2137 34),(R u128 Z3218 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R u65 Z128 65),(R u65 Z128 65)⟩,Z752,Z1534,Z2345⟩,⟨⟨Z329,Z3823,Z329,Z329⟩,(R (R Z964 u81 81) u91 91),Z1850,Z2666⟩,⟨⟨Z459,Z3977,Z459,Z459⟩,(R u82 Z1120 82),Z2031,Z2958⟩,⟨Z624,(R u18 Z1306 18),(R u59 Z2186 59),Z3319⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3635,(R Z190 u66 66),(R Z190 u66 66)⟩,Z786,(R u128 Z1647 128),Z2371⟩,⟨⟨Z348,Z3875,Z348,Z348⟩,(R u82 Z1000 82),Z1894,Z2736⟩,⟨⟨Z517,(R (R Z4046 u27 27) u91 91),Z517,Z517⟩,Z1184,Z2059,Z2998⟩,⟨Z650,Z1407,Z2233,Z3375⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3696,(R u65 Z232 65),(R u65 Z232 65)⟩,Z808,Z1764,(R u128 Z2473 128)⟩,⟨⟨Z389,Z3914,Z389,Z389⟩,(R Z1048 u17 17),(R u98 Z1936 98),(R Z2778 u50 50)⟩,⟨⟨Z565,Z4074,Z565,Z565⟩,Z1212,Z2102,Z3085⟩,⟨Z676,Z1455,Z2259,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3536,(R u1 Z100 1),(R u1 Z100 1)⟩,Z720,Z1507,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨Z305,Z3773,Z305,Z305⟩,(R u82 Z907 82),(R u34 Z1814 34),Z2636⟩,⟨⟨(R u1 Z424 1),Z3951,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1088 18),(R (R Z2009 u111 111) u119 119),(R u128 Z2905 128)⟩,⟨⟨Z610,Z4136,Z610,Z610⟩,Z1280,(R u98 Z2151 98),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,(R (R Z774 u95 95) u111 111),Z1540,Z2357⟩,⟨⟨Z333,Z3830,Z333,Z333⟩,(R u18 Z971 18),Z1867,Z2680⟩,⟨⟨(R Z480 u2 2),Z4019,(R Z480 u2 2),(R Z480 u2 2)⟩,(R (R Z1151 u31 31) u55 55),Z2041,(R (R Z2964 u123 123) u125 125)⟩,⟨Z631,(R u82 Z1319 82),Z2200,Z3324⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3642,(R u1 Z199 1),(R u1 Z199 1)⟩,Z790,(R u128 Z1652 128),Z2377⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,(R u82 Z1011 82),(R Z1901 u97 97),(R Z2749 u119 119)⟩,⟨⟨(R Z536 u27 27),Z4050,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1191,Z2064,(R u63 (R u59 Z3023 59) 63)⟩,⟨Z654,Z1414,Z2240,Z3397⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3716,(R u65 Z239 65),(R u65 Z239 65)⟩,Z812,Z1780,(R u128 Z2481 128)⟩,⟨⟨Z398,(R (R Z3923 u27 27) u91 91),Z398,Z398⟩,Z1057,(R u98 Z1943 98),Z2788⟩,⟨⟨Z586,Z4104,Z586,Z586⟩,Z1216,(R Z2112 u97 97),(R u128 Z3110 128)⟩,⟨Z694,(R Z1472 u61 61),Z2268,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3491,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z704,Z1490,Z2276⟩,⟨⟨Z262,Z3741,Z262,Z262⟩,Z818,Z1791,(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨Z403,Z3930,Z403,Z403⟩,Z1065,Z1955,Z2859⟩,⟨⟨Z593,Z4112,Z593,Z593⟩,Z1227,(R u34 Z2125 34),(R (R Z3198 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,(R u65 Z115 65),(R u65 Z115 65)⟩,Z735,Z1516,Z2331⟩,⟨⟨Z314,Z3801,Z314,Z314⟩,Z924,(R u98 Z1828 98),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u65 Z441 65),Z3965,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1103 82),Z2016,(R u59 Z2916 59)⟩,⟨⟨Z615,Z4154,Z615,Z615⟩,(R u18 Z1293 18),(R u98 Z2161 98),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨⟨Z159,Z3616,Z159,Z159⟩,Z779,Z1617,Z2363⟩,⟨⟨Z341,Z3854,Z341,Z341⟩,(R u18 Z982 18),Z1881,(R Z2699 u114 114)⟩,⟨⟨Z491,(R (R Z4035 u27 27) u91 91),Z491,Z491⟩,Z1167,Z2046,Z2977⟩,⟨Z638,(R u82 Z1329 82),(R (R Z2221 u111 111) u123 123),Z3335⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3665,(R u1 Z212 1),(R u1 Z212 1)⟩,Z795,(R u98 Z1736 98),Z2435⟩,⟨⟨Z377,(R (R Z3901 u27 27) u91 91),Z377,Z377⟩,Z1027,(R u34 Z1912 34),Z2756⟩,⟨⟨Z547,Z4061,Z547,Z547⟩,Z1199,Z2083,Z3071⟩,⟨Z660,Z1439,Z2252,Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3498,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z713,(R Z1498 u125 125),(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z288,Z3759,Z288,Z288⟩,Z826,(R Z1796 u97 97),(R u59 Z2596 59)⟩,⟨⟨(R u1 Z408 1),Z3936,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1074 u81 81),(R (R Z1983 u47 47) u55 55),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z599,Z4122,Z599,Z599⟩,Z1234,(R u34 Z2132 34),(R u128 Z3214 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3561,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z748 u31 31) u47 47),Z1529,Z2341⟩,⟨⟨Z320,Z3809,Z320,Z320⟩,Z950,(R u98 Z1839 98),Z2654⟩,⟨⟨(R u65 Z449 65),Z3972,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1114 82),Z2025,Z2946⟩,⟨⟨Z619,Z4161,Z619,Z619⟩,(R u18 Z1302 18),(R u59 Z2173 59),(R u128 Z3316 128)⟩⟩,⟨⟨⟨Z185,Z3620,Z185,Z185⟩,Z783,(R (R Z1630 u31 31) u64 64),Z2368⟩,⟨⟨Z345,Z3868,Z345,Z345⟩,(R u82 Z997 82),Z1888,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R Z510 u66 66),(R (R Z4041 u27 27) u91 91),(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2055,Z2994⟩,⟨Z646,Z1337,Z2228,Z3352⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3684,(R u65 Z226 65),(R u65 Z226 65)⟩,Z805,Z1751,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z383,Z3908,Z383,Z383⟩,Z1043,(R u34 Z1923 34),Z2767⟩,⟨⟨(R Z561 u91 91),Z4069,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1205,Z2094,(R u59 Z3079 59)⟩,⟨Z666,(R Z1444 u91 91),Z2256,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3521,(R u1 Z91 1),(R u1 Z91 1)⟩,Z717,Z1502,Z2311⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,(R u18 Z894 18),(R u34 Z1810 34),(R u59 Z2614 59)⟩,⟨⟨(R u1 Z420 1),(R (R Z3944 u27 27) u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1082 18),(R (R Z2005 u111 111) u119 119),(R u128 Z2902 128)⟩,⟨⟨Z606,Z4131,Z606,Z606⟩,Z1267,Z2140,Z3222⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R u65 Z129 65),(R u65 Z129 65)⟩,Z761,Z1535,Z2349⟩,⟨⟨Z330,Z3826,Z330,Z330⟩,(R (R Z967 u81 81) u91 91),Z1852,(R Z2670 u50 50)⟩,⟨⟨Z460,Z3979,Z460,Z460⟩,(R u82 Z1121 82),Z2033,(R (R Z2959 u123 123) u125 125)⟩,⟨Z626,(R u18 Z1308 18),(R u59 Z2190 59),Z3321⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3637,(R Z191 u66 66),(R Z191 u66 66)⟩,Z787,(R u128 Z1648 128),Z2374⟩,⟨⟨Z349,Z3877,Z349,Z349⟩,(R u82 Z1007 82),Z1898,Z2745⟩,⟨⟨Z519,(R (R Z4047 u27 27) u91 91),Z519,Z519⟩,Z1187,Z2061,(R Z3015 u114 114)⟩,⟨Z651,Z1411,Z2235,Z3380⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3697,(R u65 Z233 65),(R u65 Z233 65)⟩,Z809,(R Z1770 u33 33),(R u128 Z2477 128)⟩,⟨⟨Z391,Z3917,Z391,Z391⟩,Z1051,(R u98 Z1937 98),Z2782⟩,⟨⟨Z574,Z4075,Z574,Z574⟩,Z1213,Z2103,Z3091⟩,⟨Z680,(R (R Z1469 u31 31) u61 61),Z2262,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3538,(R u1 Z101 1),(R u1 Z101 1)⟩,Z721,Z1509,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z307,Z3774,Z307,Z307⟩,(R u82 Z910 82),(R u34 Z1815 34),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u1 Z426 1),Z3952,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),(R Z2908 u119 119)⟩,⟨⟨Z611,Z4137,Z611,Z611⟩,(R (R Z1282 u81 81) u91 91),(R u98 Z2152 98),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨⟨Z146,Z3596,Z146,Z146⟩,(R (R Z775 u95 95) u111 111),Z1542,Z2358⟩,⟨⟨Z334,Z3831,Z334,Z334⟩,(R u18 Z972 18),(R Z1874 u33 33),Z2681⟩,⟨⟨(R Z481 u2 2),Z4022,(R Z481 u2 2),(R Z481 u2 2)⟩,(R (R Z1153 u31 31) u55 55),Z2042,Z2965⟩,⟨Z632,(R u82 Z1322 82),Z2205,Z3325⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3644,(R u1 Z200 1),(R u1 Z200 1)⟩,Z791,(R Z1653 u95 95),Z2378⟩,⟨⟨Z356,Z3895,Z356,Z356⟩,(R u82 Z1012 82),(R Z1903 u97 97),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z539,Z4053,Z539,Z539⟩,Z1192,Z2065,(R u63 (R u59 Z3024 59) 63)⟩,⟨Z656,(R Z1418 u27 27),Z2241,Z3399⟩⟩,⟨⟨⟨Z244,Z3733,Z244,Z244⟩,Z814,Z1781,(R Z2483 u111 111)⟩,⟨⟨Z399,Z3924,Z399,Z399⟩,Z1058,(R u98 Z1944 98),Z2789⟩,⟨⟨Z587,Z4105,Z587,Z587⟩,Z1218,(R Z2114 u97 97),(R u128 Z3114 128)⟩,⟨Z695,(R (R Z1473 u31 31) u61 61),Z2269,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,Z705,(R (R Z1495 u95 95) u125 125),Z2285⟩,⟨⟨(R Z272 u2 2),Z3745,(R Z272 u2 2),(R Z272 u2 2)⟩,Z819,Z1792,(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨Z404,Z3931,Z404,Z404⟩,Z1069,Z1958,Z2875⟩,⟨⟨Z594,Z4113,Z594,Z594⟩,Z1230,(R u34 Z2126 34),(R (R Z3199 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z745 u31 31),Z1519,Z2332⟩,⟨⟨Z315,Z3803,Z315,Z315⟩,Z936,(R u98 Z1829 98),Z2647⟩,⟨⟨(R u65 Z443 65),Z3966,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1107 82),Z2019,Z2922⟩,⟨⟨Z616,Z4156,Z616,Z616⟩,(R u18 Z1296 18),(R u98 Z2163 98),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3617,(R Z165 u2 2),(R Z165 u2 2)⟩,Z780,Z1620,Z2364⟩,⟨⟨Z342,Z3860,Z342,Z342⟩,(R u18 Z983 18),Z1882,Z2700⟩,⟨⟨Z497,(R (R Z4038 u27 27) u91 91),Z497,Z497⟩,(R (R Z1177 u95 95) u119 119),Z2047,Z2978⟩,⟨Z639,(R u82 Z1331 82),(R (R Z2222 u111 111) u123 123),Z3337⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3670,(R u1 Z213 1),(R u1 Z213 1)⟩,Z796,(R u98 Z1739 98),(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z378,Z3902,Z378,Z378⟩,Z1032,(R u34 Z1917 34),Z2757⟩,⟨⟨Z551,Z4063,Z551,Z551⟩,Z1200,(R Z2088 u33 33),(R u59 Z3073 59)⟩,⟨Z663,Z1440,Z2253,Z3427⟩⟩⟩,⟨⟨⟨⟨Z88,Z3500,Z88,Z88⟩,Z714,(R (R Z1499 u95 95) u125 125),(R (R Z2302 u47 47) u61 61)⟩,⟨⟨Z293,Z3760,Z293,Z293⟩,Z827,Z1799,(R u59 Z2602 59)⟩,⟨⟨(R u1 Z411 1),Z3938,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1076,(R (R Z1984 u47 47) u55 55),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z601,Z4124,Z601,Z601⟩,Z1235,(R u34 Z2134 34),(R u128 Z3216 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z749 u31 31) u47 47),Z1532,Z2342⟩,⟨⟨Z323,Z3813,Z323,Z323⟩,Z953,(R u98 Z1840 98),Z2664⟩,⟨⟨(R u65 Z450 65),Z3975,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1115 82),Z2026,Z2947⟩,⟨⟨Z621,Z4163,Z621,Z621⟩,(R u18 Z1303 18),(R u59 Z2178 59),Z3317⟩⟩,⟨⟨⟨Z187,Z3632,Z187,Z187⟩,Z784,(R (R Z1631 u31 31) u64 64),Z2369⟩,⟨⟨Z346,Z3873,Z346,Z346⟩,(R u82 Z998 82),Z1892,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z512,(R (R Z4044 u27 27) u91 91),Z512,Z512⟩,(R (R Z1181 u95 95) u119 119),Z2056,Z2995⟩,⟨Z647,Z1394,Z2229,Z3372⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3686,(R u65 Z227 65),(R u65 Z227 65)⟩,Z806,Z1756,(R Z2461 u64 64)⟩,⟨⟨Z385,Z3909,Z385,Z385⟩,(R Z1044 u17 17),(R u34 Z1924 34),Z2768⟩,⟨⟨(R Z563 u91 91),Z4070,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1210,Z2096,(R u59 Z3080 59)⟩,⟨Z669,(R Z1445 u91 91),Z2257,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3524,(R u1 Z92 1),(R u1 Z92 1)⟩,Z718,Z1503,Z2320⟩,⟨⟨Z302,Z3764,Z302,Z302⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1811 34),Z2623⟩,⟨⟨(R u1 Z421 1),Z3945,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1083 18),(R Z2006 u111 111),(R u128 Z2903 128)⟩,⟨⟨Z607,Z4132,Z607,Z607⟩,Z1268,(R u98 Z2145 98),(R Z3228 u125 125)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z772 u111 111),Z1536,Z2351⟩,⟨⟨Z331,Z3827,Z331,Z331⟩,(R (R Z969 u81 81) u91 91),Z1854,(R Z2671 u50 50)⟩,⟨⟨Z471,Z3980,Z471,Z471⟩,Z1126,Z2039,(R (R Z2960 u123 123) u125 125)⟩,⟨Z628,Z1311,(R Z2192 u47 47),Z3322⟩⟩,⟨⟨⟨Z194,Z3639,Z194,Z194⟩,Z788,(R u128 Z1650 128),Z2375⟩,⟨⟨Z350,Z3878,Z350,Z350⟩,(R u82 Z1008 82),(R Z1899 u97 97),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z525,(R (R Z4048 u27 27) u91 91),Z525,Z525⟩,Z1189,Z2062,(R Z3017 u114 114)⟩,⟨Z652,Z1412,Z2236,Z3385⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3703,(R u65 Z237 65),(R u65 Z237 65)⟩,Z810,Z1777,(R u128 Z2478 128)⟩,⟨⟨Z392,Z3918,Z392,Z392⟩,Z1052,(R u98 Z1938 98),Z2783⟩,⟨⟨Z575,Z4077,Z575,Z575⟩,Z1214,Z2106,(R Z3097 u64 64)⟩,⟨Z688,(R (R Z1470 u31 31) u61 61),Z2265,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3540,(R u1 Z102 1),(R u1 Z102 1)⟩,Z722,Z1510,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨Z308,Z3794,Z308,Z308⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1824,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u65 Z434 65),Z3957,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1093 18),Z2011,Z2912⟩,⟨⟨Z612,Z4139,Z612,Z612⟩,(R (R Z1285 u81 81) u91 91),(R u98 Z2154 98),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨⟨Z147,Z3613,Z147,Z147⟩,(R (R Z776 u95 95) u111 111),Z1548,Z2359⟩,⟨⟨Z335,Z3832,Z335,Z335⟩,(R u18 Z973 18),(R Z1875 u33 33),Z2682⟩,⟨⟨(R Z483 u2 2),Z4025,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1154 u31 31) u55 55),Z2043,Z2966⟩,⟨Z633,(R u82 Z1323 82),Z2211,Z3327⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3651,(R u1 Z201 1),(R u1 Z201 1)⟩,Z792,(R u34 Z1723 34),Z2379⟩,⟨⟨Z364,Z3896,Z364,Z364⟩,Z1021,(R Z1904 u97 97),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z542,Z4055,Z542,Z542⟩,Z1196,Z2070,(R u63 (R u59 Z3029 59) 63)⟩,⟨Z657,Z1432,Z2242,Z3412⟩⟩,⟨⟨⟨Z247,Z3735,Z247,Z247⟩,Z815,Z1782,Z2488⟩,⟨⟨Z400,Z3925,Z400,Z400⟩,Z1059,(R u98 Z1948 98),(R Z2801 u114 114)⟩,⟨⟨Z588,Z4108,Z588,Z588⟩,Z1222,(R Z2115 u97 97),(R u128 Z3115 128)⟩,⟨Z701,Z1478,Z2270,Z3467⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
