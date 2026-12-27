import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15436054630) (lf 90119) (lf 90119)) (lf 35737416622125) (lf 16711868629) (lf 8658034785)) (node (lf 113259362508938) (lf 549472143847866410) (lf 6376087583) (lf 123154966773776)) (node (lf 32437673615371) (lf 1646729) (lf 59930564976683) (lf 1335354)) (node (lf 1876137) (lf 114912858316945) (lf 133605831098546) (lf 13825065027))) (node (node (lf 13355835527) (lf 131953274978448) (lf 1008923978503880856) (lf 3162407)) (node (lf 7674638256168252850316) (lf 12685050028) (lf 106994141352965631956762658) (lf 117657945423896)) (node (lf 8117414157133615939732) (lf 129207314768011) (lf 68727060930637) (lf 16241279011)) (node (lf 3825606697) (lf 1728595) (lf 7986896999) (lf 128656685744206))) (node (node (lf 9597722763) (lf 12416622771) (lf 120410617757850) (lf 3293511)) (node (lf 7748434236364146507923) (lf 1876173) (lf 65427854876711) (lf 113260167282716)) (node (lf 53330676293663) (lf 15906611405) (lf 7449960527) (lf 15704342574)) (node (lf 58827831894059) (lf 133605361344659) (lf 8389615707) (lf 14630559834))) (node (node (lf 95118293082253) (lf 35737953443865) (lf 123709890977949) (lf 3342709)) (node (lf 963853893275631750) (lf 127008023044231) (lf 66528037642281) (lf 548894)) (node (lf 1335331) (lf 113813011087502) (lf 132506722107568) (lf 16241279034)) (node (lf 12684992683) (lf 2007253) (lf 1056891) (lf 15435874405)))) (node (node (node (node (lf 1138823) (lf 15704490090) (lf 1138823) (lf 1138823)) (lf 62126769446959) (lf 15101255833) (lf 8657838145)) (node (lf 1771031555610981269512) (lf 1548349) (lf 1843297) (lf 131951059927056)) (node (lf 120407060603019) (lf 99739700883462732043010058) (lf 4501501009324950503466) (lf 13825064995)) (node (lf 1026919682631073954) (lf 132506252353743) (lf 68727597867061) (lf 15435874371))) (node (node (lf 7305658333200028598407) (lf 16308936883) (lf 67626206978131) (lf 3162419)) (node (lf 3422773267) (lf 576496490458316832) (lf 1089999767986790562) (lf 126454038577176)) (node (lf 18144022454287) (lf 1053962173398212746) (lf 132507057873101) (lf 1015843)) (node (lf 15637749927) (lf 63228026216531) (lf 2039929) (lf 13825441870))) (node (node (lf 10403045515) (lf 16443187381) (lf 68725987057755) (lf 3318163)) (node (lf 117108525703317) (lf 47834058006599) (lf 128108608643239) (lf 15369207836)) (node (lf 53328528777233) (lf 1695823) (lf 7449731119) (lf 1015854)) (node (lf 94569476931722) (lf 1089990970819895442) (lf 8255332411) (lf 131956025983066))) (node (node (lf 1171471) (lf 11511308765289616048152) (lf 123709890863261) (lf 3219847)) (node (lf 10268893333) (lf 1035945575462789254) (lf 136905372803303) (lf 15033171998)) (node (lf 811043) (lf 53331750412361) (lf 64329148424243) (lf 13825065024)) (node (lf 11879686285) (lf 16443416725) (lf 1007735) (lf 16107044965)))) (node (node (node (node (lf 1335435) (lf 136355683172466) (lf 1335435) (lf 1335435)) (lf 35737416572945) (lf 16711950549) (lf 3350935)) (node (lf 114908697043081) (lf 68723839311931) (lf 576514084926259232) (lf 85772107743256)) (node (lf 119857170497674) (lf 129206509478091) (lf 129758144512202) (lf 14630469667)) (node (lf 10847144904496058220550) (lf 123709085556881) (lf 136905641320629) (lf 16643981379))) (node (node (lf 92919001325703) (lf 1482805) (lf 4501428942933745811482) (lf 3277117)) (node (lf 12013707411) (lf 614467) (lf 958565) (lf 136349643374616)) (node (lf 18144022470673) (lf 7315496973) (lf 1080994218402152652) (lf 548910)) (node (lf 12416524425) (lf 133605092925651) (lf 576527280676601912) (lf 15369683030))) (node (node (lf 13624369291) (lf 1515687) (lf 68725718605853) (lf 3309929)) (node (lf 47830836371463) (lf 118211393167559) (lf 1044962122311188646) (lf 133051376877596)) (node (lf 53330676293649) (lf 4058707078566841466894) (lf 4722875450107926216752) (lf 14362001466)) (node (lf 1417261) (lf 7852499029) (lf 68727732019293) (lf 15033213024))) (node (node (lf 25840603750411) (lf 16711622825) (lf 995415378645057692) (lf 10939924496)) (node (lf 12416458905) (lf 7047094345) (lf 136904835915945) (lf 15704342558)) (node (lf 1859747) (lf 62127843434513) (lf 4501537042520552914994) (lf 827456)) (node (lf 15906218125) (lf 531476438915366934) (lf 974943) (lf 16643981413)))) (node (node (node (lf 2617368583) (lf 132503030800529) (lf 15101141145) (lf 3227941)) (node (lf 114910844690577) (lf 68723839311925) (lf 15101206689) (lf 10201022488)) (node (lf 88521223397517) (lf 129206375243915) (lf 129207784521898) (lf 15436374118)) (node (lf 15503515783) (lf 132505178546321) (lf 1117027413064843444) (lf 123159127523406))) (node (node (lf 900812294652502150) (lf 4094107701) (lf 120960977617098) (lf 3195205)) (node (lf 14161207443) (lf 1679561) (lf 2007269) (lf 10469359644)) (node (lf 35736342749209) (lf 13758980237) (lf 7584211047) (lf 15033172014)) (node (lf 1400875) (lf 133604958691475) (lf 16712016057) (lf 133055269191766))) (node (node (lf 86321394720907) (lf 101167016493206) (lf 53332555702301) (lf 3162479)) (node (lf 118207768879239) (lf 127007083520135) (lf 66528037642343) (lf 1335326)) (node (lf 123705863905425) (lf 114363102478534) (lf 132506990739664) (lf 1876026)) (node (lf 7315267629) (lf 14832804051) (lf 4722929499901061333084) (lf 131956428636256))) (node (node (lf 43433863667727) (lf 1116994424494424216) (lf 6510338127) (lf 9664225296)) (node (lf 32437673631771) (lf 13490512009) (lf 9150634525732254580904) (lf 1015838)) (node (lf 1417379) (lf 53331750363153) (lf 133605898215603) (lf 16107044928)) (node (lf 495422350444281870) (lf 14430036119) (lf 8658067569) (lf 128658296356966))))) (node (node (node (node (node (lf 155655) (lf 131957099724906) (lf 155655) (lf 155655)) (lf 35737416622121) (lf 14430150809) (lf 8658034753)) (node (lf 113259362508934) (lf 549472143847866394) (lf 6376054863) (lf 15369109520)) (node (lf 50029859659787) (lf 15638012041) (lf 61030076604459) (lf 524323)) (node (lf 1482925) (lf 123709085573321) (lf 2007157) (lf 14362001475))) (node (node (lf 11208417415) (lf 1466419) (lf 1117010369560772760) (lf 3211559)) (node (lf 7674638256168252850312) (lf 35738222010417) (lf 133606435250403) (lf 119856968712216)) (node (lf 8117414157133615939724) (lf 981897982156300426) (lf 68727060930605) (lf 16241680498)) (node (lf 7046897705) (lf 50033618231379) (lf 7986896983) (lf 131955220676686))) (node (node (lf 10403029131) (lf 12685058227) (lf 1810525) (lf 3162443)) (node (lf 86321931657363) (lf 1876181) (lf 4353927054535982596166) (lf 117658213859356)) (node (lf 35736342732825) (lf 14832738445) (lf 7449960495) (lf 16107044910)) (node (lf 90068884478223274941366282) (lf 1089990970954121427) (lf 8389615675) (lf 15369715802))) (node (node (lf 112710479126669) (lf 66524816023593) (lf 121510733455517) (lf 3252619)) (node (lf 1253401) (lf 1035945575865450695) (lf 62129453998121) (lf 13825064990)) (node (lf 319523) (lf 1712209) (lf 1085497268139327664) (lf 16643981370)) (node (lf 11611234445) (lf 1745045) (lf 1056887) (lf 15436914790)))) (node (node (node (node (lf 1204359) (lf 133057014022256) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 16711868617) (lf 3162371)) (node (lf 2951695242168969052168) (lf 35738222026805) (lf 576514084926357584) (lf 133050571571216)) (node (lf 85772310036618) (lf 99740291179273090748661770) (lf 4501501008774590709802) (lf 13825761358)) (node (lf 1368103) (lf 123709085573265) (lf 112434528969722038816768052) (lf 15704342595))) (node (node (lf 13745036271623) (lf 133602810945683) (lf 67626206978123) (lf 3326259)) (node (lf 5570453523) (lf 576496490458251296) (lf 827491) (lf 128653061865496)) (node (lf 52228882915343) (lf 1679437) (lf 132507057873069) (lf 1335420)) (node (lf 12416589993) (lf 50033618214931) (lf 66528440393785) (lf 119861129461846))) (node (node (lf 11476787339) (lf 16443220149) (lf 53332555816989) (lf 3162467)) (node (lf 954862087250813074) (lf 56630687948871) (lf 127008828350631) (lf 126454307012636)) (node (lf 53330676293661) (lf 61028331806795) (lf 110620845065368920025317422) (lf 524346)) (node (lf 128654404575394) (lf 1089990970954113170) (lf 8255266907) (lf 133055537627226))) (node (node (lf 25840603766799) (lf 12416622745) (lf 1008927827197329612) (lf 83572547584016)) (node (lf 10805780631) (lf 1646665) (lf 132506789404873) (lf 827422)) (node (lf 1368227) (lf 62127843434569) (lf 65428660052019) (lf 14362001472)) (node (lf 15906250925) (lf 1761367) (lf 1007727) (lf 16108003440)))) (node (node (node (node (lf 1335443) (lf 16241361010) (lf 1335443) (lf 1335443)) (lf 62126769446953) (lf 15101239449) (lf 3293453)) (node (lf 97317584773261) (lf 68723570860085) (lf 15101305041) (lf 10200793112)) (node (lf 1286173) (lf 113813212455051) (lf 129758144512170) (lf 14631067738)) (node (lf 11342766215) (lf 132505178579089) (lf 134706483601589) (lf 1015875))) (node (node (lf 92919001391241) (lf 3825639475) (lf 4501428942383386017818) (lf 3309885)) (node (lf 14161191059) (lf 680003) (lf 1876195) (lf 10201563160)) (node (lf 35736342749213) (lf 14027432139) (lf 1067481769849749676) (lf 13825065006)) (node (lf 15637881001) (lf 118211795902611) (lf 16712114409) (lf 126458199326806))) (node (node (lf 13624500363) (lf 1466535) (lf 68725987057749) (lf 3342697)) (node (lf 10268893331) (lf 127007486189767) (lf 127558852591782) (lf 136349911810076)) (node (lf 88521223381137) (lf 4058707078016750108686) (lf 4722875450107926020144) (lf 14630469690)) (node (lf 3288703019) (lf 6241820693) (lf 68727732019261) (lf 15369764960))) (node (node (lf 43432789794827) (lf 16711622809) (lf 1008927826794610844) (lf 9664053264)) (node (lf 12416393353) (lf 14027399367) (lf 136905372803273) (lf 16107044894)) (node (lf 368681) (lf 62128917192781) (lf 134706483716307) (lf 1876032)) (node (lf 8707709976289488486540) (lf 531476438915268630) (lf 909407) (lf 16644874360)))) (node (node (node (lf 13355786375) (lf 97318323159184) (lf 16711950489) (lf 3260709)) (node (lf 6493974569610265067656) (lf 68723839311917) (lf 123709823778976) (lf 10201071640)) (node (lf 121508719730843) (lf 129207314800843) (lf 1941613) (lf 15704809578)) (node (lf 1035920284480454790) (lf 132506252353681) (lf 8121147507) (lf 13825253454))) (node (node (lf 900812294652559497) (lf 7852204085) (lf 990912328639266970) (lf 3260741)) (node (lf 12013756563) (lf 1745097) (lf 1892455) (lf 10469457948)) (node (lf 53328528793625) (lf 14832771277) (lf 7584211023) (lf 827438)) (node (lf 32438747504683) (lf 133605361377491) (lf 136905574121656) (lf 136353804124246))) (node (node (lf 112709673787531) (lf 1515577) (lf 68725987057693) (lf 3285391)) (node (lf 14429659287) (lf 127008023109831) (lf 62129454243913) (lf 376862)) (node (lf 88521156264080) (lf 936862535504150670) (lf 132506990739632) (lf 15435874362)) (node (lf 7315365933) (lf 16443416787) (lf 4722929499901061333052) (lf 133055940280416))) (node (node (lf 113809185431691) (lf 33539064487963) (lf 6510338079) (lf 113259361976336)) (node (lf 50029859676187) (lf 1712329) (lf 9150666052578913616040) (lf 376867)) (node (lf 1482915) (lf 62128917192721) (lf 134156727894226) (lf 16241279040)) (node (lf 495422350444249102) (lf 118211661586583) (lf 8658067553) (lf 131956831289446))))) (node (node (node (node (node (lf 155659) (lf 133056611369066) (lf 155659) (lf 155659)) (lf 62125695688745) (lf 15101255881) (lf 8657969249)) (node (lf 113259295359110) (lf 549472143847800858) (lf 6376054815) (lf 126453501706256)) (node (lf 50031738740763) (lf 1663051) (lf 4501501009324950700106) (lf 1335360)) (node (lf 1876141) (lf 132505178595529) (lf 68727597867123) (lf 14630469699))) (node (node (lf 13355901063) (lf 63225878454323) (lf 1117015867118911640) (lf 3162411)) (node (lf 7674638256168252833928) (lf 35737953509409) (lf 1053968771944571042) (lf 123155503644696)) (node (lf 8117414155484147122316) (lf 1053955576194228362) (lf 110016382146554406048989228) (lf 16643981347)) (node (lf 11879653543) (lf 47834460741651) (lf 7986798679) (lf 133054732320846))) (node (node (lf 11476770955) (lf 16443154611) (lf 53332555817045) (lf 3342667)) (node (lf 99516339626131) (lf 125358554317000) (lf 4353927054535982596134) (lf 119857237147676)) (node (lf 53328528777241) (lf 15906480269) (lf 7449927759) (lf 16241279022)) (node (lf 90068884532266470469812234) (lf 981902380739747986) (lf 8255332459) (lf 126458467762266))) (node (node (lf 112711552966797) (lf 66524816023577) (lf 121510733389981) (lf 3309943)) (node (lf 252219172996694036) (lf 963883583378350214) (lf 108807456308923179341512744) (lf 14362001438)) (node (lf 352291) (lf 53331750412365) (lf 1990771) (lf 1015866)) (node (lf 15906218155) (lf 16443482325) (lf 1056879) (lf 15704342629)))) (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (lf 35737416605713) (lf 14430052505) (lf 3293443)) (node (lf 97316511015049) (lf 35738222026797) (lf 576514084926357536) (lf 136349106503696)) (node (lf 119857237680274) (lf 99740291233316286277107722) (lf 130307900334283) (lf 14362001443)) (node (lf 56628003282983) (lf 132505178595473) (lf 112434676543674628493180980) (lf 16107044931))) (node (node (lf 40134926082057) (lf 16308920467) (lf 4501428942933745877066) (lf 3211577)) (node (lf 10134659219) (lf 576496490189815840) (lf 860261) (lf 131951596797976)) (node (lf 1318945) (lf 6241787981) (lf 130307900154029) (lf 475182)) (node (lf 11879653513) (lf 102158438020455122562727954) (lf 576527280676700264) (lf 123159664394326))) (node (node (lf 13624270987) (lf 16443154581) (lf 68725718605909) (lf 3309923)) (node (lf 1237015) (lf 47834057990151) (lf 127558852821190) (lf 128653330300956)) (node (lf 35736342700049) (lf 4058707078566841499718) (lf 1974385) (lf 548922)) (node (lf 1053936882281627786) (lf 6241820755) (lf 8255266875) (lf 136354072559706))) (node (node (lf 43432789811215) (lf 16711622837) (lf 1008927827197329564) (lf 85771570872336)) (node (lf 10268893321) (lf 7047028807) (lf 132506789404841) (lf 1875998)) (node (lf 1400995) (lf 62128917192783) (lf 4501537042520553046098) (lf 14630469696)) (node (lf 12684992653) (lf 531476438915366982) (lf 1007711) (lf 16241279077)))) (node (node (node (node (lf 89070240874630) (lf 16644014200) (lf 89070240874630) (lf 89070240874630)) (lf 62126769446929) (lf 16711852185) (lf 3178789)) (node (lf 114910844559501) (lf 68723570860077) (lf 15101304993) (lf 10939990040)) (node (lf 3394471143134332141588) (lf 129207314784459) (lf 129758144315562) (lf 15033720928)) (node (lf 15503532199) (lf 132506252353737) (lf 136905641074869) (lf 117661569302606))) (node (node (lf 110511187435657) (lf 4094074931) (lf 121510733439179) (lf 3350935)) (node (lf 10403111059) (lf 811075) (lf 1908965) (lf 10469228572)) (node (lf 53328528793629) (lf 14832738507) (lf 1080994217999302828) (lf 14362001454)) (node (lf 15637749897) (lf 133605361361107) (lf 136905641238713) (lf 128657222615126))) (node (node (lf 7453250302387237781643) (lf 1466519) (lf 53332555767837) (lf 3244397)) (node (lf 118207768879251) (lf 113812943986823) (lf 127008761233574) (lf 10469998620)) (node (lf 123705863938201) (lf 114912858300615) (lf 4722875450107657584688) (lf 15033172026)) (node (lf 4094009387) (lf 7852433429) (lf 68727329235005) (lf 126458870415456))) (node (node (lf 25840603750407) (lf 136901614280857) (lf 6510338139) (lf 9664151568)) (node (lf 6789122479188201341064) (lf 1646791) (lf 136905372803241) (lf 16241279006)) (node (lf 10773348927599370633250) (lf 62127843418129) (lf 134706483716275) (lf 15435874368)) (node (lf 61026184060971) (lf 14430134471) (lf 576527830432464990) (lf 1015909)))) (node (node (node (lf 10134610055) (lf 131953275011240) (lf 16711753881) (lf 3309861)) (node (lf 7674566190327676371080) (lf 68723839311901) (lf 1859683) (lf 10201096216)) (node (lf 6936696433977169445004) (lf 120410416439435) (lf 68727060930667) (lf 16107044899)) (node (lf 3288670247) (lf 8265082710607389065360) (lf 8121147495) (lf 15369617486))) (node (node (lf 1138699) (lf 4094074901) (lf 120960977617050) (lf 3293509)) (node (lf 14161240211) (lf 1876169) (lf 65427989127207) (lf 10469507100)) (node (lf 35736342749201) (lf 15906513101) (lf 7584210991) (lf 1876014)) (node (lf 58827026571307) (lf 120410953375891) (lf 8389615731) (lf 14362312790))) (node (node (lf 112710479093899) (lf 35737953542169) (lf 123709890978005) (lf 3277173)) (node (lf 14429642899) (lf 118211393151111) (lf 66527500755017) (lf 475166)) (node (lf 123156108116120) (lf 114363102478478) (lf 1085497268139327664) (lf 15704342586)) (node (lf 7315234829) (lf 14295916693) (lf 4722929499901061201980) (lf 136354475212896))) (node (node (lf 113809185431687) (lf 33539064422427) (lf 6376087639) (lf 117657408552976)) (node (lf 50031738724379) (lf 15638077641) (lf 1925227) (lf 1335342)) (node (lf 1417385) (lf 123709085573325) (lf 134156727894194) (lf 16643981376)) (node (lf 495421800352890894) (lf 118211594469526) (lf 8658067521) (lf 133056342933606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136355146301546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622097) (lf 16711950551) (lf 8657969217)) (node (lf 1187857) (lf 549471593488007194) (lf 6375989279) (lf 128652524994576)) (node (lf 120407060603027) (lf 58829979639883) (lf 4501501009324950700074) (lf 1335363)) (node (lf 1876149) (lf 114912858284177) (lf 68727597867093) (lf 15033172035))) (node (node (lf 13356032135) (lf 11289920812058490978322) (lf 1794139) (lf 3244331)) (node (lf 1204243) (lf 576496490458316848) (lf 1089997568963535010) (lf 15369175064)) (node (lf 8117414157133615890572) (lf 1053962173263995018) (lf 110016824868412175078228012) (lf 16644333688)) (node (lf 11342766217) (lf 50033483997203) (lf 13798705064518622167126) (lf 136353267253326))) (node (node (lf 13624254603) (lf 12685090997) (lf 53332555817037) (lf 3162451)) (node (lf 99516339658901) (lf 1630279) (lf 128108608643271) (lf 123155772080156)) (node (lf 35736342732817) (lf 8707854109071898132620) (lf 7449927727) (lf 16643981358)) (node (lf 129204227498123) (lf 1089988771796639890) (lf 8255332443) (lf 128657491050586))) (node (node (lf 774704907479523466) (lf 11511056563710483300376) (lf 123709890928797) (lf 3187075)) (node (lf 252219172996694024) (lf 1035941177416278150) (lf 108807751456828358694338600) (lf 14630469662)) (node (lf 417827) (lf 62127843434573) (lf 65428794531891) (lf 548928)) (node (lf 12685025453) (lf 14832803989) (lf 1056863) (lf 15705350250)))) (node (node (node (node (lf 1204363) (lf 16107143280) (lf 1204363) (lf 1204363)) (lf 62126769446957) (lf 16711868569) (lf 3326211)) (node (lf 97317584773263) (lf 35738222026781) (lf 4722803383716721328160) (lf 9664692240)) (node (lf 119857237680266) (lf 120410416455883) (lf 130307900137643) (lf 14362632278)) (node (lf 56628003266567) (lf 132506252353741) (lf 136905641320661) (lf 16241279043))) (node (node (lf 84122371432583) (lf 1089970077883973778) (lf 4501428942933745877018) (lf 3277113)) (node (lf 10403094675) (lf 581699) (lf 893029) (lf 133051108442136)) (node (lf 18144022470681) (lf 7315628109) (lf 132507057627309) (lf 524334)) (node (lf 15637815465) (lf 120410953392339) (lf 576527280676700216) (lf 14362124374))) (node (node (lf 11476885643) (lf 1515699) (lf 68725718605901) (lf 3211625)) (node (lf 47830836387863) (lf 98531217785703672605851654) (lf 127558852821158) (lf 131951865233436)) (node (lf 53330676293657) (lf 4058707078566841499662) (lf 4722875450107926216784) (lf 13825065018)) (node (lf 128654337392778) (lf 7852433491) (lf 8255135803) (lf 14630748250))) (node (node (lf 43433863553039) (lf 12416524441) (lf 1008927827197264028) (lf 9663922192)) (node (lf 10268876937) (lf 4899528713) (lf 136904835915977) (lf 15435874334)) (node (lf 1466531) (lf 53331750412305) (lf 4501537042520553046066) (lf 15033172032)) (node (lf 15906349229) (lf 423386199232135190) (lf 974959) (lf 16242221170)))) (node (node (node (lf 1543626759) (lf 132503030833297) (lf 16711950537) (lf 3195173)) (node (lf 114910844559497) (lf 68723570860061) (lf 123709890896033) (lf 10200924184)) (node (lf 3394471143134332141580) (lf 120410282221707) (lf 1062978719843958954) (lf 15435874339)) (node (lf 127004935774343) (lf 123709085524113) (lf 1103514964915290292) (lf 119860592590926))) (node (node (lf 900812294115631238) (lf 7852171315) (lf 120410684874907) (lf 3178821)) (node (lf 12013723795) (lf 11953940565911115726914) (lf 1941733) (lf 10940022812)) (node (lf 18144022437905) (lf 15906480331) (lf 7584211051) (lf 14630469678)) (node (lf 8560118009301034123400) (lf 120410819158163) (lf 16712114361) (lf 131955757547606))) (node (node (lf 9887797121271134789642) (lf 12013854871) (lf 68725987057741) (lf 3309933)) (node (lf 10268893319) (lf 127008023060679) (lf 1908841) (lf 286750)) (node (lf 123705863938193) (lf 113813078204559) (lf 132507057660081) (lf 827450)) (node (lf 4094042157) (lf 1745107) (lf 68726792364093) (lf 128657893703776))) (node (node (lf 43432789794823) (lf 136901614182553) (lf 6510338135) (lf 9664200720)) (node (lf 1269787) (lf 15638012103) (lf 8855486620552901755048) (lf 16643981342)) (node (lf 1384611) (lf 62128917192777) (lf 134706483585203) (lf 15704342592)) (node (lf 495422350444281894) (lf 14430134423) (lf 8658067577) (lf 1876092)))) (node (node (node (lf 11208351879) (lf 131953275011216) (lf 1117015867253227720) (lf 3326245)) (node (lf 7674638247921714299016) (lf 95509714816837451367415836) (lf 63229100089443) (lf 113259898847256)) (node (lf 8117288054694580748428) (lf 129206509461643) (lf 62129722712141) (lf 16107462768)) (node (lf 3825541159) (lf 8855446076609772716176) (lf 8121147479) (lf 126457662455886))) (node (node (lf 5033517067) (lf 7852171285) (lf 120960977551514) (lf 3342661)) (node (lf 14161436819) (lf 1745101) (lf 65427854876743) (lf 10469531676)) (node (lf 53328528793617) (lf 14027432077) (lf 7449960551) (lf 15435874350)) (node (lf 58827831877675) (lf 133605092909203) (lf 8389615723) (lf 123159932829786))) (node (node (lf 112711552835723) (lf 66524816023605) (lf 123709890977997) (lf 3309941)) (node (lf 14429642887) (lf 127007486173319) (lf 66527500754985) (lf 524318)) (node (lf 123156108083344) (lf 114363102445710) (lf 132506990543024) (lf 16107044922)) (node (lf 11879686315) (lf 1810645) (lf 4722929499900524331068) (lf 15033401440))) (node (node (lf 79174434898054) (lf 67624059232299) (lf 6376087631) (lf 119856431841296)) (node (lf 32437673615379) (lf 1908937) (lf 61030211084363) (lf 475171)) (node (lf 1482921) (lf 132505178595533) (lf 134156727763122) (lf 1015872)) (node (lf 1450033) (lf 15101255893) (lf 8658034801) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205e340820b0e71 0x1cba293c4af0a4d 0x19da40cc20b042a 0x206e40c86730412) (w 0xdb429d84790699 0x14e429d879e903b 0x208629e873e903f 0x208e15782b50985)) (q (w 0x20960b181690989 0xd72413c2fb0589 0x130a414c36105e6 0x20843fd482b8b3a) (w 0x14e42a387429043 0x1ac0fc482d9042 0x20c610382ac905f 0x1fa419c28f0555))) (q (q (w 0xe041ae48358096 0x20e610a82ac906f 0x133241dc1050ea9 0x1034162483d8946) (w 0x13642ce85ac907f 0x210e13282ac9083 0x504422c47b0921 0x1f14082875a908f)) (q (w 0x212e2e785f49093 0x21363fd837b0d09 0x213e379837b0cdd 0x13ea428c31b0871) (w 0xccc41348538352 0xb1242ac35f104f 0xb1242bc381070e 0xd8c24848598626)))) (q (q (q (w 0x217610482ac90b7 0x16b242fc28f0d9d 0x17343a9486189ae 0x167c3d948638b96) (w 0x14fc3fd48658b3a 0x16943dd48678a6e 0x1cd2432c8650ffe 0xd82434c7470b3e)) (q (w 0x12421f485590aa 0x11d423d86e690d7 0x1efc24086e890db 0x7040fc486d90da) (w 0x1b6c438c6dd10df 0x50409e868090e7 0x1854333862890eb 0xa9a314c175044e))) (q (q (w 0x9242cc48778522 0x21e610481f68493 0x138610284e10aa1 0x17dc43dc4d90b61) (w 0xdfc162487d8b3a 0x220617982e710ff 0x209a441c2910551 0x10f424d888587ae)) (q (w 0x1c3c00a4887887e 0x222e13780f49113 0x1b9a446c47b091d 0x42400a488f88fa) (w 0x17043b24891820e 0x17f43ef48938ea6 0x1c044488752912b 0x1c4e3898014912f))))) (q (q (q (q (w 0x5244cc72b0029 0x1c5400a489b8e0a 0x1c063808014913b 0x187c15b86110c7d) (w 0x22861c182c4913f 0x2282451c2db06b1 0x100c41f48a188be 0x43c007810c907f)) (q (w 0x43e1be82c4821b 0x1ef2452c7730ed2 0x1e52453c6f9090a 0x1daa454c6e3090a) (w 0x1b92455c6df090a 0x22a645484870906 0x2052456c2230505 0x185a457c7bd0b3e))) (q (q (w 0x18b60ba862d0cd2 0x22c63d6859f0fb9 0x622459c5bd0bb9 0xada387c7b10e1e) (w 0x1cac0c448b58c6e 0x167c3b1472b8fee 0x167c37b48b78ea2 0x14ec37148b98dca)) (q (w 0x151c27248bb8de6 0x184430f48bd8a7a 0xc7421f461182ea 0x121423b86e88c3f) (w 0x12cc25c857c917f 0x1df42cd877a9183 0x1dac2d1877a9187 0x231e0278014918b)))) (q (q (q (w 0x123a464c4a30a25 0x17dc37c48cb88ee 0x17f42fb877c919b 0x2004274880e919f) (w 0x234e1d4842e91a3 0x23563db84e90f65 0x235e39f84e90e85 0x1cd246cc6030e5d)) (q (w 0x1fa46dc6db090a 0x23761af8359009a 0x237e37684850f61 0x126c1ac83350589) (w 0x1d742e787c691c3 0xfcc39a486390c6 0x23861be88e091c7 0x239639984870db5))) (q (q (w 0x1eaa447c88f0dc9 0x223e44784850902 0x1b8a473c31d0871 0x1bc2474c6ef0a8a) (w 0x1b72475c6e30a82 0x1b52476c6f90b86 0x17d2477c291051e 0xa3c36548f18b7a)) (q (w 0xa3c3b048f38eb6 0xa743a448f58da2 0x15243b448f78d72 0x1f3247dc72f11f3) (w 0x1e9a47ec6f70902 0x1eea47fc6f7090e 0x9a2480c6f7090a 0x52134c7f10c5a)))))) (q (q (q (q (q (w 0x1c2c00a462d8dfa 0x1eb423d86e48e17 0x11ec37748bf917e 0x127c37849038faa) (w 0x127c3eb49058dea 0x241e482847b0fb6 0x2426376847b0fa5 0x1c5638a847b0db1)) (q (w 0x242e25984b90af5 0x66a486c52f0ab1 0x6a42b0419b82d6 0x14e4401490f834a) (w 0x16843dc49118a7e 0x3e436549138b4a 0x16ea48ac75b0dde 0x158248bc4b50972))) (q (q (w 0xe7a48cc2fb05fe 0xd7c1b082fb0666 0x200c2a187429237 0x14f429b8740923b) (w 0x1454254491d923a 0x150c3eb491f80a2 0x1efa491c7391243 0x249636387df08a2)) (q (w 0x249e25b833d0a69 0x24a615d82bf073d 0xd7a495c5850b5d 0xa74154492d85be) (w 0x24c60e08284925f 0x179c4184933852e 0x24de28e8506926b 0x147449cc4d90a9d)))) (q (q (q (w 0x24f60d5821a9277 0x154a49fc51d0bb1 0xd7a4a0c37b0416 0x12dc299494386c6) (w 0x17cc2f3893a928b 0x251e14b85de9277 0x17cc4a4c1c103f9 0x182e333860a9297)) (q (w 0x25360ba80070c2a 0x157a4a7c5850ded 0x253c37c495183fe 0x254e10381f8929f) (w 0xa5c45949558be6 0x256617982e892af 0xd7a4adc51d0bbd 0x16142b8495d804a))) (q (q (w 0xd844ac835c92bf 0x25860dc828492b3 0x220a4b1c1ff0555 0x7fc15649658bce) (w 0x25a624f850a92cf 0x25ae3b181c10e8d 0xb124b6c04b0391 0x2d400a496f870a)) (q (w 0x146c2ef4971803a 0x25d614b85dc92e7 0x129e0b884b3094d 0x25de02780510a31) (w 0x14624bcc31b06c1 0x15524bdc04b009a 0x17cc2f3837b0416 0x11e423d86e292fb))))) (q (q (q (q (w 0x1e6424386e892ff 0x21b418d897f92fe 0x260e14782a89303 0x154a4c2c06903f1) (w 0x1c5400a49878a36 0x1ce423d86da8e2b 0x1f5c23d86f09313 0x26361da84389317)) (q (w 0x15624c7c38506bd 0x17b4285499189d6 0xa2415549938be6 0x265e28d8558932b) (w 0x191e31b86670c8d 0xc2431b86670c85 0x16143d44309856e 0x228622e88a08c87))) (q (q (w 0x1a224ccc31b0881 0x8244cdc743040e 0x266e40d899a933b 0xb124cfc81b0aa5) (w 0x26861fe82d107fe 0x1da44d1c4870dbd 0x269e23d86de934b 0x11024d4c3d70589)) (q (w 0x14742a949ab8776 0x26be16d8360935b 0x26c63b483831149 0xd724d9c45f087d) (w 0x117c16249b58092 0x26e622f8438936f 0xa5c35e49bb9342 0x26fe24086de937b)))) (q (q (q (w 0x9c1fe49c18eda 0xf7c16249c38046 0x271e19d82fb138b 0xd624d3c9a70edd) (w 0xbd417349c985a2 0x1da44d8835e9397 0x25d62c28974939b 0x15642af81af09f1)) (q (w 0x274628d8508939f 0x274e1ff84050589 0x10f24eac2dd07f9 0xb124ebc2c507be) (w 0x16142b649d9882e 0x254628d895093b7 0xc3c3b989d31155 0x9e24eec9a71382))) (q (q (w 0xcd421e427982fa 0x27764ee89a493bf 0x26924d1c9a31361 0x1d2a4f0c9a306b6) (w 0xd643b449e38382 0x268c4ee86df090e 0x269c45583fd075e 0xf6416249a39382)) (q (w 0x279e20288aa93cb 0x226c45580bd1375 0x1dcc1ae80210092 0x268e3b689a313ba) (w 0x26924dbc45d136d 0x279c16249a39346 0x1db43b9845d08be 0x27743b689a3087e))))))) (q (q (q (q (q (q (w 0x5f410f49a3937e 0x1bc0fc421f8442 0xdf41d789a08443 0x121c3b687691362) (w 0x1dcc36f88ab0902 0x274a4d1c9a71346 0x1dcc4d389bb88be 0x2776187835a937f)) (q (w 0x10141ff89d3114a 0x25c405a889b004a 0x10f43b487050ee6 0x269c4d186df090e) (w 0x26fc21e4705937e 0x22940288438914b 0x2782382c9bf0e0a 0x2692452c0510092))) (q (q (w 0x269c452843f063a 0xebc4d183fb137e 0x121c4e648a58e0a 0x229444d86df003a) (w 0x1c141fd80b9075e 0x1542382c9a3134e 0x1c144e048a589b2 0xe0c08747059156)) (q (w 0x22ae2f9886e821f 0x524b8c38906b1 0x11fc3e146958d2a 0x182c31b49a38f3a) (w 0x52305c2b7000e 0xe54162417782ee 0xae415f8422872b 0x269626b85ba8c6f)))) (q (q (q (w 0x5d24d3c20b03f5 0x160c2ee489f913e 0x270617d849a937f 0x273639984830e69) (w 0x278639a847d0e6d 0x12924f3c4510bbd 0x11e439c44a58966 0x18243bf49e98e66)) (q (w 0xbd417249eb8bf6 0x11b415f846e93db 0x11be1bd849088db 0x10f44f7c3e50af5) (w 0xc6c1ac49f1876a 0xb2c399810f13e7 0xb1c39e84a30e7e 0x27de17a83fc93eb))) (q (q (w 0x27e62f685e907e1 0x10e44fdc4430919 0x11024ffc3bb13fb 0x132c25349df93be) (w 0x280e14882829403 0x17d2502c59b0be9 0x134a503c4750bf6 0x15ea504c2fd05e6)) (q (w 0x3e41424a0b8946 0x10e40288324941b 0x17f44974a0f887a 0x284630182a8925f) (w 0x17d2299c3410a65 0xdb41a74a138c0e 0x14742824a158a76 0xe250bc5bf0a6e))))) (q (q (q (q (w 0x158250cc01b05f2 0x4142184a1b89d2 0xeac1d1860a943b 0x106420982c4943f) (w 0x7fc26b85609443 0x288e13282ad0b62 0xe524ecc41113b1 0x3ec2184395871e)) (q (w 0x14ca512c5cb060e 0x14ce2b0855903d6 0xb12513c3070a15 0x28a648c855b0a5e) (w 0xfca515c36f0921 0x9442674a2d819e 0xebc19145b58b6a 0xb6c1fe4a2f858a))) (q (q (w 0x170422484309463 0xd7c00f88dc9467 0x26d602889b4946b 0x17d251bc5490be9) (w 0x20b439f8a398b3a 0x136c1bb854e9477 0x28f61dd873689b7 0x28fe2de85c10e8a)) (q (w 0x1762520c36d0a9d 0x2902521c4490b82 0x112c2464a4189b2 0x17d42e08748948b) (w 0x292627684ce948f 0xda42484a4b832a 0x293e224848c949b 0x135c2614a518e92)))) (q (q (q (w 0xa2409286b894a7 0x29562ec85db08a2 0x17d252bc45b0919 0x296e39f8a598a8a) (w 0xada52ec4490e91 0x170c2fa463f8c7e 0x14d40cb8a4894bf 0x4ec5284a498312)) (q (w 0x1d0a528c6db0902 0x294434b48419082 0x20aa530c40314a3 0x9544d04a6389b2) (w 0x298439c4a658e7a 0xafc1f0857f14ca 0x299624e882a94c3 0x1cb4148814f0551))) (q (q (w 0x29a61b1848e94cf 0x2942530ca610e6d 0x17042fa4a51882a 0x1044528873894d7) (w 0x29b6224848a94a3 0x20b449c4a6f8e92 0xa4439649398e86 0x29be1b18a6e94e3)) (q (w 0x24e2539c2e906b2 0x1d1c539873912e2 0xba41ac836314a2 0x1cfc28d8a6113c2) (w 0x151452049398e6e 0x294623f85f49483 0x29862a287490b82 0x1cfc20087470b3a)))))) (q (q (q (q (q (w 0x29862d28a6094e7 0x1cca53ac4110e71 0x29cc39a873f14c2 0x24e639b89390e66) (w 0xa0a261c49d0985 0x1cb42e18a61852e 0x224435c80f70446 0xf943a4857f0dfa)) (q (w 0x224649c84410872 0x295249cca590e65 0xf842bd4a558b82 0x224453bc50d14e7) (w 0x2106420873e9123 0x29e614b80fd0505 0x1fa53dc3630a9d 0x10043a34a7d82b2))) (q (q (w 0x11d439f8a6b0b3a 0xafc39e89d30e72 0x2a060a7848c94ff 0x1cd4541c5a50be9) (w 0x17044f0873f150b 0x29fe39b8a7f0e6e 0xd62543c1051405 0x122a544c35d0042)) (q (w 0x16945354a8b86c6 0x741b04a8d8e6a 0x1ce2547c9d505ba 0x2a241b1838914da) (w 0x17cc41685450e66 0x1cdc448873f14fe 0x290652087469123 0x1d2253fca630e8d)))) (q (q (q (w 0x1cb2448ca771122 0xf7c21c4a9194be 0x224653b88911527 0x29ca53bc3891511) (w 0x22464488a958946 0x1d1c3a485fb14e9 0x1762448c89111b2 0x17e42bd8a758b06)) (q (w 0x17e42fa4a978e92 0xd6454482e89533 0xdec09f848e9537 0x5403d86db0ce6) (w 0x11d437e835d1512 0x9c44d2854e953b 0x1cfc520873306da 0x8a40c48a9d0e66))) (q (q (w 0x1cf437e8575045a 0x112441687430bf2 0x269453a857e934b 0xcf419b851b152e) (w 0x14a43a185f90a5a 0xb143a484490b82 0x153a4d2c73d1122 0x101c53f4a4189ae)) (q (w 0x1bf44b68519093a 0xb1c416873f0e86 0x29d61ac835d1536 0x1d0c2fc84071519) (w 0x29fe23f882d0e7e 0x29fc546ca390e8d 0x20b439f87430bf2 0x1ccc23f87490b82))))) (q (q (q (q (w 0x14b44d2873914ea 0xb1419b8529067a 0x7224d2c8910e7a 0x10e439b4a75809e) (w 0xb141a08337134a 0x133a4d2c73d1122 0x166453fc4f1032a 0x15ec2c082450312)) (q (w 0xb1429689a50946 0x224639e86fd1122 0x1b6c4d2c105085d 0x112423a8a978e5a) (w 0x22441d087490b82 0xb2c1f64a9d8e72 0xb2c23b83ec953f 0xcf419b8a9b0e66))) (q (q (w 0xeec39a873f0b4a 0xed416283a10e72 0x1cf44488a9d0e6e 0x2a862e1872c953b) (w 0x2a6c39989cd153d 0xe844ec8337067a 0x2a7420387350b4a 0x2a7639f873d1122)) (q (w 0xd62551c52913b1 0x29443994aa587ea 0xeec51f8737154a 0x28fe39f882d0b3a) (w 0x2946165859d07d9 0x2942552c3710a9d 0x1cd454d8733139a 0xcdc19e8749147e)))) (q (q (q (w 0x1d1c46c88910742 0x26a251fc73f153a 0x224451f8a518e7a 0x26a629489a8947f) (w 0x28fe448873d147e 0x2a5a54ec36d0915 0x146254bc5f10bd2 0x14d421681e5060a)) (q (w 0x112454b4aa7857e 0x29d421f4aa98742 0xcdc1a0852d0a32 0x128c53ac3b5058a) (w 0xb1429681889557 0x1462556c3db0b22 0xcdc296800f0392 0x15f2557c2c5078a))) (q (q (w 0x299c34b4ab1849e 0x299e12d82730e5e 0x2ace2c882290af9 0x1cdc1e088c7087d) (w 0x133c28c81971486 0x1d2427883370682 0x160c1ed8aad058a 0x224428d873d0dfa)) (q (w 0x13320cbca3f0946 0x153c26b88c787ea 0x228c399853b06da 0xb141e28337067a) (w 0x15f405f851b0e7a 0x224451f84a3032e 0x11d42e08449154e 0x22441d0873d084e)))))))) (q (q (q (q (q (q (q (w 0x65e3a18a3f0946 0x65c521caab0e6d 0x1cf44488749147e 0xf6c55741978dfa) (w 0x109c51f84a30dfa 0x2a9e39e8891080e 0x2fc555c3d70789 0x128c2138aa70afa)) (q (w 0x65c39c8407147e 0x29d439b41979122 0x224439e86fd032e 0xb920cbca3f0946) (w 0x133c0138015063e 0x79427d8519099a 0x9c1724a7582fa 0x2ab62668aa7899e))) (q (q (w 0x214e266885309a9 0x1d242be858314a9 0xd1405e80bf0166 0x1cf416283c50682) (w 0x28fc25188910a36 0x4141424a55884e 0x224255ac291155f 0x214c52a8ab787ea)) (q (w 0x65c51f873d0946 0xee453a853494ab 0x224437e8a55057e 0x1cf42518853156e) (w 0x1bf45218197147e 0x65e51f88910e7a 0x65a51fc01f06bd 0x65e448873d1352)))) (q (q (q (w 0x17ec3a18aa30e71 0x23643a387490bf2 0x29b20cbc73d032e 0x53c248489188ea) (w 0xdb444849a98e5e 0x12c537835c9123 0x290e188851508ea 0x9640e4817d0335)) (q (w 0x8b406e857f0b6e 0x29b64168a6a94ab 0x1bf45218a550029 0x290e1888a8f0a2a) (w 0x290a52ac449091d 0x22443994a43832e 0xb1452187490e86 0x4d44ff48918e7a))) (q (q (w 0x1ae424486db1312 0x1cdc18a843908ca 0x224639e82c51122 0x224644884070e71) (w 0x1cb44ffc105050d 0x29be2fc87489487 0x29b639f85a514d9 0x169441684771521)) (q (w 0x2a6a53ac73f0e6a 0xb140878ab78622 0x273453687349573 0x1cf453a87391572) (w 0x29b63a18a6f1122 0x1cdc4dcc3151371 0x29d439c8a6d1577 0x29bc448873d058a))))) (q (q (q (q (w 0x13da448c7490e86 0x55c3394a6d8352 0x29be1b183710936 0x29d62c882290afd) (w 0x2af62dd82730841 0x2afe1fe80db0849 0x17fc23a85c11519 0x1662546c7390e8e)) (q (w 0x2ec0e4857f0306 0x1cdc4ef804f002a 0xc445478515151a 0x1cf416281970dfa) (w 0x18f631e82b6951b 0x2b061b685ff0915 0x112439b83150871 0x1ccc4f48ac10886))) (q (q (w 0xb1439f8739151a 0x1d1c41687430e7a 0x12042fa4a8d9122 0x9142cc4ac38b82) (w 0x1b6a562c57b0b02 0x1d1c2ce85ff1586 0x2aec39f8743105a 0x224439e82c5151a)) (q (w 0xc445458a9a951b 0x17fc2248ac10e66 0x2aee39a847d0e8e 0x2ae439982cb1055) (w 0x20b41628abb0e72 0x1cfc3a1874709b2 0x1cf44488ac5093a 0x2b02415ca8d0e6a)))) (q (q (q (w 0x2a6c39c8733139a 0x10e4221833b08be 0x2a344158737062a 0x1d1c3a1873d058a) (w 0x17fc2d6482b9122 0x1d22448c4d90b3a 0x77c4b6482b9056 0xdfc28a835d0abe)) (q (w 0x53c3974a8d8622 0x2b0634b848d1577 0x17ec399847f081e 0x17042fd8a850892) (w 0x1ccc23f873f0a8a 0x65c162882b151a 0x722542c6fd0e7a 0x1444289831903be))) (q (q (w 0x1cd42d282cb0986 0x15642af84d7080e 0x15145428739071e 0x65c37e8a8d0e66) (w 0x20ac39e82c50e7e 0x2a161bf89ce8633 0x20ac39e82c5032e 0x1ce423a89390632)) (q (w 0x1d1c2ce85f70b82 0x273a49cc3190e7e 0xc6449c8a8d871e 0x20ac39e82c5032e) (w 0x1b41a743198e92 0x2b0e0ef855e9273 0x10e4027833b0392 0x294c2ac4ac793be)))))) (q (q (q (q (q (w 0x2b2e03683509593 0xc5428a86fd158d 0x191e32382b68dfb 0x20ac18c86fd0e6d) (w 0xc660cb873d058a 0x1b6c37ec1410e5d 0x109c4f08a4f1057 0x276439c87490bf6)) (q (w 0xc6415f873d0802 0x2b362d28a90958f 0x2b34567c5fd0e5d 0xc6c3998545139a) (w 0x1cfc20087351526 0xc6456387370e92 0x28762e78a1c958f 0x2b362e780fd0861))) (q (q (w 0x2a42545ca8b139d 0xc62548c7330a8a 0x6e45214ad187c2 0x14842a74a438446) (w 0x28ee2e08a3a95a7 0x290e2e08a430db5 0x1cf42248a8b1475 0x273a51dc747032e)) (q (w 0x1ce4535882d0712 0x1cf442887371476 0xf7c3a4873f0b3a 0xc645638747032e) (w 0x1d1c2ce87491522 0x1cb251dc73f158e 0x2ec0854a8b81fa 0x118c28a8441009e)))) (q (q (q (w 0x2732548c8510636 0x1b6a4f4c9e907fe 0x2b5e39b8ad58902 0x15fc51d89e91522) (w 0xc6618c819715a2 0x144c28880530645 0x28ee221848e93d3 0x2b1c3a388d90631)) (q (w 0x2a461ef849a8633 0x1cb42e18a030e5d 0x16cc5564ac781ee 0x2a5418c4ad1880e) (w 0x290e5218748952b 0x2a5416283150e6e 0x128c2c085110e7a 0xc660cb83191192))) (q (q (w 0x284254ac4e90ab1 0xc6256cc14304ca 0x5c42524a5194a2 0x8be0b7822e894b) (w 0x12a22cbc4b90b2d 0x5b40e444a982e2 0x72e0b681ca8393 0x9220e6c16d0399)) (q (w 0x12e42cc42498972 0x73e0b681ce8b33 0x13ea27bc4b509ed 0x12dc29a44fb896a) (w 0x14c625b85308a6b 0x70a27cc4b509f1 0x12b427241c382ca 0x1636258858c89cb))))) (q (q (q (q (w 0xc32423c609108d 0xac4185430d8562 0x7160b281c48617 0x162a273c4ad09cd) (w 0x59c113458b8962 0x14962578524844f 0x6421d6c2b30759 0xabc167419182c6)) (q (w 0x12860b484a0859f 0x28ca45ec4ad1179 0x17fc2704a3388ea 0x11be302846e89c3) (w 0x9a2314c1670c51 0x5b44b642698e4a 0x24ce2e1893292db 0x247a503c5c1140d))) (q (q (w 0x11dc1f9491f82e2 0x2b6e2e0842c88ef 0x280a56ec6090919 0x11e42484a038b86) (w 0x28ae2438a2a95bf 0x28b2570c475149d 0xacc50f4ae388f6 0x2b96302854e943f)) (q (w 0x2b2a573c475085d 0xae44704acb890e 0x23c62fe88f091c3 0x238a574c6030921) (w 0x3452448e391b6 0x183630680069493 0x5d2003c60f000d 0x185c0ba460f8c2a)))) (q (q (q (w 0x185e30c81748c2b 0x5d230cc61b02e9 0x18e415b41758c3a 0xade31d82b68c37) (w 0x169a2a5c6590a95 0x199c32545a78cca 0x188633386208c3b 0x152a312c6670c49)) (q (w 0x19a430a454b8cce 0x186e334861a8c2b 0x186230bc6630c2d 0x196c15b46198cb6) (w 0x184e3248612856f 0x183231cc6490c81 0x192431e460d8c92 0x18ae31a862a8c77))) (q (q (w 0x52003c635000d 0x5ec00a416b82d6 0x5c60b8801482f7 0x520b0c1610029) (w 0x5bc00a416d82da 0x5e60bc801482df 0x5231ac7070029 0x1c6400a463d8db2)) (q (w 0x192639180148c83 0x52325c71f0029 0x1c9c00a46598d6e 0x198e38d80148cb7) (w 0x62200ac6710029 0x440c4400d801a 0x4e00981888023 0x62625582b50941))))))) (q (q (q (q (q (q (w 0x1382250c4b30951 0x17f443b44a98a7a 0x199623c8a1489c3 0x21e2333c4811439) (w 0x13c48f46698a7a 0x1ade09f8a2a8ce3 0x238236cc5fb15c1 0x12dc52447078582)) (q (w 0x1c6e1d083ec8e33 0xb2c39f85a50632 0x278439a8ab90e66 0x294415f873f0e7a) (w 0x15e452185128e3f 0x962391c319032e 0x13142d8818b04b6 0x2a343a147278b3a))) (q (q (w 0xfdc3a3872709b2 0x127439f873d080e 0xc6452881970afa 0x21043a347238e46) (w 0x14441998407139e 0x65c39e85830ae6 0x18b2393c31914a2 0x1454544835d0096)) (q (w 0x15141c787330622 0x1c8a43bc73f105a 0xc641df88770e4e 0xd62391c19714a2) (w 0x2b3c3a44727858e 0x1cdc38f872310f3 0x19cc03686da8e3f 0xd1c1b1839106a2)))) (q (q (q (w 0x10fc02781c903c6 0x1ccc18a851508be 0x21dc28889f5139a 0xf0418a87351572) (w 0x65c39e871f0776 0x78e52882bf0632 0xb7c38fc19909a9 0xee4191816d0e47)) (q (w 0x21de02982c5076a 0xf14470c2e10e3d 0x218248fc0bf02de 0x27d63a38aad10d2) (w 0xefc1fa871f02d9 0x15f42c18ad113ea 0xc4415f8053123e 0xc644648877062a))) (q (q (w 0x65c25185110e7a 0x23643a3471f83c6 0x1c7c48f857d15a2 0x21dc15f83150622) (w 0x232402983190e7a 0x78c0cb84a30a22 0x5f427c856083c7 0x273c38fc94503d6)) (q (w 0x2366252857a90ef 0x1cf416283e103c6 0x247e39e82c507ae 0x27d6008800d02dd) (w 0x172c50ac53f0be9 0x2b542ce81e30e82 0x290e2e585f49457 0x1d1c39f8a2b0e6d))))) (q (q (q (q (w 0x1cd44f08a829457 0xd042af49e1880e 0xf1405f857c9493 0x2a3639e8ac494a3) (w 0x137626e84df113d 0x28aa26fc2910555 0x172c39f853f13c2 0x21e40f187410e6e)) (q (w 0x27342df8a8293c3 0x2a3420387490e6a 0x14fc2528439061e 0x117c15f87410e7e) (w 0x1cd42d28a14939b 0x27844e6873f0776 0x1d0439685cd123e 0x27341dd88db03c6))) (q (q (w 0x247e4f081e3123e 0x2a6a4e6c0cf0db5 0x21e448f49e1861e 0x27be1ec89ee923f) (w 0x28ae2be83db0b01 0x290a541c307142d 0x24742fa4a8d8a82 0x2b562a085f4959f)) (q (w 0xd64575c04d064d 0x2bbe2638aed86be 0xffc4ec8869148d 0x283c39b85410e7a) (w 0xb141ef87410692 0x2512523c1e30e7a 0x2bc62ac856103d6 0x29ac48e838915de)))) (q (q (q (w 0x9941544aef884e 0x21a4577874895e7 0x1cf416283ff13b2 0x247c523873303c6) (w 0x1d0450b8742948f 0x10f4563874895df 0x15fc1118a470e6e 0xf8439e82c507be)) (q (w 0xb14539873d058a 0x1cf416283d70e7a 0x291c1ff88da948f 0x17d2523c73d058a) (w 0xa6c3084a738b7e 0x279e14b89e68537 0x17d2563cad50e81 0xa445794af590d2))) (q (q (w 0x2be62288a2495ef 0xf12545ca8b0861 0xdc449c4afb8172 0x2bf60ab849a9273) (w 0x1cb257fc4690722 0x2c0e2e58b0193ce 0x11a45378aff133d 0x24745238b030d72)) (q (w 0x78c3a087430a3a 0x29be53882aa933f 0x4b440c8b038e5e 0x11a457f849b0ce6) (w 0x20661be8b010d72 0x1cca545c4511515 0x172c523899f1032 0x78c3a087430a3a)))))) (q (q (q (q (q (w 0x267e441872c9033 0x4cc24d84690d71 0x1cb2580c38f025a 0x172c5218503156a) (w 0x259c2af45038db6 0x126c0aa86b8960b 0x29ba545c3411516 0x140c545855f03fe)) (q (w 0x172c36d872f1602 0x1d044348423071e 0x140e52382bf03c6 0x7fc24d812d1605) (w 0x140c27485610a66 0xe3c48f81e30e7a 0x4e44cf4503948e 0x29be39786db04ca))) (q (q (w 0x101c20487470d2e 0x18b2281c8190a06 0x20660088013001a 0x287a545c3a10afd) (w 0x140c3a44a1f8592 0xde0d380368a07 0x1582580c4e90a65 0x1d22583c4e912c6)) (q (w 0x78c3a085f50b7e 0x10e448e83bb10d2 0x117c0f18333071e 0x2c2652385030e6e) (w 0x2a2421f804900fd 0x1504399830f06ba 0x5643a0874914e6 0xafc0f188690846)))) (q (q (q (w 0x1cdc584845f0936 0x2bba585ca470a06 0x1d24562849d160a 0xcdc397812d0e7a) (w 0x1a5c21c8265060a 0x1cbc58584090776 0x117c15f81e30936 0x1d1c52385030e6e)) (q (w 0x266c4d64b099612 0xe441c78743123a 0x2c2e3a4874106c6 0x227a586c5bf159d) (w 0x177c2ed81bf07a2 0x1cb41648291050a 0x97413083590e66 0x33c1f7899f058e))) (q (q (w 0x16fc37d87310e76 0x10e421f83a101ee 0x176c2c1857a8df7 0x55c50b88f7093a) (w 0x14742df89390ce6 0xf4445a49398e92 0xa442ef85db0c3a 0x285c1f781890592)) (q (w 0x16fc19587310e76 0xe8439680cf0a3a 0xc1418787331272 0x247428e86db0df6) (w 0x12ec3a085650e86 0x126c09687490656 0x1bec36d461d88be 0x13a42ac851b066e))))) (q (q (q (q (w 0x4b420d86970c3a 0xcac3978b0b0936 0x1cd43a0874908be 0x140c39b8b09080e) (w 0x78e523891f03c6 0xff2281c3bf07f9 0xc3c472461d85c2 0x117c46d83bb0872)) (q (w 0x21e452381e315ae 0x1bee24f856c83c7 0x22d62cd85c70be9 0x2b6a469c5c711a5) (w 0x15a4217491f860e 0x177c28d855e9273 0x177449c8a78933f 0x24e607e82970b8e))) (q (q (w 0x1a5c36d80cf07e1 0x14ec2fa4a4782aa 0x2c2614e85dc95b7 0x2c2e2c285c708a2) (w 0x1464587c1e50a69 0x2102589c5111623 0x166c4954b158b0a 0x2a7c39f492b84ca)) (q (w 0x2a7e1d48a9e962f 0x1d0a58cc5851121 0x2c762cd8b1b95b6 0x10dc4da8a890c59) (w 0x1d042e28ad4963f 0x2c8e2e485f49643 0x29be34b8a6f0e91 0x1d1c39e82c50826)))) (q (q (q (w 0x1504183834c964b 0x255e2288956869b 0x14862918521113d 0x994593c2911421) (w 0x171c2b58a789653 0x1cf420882c48ad7 0xc6c5894a79964a 0x24e622889389627)) (q (w 0x2cae07d8451085d 0x49c09180af0195 0x2cbe01083fc965b 0x1d0c430c8610ab1) (w 0xd0419d88b50a76 0x2c72598c5850b36 0x2cc42e3849b071e 0x78c3a28a790e66))) (q (q (w 0x166c29488609663 0x2cc43a348618b0a 0x2062598c7370e92 0x52c56e48198e7a) (w 0x2cd654e87429667 0x17d4216834b0915 0x1de03b860a8697 0xd2a272c1a309c9)) (q (w 0xe8454b434b8752 0x2a5e2c285d88c17 0x1332292c6550a49 0x128c59bc2d709d6) (w 0x2cee2518ac49673 0xb341f9801706a5 0x2cf6415848c802f 0x163259fc4a30a21))))))))) (q (q (q (q (q (q (q (q (w 0x134a2c6c5b10476 0x16342d64b41832a 0x297652e8b3c8b1b 0x20f252cc86914b1) (w 0x2b125a1c19709d6 0x2d0c15d82c70e36 0x21a439a873d032e 0x1c6e2a087410946)) (q (w 0x1cf416283b50631 0xf0416c862c9687 0xaec2758ac5107a 0x2cfc02983151686) (w 0x1cf4251871b1192 0x16ba38dc5410e82 0x186c32785ad09ca 0x1534398873b09cb))) (q (q (w 0x124230dc58508ae 0x21a430d83691056 0x1c6c3a487470e8a 0x296439f8af50e6e) (w 0x114c3a4461b94ba 0x186e4348b1b0c36 0xc62327c58509c9 0x144238dc3bb1672)) (q (w 0x134a52cc529062a 0x41c31682e11386 0x270e21c843d0642 0x77c33983930ab9) (w 0x13c36d81c90d6e 0x14a418a8515087e 0x135c4e183af058a 0x1ae432782eb0b5a)))) (q (q (q (w 0x1cf422d84570b0a 0x1d1422187310e76 0x1d0c2a087410e36 0x1cdc2a2873f0a76) (w 0x29743a3874908a6 0x424316464f8c36 0x1c6e21c843f077a 0x2724e1c0d907f9)) (q (w 0x193c2fa4af58672 0x187606f861c8c9f 0xce407880f30139 0x209c507842504b2) (w 0x128c17a84cb0ce6 0x16041fe86b707c2 0x37436d80850afe 0x14430e862d0176))) (q (q (w 0x1d141dd8439087a 0x193c2ce859b0e7e 0x12243a383490e7a 0x297439b861b0886) (w 0x186e308865281e3 0x1772078c0f11679 0x193e397872d0522 0x24fa52ec1410551)) (q (w 0x4244d5493f8b0a 0x2d162de87489673 0x1d22019c033036d 0xb6426a41b79542) (w 0x10fc0278518968f 0x2d1a5a5c3211693 0x3c25a3c62d0332 0xbdc26740f1836e))))) (q (q (q (q (w 0xdb424841b789aa 0x2d3e12d82a8969b 0x15625a8c24b0b31 0xcd44f44b5386c6) (w 0x3025aac4a3167e 0x2f41e34b578186 0xc544dc8b59887e 0x29ba5adc2bf08be)) (q (w 0x1ce459287470832 0x3c439c8b5b01e2 0x1d1c1c7886094df 0x2c74078873914f2) (w 0xe5424d48618e8e 0x1d244e08860963b 0x21a439b83a9148e 0x1ae407887390e6a))) (q (q (w 0x1cdc3a4858512ae 0x9ec2ee48618e8e 0x21842218571085e 0x1cd453787370752) (w 0x1d243a2858510d2 0x9ee4348ac70e8e 0x1cb22b8c2ff15e1 0xb1c266427b84f6)) (q (w 0x15fc07b88ac90c3 0xbd441e4957887a 0x296c0f184eb1383 0x9ec078873910d2) (w 0xf1213dc869158e 0x2c6a523c323001e 0x1cba13dc86904f6 0x2a8413d48f191e2)))) (q (q (q (w 0xffc58e427b8e92 0x24c0ef806694df 0x157c28886710232 0x14a421f83470a2a) (w 0x29bc4e9838f062a 0x1ce413d8b1b0e7a 0x1d142de859b01e2 0x2812550c7470e92)) (q (w 0x2a845634b258b7a 0x1d243a285bd0b36 0x23dc4594aa18e8e 0x1ce4550844308c2) (w 0x1d142c2872f01e2 0x2c12550c7470e92 0x150413287410a52 0x274c2048b250d2e))) (q (q (w 0x1cf4537812d0932 0x3c439c827b0e92 0x166c3978b1b0e8e 0x1d1c3a487450b7a) (w 0x12542028b3096bb 0x3c439c827b0692 0x78a550caa116ba 0x1ce413d8aa1080a)) (q (w 0x13ac57840f181e2 0xc9421f427b8572 0x283c1e3800f017a 0x2cc6183834e9543) (w 0x123a5aec6110cc1 0x118c1624b5f88b6 0xd045874b6188ca 0xb12587c5110a32)))))) (q (q (q (q (q (w 0x29a45834b638816 0x185c31381c294d3 0x1cfc2d085f48387 0x2d961b6848e960f) (w 0xd8c1b68b010e85 0x1bf45814b678e7a 0x1d241b1856103fe 0x3c429d874309d2)) (q (w 0x27b2581c5450e7e 0x133c013862d077a 0x22142ac4b69899a 0x10fc1908b690a1a) (w 0x2da6274873d087a 0x100421c83150589 0x9c4f682f507ea 0x15625b5c4cd099e))) (q (q (w 0x12425b6c5290726 0x2d8c1e34b6f8dfa 0x2d8e21c80bd07ae 0x2c0e39c8b0316dd) (w 0x2d8c2868b5316dd 0x2dac35b867316da 0xd2439e84e916d2 0x14425a9c73901e2)) (q (w 0x13cc1624b638a52 0x102c20082c496d3 0x1b6c58185f496d7 0x2dbe02781c89607) (w 0x2dc628885190a5a 0x1d0c397836d108d 0x2c0c2d0873f16a6 0x1cdc36d87390e8a)))) (q (q (q (w 0x2d4e27784cc9607 0x2dce26682f51559 0x2dd620e84150589 0x1232039c07300ed) (w 0x156203bc4430dfa 0x110c24546fd8a52 0x1dc39c4b7786da 0x10e203bc6db1606)) (q (w 0x41c21e4b0396b2 0xc5c31683bd16b3 0x123422d86b90e36 0x13a426682e10e92) (w 0x1a5c09d80f10942 0x13a45b98b6b081e 0x128407883490e7a 0x153c26b8b728e37))) (q (q (w 0xd2409d8697081e 0x1474248836d01e2 0x128438d874306da 0x2c1c3a487410a82) (w 0x1b6c39c87370e8a 0x153e03b87410a82 0x122a38dc22304b1 0x2c1c22180f116ce)) (q (w 0x153c3a085410e8a 0x1d145a2873900ee 0x168c5ad8b2080ef 0x1dc4ec84070e6a) (w 0x1d14078873d0e6e 0xaec15f8a7880ef 0x151429d88d68a9f 0x2c1e24e851291af))))) (q (q (q (q (w 0x103c34b8abb0db1 0x171c078834b0e6a 0xd2e03b84490e8a 0x2b7255dc4e91669) (w 0x103c34b872f029e 0x11241a585a30e6a 0x1d24078874500ee 0x168454f434b8e72)) (q (w 0x2c8646b85f4953f 0x101c39a85a30b8e 0x1dc3a280f10696 0x1bf61ca86fc966b) (w 0x27642a785c71636 0x101c39a85a30e7a 0x1dc3a280f10696 0x1cd42d18ac7166a))) (q (q (w 0x1dc2e3834b080e 0xc6203bc0f10e8a 0x1cfa1a5c2ff1552 0xc5439a85a5167e) (w 0xb141a587370776 0xbfc18c819707ae 0xfd418c434b8e7a 0x20f425182f516e6)) (q (w 0x102c30583189553 0x2aa439f85a50e6a 0xd2403b80f10696 0x102c18c8a3d0892) (w 0x2aa439f85a50e6a 0x3c403b83490696 0x193e2c1864e8697 0x1d2251ec3c10b01)))) (q (q (q (w 0x1cfa1a5c7390696 0x14745724abb9576 0x182c2bd4ae586da 0x1dc55d84bb094a) (w 0x182e07884490b66 0x2aee29782170ac5 0x2b0258dc29114d1 0x112407885bb04e6)) (q (w 0x2cd617d827a9583 0x17a4224864f1581 0x1ce41a587490c16 0x2b060828a328c17) (w 0x15ec3a184e90949 0x1d0426b85b315ca 0x16ec127857e968b 0xd0419b843896cf))) (q (q (w 0x86455d881896f3 0xd8c1b785630ce6 0x2d9c2c8848b1033 0x17bc5a28a9d0e86) (w 0x1cf40788b6b16f2 0x2aee3a480770776 0x135c2748ae50e85 0x53c5388a6895cb)) (q (w 0x3c413986970e5e 0x193c2dd4a698e92 0x17a454e874314d2 0x169439f874915ca) (w 0x182c39b8abb0e6a 0x1ce42f7834b0e82 0xdb4422464f81e2 0x15ec25284e90e86))))))) (q (q (q (q (q (q (w 0x103c34b813b0b66 0x2d9c2c8881894d3 0x29a4422836d0e86 0x2de434b86db0276) (w 0x1cf41dd8b6b081e 0xdb42f78a409033 0xd2c3a0851d0e72 0x3c453385ba9483)) (q (w 0x9642ba8b7294cf 0x108431680d70332 0x10f415c8109020e 0x299c2db858f141e) (w 0x169439f83490b6f 0x116c35c88190e6a 0x182c39b864f0886 0x1ce407880770696))) (q (q (w 0x26a434b4a679482 0x1ce41b680f104e6 0x16ec2b98b729353 0x1cfc1a48a671352) (w 0x1cdc40c87350b4a 0x1ce407880770c16 0x16da4d4ca410696 0x1cfc4d4874309d2)) (q (w 0x1ae440c87350b4a 0x1cdc327844308b6 0x1dc39c834b0c16 0x16de3a4834901e2) (w 0x16dc1eb85731579 0x1d0c2748b73166a 0x1cd42d2873f1352 0x1dc1a487491032)))) (q (q (q (w 0x1cdc1a5873901e2 0xcec162434b8c16 0x170459080f08b6f 0x2aa452d460b8696) (w 0x2b1c1a580770692 0x182e1a585c10c16 0x193e3a085bf15a9 0x3c41dd840b0632)) (q (w 0x1dc30587370696 0xc5459f8b169033 0xc640cb8b430742 0x29cc3a049a98e6e) (w 0x3c417f88d71352 0x1cd403b860b0696 0x273434b460b9032 0xfcc1d08319083a))) (q (q (w 0x2aa439f82cb07da 0x1dc1a580f10692 0x193c30588190e6a 0x156218cc34b0e92) (w 0x18404d434b8666 0x193e528857a8c17 0xc6403b841703c5 0xc14393407781e2)) (q (w 0x129c5b1882c81e3 0x2c0a18cc3111146 0x1c9e5898b0f057e 0xb1240ccb3d0e71) (w 0xb6c26648d78a52 0xfe01f83089353 0x2a6a184c3a907d9 0x21424e6c35905ea))))) (q (q (q (q (w 0xc3c5814a4187ae 0x296e18882c494a3 0x1cb2533c1e50391 0x29a618286db0cce) (w 0x18b2538c07b06c1 0x2142539c07d00f6 0x2942554c3e507b6 0xc6c3934abb857e)) (q (w 0x2af65b0843e8e4f 0xd72563ca150e7d 0xc7c28c8ad58096 0x29061ef8a4095cb) (w 0x2a5a58bc2d306b1 0xc445b14a978b7a 0x2c7e05e8b1e9643 0x2cf618d8851087e))) (q (q (w 0x18b41d780dd1461 0xc3c18e801f058a 0x1cf4451835f05fe 0x166c5674b4385b6) (w 0x2d8e2c288b2968b 0x18a25b3c3550871 0xc141ae4b7b8466 0x2dfe1dc82c496fb)) (q (w 0x2e0631d865f0b15 0x1d025c1c3351389 0x2d742c54b85961a 0x2e1e17b835896bb) (w 0x15ea5c4c31f06b9 0xc4441b4b8b8b1e 0x2e3619b8558906f 0x2e3e1bf84e91146)))) (q (q (q (w 0xd625c8ca150e81 0xdfc4b74b938622 0xe142798af092df 0xe144e44b95858a) (w 0x2ade15c8ab6972f 0x193a5ccc3b50af5 0x2bac1af4b9b894a 0x2852575c2db1146)) (q (w 0x1c7a50ac7410b7e 0x2e34578471f866e 0x1c7e38f89ce971b 0x2d0a4f2c33513c9) (w 0x26a426a84d714f6 0x136c01f4a7b85b6 0x1cec24f8aef0a0e 0x24742de80770e62))) (q (q (w 0xfe3a087430a3a 0x1cfc577c4e91351 0x2d0e2cd85a10e8e 0x250a5cec4d715e1) (w 0x216c59e4b9f858e 0x206422487370886 0x2e8603b87330e72 0xfc28e8a7b0e7d)) (q (w 0x2e843a084a1123a 0x115c22980770e66 0x1ce440c84490e6e 0xfe3a487430e8a) (w 0x18b453982df06c1 0x129c05e81091252 0xc6c393843f1606 0x168c5678b3d10a2)))))) (q (q (q (q (q (w 0x1dc399803f0e6a 0x1ae422487370886 0x16f439c881908b6 0x1ce201fc7490e8a) (w 0x110c59e83630922 0x29ce03b87331032 0xdfc1c28a410589 0x110c39e8b3d14f7)) (q (w 0x1ce440c84490e6e 0x16b25d0c0770e66 0x2bbc26b87470b0a 0x16f45638b431352) (w 0x1cd45a187410e92 0x29425a1c0770e66 0x33c34b8b75082a 0x13a426682c708ee))) (q (q (w 0x168c1f584a10e7a 0xbc427244778e8a 0x1614272c4910b5a 0x115c2a685a30976) (w 0x1cc439c881908a6 0x110c23b87470e76 0x1ce440c84490e6e 0x12845a180770e66)) (q (w 0x1d1401f87491742 0x168c3a085bd158e 0x1d245d084a11686 0xfe36d8745007e) (w 0x275400e89431089 0x41c36d862d05ba 0x110c1dd88e7087a 0x1dc399845b0d72)))) (q (q (q (w 0x1d242248737007e 0x1cda23bc7391032 0x20643a4844914e6 0x2d1c16249438e72) (w 0x27c418e830f0782 0x2b1e39e843f087a 0x42408387230c59 0x6642694ac7958e)) (q (w 0x18b427782d51687 0xc3c1da83c1058a 0x1cf421f843d063a 0xc1442d8a88968f) (w 0x424083862d142e 0x1cfc563849d168e 0x1ae422188690b4a 0x1d24224873708b6))) (q (q (w 0x1dc39987391032 0x1d0c23b8735007e 0x2d623a1c9430e82 0xb7c26949438782) (w 0x4243168ac78332 0x21a43a184e9168e 0x116c35c894308ee 0x1ce43a484490e6e)) (q (w 0x1dc39988190886 0x28fc2694743807e 0xb1416f838509d6 0xc7418783b50c5a) (w 0x28fe39e843f087a 0x13942c185d512ad 0x7c26984e90e8e 0x1cc439d835f163e))))) (q (q (q (q (w 0x15343a085bf0976 0x42431682df0e5a 0x1d0c5398b85147e 0xfc4a1845308ae) (w 0x112439b845b0d72 0x206422187390e92 0x1ce442d80770e66 0x16945398a14807f)) (q (w 0x11dc39a803f0e7e 0x1ce43a484490e6e 0xf5c1e4403f9032 0x13960d284d288ef) (w 0x175605e80b51461 0x18b626682ff10a5 0x2d4a396c04906c1 0xcf4162473b85a6))) (q (q (w 0x18ec32f858c8e87 0x13c413885ba8b1b 0x206619b88a28cbf 0xfa4abc2d506bd) (w 0xfc201fc7391056 0x29a41ac47398752 0x118417a87371057 0x17d250aca790886)) (q (w 0x33c39c4a3f90ca 0x206439f4a698b46 0x1d0448e853f160a 0x1d1c1328b250632) (w 0x29a439a840713a6 0xfc2a7810f0aca 0xc6639e80770e66 0x20f42fa8a231059)))) (q (q (q (w 0xbd43a3886915da 0xae420b840505fe 0x170418c874503c6 0xfc2a7810f0e6e) (w 0x1a5c39e80770e66 0x33c16388e28633 0xc3c39a83590b46 0x1b6c39e89d9080e)) (q (w 0x206449587469033 0x126c0aa86970e5e 0x206639e854f021e 0x1d044348af11619) (w 0xae420b840505fe 0x20643a281e3167a 0x55439786db0632 0x153c087849b025a))) (q (q (w 0x1cf403b8733007e 0x11a450a47418e92 0xfc2a7810f0e82 0x1d0639e80770e66) (w 0x214c1ac83110941 0x273c58a48198572 0x43c20382db0e8e 0x1dc399803f0a9e)) (q (w 0x168c18448e38e7a 0xb1c47187350613 0x11c415c87070682 0xfc2a7810f0936) (w 0x1cdc39e80770e66 0x2062471c7410e92 0x153c087884105b6 0x1cf403b8733007e)))))))) (q (q (q (q (q (q (q (w 0x23c51a48198e8e 0x106c18c86da9083 0x23dc45985850e8e 0x1cdc228803f0e5e) (w 0x4b43a086b90e92 0x29645c8431991c6 0x228c40c873f094e 0x1d1c187859b0b0a)) (q (w 0x153c087840713a6 0x1cf403b8733007e 0x2d1239fc5bd0aca 0x2b3a40cc3590636) (w 0x1cf401f89d916b6 0x168c3a485bd0aca 0x247447848e38e6a 0x168c2b2803f16b6))) (q (q (w 0xbd440c48f18e6a 0x238c3a388f114f2 0x1ccc01f854f021e 0x1cfc2de873d00ee) (w 0x2bc240cc7490632 0x29e417f82f513e6 0x238e39e854f021e 0x238c478c45f14a1)) (q (w 0xfc2a7873f1032 0x15943a480770e66 0xbd441543198632 0x153c087873708a2) (w 0x1d2439e80770e66 0x1d140f187410d72 0x2e1239fc03f0632 0x238c43483590636)))) (q (q (q (w 0x43c20b840505ea 0x1cf403b87330a9e 0x1d140f182b90e92 0xfe39f803f0632) (w 0x2764203845f1605 0xc6617a8aec80ef 0x156201fc879007d 0x1cce162854f8682)) (q (w 0x156239ec37d13b1 0xf842cb473f8b66 0x1d0622d85dc8b2f 0x1d2617f81af09f5) (w 0x14862c485870a41 0x214a40cc4d70aa9 0x2e40b5482b8946 0x18940e240238046))) (q (q (w 0x27ec21e46258c1e 0x21e64fd843e90d3 0x7e2471c44915b9 0xf0422048f78372) (w 0x116c56e492b8636 0x29462518518942b 0x275416e83d710a9 0x26b629b89ac94e7)) (q (w 0x256a53cc2150555 0x1e40fc495b8b7e 0x2c3610482aa959f 0x3fe07f8101000d) (w 0x40612f82990551 0xa64154823b0bb9 0x11a423382c4962b 0xa2c12e82a8963f))))) (q (q (q (q (w 0x8041018174964b 0xf841eb857a967b 0x2d1e10384de968b 0x128c5a24b5382a2) (w 0x2e16263855896b3 0x2c3a500c5651401 0x2f421c4b9194b2 0x1bf44ec4ba1887e)) (q (w 0xf5c57d4ba38822 0x2e96199832695f7 0x28825d3c38b0935 0x18242fa4ba995fe) (w 0x2840d68a189757 0x2bc09341ad813a 0x128c58840af8246 0xbfc1624a19967e))) (q (q (w 0x2c462518b5916e6 0x1ce25d6c5fb149d 0x3f449947398b46 0x2ec61838430975f) (w 0x1bca5d9c2d30589 0xb1426b837f12fa 0xbec269866f1312 0x2a3c00f807d075e)) (q (w 0xb6c1b080490e2a 0x22fc48485d51146 0x25f623d886d12fe 0x27cc28882fb0e85) (w 0x1bcc1058872976b 0xb14337898906fe 0xd8417d806900fa 0x2ed44c585f31512)))) (q (q (q (w 0xebc4be83bb094e 0x21b423d82dd13aa 0x2ede48488bf12fe 0x3ce07981b10075) (w 0x10fa0a4c1490d69 0x242454489c7176e 0x6c6374886d12fe 0x2d9e1fe89c716cd)) (q (w 0x21b416283af1525 0x1c52549c909117e 0x10f405a8bb781be 0x2d9c549831d138e) (w 0x242416283af12fe 0xe041c3886d117e 0x2d438a4a9392fe 0x253c4484b678876))) (q (q (w 0x10e44364bb98dee 0x2ef60e085069777 0x1ec1ae4bbf8a36 0xd6a5e0ca9312fe) (w 0x21b25e1c2dd00fa 0x258428a4bc58882 0xd04499898b12c3 0xa5c21c83df058a)) (q (w 0x3dc08386dd0d6a 0xb444c486f9178a 0x24242f683bd06b2 0x22fc549897f10da) (w 0x2f1c5e08714978f 0x2a4c4bf88bf1786 0xb7403e835e9783 0x2f265b5871e978f)))))) (q (q (q (q (q (w 0xd7c168898105b6 0x22fc5498909061e 0x2f2e4bf886d1782 0x26042b8830f13ad) (w 0xff4484830f016a 0x1c541de8bcb06ae 0xc7445f8a93178e 0xd5e4bf886d1782)) (q (w 0x2ede45f80dd176d 0xc7445f8bcb87fa 0x1bd25e6c97f10da 0x2ec2c08b6b1772) (w 0x241c50b4bb9877a 0x1c541628bb913e2 0xb741688903094a 0xc1445f890905b6))) (q (q (w 0x25fc436831d061e 0x262c1ab86f30df2 0x2f2a1abcbc11302 0x22fc5e38715077a) (w 0xc741ab886d12fe 0x21b44bf8a931782 0x24ee1bd893a86af 0x2dac549c5710e3d)) (q (w 0x25fc1ac8909117e 0x22fc5478b669783 0x2f34547c86d12fe 0x24ec3798bc1138e) (w 0x1be41ab866f0dd2 0x1bdc1fe84bb1316 0x24ee48488bf16d6 0xd844e380490875)))) (q (q (q (w 0x24ec5b3c31d06b2 0x24ee436897f1212 0xd645b389c7151d 0x24241fe893b061e) (w 0x24ee436897f117e 0x2eec4e3807f06b9 0x24ec16e83571212 0x26d2547c97f117e)) (q (w 0x24245e28bbb938e 0x2a3c4738a8f12fe 0x2712547c86d12fe 0x2a3c48482d1061e) (w 0x25fc45f893b10da 0x2ee45e486f29783 0x12ec2528bc1087a 0x2424168830f06aa))) (q (q (w 0x21b4547831d0e2a 0x25fc45f893b05ba 0x2a3e4a7856c9277 0xd625dcc5ed0be2) (w 0x294c2994bc1870a 0xb1418989b5087e 0xb7416887151102 0x24242f885f3058e)) (q (w 0x241c1d783bd0976 0x22fc436893b0776 0x2e54547488192fe 0x17b42f88359061e) (w 0x25bc4bf886d1212 0xe844bf89091102 0xeec48386f5075e 0x220645f886d1276))))) (q (q (q (q (w 0x256a529c01d0361 0x1b7435a829708b6 0xfdc0d887150212 0x2dac187833b087e) (w 0x1ba44bf89090bce 0x22fc43683bd0df2 0xc3c1ac41b18de6 0x6c45b5886d12fe)) (q (w 0x22044c58bb91212 0x21b41dd86f5120e 0xfd449d83a1117e 0x2b920d8c8bf1276) (w 0xb4438a82c5067a 0x144445f890905ba 0xb12440c98112fe 0x27cc19e8927172e))) (q (q (w 0x144428c81e51102 0xef41dd83af094e 0x21b44bf88bf1212 0x271c4f948819302) (w 0x2de44b0493b90a2 0x1b741ef8297058a 0x24ec1688b610d6a 0x2204428844101ee)) (q (w 0x17b437c81b11302 0x21b44bf88bf1212 0x8542aa41b18976 0x2a3e4d386f292c3) (w 0x2dac37b894f0b59 0x1bd425084cd09ae 0xb6c48485f10bce 0x260445f81b10dde)))) (q (q (q (w 0x2ee64bf886d061e 0x2ee41dd8bb71461 0x6c4377886d063a 0x10ea5dcc8bf12fe) (w 0x7c4e38715077a 0xd84451886d1212 0x25f44bf88bf05b6 0x1ba40d886ef1772)) (q (w 0x294c1de8714978b 0x2f1426a84a11276 0x25fc16d83611212 0x6c4377897d1356) (w 0x22fc4368bb90dd2 0xd045b0847294a7 0x24ec28a843f075e 0x242450484d50942))) (q (q (w 0x1ba44be89ab1146 0xd84529804b10da 0x1bbc45f82db1772 0x2a3a49dc97f0362) (w 0x10fc19d82c5172e 0xb6c1b080691146 0xd5c33789090be6 0x262443686e912fa)) (q (w 0x6c437788bf1772 0xd5e49d818b12fe 0x294c1ab83af16cd 0x24240d886ef05b6) (w 0x6c6436897f117e 0xb6c1abcb67176d 0x22fc518890910da 0xd5c1fe493b92fe))))))) (q (q (q (q (q (q (w 0x22fc484886d12fe 0x15fc14b89be86af 0x1b1c38a80bb0eaa 0x110c19d8b61136a) (w 0xc3c4ef84390fbe 0x11ec48485ed0bce 0xd5c16882dd0362 0x25f643688bf12fe)) (q (w 0x1b1c1118a610ea9 0x1f7c231857f01ee 0x26044288aa91356 0x25f4162886d0bda) (w 0x22fc4bf835705a2 0x26fe0d8847b1212 0xb144df84a51689 0xb4449d890912fa))) (q (q (w 0x25f645f897f06ae 0x26244dfc1c10a15 0xf7c21c83050eaa 0x11ec43685ed0be6) (w 0x25f4483898b0362 0x21b4520893b1206 0x2e444284a5392fe 0x24cc4c44a61861e)) (q (w 0x129c530898b0fbe 0x1b1c07b893b12fa 0x110421c875516c2 0xb4452982c5061e) (w 0x6c423d890906ae 0xd5e45f886d12fe 0x1f7a49dc07b0e29 0x262c4d681b108f6)))) (q (q (q (w 0x179c25d84a7176a 0x10dc1ac83630776 0x12438a807d102e 0x21b41d78855077a) (w 0xd5c45f83f51212 0x25f60d8847b12fe 0x25f43ea881909a5 0x1c5400f807d102e)) (q (w 0x21541ac804906c6 0x24242f985e7086e 0xef40d8847b12fe 0x22fc1fa886d075e) (w 0x260421f443786ae 0x17cc0fd481990da 0xd641c08989102e 0x18b40c58b6b061e))) (q (q (w 0x242442a806909aa 0xebc0d8847b12fe 0xd5c45f83f510da 0x26b43ef497d8a9a) (w 0x21b430f897e94a7 0x179c529461f886e 0x205c21b88191316 0x1d5240bc1b108f6)) (q (w 0xd6418289930382 0x1c5403e881706c6 0xfd41de897f0c3e 0x240c483898b1312) (w 0x6c423d84a112fa 0x22fc43683570776 0x242442a84371032 0xfd443683af12fe))))) (q (q (q (q (w 0x141221bc357117e 0x241c2f685f3132e 0xb1459b82ff1206 0xc3c413898b0942) (w 0x1f641dd83051302 0x242443683af086e 0x22fc0d8847b12fe 0x2e5c43f461f86ae)) (q (w 0x10dc3ec861f06b2 0x11ec4bf890907ea 0x22fc1ab83af0362 0x1f449d443790da) (w 0x21b41ab83bd12fe 0x7044aa461f917e 0x1a0423d87550e0a 0x22044c580690c3e))) (q (q (w 0x10dc21a897f1146 0x11ec45f886d06ae 0x25fc1ae89890362 0x21b41ab8437086a) (w 0x24244e384368363 0x2dc0b741b18362 0x10fc1ec85b686af 0x2e941af44378882)) (q (w 0x187e442835e8b6f 0xef438ac9cb07f9 0x20661dd8580902f 0xeec2bd82450b01) (w 0x21fe4ef89d690db 0x20ca440c21509bd 0xf5c4ea4833828e 0x1f641c68680910b)))) (q (q (q (w 0x142a45fc209040e 0x27dc43f4903860a 0x14645338510920f 0x24ee17f84d29213) (w 0x16ea4bec2db09a9 0xbcc21b497f89ee 0x14624c0c36106ba 0x6344a649898636)) (q (w 0x245c3f9418f831e 0x262e19d839e929b 0x1f8a43ec26510f9 0x264e25984b51352) (w 0xb6c4d7861f1461 0x265e14887008c3f 0xa024d4c38d0435 0x844e549d78382))) (q (q (w 0x8426a49cb87fa 0xb5c43f4a53803e 0x8240fc4a6187fa 0x23de47b8514951f) (w 0x22aa5bec36316f9 0x2dc421f48ab80d2 0xf1a5c8cb13161e 0xb544c74ba587b2)) (q (w 0x2ed627484ce931f 0x7ea5dbc4690935 0x2e0c24d4bb980d2 0x2f2610382aa978b) (w 0x235a5e5c49f0a0d 0x1cf424d4bcd9232 0x17c437d4bcf8362 0xbdc17445f18bda)))))) (q (q (q (w 0x210e2f388428df7 0x14625e8c4f30ab1 0x25825e9c513066e 0x258629d860706e2) (w 0x2f5603780790cdd 0x2f54371806b0cf5 0x2f663028b4c97af 0x1dbc36f813f0ced)) (q (w 0x26ce18a89b297b7 0x1d3c37180f90d81 0x1bcc07c86ce97bb 0x14ac2894bdf8ebe) (w 0x281e29e8a0697c3 0x17f45f1c607101d 0x193a5f2c99b055a 0x144421f8535057e))) (q (q (w 0x2f9e029804f161e 0x2fa63b480790dbd 0x1fbc008800d0c91 0x44006870097d7) (w 0x18f25f6c0130eb2 0x4c376800d0022 0x4c44d4bef8dda 0x2fc63b9800d0022)) (q (w 0x25125f9c4510bb1 0x25162ad8561067a 0xa25fac36f091d 0x6dc1724bf785be) (w 0x28ce1838a3297f3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725388294),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,35667370385713975786029063),(17,116009685147786),(25,70124486732194071539032209),(27,900811744359817350),(31,770094),(57,16617053865335653605904364094353457167),(59,75264561522086766345617610),(87,8117414157133615882380),(120,114363101438023),(121,109963579097225),(127,123615100291544634567647238),(128,4722929499347882516512),(134,14631010459),(135,1026944424327389391),(164,702614870398582801),(176,80273610948643),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(186,14905419600110310195234),(187,92918531571846),(188,95117554827398),(189,99515601338502),(196,194621209362531),(199,17115838850114959986196219847254360074),(200,1324114368224616454),(203,1094505017351143470),(205,126455112851590),(214,62871485144761566481203340),(216,1835103),(219,127008761258150),(225,2150183021712667094620374800023562),(226,10994736881380184383498),(228,11544125578),(229,15704883371),(230,128654404575370),(231,15704875146),(241,133605763907630),(271,16107577488),(272,4058639506978097152017),(275,1378164161628233746),(279,133052988022930),(292,136355885252793),(308,74957828291418468139728920),(316,1116994424494465176),(317,1085496168560591049),(333,1012672734756945604285477224482),(347,14794739153262386675778),(359,12027736546106405347334),(388,517965640301731910),(389,12175328513094859710474),(390,12175328519691929477130),(396,8634058125577939419337),(421,1085497268139303115),(422,3948026620171965292614),(427,98416425255046),(458,1085492869623087313),(470,12470512453668838203410),(539,8412701700842472407194),(566,123160135155868),(567,508960090515308561),(571,133055538421906),(592,16242262243),(594,15705358563),(595,16242229475),(596,544997684566941737),(609,8375353294700285845574),(621,38689795687284131500925001),(622,20106703344301110340738612848971055138),(623,4722929468561154244640),(624,562985691509096496),(626,1044962120431968425),(627,13282196222757367775272),(635,1080992019110232232),(636,1117020816129196200),(637,1117024664621220008),(641,1094492920239800467),(656,20771641895413477735266988153133924386),(658,14610325769466728251436),(659,13429788191944845393964),(664,131957302051020),(665,8892384613399460028624),(666,131957301805228),(677,117572168528153037779877934),(679,1085495068377874637),(693,37783322706010695080042525),(696,1085496167017054409),(709,13724918087124272185396),(710,174245177351918909838624511247403660673090),(715,16443654324),(716,136355885252788),(723,14905509708941195264086),(730,1121531012893655225),(731,70730204160228680669446282),(746,1040449725315375251),(760,4280162597888548659282),(773,53199119357155448965939336),(774,14942159955973048975366),(775,14315123789751604543522),(776,15089887040847405711394),(777,3318029),(778,14499591230488700059682),(779,14647165183078376472610),(780,14794739135668052885538),(781,13318999609771288756258),(782,127008023134343),(783,8523422700980246069390),(784,3186983),(786,2150183023526277184971203076702218),(788,34458075442046894512341010),(789,3350835),(790,9150666051479402201286),(794,80273610948675),(795,136353804820632),(796,3318087),(797,14942313105852063088706),(798,80273610948638),(799,15052993570294320398402),(800,1035908187906162790),(801,927808051544481870),(803,12507342888122402275394),(804,1089951383434608754),(805,1080944184179867760),(807,9003105606939157643476),(812,702641815480746012),(813,1116972981198831736),(815,136905574113449),(817,1053922586415644778),(818,508960089509019662),(819,414381198463688735),(820,508942495175229478),(824,8929287106547042967691),(842,684627416971264024),(859,576514083919224849),(876,68725987041312),(893,1049465171377447046),(894,72846451646456524242059469),(896,80273610948666),(898,778304),(899,8301989710103513186464),(901,927821796849270862),(903,963869287847886934),(905,981864992377716826),(906,8486470663288824971398),(908,71637378225854510466957447),(909,101166211055667),(911,614091105900292577526392905928),(913,127008761307271),(915,73148867582310617599099087),(917,98967590600828),(918,932356186828923019),(921,72846340947973834312122568),(924,517965640301731862),(925,1121523315976560841),(926,1121521666642026703),(927,1121531013564825808),(928,38690238463189493702164509),(929,1067478470241165512),(932,136355549880497),(1035,69521315270132641979064454),(1036,1094498968963571890),(1037,9664602161),(1038,508960089509019718),(1039,126457662546031),(1040,131956831281254),(1041,531485236149411907),(1042,531485236149411875),(1043,125358554357963),(1044,113813011112078),(1045,614091710584585833374241325254),(1046,16108011631),(1047,4058499894839557218321),(1048,4722659247634904252433),(1049,4722659249284238778385),(1050,94017909022854),(1051,1058459725644046478),(1052,4722875425365424341009),(1053,1008859099196284955),(1054,1094503917638443206),(1055,125358755643545),(1056,62871780463817277046005903),(1057,4464539943539661078553),(1058,576514083986341919),(1059,53331683188767),(1060,1035947767907999771),(1061,4722897968105123438651),(1062,8855473062466563088465),(1063,1080943081916342302),(1064,1058466873409683663),(1065,74962256293719262832951494),(1066,1026937277166174350),(1067,1026937277300465809),(1068,8412670174545636294795),(1069,941322697374941216),(1070,4722875425365424463904),(1071,8855139778499468304443),(1072,127558852821063),(1073,15705260155),(1074,136354878636151),(1075,131956831281259),(1076,66196436950036623196405792),(1077,990912328101912715),(1078,1094498968963571893),(1079,4058765613815044628494),(1080,4058765607767663427598),(1081,495454786104311822),(1082,1008885485730537503),(1083,614091105900292577526392914120),(1084,66196141802131443843579936),(1085,4722911483303327227960),(1086,4612231016111619448857),(1087,1026941125658214554),(1088,38690238422629056958955537),(1089,4722929468561154310176),(1090,968391031765778567),(1091,8412728728488691105946),(1092,963850593868234838),(1093,6235720156976914792584),(1094,4722803382616404000799),(1095,14631485535),(1096,66528239034471),(1097,14630740026),(1098,123153960140865),(1099,707150362641645626),(1100,80273610948732),(1101,80273610948672),(1102,1008886590141939808),(1103,2028448957264014187371642338213922),(1104,8412728729038447321295),(1105,1040449725382910154),(1106,38690090848701209583083568),(1107,14362312799),(1108,14362984543),(1109,5276250742471822540847),(1110,806211407535628314),(1111,136353804157047),(1112,1117015867252465760),(1113,4722929496602459209788),(1114,4722911481653858386011),(1115,136353804116026),(1116,136353804115998),(1117,131955220668446),(1118,13282155690358707970088),(1119,67707557569739948162424879),(1120,16309330098),(1121,136355683164224),(1122,133055269232704),(1123,1044962122311327955),(1124,1094504467595583658),(1125,4722803382616874156064),(1126,8658034718),(1127,16644055165),(1128,1121524408642306150),(1129,4243174525901812195354),(1130,9187528005075795230806),(1131,8892398125847609508040),(1132,1099011915446534354),(1133,14362075182),(1134,936862535235272838),(1135,15369683039),(1136,127008761372807),(1137,4612122919274396786720),(1138,13825204270),(1139,990912328639307915),(1140,126457662529566),(1141,128656685785118),(1142,1007646),(1143,85766269542459),(1144,73148314107924214735036621),(1145,1035913683047817277),(1146,1089956879381569597),(1147,71335294236765365886902286),(1148,113257147269167),(1149,13825335360),(1150,136354072559711),(1151,136353267253343),(1152,136353804124255),(1153,7489927593560938135594),(1154,1089999759597133854),(1155,8412701704141543784598),(1156,129207784521866),(1157,16309330130),(1158,1085495067505434797),(1159,132505111175335),(1160,131957099716711),(1161,133055269232743),(1162,126454307012635),(1163,16711983288),(1164,16174882992),(1165,8855446075509857976462),(1166,16108044399),(1167,37782879889577884168896591),(1168,1053965465556877359),(1169,128657893744736),(1170,1008926173768187997),(1171,131957301846188),(1172,1080987070167130256),(1173,8966176086145690189971),(1174,1040445877024571527),(1175,562985691307573277),(1176,4501487472134567878682),(1177,4612167936026263920666),(1178,3505174138770073845777),(1179,37783433377478385054007338),(1180,38690238431652201280004125),(1181,127007083511974),(1182,101716705247376),(1183,316950433490470860305430569052),(1184,38689795687284131097862161),(1185,1094495670428213395),(1186,1085496168627437740),(1187,38690238463185095320100893),(1188,4058765613814977445902),(1189,3948031106177191690254),(1190,15369437304),(1191,136347294523422),(1192,132505110683697),(1193,4058576456033222402062),(1194,3505174133821935853582),(1195,936862535436583047),(1196,8486466158039661658246),(1197,4722929494952654897212),(1198,936862532081139847),(1199,37783433413511580656222258),(1200,508963937799643153),(1201,797207507151323168),(1202,4612113896130075885600),(1203,797207507151290400),(1204,36876480744837932821069866),(1205,136347495784491),(1206,11544125583),(1207,1085492868750647503),(1208,1085491219147604166),(1209,8744333220418295660604),(1210,316950433490470860304020889629),(1211,129207784136843),(1212,1058466322848465038),(1213,129207784038539),(1214,1040455773166624934),(1215,75264635363109004216041640),(1216,8412701699742960402574),(1217,4722659249284775673885),(1218,644075223075119146),(1219,8744333213820420489264),(1220,1058470171944542378),(1221,8855446083207178027152),(1222,1094495670428672202),(1223,1085481323139809415),(1224,1085497268072218825),(1225,125908511481958),(1226,851250702679670816),(1227,5387070839947434401853),(1228,1058466323049865370),(1229,131951059542065),(1230,1080943079768596527),(1231,596749969572003696644192960572),(1232,68917073721256414755258518),(1233,125908712800351),(1234,36875705900513246224801823),(1235,4169459582458442948622),(1236,8892272009661457465512),(1237,1094495120404332698),(1238,4722929494952654798896),(1239,1040449725315760270),(1240,1013426478417297472),(1241,1058469622188712090),(1242,114363102093451),(1243,1026944424931451080),(1244,1058469622188753101),(1245,1026944424931451095),(1246,702630265642000443),(1247,36876296263881447094837295),(1248,1094503917638443209),(1249,968389381894381703),(1250,125359158296776),(1251,15302631633),(1252,968388282987135177),(1253,8486470663288824971407),(1254,1035945575999725770),(1255,74962293209726508034818248),(1256,8744306190573187448874),(1257,125359426822348),(1258,968389382498336903),(1259,4501487472134567903279),(1260,136904500322508),(1261,37783433413511580656353362),(1262,8080610766820489085070),(1263,120410617782426),(1264,69521315265630145689002184),(1265,58828167438379),(1266,1026942225236975816),(1267,38690238463185095252992029),(1268,8707921672962785788108),(1269,1056865),(1270,117661570228358),(1271,133605831188693),(1272,1094498968963555482),(1273,1058466322915647686),(1274,8412526043962317013138),(1275,118211594494102),(1276,67625804251158),(1277,995365892903387168),(1278,66196437166209405310189600),(1279,4501415413990170116127),(1280,124807925784691),(1281,562985691509047322),(1282,4722915988552356315230),(1283,4612217505312334897199),(1284,127007620407462),(1285,1099011915513651410),(1286,4501275802401184669725),(1287,8634067138824709456076),(1288,544971293066723360),(1289,4501537040870950027329),(1290,4612122919272651685917),(1291,563012083009732682),(1292,8966198612941531087050),(1293,1121528813870252208),(1294,3468402267055859392543),(1295,16617195862012035674647215093927985158),(1296,125359426732185),(1297,596749967801084736518568017945),(1298,32342234076958386618097693),(1299,36876296263881448235851818),(1300,8892375604000107921581),(1301,133605831123122),(1302,4353854987593880690713),(1303,564565645462391544464620978314),(1304,1040449725517127830),(1305,4612167956919938048026),(1306,936862535235461264),(1307,4722915986901679333423),(1308,4722915988552020713566),(1309,8154037394664548073504),(1310,1094498968963268755),(1311,74961887282221612415172702),(1312,129207314849999),(1313,4722897968105995878491),(1314,4722803383716653826077),(1315,65894353330339971014951115),(1316,1085489020191482032),(1317,132506655146153),(1318,4722803383715848855584),(1319,4722929486155689451552),(1320,1094503917571096746),(1321,127008760782983),(1322,38690238350587407987507232),(1323,4722929486155688968221),(1324,1085496717980950733),(1325,8670996651920655474888),(1326,4722803367771655045151),(1327,4722929497701635309627),(1328,69823878784448976383066262),(1329,4464621033075656900678),(1330,8375366805499167957062),(1331,15906201738),(1332,4243174525351787487257),(1333,4722929497701635309659),(1334,8855486620552901755047),(1335,8892357587952868188320),(1336,932356186828841099),(1337,8412683685340961161351),(1338,136905506832565),(1339,1085491219147604103),(1340,4722875425365692776465),(1341,8892389114799460065487),(1342,8301759996831542100102),(1343,136904701657257),(1344,4722803383716721205273),(1345,4612194984015730270287),(1346,614091105974079553821164019912),(1347,37783433278374451018612767),(1348,114363102478471),(1349,134156727500883),(1350,4722897966455855997007),(1351,4169459592354651783182),(1352,123709354016928),(1353,614091105900292577526392914123),(1354,1121528814205984976),(1355,4722929499351238410332),(1356,4612235522460697346142),(1357,8486466158589753508040),(1358,4722875442960161013839),(1359,4243215059397970157647),(1360,599233709292125307270466224332),(1361,9187564046525453336801),(1362,38689795687284131567886353),(1363,70126220951341723301773511),(1364,1103511116020621519),(1365,119861130453138),(1366,8560329705974331457736),(1367,4501415414540529909791),(1368,134156727894201),(1369,136905506963637),(1370,37783433278374451018547231),(1371,8671005660219488985293),(1372,581901340111485295569820836040),(1373,8929215044004330725581),(1374,8412701696994047139994),(1375,74961665925842512922607814),(1376,4612122917623988445215),(1377,1085497266528428203),(1378,9150679560628882538706),(1379,127558852665479),(1380,596758433233287575521941274694),(1381,4058644027621698166801),(1382,3468402267055859392541),(1383,4058639506978097152031),(1384,75264672216062557643456712),(1385,38690238422653798990872653),(1386,936862535503929483),(1387,14630510638),(1388,544971293066502169),(1389,4722915986902954524751),(1390,436900847075991584),(1391,576514083986726944),(1392,576529478290464800),(1393,4353868498392762802201),(1394,1058470171206344843),(1395,4501442453732627988506),(1396,4464548966683982176288),(1397,70730683825120790760251596),(1398,8634058125577939419334),(1399,9187564043226314367183),(1400,1085496168627699916),(1401,4722911454162711740441),(1402,62871706699349633019265160),(1403,38690238458657853977919513),(1404,37782879889577333607358493),(1405,119861130453143),(1406,1013430876397346961),(1407,123708816728209),(1408,75264524655623515829674192),(1409,8929215044004330766538),(1410,72846488431803294284185632),(1411,129758144053347),(1412,38690238463189493366661149),(1413,38690238458685343916367901),(1414,4722875425365692899360),(1415,1080993118353596618),(1416,73450914551760238463795404),(1417,8855495625552529318092),(1418,38690238463176297415090208),(1419,1040445877025063113),(1420,563016481593237607),(1421,338961285132181299076296216168329539706912),(1422,8892357587952868163744),(1423,1026944424931295389),(1424,1085496717980852429),(1425,4722897970854976274491),(1426,4722659249284574347289),(1427,4612230989720387518496),(1428,4612230989720387321881),(1429,37783433291899545095233565),(1430,544757697290793403921059741836),(1431,968389378673074311),(1432,33249408066022474269712398),(1433,436900847075991581),(1434,132506856513737),(1435,1085494518957662409),(1436,8966104026352293486731),(1437,74962366992199753001500882),(1438,122105197422654854925770786),(1439,1094504467595583690),(1440,127558852591785),(1441,127558852591751),(1442,16309305557),(1443,38690238206452975504982033),(1444,8670987649120252543115),(1445,1058470172011749515),(1446,4722875442960160907296),(1447,833236304170287136),(1448,136355885252797),(1449,38690238350571462921150481),(1450,73450951463264434129682638),(1451,63475173277808086433841299),(1452,133606435250389),(1453,8929282601297611768013),(1454,2434178864865468816020628893401122),(1455,38690238350587407248916509),(1456,1026942225773822109),(1457,4722929499351238279228),(1458,38689795628729639025369120),(1459,8412701701392563749003),(1460,9187564044325960188108),(1461,136904500240588),(1462,1085496718383489169),(1463,11544125595),(1464,1058470171004977307),(1465,1044962122311319758),(1466,136904500150425),(1467,8154037403460842537039),(1468,130306826453197),(1469,34458075464564892649193490),(1470,113808983597131),(1471,8966144556550051135635),(1472,2434178864865468816033824912195636),(1473,125359158288584),(1474,8892393620048891740359),(1475,1049453076279804105),(1476,1058460275534053515),(1477,1121529913046376658),(1478,1085496168627699915),(1479,9187564043225576104141),(1480,8855495625552529318090),(1481,1058460275534569670),(1482,75264524655621865488376012),(1483,1085485721589465289),(1484,1099011914909573333),(1485,73753441168080973772538068),(1486,1085496167017054313),(1487,113808983597127),(1488,120960977551507),(1489,9187564045425740382433),(1490,1089992620221554834),(1491,1013430876330262673),(1492,1026944420635943057),(1493,4501537039220810170433),(1494,563003286044237856),(1495,4612167953619255418909),(1496,36876185524866912287842330),(1497,8523422699330979070151),(1498,1121528813870399654),(1499,1013424279126278301),(1500,644075223075119142),(1501,1026942224968147083),(1502,36876296268389996135145519),(1503,71633356313175553191927855),(1504,1085481323207401670),(1505,7933036814230610911367),(1506,8412728721890547925152),(1507,968388282986668167),(1508,4722659249833927507985),(1509,36876480744838482845556778),(1510,8892398125847609508016),(1511,9187505490382569078879),(1512,1121528814205796553),(1513,129207784546474),(1514,79170139185167),(1515,113259361722383),(1516,508960090515693600),(1517,123154966511649),(1518,113260167282715),(1519,131951865233435),(1520,1085496717980573866),(1521,131950053392449),(1522,1080943079768653856),(1523,4949509654694320442780299333820555),(1524,113253993013263),(1525,8929034874177625145458),(1526,1026919682631073850),(1527,98967590600734),(1528,98967590600768),(1529,38690238463189494440615965),(1530,38689205319407381053177873),(1531,69823103782471361639809159),(1532,69823804974949734867583110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1daa5fdc4a309a9 0x133a5fec7750596 0xf641e24bff8946 0xdbc1bd87a29803) (w 0x112422586d49807 0x13e617f84f88897 0x1c52602c3950ac1 0xc040794c07877e)) (q (w 0xc062248ae681e7 0x1f3a1d9c3b30589 0x112e22586c508b6 0x2952321c6430f49) (w 0x160c5454c0986f6 0xae415d84709517 0x112e22589249817 0xb12492c49d0a0d))) (q (q (w 0x2fba1cbc391072e 0x14ac28a4c0d83ca 0x16ec17f8a6c981f 0x3046084843e94db) (w 0x14f42aa4c138642 0xe7615f839c982b 0x305e03d807d0c79 0x1be42e089b70dcd)) (q (w 0x8244524c198dda 0x8645f74c1b8a8e 0x15d42534c1d842e 0x17b42f08490983f) (w 0xaec1ca827a9843 0x3096274855a9847 0x42a613c47f1169 0x7044814c2980a2)))) (q (q (q (w 0x30b61cc82c49857 0x238e24481b111c5 0x15f405f8b6b1555 0x2ac2617c50d066e) (w 0xbfc27d4ab18946 0x1b8a0d9c5b90366 0x26cc4c081b115b6 0x14540e4804f0096)) (q (w 0x1b941e285a5062a 0x5f412c83f70172 0x1bbc27b8a6d058a 0x1be425183d70b86) (w 0x16cc2dc857d0afe 0x1b7c30386dd0dda 0x11243734a6d8de6 0x270617f89c09863))) (q (q (w 0x30ce2c8819517dd 0x18f261ac4a30af6 0x2f9e05f857717ce 0x30d45f38c330af9) (w 0x2cfc29684a317a6 0x1bb45ac82c50622 0x15ec5f3857c9867 0x16cc61984ce97cf)) (q (w 0x2d641628b2117ce 0xb7c16d84a30dda 0xc445bf4be785a6 0x7940e38b3f0c7a) (w 0xb4c16f86ed17ce 0xb141dc863c96ff 0x2dfc28c8bd3063e 0xb4c16f84a30dda))))) (q (q (q (q (w 0x2fbc27884ce96ff 0xc4459f852d186a 0x15ec2c78591058a 0xb4c25186ed16fe) (w 0x17045f986b496ff 0xf0405e86e7024a 0x2fce572863c97cf 0x160c2cc824b17cd)) (q (w 0x2fcc1e080b30c9e 0xd1419e86f9158a 0x2cfc2ff851b0682 0xafc59083110de6) (w 0x2f9e37b84a30dda 0x2fce35a82890249 0x28640f28a4b17dd 0x30ce2518b3f0a32))) (q (q (w 0x7c40f781250d69 0x170428d853513ce 0x8b431e49e78df2 0x2f9c5ac82c4986b) (w 0xb6c16f82d316fe 0x28dc36d4b7f8dda 0x22e437c88ed0bee 0x8b431e82e11152)) (q (w 0x14c37b8b7f0dc6 0xb9400583c497cf 0xb841df863c986f 0xb1418a8c369873) (w 0x27a41e0863c9877 0x30e461d82b905b2 0x14c5f385811456 0x2dfc25186ed0a1e)))) (q (q (q (w 0xf04190863c97cf 0xb645628a47948e 0x2dfc37682bb05ae 0x30f62518be717a6) (w 0x2ec05b8a6105c9 0x2f8427d4c3f8016 0xb8438c8aad02fa 0x15ec2c98c3f0c7a)) (q (w 0x144c5bf8321076a 0x2f4c61e82c51456 0x30fe25186ed17ce 0x17642ed845117e5) (w 0x160c1f485f70b82 0xb941d8857b0df2 0xc8c004804700a2 0xb144f78c3f0dce))) (q (q (w 0x144c5e9851b187a 0x2dfc25186ed17ce 0x164c61943238dee 0x128c15f83b10af6) (w 0xfa41fa8ac487d3 0x2dfc376800905ca 0x2b125f3c4a30646 0x128c3768c3907d2)) (q (w 0x30dc56243e98646 0x8a438c4bf38946 0xafc28c8b3f03ca 0xb945f984a31456) (w 0x2dfc3768be707d2 0x164c38c4be78646 0x164e15f83b50af6 0x6bc04f8aa50cdd)))))) (q (q (q (q (q (w 0x1bcc45d84fb0bfe 0xb1452c8345067a 0x135c529801b0b26 0x1b8c3768aad05ca) (w 0x79428d86f716fe 0x128c1918519167e 0x13c1f442e597ce 0x14645f382e51356)) (q (w 0x27a172c4a30646 0x7f40fb8bd703fe 0xdc42b086f287d3 0x27c3378bd506a2) (w 0x15241f445938a92 0x1b8c4bd80450db6 0xbcc19185190372 0x6dc0c58b7f05f2))) (q (q (w 0xc8c48484a305ca 0x13c460642e58946 0x30ec5568bd3167e 0x1bb461c82f5058a) (w 0x16442c78b7f0946 0x9c61a432385ca 0x160417285b3099e 0x30ea191c3230946)) (q (w 0x128c2bd890916b2 0x30e405f863d05b2 0x1bb4191857b0afa 0x15ea16ccb7f0946) (w 0x146419086ed185e 0xb9416c81c70a26 0xbd416243238946 0x71c5e983230b1e)))) (q (q (q (w 0x1bb41148a7f17de 0xc8e25182e505b2 0x1b6c0d281a70b25 0x7940228bef124e) (w 0xb5c52341a78dc6 0x1bb428c8bd3058a 0x160416c800916fe 0xfa625183231456)) (q (w 0x69c15c8ad10361 0x25ec5bf82c71432 0x13c42678053167e 0xb641f481c717de) (w 0xb94191857d0b22 0x133c0d28bcd0946 0x71c59f8bef09e2 0x28ac2c883e900a6))) (q (q (w 0xb9416c83230afa 0xb120d3c4a30dda 0x286216cc52909d6 0x164416c84fb0572) (w 0x2fbc114857d1456 0x1bb402981c7167e 0x20f425184d50352 0xc8e53382e5834e)) (q (w 0xb941f4c1830391 0x13bc2748a6c8b27 0xc8c1ed85770b32 0xc8e0d3883d0b26) (w 0x2fc1edc1990c79 0x15dc191857c8aef 0x69c25184d505ca 0x135411683da8647))))) (q (q (q (q (w 0xf6c191858087b7 0xb960d384a305ca 0x27c3378bd7134d 0x62c1ed897b063e) (w 0xb9428c81a709aa 0x15f436d853d0946 0xaec17e83030b32 0x20f426a81a909f6)) (q (w 0x7ac0c186f3034e 0x144c5e9853503e2 0x279a191c4a305ca 0x1b9c36e83db00a2) (w 0x28ac2bd83b507ba 0x13bc162858f13de 0x1bb437985f90646 0x2f4c28981a7107a))) (q (q (w 0x1be425182e50a32 0x2fbc1148a2a8647 0x1bb41918be105b2 0x69c41e84d50352) (w 0x69e25182e50a26 0xd72172c0510221 0x22543b743238636 0xc1c40443db93d6)) (q (w 0x164e15c8a208aef 0x1bbc36dc1a70de9 0x2d4a38cc59d0b36 0xf845e648958bf6) (w 0x2512493c9450b76 0x8542a949a789ea 0xaf4161842093cf 0x19bc0a886e88587)))) (q (q (q (w 0x4d4522487590ea 0x291619c835c93d7 0x3052523c1b90a29 0xcf428a4a678c0a) (w 0x24ca552c33314db 0x3e41414ad181f2 0x2dfe2e1829716a7 0x150c2fa4bcd8446)) (q (w 0x21be2a1886e97ab 0x2f86147814b0555 0x2f9e15c82bf0841 0x2f6a5f9c3f715f5) (w 0x17f426f4bdb90ea 0x26b62fc89ac981b 0x2f424fac01313e9 0x17dc5b14385870a))) (q (q (w 0x256e2fc895a96c7 0x19c25e8c47d0e71 0x11fc51246718966 0x136e29c84da944b) (w 0x2be2595c4811655 0x11fc54f4af988fe 0x4062fb8100953f 0x2d925d5c47b1755)) (q (w 0x12dc16c4b658c0a 0x2ef62e68bbc85b3 0x1c1a60dc5ff1835 0x242c5624707857e) (w 0x234e23e88d2958b 0x2e0249fc5c5127d 0x181c4404b818962 0x28560a58a149103))))))) (q (q (q (q (q (q (w 0x28124d3c17d134d 0x6145144a058bee 0x5e24180169453 0x2c2a4f0c2b913c1) (w 0x181456d4b0b8bee 0x30ce2fe85dc985f 0x2bca61ac5f90aa9 0x11f42194af38c02)) (q (w 0x30ee23a848e9873 0x148258ac5fd1629 0x12045344521895e 0x63e0b1818e94d3) (w 0x28b226ec4ad09b9 0x120c1f64a2d890a 0x30fe3008490987b 0x2c1203bc41100ed))) (q (q (w 0x180c5114b058c06 0x20400480829447 0x20e30284da8103 0xc2226dc5c11655) (w 0x11e45b2430988fa 0x2cae2a18bbc88fb 0x2f6249fc5ff127d 0x17f45a34b6588f2)) (q (w 0x28162de8a04968f 0x30ba513c541144d 0x11fc5464bbd88f2 0x2d7e2fd8b5e951b) (w 0x2bca26fc60909bd 0x17f452f4af3829e 0x2176303885c97b3 0x2fb258dc6091635)))) (q (q (q (w 0x16642be4bed8eb2 0x745974c2f9456 0x24005810a965f 0x30ce14e8c329883) (w 0x2d8a531c53914c5 0x128c5534c4388a2 0xc6c4c04aa7907a 0x1ea41b7868e988b)) (q (w 0x312625b89e8988f 0x156a625c4b30582 0x30f2626c4b5096e 0xb2c4004c4f8596) (w 0xdb456f4c518f52 0xd741828c3898a7 0x133c0db84fa98ab 0x200426c881498af))) (q (q (w 0x316e228895a98b3 0x144c28880530391 0x186e30d84e698bb 0x16ea62fc44316c5) (w 0xdc43cc4c618496 0xea461c4c638d02 0x144c5e985349873 0x1ff426c881098cb)) (q (w 0x44009865a98cf 0x1352634c7f3001a 0xc7c4ac4bf997f2 0x16143de4c6b8012) (w 0xd145784c6d8f72 0xc0c01c4c6f8ab2 0xc0e23489d28073 0x1fcc3f785850fed))))) (q (q (q (q (w 0x44009817098e3 0x5aa639c4b3001a 0xdc43d24c758026 0x18643184c778d16) (w 0x13dc17e8b8698f3 0x2e1e24c89cc85fb 0x256a63dc3bb0af5 0x12431e4c7d853a)) (q (w 0xff417a89c498ff 0x101c20d80e0938b 0x31fe00e8c7e9903 0x1772641c20b0cdd) (w 0x1b8a545c42f1516 0xc6c54d4c858596 0x32262e085dc990f 0x1bd4645c1a70de1))) (q (q (w 0x323e2cb85ba991b 0x14742fc85850bb5 0x9b41388c729923 0x13c02989aa9927) (w 0x440068662992b 0x5b264bc7e70026 0x1fe264cc013001a 0x1b1264dc5470a86)) (q (w 0x1ac0fd4c9d81f2 0x70407c86cc993f 0x1422650c2810506 0x328e2e681c10a86) (w 0x32963cc83070f7d 0x2b8a653c5cd0509 0x41464e4ca98596 0x32ae1838666993b)))) (q (q (q (w 0x32b62e485c50eb9 0x1ad2657c6010be9 0x1b8a658c0fd020a 0x1d42659c47f0902) (w 0x32d634c86dd019e 0x44009800d0c81 0x4c5f54cb78fc6 0x150c0e0882e97d7)) (q (w 0x32ee1c685609973 0x2e0a65ec3bb120d 0xeec21e89ab05fe 0x32fe243835285ff) (w 0x7ea660c0790f31 0x11aa661c54900f2 0x3316090811d00c6 0x1982663c5470be9))) (q (q (w 0x8dc113858b0c56 0x267440d8778844f 0x15242a187a0846f 0x332628e8b2a8c57) (w 0x332e165854506a1 0x28ea13cc18304f1 0xbd44b84a3b8c12 0x333e2fe876a999b)) (q (w 0x33363d88ccd0589 0xa6a668c4530c75 0xdcc569429b8532 0x115c229863e95a7) (w 0x334622b8cd099a7 0x335624882f10b59 0x7dc0fc80190321 0x24b200cc60f0c42)))))) (q (q (q (q (q (w 0x250c3614cd780fa 0x110c224845b0f56 0x336e18d8ba099b3 0x199266eca891111) (w 0x334c2464665860a 0x337e0808a4d0c22 0xaa2670c31b1511 0x17a42ee4ce38b56)) (q (w 0xc741ae4ce399c6 0x170c5574ce580f6 0x7fc6064ce78522 0x33ae18d8a7699d3) (w 0xaa2676c4e90b75 0x1492677c2910bfa 0x3e436145258c2e 0x177c4a882aa99e3))) (q (q (w 0x170c29b893692a3 0x19f41cd855e926f 0x2b043d54cf38a36 0x3372560c3050636) (w 0x110c66c843f0212 0x333266ec4490f56 0x33d61c48a9b0576 0x33de29483110a29)) (q (w 0x33e629483150a29 0x33ee454831b111d 0x33f633e8ba90d85 0x33fe66b831d1111) (w 0x1eb2440c13d1101 0x50409e813319fa 0x33f609c86a10f62 0xf1251dca3b10a1)))) (q (q (q (w 0xe52680c5811456 0xdf44f04d038822 0x23c615f88f09a0b 0x316a604c5f91811) (w 0x11ec52a4c5b852e 0x18244b1447b8bf6 0x181c15649638f5a 0x2f863048be094ab)) (q (w 0x2c725a9c28f16a5 0xf8c0934d078822 0x126c20983969a13 0x20a44c5835c9a17) (w 0x34361048c0c9317 0x2d3a687c3631529 0x28a2688c2910bfa 0x33b44938d1387c2))) (q (q (w 0x1ec43db88d5184a 0x12745954d158f66 0x14741838ca29a2f 0x23542088c049a33) (w 0xb1246ac7b10f6e 0x157c48c8d1b8682 0x34765488b1d1233 0xa12560cac114a1)) (q (w 0x2bfc4ec4d1f8b86 0x348e23489d89a43 0x182452e4d258936 0x34a603c81fc9a4f) (w 0x183603a80710c19 0x154c2a882f109cd 0x126a695c1d703b6 0xf7c48c4d2d8736))))) (q (q (q (q (w 0x34be1c485609233 0x170c22481051515 0xa4469387ac9a63 0x1eda699c7511a4f) (w 0x34cc3de4d359a1a 0x6e45604d338dca 0x151c3d985430f6a 0x2602560c5490f2a)) (q (w 0x146469bc97b009e 0x34ee18d89091a73 0x128c5608ce70f56 0x15243da87b30f2a) (w 0x1d443d885430a8e 0x80466f4ac18e6a 0x337e3ca8609181a 0xbac66e8c870e3d))) (q (q (w 0x1edc33e8cd1071a 0x30341048207167a 0x1c343d887af0f06 0x11243d5845b0d86) (w 0x1eb430481b1091a 0x33fc66e42eb8f7a 0x81c3db867d071a 0x1eac22d86c30412)) (q (w 0xbac6068cd90892 0x6c4246873504be 0x18243dd86e50282 0x1ef469987ad0ea2) (w 0x1c343d7878319be 0x6c4699873504c6 0x1d443dd86e50282 0x2d8a175c7bd0f5a)))) (q (q (q (w 0x33546694c878522 0x30342ed81d90c22 0xa442e1860916c6 0x1ebc3c181410b36) (w 0x1d443d681b10e1a 0x31b437287b90f76 0x34cc131825f05d6 0x34c2175c7bd0f76)) (q (w 0x1c362e18105115a 0x1ef43d68ac10dc9 0x1c3c1da8a748f5f 0x14a427a84f3058a) (w 0x1ec42af85610a56 0x19f41c6899e915b 0x11246068b4703fe 0x50414885c30c12))) (q (q (w 0x504674499f8f5a 0x1d443de86e50f5a 0x25bc1da8a3a9583 0x6c43d888ad06c6) (w 0x163c5cc4a3b8f5a 0x278427982c51733 0x2d1c33e838d1976 0x96c68a84bb094a)) (q (w 0x1eac5608a3b1a4e 0x1d443d8854d133e 0x1b940a082eb0f7a 0x14524cfc7350f5a) (w 0x2c3251dc1df03d6 0x34d2560c6090522 0x5043a887bd133e 0x267e39a87ad0dca)))))))) (q (q (q (q (q (q (q (w 0x17741e780ab044d 0x11240828283085e 0x50460642278b86 0x1d443d687bd0dca) (w 0x7fc42d88ac879f 0x50411387ab079e 0xbac2d485650dca 0x1eb430487bd0522)) (q (w 0x2972113c7510362 0x1ef414886e504b6 0xf3e3a887ad0c12 0x157c2b0852f16d1) (w 0x216e1c98c2c885f 0x1c3c5a288ad885e 0x12ec52ec4a51566 0x1ec44d383cf1a2a))) (q (q (w 0x7e40ff854d05d6 0x1ed40e089530cfa 0x1e43a887af044e 0x1cd4372899f0f2a) (w 0x89c58687b6844f 0xa4437281410e6a 0x1d443d686090f7a 0x1eb43048b4e844f)) (q (w 0xf3e3a887bd0522 0xa1414080a916f5 0x1ef414889628153 0x244c2fa42818ea2) (w 0x258e03080a08f5f 0x1eba140c2810ed5 0xa041e78d150a8e 0x170c3d686090362)))) (q (q (q (w 0x89c17587510f7a 0x1824586876b0e6a 0x1d443de82910f5a 0x1b92113c76b0e6a) (w 0x1eb43b582270282 0xa062cd87b8844f 0x2642175c0d31111 0xe642b043cf8732)) (q (w 0x136460a460989d6 0x2646221847c8f5f 0x267e3b58c0d0ea1 0x331a4b2c26512c9) (w 0x17f42e187b310ca 0x157a5a7c76b0ea2 0xe6c3048b4511ae 0x30345a381ff0cfa))) (q (q (w 0x89c3b587510f62 0x1dac3a88d350946 0xa4468f48d7969e 0xed42114b698382) (w 0x2d84443843d02aa 0x41407c87ab0d86 0x308c5b480f70dca 0x235c3da8b0d0f6e)) (q (w 0xa442fe82270f62 0x1cd45a7876b0ea2 0x33cc2ed48878f7a 0x1edc60681ff040e) (w 0x89c4438c6d1a1a 0x1ef414885fd0b86 0x1cd43dd876b0ea2 0x341467a8d34910f))))) (q (q (q (q (w 0x34dc48448d78f7a 0x223c46b84a314a2 0x1d443d88cfb1152 0x221c39a82270ed6) (w 0x2bf62308afc91af 0xe244aa86c30cfa 0x22a4447812b01f2 0x89c3b58b690dca)) (q (w 0x1ed469a87510382 0x1dac3a887bd11ae 0x3332095c8870e6a 0x2d6c67d88a91482) (w 0x1ef469a8227111e 0x221c39a876b0ea2 0x56468e48878256 0x19f4132839b0d42))) (q (q (w 0x2d1c15487b703fe 0x170c3d88c91181a 0x221c3da82910bfa 0x1eec39a812b0f72) (w 0x1d443b582270f7a 0x1a862748ba28257 0x19f41cd8aa30abd 0x235e4cf87bc910f)) (q (w 0x235c0ff8207110d 0x4ac113876b0f62 0x1d443de8d350e6a 0x2972443c7350ed6) (w 0x23543db84bb134e 0x2d1c0ff82090cfa 0x1ef411387b1181a 0x221c095876b0ea2)))) (q (q (q (w 0x157c24f8bbe91ab 0x96c3db839b1a2a 0xaa40ff82090cfa 0x89c3dc8c0d168e) (w 0x1ef414885fd0b86 0x150c095876b0ea2 0x1cd446a88870f6a 0x89e1168a3c8257)) (q (w 0x342a39ac4bd03f5 0x33f4372488782b2 0x3492095c76b0256 0x156a233c467072a) (w 0x161436a455b924e 0x24443fc48d58da2 0x16f43e5486790ce 0x167c2d1881091af))) (q (q (w 0x249e2768cba9223 0xa7a4aac5c11515 0x10a44fc499f98f2 0x81c4174429891a) (w 0x27e60228124934f 0x200251ec4491911 0x128c5e94a5d998e 0x235e2e088d69517)) (q (w 0x2a8e2df85bd1009 0x23ae47581a711d1 0x150c36588c90d99 0x79c6124b4f8a8e) (w 0x14dc3d14b6983de 0xdb43444b7b8a82 0x204a5dfcc030cf6 0x171e46b87cf0b8e)))))) (q (q (q (q (q (w 0x152446bc5470f3d 0x30b62fc87d89807 0x235e2fa8a3711ad 0x13d4636c2190ac1) (w 0x288c4074c79871a 0x32660088c989913 0x17d252dca5b0a21 0x7540fc4ccd9936)) (q (w 0x85c10c89f499ab 0x3376163830899b3 0x8825f5c7ef17d5 0x14f43d14221840e) (w 0x112461d4cdf8a92 0x1a3c224867e9877 0x30c661886f899cf 0x33ce367829d101d))) (q (q (w 0x33d636780fb0f91 0x116622c84550c7d 0xaaa67ec29d16c5 0x7d62f5828503ea) (w 0x32343774cff820a 0x34562e187ce9a17 0x173c2fa829119fd 0x12c425685ac99ff)) (q (w 0x258e10b89629a3b 0x35c03e819917ed 0x9144fa4bf7805e 0x2400581109a3f) (w 0x34c6606880e9a4f 0x170c3af4d338ebe 0x18c08f4d35901e 0x34f652f875e9a6f)))) (q (q (q (w 0x32408f4d3f901e 0x31c07a4d4188c6 0x35161038cb89a87 0x351e08481070e15) (w 0x201a68ac5cf1a29 0x13b42b04d4992d6 0x35362cd87a49a97 0x33fa493c219124d)) (q (w 0x8ec2ed4cff8bfa 0x353e02c809c8477 0x7d26a8c6071619 0x150c52141f58bca) (w 0x52c0a8866c9487 0x244414087ba9aa7 0x1eee069863c8503 0x2446252819902e1))) (q (q (w 0x355640185cb0f91 0x355e40785c10f91 0x35663d0851d0f45 0x244c3d985a30ff9) (w 0x1bdc2ce86ee9ab7 0x2c8e59186f49abb 0x227a6afc5291529 0x227e3e087110f0a)) (q (w 0x1eba6a7c0351a9d 0x11243e347af86da 0x7b408f4d619012 0x16442dd4d638542) (w 0x359e2ce8cc69acb 0x27fa6b4c1350d79 0x25bc6af49ff8382 0x1d2a6afc41516ea))))) (q (q (q (q (w 0x77c64c4d6b8b92 0x173464b4d6d835e 0x17144044c9797da 0x27d40098d009adf) (w 0x1d3c2e687a09ae3 0x35d60e08a0c9ae7 0x35de3b185cd100d 0x35e637885cd0db9)) (q (w 0x35ee09a813f0cd9 0x3402641cc830de5 0x2ebc3e64d7d93ea 0x1d8c40388150da6) (w 0x1b4c56886f69aff 0x1d72568c763102a 0x16fc3b24d818b86 0x17ec4074d838b9a))) (q (q (w 0x7044014d858c0a 0x26b43444d878ebe 0x24da6c4c6870d1e 0x5243374937893a) (w 0xdb44d641499af6 0x1d3c03c86dc9af7 0x1be44d686f29b17 0x363e2d087f89b1b)) (q (w 0x224a6c8c5c90de9 0x34562fa88939a2a 0x364e36e85cf0dcd 0x1caa6cac4b718b9) (w 0x204a6cbcbed0b86 0x1d826ccc5c90b86 0x366e6cc87650b7a 0x1e9a6cec1310d8d)))) (q (q (q (w 0x33c43a84d9f8b3e 0x2abe0e08aae99e3 0x1de209fc13f1759 0x1a6a5d6c6ad029e) (w 0x1a4a6d0c1410276 0x1a626d1c141029e 0x17d26d2c6a30b9e 0x35f2214c0cf0852)) (q (w 0x1c4a6bec01318e6 0x369e0098011001a 0x36a609d81350d21 0x36a434981450d69) (w 0x2ec62e58bb0828b 0x2cfa6d3c7c31b4d 0x1ea26d4ca5103ca 0x1b3a6d5c6c108b6))) (q (q (w 0x2d346d6c80f08b6 0x1c3a5a6c48d1b56 0x367c3ca470f8b3e 0x1eac2d287c48f2b) (w 0x1ef42d288009b3f 0x1f342cf87aa9b5f 0x1edc2cf880c8f57 0x1ea46ac85de9b63)) (q (w 0x48c1f380ca9ab3 0x360c6c043e7823a 0x36ce18d89089b03 0x16326dac2cb1459) (w 0x22441bb832d07a2 0x16364bd8c6a87a3 0x2a8e5518d6f1025 0x2c3a6b7c36319ad))))))) (q (q (q (q (q (q (w 0x36de21f84410af2 0x360e6c18d811011 0x36e63ad85cd0ff1 0x26b26ddcb451589) (w 0x9226dec37b0416 0x2aa42cc4dbf9552 0x370e26583fc9b83 0x37163b281050f9d)) (q (w 0x228c6e3c3370abd 0x16743b14dc995d6 0xafc2124dcb8eb6 0x37406f81709b9b) (w 0x166c2ce87fc9b9f 0x2b4656888068ffb 0x10ea6e8c5a11021 0x166c3464dd3860a))) (q (q (w 0x1b4a6ebc68b1bab 0x37663b1881516fe 0x376e4078a051015 0x1234248836d1b55) (w 0xb6c4c9862c9bbb 0x1d940e088089bbf 0x377e25d8dde9bc3 0x1ffa5c8c31b1721)) (q (w 0x13323fec7fd1ba2 0x376c4064dd1896a 0x378e3fe85f49bb7 0x1e9a6f2c59b1019) (w 0x16843fd4d4d9a9a 0x1e7c2d087a49bcf 0x440068c749bd3 0x37ae3fe8ccc98eb)))) (q (q (q (w 0x10961fe82f50849 0x25f26f6c59d1779 0xf442464def946a 0xf4626c859d187e) (w 0x27b601283f913d9 0x17d26f8c1070cb5 0x88c6ec4df39b36 0x1ea43d788009bb3)) (q (w 0x1ebe2e1880f102a 0x186415b85230105 0x161c2c482670c5e 0x136456988910b62) (w 0x256c37940838b3a 0xade59186dc84cf 0x148e0ca81af099d 0x1b922c3c16d0a31))) (q (q (w 0x16743f145898b46 0x2b4e4ad87c88c5f 0x2c8e3fd85a50f6d 0x37d636585a50d85) (w 0x37de33a846f0ebd 0x37e6347846f101d 0xe26fdc45b16c5 0x12d417f4039836a)) (q (w 0x308e15e8c2285ff 0xd32241c4831995 0x172c513434d88fe 0x1bf616086fc944f) (w 0x229223cc4791499 0x11d460448a58bfe 0x275e2e689d6949b 0x186a4a3c5c3128d))))) (q (q (q (q (w 0x17345ea44ad895a 0x149625785248c37 0x27aa09fc475027d 0x152411049eb88ea) (w 0x302609e8bc897ab 0x27fa665c13d1061 0x5cc69545cb8b96 0x10be0c2842e82e7)) (q (w 0x28f2456c1851159 0x121c51b49ff8bf6 0x1ce623a8738946f 0x338a51ec59d0b61) (w 0x31342ad4ce38bc6 0x25a629f89688ab7 0x31fa23ac4750e19 0xaf42c9470d816a))) (q (q (w 0x11e630084788b27 0x2ec2452c5391149 0x313448c447f88fe 0x22b610b88ac9233) (w 0x25a25d8c5bf1921 0x17ec23a45c58b8a 0x25a62408a4288eb 0x2cba1cec2bb0739)) (q (w 0x79464c4a4388ee 0x19f42cf868c98ff 0x1c3e3878c688cfb 0x732648c20b10dd) (w 0x314451641cd83be 0x1bba695c6f90d66 0xb2c3a74c85990a 0x173434c4dfd8eb6)))) (q (q (q (w 0x8b46144dff8d56 0x38062c0843d0872 0x380e33a85cf0cfd 0x108a648c06b1921) (w 0xa5c6214e059522 0x16c45028c589887 0x1be409786d498b3 0x1bcc09786ce9c0f)) (q (w 0x382e2098b1c9c13 0xc6631b83191c09 0x44009816b17f1 0x15143d14637801a) (w 0x319a40fc81f0ff6 0x1aca2d8c5b118b2 0x14fc4004bf98b0a 0x15143cc4c599012))) (q (q (w 0x15143d44c678faa 0x34ae69587bc9c1b 0x5243408d9d0dd1 0x16c62d88dda8293) (w 0x1d6a1e8c3d11001 0x1ab26cec75d0a7e 0x82c3424ddb9c12 0x293433a4e098ff6)) (q (w 0x383e4dc89d2949b 0xeec21c4e118776 0x1b8c1b88d8c9c27 0x36363788c830cde) (w 0x3856357812f0da1 0x21ba6c6cd8d0de5 0xe444e94e1780f2 0x3336666803e8723)))))) (q (q (q (q (q (w 0x37be16d83891bdd 0x380470cc9ef1589 0xc0c84e018776 0x59c30a86290c46) (w 0x12ac2578b2a8007 0x75c11a819d0006 0x21bc2e58ca703fa 0x67608285430382)) (q (w 0x20020ebc5410f3d 0x21cc37842359c1a 0x12be6c886dc8957 0x1d7a439c44310a1) (w 0x17243b14d918b92 0x1d542e687d69c1b 0x32c464e86e69c37 0x3f607e847e9c3b))) (q (q (w 0x28f270fc0790339 0x5b46324a3d89b2 0x15fc1f0842498cb 0x10961df822d01ba) (w 0x1a54710c26510b9 0x1b7a711c89b0c96 0x1dea6d1cda11b46 0x1dd43bc877f1632)) (q (w 0x1aa458c86ae9c4b 0x389413286ad0d66 0x21942d8c82d0b62 0x389614889fe9633) (w 0x389e3a5814f0d31 0x303461f837b0ced 0xfc6fc82371bee 0x1d4c686876c9bef)))) (q (q (q (w 0x1e4c1e84df98db2 0xd6a1e8cd1d1bf2 0x30fc5a68363035a 0x37dc1e8810902ba) (w 0xfc2b2848910ca 0x6b602880430092 0x235a5a6c82d1a7d 0x1234221843f063a)) (q (w 0xc8443c48d790ca 0xf4446b8d8310f3 0x21942b2803f169a 0x2c645a681ad1632) (w 0xf0443441ad90ca 0x9640bf819a91af 0x377469fcdbf1b82 0x129446b80b5020e))) (q (q (w 0x8b41e0857f0b02 0x2d341e881ad1c46 0x219458c8565007e 0x235e1488af2835b) (w 0x16c20d6cda30359 0x14471145b18ffa 0xeec212843d0872 0x2d3424683d10886)) (q (w 0x6b42d885650912 0x235c35441ad807e 0x372c2ce88010eea 0x378a0d6cda3035a) (w 0x2e821e8cd9b105a 0x2c1a212c31b161e 0x7dc26287770372 0x634102851b0a3a))))) (q (q (q (q (w 0x167426c80830952 0x1dc438187750efe 0x2b0440040838ece 0x20c5098dcb0b3a) (w 0xddc29044a981c6 0x209444888a50aaa 0x98c37c84d91046 0x504377859d10f6)) (q (w 0x38c04182090952 0x174456e44a9807e 0x13162e1875b114a 0x1ebc290c07b18d5) (w 0x360c06d80d31132 0x34fc2bf45b18eca 0x1ec0b8822d0782 0x1ebc18d8b9112b2))) (q (q (w 0x17464498d83007e 0x1c54428844315b9 0x1d942d885d10776 0x20c1048df7098a) (w 0x224c6c1803f01c6 0x6b41e8882d0952 0xf440a088ec87a3 0x20b401f80830952)) (q (w 0x2af2041c1ad01c6 0x20b469e40e38212 0x20c40787fb0b3a 0x6b62ce88008107) (w 0x2e22175c0db05d5 0x173c38943d180f6 0x54c07a44a98e02 0x35a436f44c58186)))) (q (q (q (w 0x174611182868b63 0x20c23d7c3a113f9 0x173c3b6482384ca 0x50435a48258e96) (w 0x16c62d8887b8296 0x235e3b481410dc5 0x27f63ba81410ddd 0x50431e4a399472)) (q (w 0x5044124ac19136 0x2c664fd8850960f 0xa125a6cd0d1029 0x2d343b14b899a92) (w 0x20c40687470efa 0x8ee11d82a88e8f 0x1bda5c8c31b12b1 0x1df43a38d3d8282))) (q (q (w 0x2ff461e40838106 0x14fc3bb47478ed2 0x14c56a4c3d8eea 0x190429f866295ab) (w 0x36fe502877e9ad3 0xfa6eec5471409 0x326c51f4de39bd6 0xa446714a3f807e)) (q (w 0x1dd440084491bd7 0x37e66e58df78b3a 0xfc6e58cc70eb5 0x1dd467f86ee998f) (w 0x331c01f85f50a8e 0x388c52e803e9c47 0x30ba52eccc71bee 0x331e0b8817b02de))))))))) (q (q (q (q (q (q (q (q (w 0x273a542c5291509 0xd6415c82c1066e 0x1b643b24df795da 0x293e527877e9c47) (w 0x1372714cd670f89 0x4042d685db03b2 0x114c2c28291181a 0x1674248848d065a)) (q (w 0x38a6714803e89bb 0x226252ec89314ba 0x377632086491bba 0x1e7c18d858d1211) (w 0x129c2fa85470a92 0xc846ee4e2b807e 0x27ec21e843f077a 0x1ff401f8de31c56))) (q (q (w 0x243c0cd4ddd94ba 0x38b614782849c57 0x151c64d83210c81 0x1da2717c03f0bea) (w 0x21947174e3197fa 0x10f421f83c10776 0x1fe26eeca5d1bba 0x27ec6ee41d783ae)) (q (w 0x31326eecd9b13f7 0x38be0c081850436 0x29724fdcd8313f5 0x25bc1ac486990d2) (w 0x31442e18dfc9c67 0xf0443c8cc69bfb 0x27ec6ee8a5d10d2 0x21e65518de290d3)))) (q (q (q (w 0x27ee3bf845b0d79 0x18d4320816109b9 0x1c0432488991136 0x13761d4830082c3) (w 0x238c4008547007d 0x38a43fe8df3149e 0x366c0b04a4f9b36 0x1af44fd897482c3)) (q (w 0x366c3a5877b0efe 0x1d0614e874092eb 0x23bc36088730bb9 0x1d0436586bb0a8a) (w 0x1d0452b88d48e83 0x2c643d447419b36 0x25d43a088010a8a 0x58405e81071be6))) (q (q (w 0x21e452784a712ee 0x1e820b0c7fd10d2 0x75e0eb853f0a8a 0x25623a0ce2b04b1) (w 0xba2439c0510092 0x218c66642e985ea 0x21e64318e291bf2 0x23561d084430871)) (q (w 0x1443d7c7af07d9 0x198c2e6870092eb 0x35cc165897493f7 0x28fc4fd8db910e6) (w 0x219443c88690256 0x2ec05e858092eb 0x5bc0848e0093f7 0x21e44fd89751032))))) (q (q (q (q (w 0x21e64348161094a 0x1e44bac5c30f51 0x1eba51fc8ed1b16 0x31ac60185f51bfa) (w 0x15fa3d7c8650256 0x11cc4e283e504aa 0x14a43d783bb0872 0x4244bb85150966)) (q (w 0x331c0288049009e 0x20c4348489007e 0xf9652e816110f2 0xf341d6832d0c8d) (w 0x123424882f10566 0x37f468e85ad07da 0x109c69f8c030bea 0x21940958583007e))) (q (q (w 0x2f42bf8d3f0e2a 0xf9405380bb016a 0x58443c856510d2 0x53c335416194ba) (w 0x2c1c6c9414f82a2 0xf364fe8d67075b 0x5821f2c38d07a1 0xd621e6c03f079a)) (q (w 0x38c4323c38d063a 0x36fc3bd47af858e 0x58401f89fd0a8e 0xb2c32386e290d3) (w 0x50415b4647858e 0x27f42a3859d10d2 0x2b1215bc161007e 0x21a62208321094a)))) (q (q (q (w 0x1ebe09587af07d9 0x1ebc0a0864707d9 0x21a41d083bb0256 0x368c09680591a82) (w 0x16742d8848917b6 0x34c5ab464793fa 0x191c56083c1045a 0x16c46d18083056e)) (q (w 0x2b02041c161079a 0x16c40418109020e 0x11aa041c161079a 0x5043b9416193de) (w 0xe3467242b78dda 0x191e1488474879b 0x32f23d7c305197d 0x1214095486981ba))) (q (q (w 0x293e61a88a690f3 0x81c0968c0d0df1 0x11845e781570cde 0x236c46f87050362) (w 0x22a443c86dd1882 0x21e669381b1080e 0x1ed637884850f69 0x1b0a52ec30f13b1)) (q (w 0x121467887511266 0x237c68289d88d87 0x27ca3a8c1b11152 0x1be2583c31b086e) (w 0x2c1c3da8b199992 0x127424286f30dba 0x135409584ef09d2 0x1d440cc82df09a6)))))) (q (q (q (q (q (w 0x22a446d88df10f2 0x1d4644781b1080e 0x32cc37384870f2d 0x6c4203875090f3) (w 0x55442186928ea3 0x210e24281b1025a 0x6c424d8b45021d 0x242416f84a6979f)) (q (w 0x30d6004831b12f2 0x32ce08789570589 0x27c45e788431881 0x2c62421c1b108ba) (w 0x1bbc6598843120a 0x237c0d884a51a0a 0x8243da89011152 0x2c62421c4850de6))) (q (q (w 0x66416f84d5093a 0x22a43a886f31086 0x121436e88db0e0a 0x273a421c7b50256) (w 0x263c182892d13a2 0x17cc4218a770712 0x22a446f81b10bda 0x236c3da81c10ea2)) (q (w 0x210e09584850dba 0x1f433782070955 0x22a42f9884300d2 0x4ac24288db0e0a) (w 0x134c26b8a4e9087 0xed4253819905be 0x2284087820910a2 0x29dc54486f306c6)))) (q (q (q (w 0x1214421831b1b66 0x17cc382812b11b6 0x22a446f80090362 0x210e28e8c1a8be7) (w 0x21b463d83ff0b31 0x263e2f987510362 0x22424e8c30f1511 0x1fcc3f187eb18e2)) (q (w 0x293e0d889d313e3 0x1d44527837d13a1 0x17cc0d884a5131e 0x1bb4243879c93a3) (w 0x2f3e4e981b09633 0x31c63798e210d25 0x1e843d188430f51 0x1e7a659cc71090e))) (q (q (w 0x3622663c6ef090e 0xe446c6899d027a 0x32cc096849b06c6 0x1c140d884091632) (w 0x2394663875111fe 0x32ce09c869e8723 0x2c645e7845f0721 0xe462f981b113a2)) (q (w 0x274637984870f45 0xc3c5e38e2f179d 0x6c42f98a770712 0xcdc4b38562999b) (w 0x158e0d8838f0bce 0x24d4343894b0ce9 0x10fc620815717ae 0x117c58e812d0ac6))))) (q (q (q (q (w 0x158e0d88b19057e 0x24d634984870d3d 0x252e12c817f045d 0x2c01480f30076) (w 0x13e42b140f381be 0x204079818b0326 0x9941fa8c4102ae 0x1c7c3828b79087e)) (q (w 0xae447f88e5139e 0x12944c78b1d071e 0xafc20489350ea2 0x6c458c8bcf08be) (w 0x3ce1c88ccd0be6 0xb841dd84a109a9 0x17cc07981990c3a 0x26e44858bce81e7))) (q (q (w 0x145a1c8c1b10776 0x12dc58c81c90636 0xc545b844f9830a 0x6c427c8bcf1366) (w 0x3cc1c884a70012 0x6cc4a545178be6 0x28ec0e4456389f6 0xb641ca855f0a2a)) (q (w 0x12d45e783150ac6 0xb8426983af080a 0xe4428b81990c3a 0x6c42f980df01e6) (w 0x3ce3a8800b0012 0x12043774391911e 0x120437c45178f8a 0x388435145638f9e)))) (q (q (q (w 0x4b463884810f92 0xb14383870503c6 0x1024202875111fa 0x2c4ea83c90362) (w 0x3cc43c82dd110a 0x1f0a2f9c39101be 0x17cc4a5c6ed0902 0xf244ea45f381e6)) (q (w 0x290a4b3c00b110a 0x4b4710498f8016 0x21e416e8df69487 0x1d440d88bcf071e) (w 0x2f3e2f9839101e6 0xb044d1832714ed 0x2f3c4d1c0090362 0x36525e7c5f301e6))) (q (q (w 0x2e4c4e984b3030a 0x3cc43c82dd0712 0x17cc5e781b10722 0x134c0d98258979f) (w 0x3722638c97d0af2 0x268c1ca8cd7127a 0x9e443c84a30362 0x17cc26a857904b2)) (q (w 0xb8420483ff0792 0x37c5e781990c3a 0x2c3a880f30722 0x22ac4ac40f38362) (w 0x1bcc31e8209063a 0x4ac46d84850dba 0x89c07987b50e0a 0x24aa1c8c8a9094a))))))) (q (q (q (q (q (q (w 0x36cc24281710e1a 0x1b722f9c0f30256 0x3823a8c485181a 0x341407988df1442) (w 0x2e442f9800f0362 0x27322f9c39101e6 0x12cc0b88ba11142 0xc6c07981b11b66)) (q (w 0x138436e48ab8722 0x8dc12c848504b6 0x5f40cd87050256 0x14542bc8535114e) (w 0x148402588db0882 0x17cc45588730b1a 0x6c45c8831b1a0a 0xe46454839101e6))) (q (q (w 0x16361dd82550b01 0x26840b7845f11cd 0x242c07981b10b1a 0x16361dd8581044e) (w 0x17ce31e84870e15 0x16042c682550e29 0x1ea22c6c3bb01e6 0x1292385c6f9090e)) (q (w 0xeec485858d1c1e 0x1c4a1c8c1b10722 0x1bca455c63d0902 0x19fa495c7c90902) (w 0x1f1c39b87531922 0x43c1ac47378902 0x24f60d883ff07f2 0x2b124d1c04d06bd)))) (q (q (q (w 0x2e4620383ff17e6 0x2f3e35184810d25 0xe444478b910361 0x129418f893c9723) (w 0x37445588791722 0xe44447894b01e6 0x160c44888fc927b 0xefc2bf8b91880e)) (q (w 0x21ba648c1b1045a 0x1cdc37886dd1906 0x1d4a39bcad71256 0x1ec39b4c838902) (w 0xb14189835d00d2 0x24ac64888ab0762 0x10144a580f30a2e 0x1cde1c8888f0362))) (q (q (w 0x1cdc2bd8b910361 0x24ac64888ab15ca 0x3cc1c8888f0a2e 0x43c1d889a08e6f) (w 0x290c3824b9186fa 0xd0447e8bcf0936 0xfd44d084070812 0x2b541ac8515032e)) (q (w 0x22ac39b84a5063e 0x145c20280f31922 0x24f44a58b911256 0x65e0d88391111e) (w 0x1cde11683bf0b01 0x65e1c8819710f1 0xe4644484850c79 0x1ece3d984850ddd))))) (q (q (q (q (w 0x22263db84850de5 0x229a421c8430e09 0x1b7448288db1992 0x1ecc0cb812b090a) (w 0x129c39387b51112 0x1c9e454888f032e 0xece20283b31341 0x16142ed89970e09)) (q (w 0x226428e85ed0bce 0x179e07986630c96 0x19242f384070cb5 0x1c9c0cb80f30362) (w 0xc3c4f883b28bcf 0x2e8422f8a4e8bdb 0xef438a84070bda 0x3cc0d885e701ba))) (q (q (w 0x2b5a2f3c727032e 0x1bc22f6c5171086 0x1c12240c7c70902 0x6c42048bcf10fa) (w 0x145e49585170e4e 0x12042b185ed1255 0x101c47e44818bce 0x1c9c0d885e70902)) (q (w 0x17cc18d85868903 0x26e458987148bcf 0x6c42f380dd077a 0x1c9c0cb84a701e6) (w 0xc4448445e78902 0x22ac06e83b30bdb 0x12042f388791296 0x65c25380f30362)))) (q (q (q (w 0x22043ac44818e4e 0x1a0c3f586ed0fee 0x26d4382838b021e 0x239c21f83af0362) (w 0x179e240831d0e4e 0x6c408789c90589 0x24fc3f945f38e4e 0x1fac3f787e70fee)) (q (w 0x101c22181970be6 0x117422f8481063a 0x179e39381b10bce 0x274c2f9c3170871) (w 0x1e923d9c1b107ee 0x121c3d04843890e 0x210c37a487d8de2 0x12043d987269087))) (q (q (w 0x17c23d9c5e71632 0x6c420388ff0b0a 0x3cc3d987150742 0x65c421870b0e4e) (w 0x1c562f38cc710fa 0x1c5458c89bb0361 0x2d222f3c5e70e4e 0x179c0cb8321094e)) (q (w 0x179c1908b0f0902 0x65e2408197094e 0x65c2b1851711f9 0x65e0d88727080e) (w 0x120615f83371605 0x145e38287510255 0x27645c38cfb1525 0x6c41c489e111be)))))) (q (q (q (q (q (w 0x15c22f3c197111e 0x126c4e689b719f6 0x6c41c489e111be 0x15c60cb85e7111e) (w 0x6c44b883f50871 0x1c7c25a8b8c8bcf 0x101c20284950bce 0x179a38ac1b10712)) (q (w 0x1c5418d81b1092a 0x12d443b4495832e 0x2b9427c45e795e2 0x117c2f389b70966) (w 0x125424d8407080a 0x65c2b881b10712 0x13e664186dc892b 0xd0424d812d1421))) (q (q (w 0x23f45e789cf04ca 0x101c204840513a6 0xa444a581b10712 0x1c1424a856309f2) (w 0x156224ac571032e 0x22a227cc4b5096e 0x37440b4563892a 0x2de41d085f08ae3)) (q (w 0x21f42c688430b0a 0x273c3858529094a 0x101c47f840513a6 0x331c58c81b1032e) (w 0x163624a856310f2 0x12542f3cb1913a5 0x65c2c6838f0ac6 0x2ca434941978362)))) (q (q (q (w 0x1c1409584850dba 0xc744da843e892b 0x288424a88a68ac7 0x158c1c88ba1061e) (w 0x22a446f80f31202 0x6c424d812d111e 0x158c5d08390892b 0x6c424a89d9061e)) (q (w 0x22a446f888f01e6 0x1b0c43786dc8723 0x222446d87050412 0x27cc1af87b500d2) (w 0x118445382c505a6 0x6c41c8845f08ba 0x65c45488df111e 0xb4c67d8bc0892b))) (q (q (w 0x117c22e82c51846 0x223c46f84950722 0xe460cb81b11152 0x140a24acdd10c59) (w 0x140e25081711b9e 0x29bc6e4808f1bdd 0xc3c5c9850310a6 0x101c20289d31706)) (q (w 0x228c16d835f009a 0x12ec07981b11326 0x2392079c391032e 0x99424d812d10ba) (w 0x6c4204893511fe 0x1b72281c0f30722 0x1c122c6c74f090e 0x140e07989d10a06))))) (q (q (q (q (w 0x15422f8c5f3141d 0x26ec28145f38412 0x3cc1c881b11632 0x21e41c881b1080e) (w 0x2ca42c6450381e6 0x101c47f870b0e0a 0x24d427c8a6f025a 0xe440d885030812)) (q (w 0x13e443c89bb01e6 0x6c41c880f30a06 0x19ec243866e81e7 0xe3c2f388a88723) (w 0x121e07981b10712 0xe5c4b2814d0721 0x10241ff88ff126a 0x22a407981b1080e))) (q (q (w 0x1c2c2c687051632 0x12ec4c989d28723 0x3cc1c8837d032e 0x288434941978362) (w 0x19bc28b81b1029a 0x206c382812b090a 0x65c46f8889114e 0xe441be838b090e)) (q (w 0x274a079c1b101e6 0x14a44e941978622 0x65c45189cf0363 0x1fcc1624391880a) (w 0x2baa242c407080a 0x19a243c8a3066a 0x50c49740678086 0xafc1da8a0e8a07)))) (q (q (q (w 0x5c40bc8c648a2f 0x1636286835882f3 0x2e522f3c4e916e5 0xc9c1b0462d89f2) (w 0x1c163f582c48d87 0x145a385c37d1441 0xa444ad4715936e 0x1c9e16f89788e3f)) (q (w 0x1d4625984b70a21 0x200a3d9c0f30be9 0x1f1a3dacb7b0a76 0x316c3bf481795a6) (w 0x1de435e876d0eee 0x23bc2fe89509087 0x1ea465587ce90a7 0x11fa43bc6f91012))) (q (q (w 0x17e440648799962 0x4cc336487d8bee 0x3cc4d24881827a 0x1e9c2ce879e9113) (w 0x329433386e8911f 0x137c36f48a78fae 0x22ae46b87989153 0x235e3eb81410eed)) (q (w 0x356246dc1410ed9 0x237e1ed87690522 0x1dbc3ec871f0fad 0x229e45387be91cb) (w 0x99a247c0f3091d 0x1b7a133c2910282 0x99e18382670cce 0x1bc246dc8db0dcd)))))))) (q (q (q (q (q (q (q (w 0x99e13388fd91ae 0x17f43d38af70d3d 0x1ea43b484070812 0x214c3b648ff8f32) (w 0x214c3bb49018f9e 0x2c7c48088791012 0x110c249840509f2 0x1a7c0a186c090a7)) (q (w 0x1da42048405163e 0x21ba480c7990f3a 0x4cc36249058412 0x24d643c892b8dce) (w 0x1af434d812f0dbd 0x1bc409986cc825f 0x13e458f812f126a 0x110c2498409080a))) (q (q (w 0x329450e86e8926b 0x110c49a87bf0fae 0x1a4249ac0f31202 0x3cc566493d8272) (w 0x25460798a989297 0x205a4b2c0f30919 0x238a40bc76d0522 0x1ea43cb87691156)) (q (w 0x99c4b249978912 0x11f2133c489102e 0x3cc53548178282 0xd044f784709343) (w 0x136a4d2cb550946 0x88c4aa49c98742 0x32c443c86f11942 0xfc07985fd0522)))) (q (q (q (w 0x25562598c4890f3 0x274615c82bb08d5 0x1a024f7c0f317e9 0x53e0a786a5029a) (w 0x1dda4f8cce90abd 0x1e62508c7690a82 0x191c3eb4a1d8c8e 0x23ac5088a1d0a82)) (q (w 0x110c65588d6943b 0x290e46d87be91af 0x2d54251834102c1 0x292619d8a4882c3) (w 0x293e3b485450ee9 0x273a535c49d1c31 0x2682549c33b0682 0x3cc48f4a99911e))) (q (q (w 0x1df42ce8774923f 0x2dec3da87a0959b 0x1df432386f68f6b 0x2b6c3cb4ad38fba) (w 0x25cc5aa4ad781e6 0xa4456b859d0f8a 0x1f2443e88930886 0x2a743b7487d8f9a)) (q (w 0x3cc14887690ef2 0x17e42fe877892e7 0x2b6e4f7868e95af 0x214a47fc90111fd) (w 0x224c24488ff126a 0x214c43c884290a7 0x12244d288ff0886 0x140a421c0f31126))))) (q (q (q (q (w 0x1a8c3b686c504ca 0x102420388430f9a 0xe8448f87e68a07 0x1f0c3ce890b16aa) (w 0x110c2818303096e 0x101420389ce8a07 0x9940a18cee9087 0x1de440686ad0d9e)) (q (w 0x21e62ce89a090a7 0x23fe467877d0eea 0xfa480c1331279 0x2404606893d8412) (w 0x214c47f89a11aba 0x233c2048843103e 0x220a421c0f3080e 0x1db436282650286))) (q (q (w 0xd0442187cd0d46 0x124c1ef84710582 0x140c20388cf0812 0x2a344aa87e688e3) (w 0x1e743f987e30b3a 0x11c418184690f86 0x11c620388cf0a06 0x140e23889970f31)) (q (w 0x210e07983db1a29 0x1bdc15385ab13fd 0xa4460688d7126a 0xcec48c81ff07b6) (w 0x214e0b083df08d6 0x214c5f4886f0eed 0x140c0b08843007e 0x11ac19d891903fe)))) (q (q (q (w 0x287407983df08e2 0x229a421c47102c2 0x110c281884304ce 0x99e238816107b6) (w 0x1db422188db15b9 0x11c413387bf01e6 0x25944ad8bac84cf 0x140c54e88028a07)) (q (w 0x2c0446f897311ca 0x110c0b08267081e 0x11ac19d82c11126 0x3cc23883db07be) (w 0xf6c54c879684cf 0x16744a8450383ae 0x1fea421c7d50fb2 0x37b43fc48538b3a))) (q (q (w 0x210e421891f1006 0x273c421891f100d 0x1232421c1d71126 0x140c42187bf11b6) (w 0xf6c2528ac50742 0x21e43ea450381e6 0x210c51c86d89087 0x210e56980f307b6)) (q (w 0x293c633864711d1 0x273c43e48439086 0x110c28188430eda 0xcec16089d11126) (w 0x11c41ef846b0682 0x368c246426784ce 0x246449e87d88a07 0x1a9409c8c0d03fe)))))) (q (q (q (q (q (w 0x11ac19d876f0dd2 0x140c079840f07be 0x110c1ed8267081e 0x1f22133c0f308e2) (w 0x20ba238c79706da 0x23bc56c45038372 0x2054359877f0daa 0x1fdc20384090606)) (q (w 0x273c407484384ce 0x584400859d177a 0x224c221881510ee 0x27443ef89c70f52) (w 0xf7c23583410fee 0x1aca43bc84304ce 0xf6c43b840f1502 0x99c3ef84430efe))) (q (q (w 0x329a133c0f31086 0x4f433d48438382 0x1b1a43bc7690dc6 0x4cc37440fd81fa) (w 0x16c62d8876f0d8e 0x21e63cc85410fad 0x212a429c8531019 0x97c307484b81e6)) (q (w 0x18be31787f290fb 0x1e623f9c5cf1111 0x3f63eb87bf01fa 0x2eb242fc85f0ef1) (w 0x180c3bf48a786da 0x1b72301c8cf102a 0x1d3c3ae86bb144a 0x1ad2467c2670886)))) (q (q (q (w 0x4bc48086930286 0x312c54989d2825f 0x237e26d86dc91af 0x99c6e588930f65) (w 0x269446b881f0c06 0x233e605846d119e 0x235e5eb823703f1 0x239636a81330efd)) (q (w 0x233e13388cf0ea5 0x23fe3e785fd0ed9 0x1d4c3b288df0d75 0x1b0426d86e291bf) (w 0x1b3426d86f09203 0x3cc2168901060e 0x14742fc85d8885b 0x24065f481f88bb3))) (q (q (w 0x11b62368407119d 0x1236079848d0ea9 0x2c7a467c4f91601 0x2b6c3d449359846) (w 0x85c10c8bec927b 0x17f4221848c92a3 0x1d6449a874b0eca 0x24d2246c26708da)) (q (w 0x50436e49358eb2 0x256e3a5875512ab 0x99c2368935091a 0x1d746e58a8c891b) (w 0x123413386030e9e 0x1b740a08964891b 0x1d2c2fe84070eaa 0x123413384430eca))))) (q (q (q (q (w 0xf9e0af83e6891b 0x1236133848d0ea5 0x247c1d08a6b1505 0x1d3c3ae87650ebe) (w 0x247e133848d0886 0x1d5401f82091af5 0x1d743b2874b0ebe 0x247c20380f30e9e)) (q (w 0x99c3a9848d04ce 0x2b5c5f1877e891b 0x1d64181846c923f 0x372c2fa446d84ce) (w 0xfc2a487650bee 0x58407987630e9e 0x11b41338893091a 0x96c09e82ac8beb))) (q (q (w 0x361461687de926b 0x245f9874092e7 0x2fb40e4822914ea 0x145451d84f51926) (w 0xcd452485590a22 0xf7c235833b0682 0x11b40b085f504ce 0x2ddc3af4161891a)) (q (w 0x1d540b080f30e9e 0x58623683db04ce 0x19ba133c0f3195d 0x1f720a3c6b5028e) (w 0x13d42ac446b9a7a 0x51e440814688db 0x201a246c6430f4d 0x20222fac7a70a82)))) (q (q (q (w 0xfb2321c7a90a82 0x3cc24843ed81e6 0x10c607984308923 0xfca245c0f30915) (w 0x3cc1f843f381e6 0x10ce079843287e3 0xd3a1f7c0f307dd 0x3cc1a8434f81e6)) (q (w 0xd4e079835286a3 0x11ba3a0c0f315b9 0x3cc502446f81e6 0x24e607989389103) (w 0x2c6a45ac0f31169 0x3cc5af499781e6 0xfe079803e934b 0x28524e8c0f317b1))) (q (q (w 0x3cc61f4a0581e6 0x28760798b32942b 0x297a30dc0f30c35 0x3cc67f4a2581e6) (w 0x10a607984289473 0x2cc2509c0f31425 0x3cc52b4a4981e6 0x20e079808294af)) (q (w 0x33b2079c0f315d1 0x17f440945978b2e 0x324c6764a5f8ef6 0x29ae2978529094a) (w 0x38c434d8a2d0dbd 0x178c0958d2b0bfa 0x2ae420d84071503 0x27645358a95094a))))))) (q (q (q (q (q (q (w 0x101c485857b072a 0x333c3de490b882e 0x178c62883ec94d7 0x2a342fe8746951b) (w 0x178c2528ab914d6 0x1d1e2598417080e 0x2a54676852f1925 0x12cc1ca89d90e8e)) (q (w 0x5aa3a3c90b0742 0x13341c4856305be 0x101c27485e7099e 0x273427c8a5c951b) (w 0xa254cc4070712 0x95466c80810076 0x13d40b782530452 0xcdc5c683170abe))) (q (q (w 0x2a6417180bf0836 0x13e44ec8417080e 0x7a408c80668077 0x19e2af83470126) (w 0x16ec27a822913e9 0x10fc033852f049e 0x126c4ec8a590076 0x15f405f8a8d09f2)) (q (w 0x101c3a3864f1216 0xe5412789168077 0xee3a3857d0076 0x19e34d85fd0d65) (w 0x2063fb85fd0ee5 0x252a049c3a107d9 0x70449240bf88a2 0x243c08cc1e3099e)))) (q (q (q (w 0x17843bb874b17e2 0xe542ac851b0bca 0x16cc20b85910972 0x69408c41e38076) (w 0x17f440487650e56 0x16442f285e103c6 0x156428d8417128a 0xec2d984b9072a)) (q (w 0x12e41ca89d9121a 0x2a0208cc03b0b66 0x101c1ca8b8d139a 0xc1c05f41e38836) (w 0xb8e6f081f883d3 0x178c6288a2d0df1 0x12e408c81e289eb 0x16cc5d1803b0b66))) (q (q (w 0x1da201dc03b0972 0x157a08cc7a90bfa 0x1b7a0f1c52b1476 0xea295c6f90bfa) (w 0x240201dca5f0822 0x21bc3bb85150372 0x27345f485e50e96 0x24640ff8a951706)) (q (w 0x2044ec8341082e 0x13d2297c03f0076 0x2a544e6852f0bfa 0x2e0c4ec80670682) (w 0xec53584170836 0xec24984070102 0x124e20b89b68077 0x12b227acc9d0509))))) (q (q (q (q (w 0x76e2aa855303b6 0x14be451838116d5 0x2c223a3c4491025 0x123a480c5e90bc6) (w 0x16408f490b8886 0x24965d486d0921b 0x1d141ae818b1771 0x2e342f384cf03fe)) (q (w 0x10441c784a1180a 0x1fbc20389d91746 0x356a4a5c4e90bde 0x252e4a589f5880e) (w 0xfa52fc7ef0e79 0x1dec14e8a81961a 0x204c20d86d11c2a 0x178c3f78a5f1a4a))) (q (q (w 0x2a0252fc94b1016 0x202c2f1877b11ea 0x1bd452f812d1296 0x2241ba8056951b) (w 0x644000802b0116 0x183c0ba86210c26 0x8e413081f903aa 0x1d140358ccb03f6)) (q (w 0x1abc34582150556 0x44c0aa81570ef6 0x244c52f812d151a 0x178c39087ed080e) (w 0x1bd44a5880b0bde 0x22c17783508057 0x302411c826103b6 0x1e42f785e31072)))) (q (q (q (w 0x106c35740578412 0x1a2c63b80570113 0x252c40585a90e42 0x15e37a802b0f4a) (w 0x14041f783a30619 0xd9c273863f0aa2 0xb341a8835306d6 0x194c31081910002)) (q (w 0x754308860f0c8a 0xab40cf823903f2 0x1e40678cc30556 0x1e3c3f680890412) (w 0x16a42f785e30e42 0xac3d2894b1016 0xae25d87b90dea 0x4e409989250d5d))) (q (q (w 0xae37a87ef0056 0xac345813d00ad 0xfc20384bb0dea 0x20c2015c9f50ef6) (w 0x208c3574057829a 0x4f440887450812 0xac140877b1bae 0xd7a044c6f50bc6)) (q (w 0x4e4156408b80f6 0x102435782650dea 0x20442f182810ef6 0x246453741db8056) (w 0x55c47a82a885df 0x824405839b05de 0x4e413281db03fe 0x2243a284090d5e)))))) (q (q (q (q (w 0xa04408877b0dea 0xae2f187ef0056 0x178c044c8831025 0x76e3b0877b025a) (w 0xa8c2d585db1025 0x17a42f1881103b6 0x824405855f0a36 0x2daa0edc77b0e8a)) (q (w 0x1fbc0e088050a52 0x17a43f682a30152 0x202c10082030ec2 0x2243bd87450412) (w 0x2263bd87610bc6 0x824405855f03b6 0x76e096877b0e8a 0x1922151c2090ef5))) (q (q (w 0xbbe1ae892d063a 0xd42186c079007d 0x111c247435180f2 0x374324436786ca) (w 0x368c156436b81be 0xac3ed85e301b6 0x33a440943758ef6 0x139e1b184908747)) (q (w 0x16ae004800f01c1 0x1f6c307c1410de9 0x141a309c77b0056 0x1582283c5e90bde) (w 0xac3ed85e309ce 0xd0409346218c26 0x108416280eb068a 0x1a41ad87a4868b)))) (q (q (w 0x14340c581fb1986 0xbd413d84cd09a6 0x1b4442d8a95068a 0x92c2ca824d140a) (w 0x2fac1368ced1026 0x18840ff82170432 0x1f6c2f787ef09d2 0x356c3a2877b0056)) (w 0x125c6f50502 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282281160255049905683988545575),(3,15089733908562725388294),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,4353927045188522950663),(12,18278953995425891386640759308260016162),(17,116009685147786),(21,133056007430258),(25,70124486732194071539032209),(27,900811744359817350),(28,128103306305670),(29,1121528813466951794),(31,46),(43,4722659247634904195089),(51,10201604120),(57,16617053865335653605904364094353457167),(59,9187568545176607219914),(64,1876097),(65,9150620962150102802529),(68,616567288320931092251638374432),(69,936862535235281035),(73,116006396289094),(84,2474736252199820223822533220450344),(87,8117414157133615882380),(95,562999986166915101),(113,8412701696994047139979),(120,114363101438023),(121,544988886595018784),(126,579423646275164631315526680635),(127,123615100291544634567647238),(128,563016478237302816),(134,14631010459),(135,1026944424327389391),(140,13825482830),(149,1753174),(151,10470228001),(159,563003285842419729),(162,85772108308513),(163,85771571175457),(164,123155772473377),(167,1008889889078911009),(176,1094496220117393614),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,891355518339429010989130424365),(186,14905419600110310195234),(187,92918531571846),(188,1080993112984207494),(189,99515601338502),(196,194621209362531),(199,2089335797133173826439968242941962),(200,1324114368224616454),(203,8670996659068017959115),(205,126455112851590),(206,282282671486287045049010348046),(211,133606435250206),(214,126452159684727),(216,8892398125847609614551),(217,16108036281),(219,127008761258150),(225,2150183021712667094620374800023562),(226,10994736881380184383498),(228,11544125578),(229,15704883371),(230,128654740119690),(231,15704875146),(235,128658297176175),(237,599227966451566596085580185649),(241,1085496716772851885),(244,4612167953620597694493),(250,33550089841283958229434394),(271,16107577488),(272,4058639516323945988113),(275,133605831172243),(279,133052988022930),(282,126457662636143),(283,131951059410991),(285,316950433490412286018926845984),(292,136355885252793),(293,73148904381181936190546034),(307,549505682912428129),(308,74957828291418468139728920),(316,136351858401432),(317,1085496168560591049),(320,136355683942519),(333,123617277192009961460531234),(337,1089933789570146351),(347,15368724513),(353,125909115519128),(359,12027736546106405347334),(364,8892398125847945208020),(369,8633634733326225235982),(370,119860391796882),(372,126458200121478),(373,689133765377704022),(375,599232802560817564702544609394),(382,8855486620551492485288),(383,1094502817254269082),(384,4612235510914348630042),(385,1026944424931418269),(388,63228026216518),(389,12175328513094859710474),(390,5301854223),(396,5030617005654120920731282910216344),(401,1058466322915647630),(421,1085497268139303115),(422,481935193277063238),(423,495439944778072078),(424,4058644027621698297887),(425,495439394686681102),(427,98416425255046),(435,4722803382066581446688),(437,1089989317458215026),(442,73147944866745732502585392),(450,1121528814205788361),(456,614091105937177056825759629519),(458,1085492869623087313),(459,1026944424327389329),(462,1008923428546789520),(465,8929021331485992902688),(470,119855022612513),(473,68917073721254765286047891),(486,1085487920612253835),(487,1085497268072161425),(488,1058460275534078091),(493,1835137),(498,1085496716705276043),(499,4543725271080200331882919317602444),(500,12148105354),(502,64877025181766),(503,47834259308566),(504,64877025181718),(505,64877025083414),(530,8855495625552529318035),(532,2596440616365724281638123309621273),(534,579418203821215290082472976466),(535,9187564032779745624237),(536,549489738181591066),(537,549489187821797402),(539,8412701700842472407194),(549,123159933321309),(556,123314123386407213708361757),(563,75264524628598619060306077),(565,1117015860943790113),(566,1121528814205796521),(567,62128916791313),(568,8855419053355559501905),(570,73446855664506345412321311),(571,133055538421906),(572,544988886527975456),(573,4612122917624390877215),(574,508960090381475872),(575,481935743771074586),(576,8929291605748087439565),(577,463918595744325646),(578,1013428127887097976),(579,70730683838633239379574991),(581,70375254491216),(582,1117025762320228430),(583,576514084792041504),(584,70375254392864),(585,1121521666642125019),(586,1117024664487215302),(592,16242262243),(594,15705358563),(595,16242229475),(596,981864992377716859),(597,1053902789165694990),(598,297137347494716228791800496162),(599,16241352734),(609,8375353294700285845574),(610,55616380669045303061651592),(621,562999986703556637),(622,37783433386478436409335834),(623,4612122903329330561056),(624,562985691509096496),(626,1044962120431968425),(627,114907555831840),(634,65892213102620431249391647),(635,1080992019110232232),(636,16175112400),(637,1117024664621220008),(641,6309281895559110844433),(643,535987736466440234),(651,8966171583096624423118),(656,8671005660219421368459),(657,127008761061545),(658,277331515939561726010775109666),(659,13429788191944845393964),(661,1056798),(663,75264155693711646371954833),(664,131957302051020),(665,8892384613399460028624),(666,131957301805228),(677,117572168528153037779877934),(679,1085495068377874637),(685,9187564043773251289260),(689,990912328505090187),(693,37783322706010695080042525),(696,8486488680436113498246),(699,1053910488633172043),(707,8670987639219748421766),(708,117655731068958),(709,13724918087124272185396),(710,8744815161659289624774),(713,15101141145),(715,9187568552323835166900),(716,136355885252788),(723,14905509708941195264086),(725,117657945956491),(728,15033663521),(730,1121531012893655225),(731,70730204160228680669446282),(738,517972787932512298),(739,16242131067),(741,3948013091778883608607),(744,806211407468380186),(746,1040449725315375251),(748,4612235521361185693788),(755,9187564043226314358990),(758,1058470171139219594),(760,8634067138824709456011),(761,38689795687284131567771695),(762,1117021364273741935),(769,2031745),(772,1085494517279621265),(773,53199119357155448965939336),(774,122406174417886809864421391),(775,1089933788496535585),(776,15089887040847405711394),(777,133048893849633),(778,14499591230488700059682),(779,14647165183078376472610),(780,14794739135668052885538),(781,576525630670594095),(782,127008023134343),(783,8523422700980246069390),(786,2150183023526277184971203076702218),(788,34458075442046894512341010),(789,128656685785135),(790,75264524655613069126918348),(791,136354878759031),(794,80273610948675),(795,571997215260455925765106925736),(796,3318087),(797,14942313105852063088706),(798,80273610948638),(799,15052993570294320398402),(800,1035908187906162790),(801,128656685891695),(803,73446855664506345747865631),(804,1089951383434608754),(805,1080944184179867760),(807,9003105606939157643476),(812,702641815480746012),(813,1116972981198831736),(815,136905574113449),(817,1053922586415644778),(818,914292853273387022),(819,414381198463688735),(820,508942495175229478),(824,1090000867430719627),(830,1117010364996706320),(842,684627416971264024),(848,9187564045425673273569),(859,576514083919224849),(865,70730204160229230425260170),(876,68725987041312),(877,129208119345182),(893,1049465171377447046),(894,8892389116998885998797),(896,80273610948666),(898,1080980472493310064),(899,1013423729370775712),(901,1026944424126046361),(902,85222285762590),(903,9150548929847785488503),(905,981864992377716826),(906,601709589665870997346227699912),(908,129200737411102),(909,101166211055667),(911,4612194984015327404091),(913,127008761307271),(915,8671010166567827783815),(917,98967590600828),(918,932356186828923019),(921,72846340947973834312122568),(922,35969601890166022993207310),(923,133605831139475),(924,517967289569173526),(925,1121523315976560841),(926,1121521666642026703),(927,1121531013564825808),(928,53332488495136),(929,1067478470241165512),(931,1089933788496765019),(932,136355549880497),(936,15772459210),(970,1117010369157455950),(981,1117012568717582426),(983,7489873533320495882254),(985,70376932425838),(986,131957100494959),(989,689133765377703966),(1017,414381199000559647),(1022,136355684073591),(1035,4169401060405050613791),(1036,1094498968963571890),(1037,9664602161),(1038,508960089509019718),(1039,131956832059503),(1040,131956831281254),(1042,14630740032),(1043,125358554357963),(1044,113813011112078),(1045,614091710584585833374241325254),(1046,16108011631),(1047,4058499894839557218321),(1048,4722659247634904252433),(1049,4722659249284238778385),(1050,94017909022854),(1051,1058459725644046478),(1052,4722875425365424341009),(1053,1008859099196284955),(1054,1094503917638443206),(1055,125358755643545),(1056,62871780463817277046005903),(1057,481918149437284378),(1058,576514083986341919),(1059,53331683188767),(1060,1035947767907999771),(1061,576525630872182843),(1062,8855473062466563088465),(1063,1080943081916342302),(1064,1058466873409683663),(1065,1117024664419229808),(1066,1026937277166174350),(1067,1026937277300465809),(1068,8412670174545636294795),(1069,1085492868750647441),(1070,508942495779250208),(1071,1080949679992578107),(1072,127558852821063),(1073,15705260155),(1074,136354878636151),(1075,131957100691567),(1076,8966144560948835467411),(1077,990912328101912715),(1078,1094498968963571893),(1079,481917598943272974),(1080,4058765607767663427598),(1081,8486466158036507517062),(1082,123154966519841),(1083,113259361976353),(1084,1053965471932342368),(1085,85768417058849),(1086,960678044181140015910979174434),(1087,1026941125658214554),(1088,68727597850734),(1089,4722929468561154310176),(1090,968391031765778567),(1091,1026944424863801489),(1092,4501419935184131153951),(1093,6235720156976914792584),(1094,4722803382616404000799),(1095,1117019165250478158),(1096,66528239034471),(1097,1785979),(1098,4612122903329330552849),(1099,707150362641645626),(1100,80273610948732),(1101,80273610948672),(1102,1008886590141939808),(1103,539769061058762446553242501160),(1104,8412728729038447321295),(1105,1040449725382910154),(1106,544997684567400496),(1107,8855121755855695503393),(1108,4612122900030057349150),(1109,123159127375905),(1110,1121528812594897041),(1111,136353804157047),(1112,1117015867252465760),(1113,4722929496602459209788),(1114,576527280475324507),(1115,136353804116026),(1116,136353804115998),(1117,131955220668446),(1118,13282155690358707970088),(1119,67707557569739948162424879),(1120,16309330098),(1121,136355683164224),(1122,133055269232704),(1123,1044962122311327955),(1124,1094504467595583658),(1125,4722803382616874156064),(1126,8658034718),(1127,9187564044875917402320),(1128,1121524408642306150),(1129,517964540790104090),(1130,120410079993939),(1131,8855364976076042657834),(1132,1099011915446534354),(1133,119853277724705),(1134,936862535235272838),(1135,119857237082170),(1136,127008761372807),(1137,563003285842698272),(1138,85770228736031),(1139,990912328639307915),(1140,126457662529566),(1141,133604488110110),(1142,1007646),(1143,85766269542459),(1144,8929237562002467578061),(1145,1035913683047817277),(1147,71335294236765365886902286),(1148,113257147269167),(1149,13825335360),(1150,128657893703713),(1151,14630789210),(1152,4612222010560893952029),(1153,7489927593560938135594),(1154,4169446081556575019022),(1155,8412701704141543784598),(1156,129207784521866),(1157,995365892903272480),(1158,66496823744058005491163275),(1159,132505111175335),(1160,1053967118582825098),(1161,133055269232743),(1162,126454307012635),(1163,16711983288),(1164,132505983910064),(1165,8855446075509857976462),(1166,16108044399),(1167,1966209),(1168,1053965465556877359),(1169,128657893744736),(1171,1085494517682217105),(1172,1080987070167130256),(1173,981870486714064929),(1174,1040445877024571527),(1175,562985691307573277),(1176,4501487472134567878682),(1177,4612167936026263920666),(1178,6825871803762186903569),(1179,8375384821547145846826),(1180,4722929496051092512797),(1181,127007083511974),(1182,62264992948975559382892576),(1183,4612231017211802509404),(1184,38689795687284131097862161),(1185,1094495670428213395),(1186,1085496168627437740),(1187,4722929492202868924445),(1188,4058765613814977445902),(1190,15369437304),(1191,136347294523422),(1192,1085466478122246202),(1193,4058576456033222402062),(1194,53330676498465),(1195,936862535436583047),(1196,8486466158039661658246),(1197,15032860705),(1198,936862532081139847),(1199,37783433413511580656222258),(1200,508963937799643153),(1201,72845455256526777952116878),(1202,70375254491168),(1203,8929206034605582499975),(1204,4722897966455654309919),(1205,136347495784491),(1206,11544125583),(1207,1085492868750647503),(1208,1085491219147604166),(1209,16107962497),(1210,113257952690235),(1211,129207784136843),(1212,1058466322848465038),(1213,129207784038539),(1214,1040455773166624934),(1215,75264635363109004216041640),(1216,8412701699742960402574),(1217,4722659249284775673885),(1218,644075223075119146),(1219,8744333213820420489264),(1220,1058470171944542378),(1221,72543814313632103021019278),(1222,1094495670428672202),(1223,1089990971020664967),(1224,995357646566055968),(1225,125908511481958),(1226,851250702679670816),(1227,5050916748228279694518374927654944),(1228,1058466323049865370),(1229,131951059542065),(1230,1080943079768596527),(1231,2515266397298923014271456770277404),(1232,576529479699906651),(1233,936862535571259531),(1234,563003285104230429),(1235,4058576456033222516753),(1236,8892272009661457465512),(1237,1094495120404332698),(1238,563012083009585200),(1239,1040449725315760270),(1240,1013426478417297472),(1241,1058469622188712090),(1242,114363102093451),(1243,1026944424931451080),(1244,1058469622188753101),(1245,1026944424931451095),(1246,702630265642000443),(1247,36876296263881447094837295),(1248,133606435250377),(1249,968389381894381703),(1250,8412710711340798935190),(1251,15302631633),(1252,950328246959071261),(1253,8486470663288824971407),(1254,1035945575999725770),(1255,74962293209726508034818248),(1256,563014831989858363),(1257,125359426822348),(1258,968389382498336903),(1259,481918149437308975),(1260,136904500322508),(1261,37783433413511580656353362),(1262,8080610766820489085070),(1263,120410617782426),(1264,8486488679886492393677),(1265,58828167438379),(1266,1026942225236975816),(1267,38689795687284129957158929),(1268,8707921672962785788108),(1269,576514084724531229),(1270,13826056343),(1271,4722803382616336891921),(1272,72846488431801645016768544),(1273,1058466322915647686),(1275,118211594494102),(1276,66497856824778177679360139),(1277,133605830647955),(1278,126450683093025),(1279,563013731606028348),(1280,124807925784691),(1281,562985691509047322),(1282,68725986828317),(1283,4612217505312334897199),(1284,127007620407462),(1285,1099011915513651410),(1286,4501275802401184669725),(1287,8634067138824709456076),(1288,128656685785152),(1289,549504033309442113),(1290,66526963695648),(1291,563012083009732682),(1292,8966198612941531087050),(1293,1121528813870252208),(1294,53332488495133),(1295,16617195862012035674647215093927985158),(1296,125359426732185),(1297,72845455022316501409726489),(1298,576529479699906619),(1299,481939042305957930),(1300,1085495067773632685),(1301,133605831123122),(1302,531472589483401241),(1303,564565645462391544464620978314),(1304,1040449725517127830),(1305,4612167956919938048026),(1306,936862535235461264),(1307,4722915986900672438303),(1308,309520676490623888115099762719),(1309,129206173704365),(1310,576527280341049400),(1311,113257952436239),(1312,129207314849999),(1313,123159932780577),(1314,936862535705018509),(1315,129758144315435),(1316,4058765631409378418702),(1317,132506655146153),(1318,43525941701105167991521312),(1319,126457662529600),(1320,1094503917571096746),(1321,127008760782983),(1322,508942495779258400),(1323,576529478289981469),(1324,1085496717980950733),(1325,71335294353922738880110792),(1326,9187505493132153839819),(1328,69823878784448976383066262),(1329,544997684231815238),(1330,8375366805499167957062),(1331,4169432588351288246319),(1332,517963990765395993),(1333,14362353750),(1334,1058460825156141226),(1335,8892357587952868188320),(1336,932356186828841099),(1337,8412683685340961161351),(1338,136905506832565),(1339,1085491219147604103),(1340,4722875425365692776465),(1341,8892389114799460065487),(1342,8301759996831542100102),(1343,136904701657257),(1344,576522879072960544),(1345,4612194984015730270287),(1346,614091105937186065673744916680),(1347,37783433278374451018612767),(1348,114363102478471),(1349,1094503917571121322),(1351,4169459592354651783182),(1352,123709354016928),(1353,74962293182703810289180872),(1354,1121528814205984976),(1355,4722929499351238410332),(1356,9187564042676491477199),(1357,8486466158589753508040),(1359,517970588104056911),(1360,599233709292125307270466224332),(1361,16242262139),(1362,129206643695786),(1363,73450914556265487358607560),(1364,1103511116020621519),(1365,119861130453138),(1366,8560329705974331457736),(1367,36876185511338519071940639),(1368,1099011915513651385),(1369,136905506963637),(1370,37783433278374451018547231),(1371,8671005660219488985293),(1372,581901340111485295569820836040),(1373,8929215044004330725581),(1374,8412701696994047139994),(1375,74961665925842512922607814),(1376,657601420891791393),(1377,1085497266528428203),(1378,1117026313418997970),(1379,127558852665479),(1380,596758433233287575521941274694),(1381,4058644027621698166801),(1382,136354877857856),(1383,4058639506978097152031),(1384,1117021360918298671),(1386,114363102224523),(1391,576514083986726944),(1392,576529478290464800),(1393,4353868498392762802201),(1394,1058470171206344843),(1395,4501442453732627988506),(1397,70730683825120790760251596),(1398,8634058125577939419334),(1399,9187564043226314367183),(1400,1085496168627699916),(1401,544988885588344857),(1402,62871706699349633019265160),(1404,4612167953620597465117),(1405,119861130453143),(1406,1013430326641533073),(1407,123708816728209),(1409,8929215044004330766538),(1410,72846488431799445993488416),(1411,71032804604059206840533146),(1412,38690238463189493366661149),(1413,4612231017210325770269),(1414,4722875425365692899360),(1415,1080993118353596618),(1416,73450914551760238463795404),(1417,8855495625552529318092),(1418,4612235508163824492576),(1419,1040445877025063113),(1422,8892357587952868163744),(1423,1026944424931295389),(1424,1085496717980852429),(1425,1080990368768385136),(1426,4722659249284574347289),(1427,4612230989720387518496),(1428,4612230989720387321881),(1429,486447590205251631),(1430,544757697290793403921059741836),(1431,118211594018951),(1434,132506856513737),(1435,1085494518957662409),(1436,8966104026352293486731),(1437,74962366992199753001500882),(1438,122105197422654854925770786),(1439,1094504467595583690),(1440,127558852591785),(1441,127558852591751),(1442,16309305557),(1443,4611978784841914384401),(1445,1058470172011749515),(1446,74957828543627195104747552),(1447,73450951170489219281182748),(1448,136355885252797),(1449,4501298320399858393117),(1450,73450951463264434129682638),(1451,63475173277808086433841299),(1452,133606435250389),(1453,8929282601297611768013),(1454,2434178864865468816020628893401122),(1456,1026942225773822109),(1457,563016481593065532),(1458,62128917176352),(1459,8412701701392563749003),(1460,1121528813870096557),(1461,136904500240588),(1462,1085496718383489169),(1463,11544125595),(1464,1058470171004977307),(1465,1044962122311319758),(1466,136904500150425),(1468,130306826453197),(1470,113808983597131),(1471,562982392370028573),(1472,297140974714950986839901093940),(1473,125359158288584),(1474,8892393620048891740359),(1476,74962034441838634165821466),(1477,1121529913046376658),(1478,1085496168627699915),(1479,9187564043225576104141),(1481,1058460275534569670),(1482,75264524655621865488376012),(1483,1085485721589465289),(1484,1121529913046425813),(1485,73753441168080973772538068),(1486,1085496167017054313),(1487,113808983597127),(1488,120960977551507),(1489,9187564045425740382433),(1490,1089992620221554834),(1491,1013430876330262673),(1492,1026944420635943057),(1493,4501537039220809932831),(1495,4612167953619255418909),(1496,4612231017211802509372),(1497,8523422699330979070151),(1498,1121528813870399654),(1499,1013424279126278301),(1501,1026942224968147083),(1503,1080977169931051089),(1504,1085481323207401670),(1505,7933036814230610911367),(1506,8412728721890547925152),(1507,968388282986668167),(1508,4722659249833927507985),(1509,36876480744838482845556778),(1510,806213056735731741),(1512,63228026216470),(1513,129207784546474),(1514,355820107844632593),(1515,113259361722383),(1517,15033565217),(1518,113260167282715),(1519,131951865233435),(1520,436884901942657053),(1522,1080943079768653856),(1523,123159665287320),(1524,113253993013263),(1526,98967590600762),(1527,98967590600734),(1528,98967590600768),(1529,14631461015),(1531,1040445323644903559),(1532,684613671666475032),(1533,1094503917571063974),(1534,1035945567341568064),(1535,1094503917638443174),(1536,995415378779332754),(1537,126457662529583),(1538,8892375604000980631728),(1539,73450730012249808406995078),(1540,4722659249833927499793),(1542,562985691509030944),(1543,1085496716369961130),(1544,990912328102027403),(1545,1058466873409249419),(1546,4722875446807511826479),(1547,932325396946477086),(1548,1013431425616011294),(1549,4464621031976145002543),(1550,1085466478122246174),(1551,134705611301043),(1552,67626475323424),(1553,1085496168560730313),(1554,1121528814205984944),(1555,4722911481653858361423),(1556,111610900471954),(1557,61357486846451205206925359),(1559,1117026313418735794),(1560,119853277749278),(1561,4612235521359776063517),(1562,8929282597998270988423),(1563,65894353330339971014918343),(1564,4501523517975896342554),(1565,4722929486155488034848),(1566,128658296397888),(1568,10470252679),(1569,4612231017210325721117),(1570,8670996655768945770638),(1571,927820696397815889),(1574,16175112368),(1575,531481386717691983),(1576,1035941172315086919),(1577,576522881220599840),(1578,515045623493308057539496787994),(1579,9150666051479267508390),(1580,128658296504431),(1582,129758144512172),(1583,995364245246730300),(1584,1121523863249158325),(1585,8265069165717538734161),(1588,1116991675178483832),(1589,8671005660219421343883),(1590,1085495067505139857),(1591,1085496168627699853),(1592,4929219814729612028620997706170518),(1593,124806650757288),(1594,1026919682631073959),(1596,1121528812259319953),(1597,1099011914909573335),(1598,4612194984015327404061),(1599,1067478468093370536),(1600,1121520012408012934),(1602,1035941169831927838),(1603,4612231017210392879163),(1604,515020537507769800033206272025),(1605,133606165790750),(1606,127001244287006),(1607,1121529363692978356),(1609,136904432885932),(1610,1094495120404078731),(1611,1053941280395296891),(1612,1026919682631098536),(1613,128658296397871),(1614,981870484633411611),(1615,4058499894839288782865),(1617,486447588594638895),(1618,8265123242997524987979),(1619,481918149437243418),(1620,35667112144807742734065689),(1622,15704481907),(1624,85768014356507),(1625,7600743148397011410975),(1626,117657945194519),(1627,1035926881885814886),(1628,3947868970543292342289),(1629,1085495067438088337),(1630,8966144560948835467414),(1631,4058639521273291726862),(1632,8265069139324829949967),(1634,4543799557155107736773363735101585),(1636,4612194984015730008111),(1637,4722659247634904244241),(1640,122408351372412926619615298),(1641,123315045737123898500644930),(1642,4058558442184804507662),(1643,1040445877024596103),(1644,8892357563211104788625),(1645,1058466873409659027),(1646,109409125228631),(1647,131955220668463),(1648,1058466322915647623),(1649,37783396511001936975593504),(1651,981863890114289680),(1652,797205857883873312),(1653,8892389113150192607367),(1654,1121530463808970936),(1655,562985691509096480),(1657,1080949679992610877),(1658,8855419025868774957083),(1659,1085496716705767594),(1660,1085496717511073962),(1662,4612231017210392879133),(1664,8966135553199758000274),(1665,1121528813669064913),(1666,8486515704233438339277),(1667,9187564041576979857568),(1668,8117526762517664342156),(1669,62679277158430),(1670,4612194960923368480800),(1671,1121528814205984849),(1672,833234654902837280),(1673,1103514415427616941),(1675,1022376496222134319),(1676,37783101309053013278023727),(1677,1067478470845169864),(1679,1103507265045233832),(1680,1121521666641600657),(1681,1121521666642124957),(1682,9187505493131415257245),(1683,14631002247),(1684,4058639506428005761055),(1686,1085491220019675281),(1687,1085495068646301872),(1688,8854941594276937990176),(1689,1080925487582543904),(1690,16107135088),(1691,66498483964537087903039633),(1692,71032804635591001771688075),(1693,1058471271926030543),(1695,5030644243357742492509119091753094),(1696,66196547657538609962229900),(1697,55617266144289887205113992),(1698,3947895998188370518033),(1699,8080601732130087682126),(1700,136355146301483),(1701,1085494517749383337),(1702,1117025762320244814),(1703,515043810768819082324989821067),(1704,508942496047685664),(1705,702640713217089569),(1706,1080992568060108912),(1707,131956026073200),(1709,133056343752823),(1710,136354877857822),(1711,75264524660127115456929945),(1712,1053962166686457949),(1713,66497893758800371213615252),(1714,1121529913448792245),(1716,8634112134683976319087),(1717,8255332416),(1718,1049464069583937707),(1719,1040445323107950673),(1720,601707776203323071159241900200),(1722,36876185371726380062203933),(1723,136355146326136),(1724,15704481822),(1726,73450656238788712510881960),(1727,9150639022729979691055),(1728,15704498299),(1729,1917051),(1731,1080992560945946667),(1733,113253590360079),(1735,1053968764628787306),(1736,131949650665584),(1739,98967590600827),(1740,16241352763),(1741,1982587),(1742,128658296397882),(1743,1035947775424913498),(1744,83569393541151),(1745,10201341985),(1746,119856968982552),(1747,981883686357368922),(1748,1094503917571096749),(1749,927827291655610446),(1750,1080949679992873053),(1751,126458199507063),(1752,1117024663345487984),(1753,1058470171944542346),(1754,4353895519991131004953),(1755,73451099037210425460940954),(1757,136355751149778),(1758,4612194984015662800913),(1760,9150688571675958173876),(1761,8523418197380820164758),(1762,119855089180699),(1763,1085481873164558512),(1764,596757829619378413292138127536),(1765,136354877857850),(1766,1117015866649149592),(1767,124808999395466),(1769,990912328638873675),(1770,1116971880411979792),(1772,1116991124348534815),(1773,1080949682677350433),(1775,9150666051479267893455),(1776,128651182333995),(1778,1117024656970113136),(1779,1080990362393010288),(1780,1089997567486255182),(1781,37783396511001936975585312),(1782,4501550551669362401359),(1784,74961481197161656525832312),(1786,1035945572509343772),(1789,4612231017210728382493),(1790,1035941172247978055),(1791,128653062004760),(1793,119856432111632),(1794,74961702814824861019668632),(1795,85770228736025),(1796,8855473062466562695215),(1797,8892357587952867737753),(1798,136347697217651),(1800,8966176091094701007063),(1801,1094495670428688586),(1803,3947959048583220944927),(1805,128657893843040),(1806,119857236893723),(1807,282282671486287056044932063263),(1808,4464621008332886638617),(1809,53332421328928),(1810,4612208489316584267835),(1811,83569393745953),(1813,1085493967993495686),(1814,4501298320399321505818),(1816,1035945575864393792),(1817,8892357580805170086086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183416783a507dd 0xb3e03a86390c76 0xa7a1a2c19f03ed 0xbbc0e087cb13d6) (w 0x7dc06985d70a4e 0x68c0cf86af0aa2 0x195c0b9817504c2 0x1a416786330ca2)) (q (w 0x17bc390878f0fda 0x33462987a50b3e 0x12441b9837712ca 0x8e401587db0dea) (w 0x1d1415182ab055a 0x5ce2f1877b0c26 0x116429381c1053d 0x18c432a855119a2))) (q (q (w 0x185c25681750c22 0x7e40cf81d50c32 0xaac11c817303f6 0x25941bb8373055a) (w 0x1c843c787ed0922 0xac3ed85ef0bc6 0xa8c2cf86130ef6 0x92c40584e70e8a)) (q (w 0x178c3dc89131ab6 0x5ce309802b0fb6 0xac3ed85e309cd 0x178c248424b8c26) (w 0x1a41fc835e853f 0x1bd43a280790f4a 0x2cf2125c24b02e6 0x204a11ec0e5047a)))) (q (q (q (w 0x114c40942a399a2 0xac3ed85e312ca 0x335415542cf8c26 0x9741308b3d02ea) (w 0xdd411e82a885df 0x178c39087ed05de 0x1abc3a2877b0bde 0x334125817301b6)) (q (w 0x1d1c3e5423d8c26 0x1e9440583cd0497 0x8f431d836906ee 0x12444b2832d059e) (w 0x1f6c2f1878f0fda 0x184c0b9836b0056 0x25941bc82a282e7 0xac3ed878f0922))) (q (q (w 0x7ec0cf823902ea 0x20bc0ea87211996 0x1dec60485ef040e 0x1a2c03587ed0bc6) (w 0x1bd4309874502e6 0xa042748cba82e7 0x2dd401c423d8c3e 0x32ec2af80a3066e)) (q (w 0x1ff45e3835d03b6 0x5cc3f7823d1ab6 0x81c345838d03fe 0x28c201cc77b0e8a) (w 0xa7c3ed41db877a 0x2242af423d8056 0x2260ff8a1b1ab6 0x334c308829b0475))))) (q (q (q (q (w 0x1e3c3f6851b1026 0x1f6c2f485e30e42 0x80c2af877b0056 0x25943bd87450402) (w 0x7fc01587db0bc6 0x8f43d2836906c6 0x1d8211dc02b0fb6 0xa6e3bd8813181a)) (q (w 0x178c4b2423b8476 0x92a14fc02b0fb6 0x1f6c50d828103b6 0x5ce32481730056) (w 0x1f40b980890ff9 0x81c01c868b00f6 0x8ec14f829b03fe 0x1d143bd823d06c6))) (q (q (w 0x13b413780328073 0x7ac50d4033832a 0x68c2564089952a 0x1d84148881282e7) (w 0x620f5c77b0347 0x7ac5864019868a 0xe4405877b0bc6 0x1f6c3bd860f0e8a)) (q (w 0x14f43d9402b8056 0x7ae307877a8073 0x1eca04ac095024d 0x14ec3d9423b8a92) (w 0x1dec09e86f4847b 0x4cc37a424b8d16 0x1f6c3f78ba90da2 0x7ae125877b03d6)))) (q (q (q (w 0x18c08f80ef0149 0x1abc09c86f48497 0x10e20f5c77b03d6 0x1e465f426f8f5e) (w 0xa7e29e8a128537 0xa8e17d82f513e5 0x1df2167c1370d35 0x8dc45242ef8106)) (q (w 0xe24044432d8ef2 0xdae1b18a14868b 0xdd60f381ed0149 0xde620d8a690d65) (w 0x13a45d184a116e5 0xfe61638a2c874b 0xde447f445992e2 0xec2f1845914ba))) (q (q (w 0x247c040840714d6 0xf6c301841b00ce 0x1dc47f43798a56 0xec2b28801153e) (w 0xde408c840714d6 0xf6c48f80810c06 0xec2b28081074a 0xf6c3018407123e)) (q (w 0x2a7c47f407786f2 0x202424f8ac8874b 0x200401d85e50bc6 0x1dc19b8a9518a2) (w 0x247c04089d9071e 0xf6c301840714d6 0x2d6c1d2449f86f2 0xcdc54a8801093e)))))) (q (q (q (q (q (w 0x15941bc811900ee 0xe3c2038a6b0076 0x247c040860313b2 0x29a4295407787b6) (w 0x19c2038a6b0076 0xf6c48f86030836 0xde618784588233 0x17f454a8e311459)) (q (w 0x23fc1c7837900ee 0x29ac20d80670232 0x20430189d9080e 0x12042f183db123e) (w 0x26dc01d8565080e 0x276420b811911fe 0xf6c48f80810c06 0xd8c1a640678a56))) (q (q (w 0x1f5c65c86e880ef 0x2a5455b40818d02 0x4661c2896f058a 0x7e21a6cca3007d) (w 0x33c1f843799a92 0xe96036834e871f 0x10ca1edc4e91559 0x19c3d94459820a)) (q (w 0x127e425876c8903 0x27a2256c5a50f65 0x1ea2276c5110666 0x4cc36045278bf2) (w 0x11a62348d368a57 0x16562c98b1f1c15 0xc601880d71115 0x31822ebc0c3023d)))) (q (q (q (w 0x60c10e4247848e 0x16f43d945e582fe 0xd7c1878bb28c07 0x1eca307c85706ba) (w 0x5542ca46138a72 0x18862a187b28b2b 0x13fe2ef84ff0861 0x1bda318c5470f65)) (q (w 0xcd41ac4633919a 0xa1428d8a468c73 0x1eca324c297128e 0x17ec52b46538bee) (w 0x195e03384908cab 0x177a357c5450f65 0x21f2368c2910b86 0xaac154820d0422))) (q (q (w 0x8464378802841b 0x1c8621c8c290879 0x192a3a3c1331305 0x203a3c7c0dd01be) (w 0x24ac3b647b995f2 0x1b3409987768fb7 0xe2c20c8bc48fdb 0x1b1433386ba8fdf)) (q (w 0x10644db48118d6a 0x2c2c4054823910e 0x1de436787c9101a 0x120437e853d101e) (w 0x171c1408a5b098e 0x1fbc55b8b3f1726 0x2a4420c8ba91046 0xd0420d84090716))))) (q (q (q (q (w 0x21f601f88871442 0x201c3668b0b1009 0x18843e387771012 0x222e43180670502) (w 0x22963be81330da5 0xde2466c59f0901 0x1204095841b0b3e 0xde6431803f0812)) (q (w 0x131c11589c90b01 0x202437886630026 0x249c10b85330f8e 0x24742a18c9b06b2) (w 0x7344458379169e 0x1fbc0ff838b10fa 0x106c2048ba91046 0x1a44438a210682))) (q (q (w 0xd7401f807b00fa 0x1d7a0e6c7ef0716 0x1dba115c7c9020a 0xcbc29243799b42) (w 0x17e62fc86128fdf 0xfa309c5a10055 0x14a408c423b8476 0x7ac0d182aa8233)) (q (w 0x19c01c41a380ce 0x68c10487448073 0x1d1603386208347 0x7ac0158a391025) (w 0x21f601f87610dea 0x129c26383a31975 0x1d840f58db313e6 0x20121d1c3cd071a)))) (q (q (q (w 0x21f43e583a30e8a 0x68c405802b007e 0xe8e3a2803e8347 0x7ac01f8b471025) (w 0x68e3b081a30d16 0x1e94033802b0475 0xb4c5e041a38346 0x68e0d1877a8477)) (q (w 0xaaa345c5eb03f1 0x178403c868b04fe 0x68c6cc87608d17 0x1d864c385108347) (w 0x34e23d2c2090d15 0xccc57a47cb8636 0x204e1048552900b 0x20fa43ec2091829))) (q (q (w 0x10ac1a7488b8572 0xbae06b82ea8857 0x24b247ac98506b9 0x26404a48ff86c6) (w 0x75411c8624812b 0x7ec15582ad033e 0x2662f585e103f2 0x29e20eac9c71231)) (q (w 0x1f52312c607027a 0xde2489c7b30c26 0x368c35286e90272 0x246610489ac86f3) (w 0x1eca015c5a30055 0xac3d9491f8b8e 0x2dac5ba80e0924b 0x1de467982aa924f))))))) (q (q (q (q (q (q (w 0x203c104877e9257 0x261661886e89297 0x261e3d18b0d0ed1 0x1f6215bc2b70fa5) (w 0x235a4d6cbbf18c6 0x26c5ed49c999be 0x302434249eb825a 0x27d603387750dde)) (q (w 0xb0e48b82730585 0x284e6c181d70f65 0x2002516ca490fad 0x1d4a523c75b0b86) (w 0x29363af8765149a 0x1d5252bc5cf0f7d 0x3f43aa4a5b8102 0x344c4a240fd8896))) (q (q (w 0x2a0437984e919da 0xaac0ff802b034e 0x1864540871c94bf 0x160c2c58ced0cba) (w 0x177c0ee83d50962 0x45c08a8901162a 0x168c2f48a5f01f6 0x68412d84510b3e)) (q (w 0x12c6497829d0556 0x80452fc3d516b9 0xfc08a8901162a 0x1bdc3f8872501f6) (w 0x167c2d185e90962 0xa7415581a108a2 0x77452f44b1925e 0x4544808b150bbe)))) (q (q (q (w 0x1bbc3f080fb022e 0xaac0d084b10e2e 0x168c2f4829d125e 0x12c6228859f0b4a) (w 0x2cfc18280bf0e95 0x33c01680e6817f 0x33b412d82730d36 0x2fc3bb851d0ef2)) (q (w 0x162c5c0865d0c32 0xf5411f851b0b06 0x177c2ee81dd0662 0x11440338117022a) (w 0x1dc43b387030efa 0xa5c3a5402d81f6 0x12c436f8775005a 0x168c01585e900ce))) (q (q (w 0x492016c59f0b4a 0xf741dc83d905ca 0x2fe2518a0b0c9e 0xc1436f83a108b1) (w 0x39c2e8858081cf 0x17a40dc874b020a 0xfac6b88da90dbe 0x128c5598a7f0ee6)) (q (w 0x1dd4213859f0efa 0xfa073c02b0b4a 0x20f43b482c70536 0x163c16284ef0e76) (w 0x2f4c0f881ef017e 0x36a418280e70a26 0x128c53f8ab31ae2 0x109c01583eb0bde))))) (q (q (q (q (w 0x1b7c3b9859f0efa 0x19da05fc5a50eea 0x1df40ce806b1a42 0x168c2d287730b3e) (w 0x19c570876f0e5e 0x1b7c05f874b0eee 0x22205fc02d0d7a 0x5ca073c1851a06)) (q (w 0x24642a8811585e2 0x64400081c50a3a 0x185430b86230c4e 0x7e40fd8299033e) (w 0x6104885d161a 0x6542648d6518e5 0x2fcc12c41919926 0x7761148a75038b))) (q (q (w 0x4720e2c5790389 0x3ac07481271776 0x1d6438080e100ba 0x1fc522812481d3) (w 0x10846908b1f021e 0x3c06980ad016a 0x27b417a82c501d2 0x15fc2c784d3004a)) (q (w 0x3a449340ad8eb2 0x8b4269802513da 0x962788759015a 0x9412c85750b75) (w 0xa846be84f1038a 0x644649875903ba 0x19d46908754804b 0x2b41448c0913fe)))) (q (q (q (w 0x2fcc2bf85830b66 0x9643ac86dd084e 0x1d6c01583eb007e 0x2b62cf87630b4a) (w 0x17bc26b85f3007d 0x1d8c676875f0b76 0x14742d2875b0b3e 0x2b42ba8ced0ebe)) (q (w 0x128c3ae859f0ec6 0x2b62d2875b0056 0x1d5469088390ce9 0x232a074c75f15c2) (w 0x39c1b187550892 0x2b412d80e90112 0x943ac80bf00ce 0xb435d859f0ec6))) (q (q (w 0xac21385a50eb6 0xd8c48c40ad87d6 0x17bc000806906be 0x1d5c2cf86ff0b4a) (w 0x2a0c3a740e9807e 0x128c3ae849d01d2 0x3a62d2875b0056 0x39c1b188470ea9)) (q (w 0x132c074875f0112 0x19c01281d1015a 0x2fc213802b07d6 0xb435d85a50eb6) (w 0x962cf87630dba 0x2b6136859119d9 0x22407384e70ea9 0x3a652580ad17da)))))) (q (q (q (q (q (w 0x348433a806b0001 0x1b742f78ae10eaa 0x1d7c3ac87570dfe 0xac2cf876301d2) (w 0x62d2875b007e 0x453f81d117d9 0x1d8c55985a50eb6 0x1aec012802b0b3e)) (q (w 0x605f802d00ce 0x14041f782c90615 0x113c2c5863f0bb6 0xeac4448433089a) (w 0x18a43228661000a 0x2c940d081d30c22 0x178c0678883181a 0x4142cf85a30bd2))) (q (q (w 0x106c35440258522 0x21942f48285004a 0x1f843c4871707d6 0x178c57087d5020a) (w 0xa0c2d287750522 0x1dd414881050bd2 0x962d286ef0b4a 0x21ca05fc0bb02d9)) (q (w 0x9440040cf8012 0xd7a012c5a51b3e 0x1e8a074c3610666 0xa5c3e740eb8a4e) (w 0x327414184311022 0x22242b489fe823b 0x64622481050506 0xb6c1df80dd07f9)))) (q (q (q (w 0x74665986e2838b 0x5720eec5e91b69 0x576050809f005e 0x1dda0f7c4b718fd) (w 0x12920f8c74b0b9a 0x8fe40c83bb1b86 0x361a14cc08b11b9 0xb260fe81fb0412)) (q (w 0x1af436f81310ced 0xafc37e4147828e 0xeae06b87ba8617 0x15c21eac3ff0909) (w 0x15241a843d98016 0xce10c803286a3 0xa6a218c15708d1 0x1804041429b8a92))) (q (q (w 0x11362cd895e8107 0x1162227c8e70be1 0x5640e644698b9e 0x75662681d4839b) (w 0x273a242c4f90a65 0x17ec2ee44b189f2 0xe461c4839089cf 0xbba289c2b91525)) (q (w 0x167c13342ef80ce 0x70e0b281c284cf 0xa62293c5a50d5d 0x4ec21442998012) (w 0x14ce3038a808853 0x24aa125c1530495 0x17240c8456980ce 0x15c66388a308323))))) (q (q (q (q (w 0xaaa075c0eb130d 0x16a4041458b80ce 0x11362de844c8107 0x28f22d4c2bd1115) (w 0xb0428945f18bfe 0x144e0c185968583 0x1b422cbc5f7152d 0xb6c2b845f38bfa)) (q (w 0x17ee03389688ae3 0x162a2fec6051281 0x17343a6460183fe 0x215c5e346058f16) (w 0x20a43a1835c8c0f 0x7041448ca68c2b 0x15ae2b587f28c2f 0x18663ef85c30ea9))) (q (q (w 0xe961a48ca50749 0x116c21f88970d75 0x21ba311c4270886 0x1694372462783fe) (w 0x22543eb46458dde 0x19764eb88090d0e 0x1d543b288e30ea5 0x12443aa465d8cba)) (q (w 0x1ba41d286808cc3 0x1d6a1d2c7d70f32 0x10da357c5a5004a 0x249a21bc049009a) (w 0x389c3aa46d1801e 0x157c6b685588dfb 0x13b65e9852909da 0x4440868043024d)))) (q (q (q (w 0x1eee6b181208e87 0x20243e78e1f0ec9 0x1d8a408c7a90df2 0x1be2414c69904ca) (w 0x1de241cc6dd1152 0x203c3e4875f0c8e 0x124088486f8fb2 0x2024183846890e7)) (q (w 0x1ea437c87cf0eca 0x15de2bb87ce9107 0x16c2444c2650d49 0x1df2445c12d0246) (w 0x20943d9446b88d6 0x1efc5168798912b 0x16661f085989153 0x1f7a465c86f0de5))) (q (q (w 0x1b643a94901981a 0x1bcc10a866e9233 0x1d2a41cc8390dbe 0x19c44a492b9096) (w 0x33043744941959a 0x25a622487a892bf 0x261e37980790f45 0x1d9206ac0d50181)) (q (w 0x23be47786bb053a 0x10602088730249 0x1aca3a1c7430241 0x25a43cb49cf9912) (w 0x27fe103867e92d3 0x282e21f8ba50881 0xc6c08788a11319 0x1b643bf498d93e6)))))))) (q (q (q (q (q (q (q (w 0x1db43b78379145b 0x14440f78518947b 0x38e18e80e28a33 0x12c2522c38915a9) (w 0x11243bf4a5f880a 0x1de429c877494d7 0x203c29c880094f3 0x1d2c2e4877a9503)) (q (w 0xaf415c89d89507 0x2a4e2e1877e951b 0x24f20a7c14f0dfa 0xa8c449493d8bc2) (w 0x31b46cb4a979b06 0x13cc15d88ad0732 0x19d44f7874e8733 0x24f62f0893d0b86))) (q (q (w 0x2a5c49e8b75029d 0xe6430c82bd0572 0x24a0a7c443151a 0x904095857f1bfa) (w 0x16ec558840b0546 0x224c6c1814f0b22 0x24e6cd85e909e6 0x271c1ef854f08e5)) (q (w 0x53e0c389b716c2 0x365c0c28b831475 0x53c2dd81d50356 0x1cca0a7c8931b06) (w 0x12e4120c3df138e 0x37f41f6414f829e 0x4ac2a7c5e90733 0x325402789df0742)))) (q (q (q (w 0x28ec67c81c915aa 0x7545c189c7058a 0x53c25a84e907be 0x24c6cd88931b06) (w 0x1f0c2e787588127 0x1cce104803e829f 0x122e4b288a70915 0x1f0e35985c30d31)) (q (w 0x229e3fa85c30ead 0x24f63bc836d0ed1 0x1d3a4f7c3211671 0x1074245497592ea) (w 0x24c22186190bc2 0xaf44ec82a312ea 0x122e6c188930572 0x2734207814512c9))) (q (q (w 0x12cc2518b61138e 0x366c2f0831b161e 0x360c44980930886 0x2f820a2c6190916) (w 0x1b5430c877f1296 0x1fdc5b0803f0b86 0x24c24588930b86 0x186423e8d348bc3)) (q (w 0x52c3a5447d92ea 0x1d645b086bb08fa 0x110c30c81450bc2 0x24e24588930126) (w 0x24a0a2c3df08e5 0x170c3fb8893136e 0x124c049414b8916 0x24e449814b0eb2))))) (q (q (q (q (w 0x365a0a5c36d0ebd 0x11f60c38181030a 0x122e3bf85c30e95 0x42a2f0c6190282) (w 0xd8c1a3806500be 0x14b430c85e11842 0xc54049843f1742 0x106c47688931b06)) (q (w 0x25d202fc47d16ea 0x14a42364065989e 0x291c55b806488db 0x17a400481c914a2) (w 0x224c6c183150256 0x2944191839880cb 0x1940bb804f0092 0x2e840958d9b0bd2))) (q (q (w 0xc5421c83a1087e 0x19644980931b06 0xcf45b785151b05 0x17c6cb843f00ca) (w 0x2dd418a840f0126 0x17e4498d8308fa 0xe842a7896f12fd 0x5fc23e80930872)) (q (w 0xcf46cd8b3f0b22 0x360c449831504ea 0x17a46278a4680cb 0xc5421c81778742) (w 0x25d444980931b06 0x14b62518ab28733 0x4ac02f8d9b0732 0x360c23e8b75081e)))) (q (q (q (w 0x2a242b1817a8733 0x17c0328ba10732 0x10545ba812b062a 0x224c049840f083a) (w 0x294202fc47d1b06 0xdf44f0832312da 0xa8c52082c50842 0x36a468240658636)) (q (w 0x29040328421058a 0x1842032c31b0546 0x5dc4dc417b8466 0xfac032897513b2) (w 0x224c6c1847d00be 0x128c5b841779b36 0x27644d9831502ee 0x11f46c188931b36))) (q (q (w 0x291c0ee88ec82ef 0x5dc2108b5903bb 0xfac03289750f86 0x224c6c1847d00be) (w 0x27040ee41779b36 0xfac032897502ee 0x1f0c6cd8d8308fa 0x1a3a02fc89300be)) (q (w 0x2daa032c6750b86 0x17c0958e13062a 0x360c44980931b36 0x146c47b405f88fa) (w 0x19401f85fd0416 0x215c03486191a6a 0x27cc1b0898d1c66 0x360c23e88930bd6)))))) (q (q (q (q (q (w 0x12441b48cd28127 0x140e1417792ca 0x99437b40058c52 0x268c5cb41c38d26) (w 0x1ad20eec2d112de 0x26dc24d439998fa 0x166c3d9454f8832 0x2bfc4e945639546)) (q (w 0x252e2a384808bc3 0xfc33781c112a5 0x254e36f8069182e 0xefc0e284a50b01) (w 0x150c4a9496d845a 0x19c5e44953807e 0x18ca4d1c03f12ff 0x101c6ae403b8076))) (q (q (w 0x254c36e41a7834e 0x69c319c6f112da 0xb6c4e3835e834f 0x69c37684071aba) (w 0x254e61986de834f 0x1bb40d389bb02c1 0x2c7c1cc86f8834f 0x105c36f84430dda)) (q (w 0x69c32288b91916 0x13a412041a78de6 0x106c09785328733 0x2c7c35a86df053a) (w 0x1bb41cc86f30df2 0x1ad467e86de853b 0x1b724d9c6f70df2 0x1ad4373803f175e)))) (q (q (q (w 0x26cc37a8c8b0df2 0x1bb44db8b1f053a 0x106c097429d8886 0x28ee14f803e9367) (w 0x2c7c22189530d69 0x1bb44a786f91832 0x273437149538dea 0x271c5c186e5153e)) (q (w 0x1bb44db86e7080e 0x254c37a829d0dde 0x254e58486de8deb 0x135c4748c850985) (w 0x2e6c1858ab90a22 0x26dc15f8341066a 0x191437286f50dde 0x276414e86ed080e))) (q (q (w 0x160c4a944c38dda 0x1be460c84430986 0x1bb401d8b1f0d6a 0x1eca261c6f50aca) (w 0x159401d8c1911d2 0xa742618d5d0dea 0x2a4468d84b092a7 0xa7437689530712)) (q (w 0x251c36e49538986 0x2c7c35a86f90886 0x146c37a85650076 0x1bb414e84c30962) (w 0x1bba01dc953092e 0x1bcc60c829d0bf2 0x1bd401d81a70df2 0x1d7c29b875c8077))))) (q (q (q (q (w 0x3ec65886ba834f 0x1da207dcc9d0ea6 0x1e8214ec6c1051e 0xa3c29944978382) (w 0x130e02f87b28963 0x8bc05d80b1023d 0x1bcc09986ce8163 0x1bd61b889e68bf3)) (q (w 0x1da24a9c30b13a5 0x26ac0b041d183a2 0x291e0058c0693cf 0x3c621980f107d9) (w 0x19d433b82910d1d 0x1a442a8bd6951b 0x7045458686952f 0x7e433986750372))) (q (q (w 0xcf450d46738ce6 0xafc08c4a8b984a 0x82c419876e8233 0x82e4b987d90d8e) (w 0x12441bd8655101d 0x2a7423786ce953b 0x25cc04381490416 0x52625189fa810f)) (q (w 0x13b2105c5e31811 0x138437e44ed94b2 0xb12270c067055a 0x38ca2f1ca410546) (w 0xb6c41f84030622 0x10342078a848dfb 0x1da43b986fd107e 0x1dcc0d885148dfb)))) (q (q (q (w 0x7242948ac28363 0x29140b680dd0766 0x1dcc1c48a770362 0x25ce2a488808363) (w 0x1eca522cbfd06a5 0x151c44a4a859526 0x1dac2d28067007e 0x7c0108bfb0eea)) (q (w 0x24ae033892a912b 0x2fec44a84071281 0xfa54ec01f0042 0x2ac63ba8a9f8a8e) (w 0x2b9a55bcacd0f65 0x1d2c412810514d6 0x2cbc1d0876d0dbe 0x2ac454e876f112a))) (q (q (w 0x225600f802117f6 0x2912535c3bb165d 0x16946274a9d860a 0x2a160338a849587) (w 0x1dac3ba874b0b4a 0x2fec44a8a6b1562 0x226a44ac01f0042 0x2912558c049020e)) (q (w 0x26643b48a4f00d2 0x22545588441060a 0x151c26182ee948b 0x304c230876f007e) (w 0x19c52283c11136 0x169425d83eb112a 0x1d2c4a3877e85df 0x1af403385150a36))))))) (q (q (q (q (q (q (w 0x10fc221804b05de 0x293c54e44c3809a 0xf044cc84410ed2 0x225403484c31136) (w 0x1d2a261c4bb07d6 0x169425d8a4f150a 0x19c324877e928f 0xc6c42884430916)) (q (w 0x226c1e0874b128e 0x1af426180f70092 0x226a177c89505de 0x1dd4251897b044e) (w 0x32f2177c89505de 0x206444d80b70292 0x22543b984a312f6 0x226a05bc2ef0ed6))) (q (q (w 0x26ac4cc804d07b2 0xbbc3b583bb112a 0xa5c27344c3816e 0x26e4221876f0efe) (w 0x272c2c185e310a2 0x2ec05a874b0afe 0x124558889b0d7a 0xeec44a87730986)) (q (w 0x122c05b82ef0ed6 0xbbe06e889a816f 0x101c51e448b912a 0xfc2a38481159a) (w 0x130e05b88250eea 0x2b3437e8a790f65 0xd2403384c3081e 0x226c1df848b1396)))) (q (q (q (w 0x122e05b8825112a 0x101c3be81b10659 0x6c601f851b0eea 0xfc2a385fd0ef1) (w 0x2daa196c6770eea 0x1dfc2e08ab70ee6 0x6c43b7832d19ee 0x20d402685150a36)) (q (w 0x1db444a806700fe 0x1dd401f8547016e 0x6c403d848a8363 0xcb631887748363) (w 0x122e0338a830f65 0x1bca249c7e30925 0x130e3bc8689027a 0x1dcc33b8595059d))) (q (q (w 0x19ac3418594859f 0xb3e1678139027a 0x17f65ac89c10589 0x1d2c01f881b1971) (w 0x6645fd87770cee 0x2b1c274877905be 0x167c3be85a50eea 0x1d2c615803e8c93)) (q (w 0x66426a849d06c2 0x192437ec07d05be 0xb7c5fd87770dbe 0x23142d287750332) (w 0x226c3b585ef0bd2 0x206e0f887b28c93 0x18863bb81f10c41 0x1db24a3cb6110a1))))) (q (q (q (q (w 0xc4418787770bf6 0x215c4ab8a89058a 0xfc36f807d0ee6 0xfc03386208bf7) (w 0xed44a38c409397 0x2a424a3c2bb188a 0x2fc251ec38b02ae 0x47c3a1826b03da)) (q (w 0x54c06480f50062 0x7b669380d7005e 0x368c5718b9f1089 0x1d0e36f80670d36) (w 0x1dbc3a183df03d9 0xcb20f6c07d147a 0x1dd2196c06717ee 0x212c1c58547125a))) (q (q (w 0xcb43a1c7430ede 0x272c4a3876d104a 0x1dac3b980670bf6 0x17ee01f874b00fa) (w 0xcb403e80670e85 0x17143ba432d8eda 0xc142a186fd0382 0xcb46228a0b0eee)) (q (w 0x1f43b587731882 0x2a0c3bd803f0e96 0xf5c21c432d8bf6 0x7043ba85c5060a) (w 0x2d843bb85430dfa 0x1dcc15d81ed186a 0xfc3a5807d0ed6 0xcb42fd8a830ef6)))) (q (q (q (w 0x1ddc0e085c483db 0xb143ba83050622 0x215c4ab892d1512 0xfc2fd877b03da) (w 0x226c3b9807d0e96 0x151c24541ed8c92 0x19c40d432d807e 0x19c18d849e8917)) (q (w 0xfc2a3848b0e96 0x185411b88f6893f 0x212c3b6894712de 0x122c44a849f1512) (w 0x1dcc0338547065a 0x19dc01f806b0e96 0x2f6c32b432d8dbe 0x14f43bc83890ede))) (q (q (w 0xfc54483630902 0x66426a84a31506 0x7b4196877505be 0x11a224fc89b0c92) (w 0xc1418d876d0752 0x1dac251877b093e 0x66426a86df0e96 0x7b4196877505be)) (q (w 0xfc310889b0c92 0x1bca196c64900ce 0x1bda24fc68900d6 0x165a2fdc6b10272) (w 0xcd454445978892 0x19cc2378a5a8c43 0x2f6c4cd891d1196 0x131c5fb8ced152e)))))) (q (q (q (q (q (w 0xcb42dd864f094a 0x245c004803f0016 0xc4418782bf04e6 0x19ce48087548c93) (w 0x326c09580250f65 0x1d0e71187528dfb 0x5723b5c6730dfa 0x7fc4ce807d0496)) (q (w 0xbc1ba82a082bb 0x1dac09688751116 0x16cc391855902ba 0xce469386490aea) (w 0x2a241878311066e 0x17c005832d00ce 0x9641148009007e 0x320aec0d704e6))) (q (q (w 0xa2456384f103e6 0xcb4033865d0ed6 0x2f6c01f805f0016 0x20021bac009039e) (w 0x1c8c3308c0d095a 0x24741ba84390af2 0x88c02f812b00ce 0x35c12c8229122e)) (q (w 0x87c1398bdb06c6 0x24005832d1336 0x16ec0be82fc843f 0x145459f8c1f0392) (w 0xcfc19e821f1212 0x5741c0833312de 0x35c48b82590012 0x1d6a0aec2bf04e6)))) (q (q (q (w 0x1daa10fc6fd095a 0xce42af888b03fe 0x13dc1bf8a89066e 0xcb403384a10e46) (w 0x349c15c80090016 0xc445528a8885fb 0x90c0e485bb05fa 0x2aec0bf8183048a)) (q (w 0x17c005815d045e 0x35c12c8009007e 0x9cc48b8b7504e6 0x8be19d862082bb) (w 0x9cc48b815d16ea 0x3a41618b7482bb 0x5760ae8027003e 0x1d6c122cd0d1001))) (q (q (w 0x4ac59185a50587 0xdd602f848085fb 0x1d6c256c4e9158d 0x13de29e85470ebe) (w 0x2b1c26b88ff14cd 0x24005832d0412 0xcb42a682fd007e 0x188601f80090016)) (q (w 0xb141da858f0afd 0xb7c00e825501d2 0x95656384b509de 0x192637988450fb1) (w 0x2440f98289161a 0x105448d8379012e 0x29d4006853113b2 0xcb41b182c5076a))))) (q (q (q (q (w 0x187c49680e90052 0x13c427780670016 0x73c01f8ac7096a 0x2416f819917f6) (w 0x1f7a048c255095a 0x1a3a04bc7551406 0x11bc33a81cf9a1a 0x3dc04b8d3303e7)) (q (w 0x10541ef8379087a 0x163c2bf822313b2 0x25e11b82c5076a 0x96412d8a550c91) (w 0xdf42bc815d06f2 0xc3c544843906c6 0x8dc1968097045e 0x954048807d14d6))) (q (q (w 0x19c0058009007e 0x12d425684ef0e46 0x178a048cac70332 0x2c1c6208b611576) (w 0x2b1c25a84ef05be 0x25e39180910942 0x9640e481830161 0x103c0af8aa5067e)) (q (w 0xebc20382c50366 0x31045b08851012e 0x2c1c4f9807d003a 0x2404884a112f2) (w 0x13bc39182df0332 0x24656384b5095a 0x246e7857112cd 0xd8204bc7230332)))) (q (q (q (w 0xc9c576839f00fa 0x240ae8421057e 0x25c56384ef05be 0x492058c4ad0122) (w 0x8a4065899b132a 0x349c196806704b2 0x8bc2088091012e 0x6cc383815b025a)) (q (w 0x106c0058009095a 0x1cf4544833919ae 0x6645fd80b113b2 0x7456384b505be) (w 0x12d4058873d125a 0xb7c0cc8bfb158e 0x1bcc51c88d08163 0x266c60a875f0f92))) (q (q (w 0x130a0adc4d7007e 0xfc4cd815b182a 0x135c25d80670716 0x24005832d158e) (w 0x25c09580b10056 0x56e1b184ad0122 0xde401f887d0c91 0x19c1b1815b02ba)) (q (w 0x2c1968ac709ae 0x12b404880970012 0x4ac0158a3a82b7 0x2c196805f0162) (w 0x12b404880970012 0x1ab41d4838e8367 0x6cc40587c90de6 0x4ac058802b02ba))))))))) (q (q (q (q (q (q (q (q (w 0x2462568091012e 0x56c0488b9313b1 0x1c8c25a80b10942 0x87a048c2df158e) (w 0x326c095805f00ce 0x2ae424d812d007e 0x2a2404884171706 0x25e2c784b9021e)) (q (w 0x24420b8ab911b1 0x104400583c5012e 0x1cac09c8d10812f 0x1d6435389170dda) (w 0x25c0c38181030a 0x24005832d0836 0xc1453b882c812f 0x1ecc09581a31872))) (q (q (w 0x17c0488d5b00ce 0x17c4a540b1820a 0x6ce6ad837482b7 0x1f1210fc0970122) (w 0x25c04886ef0162 0x2c42a3821e8163 0x56c3ad40b1807e 0xfc0488d5b0162)) (q (w 0x153a04bc407012e 0x96c096812f122e 0x23bc03382a70556 0x2c61c58afd0716) (w 0x245c37689350d05 0x8243f589d882b7 0x3414058821f807e 0x101c19680970122)))) (q (q (q (w 0x2762058c0090016 0x341410f806702b6 0x101c19680970122 0x2a6405880090016) (w 0x18b204bc091012e 0x2a2418d80b193c2 0x744ae415b8122 0xdd45cc802a843f)) (q (w 0x326c252812b02b6 0xfc0488a890636 0x1f3c2a3884a8057 0x28e43e2415b9002) (w 0x956357812a845f 0x1d4a117c22f0ddd 0x1d5436e84f70852 0xa9e04b80670d32))) (q (q (w 0xa9c0ad8631045d 0xfc1bc802b04aa 0xcb4095815d00be 0x244033800b0012) (w 0x474319402b812e 0x47c111844b11be 0x16e469380cb04b2 0x218c25285591566)) (q (w 0x2e4c19b833908ee 0x7c0af8305061e 0x103c20583a113ca 0x29cc5e38a8916d6) (w 0x37c16e89d5110a 0x24400584f90056 0xde4248402b812e 0x19c5b5840f0fa6))))) (q (q (q (q (w 0xac1bf8363012e 0x1f542d286308197 0xfc1bc849100be 0xd8c065812b02ba) (w 0x25c04880670056 0xac42686568057 0x7cc43740cb8122 0x275432b884f0776)) (q (w 0x1694309812b01be 0xdd4065802b012e 0x32e048802b105a 0x8241b189dd0e09) (w 0x259c20582ad0922 0x19c06f82dd110a 0x6cc065807d0056 0x476048802b105a))) (q (q (w 0x20b41ba885d1645 0x6ce12d80910056 0x37c539824f1181 0x1f412d811d0366) (w 0x37c539411d8196 0x188459141b380fa 0xac04881b306ea 0xac416891700fa)) (q (w 0x32e065811d0122 0xfc06587d30365 0x82452d411d812e 0xac04b80cb0fb2) (w 0x29b20d9c11d007e 0x20bc5c983110372 0x47434086e90366 0x1f4c41682dd16d6)))) (q (q (q (w 0x32c3ec82090122 0x47601f802b012e 0x4743d685a506e9 0xfc04b80cb0faa) (w 0x246048802b105a 0x181c33b837b0921 0x1de43b780df110a 0x240488773065a)) (q (w 0xac04b80670016 0xde4207815c8057 0x2f0a015c0970056 0x1f441f8857100a) (w 0x221409682b7005e 0x9ac6a1409181ae 0x3241ef8094812f 0x1840f3809d10ae))) (q (q (w 0xb5420f40958c16 0x64c01880290192 0xadc04b8095001a 0x1f401780910b62) (w 0x35c015812d17b6 0xc613f8bc88053 0x2142048ca6b14e5 0x18646cd83b51216)) (q (w 0xe345ed875112de 0x33ac18d8a8906c6 0x2566c1889300ce 0x2752064c20914cd) (w 0x295c3aa40cb81be 0xa60148378823b 0x24a048c0df0121 0x1f4010898d1252)))))) (q (q (q (q (q (w 0x224c670831b1b36 0xfc41788ec8127 0x19428a82150372 0x34d42f588570c2a) (w 0xcb40498ce10636 0x240058d9b0122 0x251c6c180951126 0x2546cd88930126)) (q (w 0xc6c0a740919b06 0x2466c180910ea2 0xf042bf83e91b81 0x366c1168d8300be) (w 0x24e048816d1126 0x1c042e689890cc5 0x34fa04ac4a902e2 0xf04113857f0946))) (q (q (w 0x2541168d8300be 0x366c44980910126 0x360c5288c6a8127 0x384c21f804f0092) (w 0x23bc1554095863a 0x4f43a0861908c2 0xfc4768065040e 0x110c033807b016e)) (q (w 0x53c4e3835c829f 0x24c18e80951b06 0x144464b414f9b36 0x12cc0c08185096e) (w 0x24c18e814f030e 0x2b5428a40939126 0x2d44cc414f863e 0x5c4484415d8172)))) (q (q (q (w 0x224c0ae831b0122 0xc404c40918126 0x23b409e89a702ca 0x19403480b7040e) (w 0x19c2908c6b007e 0x128c01e84fd0bd6 0x229c18d87510f96 0x228444686188063)) (q (w 0x23b409789b506c6 0xc406d89ab13de 0x24c03380950886 0x244449831b0ea2) (w 0x1b22018cd831b36 0x102409740918266 0x24437640938b62 0x10642d840918ee6))) (q (q (w 0x88c2264095825e 0x3041d080f08133 0x434052859f01de 0xd0c45287db01f6) (w 0x254510841b136e 0x24c095812d045a 0x734069838b0062 0x24409785b1028e)) (q (w 0x26408680c081e3 0x1f6c05283a901de 0x26dc1a183c3114a 0x25451084130836) (w 0xe2c049812b025a 0x16c447281cd01a6 0x7ac0a3812f0122 0x244097888701e2))))) (q (q (q (q (w 0x196204ac1470b62 0x3060f680998266 0xc4c02d8ad500a9 0x28a02dc07b136a) (w 0xe2c03e802f039a 0x284023835c81e3 0x3c4060807b039a 0x16c4096838b012a)) (q (w 0x24c0488147025e 0x26604c889a812b 0x1b04060c5490901 0x14f435c40f18b82) (w 0x1c2c24d410d8f66 0x6ce20389ac8327 0x7ae6268a8b16d5 0x7b663a8c731769))) (q (q (w 0x2e0a0f9c0e90589 0xb6c1ac84871382 0x722127c9c702c2 0x33dc18881e383c6) (w 0x343444d427f86fe 0x7ca153c8990c96 0x34020f9c2db1326 0x25ac65342ab8452)) (q (w 0x26642e342d5900e 0x26dc70542dd9546 0x7340ea43278b26 0x242c21c41d5910e) (w 0x13921a1c34f060a 0xdf45c941af835e 0xe7e1488532871f 0xa82177c0df05dd)))) (q (q (q (w 0x14f439743c396d2 0x107e2a1803e87d3 0x108616d8b930d56 0x1ac4214cbf91121) (w 0x68c5328ac4889b 0xfd435484d9089a 0xc445c988a3058e 0x1ac41ff86a713a6)) (q (w 0x194a226c69f080e 0x1aac29f86b30b7e 0x101c35886a90b3a 0x166c210848088ef) (w 0xc3c43184070d62 0xffc08784771146 0x108635389d30d3e 0xfc3498d450cd5))) (q (q (w 0x1a6c34c86950c0e 0x1a7c35586a7038a 0x12a62fb86b28923 0xc4c21084910345) (w 0x43c4e984771146 0xc4e1ff86a70d3e 0xe4435685390899 0xc4c18888a30d52)) (q (w 0x274c203869f021e 0x1eca189c3ff0d4e 0x17fc2ce85451b4a 0x384418984070d62) (w 0x68a1c8c6a90d4e 0x1aa41c886b10852 0x14a452f4391880e 0xe4435683950843))))))) (q (q (q (q (q (q (w 0xffc35389d3080e 0x23240ef8c5c8723 0x16b2214c5290946 0x1acc226c5850bee) (w 0x1ac421481a30b36 0x157c18584d7080e 0xffc1ca89d30a52 0x68a185c3910d4e)) (q (w 0x14ec20386b11102 0x10a6189830b0d5a 0x10a441583f51675 0xffc20284070d4e) (w 0xc2e359830b0722 0x1eca1c8c5630345 0xc2c35585411bfe 0xa4449844298626))) (q (q (w 0x1a6c34b80f708ef 0x166c0d183bb10fe 0x1aac20386b10852 0x1a9c1858dff0d32) (w 0x1ac425486b3080a 0x17843354405880e 0x7040f48bd50d22 0xc2c35583130d4e)) (q (w 0x10143518699007e 0x7720f4c69b0d66 0x14f401f41dd8576 0x2c42189c4810617) (w 0x68a202c4a314b2 0x11945b5442997f6 0x12a640c81a28923 0x2f2a23ac4750345)))) (q (q (q (w 0x14041a744ad8a7e 0x139625c8d1e869f 0x68a278c38906b9 0x62c0fe44f78b02) (w 0x140638a81a289f3 0x68a288cb550345 0x2ec43bc4531948e 0x229229cc77f0eee)) (q (w 0x24c095859f0836 0x158e2d8812f0dbe 0x16063bc830b0f65 0xc2c3bc81d511f5) (w 0x4bc0a38091150a 0x19c51245938b62 0x158e2b185928b9b 0x22922c9c9b30b61))) (q (q (w 0x102445c812b0b3e 0x164e2d8812f0b26 0x1da22b1c5630e95 0xec443452b8a56) (w 0x16c420c81470122 0x4342fc403b825e 0x160403385c10266 0x23942a787db0b82)) (q (w 0x4b4209803b072e 0x16c409781470122 0xd4a086c0670b26 0x4a40818017143e) (w 0x1fb4216847f060e 0xfa00bc5c10a56 0xd042af81cd01e2 0x1b543ed88871442))))) (q (q (q (q (w 0x4b401d8133064e 0xe6c2c9812f0122 0xee0a385b1021a 0x23ec00b8b550581) (w 0xcac1a0855f039a 0x164c443841b1442 0x4ac3b887030736 0xc9c3ed84510812)) (q (w 0x239435e810d025a 0x16c409781470122 0x268200bc03b0dbe 0x19c27f403b80ce) (w 0x1e5c51c874e8123 0x3c644980c10f52 0x40e033853b0aa9 0x1d7a086c0670479))) (q (q (w 0x4e4335412999de 0x4f4349423d8cde 0x28da0a6c23d029a 0xa440c8423d80ce) (w 0xcae2a4803e8583 0x129c2bf8bcd0ddd 0x24cc3fc8b131552 0xebc400875b057e)) (q (w 0x1ec0048959079a 0xd721a0c03f063a 0x1f8c365834110ae 0xd063cf807b063a) (w 0x180a1cbc8c90345 0xeec0d1441380ce 0x8a611481a28777 0x68a216c5910345)))) (q (q (q (w 0x15ec0d1447f8afa 0x153e2bf81a289ff 0x1282251c4a30345 0x15d40d144a18aca) (w 0x15e62bc81a28aeb 0xab22b9c5730345 0x15941e442ad80ce 0x15ee03389648793)) (q (w 0x16b22bec0670b5d 0xec40d1457f80ce 0xed61da81a28763 0xf1a1dcc3b90345) (w 0x15941e543c78aca 0xf061e081a28797 0x154a1dfc3bf0345 0x19c2ef455380ce))) (q (q (w 0x154603385508b03 0x123a2c8c0670bb5 0x19c2ee448f80ce 0x163e2c781a28b27) (w 0xaa2116c22d0345 0x19c2aa42a980ce 0x16b6033888c8aab 0x23122d7c0671165)) (q (w 0x159446145db8aca 0x177e2b286708bbb 0x129a2fbc9ab0345 0x2b140d144a78aca) (w 0x180e0338ade8bff 0x2112303c0670d6d 0x29d40d1460b80ce 0x187e59d81a28c27)))))) (q (q (q (q (q (w 0x68a310c83d0345 0x19c49c462d9456 0x18ce03388b48c63 0x2a82324cb3f0345) (w 0x159458146538aca 0x193e32781a28cb3 0x68a32ec82b0345 0x19c5924661968a)) (q (w 0x19c64a181a28cd7 0x68a341c86d0345 0x19c41946919432 0x1a5e033884a8d2b) (w 0x68a353c0671829 0x2a9c0d146af985e 0x1ae663d81a28d6f 0x68a364cc950345))) (q (q (w 0x32f40d142ff85fe 0x1bb60338c268dab 0x68a30dc0670c35 0x34040d146fd9566) (w 0x1c1e2b288f08e0b 0x68a385ca510345 0x19c418471591d6 0x1d460338c088e7b)) (q (w 0xa023b5c0671995 0x15946ad42818aca 0x1dee6d481a28ee7 0x37a23d6c5650ff9) (w 0x15946a647b38aca 0x1f8e2b28d9a8fa7 0x68a3f6cdb70345 0x89c0d147378e6e)))) (q (q (q (w 0x1ff62b2898e844f 0x12ba2b8c5710345 0x21a40d144af8aca 0x20664fd81a29017) (w 0x68a0b0c1610345 0x384c0d145178a2e 0x12362b2848c9037 0xd9a289c5650a25)) (q (w 0x19c02b436780ce 0x1d1e033874680af 0x68a412c0671305 0x19c106482b97fe) (w 0x149e0338526841b 0x20c62b280671225 0x20ce2b280671249 0x323a056c0ad0345))) (q (q (w 0x8fc0d1483d8aca 0x171e2b285c6847f 0x68a422c0671425 0x2e2c0d141c5838a) (w 0x21362b28a0a9097 0x1bd2434c9e70345 0x19c0bb46f580ce 0x21b64f781a282ef)) (q (w 0x68a437c96d0345 0x93c0d146478c8e 0x56e033815a849f 0x68a43ec0671875) (w 0x5240d142ab8556 0x17f62fe81a28293 0x1d8205bc0b70345 0x19c409476180ce))))) (q (q (q (q (w 0x21fe6dd81a29027 0x68a16ec56505b9 0x159448f4885928e 0x6c40d1488d80ce) (w 0x224653581a28363 0xe421a1c0670685 0x68a033c56500ce 0x5c0d14391880a)) (q (w 0x68e29681a2802f 0x1dda202c85f0ebd 0x1db436f874b0b96 0x15963da84808a5b) (w 0x16022e5c5830b25 0xd8c247485f8a36 0x1d3c2a0875c912b 0x229e02789f8914b))) (q (q (w 0x1202062c0c50249 0x129437e48b38c56 0x44409148b5815a 0x4542a840af815e) (w 0x168424041158aa6 0x2306221857a8aa7 0x1202461c5a10d2d 0x146c2c848c5923a)) (q (w 0x232e15c8dcc9193 0x196246cccad0901 0x237e21c865987ae 0x2882472c0ef0139) (w 0x2ec2a744318862 0x23c60f382a091d7 0x126a47bc0631441 0x96c15648ff825a)))) (q (q (q (w 0xa443008a8a9217 0x245e23081609227 0x17062e080010901 0x120248dc8790901) (w 0x22cc01f491f9936 0x24966ce84809167 0x85e10b80610149 0x1f6217ac2f51275)) (q (w 0x337c24049298072 0xd8c305492d807e 0x164e22185929263 0x2a5449ac3630cad) (w 0xaf425a8aac9273 0x24ee36c880e857b 0x1d5434086950d8d 0x12cc15e49438ede))) (q (q (w 0x9b46498636857b 0x1df2136c2bd04e2 0x26f43bf42bd8a72 0xa443fb453991de) (w 0x169420387b08c6f 0x86a317ccb70c5e 0x6042ac8c4d0736 0x1ec625b84b5030a)) (q (w 0x12023fbc0310901 0x61c31749478b36 0x18be24081850302 0x18dc4a68bb108fd) (w 0x1d643f3825104a6 0x1ec43f58c5d099e 0x12d425c84b30c5e 0x6043958bf1096e)))))))) (q (q (q (q (q (q (q (w 0x1faa128c187030a 0x12e601f87b10a7a 0x94625c847d04a1 0x156462689a90f39) (w 0x12d40c281810a92 0x2fba23ec03f096e 0x31743f381c1159e 0x7fc10d838d0f3a)) (q (w 0x12d42598559189a 0x6140c08759096e 0x11f623e803f030e 0x1cac01f82b71a19) (w 0x61c0c08bf10eb2 0x11f43f58251030a 0x616560889c8303 0x154a0c3cbdb00f6))) (q (q (w 0x38cc41c42518a8e 0xc41fd82510762 0x54401f863d009a 0x2e437786df0cde) (w 0x12020a8c181003a 0x151c0a882518c8a 0x54601f80310dde 0x12042c488711919)) (q (w 0xade36f866f040e 0x107c646884d0795 0x1343868069056e 0xfc00e80b90c7a) (w 0x546018815107ee 0xc415bc94b007d 0x11f632286ef0763 0x12ce0c082bf0da1)))) (q (q (q (w 0x38401588b907e1 0x2e437283a1019a 0xe841f886e4896b 0x215c0a843f1819a) (w 0xc74374829906c2 0x12d457d83b50756 0x5460c083f10b12 0x21ec01f897f0cdd)) (q (w 0x38c35a828f0dd2 0x2bec23e815105a6 0x12d41d586dd0dbe 0x1ec30741518302) (w 0x11f457d83b502a2 0xfc42c484b50756 0xfc445c8c810302 0x54605c84b501ae))) (q (q (w 0x6040ee88591c65 0x5461fb81508757 0xd6e03d885706b5 0x363a1f8c291101d) (w 0x16843ad8d3b0382 0x19d223ec181094e 0x1d2a25ac67f08b2 0x354225bc76d08b2)) (q (w 0x247c01f44b9851e 0xac00e886512f2 0xfdc01880b901c2 0x1566018894a899f) (w 0xc424089891ad1 0x19042d2817102da 0x2e426780d705d6 0x1d6c117815a85d7))))) (q (q (q (q (w 0x219401f84810a8e 0xcb401880e10056 0x3861fb82eb0172 0x35c0b883570e09) (w 0x2e417583cb01c2 0x10a436140e187ee 0x56e1e283cb057e 0x128450483b50589)) (q (w 0x13544bc821f01d2 0x740ad8181003a 0x2e407084d502e2 0x2aaa00ec02307ee) (w 0x4bc0a6838b15fa 0x52011c0b906f2 0x35c04c889d1752 0x740a0813d0046))) (q (q (w 0xfdc0a880b9065a 0x11840c940158302 0x61c1b0401d8302 0x2418e8095003a) (w 0x14408f401d825a 0x745554023808e 0x1b140e08e2c803b 0x10cc3b687c70ea6)) (q (w 0x1d4425b409981f6 0x4940a98289096a 0x14401f80990046 0xe84182831f008e) (w 0x30040a885ab0062 0xfdc00a83c507ba 0x44cf40998172 0x120411c819f037a)))) (q (q (q (w 0x81c3b58c9f134e 0x107c53886750ea2 0x1d5c37f874b0eba 0x38601f812b0ea6) (w 0x269c2d2819d0ed9 0x1ac20f81c10902 0x2d1c40440e9807e 0x3a601f80e90eee)) (q (w 0x7040828a8d194d 0xc407486870cfe 0x44c070803f0256 0x252a070c03114e2) (w 0xa244fa80e98b4a 0xd8441a80410e16 0x240188a7101c2 0x27d2020c03f0256))) (q (q (w 0x1c2c074877511e6 0x241b0807b106a 0x12cc6bf40e1807e 0x38401f80090b3e) (w 0x30041e283dd0082 0x741e5812b0132 0x5405c83f70b56 0x7d2089c03102a2)) (q (w 0x1ddc3ae86cd051e 0x44c240415b883e 0x10407d80e102b6 0xf740958099007e) (w 0xc460083c50796 0xfdc00a85ab003a 0x250a020c0b902a2 0xa641b1810f091e)))))) (q (q (q (q (q (w 0x604719803f046e 0x3860c0835a8133 0x1cb421f84430131 0xa6204cc31d01c2) (w 0xed404c80e305f6 0x2e40a885ab003a 0x60400a804107ee 0x541eb83c6802b)) (q (w 0x1d2a00ac3f70172 0xfba020c677010e 0x33409582c70742 0x243200ac01507f6) (w 0x2e2445b409982a6 0x44e0a087788173 0x12020a8c99b0b15 0x16fc240415b9b06))) (q (q (w 0x6f632b876e833f 0x8e629c88ef0e95 0x1d52175ce1b0901 0x339c247435b981a) (w 0x224c24043618d02 0xf2e44a8358878f 0x8e09680230b61 0x5821fdc4351801)) (q (w 0x6042f044338792 0x123e3f18480886b 0x10ce15f84650865 0x12ce590818109d9) (w 0x12d601f85490dd9 0x209a162c1810589 0x60441f44b78302 0x43e0c0810e899f)))) (q (q (q (w 0x28ba26ac18113a5 0x6041ca44ed8302 0x14e60c08854872b 0x28822dfc18113b1) (w 0x60430f45e18302 0x4e0c080128c3f 0x32008c1810021 0x6045ca400d8302)) (q (w 0x18de0c08b6a8c5f 0x2c7231ec18114dd 0x6044e346c38302 0x1b460c08b608d8b) (w 0x2e8a372c18116e9 0x60432e46ed8302 0x1bfe0c089068cbb 0x2602386c18116cd))) (q (q (w 0x604530472d8302 0x1d660c088a08eaf 0x2e0a3b5c18112dd 0x604602479d8302) (w 0x1f9e0c089c48f63 0x348a36ac1810da9 0x60444347eb8302 0x20d60c08d24904f)) (q (w 0x326241cc1811751 0x6046af483f8302 0x21660c08abc90ab 0xeca438c1811c65) (w 0x60452e43b38302 0x202e0c0880a90f7 0x33620cbc181032d 0x6044db48878302))))) (q (q (q (q (w 0xc0e0c08302912b 0x216a450c181163d 0x604297485b8302 0x16560c085948a5f) (w 0x215a0e6c1810399 0x60430748578302 0x1f2e0c087ca8c1f 0x10da479c1811a41)) (q (w 0x60449344378302 0x18560c08614920f 0x1a82120c1810481 0x6044a946a18302) (w 0x38e0c080e2921b 0x29ea08cc1810231 0x604622491f8302 0x93e0c0824e924f))) (q (q (w 0x17f21ccc1810731 0x6040f645fd8302 0x7560c081d483db 0xc9a0c9c1810325) (w 0x60469d43278302 0x22160c088849287 0x341a2f1c1810bc5 0x604411494d8302)) (q (w 0x14060c085009047 0x119a248c1810921 0x6041c844678302 0x7760c081dc8723) (w 0x23da218c1810861 0x6044dd48f78302 0x254e19d84848303 0x342a4abc9230901)))) (q (q (q (w 0x257601f841f0a8e 0x259615982b513b5 0xac401f841f137d 0x1d3427e8605056a) (w 0x259e5c786368c0b 0x25924b5c29b0e61 0x11243f949658b7a 0x128c59085fc92db)) (q (w 0x25e6520887092df 0x116615982b108b1 0x26062518a590bf9 0x260e15882af0535) (w 0x25e618d82db12f1 0xfb24c4c9830f01 0x1e0c159c2b3055e 0x21445cb86d087db))) (q (q (w 0x67a4c6c3bb0636 0x173c22c419f8a7e 0x116622c86e08a7f 0x14fe3a6853f0dc1) (w 0x9fc08580b50fcd 0x26344cc8851136a 0xac450b498d8776 0x1e4a4c7c78d056a)) (q (w 0xabc531496592ca 0x20743c342b5856a 0x264e2518942903b 0x1e4a4cac38f09a9) (w 0x1d3411180f71406 0x128c3b384f7087a 0xb1418a8908933f 0x89c31a8199036e))))))) (q (q (q (q (w 0xed45a589a18946 0x17ca4cfc4a3133e 0xc843a686490a36 0x110c22e87931342) (w 0x162a2f9c767133e 0x5c3a686bf051e 0x1e2a4cfc7670212 0x17ce2f989a18c0a)) (q (w 0xa7a15ac2b50f11 0x1cc43b389a780be 0x26a62f982b50f22 0x26a42d284070f05) (w 0x17cc3c482b50f22 0x260c54c8780856b 0x1e3437085f30e62 0x17343c942b5856a))) (q (q (w 0x16743a687310a8e 0x17cc3c482b50f22 0x1cc414f8766856b 0xc43d287808be7) (w 0x1cc437081410be6 0x1d3415a87870ece 0x18144c9878a8be7 0x89c3e5816c9353)) (q (w 0x26ae251831b0e16 0x26ac3c5898f0f25 0x167c3c887810056 0x1e342f985a50f12) (w 0xad440e45f38f06 0x17cc40ec2af0562 0x20743c645f38f1a 0x110c1b185ac903b)))) (q (q (q (w 0x1b840a0857a931f 0x1e1c3b388510886 0x1e042f983bb056a 0x8244cf49ab903a) (w 0x18d418e85f70e62 0x1e044d5886f0196 0x1e342f983bb103a 0x263c37045f38ece)) (q (w 0x38c2fb8d53136a 0x7741e6831d11ce 0x17cc15a87870ece 0x1c2c3c541dd8776) (w 0x20762a285410f12 0x239e65f80790e61 0xac41578051103a 0x150447340518dc2))) (q (q (w 0x1442fb83210f16 0x1b2415882af0dc2 0x2c12028c1dd0f02 0x1a741b182650a1a) (w 0x133c301879110fe 0xc6c18a87810c6e 0x1b840a085f30776 0x206c15a87870ece)) (q (w 0x19e4443809e83bb 0x181c00d83330672 0x1e0419284a90d06 0x37c06584a507fa) (w 0xad43c388910c3a 0x206c2f986e100a2 0xdc1dd0776 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4612221996816663003168),(1,282281160255049905683988545575),(2,2312457168329683110406533138440232),(3,15089733908562725388294),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,14161666199),(11,10469916705),(12,18278953995427402691493735433433858082),(13,8117553798957157466179),(14,4340958128447252666041984644030495),(17,8265132248550264102945),(18,69521278372093061948203040),(20,123159194951713),(21,16711803015),(22,4612221996816662790173),(24,1695867),(25,1085494515131949201),(27,900811744359817350),(28,67078129066031),(29,68727396483163),(31,46),(32,8855446047468686934063),(40,986406525223190595),(43,292764765258981393),(45,936862535705043083),(47,2039931),(50,9664684048),(51,128650981564526),(57,16617053865335653605904364094353457167),(59,941311152100073542),(64,70730425237371955458736175),(65,126452830773345),(67,8855446047462982541329),(68,1121528813870252205),(69,936862535235281035),(72,309521886154502435021900972058),(73,14429683745),(74,113809922727967),(75,6678442016945168629896),(76,66496713050082214595928203),(84,2474736252199820223822533220450344),(86,1121528813870030962),(87,66498963705985443386458250),(88,5050916749138848424991060429242575),(91,1058466318552809536),(92,614088989541752040837597331482),(95,806238351946498182),(96,67078128787503),(98,66497856869814173953056908),(100,4169432588351288385583),(101,118211594543239),(103,1035945575932190859),(106,64987511238522682488291475),(112,7822351843439678726283),(113,986402131270672523),(115,1121528813870391469),(116,67077122220079),(117,8855364939788803498016),(120,65894057759016151668752415),(121,544988886595018784),(125,119857236664347),(126,8634085152673194279008),(127,123615100291544634567647238),(128,563016478237302816),(129,508963937866866736),(134,67078129066063),(135,123709286916303),(137,1080925489729904671),(138,19940712121438404135620792215157440546),(140,9187564045424532250829),(142,123159933050976),(148,8855000166911019778080),(149,1753174),(151,10470228001),(159,563003285842419729),(162,123160135041180),(163,10470162465),(164,1058472916428152946),(165,1080917242319331386),(166,83572547919905),(167,1062978718636040331),(168,1080943079768686624),(173,15704440942),(174,1058466322848080019),(176,995415378846400626),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,297137347494716231541116469282),(186,14905419600110310195234),(187,123315045737123897561071648),(188,1080993112984207494),(189,123616354661143794283773986),(192,123709890978007),(194,1008886590141939745),(195,8265073670418691309601),(196,194621209362531),(199,2089335797133173826439968242941962),(200,37783175050993310567456799),(201,1013430876330262681),(203,1058469621920293067),(205,126455112851590),(206,282282671486287045049010348046),(207,68727396458599),(209,1121525515335147634),(211,131957099716666),(214,126452159684727),(215,127006882013353),(216,71032878373021099343364160),(217,9187559530829251215441),(219,127008761258150),(222,123150671544352),(225,1116976274834137118),(226,1040449725315309682),(228,11544125578),(229,15704883371),(230,1013423727491358865),(231,43525498763053723174567952),(232,113259898847265),(234,1085491219147202705),(235,128658297176175),(237,8523382168583599734931),(238,8670960626972463349827),(241,8892389103803202625674),(244,123709487775768),(245,1121528813870309552),(246,9187564043223227007144),(247,130304208887976),(248,15704481856),(249,69823399137573463825432678),(250,33550089841283958229434394),(261,4390617856507155570705),(262,960678044181140017559575461905),(264,72544182757539843632652302),(267,72845455256526777952116872),(271,114363102060679),(272,4058639516323945988113),(275,124259511984242),(276,12148170866),(277,1080983764852793371),(278,12013690994),(279,4665493988480298377269181057196064),(282,126457662636143),(283,131951059410991),(284,1278013),(285,1085494517682487497),(286,549504031027224607),(287,70730241089731879131857010),(288,132506722214088),(290,69517404051404735983771680),(291,136904768463029),(292,136355885252793),(293,544756488992145071750031548561),(295,1040453024588947570),(296,1035945570227568670),(298,1035947775424913440),(307,549505682375450711),(308,74957828291418468139728920),(310,9187518997882849403052),(311,544759813722319172255359426574),(316,136351858401432),(317,1085496168560591049),(319,1085496716705767562),(320,136353804116083),(332,114363102445707),(333,355825057190502431),(334,927827290380279867),(335,549504033309073455),(337,129207314800841),(339,72540936247717693487439904),(340,35738154893344),(341,8338910223695376171122),(342,35737886392352),(345,7919558723),(346,123709755899971),(347,8188248167),(350,9150666053121085014076),(352,37783175050993310903001119),(353,8486011236743742087200),(354,14228750536),(356,72544182748535942845612046),(359,8892344039765488967711),(362,9150638968847466979354),(364,8892398125847945208020),(366,945869731537051763),(369,8633634733326225235982),(370,119860391796882),(372,126458200121478),(373,1053965466026754144),(375,118207634554944),(378,15503794342),(382,72544035642987402437713952),(383,1049459124130234482),(384,4612235510914348630042),(385,123709890945181),(388,63228026216518),(389,925807),(390,5301854223),(393,8188248177),(396,5030617005654120920731282910216344),(401,1058466322915647630),(403,1085491219952566425),(405,909391),(406,963884129509785664),(416,569518612515936076767165005850),(417,542281209871246917803211751438),(418,9187564043226247192749),(421,1085497268139303115),(422,59380809154619),(423,33249481911539516882378766),(424,360331405596942367),(425,495439394686681102),(427,98416425255046),(429,8264704347756221038624),(432,8265123208910852063248),(435,436899196936232992),(437,114907086069792),(442,16711073902),(444,15033630753),(450,1121528814205788361),(455,1058469621383405766),(456,72846451641947976074117234),(458,132506252378321),(459,1062978720179241074),(460,1121528813870358728),(462,1008923428546789520),(463,563012080190840864),(465,8188248171),(466,579423646275164624719396470864),(469,8892299034010014236811),(470,119855022612513),(472,13892501607),(473,8302003220902327795859),(474,120410819158130),(476,117112149532786),(477,120410953375858),(479,118211661160562),(480,120410684416114),(481,1121528813870096564),(483,14630699118),(484,981901281160478835),(485,7637861882498644672544),(486,1085487920612253835),(487,1085497268072161425),(488,1058460275534078091),(490,123709488201848),(492,1035948325248549011),(493,75264524642109967228846280),(498,1085496716705276043),(499,4543725271080200331882919317602444),(500,7584211008),(502,14362263619),(503,47834259308566),(504,1080925487582650427),(505,64877025083414),(508,896281202871492633),(509,995413179554685074),(514,131951865233469),(521,68727396524142),(527,909419),(528,614091105937186064025014370509),(530,8855495625552529318035),(532,1058472919313989746),(533,37178527655730861717446670),(534,136905640812658),(535,9187564032779745624237),(536,8301741982983459602577),(537,66801084584032741841150098),(538,123709487816849),(539,986403230782185611),(549,123159933321309),(550,563016481794580584),(551,1053963273782313099),(556,67076316749883),(563,9187564039927443488925),(564,409872651033993247),(565,136354475212833),(566,9187564045424129581225),(567,62128916791313),(568,8855419053355559501905),(570,37783138157505163148353567),(571,37783433350432045056516122),(572,544988886527975456),(573,4612122917624390877215),(574,69521315234056013854662699),(575,134155586650226),(576,8188248174),(577,463918595744325646),(578,1085496168627806416),(579,70730683838633239379574991),(581,128650780196928),(582,1117005965138223182),(583,7919788142),(584,1121517817948725405),(585,9187514500331542896742),(586,1117024664487215302),(587,8634004010904221769771),(591,1080943082922696719),(592,15705333875),(593,129208120270962),(594,15705358563),(595,15436898419),(596,1017933926738837618),(597,1053902789165694990),(598,4501523527323087593514),(599,8255332382),(600,508942495980453917),(601,1085496717980836020),(602,66528171745359),(603,14228791499),(604,4169256927072885145629),(609,131951059927073),(610,55616380669045303061651592),(615,14430077081),(618,15101255884),(621,562999986703556637),(622,37783433386478436409335834),(623,4612122903329330561056),(624,8264825960889078710320),(626,134702188298408),(627,4612235521360111829052),(630,64987548258139110620332170),(632,1085491219147604110),(634,65892213102620431249391647),(635,124258908258418),(636,752161614064861198),(637,1117024664621220008),(639,134155586912370),(640,70730462468694406227099762),(641,6309281895559110844433),(643,535987736466440234),(648,71335294367430789385797746),(649,9187564043223495450739),(651,8634067138824910782578),(652,1058470170803470504),(656,8671005660219421368459),(657,127008761061545),(658,277331515939561726010775109666),(659,67077122220111),(661,927827290380050463),(662,1053962163867500591),(663,9187518998432672465041),(664,8486470661086043594866),(665,62126769537056),(666,131957301805228),(668,116562125701262),(671,745539),(677,117572168528153037779877934),(679,134154512908402),(680,508967238281003056),(681,67077927714919),(682,508967238012370992),(684,113807373164591),(685,9187564043773251289260),(689,10469507105),(690,1080992567254794358),(692,1080949679992471584),(693,309520979607644122093382262813),(696,72544072541027534774648946),(697,134705409843314),(698,134705409581170),(699,1053962167894270027),(700,124808731189362),(701,6510313504),(702,66528373276728),(703,66528373276776),(704,563017030879117372),(707,8670987639219748421766),(708,117655731068958),(709,35738154827808),(710,8744815161659289624774),(711,136905641074802),(712,563017031416119356),(713,995364245313847356),(714,132506251927705),(715,4612231017211466883163),(716,16645005492),(723,14905509708941195264086),(724,14430052505),(725,117657945956491),(726,436899746758787103),(727,563013732813996092),(728,15033663521),(730,1121531012893655225),(731,70730204160228680669446282),(735,16711950540),(736,4612181464420016668704),(738,517972787932512298),(739,14630740083),(741,1103450636370542652),(742,68727396483131),(744,806211407468380186),(746,1040449725315375251),(747,66496823744058005826723980),(748,4612235521361185693788),(749,117655731068992),(750,136347428741184),(751,1062974317032202355),(752,15101165721),(753,129207314800844),(754,16107610289),(755,9187564043226314358990),(758,1058470171139219594),(760,66528037625912),(761,131956093108291),(762,1117021364273741935),(763,986406529451376754),(764,1080949679992610849),(765,1116976278525190177),(766,129208120082546),(767,1117016966630621298),(768,97311141625888),(770,876611),(771,53331615801361),(772,1085494517279621265),(773,53331682918431),(774,122406174417886809864421391),(775,8523382166934332252302),(776,15089887040847405711394),(777,136903292002418),(778,1067469673812541582),(779,851239157404917786),(780,15033393248),(781,64878367170607),(782,127008023134343),(783,9150643533480191475826),(784,1058473471284658290),(785,66196141712057802028720186),(786,508942496047554577),(787,797195961876471822),(788,34458075442046894512341010),(789,128656685785135),(790,124259109585010),(791,9187564044874642219212),(792,563013181447299101),(793,66528171901019),(794,80273610948675),(795,16711868620),(796,995409880751382726),(797,14942313105852063088706),(798,1085491220020125856),(799,15052993570294320398402),(800,1035908187906162790),(801,128656685891695),(802,126458199466014),(803,37783138157505163483897887),(804,1062978720179503218),(805,1080944184179867760),(807,9003029041347177382002),(809,579422437386274564424498511987),(810,68725986557981),(811,6510215200),(812,8117553798412502646899),(813,1116972981198831736),(814,74962256311735308865028210),(815,136905574113449),(816,15168348274),(817,1053922586415644778),(818,914292853273387022),(819,414381198463688735),(820,508942495175229478),(821,292766414929133593),(824,990912325082046578),(825,1008859097451593760),(830,1117010364996706320),(837,304557128347483404903075020831),(840,8855495628300301713522),(842,292766414593564689),(843,64878568759355),(848,1121528814138876129),(851,508963937866612783),(855,1117016964482875506),(859,71032952232058840738758770),(860,1099002568590942322),(865,1085491220020101280),(866,1810641),(868,986406527370879090),(872,121510733349021),(874,986406526230118514),(876,68725987041312),(877,129208119345182),(882,16711778457),(886,1121528814138884321),(890,4169459615996299452433),(893,1049465171377447046),(894,136904365744242),(895,986406529988247702),(896,80273610948666),(898,8338910223695174844530),(899,8302021239149329752179),(901,1058472919582457970),(902,986403781008212107),(903,9150548929847785488503),(905,981864992377716826),(906,113257348980766),(908,129200737411102),(909,101166211055667),(911,4612194984015327404091),(912,990912328638890130),(913,127008761307271),(915,8671010166567827783815),(917,98967590600828),(918,986402131404865678),(921,7583834161),(922,35969601890166022993207310),(923,124259243548786),(924,517967289569173526),(925,1121523315976560841),(926,292764765259038737),(927,1121531013564825808),(928,53332488495136),(929,119853277462560),(930,67078129016879),(931,292766415130451997),(932,136355549880497),(936,292766964282286097),(939,8523382168583801094294),(940,1013431426891784399),(944,71032730740470035249758256),(949,132505379938511),(953,126458199466099),(957,1058472919582482546),(967,1080982118203474032),(970,1117010369157455950),(974,14832722120),(978,304567404733485990960005644319),(981,1117012568717582426),(982,136354877857907),(983,7489873533320495882254),(984,1085495068646342832),(985,1035941171979771982),(986,131957100494959),(988,72539681729485454631493661),(989,8117378128336596975764),(993,10201554968),(997,1058470171944542347),(1001,1117005965272440910),(1005,119857237147681),(1009,1007731),(1011,995413729243398294),(1013,136904298963101),(1014,72544220132991775053922418),(1015,277331515939638287204440408098),(1017,414381199000559647),(1019,13892501614),(1022,981902925864427635),(1026,7564079388915934544008),(1029,986406526230093938),(1032,70730204155681644695306287),(1033,4169459615996366561327),(1035,4169401060405050613791),(1036,124255217016946),(1037,990912328974811250),(1039,131956832059503),(1040,131956831281254),(1041,123709756219537),(1042,292766415130460189),(1043,123709823328401),(1044,1116976274834145337),(1045,1058473471284396146),(1046,16108011631),(1047,4058499894839557218321),(1048,8486511147300852449376),(1049,67077927714903),(1050,1121520016233332893),(1051,1058459725644046478),(1052,123705595469969),(1053,1008859099196284955),(1054,1121523862913581171),(1055,98967590625448),(1056,62871780463817277046005903),(1057,481918149437284378),(1058,128658297176182),(1059,53331683188767),(1060,1035947767907999771),(1061,1121520566325100658),(1062,8080637785666051260531),(1063,1080943081916342302),(1064,1058466873409683663),(1065,1117024664419229808),(1066,9187564045425673101465),(1067,116562259992721),(1068,986399382491603098),(1069,132505379938449),(1070,508942495779250208),(1071,1067421839351578684),(1072,127558852821063),(1073,15705260155),(1074,136354878636151),(1075,131957100691567),(1076,8154429267762761384050),(1077,990912328101912715),(1078,8670956121169920614514),(1079,1053960524197421170),(1080,1085484072322023622),(1081,119857170497679),(1082,123154966519841),(1083,113259361976353),(1084,1053965471932342368),(1085,1121520016971915467),(1086,563003285842821152),(1088,68727597850734),(1089,1053962173397565522),(1090,71032472535644278411550834),(1092,8264825958692135903289),(1093,8265132240304329556001),(1094,119854687215726),(1095,1117019165250478158),(1096,986406525491798130),(1097,1785979),(1098,123709890977992),(1099,707150362641645626),(1100,80273610948732),(1101,80273610948672),(1102,1008886590141939808),(1103,539769061058762446553242501160),(1104,123709890822301),(1105,1040449725382910154),(1106,128656685785146),(1107,8117414163180929843339),(1108,579423646275164606026759143438),(1109,123159127375905),(1110,1121528812594897041),(1111,136353804157047),(1112,1117015867252465760),(1113,128656685875318),(1114,1121528814071357554),(1115,136353804116026),(1116,136353804115998),(1117,131955220668446),(1118,13282155690358707970088),(1119,67707557569739948162424879),(1120,14831853600),(1121,517974437200093243),(1122,131957099806838),(1123,1044962122311327955),(1124,1067421839351775292),(1125,136354475909272),(1126,67078330368087),(1127,9187564044875917402320),(1128,1121524408642306150),(1129,517964540790104090),(1130,120410079993939),(1131,8855364976076042657834),(1132,128650780237934),(1133,119853277724705),(1134,936862535235272838),(1135,990912328907702387),(1136,127008761372807),(1137,563003285842698272),(1138,62870046267196970477142156),(1140,126457662529566),(1141,1098993768202395762),(1142,1007646),(1143,10469515325),(1144,12685050033),(1145,136904298438801),(1146,62871780481794833929068586),(1147,1013396238089986189),(1148,113257147269167),(1149,13825335360),(1150,128657893703713),(1151,123709823778849),(1152,8264573726324194410528),(1153,7489927593560938135594),(1154,4169446081556575019022),(1155,1121508467535921286),(1156,129207784521866),(1157,101709188038688),(1158,1085496718383653079),(1159,132505111175335),(1160,1053967118582825098),(1161,616566985868070227008803004448),(1162,126454307012635),(1163,8302030246898272804978),(1164,981853444753539104),(1165,8634085146070487056480),(1166,16108044399),(1167,1085496717511106767),(1168,1053965465556877359),(1169,128657893744736),(1170,1053968764830138426),(1171,1058466322848104590),(1172,8855446028775244693551),(1173,64878568759360),(1174,131955220758646),(1175,562985691307573277),(1176,114905474924575),(1177,4612167936026263920666),(1178,14026547232),(1179,8375384821547145846826),(1180,9187564045975428014112),(1181,1080925489730379808),(1182,1080977166776803392),(1183,4612231017211802509404),(1184,1117019166055710784),(1185,129207784661199),(1186,1085496168627437740),(1187,67078330409070),(1188,4058765613814977445902),(1189,67078128984111),(1190,1121528813467697312),(1191,136347294523422),(1192,1085466478122246202),(1193,1085496168627806413),(1194,53330676498465),(1195,1053965466295255136),(1196,8486466158039661658246),(1197,15032860705),(1198,7651319838),(1199,1008919572671488015),(1200,508963937799643153),(1201,72845455256526777952116878),(1202,66528373268547),(1203,1121528813870309583),(1204,981897974974750798),(1205,355825057190666271),(1206,4612122917624525316127),(1207,1085496718316396658),(1208,1085491219147604166),(1209,563016481592959023),(1210,13825433678),(1211,129207784136843),(1212,8892389116448727556303),(1213,129207784038539),(1214,1040455773166624934),(1215,292766964282294289),(1216,1085496718316494962),(1217,43435205976095),(1218,123159932805150),(1219,1080977167783157775),(1220,113254194339871),(1221,72543814313632103021019278),(1222,72846451587902581119770738),(1224,995357646566055968),(1225,1058472920723611762),(1226,1058469621920293062),(1227,5050916748228279694518374927654944),(1228,1058466323049865370),(1229,131951059542065),(1230,1080943079768596527),(1232,1916995),(1233,35738154696721),(1234,563003285104230429),(1235,1121461185985126447),(1236,1040451924338294851),(1239,1040449725315760270),(1240,1013426478417297472),(1241,136904298430497),(1242,114363102093451),(1244,1058469622188753101),(1249,968389381894381703),(1252,1080977169930641450),(1254,1035945575999725770),(1255,515029000099201080980257906720),(1256,563014831989858363),(1259,481918149437308975),(1263,120410617782426),(1265,58828167438379),(1268,8707921672962785788108),(1269,8264934056631018258465),(1270,13826056343),(1272,72846488431801645016768544),(1273,1058466322915647686),(1275,118211594494102),(1278,126450683093025),(1279,8043428983966091583535),(1280,124807925784691),(1282,68725986828317),(1283,4612217505312334897199),(1286,4501275802401184669725),(1287,8634067138824709456076),(1288,128656685785152),(1290,66526963695648),(1291,563012083009732682),(1293,1121528813870252208),(1294,53332488495133),(1297,72845455022316501409726489),(1299,481939042305957930),(1300,1085495067773632685),(1302,53332421378080),(1304,1040449725517127830),(1305,4612167956919938048026),(1306,936862535235461264),(1308,309520676490623888115099762719),(1309,67078129066049),(1311,113257952436239),(1313,123159932780577),(1316,4058765631409378418702),(1317,132506655146153),(1318,8855419019270698778656),(1319,126457662529600),(1321,127008760782983),(1324,1085496717980950733),(1331,4169432588351288246319),(1332,517963990765395993),(1342,8301759996831542100102),(1343,136904701657257),(1344,131956831387759),(1346,64878568538171),(1347,37783433278374451018612767),(1349,1121528813870227632),(1351,4169459592354651783182),(1353,8254914619),(1354,1121528814205984976),(1356,9187564042676491477199),(1357,8486466158589753508040),(1359,909415),(1364,1103511116020621519),(1366,8560329705974331457736),(1367,36876185511338519071940639),(1370,37783433278374451018547231),(1375,74961665925842512922607814),(1376,657601420891791393),(1377,56630687973455),(1379,127558852665479),(1381,4058644027621698166801),(1382,136354877857856),(1384,1117021360918298671),(1386,114363102224523),(1394,1058470171206344843),(1397,70730683825120790760251596),(1398,8634058125577939419334),(1399,9187564043226314367183),(1400,1085496168627699916),(1401,544988885588344857),(1404,4612167953620597465117),(1406,1013430326641533073),(1415,1080993118353596618),(1418,4612235508163824492576),(1419,1040445877025063113),(1425,1080990368768385136),(1427,4612230989720387518496),(1428,4612230989720387321881),(1429,486447590205251631),(1430,544757697290793403921059741836),(1431,118211594018951),(1434,132506856513737),(1435,1085494518957662409),(1438,122105197422654854925770786),(1440,127558852591785),(1441,127558852591751),(1443,4611978784841914384401),(1445,1058470172011749515),(1446,74957828543627195104747552),(1448,136355885252797),(1449,4501298320399858393117),(1451,63475173277808086433841299),(1457,563016481593065532),(1458,62128917176352),(1460,1121528813870096557),(1462,1085496718383489169),(1465,1044962122311319758),(1468,130306826453197),(1470,113808983597131),(1471,562982392370028573),(1474,8892393620048891740359),(1476,74962034441838634165821466),(1478,1085496168627699915),(1481,1058460275534569670),(1486,1085496167017054313),(1488,120960977551507),(1491,1013430876330262673),(1493,4501537039220809932831),(1496,4612231017211802509372),(1498,1121528813870399654),(1499,1013424279126278301),(1507,968388282986668167),(1512,63228026216470),(1513,129207784546474),(1514,355820107844632593),(1515,113259361722383),(1517,15033565217),(1518,113260167282715),(1519,131951865233435),(1522,1080943079768653856),(1523,123159665287320),(1524,113253993013263),(1527,98967590600734),(1531,1040445323644903559),(1537,126457662529583),(1542,562985691509030944),(1543,1085496716369961130),(1544,990912328102027403),(1545,1058466873409249419),(1547,932325396946477086),(1549,4464621031976145002543),(1550,1085466478122246174),(1553,1085496168560730313),(1560,119853277749278),(1563,65894353330339971014918343),(1566,128658296397888),(1568,10470252679),(1569,4612231017210325721117),(1571,927820696397815889),(1578,515045623493308057539496787994),(1579,9150666051479267508390),(1580,128658296504431),(1582,129758144512172),(1583,995364245246730300),(1588,1116991675178483832),(1591,1085496168627699853),(1593,124806650757288),(1596,1121528812259319953),(1603,4612231017210392879163),(1606,127001244287006),(1609,136904432885932),(1613,128658296397871),(1618,8265123242997524987979),(1619,481918149437243418),(1620,35667112144807742734065689),(1622,15704481907),(1626,117657945194519),(1627,1035926881885814886),(1629,1085495067438088337),(1631,4058639521273291726862),(1634,4543799557155107736773363735101585),(1636,4612194984015730008111),(1640,122408351372412926619615298),(1643,1040445877024596103),(1645,1058466873409659027),(1646,109409125228631),(1647,131955220668463),(1648,1058466322915647623),(1649,37783396511001936975593504),(1651,981863890114289680),(1652,797205857883873312),(1653,8892389113150192607367),(1654,1121530463808970936),(1655,562985691509096480),(1657,1080949679992610877),(1658,8855419025868774957083),(1659,1085496716705767594),(1660,1085496717511073962),(1668,8117526762517664342156),(1670,4612194960923368480800),(1671,1121528814205984849),(1672,833234654902837280),(1675,1022376496222134319),(1676,37783101309053013278023727),(1684,4058639506428005761055),(1686,1085491220019675281),(1687,1085495068646301872),(1688,8854941594276937990176),(1690,16107135088),(1696,66196547657538609962229900),(1698,3947895998188370518033),(1699,8080601732130087682126),(1700,136355146301483),(1701,1085494517749383337),(1703,515043810768819082324989821067),(1704,508942496047685664),(1706,1080992568060108912),(1707,131956026073200),(1710,136354877857822),(1712,1053962166686457949),(1717,8255332416),(1719,1040445323107950673),(1722,36876185371726380062203933),(1723,136355146326136),(1724,15704481822),(1728,15704498299),(1729,1917051),(1731,1080992560945946667),(1733,113253590360079),(1735,1053968764628787306),(1736,131949650665584),(1743,1035947775424913498),(1744,83569393541151),(1746,119856968982552),(1747,981883686357368922),(1749,927827291655610446),(1750,1080949679992873053),(1751,126458199507063),(1752,1117024663345487984),(1753,1058470171944542346),(1758,4612194984015662800913),(1762,119855089180699),(1763,1085481873164558512),(1764,596757829619378413292138127536),(1765,136354877857850),(1767,124808999395466),(1769,990912328638873675),(1770,1116971880411979792),(1772,1116991124348534815),(1773,1080949682677350433),(1775,9150666051479267893455),(1776,128651182333995),(1778,1117024656970113136),(1779,1080990362393010288),(1781,37783396511001936975585312),(1782,4501550551669362401359),(1784,74961481197161656525832312),(1786,1035945572509343772),(1789,4612231017210728382493),(1790,1035941172247978055),(1793,119856432111632),(1794,74961702814824861019668632),(1795,85770228736025),(1796,8855473062466562695215),(1798,136347697217651),(1803,3947959048583220944927),(1805,128657893843040),(1806,119857236893723),(1807,282282671486287056044932063263),(1808,4464621008332886638617),(1809,53332421328928),(1810,4612208489316584267835),(1813,1085493967993495686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff45bc83331709 0x37411383d9064a 0x77400d863510de 0x1441dd85f31036) (w 0x41c50e86be8037 0xad43c387671016 0x119408541dd8886 0x18d406f86d50fce)) (q (w 0x77400d80510776 0x26a44e6401b8036 0x1e2c3c0891f0636 0x1b8400d86051306) (w 0xe4200dc7310be6 0x14fc3c2405192de 0x17bc1f6401b8036 0x1e242a3873083bb))) (q (q (w 0x6c2e4874c856b 0x1e242d082b50902 0x10dc31a42b58036 0x26bc0ed88a30546) (w 0x168c3c887830056 0xad400d84810b36 0xc9622c87850636 0x168c1b188a30f05)) (q (w 0x214422184810b5a 0x50400d8325002a 0xad43c387670dc2 0xc9622c87850636) (w 0x14f43c6897903b9 0xad422c8785064a 0x13b421e41dd8e9a 0x7744c442b5862a)))) (q (q (q (w 0x1b1445141dd8dc2 0x1cc40ee89a0864b 0xc44b5878083bb 0xac415786e103ba) (w 0xb6c1ff853883bb 0xac620381dc855f 0xac43c8859b12c9 0x104c3c942b18036)) (q (w 0x6c15887830b46 0x65e0cb88a28563 0x1e041c482b30f06 0x150c2a4878d0f16) (w 0x77415885ef0a7a 0x16843fb41dd8e62 0x7743c485470036 0x260c370401b8e62))) (q (q (w 0x6e00d87810e62 0x212a0eec1990851 0x2f4c2fe42b18772 0x1a42199c4a30567) (w 0x18b416c84fb0572 0x192428c82290dfa 0x6a4251833300a6 0x1aba0d4c4290c42)) (q (w 0x5ac0e4822d0306 0x6a421481dd0946 0x94c2d9847e8307 0x188421481830946) (w 0x1ada0c1c4a30566 0x13ec013816b063e 0x128c29a817d18ae 0x6a61fa8c36804f))))) (q (q (q (q (w 0x94e16983110589 0x187c20385b30d6d 0x60c25181a909fe 0x94c4f482b90353) (w 0x198432481830946 0x128c33042538946 0x8a40ca85188567 0x6a219cc4a31056)) (q (w 0x3c0e441a98566 0x193c0d284e50e0a 0xbdc16b86910f62 0x60c25182b9036e) (w 0xccc12981e50a1e 0x2b942f641838566 0x6a425182c5067a 0x60e15982530306))) (q (q (w 0x3020d4c85b0abd 0x195a0f2c76900be 0xcf4451893d06f2 0x103c3b78529066e) (w 0xb12129c4070c6e 0xbd41d78859062a 0xb12159c61d0332 0x2e8408542f7875e)) (q (w 0xc6c2fb4333887e 0xebe1c68bc68723 0x1a6c33b81370dbd 0x207c1ba414d829a) (w 0xfb606e81da87b3 0x4dc3ef84350d1d 0x4de37c8e070276 0x4ee1dd89b909a9)))) (q (q (q (w 0x7720a1c1431049 0x198430f41dd85c2 0x10de25183bf0827 0x148c0da809f11ad) (w 0x25ec35780110672 0x6d601f8cdf0946 0x229c11c8d2901d5 0x62c5a8824d1116)) (q (w 0x5fc1148c5708fe 0x14a466f86db036a 0x2b940228869007e 0x14c0e38649067a) (w 0x77421b816d009e 0x17f45e981b9057e 0x42022c1830946 0x71c2518a7f0dfa))) (q (q (w 0x11425185fd17a6 0x4439b816c8023 0x128c2fe8bd303ba 0x1b5405f84a88023) (w 0x17f45e980110d92 0x1db2008c4a303ba 0x5ba022c76f0602 0x168409584a90e6e)) (q (w 0x215c1e840538b4a 0x3ae2db89ae817f 0x5b64078cf30b01 0x45c58a83310a49) (w 0x684679871d02da 0x15a4367880f125e 0x45e2b4816d03b2 0x12044298de50291)))))) (q (q (q (q (q (w 0x159c2a7416d9a6a 0x2dfc14b84e70b06 0xc541998443101e 0x3c0b686370902) (w 0x1f643af80bd0176 0x34d437981070d9e 0x2c8c2d1814882db 0x34d40b687b70902)) (q (w 0x1ed40ed886682db 0x1fec252805282ff 0x9ba0dac00f0016 0x15ec221845500e6) (w 0x1e8c305836906ca 0xff416381b50baa 0x29c6c1817f0902 0x2f405a87e90e3a))) (q (q (w 0x1bcc08386cf026a 0x337c01f40738036 0x15ec0b6844310a2 0x1ce05e848900e6) (w 0xfc1828d870a15 0x166c39b881b093a 0x200c6c1817f0902 0x101c26a880d1372)) (q (w 0x27dc03987d9112a 0x361c6534073817a 0x1d7c07b81491006 0x5fe01f8107080a) (w 0x2d42d180730f6d 0x6d60fa848080e7 0x1d7c07b87e300e6 0x41c3bc85f9080a)))) (q (q (q (w 0x5b2039c03f02fe 0x5b65918853080e 0x12940b68d350901 0x12020b6c82d044e) (w 0x109440f417f9b22 0x1684253817f10ce 0xc8a0b6c7fb02da 0x12942f188510676)) (q (w 0x2ec05a84a90a62 0x208c34440b5817a 0x376c09a81310fb2 0x5b205dc6cf0de6) (w 0x361c01f407380e6 0x128c4078291050a 0x1de43af85e9044e 0xef43c786fe826b))) (q (q (w 0x3c09a85a30f6e 0x379c405413580e6 0x19c20b6c0731646 0xa442c185e90b26) (w 0xf04116854f101e 0x1d5a0bfc75f0ef2 0x168c3db83bd0f1e 0x3c09a8bdf02fe)) (q (w 0x172a09ac16d00e6 0x8b43bc854f0522 0x1d7c69a880f0782 0xf04039843d0886) (w 0x5fe24f803e82db 0x249a0edc211007d 0x2c11b81db00fe 0x1d7c01f8073001e))))) (q (q (q (q (w 0x4d4462417f82fe 0x45a0edc16d1b22 0x1de405d821197be 0x129c22182d310b2) (w 0xc6c6d98cdb13e6 0x5fc42b81db09fa 0x1cc00783b71b22 0x2664462417f82da)) (q (w 0x5b4039817f05ba 0x4d44964073826a 0x1ce0b68d9100e6 0x4d648e81831059) (w 0x5b60c984191141 0x1e8c40187b51491 0x64e6ab848082ff 0x2820edc4090f6d))) (q (q (w 0x9be1c581cd11ee 0xa5e40f81830f69 0x43c1dc83e10a9d 0x203216ec22d0936) (w 0xb743f5880f1652 0x1bcc3af87790272 0x23cc6d8869685bb 0xd8c0bf4301886a)) (q (w 0x2c8c41a817f8306 0x126a198c7c91b62 0x1e3c48b853102fe 0x1a2403686970662) (w 0x1e8c14b875f0602 0x1cc3e4800f05ba 0x1de2036c6ad0de6 0xda094c80f0252)))) (q (q (q (w 0x3d412c88390832 0x34c061822d0016 0x153c05e8430806f 0x8b409480c30986) (w 0x4a6036803704b6 0xdc094826b0b31 0x1b401b827300da 0x1d7c1f889a2806f)) (q (w 0x55c3448779025a 0x268c3444037806e 0xdc2d187b7086a 0x5540b640378ef2) (w 0x4a651c803e80db 0x1f243af8291006e 0x203c3bc80730de6 0x1ab441c84c2806f))) (q (q (w 0x1de437980370272 0x11442b58a38806f 0x1bcc3e4803f0ebe 0x1de440785f90d9e) (w 0x5b627e811682ab 0x55601b807302a9 0x1de401b84051345 0x1b3c41386890262)) (q (w 0x200a098c6f3006e 0x33cc40785eb0122 0x33d43e4816d0ef2 0x17ac00b87790de6) (w 0x4c403981930886 0x203a048c03702aa 0x1f2400b8091005a 0x76c01b86cf00e6))))))) (q (q (q (q (q (q (w 0x1ee4367409182aa 0x60c40180370de6 0x1e8c03987c902aa 0xa5c59181928263) (w 0x5b60aa813100e6 0x5b406ec0dd0a61 0x2c8a098c1550262 0x4c20b6c853080e)) (q (w 0x4c60b687fb0762 0x98412e862916a5 0x101450682a9037e 0x60c4018d550ebe) (w 0x1ab46ed87790262 0x1b3c3f480a70122 0x55403986f3006e 0x2460a086d8806f))) (q (q (w 0x1bcc03987c9101e 0x4c63bc80370fb2 0x1a0aac93b0f91 0x6c31d40078036) (w 0x5fe00d863e82db 0x63a07fc01b01fd 0x6c668418f8036 0x6fe00d860c8327)) (q (w 0x120200dc01b02ed 0x21f44074177826a 0x98629d86f483b7 0x4aa135c4671299) (w 0x15042824025804a 0xc0643c88a885bb 0x26d2198c59f1445 0x10144bf868910ae)))) (q (q (q (w 0x1a1219cc03f0ef2 0x1b2c1a08e090d2a 0x3dc1a4875b0eea 0x14ca19ec03f0212) (w 0x11bc3b7434191de 0x43c1a083658cee 0x169419e835d0c1e 0xce4024812b063a)) (q (w 0xeec1da8109002e 0x43c14f8364867b 0x12418e835d0c1e 0x42400b8339067a) (w 0x33c018803f076a 0x1dac1ae40cf8776 0xed418e8049019e 0xce64bf867c819f))) (q (q (w 0x1b3434382070d29 0xce4240841f0eba 0x35d435e4339807e 0xcf63bb86df0e96) (w 0x38c00b82390672 0xc438588cf05a6 0x2b541e685f7087e 0x11041da88710ed6)) (q (w 0x120219cc31d007e 0x3a43ba43418b4a 0x7d41a086848763 0xf8607c828f12fe) (w 0xfc66fa894b0d95 0xfc41f080e90eb5 0x257412840e98256 0x4ac00b83b101d2))))) (q (q (q (q (w 0x9f40fc40e9807e 0x303440042518b16 0xce43b589cc84fb 0xc7422083b50bee) (w 0xec61f487f68673 0xc74396807b06c9 0x1df21b2c3390ef2 0x2254240859f082e)) (q (w 0x17dc095843f0062 0xce43bc83e9063a 0x16417c809c87c3 0x740c3885701c6) (w 0x4b45ed8da1002e 0x1b7c1f0876f06ca 0xed42fb800f0012 0x353a00ec31d0882))) (q (q (w 0x21d41bc818710ae 0x4b400b80e308c2 0x72a1b2c00f0012 0xbe402a809f03be) (w 0x215c05f80e100b2 0x1cb202ac31d00f6 0xb4c1e5409f863a 0x19cc018848105fa)) (q (w 0x2fe4cd803f123a 0x66c12c825b17c9 0x1a443f6853502fa 0x27c02580bf0a2a) (w 0x542fb800900aa 0x741b283390886 0xc7421f8441076a 0xed415c84730572)))) (q (q (q (w 0x15618e843f0882 0x8e4396807b02a1 0xd9419c805501c6 0x10fc22083b5003a) (w 0xb4c14c401d863a 0x225404f807b01d2 0xed400e8461021e 0xc74220843f0bee)) (q (w 0x25fc3bb401d8062 0x1b141ae40558d0e 0x42402480cf0e42 0x7618e800f003a) (w 0x166c0958aef0ec5 0xc41d140bf8b46 0x12843ae80bf019f 0x1d4437840bf803a))) (q (q (w 0x33c40487770522 0x1a1a067c0bf007e 0xfc1e680cf0c36 0xf5c38640bf817e) (w 0x4aa067c2db0756 0x7406780bf0b46 0x38664d87f6817f 0xb3c0a340e9807e)) (q (w 0x326c01f415197b6 0x3a605f80e88337 0x1bbc0e5c20b007d 0x1dd434288010522) (w 0x7407485a10eb6 0x1a0205fc0bf079a 0x1a3a074c76f12fe 0x19b20efc77f12fe)))))) (q (q (q (q (q (w 0x269435e42cf934a 0x3a40ef82cf12fe 0x51c2788363007e 0x42402489b50472) (w 0x1f2c25380cf109a 0xc7400783cd017e 0xb0c6f340bf803a 0x168c2d0812b135e)) (q (w 0x1d7a067c049063a 0xc4067829f036a 0xfc07b80bf003a 0x26bc3ba40cf8472) (w 0x1de41d885a10bb6 0x2fc00e831d019e 0x73405040cf8092 0x16c40a3812f0716))) (q (q (w 0x12402180cf025a 0x106c5d886f68087 0x16c409786f90de2 0x28604a89270176) (w 0x74050807b028d 0x101c37b40a1817e 0xa7c2cd8589010e 0x19bc36f86f30dba)) (q (w 0x2ee203812a810f 0xc414f80cf8b46 0x94c23e41b5803a 0x1ddc24085150bb6) (w 0x1d2c33b882f0382 0x74018831d036a 0x177424041b58a7a 0x1d8c34a86d2839b)))) (q (q (q (w 0x73414f859b1baa 0x74018853d036a 0x1b3c34a8688836b 0x1020e6c7790ebe) (w 0x21c0e681b50b16 0x1ec025803f046e 0x28405f801d0062 0x1a12020c2390086)) (q (w 0x20cc095408792fe 0x10c020809e8143 0xb4417d83588083 0x1202021c31d01c6) (w 0x20b4021809f8ee6 0x2132021c01d0062 0x42400e831d001e 0xc9421f401d8082))) (q (q (w 0x1040848043003a 0x120200ec0bf063a 0x250c64d40418f5a 0x336c2c34043807e) (w 0x2e8400e8171003a 0x38e1dd843c817f 0x1dfa0dac02f1009 0x1be4161c7df0282)) (q (w 0x4dc20486b2859f 0x187209bc6f90586 0x211a161c4a50af2 0xe8423442d1988e) (w 0x1f3c182861305f3 0x11b467c85150e56 0xeec44142fd8a52 0x15dc65f431d8742))))) (q (q (q (q (w 0xd961708b428673 0xbf21d5c80111a2 0xc741c988ad0392 0x10043ef86f905a2) (w 0xff43b284070c6e 0xac004877f01be 0x20044688b4285fb 0x153417e87bd0b4a)) (q (w 0x2de41a5843885fb 0x1be403c831d0672 0x18dc3d4854512a6 0xb1c015854d0756) (w 0xc742d984fe8697 0x12ec252834b0056 0x211218ec54d0756 0xeac25d831d05fa))) (q (q (w 0x30218ec02b0a9a 0x17c01587a905fa 0x11b439542fd807e 0x1f7c1688393115a) (w 0xbf41fa84070c26 0x100431b877f0df2 0xc7401f42d18056 0x53c13f42d185a2)) (q (w 0x1a9a0a7c37f0a52 0x1674240427f8e6a 0xc7634b87ce85fb 0x2bc21a5c039101d) (w 0x202429b880f11a2 0x17f418487ce8727 0x1332184c2c70bc6 0x234454a83090b1a)))) (q (q (q (w 0xc2625d8393101e 0x12021c9cc590901 0x43b243ab90ca 0xec612a84808003) (w 0xf2e01f82091c2d 0x12021e6cc030901 0x20e435643e19ad6 0x130c0a081390fb2)) (q (w 0xfc63bc86f30bf2 0x2fa20cc9e30eed 0x10c667084258636 0x15242a1869f0d56) (w 0x11062448bda886f 0xf941c68cd71581 0xc2c08986f288a3 0x22aa089c44108a2))) (q (q (w 0x44e24481130656 0x1462220c9550e95 0xdb41a1445198e6 0x11662d0803a88ab) (w 0x119e27485130ab5 0x11be3cb853b0f91 0x120223ec2650559 0x1ecc24044898fa6)) (q (w 0x139610c8d4a893f 0x1552276cb3d007d 0x4143a544ff8412 0x7a435245058eda) (w 0x144e26c81028a1f 0xfa298c6190901 0xc5c42c45358382 0xefe1df88ea8a6f)))))))) (q (q (q (q (q (q (q (w 0x26a29ccdcb0901 0x360a04dc0a3067e 0x17fa051c7e30022 0x2edc26a453f894a) (w 0x133a2a2c017025a 0x15141bc8bdb036a 0x6d6448812d1036 0xc0c368840d06f1)) (q (w 0x1b420dac017036a 0xde42d885458b52 0x123a2aac8ff0302 0x6d4207846b0b36) (w 0x1f4455803f0a92 0x16c42678063013a 0x2f6c1bc802f025a 0x152424741b58aaa))) (q (q (w 0x6ac0f3800c8aab 0x1f520d5c0a50246 0x25c006456793fa 0x29406c82170432) (w 0x133c031812d005e 0x362048bdb0b62 0x23f4175861b0881 0x15e42b38bd30b3a)) (q (w 0x96410e81c91682 0x44405781ab03ce 0x8400f800b0012 0x1f4455803f0a92) (w 0x4b404e80a50bca 0x1d245ed85b100c6 0x2cbc3fe8433001a 0x11ac06c81b50016)))) (q (q (q (w 0x27403e80a5081e 0x133c031812d005e 0x362048bdb0b62 0x4bc052c4350299) (w 0x340dac3790357 0x7262048bda801b 0x10d409741e7829a 0x79c017821d86f2)) (q (w 0x6ae20481aa8867 0x144a220c8630901 0xb8404d856703fe 0x10cc1b1812d0042) (w 0x22ac267840f08d6 0x100c42d83f110ae 0x340d58bdb06f2 0x6ac4e183788043))) (q (q (w 0x40c152876e85c3 0x40e26c8ded0be2 0x40c3f183bb1125 0x22ac207846b06c6) (w 0x100c42d83f110ae 0x340d58bdb06f2 0x329418388da854b 0x13ec268849d05ba)) (q (w 0xa8404d817d003e 0x23f4063851d11e2 0xf240888011023e 0xbec2d88433025a) (w 0x215c455833f081e 0x2f6c201885b07e2 0x159c0518009026e 0x2c00686c5054a))))) (q (q (q (q (w 0x364267802105c2 0x1252005c1ab06f2 0x166c2c2856d093a 0x159c051800b1036) (w 0xb841d08137054a 0x11ac36280d90042 0x100c42d84b7081e 0x6ac0068bdb06f2)) (q (w 0x7e1d6811c8017 0x2bc40d8881026d 0x22ac1f8853b0016 0x216c42b84b7067e) (w 0x103c20184cf08d6 0xde42d88bdb0d8a 0x4b4004800d0356 0xef4083843a8013))) (q (q (w 0x2c60881848017 0x1202006c5b10012 0x151400640218656 0x23c2006c5b106f2) (w 0x16404c8123018e 0xde418b84ce8133 0x48412187ba8137 0x30c1de80d50a8a)) (q (w 0x24096809b030a 0x61204dc5b106f2 0x3404d8109020e 0x1024006c0090b62) (w 0x51a04dc00d014a 0x26c051c12f1046 0x6743bb400d801a 0x2964e886f88137)))) (q (q (q (w 0xcec19f85d70791 0x1dc52140d5857e 0x6ac16388ab001a 0x36629d863280ef) (w 0x1dc47e801107e2 0x100c207885b08d6 0x290c5ed837901b6 0xb9c0d588ab001a)) (q (w 0x123a03bc2f30012 0x2f41e441118a76 0x14741a640bd81aa 0x290c00888fd060e) (w 0xfc40818567059e 0x2f41bc840f08d6 0x16c41b1812d07fa 0x133c2018bdb10b6))) (q (q (w 0x256c00680db06f2 0x6ac1bc80771156 0x2f60898a1080ef 0x133a06ac58f0a9d) (w 0x1dc1bc8bdb0702 0x53403681468207 0x1de03b81030716 0x159c235859d056d)) (q (w 0x40e0f3821d0812 0x1dba089c5fb0ef9 0x16142cb85910522 0x101c2078378823b) (w 0x25cc01f41038206 0x22ac0b0840f08d6 0xb141678335064a 0x40c201800d1142)))))) (q (q (q (q (q (w 0xd1c28d834c825f 0x23f41948147860e 0x22ac521800f0292 0x290c23588ab096a) (w 0x102420785d512b6 0xb140978063023e 0x1dc006812d081a 0x72406181030806)) (q (w 0x21cc47240938126 0x16c4096888b024e 0x12d4455411f97b6 0x11ac206879d064a) (w 0xc940b08409081e 0x40c03b811f0f3a 0x1640068a43081a 0x16c40048093030a))) (q (q (w 0xb3a08fc40917b6 0x92a097c44316c6 0x16c4096812f0132 0x189c47e409997b6) (w 0x2640b0870b0496 0x1340258873007e 0x40c03b8069030e 0x1034162800d12b6)) (q (w 0x614207846b0806 0x2f6c2d880090126 0x13608f82890812 0x44011814711f9) (w 0x16c402c8a4302c2 0x472097c8ab17b6 0x8c1a3411d8a36 0x8e5ed85b100b2)))) (q (q (q (w 0x474011811b0131 0x3b407782cf025e 0xa2402681f3013a 0xb142358059023e) (w 0x2f6c4ad8a43030a 0x100c206840f0b62 0x2409680930812 0x40c25d8077001a)) (q (w 0x170c09b4009836a 0x2600481ab12b6 0x1202006c95f0601 0xa0424040239b3e) (w 0x13b41e9816c809b 0xab4072857b06ce 0x184400d40778cd6 0x804101866b0127))) (q (q (w 0x276148858b0133 0x1f22072c25b0af9 0xed442540ed873e 0x40e39c875281df) (w 0x23ea08dc3a912d9 0x3c62f7803f01e2 0x342208ec39f0fb1 0x1844568b6907be)) (q (w 0x4be1eb82c4823f 0x192a09bc83b0f7d 0x35842bd414780e6 0x5940b181fc8293) (w 0xee01d876482c7 0x1c7a0b2c6471029 0x61e36f82cf130a 0x2d5a0d5ce1b1235))))) (q (q (q (q (w 0xf0411680d3020e 0x7261a08566836b 0x50a0f3cce90ac1 0xb0440a414384ca) (w 0x1f3410ec7dd0ec6 0x1204121c59b0bba 0x24646e2424b8b8e 0x1d5209bc137020a)) (q (w 0x5943be42a58e86 0x1acc132807682cb 0x28b423c86470fea 0x4ac00880cd01b6) (w 0x143a03bc1650b3e 0x4467780db04ca 0x1dbc45887dd0fbe 0x1d7203bc2a500ee))) (q (q (w 0x1f5a066c7551466 0x33470f81498292 0x4dc0b180771022 0xd2425d803f00f2) (w 0x11aa03bc3c70496 0x24095801f119a 0x2bcc351407780ee 0x40444f40cd81b6)) (q (w 0x7e4101820108f2 0x33400887c70382 0x114c22b803f00f2 0x1eac3e7829119c6) (w 0x1db41e387cd0ea6 0x92c03b87bf1486 0x33621a812a80ef 0x1b4a09bc6330ec5)))) (q (q (q (w 0x82c6ea84350c62 0x177440a8291007e 0x4dc34b859b0502 0x24026416380ee) (w 0x20a402b86748417 0x1aec2ca84350d32 0x22dc3b2803f15f2 0x58c0c1874b0eba)) (q (w 0x10240f4405780ee 0x4ac4088cef04ca 0x387c3bb88070b3e 0xd2425d8057007e) (w 0x120403b81630306 0x1dc0b1818310c6 0x126c59a88a080af 0x4b40a880170736))) (q (q (w 0x1dc0b1818300ae 0x58e2e3894680af 0x1f6c09c85950d45 0x10d433f42b78eda) (w 0xfc0e084f517aa 0x1d4c3d587cf0522 0x60c3e388630eda 0x15c03b87cd02c6)) (q (w 0x58c0c188630902 0x15e03b80570f9a 0x1af203bc1e1015d 0x58e621869b0b2a) (w 0x15a0f0c2b71485 0x21046e440578656 0xe24157897d05b6 0x171c02b8488856f))))))) (q (q (q (q (q (q (w 0x166c10e85dc85bb 0x87434b803a843b 0x65e1c481968077 0xb742e3803b009a) (w 0xadc24386c2843b 0x13415bc38907fe 0xb7410e84a10076 0x18ac01f403b8b8e)) (q (w 0xd8c66e8358843b 0xea42348657060a 0xb8636c875485bb 0x32d45e842e7832e) (w 0x136c35d82e100da 0xb86173812b0752 0xb84173c41f0eb9 0xb8601d80f10eca))) (q (q (w 0xbce3be81291029 0x2e4c2678a230d65 0xb6c01f8a39126a 0xc0409487de8603) (w 0xf941778a308603 0x4fc02286770742 0x171c180876f0efe 0x832022c197020a)) (q (w 0x1a3c11c81df0a96 0x1fd435981d50b2a 0x12ec09487df0e52 0x1dfa0cbc5ef0a9a) (w 0xb740cb876f02c6 0x13f4022812b14d2 0x4a440440458bde 0x11420f81638eee)))) (q (q (q (w 0x3c42f782e105e6 0x25f201dc0570076 0x18e4576404582d6 0x1ea44b48ce2832f) (w 0x7a4132874683bf 0x1e6421a84090d82 0xfc4bf867b03be 0xa443d381290f2a)) (q (w 0x15c3a787690f52 0xaac3bd845083bf 0x836251800f063e 0xe341d7808b0e01) (w 0x6bc13c821a8117 0x28d46e782c304b2 0x10246e4829911ba 0x1b643aa8389056e))) (q (q (w 0x1d9416d81c50116 0x22e01d81df12de 0x1d7404588b70745 0xec0ef896f1126) (w 0xc1417c8abe8117 0x2bac45182b9057e 0x22fc04042ab85b6 0xaac1b1838d0c16)) (q (w 0x9e4161825885bb 0x23c10d807f1b9e 0x372414c8911035e 0xabc15b84090c7a) (w 0x71416d896f0712 0x4fc3b7424f849e 0xb741c6877f0cee 0x25bc01f824f0556))))) (q (q (q (q (w 0x9e6045803b03be 0xade403859f02c5 0x70455a88af0e89 0xb762cf86968587) (w 0xadc20f82c30efa 0x22c13c812b007e 0xec0ef896f1126 0x22e2c288c88077)) (q (w 0x77e148803113e2 0x161414888c913e1 0x1d4c0ef87cc84f3 0x77e3e687bf06d6) (w 0x1f340ef838904f1 0x77e3e787530062 0x1c4c0fc83af13fd 0xfc1af829900d2))) (q (q (w 0x71412787bf06d6 0x107c3e6876d05b6 0x1202127c96f0f8e 0x107c0e0824f0f56) (w 0x77c4b787c7007e 0x1d4c02b87970062 0x14aa01dc03b0eda 0x77e0e888ab0b2a)) (q (w 0x93e4ad85950d31 0x3d4046808b0abd 0x39406180d3071a 0x4b41f2818518aa) (w 0xea4140838d19ae 0x16141bc80090256 0xa444ab846b059e 0x2360048281059e)))) (q (q (q (w 0x3814148808b079d 0x2342ca81130d66 0x50409c824f020a 0xe340f08009025a) (w 0x15c0ef809502a2 0x1dba045c5c70076 0x236004812b09ba 0x23424d844311a5)) (q (w 0x171c04585050efe 0x784004812b025a 0x15c0ef8151071a 0x22c44ab408b8076) (w 0x165418c408d8012 0x4b40a0896f011a 0x54404a838d0012 0xec0ef80310116))) (q (q (w 0x1d143bb40e580ae 0x3943be859f12de 0x4ac01f808b0062 0x15c01d81df0012) (w 0x1d8c06c875e8077 0x2d946f240578e9e 0xc4a045c03f0182 0x22e04587a30fa6)) (q (w 0x1f6406cc59b0219 0x22e04587990fba 0x22a072c36d01e5 0x2032045c5c70076) (w 0xec02b40f5821a 0x2584176817280af 0x1894156828d0516 0x1a3410a83711596)))))) (q (q (q (q (q (w 0x1b4a0b9c53b0e4a 0xe7c40a41df8962 0x5cc21a81de83c3 0x203429d84810502) (w 0x820b9c5c70976 0x171c0b981df8b36 0x1e9c185863282e7 0xec02b81730f46)) (q (w 0x251c3e640578116 0x171c01d805708de 0x1d7c185813680af 0x1a5a045c03b0ea6) (w 0x4a440741378616 0x5cc185888c82e7 0x5ce121808b0076 0x5cc3e4830b0495))) (q (q (w 0x1b435641738076 0x2f944cd8265039a 0xf4432541cd901a 0x7341c58cd7123a) (w 0x7366f280370d2e 0x377c1ea838f0941 0x8562cd828105b6 0x171c02b81730902)) (q (w 0x22c0e6830b0076 0x22e01d805702e6 0x85404583130f91 0x15c2e3803b02e6) (w 0x22e16d899480af 0x5ce02b803b07e1 0xc2c2e3820b00ad 0x1ec325405782e6)))) (q (q (q (w 0xdc356826f17ee 0x1da201bc12d0986 0xfa434b4173821a 0x12020e6c74b0eda) (w 0xec3bc85c707d2 0x1de202bc0570bba 0x387c01f41cd839a 0xec0aa87d88417)) (q (w 0x200c25d820a82ab 0x1d7c3e481550306 0x55602b803b0f46 0x1d3c3b180e50ea9) (w 0x90e1b6860a8417 0x143a125c7a70fba 0x1f5c132801101b6 0x39401f8e1f10ba))) (q (q (w 0x92c2cf812b0976 0x11140b640e58416 0xddc131857b02ea 0xfc079885d06e6) (w 0x1e6c299828d0516 0x92c07287990e12 0x11c407940e58416 0x3940b6c7cd0f7e)) (q (w 0x362c215881681cb 0x1d541b68021007e 0x14ec34b853b01ca 0x4dc3a7420b81ca) (w 0xec0b680e50416 0x20a2072c15500ae 0xfc10482ad0812 0x22dc0728155026f))))) (q (q (q (q (w 0x1e460682e282db 0x60c0aa803f0412 0xec02b80e5052e 0xa443d4416d82da) (w 0x92e3a7820b8a66 0xa5c240815502da 0x3940c188630076 0x24c415540e580ae)) (q (w 0x1f6416d84950946 0x1c020aac75f1b62 0xd7c14c867500fa 0x714079836306f6) (w 0x1d8c3aa88b705b6 0x6e428d839682db 0xa341458019022a 0x82425d853310ba))) (q (q (w 0x17bc3f88725007e 0x15c072815502da 0x377c09541158076 0xec25181150b3e) (w 0x217208ac0e500ae 0xfc6a482090032 0x12ec299828d0516 0x32200cc7250fe2)) (q (w 0x62064c37709c6 0x3940aa816d0bde 0x6608a803b00ae 0xb9402381250d8d) (w 0x26bc0758289051e 0x6741f180690b16 0x1b1404087d710ae 0xfc1b1820901e6)))) (q (q (q (w 0x4ac16d81c50556 0x5b408a80190b3e 0x15c01d84bb02aa 0x67401f401981ca) (w 0x36c440182af00d2 0x11e0c184bb0ebe 0x7a2040c137116d 0x4ac204803f1c42)) (q (w 0x11c04081e10b3e 0x39402b803b0032 0x19fc03e87128033 0xd8c1bd829906be) (w 0x240c451404781e6 0x11c3df83ff021e 0x128c3e3803f0382 0xb6c0e28495093a))) (q (q (w 0x1d4c3e687c90f56 0x15c01d85ef0032 0x2b9200cc0e50062 0x128c391864b1262) (w 0x200a023c7d90262 0x11e01880470746 0x11a03ec0311475 0xc402b803b1476)) (q (w 0x1a5a023c01901ca 0x11c51d875f026a 0x39401880570076 0x1f43e440478032) (w 0xec023801901ca 0x60c5b2876e8033 0x12ec3978e1f0eee 0x15c3b4874b0eda))))))))) (q (q (q (q (q (q (q (q (w 0x11e01d80190ef2 0xabc1af89310edd 0x128c3bb819d00d2 0x1cbc25d82db1bbe) (w 0x20416e812a8103 0x1d2c3b6805707d2 0xec00c87790efa 0x60c2204019808e)) (q (w 0x1d7c45b853b008f 0x2401d874f12b6 0x432040c01900ae 0x60c45587d91162) (w 0x44a072c1410012 0x167c458867d1072 0x50400b80090256 0x3943da8481027a))) (q (q (w 0x15c01d80810b9e 0x1eac02340818032 0xec040846f1486 0x11e00c80570012) (w 0x60c3ec88b10625 0x50402b80090076 0x20602380310032 0xc400c81410119)) (q (w 0xfa046c081008e 0x201c1378069120a 0x167c33e88b70226 0x4f4004812b025a) (w 0x5c04680370102 0x64023813900ae 0xc404681770076 0xde02380570076)))) (q (q (q (w 0x1df42cf803b0399 0x64004812b006e 0x375430387dc8033 0xde240859b0fa6) (w 0xc84221885f0a29 0xee042804b1826 0x216a023c25d0125 0x54c03089631a82)) (q (w 0x9a4019823118d2 0x33bc01d80470d62 0x80c10088150522 0xfc39287f104a2) (w 0x3e436982b301ee 0x166c14087d301ee 0x12e02382688077 0xa0c1018201044a))) (q (q (w 0x20541488c0d19de 0x1c943f887d30076 0xfc03c859b007e 0x166c3e987630fba) (w 0x37ea01bc0370032 0xee3b286bb0472 0x1d3a01bc0370901 0x15e3f180370656)) (q (w 0x16442d781010fdd 0xa4460682030402 0x1c243d3848d0f52 0xdc02b803f0a92) (w 0xde2a684fd0fc6 0x30202bc0c10f4d 0xad442c40618b92 0x3643b140819826))))) (q (q (q (q (w 0xdc3f1875f0e9e 0x24e1de865a811b 0x203206cc5c90071 0x166c03040e5969a) (w 0x23401b803f01ca 0x1f4c06c803e80c3 0x23401b80610f46 0x1864c08018806f)) (q (w 0x19943b0408d806e 0xdb46c580d98412 0x2343af803f0a76 0x39601b84a30eaa) (w 0x362075c59f0181 0x36603c880d06da 0x40625183bb0825 0x4ac07587a51a69))) (q (q (w 0xfc66f80d90202 0x39401b84a30032 0x222415640d9811a 0xe4458801101b6) (w 0x1f7401f87a50412 0x39406c808d0fb2 0x25dc17f408d806e 0x12a412b83571056)) (q (w 0x46251801103ba 0x443ca83130f45 0x23400c806112ea 0x376412c4037806e) (w 0xb4c500815d0da2 0x2fdc1ac84310cb6 0x744a1831b071a 0xfc4bf868c80c3)))) (q (q (q (w 0xd641fc86b0811b 0xc6c046838d00c2 0xa444bc82810256 0x20546888763102a) (w 0xdac21840618ec6 0x1b4411c8b62811b 0x10c2046c08d0886 0xcca06cc6d1126a)) (q (w 0x8ec00e80d91182 0x317c19940d98636 0x3a2072c7550522 0x3943688431071a) (w 0x1f7c3aa8291007e 0xc6c030823b01b2 0x18601b8019003a 0x36618d89351145))) (q (q (w 0x203406c82810625 0xdc01880190fba 0xe43af40e580c2 0x51c49a8ce081d7) (w 0x166c0188039003a 0xdc030803f01ca 0x166c01f89290032 0xdc018806101ca)) (q (w 0xde00c80371326 0x17746b580c10ed1 0x644c080370e5e 0x1dbc49e81bc80c3) (w 0x18601b806101cb 0x36419688c119b5 0x64030801d0ede 0x177c0f14037806e)))))) (q (q (q (q (q (w 0xb641ca8a5919f2 0x24341ff84d5087e 0xc541ea40618302 0x4060f0880c81b3) (w 0xdc3b180d900c2 0xc5426a40d98032 0x4443af406180c2 0x24b2089c59b0e9e)) (q (w 0x184089c1130b92 0x6401b80d90b36 0xa04706805680c3 0xa042aa874e80af) (w 0x1a7a06cc061007e 0x1a54360859508fa 0x4561cd867b040e 0x30408a82790f51))) (q (q (w 0xfc02b80d90b92 0x15e01b80610502 0x44c70680f50f4d 0x15e030828100ae) (w 0x187a030c0191302 0x128c22e8b0f07f6 0x9c0be8c5c81b3 0x66421481b718ae)) (q (w 0x444848179062a 0x2d2c013c4a3044e 0x44113806101b2 0x15c2518019006e) (w 0x22543ac8b1680af 0x22c38385e280c3 0xb7c1c4865d01b3 0x18421880bf0706)))) (q (q (q (w 0x6401b80570636 0x35ac11e876880af 0x15c39780570bba 0x1dfc2e1823c81eb) (w 0x4ac2cf872f0e96 0x1da43be80190022 0x173207ac0f500ae 0xf82089c77f0a76)) (q (w 0x1de401f83b50a7a 0x10c4675859f021e 0x2e8421c889b0256 0xc6c00e808b00c2) (w 0xdc02b877d01ea 0x22c401040378032 0x22ac3f181410012 0x1b442184021806e))) (q (q (w 0x15e18d838d0476 0x22e169838706b1 0x22c368865910a1 0x64010808b8636) (w 0xdc5ed85b10012 0x1f6429d85308043 0x22c400c88ab00a2 0x8401b80090282)) (q (w 0x6401084a31286 0x4b469681508043 0x21dc08884c280a3 0x1ab207ac0090502) (w 0x1184413410f8222 0x44408781d08223 0x1184028813901ea 0xdc00482810146))))) (q (q (q (q (w 0x8406c80210032 0x304c01340f58032 0x84051846100a2 0x8607a8019006e) (w 0x4ac3b788fb04cd 0x843be87e30012 0x2400c808b006e 0xdc5ed80210ac6)) (q (w 0x170c05e8480804f 0x118c30f877f0782 0x1df4004812b0b3e 0x4ac2cf8a848117) (w 0x19c405e877d0012 0x158c3a5876f0116 0xdc00c80270042 0x6401384a31286))) (q (q (w 0x1440b98778804f 0x64013856308c2 0x843be859f0fc6 0x36401b80090256) (w 0x1da2045c019004e 0x1df42cf874b0226 0x1443bc80090256 0x842b1802708c2)) (q (w 0x226c3938019006e 0x304c04580b70ce2 0x842b1802708c2 0x1d52010c019006e) (w 0x2e22013c7630076 0x32b42cd86d301f2 0x17d45b18642806f 0x9c11c803711b2)))) (q (q (q (w 0x22ca013c4430042 0x32b42508b370502 0x24fc3ec403b8042 0x15ec3eb87dd0fbe) (w 0x6401386d10076 0x1f7a013c4430042 0x256c2358141190e 0x1d8a013c443004e)) (q (w 0x120201dc02100ce 0x32b401d8239006e 0x2cdc32940378042 0x14dc17b403b8576) (w 0x10f2045c109087a 0x22c049861d1be2 0x12842cd828111c2 0x9c01b8cad0902))) (q (q (w 0xea01bc0190042 0x128400c80370572 0x2032013c0270042 0xde3d387dd16ca) (w 0x874013802100ce 0xa0424740278042 0x22ac2a0803b8012 0x9e010802711fa)) (q (w 0x24e2ee8a110901 0x9e0108cad004e 0x1c8c32d83ed0099 0x6400e8cad0942) (w 0xfb40b5404d8042 0x2f6391801d12fa 0x9c01080670099 0x36620f8806804f))))))) (q (q (q (q (q (q (w 0xbc40c986511179 0x2d8c2f78a150afe 0x107c40482910b0a 0x202207ac263007e) (w 0xb9c07a8b27083e 0x107c3f240d981b2 0x84013892301b2 0x23f420f803a804f)) (q (w 0x19a013c0270042 0x1df43bb872f0a86 0x15ea013c0270042 0xda424085a70326) (w 0x205401f80790686 0x1fc425d812b0776 0x17d43d387dd1aee 0x3e414780b88077))) (q (q (w 0xd1a033cd770ec6 0x1b4428b82c500c6 0x146c182855d09d6 0x195c595850b06c6) (w 0x7e433e86d303fe 0x352403c8bd500ce 0x1f746bb8763007e 0xfac2fa87a7100e)) (q (w 0x35dc240849d0076 0x84013846b0bea 0x21ac04240b98032 0x85c4b18305005e) (w 0x8c40c4870f0a16 0x64c30881530c9a 0x15ec00d86b10886 0x195c1b18369013a)))) (q (q (q (w 0x7e436982010406 0x2f5403c867d00ce 0x12ec40a803f1a92 0x35dc3b187250fe2) (w 0xfac2fa87a7100e 0xec05c84811496 0x35dc2358019004e 0xdc01085f50fba)) (q (w 0x373c518403788d6 0xee00e83bb017a 0x1b4a033c0670da5 0x240c11d40858caa) (w 0x19f41c68cd68173 0x1b44338865b168e 0x17bc40a80850172 0x744038d770ec6))) (q (q (w 0x35241d1849d0076 0x201c6bb8019007e 0x1c8c32d40858042 0x40206cc01d044e) (w 0x6401b80d9010a 0x1f743b1846b004e 0x1d9422d8740806f 0x38a042c7550d76)) (q (w 0xeec30e88971182 0x22dc0ad40d9884e 0x64013808501b2 0x21601088a50eaa) (w 0x283a06ccd8b007d 0x15ec221881b1b8e 0xd0c2c5836303fe 0x8411c803f00f2))))) (q (q (q (q (w 0x6401385ef0776 0xa7429a828481eb 0x8407a87a117ba 0x17fa07ac5e9010a) (w 0x145c338844f02e2 0x1874087c8c10203 0x8407a81118776 0x56a07ac0270032)) (q (w 0x3d4010821d0042 0x3e4499803e81eb 0x13e426941138d8e 0x257c0e084eb05ae) (w 0x44c080803f0da2 0x3d43eb88790fbe 0x6401083bb0c3a 0x2eaa07ac085004e))) (q (q (w 0x4ac2cf80211b06 0x8410e803701ea 0x3d4095859f0356 0x1c8207ac0370042) (w 0xd0c1b680731182 0x35443d1411580f2 0x4d63da8115053a 0x4d209bc59f0ac9)) (q (w 0x4ac1dd861d021e 0x846c1803f026e 0x21401b80270032 0x704547410f81ea) (w 0x1f6409ac03f12be 0x3d43da810f0fae 0xbaa042c021010a 0x22ac0a088b10a82)))) (q (q (q (w 0x84042800911fa 0x3d62cf87f6810b 0x107c087c03b0256 0x35bc34341378eba) (w 0x107c01f8751142a 0x116c36686710cc6 0x2024148857b0886 0x8409b80f5083e)) (q (w 0x6401d812b003a 0x214087801881eb 0x3d44918027006e 0x21401b80270042) (w 0x3d6466812a806f 0xa4087c1b50309 0x9c01b83790b62 0xa600c8085003a))) (q (q (w 0x44411c8a0d0d79 0x1dbc0f88019004e 0x843bb874b0382 0x1df407a80290e5e) (w 0x843bb854303e2 0x3d201bc0290e5e 0x7c43be80370012 0xa43bb872f0a86)) (q (w 0xec07a40378042 0x9c3978543006e 0x1ddc0f8877d0032 0x2b42013c0290042) (w 0x35245ea8dd502ae 0x2cdc44a863d007e 0x166c3e982810942 0x352403c8a8e8053)))))) (q (q (q (q (q (w 0x1f4c014880d007e 0x9c00c84810b36 0x8410e8021195a 0xa60108cad0126) (w 0x2e346e784c707f9 0xeec40d844f0bfe 0x167c2ca8066806f 0xe5401b812b0846)) (q (w 0x846118501112a 0xde00c8029004e 0xefc11f824904b1 0x17fc3908dcf045a) (w 0x145c071844f0202 0x2161dd861d0302 0x22dc6d8839f115d 0x8401b80850127))) (q (q (w 0x56c00c8029004e 0x21407a40378042 0x87401b877d03e2 0x9c01080190052) (w 0x1446118894806f 0x36c41e58806810b 0x3d62cf8795116e 0x4ac07a8d830ac9)) (q (w 0x5c23080510012 0xdc01380190052 0x167c08640f58042 0x3d43be87690ef2) (w 0x5c23080511b06 0xdc004812b0052 0xa601380210032 0x178426b844d139d)))) (q (q (q (w 0x13c201bc54d15e2 0xafc187842314fa 0xdc02640f5803a 0xe2424d80f50502) (w 0x1c8c61180bd112a 0x9c01480210942 0x2ca440440378032 0x150c21b875d100e)) (q (w 0xfc07a85e1006e 0x126c25080bd0e46 0x8461188950712 0xde01480270032) (w 0x161407a8b9d0afd 0x126c01b877d0efe 0x308c05e88950502 0x1c8c01380190712))) (q (q (w 0xde01480210942 0x9c01b82151189 0xde01480210062 0x204c343851d0d1d) (w 0x4f424d83630716 0x2140a3809508c2 0x742508723025a 0x14240598dd2809b)) (q (w 0x41c28e82890242 0xcb43bf82bd0382 0x2474026874b0eee 0x11840428147007e) (w 0xdc0968009012a 0x9c01084a10e46 0xa40188019003a 0x2bf45a3867c806f))))) (q (q (q (q (w 0x167c45788b700ce 0xfc1c4803b0256 0xdc01080310902 0x13601480270032) (w 0x1d7436680f903e9 0x288c21b40678a86 0x202414880670b2a 0x17bc2a1875d100e)) (q (w 0x846118895009a 0x9c01f80290712 0xc145d0404d8032 0x127405c850b112a) (w 0xcb40e08543044e 0xfc026874b0eee 0xc400e80270042 0x6401b80290076))) (q (q (w 0x1fdc01d8092809b 0x640148037009a 0x19e0268021123a 0x1dfc0e08937044d) (w 0x1cbc1968779010b 0x134033874b0eee 0xa401d801d0042 0x335a026c019006e)) (q (w 0x167c33e865b0716 0x19c401d812b0fee 0x4f448e801d08c2 0x11840288671065a) (w 0xdc01d804d012a 0x8400c8029003a 0x2e9c0a64019804e 0x102010c12d00da)))) (q (q (q (w 0xa63f180278032 0xa401bcc03007d 0x2a7c3ff404d8032 0x2a7c3ad40678032) (w 0x2a7c400406d8032 0x2ce01480190127 0x2cc36c8a9f0f89 0x129c02180290032)) (q (w 0x136014804d0032 0xa40268a9f0fa9 0x1654354404d8032 0x16544e740b38d96) (w 0x2e61c4854d0f5a 0x7fc2af85290bc1 0xe2413286b30b16 0x8d405c82390552))) (q (q (w 0x205400c87ad0902 0x643d68393009a 0x2e454080268173 0x102013c7e30032) (w 0x2e600c80270b7a 0x2e205ec4610849 0x1b405c406780ce 0x4362218c8681eb)) (q (w 0x15ba088c5bd04f1 0x764292816702d2 0x30342c885af065e 0x13f42a685bd0f5a) (w 0x9c07a82910b0a 0x19c131825f0032 0x9c03380f5164e 0x1ffc0cf880680cf)))))))) (q (q (q (q (q (q (w 0x19c01380190f5a 0x16f43d6892481eb 0x75c1c481108243 0x19c07a81210172) (w 0x9e013804d0032 0x64013882d0171 0x646b58040804f 0x9c3ba8a9f004e)) (q (w 0x6429c40278032 0x13617e87c48083 0x1202033c1050f9a 0x2e600c8815035a) (w 0x1e9401f40f59126 0x48606f80828223 0x1b5209bc3050535 0x32c38041518242))) (q (q (w 0x2d600e83bb016a 0xeec065816f0951 0x206a0aac227003a 0xff436882c70f5e) (w 0x5440908c4113ee 0x1f7a0adc3bb0106 0xc44ba815b0276 0x235456141679b06)) (q (w 0x81c34741698af6 0xfc359868b1046 0xc140b487df0662 0xb2c2418cbf06c6) (w 0x20043b281670256 0xfa0b3c03112ea 0xc40b3816d947e 0x59c088880e82cf)))) (q (q (q (w 0xc43b2881512ea 0x2e407a80270032 0x126421083d48173 0x5943ee40f58c7a) (w 0xd240b087cd01ea 0x83c109800481eb 0x2a1c6068d510466 0x4141488cef050a)) (q (w 0x3d4088c80d000b 0x1fc427e88930032 0x9c3b187cd0172 0x33dc26a87dc81eb) (w 0xa4414281b908ea 0x1d8c3e68893020a 0x13f407a87a70222 0x1d8c3e687f1004e))) (q (q (w 0x120207ac0b91126 0x643b180f5004a 0x224c29c40f59126 0x238c17e87d48223) (w 0x224c026c04d02cb 0x126421084d482cf 0xd240b081670c7a 0x16743f0800482c3)) (q (w 0x16743e284fd10a6 0x4440b081678902 0x9c05c80f51126 0x53c26a41618032) (w 0x224c0268481111e 0x640b0811102ce 0x9c07a80b91126 0x13644980190756))))) (q (q (q (q (w 0x19a07ac8930081 0xa4416a40679126 0x1024594850e8223 0x16743e2816511c6) (w 0x120403388930222 0x2e4449801901ea 0x224c00c83ab009a 0x1b5405a80d8809b)) (q (w 0xc140b4406780d2 0x19c0ad40b586a6 0x1862033c7630242 0x1d3c6c080670276) (w 0x2e402680410062 0x2d2033c019004e 0x1d3c3ad861902da 0x2d6018812b1bfa))) (q (q (w 0x3660188dfd07e5 0x56411c897f0ce9 0x306a07ac3270b2a 0x3d469a8d510ba6) (w 0x36465a875b007e 0x104033812b016a 0x2e400c87631b96 0xc8429f4041809a)) (q (w 0x19e369865b08c6 0x167448a83030fa9 0x37c03381510902 0x202c36a85f701c6) (w 0x3e41d580f70776 0x170c02680270032 0x12a033c0b90082 0x303411981a103a6)))) (q (q (q (w 0x170c15482850506 0x12e39287f10522 0xefc221858309cd 0x129432d839110a2) (w 0x1e9c00e81550196 0xeec14885c30096 0x12a409d84a48097 0x2d62e182830446)) (q (w 0x12e148804b0fba 0x32c447830d02b5 0x1f52041c3bb0106 0xa442ce8083016a) (w 0xeac2e184810096 0x6402085c300ce 0x10602680b9004e 0x24c020404b80da))) (q (q (w 0x151c117404d8032 0x13401f80678bde 0x1b600c80410096 0x21b43908cf90289) (w 0x20e1dd800f0d92 0x10c2043c38d010d 0x151c3ea80871182 0x1b4148803f1806)) (q (w 0x64020804b009a 0x21e02080190336 0xde0208019006d 0x263437d8ce91a5d) (w 0xc6c1c48ceb12e2 0x1340258019006e 0xde043802700da 0xdc252804303ad)))))) (q (q (w 0x20b403680410032 0x250401bc0410032 0x2df433340418032 0x10e0d8844908f6) (w 0x643ba8a9f0081 0x2b342404041806e 0x1d2c54980370032 0xefc44d404b806e)) (q (w 0x744428aa912b2 0x13605b89270636 0x262c40d8cdb0659 0xc8c026876b10ae) (w 0x1b605b801d0636 0x1b4025ca4f0095 0x10400c8037004e 0xdb))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,535978389275099168),(1,282281160255049905683988545575),(2,170161456499879453004141989511386448003103),(3,1841990940500246534),(4,1761313),(5,8117553798961654112403),(6,70730425570698803506970671),(8,1058472920723677298),(9,98967590600851),(10,14161666199),(11,10469916705),(12,16644890655),(13,15053106169082507026464),(14,14698537099),(15,123159933050913),(16,1013430876330237985),(17,8486484176281092866138),(18,8486484176280891121696),(19,136347159625759),(20,136347160264735),(21,16711803015),(22,4612221996816662790173),(24,1695867),(25,1085494515131949201),(27,136343804182559),(28,67078129066031),(29,1040451924875927666),(31,46),(32,136354071838751),(33,2620650656332116637543870968024890240093388831),(34,69823804979453880693768326),(35,170157800778005888907665418252958143086617),(37,9150621001728225706015),(38,71032878391038800682696768),(40,1085491220018634783),(41,8338914685510407348327),(42,8633724803120554696736),(43,72846451641947975603953809),(45,936862535705043083),(47,2039931),(48,8523409193480704614602),(50,9664684048),(51,569518309140629877467732369440),(54,1117021915236794399),(57,131956093378672),(59,544759510126079971256888819850),(62,113807373246529),(64,581898317464849825274986209434),(65,72846451610422778749083762),(66,542262169437234012419825033263),(68,1121528813870252205),(69,8117553798961519894667),(70,4766908537164639971891035073421344),(72,563003285842698271),(74,113809922727967),(75,6678442016945168629896),(76,170157800778005888907739227751099408842777),(77,4746366128414413941763607793754126),(78,20771215915283921985808010099701317657),(79,1035945570227609710),(80,117655932395630),(81,123709756244001),(82,531485233531805726),(84,2474736252199820223822533220450344),(86,1121528813870030962),(87,66498963705985443386458250),(88,5050916749138848424991060429242575),(89,8892366595144202551320),(90,4665511348054183905496844435152922),(91,1058466318552809536),(93,16711950422),(94,8670983144970063683718),(95,8670960626971927199878),(96,67078128787503),(98,66497856869814173953056908),(100,4169401049958750478377),(102,123705595404374),(103,136904298127475),(106,1121513419297931378),(110,1035946125620830322),(112,1053968770534391855),(114,1080987069696180256),(115,1121528813870391469),(116,8264789916148805525536),(117,1080930988697534511),(118,72543592520293323653996576),(119,1121520566727778418),(120,981897975913775135),(121,544988886595018784),(125,119857236664347),(126,8634085152673194279008),(127,15089702383366206349318),(128,5030617004143000521685642484170866),(129,8043298383426665005078),(134,8154023897061214658619),(135,554663332081441029865205547041),(137,67705601845579014899982367),(138,39881282241232644568482331065707659295),(139,4868164579045027986743952001990682),(140,9187564045424532250829),(141,37783175050993312379396127),(142,72543813881225506703499296),(143,75264524642080826546430097),(148,37783285704421861342052383),(149,1753174),(151,14161641672),(152,16107331696),(154,554659401449020132004989509691),(155,914274159763513375),(159,563003285842419729),(161,544971292999393305),(163,1080984316354281584),(164,1053965472737607712),(165,1080917242319331386),(166,10201727009),(167,132506923425997),(170,1017933926739075186),(174,1058466322848080019),(177,70726514356488794414514207),(181,91819019944070),(183,98416089710726),(184,124804368777350),(186,14905419600110310195234),(188,1080993112984207494),(189,123616354661143794283773986),(191,1837523629186318408),(193,1058472921126355058),(194,1008886590141939745),(195,67707889187800956872695838),(199,255045873156951779398740230154),(200,37783175050993310567456799),(203,8634071641874446803142),(206,282282671486287045049010348046),(209,1121525515335147634),(211,131957099716666),(212,1085497266796888209),(215,127006882013353),(217,9187559530829251215441),(223,14942074387581001416719),(225,1116976274834137118),(226,1040449725315309682),(228,8486511147300516716577),(229,535964093811777553),(230,131956026032192),(231,43525498763053723174567952),(234,1085491219147202705),(237,8854941611871271780384),(239,67078330409039),(242,1121509564832284719),(243,72846340857849055340355616),(245,1121528813870309552),(246,9187564043223227007144),(247,130304208887976),(249,69823399137573463825432678),(261,7600567508011544174624),(262,581901641973955774305778360434),(264,594258371465457517913080078368),(267,72845455256526777952116872),(271,114363102060679),(272,4058639516323945988113),(275,124259511984242),(276,12148170866),(277,1080983764852793371),(278,12013690994),(283,131951059410991),(284,1278013),(286,549504031027224607),(288,132506722214088),(289,508960089508675615),(290,69517404051404735983771680),(291,136904768463029),(293,927803650880315424),(297,9187546031027163684928),(298,1035947775424913440),(304,508966136822898705),(309,1121528813467205789),(310,9187518997882849403052),(316,4888575735319828703875573628756000),(317,1085496168560591049),(318,8485961676806473252896),(319,294663885563072229661584252942),(332,114363102445707),(335,549504033309073455),(337,129207314800841),(338,123159932518432),(339,72540936247717693487439904),(340,35738154893344),(343,1040455223410811022),(344,1121520566324584562),(352,37783175050993310903001119),(354,14228750536),(356,72544182748535942845612046),(359,15033401377),(360,9187564034424113692786),(372,126458200121478),(375,118207634554944),(378,15503794342),(385,123709890945181),(388,5050891982479196272059603026305111),(390,5301854223),(393,8188248177),(398,981852896407437371),(401,1058466322915647630),(402,1040453024387555530),(408,72845455022299458979495961),(409,990912328102019210),(412,579421829418014935617198350350),(414,8633778855112444706863),(416,67077592113239),(417,542281209871246917803211751438),(418,9187564043226247192749),(421,1080932088478089263),(423,33249481911539516882378766),(424,360331405596942367),(427,98416425255046),(429,8264704347756221038624),(432,8265123208910852063248),(434,127558852731015),(437,114907086069792),(442,16711073902),(444,15033630753),(450,1121528814205788361),(456,8670956121173276180594),(460,1121528813870358728),(462,1008923428546789520),(466,579423646275164624719396470864),(469,1117019165787373678),(472,8486484176281092866080),(473,8302003220902327795859),(476,117112149532786),(477,120410953375858),(480,120410684416114),(481,1121528813870096564),(486,1035941172181123119),(492,1121528264047313014),(493,75264524642109967228846280),(499,4543725271080200331882919317602444),(503,47834259308566),(504,16107044897),(514,131951865233469),(524,128647155802155),(530,1058466873409659014),(534,136905640812658),(535,9187564032779745624237),(549,123159933321309),(551,1053963273782313099),(554,542281209981985938386473713678),(556,563013182722728027),(563,9187564043223495475315),(566,9187564045424129581225),(568,8855419053355559501905),(571,37783433350432045056516122),(575,134155586650226),(576,8188248174),(578,1085496168627806416),(581,128650780196928),(584,1121517817948725405),(585,9187514500331542896742),(587,8634004010904221769771),(591,8486430082507559780430),(592,15705333875),(593,129208120270962),(594,15705358563),(595,15436898419),(597,1053902789165694990),(598,4501523527323087593514),(599,8255332382),(601,1085496717980836020),(604,4169256927072885145629),(610,55616380669045303061651592),(618,15101255884),(623,4612122903329330561056),(624,8264825960889078710320),(626,1085494517749325969),(632,1085491219147604110),(635,124258908258418),(636,752161614064861198),(639,4169459613797343305775),(641,6309281895559110844433),(643,535987736466440234),(648,71335294367430789385797746),(651,8634067138824910782578),(652,1058470170803470504),(656,8671005660219421368459),(657,127008761061545),(659,67077122220111),(662,1053962163867500591),(663,9187518998432672465041),(667,8080597252170094690443),(679,134154512908402),(680,508967238281003056),(681,67077927714919),(684,113807373164591),(685,9187564043773251289260),(691,126458870415393),(696,72544072541027534774648946),(697,134705409843314),(698,134705409581170),(701,6510313504),(704,563017030879117372),(709,35738154827808),(711,136905641074802),(714,132506251927705),(725,117657945956491),(728,15033663521),(730,1121531012893655225),(735,16711950540),(736,4612181464420016668704),(738,517972787932512298),(744,806211407468380186),(748,4612235521361185693788),(749,117655731068992),(751,1062974317032202355),(753,129207314800844),(755,9187564043226314358990),(758,1058470171139219594),(766,129208120082546),(768,97311141625888),(771,53331615801361),(772,1085494517279621265),(773,53331682918431),(775,8523382166934332252302),(776,15089887040847405711394),(777,136903292002418),(778,1067469673812541582),(779,851239157404917786),(780,15033393248),(782,127008023134343),(785,66196141712057802028720186),(789,128656685785135),(791,9187564044874642219212),(795,16711868620),(798,1085491220020125856),(800,1035908187906162790),(802,126458199466014),(803,37783138157505163483897887),(805,1080944184179867760),(811,6510215200),(815,136905574113449),(817,1053922586415644778),(820,508942495175229478),(821,292766414929133593),(824,990912325082046578),(843,64878568759355),(848,1121528814138876129),(860,1099002568590942322),(866,1810641),(872,121510733349021),(874,986406526230118514),(876,68725987041312),(877,129208119345182),(882,16711778457),(886,1121528814138884321),(894,136904365744242),(896,80273610948666),(898,8338910223695174844530),(905,981864992377716826),(906,113257348980766),(908,129200737411102),(909,101166211055667),(917,98967590600828),(921,7583834161),(925,1121523315976560841),(926,292764765259038737),(927,1121531013564825808),(928,53332488495136),(930,67078129016879),(936,292766964282286097),(949,132505379938511),(953,126458199466099),(967,1080982118203474032),(982,136354877857907),(984,1085495068646342832),(985,1035941171979771982),(993,10201554968),(1009,1007731),(1013,136904298963101),(1017,414381199000559647),(1019,13892501614),(1036,124255217016946),(1037,990912328974811250),(1039,131956832059503),(1040,131956831281254),(1042,292766415130460189),(1046,16108011631),(1047,4058499894839557218321),(1048,8486511147300852449376),(1049,67077927714903),(1051,1058459725644046478),(1052,123705595469969),(1054,1121523862913581171),(1055,98967590625448),(1057,481918149437284378),(1059,53331683188767),(1060,1035947767907999771),(1063,1080943081916342302),(1066,9187564045425673101465),(1067,116562259992721),(1069,132505379938449),(1072,127558852821063),(1074,136354878636151),(1079,1053960524197421170),(1085,1121520016971915467),(1086,563003285842821152),(1098,123709890977992),(1099,707150362641645626),(1100,80273610948732),(1101,80273610948672),(1102,1008886590141939808),(1109,123159127375905),(1110,1121528812594897041),(1114,1121528814071357554),(1116,136353804115998),(1117,131955220668446),(1120,14831853600),(1121,517974437200093243),(1123,1044962122311327955),(1125,136354475909272),(1127,9187564044875917402320),(1128,1121524408642306150),(1131,8855364976076042657834),(1134,936862535235272838),(1135,990912328907702387),(1136,127008761372807),(1140,126457662529566),(1142,1007646),(1145,136904298438801),(1146,62871780481794833929068586),(1148,113257147269167),(1150,128657893703713),(1152,8264573726324194410528),(1155,1121508467535921286),(1157,101709188038688),(1159,132505111175335),(1161,616566985868070227008803004448),(1164,981853444753539104),(1166,16108044399),(1168,1053965465556877359),(1172,8855446028775244693551),(1173,64878568759360),(1176,114905474924575),(1177,4612167936026263920666),(1178,14026547232),(1180,9187564045975428014112),(1185,129207784661199),(1186,1085496168627437740),(1188,4058765613814977445902),(1190,1121528813467697312),(1191,136347294523422),(1192,1085466478122246202),(1196,8486466158039661658246),(1197,15032860705),(1199,1008919572671488015),(1203,1121528813870309583),(1207,1085496718316396658),(1211,129207784136843),(1212,8892389116448727556303),(1214,1040455773166624934),(1215,292766964282294289),(1216,1085496718316494962),(1218,123159932805150),(1219,1080977167783157775),(1224,995357646566055968),(1225,1058472920723611762),(1227,5050916748228279694518374927654944),(1228,1058466323049865370),(1230,1080943079768596527),(1235,1121461185985126447),(1240,1013426478417297472),(1241,136904298430497),(1242,114363102093451),(1252,1080977169930641450),(1259,481918149437308975),(1263,120410617782426),(1269,8264934056631018258465),(1270,13826056343),(1272,72846488431801645016768544),(1282,68725986828317),(1283,4612217505312334897199),(1286,4501275802401184669725),(1287,8634067138824709456076),(1291,563012083009732682),(1293,1121528813870252208),(1299,481939042305957930),(1300,1085495067773632685),(1302,53332421378080),(1306,936862535235461264),(1308,309520676490623888115099762719),(1313,123159932780577),(1317,132506655146153),(1318,8855419019270698778656),(1321,127008760782983),(1324,1085496717980950733),(1331,4169432588351288246319),(1343,136904701657257),(1346,64878568538171),(1349,1121528813870227632),(1354,1121528814205984976),(1356,9187564042676491477199),(1357,8486466158589753508040),(1359,909415),(1366,8560329705974331457736),(1367,36876185511338519071940639),(1379,127558852665479),(1382,136354877857856),(1400,1085496168627699916),(1415,1080993118353596618),(1425,1080990368768385136),(1430,544757697290793403921059741836),(1434,132506856513737),(1443,4611978784841914384401),(1457,563016481593065532),(1458,62128917176352),(1462,1085496718383489169),(1465,1044962122311319758),(1468,130306826453197),(1478,1085496168627699915),(1481,1058460275534569670),(1488,120960977551507),(1498,1121528813870399654),(1513,129207784546474),(1514,355820107844632593),(1515,113259361722383),(1517,15033565217),(1519,131951865233435),(1523,123159665287320),(1524,113253993013263),(1527,98967590600734),(1537,126457662529583),(1542,562985691509030944),(1543,1085496716369961130),(1545,1058466873409249419),(1547,932325396946477086),(1550,1085466478122246174),(1560,119853277749278),(1566,128658296397888),(1571,927820696397815889),(1591,1085496168627699853),(1596,1121528812259319953),(1606,127001244287006),(1609,136904432885932),(1613,128658296397871),(1619,481918149437243418),(1620,35667112144807742734065689),(1626,117657945194519),(1627,1035926881885814886),(1629,1085495067438088337),(1634,4543799557155107736773363735101585),(1636,4612194984015730008111),(1643,1040445877024596103),(1645,1058466873409659027),(1647,131955220668463),(1649,37783396511001936975593504),(1651,981863890114289680),(1652,797205857883873312),(1654,1121530463808970936),(1655,562985691509096480),(1660,1085496717511073962),(1670,4612194960923368480800),(1671,1121528814205984849),(1675,1022376496222134319),(1676,37783101309053013278023727),(1688,8854941594276937990176),(1698,3947895998188370518033),(1699,8080601732130087682126),(1704,508942496047685664),(1710,136354877857822),(1724,15704481822),(1731,1080992560945946667),(1733,113253590360079),(1735,1053968764628787306),(1746,119856968982552),(1747,981883686357368922),(1749,927827291655610446),(1750,1080949679992873053),(1751,126458199507063),(1758,4612194984015662800913),(1762,119855089180699),(1776,128651182333995),(1779,1080990362393010288),(1781,37783396511001936975585312),(1786,1035945572509343772),(1793,119856432111632),(1803,3947959048583220944927),(1806,119857236893723),(1809,53332421328928),(1810,4612208489316584267835),(1813,1085493967993495686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387281 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x26c2043c5270255 0x2dc1a48323009a 0x64036804b009b 0x9e0208037004e) (w 0x2b340138c3d0915 0xa2013c019006e 0x9c00c8567153e 0x6400483aa806f)) (q (w 0x4cc05988208083 0xa4025ca9f0272 0xa60138019006e 0x2a7c013801f0081) (w 0x7e01380190ace 0x369201bc041004d 0xda020ce031072 0x5c00f80410096))) (q (q (w 0x4e409e80190052 0x50430c401f804e 0x1f0a014c027006e 0x1f8c00b80651072) (w 0x4f409c80370052 0x2a7c2b34029804e 0x1184028882c806f 0x7c01480370146)) (q (w 0x2a1200fc0270032 0x643a5800910ca 0x1dd454f8027003e 0x18da00cc019003e) (w 0x9e54a801f8a52 0x1f7c3d486070d1d 0x1d5414881ca8053 0xd8c0148361108e)))) (q (q (q (w 0x642d1812b004e 0x195c1ad8028806f 0xe741628a8b03fe 0x1202020c36305f6) (w 0xde00c805f006e 0x9c025c40110b5 0xdd400c85a30256 0x86a01bc019006e)) (q (w 0x1040448a1b121e 0x6401b84a1176a 0x112c3a080fc8083 0x1ea403c833880a3) (w 0x1e5c70b87c680cb 0x1b641ad406d8ea6 0x7fc01f806500da 0x13a426682c71436))) (q (q (w 0x12c00c80370942 0xdc25080410bce 0x12cc2fe40378032 0x1382020c1a30946) (w 0x12e21685bb04b6 0x12c1e18b2d00a1 0x7fc63788cf02be 0x10457882bf1436)) (q (w 0x9d42dd404b89d2 0x15d412c4051885a 0x33b44f683db00db 0x7b413b81af034a) (w 0xa4025840f00a2 0x13a4044827b1436 0xe92014c0190082 0x1040148363108e))))) (q (q (q (q (w 0x16ea014c019006e 0x7fc0f6842d1216 0x13a40448a1b09ca 0xa60148019006e) (w 0xd8c01f860b0019 0x6401b80410052 0xa60ed87c8801b 0x1d7a01bc71b0505)) (q (w 0x12e1b6880f0582 0x12c028c24b0f45 0x4743ef404b88e2 0x1d92051c7550127) (w 0x2d9401440b390fa 0x34051804b00a2 0x12e0a5874e8053 0x82a05cc647101d))) (q (q (w 0x11c402580b906da 0x36639984de8197 0x2e406c82430f51 0x1f3a059c0b30173) (w 0x32c059875301da 0x3600680290146 0xa600c805f093d 0x2ce02f85530eb5)) (q (w 0xb0405988c31001 0x962065c0190166 0x16e4309822907ee 0x18dc2368b6d0e56) (w 0x36645682d11c56 0x378403284bf144d 0x20043d48809007e 0xd8c06c8c4680cb)))) (q (q (q (w 0x19432b80d98802 0x388c323869704aa 0x19600c800d0196 0x19fa00fc01f0abd) (w 0x7fc103801f10b6 0x1d4c3e78401181a 0x32e02f8023007e 0x1c44023840f0d45)) (q (w 0x80c1008cef0f82 0xfc03c81c103f2 0x1f1c3a987cf0f2e 0x19400c800d0196) (w 0x3402f80650046 0x3ac01f40238032 0x11e02f875b0b42 0x304032cb651bcd))) (q (q (w 0x1a5a065c05f007e 0x3402380cb0f66 0x1f12023c0230032 0x3402f80470aa6) (w 0x9fc07540478032 0x32e3af8d8b0412 0x17c3ad804b007e 0x8c00680b90032)) (q (w 0x82413f4047808e 0x1f2401f80790072 0x17c3e284710f2e 0x3401180470032) (w 0x7fc42d801e8047 0x1f7c1488c0d01d2 0x3042d2812b0802 0x1d5400c805f007e)))))) (q (q (q (q (q (w 0x8c3cc800d0faa 0x168400287de808f 0x13f402387d90902 0x1f543aa801900be) (w 0x8c3df87d1001a 0xa44557803e800b 0x1efc3aa805f0fbe 0x8c00280190fae)) (q (w 0x362058398800b 0x10fc011c3150c6d 0xd9444b4047801a 0x11c2bd845b0d76) (w 0x1d9400c84e9084e 0x260400c805f0142 0x10e41b18b8c8173 0x13a41fa80e38686))) (q (q (w 0x13a425084cd001a 0xfc6c585e701d7 0x2e400c874f0942 0x13a4362848481db) (w 0x3e61b7865681eb 0x251207ec9510cea 0x3d428b80fd1452 0x13a405c80ed015a)) (q (w 0x211a05cc74f0032 0x12e00280b90096 0x2e64238363004d 0x2e401f807901d5) (w 0x64002805f0142 0x11c1b28d468173 0x7fc0f540eb89d2 0x3b63d482910b16)))) (q (q (q (w 0x33bc0ff825b08cd 0x3b405040fd981a 0x12c00c805f0172 0x110c36882108173) (w 0x2f7c6d6811681db 0x3dc2dc80368223 0x44404580810f1e 0x13bc27e805f01da)) (q (w 0x132425d88d10522 0x25dc587843e806f 0xdc47081790642 0x13fc01f403780e6) (w 0x6426b803706da 0x4442488c12806f 0x17c1b680730c96 0xdc423836509fa))) (q (q (w 0x1405c804b0032 0x1ce6d6857a806f 0x1cc04588e1028d 0x6427784a11182) (w 0x20600280b9006e 0xfc040836d09fd 0x2640fc408189ae 0x1fa46c3880f0d5a)) (q (w 0xd42045c0790e3a 0x103c045836d10c2 0xdc04084a1007e 0x28405c804b0032) (w 0x2e8201bc01900be 0x82c3d140238046 0x12c05c80370103 0x2de46878342806f))))) (q (q (q (q (w 0xeec01f863700f2 0x12444c880728117 0xc3422a40738032 0x22c039844f028e) (w 0x6400883bb0c3a 0x146418a85fc8023 0x1ce2518a7f0dfa 0x15cc5f3827319d9)) (q (w 0x38c28b8aad058a 0x13a401f807901ea 0x2660398b3500e6 0xaa205cc1090a6d) (w 0x7e410182010152 0x1fa44078d870522 0x26401f8b6500f2 0x4400c805f00e6))) (q (q (w 0x46002804b006e 0x145c59a89130589 0x1cc3d489970886 0x12c01b80110102) (w 0x62008c0050032 0x116c36540378166 0xcdc0d4404b8af6 0x3dc16286d1087e)) (q (w 0x7e434281ff194e 0x704148804b17aa 0x29642d08d8f1002 0x129c2058401058a) (w 0x17c240803f00f2 0x1400880370032 0x1f8400d8800806f 0x17c01b809e8037)))) (q (q (q (w 0x4403280110032 0xa400c805f0902 0x37c48340298022 0xde1dd86d513be) (w 0x206c50783370e7d 0x129435c857b0886 0xdbc33a8951003e 0x11541a1875f06c6)) (q (w 0x1d6c04383bb0c26 0x362032c07900be 0x2061b1801f19d2 0xa0c14382911bc1) (w 0x20425284f70446 0x206a040c3bb00be 0xff423282c7026e 0x4243c780878c6e))) (q (q (w 0xdc07b8081022a 0xeec06e84550686 0x32da03cc06500f2 0x13cc2b088ad0432) (w 0xd8c2d284630da2 0xa0c0bd801a8103 0xaa42c581bb0342 0x10f407b809f850a)) (q (w 0x1c5c3f086130102 0x169432b836f0d0a 0x13cc0f340818522 0x3441f740a98da2) (w 0x1c5c00d80ff059a 0x2041d0809f0b4a 0x2c8c6d782910096 0x195c3f0871706da))))))) (q (q (q (q (q (q (w 0x4ac032805f0b4a 0xfc02f80c100f2 0x1401480110032 0x19606e80368037) (w 0x7040ff801f0f41 0x1d3c02f82850b16 0x3dc4bf867b10b6 0xfc3d4829100ca)) (q (w 0x6402884010e9e 0x1961a0812a80a3 0xa400d879f00a2 0x64002805f0022) (w 0x155c649855a8023 0x25dc2ef8027181e 0x8c44e804f0642 0x34274804706ca))) (q (q (w 0x9e27c8bb48037 0x6c3eb84a10382 0x64002803f12be 0x1d5404980110eaa) (w 0x6402f80a10022 0x4400c805f1062 0x216c36885168037 0x7fc3408a1b0c12)) (q (w 0x257c0e081f917aa 0x1e643ef803f0226 0x1f5a014c0730fae 0xa43ec8073026a) (w 0x7c3eb40298eaa 0xa1460681c103fe 0xdc07b80e910b6 0xa4402f80dd0802)))) (q (q (q (w 0x6c014803f0fbe 0x443aa8019000a 0xa43ea805f00ca 0x4400c80050036) (w 0x112002c0110146 0x10040f9401182e2 0xd5c27b401b8976 0x4642f14015802a)) (q (w 0x104315401f92f2 0xa8c3684029807e 0x13e0ff8550808b 0x19d2028c7450eb9) (w 0x102c00d40659b7a 0xc6c00e833280f3 0x7443d83328103 0x27e47484808127))) (q (q (w 0x202051c3030c79 0x4aa030c31b00c2 0x343437c40818012 0x1fac01040b38de6) (w 0x343451c87c88043 0x3661b1887c81a3 0x37e3b7811b0ed9 0x19e2a380670ee9)) (q (w 0x336a071c6d90dcd 0x1436e4045808a 0x1d7a076c95b0e96 0x11244cb40f5853e) (w 0x1d3c2a480ec81ff 0x446068834a81db 0x3c15885ed0589 0x44e00c894e801f))))) (q (q (q (q (w 0x9840378371069d 0x2024347806f8442 0x45e16982c4822b 0x2c6077876b0161) (w 0x1dac1db83550875 0x5c40b58bb481df 0x1d942e087528237 0xee406a411d834e)) (q (w 0xcc4066866e8243 0x16540e186930e7a 0x33600c86df0dee 0x1a4c10381d50cdd) (w 0x1ad414781430b16 0x1bdc01f8389019a 0x33600c86df0dba 0xfc6ae85590ddd))) (q (q (w 0x110c21241338032 0xa4436c8b630dce 0x1b7c36d86e90df2 0x6409986f70dba) (w 0xe2413c86f8826b 0x1b6c38c829f0de6 0x1bdc36e86df0062 0x4de00c803f0266)) (q (w 0x2d8c275808d1861 0x4d437c8ac70522 0xa7c37981370dd2 0x4cc01f86db0e32) (w 0xc436f86dd0dee 0xa64008408d8032 0x3cc1b1884f19ae 0x87c2b8401185b6)))) (q (q (q (w 0x305c1be8a3511ba 0x4437482af09aa 0x166c45c82db10de 0x150c01886f70902) (w 0x150c3fb40118de2 0x6401f808d0de2 0x1be46188dea81e7 0x3cc2cd88b90076)) (q (w 0x4cc36e86df0dee 0x334374403b8032 0xfc04680110076 0x4600c86df0266) (w 0x4400488b90625 0x389201dc0190062 0x15c37386f90226 0x1b742d88bdb0dd2))) (q (q (w 0x4cc36d80110dbe 0x15e00c803b0de6 0xe2424d810d0df1 0x1b6c01d86f300ae) (w 0x1b7c36e86f70266 0xee008812d0032 0xfc01d87450de1 0xc400880091172)) (q (w 0x168401c40118032 0x4402f875f0eb6 0x154c3ba4031807e 0x20b4008805f0073) (w 0x15e41687f68077 0x15c6f385a10489 0xc6018803b007e 0x1d2c3af89a70021)))))) (q (q (q (q (q (w 0x281435d403b807e 0xac2138391112e 0x2932046c74b0022 0x23448c40cd80f6) (w 0x1d9401d85a50256 0x236018875b0eaa 0xcec1ae8d51016d 0x2664083823908e6)) (q (w 0x5e411683c10242 0x7418d80bf028e 0x2de008802b007e 0x1dfc3b680430049) (w 0x17c36f876f0902 0x191c3e440438022 0x42079c7d9101e 0x15c012810d8c6e))) (q (q (w 0x44e0468031016e 0x185434785030a29 0x48618882bf106e 0x146c0fd84bd0aa1) (w 0x1a40fc81b90a2a 0xc4437c88010242 0x15c1048c0d0412 0x2dc01f882d0086)) (q (w 0x44e0898031011a 0x10c08980f30de5 0x20b4018808d016e 0xee2d1803a8087) (w 0x51c192853d0141 0xfc00e831b017e 0x10c008802b00be 0xb6c06c8b92811b)))) (q (q (q (w 0x1db40e685db0c6e 0x10c008876f0efe 0x14bc03f40b7811a 0x18dc03c8311019a) (w 0xac3aa803b0256 0xee04680430022 0x33601f80d10639 0x162c14481230471)) (q (w 0xcfc03f815f0092 0xc445c9852f064a 0x103c03c82db0c6e 0x82406685a30256) (w 0x44015803f0a7a 0xec05b808d0086 0x203c16087c88093 0x2dc04680490fb2))) (q (q (w 0x2dc01d80b30076 0x5bc382403b807e 0x1464188831f0c6e 0x29fc39d86fd001e) (w 0x10c01d84a31326 0x1af201dc0110056 0x1dca021c67711e6 0x4402b8049880e)) (q (w 0x1694095408d8076 0x124c0ae83b3053e 0x2fc0a3817108be 0x250c00e831b009a) (w 0x44015805f007e 0x10a026c08d0076 0x101c012404380d6 0x1d2c3b6892b011b))))) (q (q (q (q (w 0x134416803b0022 0x1f603e875e816f 0x1f405fc40704a9 0x2dc02680110076) (w 0x1f4046805680fb 0x136008803b009a 0x4ac02bc5a30399 0x18203ec011080e)) (q (w 0xac03e8061817a 0x1f6026803b0022 0x186008802b00c1 0x168c02f80f5007d) (w 0x23600884070256 0x1f404681110165 0x4ac02f803f0b46 0x1340308011080e))) (q (q (w 0x13403081830076 0x2e4c162403b8076 0x105401a82e910ae 0x14840c280d3098a) (w 0x2f6c2d880090056 0x5c201ac37904e6 0xac4a1801d008a 0x24a2022c0110b62)) (q (w 0x168c02f803f0282 0x44040804500ae 0x281c374404d8076 0x168c167804d0de6) (w 0x1145218081007e 0x8340c2404d8076 0x128c53f873b001e 0xac01a8045009a)))) (q (q (q (w 0x3e01d80090022 0x3c022c0211365 0xdd2007c0110076 0xee008800f123a) (w 0x226a026c91d0fed 0x741138147053e 0xfc008802b00be 0x14c3204057894a)) (q (w 0xac00e8053844e 0xc400784a50022 0x6fc102817480c3 0x1f60c7894903ee) (w 0x1d2c3f980ab0a59 0xa54149807d0eda 0x1dfc28e84490b02 0x4ac437889b007a))) (q (q (w 0x10643b7876d0b4a 0x1dc43bc87750eee 0xac02f874b0e06 0x18401f891d0022) (w 0x2360078031009a 0x2ae33484c10a0d 0x1fca05bcc0d1011 0xddc0bf8445074e)) (q (w 0x12f40c6861114ce 0x2ac334807d0a3e 0x7043fa8729007a 0x162c145828d0412) (w 0x343401f82090f9e 0x2474008802b054e 0x2404122886f007e 0xfc1048255016e)))))))) (q (q (q (q (q (q (q (w 0x134030808d054a 0x329a018c00f0062 0x200c115880f0522 0x23415280311b0e) (w 0x3c01f804d00c2 0x1b7405986de8063 0xc601f8031007b 0x25f4034818b1291)) (q (w 0xfc25085db00f2 0x1863bb874b0022 0xac00e80851135 0x1f4516876c80fb) (w 0x1ddc3b7803b00c2 0x2474008874b0ef2 0xee018803f001e 0x6c0c580690591))) (q (q (w 0x168c39d812b12fa 0xfc48e80110942 0x3c018803b009a 0x176418286228037) (w 0x153c3b28583142e 0x8b411383c1093a 0xac02f801d0e02 0x1ec38040618022)) (q (w 0x4ac03281c500f2 0x1d54030811d0eca 0x3c008802b0eba 0x18601f801b0062) (w 0x1960b8816f08fd 0x1e616d89350531 0x1a4035860f039d 0x163c05b81c103f2)))) (q (q (q (w 0xa9c11683c10a9e 0x2474008802b003a 0x371203ec03f0412 0x24d44da40859a1a) (w 0x1641e283dd024a 0xd7c02d811680b3 0x4406a808d90ae 0x1a3c22180590ba2)) (q (w 0x1ac14482390af6 0x1e40fc858b00d2 0x7044808085181a 0xac02f80b7054e) (w 0xfc104891d0022 0xec00d806100fa 0x5fa02cc00f0062 0x5d422384450192))) (q (q (w 0xa2c146857b000e 0x1f3c03a8071037e 0x7e42c587290fea 0x5240e08901181a) (w 0x18403e8059014e 0xfc007891d0412 0x1e00d803b0062 0x6e00e80910f91)) (q (w 0x203c00d81310c95 0xac01d80070fb2 0x1e01f803d0022 0x4402f84070141) (w 0x6e003800f123a 0xac00e805300ad 0x3c252801b0022 0x1c05f804c8063))))) (q (q (q (q (w 0xc60188011001e 0x4201dc2391aa1 0x14e02f83b1080e 0x15e00886710125) (w 0x5ac00a85b504b1 0x15c0b8806502de 0x105c015801d112a 0x43a940158022)) (q (w 0x101c095800f009a 0x6c01880150022 0xb40214001800e 0x1dfc026876d033a) (w 0x12ec007803f0eee 0x5400884070256 0x4003801b0062 0x8e4479868e8087))) (q (q (w 0xfc404858b1a8a 0x1c0078c0d0022 0xfc02182090002 0x267447986ce809b) (w 0x1f244078c0d005a 0x4021804d0902 0xc4203812b002a 0x2474008805f0036)) (q (w 0xf4003803f001e 0x20cc0404001807e 0x17c007891d000f 0x72200ac0010022) (w 0x43a00dc081123a 0x2ba016c379003a 0x206403184cb032e 0x331420e82c510ae)))) (q (q (q (w 0x34c061841504b2 0x4b40078185045a 0xb41bc827317b6 0xc6008802b0002) (w 0xc403d84150119 0x44000837917b6 0xb452181050c2e 0x256c47e80150036)) (q (w 0x44015805f007e 0x840008095001e 0x6e0008011012a 0xb437881870de5) (w 0x4400a802b0b62 0x6c36e800f0002 0x60088001008a 0x1d4c3b2854708b1))) (q (q (w 0x129c01f89430eb6 0x20042a388c2801f 0x129c01f89430f9e 0x1f540c887c4802b) (w 0xe414887f70b42 0x250c007801500ce 0x129c008805f007e 0x3c64d8374801f)) (q (w 0x256200ac011007e 0xe341bf807f0c6e 0x2d1c342401b8056 0xc142e280219002) (w 0x6e0e0838d0036 0xc3c02580a90015 0x1dd4320863706fe 0x1dcc3ad88010faa)))))) (q (q (q (q (q (w 0xac00e80150b42 0x11da005c0010022 0x363c3ad88011092 0x2c01c80150b42) (w 0x17c01f800f1936 0x14401f400b8022 0x1fda007c01100be 0x564b3812b0b46)) (q (w 0x91c062402d8022 0x3bc0448c6f03da 0x265c22d86cd020e 0x150c49087771012) (w 0x5ac1cc800f005a 0x2ed453f873b099a 0xac00f801d0942 0x259c09585a309d2))) (q (q (w 0x44000803f0016 0x1d5465a8102803f 0x5400540318256 0x1dfa00ac0110002) (w 0x24d4184403981be 0x259c095854d0fbe 0x180465d40438022 0x4a414887510cfe)) (q (w 0xc400a80390086 0x168c27488550232 0xfc00589670256 0x5600f80110002) (w 0xc62a181630f8d 0x7c00a800f005a 0x2c4b3812b0b46 0x2e000803f0022)))) (q (q (q (w 0x151c3fb863704a9 0x53c2f1803f0eb6 0x1fda007c0010022 0x53c2f1810d04aa) (w 0x19c40040158002 0x178c00780150a8e 0x3e000803f029e 0x5625281550161)) (q (w 0x44007800b054a 0x3c070401f8002 0x16c347402d807e 0x1dfc44c88091a8a) (w 0x16c09f86768073 0xe43b7876d1136 0x94437863706fe 0x3c00a801f005a))) (q (q (w 0x4401580010016 0x7fc4174043807e 0x70402d842f0cfe 0xafc3e387131b4e) (w 0x16c02a404b86fe 0xa441bf88430cc6 0x103c15083e6809b 0x12c02e805b02fa)) (q (w 0x3dc08280fb0e26 0xdfc01c8043009a 0xb4012886f0c6e 0x326c00a88b5003e) (w 0xfc008802b001e 0x2a52007c00b0002 0x163c317876b16f2 0x46c11683c10a9e))))) (q (q (q (q (w 0x1fda00fc02b003a 0x25bc00f82a50062 0x44007803f0016 0x2e341ae40318002) (w 0x35140348ce7071a 0x1f7c3e7819d0af6 0xa940a4803f0efe 0x10e36c876c8073)) (q (w 0x24c4578404b8ede 0x2c4b7801f0f7e 0x3c000801109d2 0x7fc5c688f4809b) (w 0x1462748a8b06fe 0x1341c680ff01d1 0x12c148805115e2 0x17bc0a481c10072))) (q (q (w 0x25bc00f82a50062 0x2c00784bb09d2 0x2e0088001007e 0x38a007c0e30df1) (w 0x437c814f0bc6 0x27c2018c00b0dd2 0x3c00e86f90036 0x402f84ad0a36)) (q (w 0x1bbc37486df0022 0xfc01886f10382 0x38a007c00b0dba 0xc400786f9002a) (w 0x2c37480110002 0x5607e86f8801f 0x3fc37c401b8dbe 0x6c36d801f0dce)))) (q (q (q (w 0x1b7436f86e9001e 0x2e00080110016 0x16fa007c08f0435 0xb200dc4070232) (w 0x76008800b0092 0x148c278800f1299 0x286c5c684850942 0x7427483450d42)) (q (w 0x400583890022 0x400d8010801f 0x326c54c80528037 0x2c008803f0036) (w 0x16ac036401b8002 0x9c40ca865f00fe 0x7b44a6808f1496 0x9042df83370c2a))) (q (q (w 0x286c20880ad0836 0x259c1a28417152a 0xac007801b09d2 0x400583890022) (w 0xc141c28a9a8017 0x3e25685c50a36 0x16c45680130309 0x3c3728415116a)) (q (w 0x159c01a88fd0382 0xe341bc80090056 0x49a007cbdb18f2 0x7b41268063048e) (w 0x107467682410dca 0x31e400784e90112 0x2f6c4ad8273071a 0xfc02f83790b62))))))) (q (q (q (q (q (q (w 0x2c09680110002 0x6008800b008a 0x2d94371400b81ca 0x2c00286f30dd2) (w 0x2e000803f19be 0x3e00084970e9d 0xa7a008c00107b1 0x1eb436f86f3095e)) (q (w 0x44009c03f0032 0x4600580130092 0x4e01f80190079 0x440f801b86ea) (w 0x7e00c8d5c803b 0x1dd4015c5a50175 0x32a018c01f005b 0x1d3c3ad867506e2))) (q (q (w 0xfc000881f0ebe 0x4ac2d2827c806b 0x23cc11b8035080e 0x74018801f0bd2) (w 0x1d6a01ac00b007e 0x2c00e801f0056 0xe625c8df48057 0x2c8c5ef80b5101d)) (q (w 0x74008800b080a 0xc401d802b006a 0xd4005803f003a 0x7c016800a8023) (w 0xe4591402d803a 0xfc005840711e6 0x7400f802d0056 0x6cc13f80208063)))) (q (q (q (w 0x7c016802b103e 0xc45eb8237003a 0xac6988001007e 0xfc0188237005a) (w 0x74008802b004a 0x12bc36d8d788023 0x19d4037875c803b 0xfc66f801a8043)) (q (w 0x4c067801b8002 0x1cc0c140258016 0x8e46a8833c8057 0x94015801b0bd2) (w 0x2c0088013007e 0xb6005801311e6 0xc6000841911ad 0x4007882f0cf5))) (q (q (w 0x452010c021001f 0x17bc0078021181a 0x8dc5eb80310956 0x6c2f78001005a) (w 0x4c01f80250056 0x1db2007c00b0022 0x1d2c36f8be90136 0x10144eb40218002)) (q (w 0x80410188f30006 0x7e40fe89c90cd6 0x168c0158d871006 0x101c20d812b0d5a) (w 0x17bc00884bb0016 0x1de43f480130036 0x3c01f89870ebe 0x22e405240038002))))) (q (q (q (q (w 0x1b7445d80030012 0x2e00c86df0002 0x440f81c90101 0x3e001800b00be) (w 0x3c008c8f31365 0x532007c0030016 0x2c009cbdb0836 0x14ec003401b8006)) (q (w 0x2c1f8805f1156 0x1da012c0030002 0x7bc41f8511038e 0x128c0d18bd314fe) (w 0xae096800100e6 0x290c11380b90309 0x22ac6648d19093a 0xb3c4ad85b10002))) (q (q (w 0x27aa016c00311fa 0x2ab452984d7009e 0x4455853b0012 0xde401785b100c6) (w 0x147468b895a8063 0xc16783f111fa 0x23f428e802d0062 0x105416280630056)) (q (w 0xfc01282cf083a 0xfc400783790b62 0x4400d80030016 0xe001800b0036) (w 0x27a003c05f000d 0x23b40008019003e 0x77c37b400b8032 0x3e00c80010dc6)))) (q (q (q (w 0x110c4c283bb0201 0x120414888b919c6 0x1b7c36e86f70df2 0x4600080190e2a) (w 0x2c2ca800f0db6 0x85a007c0030032 0xbc04b8bef06d6 0xcc00e800f01ae)) (q (w 0xc2ca86e90016 0x42007c0190dee 0x1bdc008c59b0e32 0x152424088b90146) (w 0x7400086e3007e 0x6e00c80030016 0x66446582f5025d 0x28c00d801f8c3a))) (q (q (w 0xfc2a484811172 0xc007800b003a 0x3e00080190dc6 0x1b8c2a480110901) (w 0xfc37b801d0002 0x6400781570016 0x152424088b9003e 0x55c005801d007e)) (q (w 0x64371800f02a6 0x3e4374400f8002 0x64000866f0dc6 0x16540e1873c8023) (w 0x1b7c001803f0022 0x3e00c800f0cde 0x1b8a008c1c31049 0x6e00080190182)))))) (q (q (q (q (q (w 0xa1407b86d51c39 0x22e464680db0382 0xa3c37b801b0b36 0x7436e86df0d6a) (w 0xfc00580110032 0x1b7c36e800f0d6a 0x23b4060400b8032 0x2445c80010dc6)) (q (w 0x2e00c803f0016 0x8f2002c0010009 0x103c095400f80be 0x1da43ba800f0b4a) (w 0x106c0008c03000a 0x2a007c00b007e 0x41e6401186ea 0x42417780868033))) (q (q (w 0x20c3bb401b8776 0x6c35e810b1266 0x1da43a5803701ee 0x642d0877f01ba) (w 0x14001877500be 0x2c000803f1806 0x143b7877f0086 0x66000803f1806)) (q (w 0x6409585a51951 0x1da43b7869b0eea 0xfc601800f000a 0x101c005400f8002) (w 0x2d1c6d74019801e 0x1d6c00588f30d0a 0x3c00885a50eea 0x4ac01f80011806)))) (q (q (q (w 0x33e42df401b8032 0x28340dc81c10ff2 0x17c00d8df50472 0x16943ad80030016) (w 0x4601800f0022 0x95400c812b007e 0xfc60180190022 0x103c349400f8002)) (q (w 0x1bac36b809c8023 0x1b7c36e86e90df2 0xfc00880010dc6 0x2c203800b001e) (w 0x2c32283748023 0x3c008800111d2 0x4600081e4801f 0xd0c08d85df118d))) (q (q (w 0x21f43b68023008e 0x94c1b28a9506c6 0x447c876909d2 0x442ed800d0efe) (w 0x1064013400d8006 0x2fa447c800d0942 0x3c01f80030ede 0x24e2006c0010016)) (q (w 0x3ac2f388df0a1a 0x1ea44cb8dab0886 0x18ac07885490f32 0xfc076800d000a) (w 0xc007800b0002 0xc0208020801b 0x22c04c40118976 0x143b4876f0022))))) (q (q (q (q (w 0x4006803f0052 0x16007800b0006 0x1282006c00b080e 0x400685e70dda) (w 0xc007800b09d2 0x27b412c400d800a 0x33b40d281af0aea 0x2dcc056826d03da)) (q (w 0x104407387b1080e 0x13a40008005001a 0x16001800f0016 0x2c00780150005) (w 0x3600286df0dba 0xf7c28b80ff0dcd 0x286c1cd885b0dd2 0x1be45ea866f183a))) (q (q (w 0x1b6c056803f0382 0x1b7c371800d191a 0x400780050dba 0x2a002c00b0006) (w 0xfc6018005000e 0x18c09340078002 0xe643728247018e 0x16c4139841d107a)) (q (w 0x13a4002812d06f2 0x1bb40058003000e 0x2400085e70942 0x1c00584e9000a) (w 0xcc0f640078006 0x159a004c0ad023e 0x22ac1bc80090a4e 0x4c003801704d6)))) (q (w 0x17c002812d0102 0x180010016 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  intro h91 h95 h97 h108 h126 h143
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4157 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1184,(R u108 Z2252 108),(R u63 Z3270 63)⟩,⟨(R (R Z350 u79 79) u87 87),(R (R Z1469 u31 31) u157 157),(R u63 Z2398 63),Z3909⟩,⟨Z632,(R u108 (R u98 Z1840 98) 108),Z2710,(R Z3986 u93 93)⟩,⟨(R u82 Z909 82),Z2041,(R (R Z2964 u123 123) u125 125),Z4079⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1233 u87 87) u96 96),(R u108 Z2271 108),Z3498⟩,⟨Z403,(R (R (R Z1548 u93 93) u96 96) u126 126),Z2512,Z3929⟩,⟨Z720,Z1898,Z2767,Z4011⟩,⟨(R u18 Z981 18),Z2064,(R u63 Z3029 63),Z4109⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3649⟩,⟨Z455,(R u98 Z1740 98),Z2609,Z3949⟩,⟨Z787,(R u98 Z1948 98),(R u63 Z2820 63),(R Z4029 u87 87)⟩,⟨Z1038,Z2109,(R u63 Z3127 63),Z4125⟩⟩,⟨⟨Z287,Z1411,Z2359,Z3849⟩,⟨(R Z560 u79 79),Z1792,Z2665,(R Z3967 u79 79)⟩,⟨Z830,(R (R Z2010 u111 111) u119 119),(R (R Z2910 u119 119) u128 128),(R Z4062 u93 93)⟩,⟨(R u82 Z1107 82),(R u108 (R u98 Z2157 98) 108),(R u63 Z3232 63),Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4161 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1191,(R u108 Z2256 108),(R u63 Z3274 63)⟩,⟨(R Z374 u136 136),Z1500,Z2435,Z3914⟩,⟨Z653,Z1874,(R Z2724 u181 181),Z3993⟩,⟨(R u82 (R Z916 u66 66) 82),Z2045,Z2978,Z4091⟩⟩,⟨⟨Z139,(R u91 Z1265 91),Z2282,Z3553⟩,⟨(R u1 Z423 1),(R (R Z1629 u31 31) u160 160),(R Z2539 u97 97),Z3934⟩,⟨Z726,(R Z1904 u97 97),Z2782,(R Z4015 u126 126)⟩,⟨(R u82 Z1000 82),Z2076,Z3071,(R Z4113 u126 126)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),Z2332,Z3756⟩,⟨Z498,Z1751,Z2624,Z3954⟩,⟨Z792,Z1958,(R u63 Z2826 63),(R (R Z4033 u87 87) u126 126)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z2115 u97 97),(R u63 Z3137 63),Z4129⟩⟩,⟨⟨Z300,(R Z1418 u27 27),Z2370,Z3868⟩,⟨(R u108 Z595 108),(R Z1796 u97 97),Z2678,(R Z3972 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2016,Z2922,(R Z4067 u96 96)⟩,⟨(R u82 Z1114 82),(R u98 Z2163 98),(R u63 Z3237 63),Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4165,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1199,(R u108 Z2261 108),Z3328⟩,⟨Z392,Z1504,(R (R Z2460 u44 44) u176 176),Z3918⟩,⟨(R (R Z670 u79 79) u93 93),Z1881,(R (R Z2747 u119 119) u125 125),Z3997⟩,⟨(R Z941 u27 27),Z2052,Z2995,Z4099⟩⟩,⟨⟨Z175,Z1288,(R Z2300 u173 173),Z3602⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3938⟩,⟨Z779,(R u34 Z1924 34),(R Z2800 u126 126),(R Z4020 u87 87)⟩,⟨(R u82 Z1010 82),Z2093,(R (R Z3096 u44 44) u188 188),Z4117⟩⟩,⟨⟨(R u65 Z238 65),(R u95 (R u91 Z1372 91) 95),Z2339,Z3799⟩,⟨Z530,Z1777,(R Z2644 u123 123),Z3958⟩,⟨Z797,(R Z1983 u167 167),(R Z2881 u184 184),(R Z4054 u93 93)⟩,⟨Z1076,(R u34 Z2134 34),Z3185,Z4133⟩⟩,⟨⟨Z314,(R u91 Z1429 91),(R Z2380 u126 126),Z3899⟩,⟨(R u108 Z610 108),(R u34 Z1811 34),Z2682,(R Z3976 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2021,(R Z2935 u185 185),(R Z4071 u96 96)⟩,⟨(R u82 Z1121 82),(R (R Z2193 u44 44) u171 171),(R u63 Z3242 63),Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1227,(R u108 Z2267 108),Z3491⟩,⟨Z399,Z1513,(R u108 Z2479 108),(R Z3924 u93 93)⟩,⟨Z699,Z1888,(R (R Z2752 u119 119) u125 125),Z4006⟩,⟨(R u91 Z963 91),Z2056,(R Z3017 u126 126),Z4105⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3633⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),(R Z3943 u87 87)⟩,⟨Z783,(R u98 Z1938 98),(R u63 Z2811 63),(R Z4025 u87 87)⟩,⟨Z1023,Z2100,(R u108 Z3117 108),Z4121⟩⟩,⟨⟨Z275,(R (R u91 Z1391 91) u123 123),Z2344,Z3818⟩,⟨Z547,Z1782,Z2652,(R Z3962 u79 79)⟩,⟨Z821,(R (R Z2005 u111 111) u119 119),(R (R Z2906 u119 119) u128 128),(R Z4058 u93 93)⟩,⟨(R u18 Z1089 18),(R u98 Z2148 98),(R Z3198 u190 190),Z4137⟩⟩,⟨⟨Z320,(R Z1446 u96 96),(R u63 Z2390 63),Z3904⟩,⟨Z621,(R u98 Z1829 98),Z2697,(R (R Z3980 u79 79) u126 126)⟩,⟨(R u82 Z902 82),Z2029,Z2958,(R Z4075 u96 96)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u108 Z2205 108),(R u63 Z3266 63),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4158,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1187,(R u108 Z2253 108),(R u63 Z3271 63)⟩,⟨(R (R Z351 u79 79) u87 87),(R (R Z1470 u31 31) u157 157),(R u63 Z2399 63),Z3911⟩,⟨Z633,(R u98 Z1841 98),Z2716,(R Z3987 u96 96)⟩,⟨(R u82 Z910 82),Z2042,Z2965,Z4081⟩⟩,⟨⟨(R u65 Z128 65),Z1235,(R u108 Z2273 108),Z3500⟩,⟨Z404,Z1617,Z2525,Z3930⟩,⟨Z721,(R Z1900 u97 97),Z2768,Z4012⟩,⟨(R u18 Z985 18),Z2065,(R u63 Z3030 63),Z4110⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1319 82),Z2329,Z3661⟩,⟨Z486,(R u98 Z1742 98),(R Z2615 u179 179),Z3950⟩,⟨Z789,(R u98 Z1949 98),(R u63 Z2821 63),(R Z4030 u87 87)⟩,⟨Z1046,(R Z2111 u97 97),(R u63 Z3128 63),Z4126⟩⟩,⟨⟨Z288,Z1412,Z2362,Z3854⟩,⟨Z565,(R Z1793 u97 97),Z2666,(R Z3969 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,(R Z2911 u128 128),(R Z4063 u93 93)⟩,⟨(R u82 Z1108 82),(R u108 (R u98 Z2158 98) 108),(R u63 Z3233 63),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4162,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,(R u108 Z2257 108),Z3317⟩,⟨(R Z378 u136 136),Z1501,(R (R Z2456 u44 44) u176 176),Z3915⟩,⟨(R (R Z665 u79 79) u93 93),Z1875,(R Z2726 u181 181),Z3994⟩,⟨Z917,Z2046,Z2989,Z4093⟩⟩,⟨⟨Z146,Z1271,Z2284,Z3561⟩,⟨(R u1 Z426 1),(R (R Z1630 u31 31) u160 160),(R u34 (R u18 Z2551 18) 34),Z3935⟩,⟨Z739,Z1905,Z2783,(R Z4016 u126 126)⟩,⟨(R u82 Z1007 82),Z2077,Z3075,Z4114⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),Z2333,Z3765⟩,⟨(R Z509 u66 66),Z1763,Z2636,Z3955⟩,⟨Z793,Z1961,Z2829,(R (R Z4050 u93 93) u96 96)⟩,⟨(R (R Z1071 u87 87) u93 93),(R Z2116 u97 97),(R u63 Z3138 63),Z4130⟩⟩,⟨⟨Z308,(R u91 Z1423 91),(R Z2376 u126 126),Z3895⟩,⟨(R u108 Z598 108),Z1799,Z2679,(R Z3973 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2017,Z2928,(R Z4068 u96 96)⟩,⟨(R u82 Z1115 82),Z2170,(R u63 Z3238 63),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4166 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1200,(R u108 Z2262 108),Z3378⟩,⟨Z393,Z1507,(R u108 Z2472 108),(R Z3919 u79 79)⟩,⟨Z671,Z1882,(R (R Z2748 u119 119) u125 125),Z3998⟩,⟨(R u91 Z951 91),Z2053,Z3001,(R Z4101 u126 126)⟩⟩,⟨⟨Z184,(R u18 Z1290 18),(R Z2302 u173 173),Z3603⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),(R Z3939 u126 126)⟩,⟨Z780,(R u98 Z1932 98),(R Z2804 u126 126),(R Z4022 u87 87)⟩,⟨(R u82 Z1011 82),Z2094,(R u108 Z3111 108),Z4118⟩⟩,⟨⟨(R u65 Z239 65),(R u95 (R u91 Z1378 91) 95),Z2341,Z3800⟩,⟨(R u91 Z541 91),Z1778,(R (R Z2645 u119 119) u123 123),Z3959⟩,⟨Z814,(R Z1984 u167 167),(R Z2883 u184 184),(R Z4055 u93 93)⟩,⟨(R u18 Z1077 18),(R u34 Z2135 34),Z3186,Z4134⟩⟩,⟨⟨Z315,(R u91 Z1430 91),(R Z2381 u126 126),(R Z3900 u87 87)⟩,⟨(R u108 Z611 108),(R u98 Z1826 98),Z2690,(R Z3977 u79 79)⟩,⟨(R u18 Z890 18),Z2025,Z2946,(R Z4072 u96 96)⟩,⟨Z1126,(R (R Z2195 u44 44) u171 171),(R u63 Z3244 63),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1229 u87 87) u96 96),(R u108 Z2268 108),Z3493⟩,⟨Z400,Z1515,(R (R Z2485 u111 111) u128 128),(R Z3925 u96 96)⟩,⟨Z707,Z1892,Z2753,Z4008⟩,⟨(R Z966 u87 87),Z2057,(R u63 Z3019 63),Z4106⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z1303 18),(R Z2324 u111 111),Z3637⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),Z2594,(R Z3945 u93 93)⟩,⟨Z784,(R u98 Z1942 98),(R u63 Z2814 63),(R Z4026 u87 87)⟩,⟨Z1025,Z2102,(R (R Z3119 u123 123) u128 128),Z4122⟩⟩,⟨⟨Z277,Z1394,Z2345,Z3823⟩,⟨(R u91 Z548 91),Z1789,Z2653,(R (R Z3963 u79 79) u87 87)⟩,⟨(R (R Z824 u79 79) u96 96),(R Z2006 u111 111),(R (R Z2907 u119 119) u128 128),(R Z4059 u93 93)⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),(R Z3199 u190 190),Z4138⟩⟩,⟨⟨Z330,Z1453,(R u63 Z2392 63),Z3906⟩,⟨Z622,(R u108 (R u98 Z1836 98) 108),Z2699,(R Z3981 u87 87)⟩,⟨(R u82 Z903 82),Z2031,(R (R Z2959 u123 123) u125 125),(R Z4076 u96 96)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2211,(R u63 Z3267 63),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4159,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1189,(R u108 Z2254 108),(R u63 Z3272 63)⟩,⟨(R (R Z352 u79 79) u87 87),(R (R Z1471 u31 31) u157 157),(R u63 Z2401 63),Z3912⟩,⟨Z634,Z1852,(R Z2721 u181 181),(R Z3988 u96 96)⟩,⟨(R u82 Z912 82),Z2043,Z2966,Z4083⟩⟩,⟨⟨(R u65 Z129 65),Z1242,(R u108 Z2275 108),Z3517⟩,⟨Z405,Z1623,(R Z2537 u97 97),Z3931⟩,⟨Z722,(R Z1901 u97 97),Z2776,Z4013⟩,⟨(R u82 Z997 82),Z2068,(R u63 Z3035 63),Z4111⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1323 82),Z2330,Z3670⟩,⟨Z491,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2616 u179 179),Z3951⟩,⟨Z790,(R u98 Z1950 98),(R u63 Z2823 63),(R Z4031 u87 87)⟩,⟨Z1048,(R Z2112 u97 97),(R u63 Z3135 63),Z4127⟩⟩,⟨⟨Z293,Z1413,Z2364,Z3856⟩,⟨(R (R Z588 u44 44) u140 140),(R Z1794 u97 97),Z2670,(R Z3970 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2013,Z2912,(R (R Z4064 u93 93) u126 126)⟩,⟨(R u82 Z1109 82),(R u98 Z2160 98),(R u63 Z3234 63),Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1196,(R u108 Z2258 108),Z3325⟩,⟨Z385,Z1502,(R (R Z2458 u44 44) u176 176),Z3916⟩,⟨(R (R Z667 u79 79) u93 93),Z1877,Z2732,Z3995⟩,⟨Z924,Z2047,Z2990,Z4095⟩⟩,⟨⟨Z161,(R u91 Z1277 91),(R Z2297 u173 173),Z3582⟩,⟨(R u65 Z434 65),(R (R Z1631 u31 31) u160 160),(R u34 (R u18 Z2557 18) 34),Z3936⟩,⟨Z777,(R u34 Z1916 34),Z2789,(R (R Z4018 u87 87) u93 93)⟩,⟨(R u82 Z1008 82),Z2089,(R (R Z3092 u44 44) u188 188),Z4115⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1334 82),Z2335,Z3773⟩,⟨Z512,Z1764,(R (R Z2641 u119 119) u123 123),Z3956⟩,⟨Z794,(R Z1979 u167 167),Z2859,(R Z4051 u93 93)⟩,⟨(R Z1072 u87 87),(R u34 Z2122 34),(R u63 Z3139 63),Z4131⟩⟩,⟨⟨Z309,(R u91 Z1424 91),(R Z2378 u126 126),Z3896⟩,⟨(R u108 Z600 108),(R u34 Z1802 34),Z2680,(R Z3974 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2019,(R Z2933 u185 185),(R Z4069 u96 96)⟩,⟨(R u82 Z1119 82),(R (R Z2191 u44 44) u171 171),(R u63 Z3239 63),Z4147⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4167 u126 126),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1202,(R u108 Z2265 108),Z3488⟩,⟨Z395,Z1509,(R u108 Z2474 108),Z3921⟩,⟨(R Z694 u142 142),Z1886,(R (R Z2750 u119 119) u125 125),Z4000⟩,⟨(R u91 Z952 91),Z2054,Z3007,Z4103⟩⟩,⟨⟨Z185,(R u18 Z1293 18),Z2307,Z3613⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),(R Z3940 u79 79)⟩,⟨Z781,(R u98 Z1936 98),(R Z2805 u126 126),(R Z4023 u87 87)⟩,⟨(R u82 Z1012 82),Z2096,Z3112,Z4119⟩⟩,⟨⟨Z244,(R u95 (R u91 Z1379 91) 95),Z2342,Z3813⟩,⟨Z542,Z1779,(R (R Z2646 u119 119) u123 123),(R Z3960 u126 126)⟩,⟨Z816,Z1985,(R Z2884 u184 184),(R Z4056 u93 93)⟩,⟨(R u18 Z1081 18),(R u34 Z2137 34),Z3196,Z4135⟩⟩,⟨⟨Z317,Z1436,(R u63 Z2385 63),(R Z3902 u93 93)⟩,⟨Z612,(R u108 (R u98 Z1827 98) 108),Z2691,(R Z3978 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2027,Z2947,(R Z4073 u96 96)⟩,⟨Z1133,(R u108 Z2198 108),(R (R u63 (R Z3247 u31 31) 63) u191 191),(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1230 u87 87) u96 96),(R u108 Z2269 108),Z3495⟩,⟨Z401,Z1516,Z2488,Z3926⟩,⟨Z718,Z1893,Z2755,Z4009⟩,⟨(R u18 Z971 18),Z2059,(R u63 Z3023 63),Z4107⟩⟩,⟨⟨Z194,(R u18 Z1305 18),(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨(R u65 Z450 65),(R u98 Z1737 98),Z2603,(R Z3946 u96 96)⟩,⟨Z785,(R u98 Z1943 98),(R u63 Z2815 63),(R Z4027 u87 87)⟩,⟨Z1027,Z2103,(R u63 Z3125 63),(R Z4123 u126 126)⟩⟩,⟨⟨Z282,Z1406,Z2356,Z3847⟩,⟨(R u91 Z554 91),Z1790,Z2655,(R (R Z3965 u79 79) u93 93)⟩,⟨(R (R Z826 u79 79) u96 96),(R (R Z2008 u111 111) u119 119),(R Z2908 u119 119),(R Z4060 u93 93)⟩,⟨(R u18 Z1095 18),(R u98 Z2152 98),(R Z3200 u190 190),Z4139⟩⟩,⟨⟨Z333,Z1455,(R u63 Z2394 63),Z3907⟩,⟨Z628,(R u98 Z1837 98),Z2700,(R Z3982 u87 87)⟩,⟨(R u82 Z906 82),Z2039,(R (R Z2960 u123 123) u125 125),(R Z4077 u96 96)⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R Z2222 u111 111) u123 123),(R u63 Z3268 63),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4160,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1190,(R u108 Z2255 108),(R u63 Z3273 63)⟩,⟨Z353,(R (R Z1473 u31 31) u157 157),(R u63 Z2402 63),Z3913⟩,⟨Z651,Z1866,(R Z2722 u181 181),Z3991⟩,⟨(R u82 Z914 82),Z2044,Z2977,Z4085⟩⟩,⟨⟨(R u65 Z130 65),(R Z1259 u27 27),Z2276,Z3521⟩,⟨Z406,(R (R Z1628 u31 31) u160 160),(R Z2538 u97 97),Z3933⟩,⟨Z723,(R Z1903 u97 97),Z2778,Z4014⟩,⟨(R u82 Z999 82),Z2071,(R Z3042 u27 27),Z4112⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),Z2331,Z3697⟩,⟨Z497,Z1746,Z2623,Z3952⟩,⟨Z791,Z1955,(R u63 Z2824 63),(R Z4032 u87 87)⟩,⟨Z1059,(R Z2114 u97 97),(R u63 Z3136 63),Z4128⟩⟩,⟨⟨(R Z294 u66 66),(R Z1415 u27 27),Z2368,Z3866⟩,⟨(R (R Z590 u44 44) u140 140),(R Z1795 u97 97),Z2671,(R Z3971 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2014,Z2916,(R Z4065 u96 96)⟩,⟨(R u82 Z1113 82),(R u98 Z2161 98),(R u63 Z3235 63),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4164 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1197,(R u108 Z2259 108),Z3327⟩,⟨Z387,Z1503,(R Z2459 u176 176),(R Z3917 u126 126)⟩,⟨(R (R Z668 u79 79) u93 93),Z1880,Z2736,Z3996⟩,⟨Z936,Z2051,Z2994,Z4097⟩⟩,⟨⟨Z172,(R Z1286 u93 93),(R Z2299 u173 173),Z3585⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3937⟩,⟨Z778,(R u34 Z1922 34),Z2795,(R (R Z4019 u87 87) u96 96)⟩,⟨(R u82 Z1009 82),Z2091,(R (R Z3094 u44 44) u188 188),Z4116⟩⟩,⟨⟨(R u65 Z237 65),(R u95 (R u91 Z1368 91) 95),Z2337,Z3794⟩,⟨Z519,Z1769,(R (R Z2642 u119 119) u123 123),Z3957⟩,⟨Z796,(R Z1982 u167 167),(R Z2880 u184 184),(R Z4053 u93 93)⟩,⟨(R (R Z1075 u87 87) u93 93),(R u34 Z2125 34),(R u63 Z3140 63),(R Z4132 u126 126)⟩⟩,⟨⟨Z310,(R u91 Z1428 91),(R Z2379 u126 126),(R Z3897 u79 79)⟩,⟨(R u108 Z606 108),(R u34 Z1803 34),Z2681,(R Z3975 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2020,(R Z2934 u185 185),(R Z4070 u96 96)⟩,⟨(R u82 Z1120 82),(R (R Z2192 u44 44) u171 171),(R u63 Z3241 63),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1224,(R u108 Z2266 108),Z3489⟩,⟨Z398,Z1510,Z2476,(R Z3922 u87 87)⟩,⟨(R Z695 u142 142),Z1887,(R Z2751 u125 125),Z4005⟩,⟨Z953,Z2055,(R Z3016 u126 126),Z4104⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1297 18),Z2320,Z3632⟩,⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3942⟩,⟨Z782,(R u98 Z1937 98),(R u63 Z2808 63),(R Z4024 u87 87)⟩,⟨Z1021,Z2097,(R u108 Z3113 108),Z4120⟩⟩,⟨⟨(R Z272 u2 2),(R u91 Z1381 91),Z2343,Z3816⟩,⟨(R u91 Z546 91),Z1780,Z2647,(R Z3961 u79 79)⟩,⟨Z818,Z1997,Z2901,(R Z4057 u93 93)⟩,⟨(R u18 Z1087 18),(R u108 (R u98 Z2145 98) 108),Z3197,Z4136⟩⟩,⟨⟨Z318,Z1440,(R u63 Z2388 63),(R Z3903 u96 96)⟩,⟨Z618,(R u98 Z1828 98),Z2696,(R Z3979 u79 79)⟩,⟨(R u82 Z901 82),Z2028,Z2948,(R Z4074 u96 96)⟩,⟨(R (R Z1151 u31 31) u151 151),(R u108 Z2200 108),(R u63 Z3265 63),(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1232 u87 87) u96 96),(R u108 Z2270 108),Z3496⟩,⟨Z402,Z1525,Z2499,Z3928⟩,⟨Z719,Z1894,Z2756,Z4010⟩,⟨(R u18 Z972 18),Z2063,(R u63 Z3024 63),Z4108⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1308 18),(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),Z2608,Z3947⟩,⟨Z786,(R u98 Z1944 98),(R u63 Z2817 63),(R Z4028 u87 87)⟩,⟨Z1032,Z2106,(R u63 Z3126 63),Z4124⟩⟩,⟨⟨Z283,Z1407,Z2357,Z3848⟩,⟨(R u91 Z558 91),Z1791,Z2656,(R (R Z3966 u79 79) u96 96)⟩,⟨(R (R Z828 u79 79) u96 96),(R (R Z2009 u111 111) u119 119),(R (R Z2909 u119 119) u128 128),(R Z4061 u93 93)⟩,⟨(R u82 Z1103 82),(R u108 (R u98 Z2154 98) 108),(R Z3201 u190 190),(R Z4140 u126 126)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z1456,(R u63 Z2396 63),Z3908⟩,⟨Z630,(R u108 (R u98 Z1839 98) 108),Z2703,(R Z3985 u93 93)⟩,⟨(R u82 Z907 82),Z2040,(R (R Z2961 u123 123) u125 125),(R (R Z4078 u96 96) u126 126)⟩,⟨Z1182,(R u108 Z2250 108),(R u63 Z3269 63),Z4156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
