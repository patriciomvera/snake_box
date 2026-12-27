import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s2574811 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087473688) (lf 90119) (lf 90119)) (lf 7046766631) (lf 58829979623499) (lf 132506990543024)) (node (node (lf 918828892453707914) (lf 14630469667) (lf 918828892453707914) (lf 918828892453707914)) (lf 96768768688270) (lf 132505178595473) (lf 1135040162709586106)) (node (node (lf 47832447000599) (lf 12885450816) (lf 47832447000599) (lf 47832447000599)) (lf 7852171285) (lf 136903761928345) (lf 3457327)) (node (node (lf 15100797085) (lf 138553095848026) (lf 15100797085) (lf 15100797085)) (lf 139100905971869) (lf 6912794663) (lf 3391851))) (node (node (node (lf 1543577607) (lf 100066027552796) (lf 1543577607) (lf 1543577607)) (lf 32438747488267) (lf 7315529805) (lf 2007157)) (node (node (lf 113809185431687) (lf 100067235512366) (lf 113809185431687) (lf 113809185431687)) (lf 62125695639569) (lf 63228026216531) (lf 3227907)) (node (node (lf 10330573028832560971784) (lf 1597526) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12282282134) (lf 68725718605909) (lf 3408193)) (node (node (lf 15101075601) (lf 16644874360) (lf 15101075601) (lf 15101075601)) (lf 680003) (lf 136904835915977) (lf 3309941))) (node (node (node (lf 40133852274697) (lf 10940039198) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 1504246261309063182) (lf 991287)) (node (node (lf 10035389090457605750796) (lf 138550143057966) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030800529) (lf 7852499029) (lf 3391763)) (node (node (lf 50029859659787) (lf 16644595832) (lf 50029859659787) (lf 50029859659787)) (lf 1414163272303001642) (lf 9298167940976811344076) (lf 3359055)) (node (node (lf 10773348927599370633250) (lf 138554706460786) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1745097) (lf 15906726059) (lf 3383707))) (node (node (node (lf 11476770955) (lf 133051511095326) (lf 11476770955) (lf 11476770955)) (lf 11879686285) (lf 62128917192783) (lf 136905641238745)) (node (node (lf 82814444134824463330082835) (lf 138550679928886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 100617462112403) (lf 5839052823) (lf 3195173)) (node (node (lf 10478164998020038606860) (lf 827478) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 68723570860061) (lf 106994141352965631956762658) (lf 3318163)) (node (lf 56628003266567) (lf 7047028807) (lf 139104396091597) (lf 9664503824)))) (node (node (node (node (lf 9518817198302440800262) (lf 123155503644696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046897705) (lf 99740291233316286277107722) (lf 7852679251)) (node (node (lf 25840603766799) (lf 15435874339) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622125) (lf 132506252353737) (lf 1711436585663037500)) (node (node (lf 84023517546404981246148614) (lf 119859653066816) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1098981675319574676) (lf 51133398278219) (lf 3309875)) (node (node (lf 12953313425) (lf 131956428636256) (lf 12953313425) (lf 12953313425)) (lf 1581121) (lf 127558852821190) (lf 3539307))) (node (node (node (lf 2617434119) (lf 13087506460) (lf 2617434119) (lf 2617434119)) (lf 90067113590792198824411146) (lf 14027432139) (lf 112434528969722038816768052)) (node (node (lf 96217938911371) (lf 13087653934) (lf 96217938911371) (lf 96217938911371)) (lf 132503030849709) (lf 133605361361107) (lf 3350935)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (lf 35737953558553) (lf 53332555767837) (lf 3522881)) (node (node (lf 1008911880117485712) (lf 131956831289446) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 1728707) (lf 8855486620552901755048) (lf 3309943))) (node (node (node (lf 900812294115631238) (lf 105563719991326) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315234859) (lf 114912858300559) (lf 843863)) (node (node (lf 14026940559) (lf 13087719478) (lf 14026940559) (lf 14026940559)) (lf 8855234388183685070992) (lf 16443416787) (lf 3277083)) (node (node (lf 120407194837147) (lf 119860592590926) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648939) (lf 53332555800657) (lf 3539279)) (node (lf 1417385) (lf 1876181) (lf 1062978719843958954) (lf 9663963152))) (node (node (node (lf 13624270987) (lf 11678277678) (lf 13624270987) (lf 13624270987)) (lf 8707709976289488486540) (lf 62127843418129) (lf 136905574121688)) (node (node (lf 14161207443) (lf 113262180548666) (lf 14161207443) (lf 14161207443)) (lf 133602945163411) (lf 53332287348809) (lf 3326245)) (node (node (lf 1288046537603203086) (lf 16107044950) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 95509714816837451367415836) (lf 8929278099347788546210) (lf 3490145)) (node (lf 100616656707719) (lf 7047159881) (lf 8855504637150434525356) (lf 133050571571216)))) (node (node (node (node (lf 1597575) (lf 128653061865496) (lf 1597575) (lf 1597575)) (lf 15637749927) (lf 120410416439435) (lf 7718330419)) (node (node (lf 43432789794827) (lf 16107044899) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622097) (lf 8855378520966094717072) (lf 16980549821)) (node (node (lf 100615582834823) (lf 128655746220096) (lf 100615582834823) (lf 100615582834823)) (lf 3825655831) (lf 1558295504352788506) (lf 3391803)) (node (node (lf 12953297049) (lf 15435874405) (lf 12953297049) (lf 12953297049)) (lf 175926223011888) (lf 1908841) (lf 3285391))) (node (node (node (lf 10134610055) (lf 123155772080156) (lf 10134610055) (lf 10134610055)) (lf 129204361732267) (lf 14832771277) (lf 134706483601589)) (node (node (lf 113810124955783) (lf 123156980039726) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783057) (lf 1089990970752647314) (lf 3547567)) (node (node (lf 32437539397651) (lf 15436636262) (lf 32437539397651) (lf 32437539397651)) (lf 66524816023605) (lf 68725718556701) (lf 3293509)) (node (node (lf 811043) (lf 131957099724906) (lf 811043) (lf 811043)) (lf 696387) (lf 59930564976683) (lf 3187075))) (node (node (node (lf 1812045835) (lf 10603905054) (lf 1812045835) (lf 1812045835)) (lf 7315365933) (lf 114363102478478) (lf 2039929)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 14564368533) (lf 3522845)) (node (node (lf 102815008776331) (lf 126457662455886) (lf 102815008776331) (lf 102815008776331)) (lf 846779546229620890) (lf 193520556802128) (lf 3424599)) (node (lf 1876141) (lf 56630687948871) (lf 62129722712109) (lf 102264245534736))) (node (node (node (lf 7453250302387237781643) (lf 12483584058) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11142049619144025096206) (lf 123709085573325) (lf 2072795)) (node (node (lf 29139004497941) (lf 12483076154) (lf 29139004497941) (lf 29139004497941)) (lf 3825639475) (lf 66526426882073) (lf 3162411)) (node (node (lf 1288046537603203086) (lf 123159932829786) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 139101174472891) (lf 958565) (lf 3195235)) (node (lf 127005338427527) (lf 15638012103) (lf 1657386792527921200) (lf 86871619387416)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 1679437) (lf 134706483716275)) (node (node (lf 81605370651179753903570950) (lf 16643981347) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 62126769446957) (lf 1728595) (lf 1139544861982818492)) (node (node (lf 819738705199775878) (lf 138551351017536) (lf 819738705199775878) (lf 819738705199775878)) (lf 100617327796375) (lf 53332555817045) (lf 3277117)) (node (node (lf 15101075613) (lf 16107044965) (lf 15101075613) (lf 15101075613)) (lf 12953551024) (lf 108807751456828358694338600) (lf 3482023))) (node (node (node (lf 13355901063) (lf 133051376877596) (lf 13355901063) (lf 13355901063)) (lf 129204361715851) (lf 8707854109071898132620) (lf 9298262528114529304756)) (node (node (lf 7600770206283894702214) (lf 128654538260526) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132504104607917) (lf 7852433491) (lf 3244303)) (node (node (lf 50031738724379) (lf 16107724912) (lf 50031738724379) (lf 50031738724379)) (lf 94300641405253634983526424) (lf 123709890863261) (lf 3195211)) (node (node (lf 1859747) (lf 133057014022256) (lf 1859747) (lf 1859747)) (lf 1646787) (lf 1630361895557480490) (lf 3416479))) (node (node (node (lf 2885902347) (lf 15369224222) (lf 2885902347) (lf 2885902347)) (lf 12684992683) (lf 53331750412365) (lf 8121032793)) (node (node (lf 5570224147) (lf 128655075131446) (lf 5570224147) (lf 5570224147)) (lf 63225878470707) (lf 5973401671) (lf 3473695)) (node (node (lf 8043618172539877081226) (lf 136353267253326) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35738222026781) (lf 15101305041) (lf 3391835)) (node (lf 30239724216359) (lf 127007486173319) (lf 110016824868412175078228012) (lf 113259361976336))) (node (node (node (lf 95117487743115) (lf 1597603) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510375) (lf 132505178595529) (lf 1990843)) (node (node (lf 17044108140563) (lf 131953878499386) (lf 17044108140563) (lf 17044108140563)) (lf 4094107701) (lf 136904298930389) (lf 3326251)) (node (node (lf 87421510402190) (lf 128657491050586) (lf 87421510402190) (lf 87421510402190)) (lf 139101174472885) (lf 2007269) (lf 3211625)) (node (lf 8486322021408760414342) (lf 14027399305) (lf 132507057660081) (lf 100065759117336))))) (node (node (node (node (node (lf 155655) (lf 113259898847256) (lf 155655) (lf 155655)) (lf 3825606697) (lf 58829979639883) (lf 132506722107568)) (node (node (lf 1171471) (lf 14631067738) (lf 1171471) (lf 1171471)) (lf 96768768655502) (lf 132506252353741) (lf 2072701)) (node (node (lf 47830836371475) (lf 13087801408) (lf 47830836371475) (lf 47830836371475)) (lf 12685058227) (lf 1008925627771322520) (lf 3506479)) (node (node (lf 10671562897) (lf 15369764960) (lf 10671562897) (lf 10671562897)) (lf 139100905906333) (lf 128108608643239) (lf 3441003))) (node (node (node (lf 1543626759) (lf 102265050841116) (lf 1543626759) (lf 1543626759)) (lf 58827831894059) (lf 5436448781) (lf 68727597867123)) (node (node (lf 96217938927759) (lf 102266258800686) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446929) (lf 50033618214931) (lf 3260675)) (node (node (lf 14563877015) (lf 14630469699) (lf 14563877015) (lf 14563877015)) (lf 100617260679318) (lf 68725718605901) (lf 3440961)) (node (node (lf 864778000343957648) (lf 16912449637) (lf 864778000343957648) (lf 864778000343957648)) (lf 811075) (lf 136904835915945) (lf 3342709))) (node (node (node (lf 9740205152083120300038) (lf 95668115193886) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288703019) (lf 1504246261309030414) (lf 942183)) (node (node (lf 10035389090457605750792) (lf 102266795671606) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607889) (lf 7852433429) (lf 3211543)) (node (node (lf 50031738740763) (lf 16912449603) (lf 50031738740763) (lf 50031738740763)) (lf 1414163272303001626) (lf 9298154428528259072156) (lf 3408207)) (node (node (lf 1384611) (lf 138555109113976) (lf 1384611) (lf 1384611)) (lf 1876169) (lf 15772442827) (lf 83572547584016))) (node (node (node (lf 13624254603) (lf 136350046027806) (lf 13624254603) (lf 13624254603)) (lf 15906250925) (lf 53331750412305) (lf 136905574121688)) (node (node (lf 12013707411) (lf 105565599039546) (lf 12013707411) (lf 12013707411)) (lf 133602945179827) (lf 12617969311018801217558) (lf 3227941)) (node (node (lf 8117414155484147122316) (lf 1876054) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311925) (lf 133606435250403) (lf 3375457)) (node (lf 88859811120682653817520134) (lf 4899528713) (lf 139104396091565) (lf 126453501706256)))) (node (node (node (node (lf 1138823) (lf 10201374744) (lf 1138823) (lf 1138823)) (lf 7046766601) (lf 120410416455883) (lf 7852679219)) (node (node (lf 43432789811215) (lf 15436374118) (lf 43432789811215) (lf 43432789811215)) (lf 62125695688749) (lf 132505178546321) (lf 1711436585662906428)) (node (node (lf 100615582834835) (lf 123158187999296) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 1558296054712647754) (lf 3326259)) (node (node (lf 15100797073) (lf 133055940280416) (lf 15100797073) (lf 15100797073)) (lf 35738222010417) (lf 127558852821158) (lf 3244397))) (node (node (node (lf 4764917767) (lf 113260167282716) (lf 4764917767) (lf 4764917767)) (lf 90068884478223274941366282) (lf 14832738507) (lf 139104933028083)) (node (node (lf 113810124955787) (lf 113261375242286) (lf 113810124955787) (lf 113810124955787)) (lf 106114751783081) (lf 133604958691475) (lf 3416479)) (node (node (lf 17044376608779) (lf 1597541) (lf 17044376608779) (lf 17044376608779)) (lf 66524816023607) (lf 68725987057741) (lf 3547567)) (node (node (lf 319523) (lf 133056342933606) (lf 319523) (lf 319523)) (lf 1859779) (lf 9150634525732254580904) (lf 3342711))) (node (node (node (lf 900812294652502150) (lf 10603749406) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094042157) (lf 114912858267791) (lf 843831)) (node (node (lf 14027202705) (lf 113261912113206) (lf 14027202705) (lf 14027202705)) (lf 8855301943827497320592) (lf 14295916693) (lf 3375389)) (node (node (lf 102814874558603) (lf 123159127523406) (lf 102814874558603) (lf 102814874558603)) (lf 12685107379) (lf 1585320401323098192) (lf 3162451)) (node (lf 1482921) (lf 1026937276964864194) (lf 1941613) (lf 10939924496))) (node (node (node (lf 11476885643) (lf 12214255651) (lf 11476885643) (lf 11476885643)) (lf 1433647) (lf 62128917192777) (lf 16712007896)) (node (node (lf 12013756563) (lf 12482953274) (lf 12013756563) (lf 12013756563)) (lf 8929061900174174208146) (lf 66526963769431) (lf 3162407)) (node (node (lf 157232243359766) (lf 16241279062) (lf 157232243359766) (lf 157232243359766)) (lf 106115557187765) (lf 827491) (lf 3514795)) (node (lf 127005875314855) (lf 7047028745) (lf 9298226494919463764140) (lf 136349106503696)))) (node (node (node (node (lf 1204363) (lf 131951596797976) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 129206509461643) (lf 7718199347)) (node (node (lf 25840603750407) (lf 16107462768) (lf 25840603750407) (lf 25840603750407)) (lf 62126769446959) (lf 8855446076609906966672) (lf 16980484317)) (node (node (lf 100615985488019) (lf 131954281152576) (lf 100615985488019) (lf 100615985488019)) (lf 3691405351) (lf 14832853203) (lf 3473723)) (node (node (lf 15100780697) (lf 15436914790) (lf 15100780697) (lf 15100780697)) (lf 175926222979120) (lf 66528037642281) (lf 3375473))) (node (node (node (lf 11208351879) (lf 126454307012636) (lf 11208351879) (lf 11208351879)) (lf 102815948431499) (lf 15906513101) (lf 139104933028053)) (node (node (lf 113811198697607) (lf 11677769774) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607919) (lf 1744981) (lf 3383707)) (node (node (lf 50029725442067) (lf 15704342595) (lf 50029725442067) (lf 50029725442067)) (lf 35737953443865) (lf 123709890978005) (lf 3342661)) (node (node (lf 1368227) (lf 133056611369066) (lf 1368227) (lf 1368227)) (lf 630857) (lf 1630362445917470794) (lf 3219847))) (node (node (node (lf 1812062219) (lf 119857371365406) (lf 1812062219) (lf 1812062219)) (lf 7315234829) (lf 114363102445710) (lf 8121131113)) (node (node (lf 3422724115) (lf 12214640694) (lf 3422724115) (lf 3422724115)) (lf 32439284441139) (lf 16443482325) (lf 3359007)) (node (node (lf 120407194820747) (lf 128656685744206) (lf 120407194820747) (lf 120407194820747)) (lf 1548349) (lf 193520556769360) (lf 3473751)) (node (lf 1876149) (lf 56630151012359) (lf 68726792478765) (lf 105562780467216))) (node (node (node (lf 1155085) (lf 12886237248) (lf 1155085) (lf 1155085)) (lf 1360113478899417102) (lf 132505178595533) (lf 2072763)) (node (node (lf 954848893111279762) (lf 15369453626) (lf 954848893111279762) (lf 954848893111279762)) (lf 4094074931) (lf 53332287332377) (lf 3195179)) (node (node (lf 10671579287) (lf 14630559834) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 1876195) (lf 3309923)) (node (lf 127005875298439) (lf 13490512009) (lf 1657386792527724592) (lf 10200834072)))) (node (node (node (node (lf 1597587) (lf 86871887822876) (lf 1597587) (lf 1597587)) (lf 32438747504683) (lf 5436448843) (lf 16309313747)) (node (node (lf 87420906365067) (lf 16644333688) (lf 87420906365067) (lf 87420906365067)) (lf 62125695672337) (lf 50033618231379) (lf 3162371)) (node (node (lf 819742003734659206) (lf 13825065027) (lf 819742003734659206) (lf 819742003734659206)) (lf 12282380454) (lf 53332555817037) (lf 3309885)) (node (node (lf 12953264273) (lf 16241279077) (lf 12953264273) (lf 12953264273)) (lf 1597507) (lf 136905372803303) (lf 3506545))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 8633913991695816810658) (lf 1695823) (lf 991347)) (node (node (lf 1187857) (lf 131953073193006) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 5704933397) (lf 3293455)) (node (node (lf 32437673615379) (lf 16241279043) (lf 32437673615379) (lf 32437673615379)) (lf 1531963) (lf 139103322218653) (lf 3244363)) (node (node (lf 368681) (lf 136355548954736) (lf 368681) (lf 368681)) (lf 1679555) (lf 15906726115) (lf 3473789))) (node (node (node (lf 5033385995) (lf 126454441230366) (lf 5033385995) (lf 5033385995)) (lf 11611234445) (lf 62127843434573) (lf 8121032761)) (node (node (lf 3422773267) (lf 131953610063926) (lf 3422773267) (lf 3422773267)) (lf 63225878437907) (lf 5973401623) (lf 3490079)) (node (node (lf 1286173) (lf 138552290541646) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 15101272273) (lf 3473755)) (node (lf 56628003282983) (lf 927851487757353094) (lf 139104396091627) (lf 9664380944))) (node (node (node (lf 112709673787531) (lf 13825761358) (lf 112709673787531) (lf 112709673787531)) (lf 97318524477583) (lf 114912858284177) (lf 1925339)) (node (node (lf 17044108140551) (lf 133053390143546) (lf 17044108140551) (lf 17044108140551)) (lf 7852204085) (lf 136903762026649) (lf 3375405)) (node (node (lf 10671595673) (lf 131956025983066) (lf 10671595673) (lf 10671595673)) (lf 106115557073053) (lf 1892455) (lf 3309929)) (node (lf 1384489) (lf 15638143177) (lf 132506789224625) (lf 102264782405656))))) (node (node (node (node (node (lf 548871) (lf 10201251864) (lf 548871) (lf 548871)) (lf 7046832169) (lf 99739700883462732043010058) (lf 1990771)) (node (node (lf 17043571204107) (lf 15033720928) (lf 17043571204107) (lf 17043571204107)) (lf 96218677297294) (lf 123709085556881) (lf 68726792364093)) (node (node (lf 30238650327047) (lf 113262583201856) (lf 30238650327047) (lf 30238650327047)) (lf 16443154611) (lf 1117012018828214424) (lf 3522863)) (node (node (lf 12953313433) (lf 126458870415456) (lf 12953313433) (lf 12953313433)) (lf 9298023808194401697964) (lf 128108608413863) (lf 3457387))) (node (node (node (lf 2617368583) (lf 105563585773596) (lf 2617368583) (lf 2617368583)) (lf 58827026554891) (lf 7315628109) (lf 68727329415253)) (node (node (lf 113810124972175) (lf 105564793733166) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783085) (lf 63228026183699) (lf 3293443)) (node (node (lf 14563877013) (lf 14631329882) (lf 14563877013) (lf 14563877013)) (lf 35737953558581) (lf 68725718605853) (lf 3473729)) (node (node (lf 1008893188419813520) (lf 16913309820) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 1630403) (lf 136905372803273) (lf 3211639))) (node (node (node (lf 84122371432583) (lf 100066161770526) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 1504245711217672206) (lf 942167)) (node (node (lf 10035389090457605734408) (lf 105565330604086) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 7084346957107568115856) (lf 14564368595) (lf 3277079)) (node (node (lf 85232590957988797898440714) (lf 16913031292) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272302936090) (lf 9298167940976408625308) (lf 3457359)) (node (lf 1417379) (lf 1745101) (lf 15772442795) (lf 85771570872336))) (node (node (node (lf 10403045515) (lf 138549069316126) (lf 10403045515) (lf 10403045515)) (lf 12684992653) (lf 62127843434513) (lf 16712106216)) (node (node (lf 10403111059) (lf 12482797626) (lf 10403111059) (lf 10403111059)) (lf 102816619585683) (lf 1777753) (lf 3260709)) (node (node (lf 1302559) (lf 15435874390) (lf 1302559) (lf 1302559)) (lf 68723839311917) (lf 8634112179769926238370) (lf 3408225)) (node (lf 100617059377319) (lf 5973352521) (lf 132507057627309) (lf 128652524994576)))) (node (node (node (node (lf 1204359) (lf 15369175064) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 113813212455051) (lf 64329148555315)) (node (node (lf 43433863553039) (lf 15704342563) (lf 43433863553039) (lf 43433863553039)) (lf 35737416622121) (lf 132506252353681) (lf 1711436585126035516)) (node (node (lf 87421443301511) (lf 15369502784) (lf 87421443301511) (lf 87421443301511)) (lf 3825655859) (lf 1558296054712647706) (lf 3211577)) (node (node (lf 15101075615) (lf 136354475212896) (lf 15101075615) (lf 15101075615)) (lf 1441187618913452080) (lf 127558852591782) (lf 3309933))) (node (node (node (lf 11208302727) (lf 10469687324) (lf 11208302727) (lf 11208302727)) (lf 90068884532266470469812234) (lf 15906480331) (lf 136905641320661)) (node (node (lf 113811198697611) (lf 11677646894) (lf 113811198697611) (lf 113811198697611)) (lf 97318524493969) (lf 981901281160872082) (lf 3482023)) (node (node (lf 32437673631771) (lf 1876163) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136281) (lf 53332555702301) (lf 3178821)) (node (node (lf 352291) (lf 136354877866086) (lf 352291) (lf 352291)) (lf 598083) (lf 9150666052578913616040) (lf 3424633))) (node (node (node (lf 1138699) (lf 13087522846) (lf 1138699) (lf 1138699)) (lf 7315267629) (lf 114363102478534) (lf 712759)) (node (node (lf 7674638247921714299016) (lf 12214517814) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497287824) (lf 14832836821) (lf 3391773)) (node (node (lf 102815008776339) (lf 13825253454) (lf 102815008776339) (lf 102815008776339)) (lf 12550824107) (lf 1585320401323098192) (lf 3342675)) (node (lf 1876137) (lf 1630279) (lf 68727060930667) (lf 95667175669776))) (node (node (node (lf 13624369291) (lf 12215148598) (lf 13624369291) (lf 13624369291)) (lf 26941189349391) (lf 53331750363153) (lf 2072819)) (node (node (lf 14161436819) (lf 119859250413626) (lf 14161436819) (lf 14161436819)) (lf 8929061901273685835922) (lf 53332287348761) (lf 3211559)) (node (node (lf 157232243359758) (lf 16643981398) (lf 157232243359758) (lf 157232243359758)) (lf 106115557187757) (lf 860261) (lf 3539297)) (node (lf 100617059360903) (lf 14027399367) (lf 1974385) (lf 138548129792016)))) (node (node (node (node (lf 1335435) (lf 133051108442136) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 8043708269824413548682) (lf 16443662563)) (node (node (lf 43432789794823) (lf 16241279011) (lf 43432789794823) (lf 43432789794823)) (lf 62125695688721) (lf 8855446076609906933904) (lf 16980484285)) (node (node (lf 100615985488007) (lf 133053792796736) (lf 100615985488007) (lf 100615985488007)) (lf 3691405335) (lf 990912328639266970) (lf 3506491)) (node (node (lf 12953297041) (lf 15704342629) (lf 12953297041) (lf 12953297041)) (lf 1441187618913452080) (lf 62129453998121) (lf 3408241))) (node (node (node (lf 13355835527) (lf 128653330300956) (lf 13355835527) (lf 13355835527)) (lf 129204227498123) (lf 15906611405) (lf 139104933028021)) (node (node (lf 113811198828687) (lf 15369355310) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849681) (lf 5973385299) (lf 3178761)) (node (node (lf 32437539397643) (lf 15705071722) (lf 32437539397643) (lf 32437539397643)) (lf 66524816023593) (lf 123709890977997) (lf 3293511)) (node (node (lf 1400995) (lf 136355146301546) (lf 1400995) (lf 1400995)) (lf 696393) (lf 1630362445917470762) (lf 3375485))) (node (node (node (lf 2885804043) (lf 123155906297886) (lf 2885804043) (lf 2885804043)) (lf 90673421238059478307651596) (lf 113813011087502) (lf 8121131097)) (node (node (lf 1812127763) (lf 15369420854) (lf 1812127763) (lf 1812127763)) (lf 32439150206995) (lf 16443416725) (lf 3408159)) (node (node (lf 6862900449933387776138) (lf 131955220676686) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 35738222026805) (lf 1585320401323098192) (lf 3539287)) (node (lf 1026919682631073954) (lf 98531217785703672605851654) (lf 68727060930637) (lf 9664225296))) (node (node (node (lf 9887797121271134789642) (lf 1597475) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1360113478899384334) (lf 114912858316945) (lf 1990891)) (node (node (lf 954862087250813074) (lf 126456320278586) (lf 954862087250813074) (lf 954862087250813074)) (lf 3557187605) (lf 53332287234073) (lf 3244331)) (node (node (lf 10671579279) (lf 15369715802) (lf 10671579279) (lf 10671579279)) (lf 103916399599773) (lf 1908965) (lf 3342691)) (node (lf 6715398561535624495238) (lf 14564335817) (lf 1657386792259289136) (lf 10939990040)))) (node (node (node (node (lf 873787397950750854) (lf 10940022812) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827026571307) (lf 6241755211) (lf 16309313715)) (node (node (lf 96216999387275) (lf 16912449571) (lf 96216999387275) (lf 96216999387275)) (lf 35737416572945) (lf 47834460741651) (lf 3187075)) (node (node (lf 1253401) (lf 13826023502) (lf 1253401) (lf 1253401)) (lf 12282380438) (lf 68725987057755) (lf 3350935)) (node (node (lf 15100747921) (lf 16242221170) (lf 15100747921) (lf 15100747921)) (lf 581699) (lf 132506789404873) (lf 3539313))) (node (node (node (lf 7305658333200028598407) (lf 138548935098396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8633859947400709554314) (lf 44535523139599) (lf 991335)) (node (node (lf 44533509398541) (lf 133052584837166) (lf 44533509398541) (lf 44533509398541)) (lf 106114751733905) (lf 7852466261) (lf 3457297)) (node (node (lf 50029859659795) (lf 16241942642) (lf 50029859659795) (lf 50029859659795)) (lf 33539064422427) (lf 139103053717661) (lf 3293515)) (node (node (lf 434217) (lf 138554572243056) (lf 434217) (lf 434217)) (lf 1745091) (lf 130307900334283) (lf 3506557))) (node (node (node (lf 5033517067) (lf 128653464518686) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 53331750412361) (lf 8120901689)) (node (node (lf 5570256915) (lf 133053121708086) (lf 5570256915) (lf 5570256915)) (lf 92487031301390908245950482) (lf 5839151175) (lf 3522847)) (node (node (lf 51131384569883) (lf 14630469718) (lf 51131384569883) (lf 51131384569883)) (lf 68723570860085) (lf 123709823844560) (lf 3490139)) (node (lf 30239724199943) (lf 1035937878814244998) (lf 132507057873101) (lf 119856431841296))) (node (node (node (lf 95118293049483) (lf 704547) (lf 95118293049483) (lf 95118293049483)) (lf 792729753094504590) (lf 132506252353743) (lf 1925307)) (node (node (lf 30238650343447) (lf 136351925076026) (lf 30238650343447) (lf 30238650343447)) (lf 4094074901) (lf 136904298930377) (lf 3359023)) (node (node (lf 10671595665) (lf 133055537627226) (lf 10671595665) (lf 10671595665)) (lf 139101174472877) (lf 7047274567) (lf 3342697)) (node (lf 3288670247) (lf 15638012041) (lf 132506990739664) (lf 105563317338136))))) (node (node (node (node (node (lf 155659) (lf 119856968712216) (lf 155659) (lf 155659)) (lf 3825541129) (lf 99740291179273090748661770) (lf 7852679267)) (node (node (lf 17043571204103) (lf 1335397) (lf 17043571204103) (lf 17043571204103)) (lf 1450033) (lf 132505178579089) (lf 1711436585663037532)) (node (node (lf 47832447049751) (lf 12885606464) (lf 47832447049751) (lf 47832447049751)) (lf 16443220149) (lf 1794139) (lf 3162419)) (node (node (lf 15100797081) (lf 128657893703776) (lf 15100797081) (lf 15100797081)) (lf 9298010295745849426076) (lf 127008828350631) (lf 3506539))) (node (node (node (lf 4764852231) (lf 10469531676) (lf 4764852231) (lf 4764852231)) (lf 58827831861259) (lf 6241755149) (lf 68727597867061)) (node (node (lf 113811198713999) (lf 11677491246) (lf 113811198713999) (lf 113811198713999)) (lf 97318524526737) (lf 102158438002440724053245970) (lf 3326211)) (node (node (lf 972861642219094152) (lf 15033172035) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737953558569) (lf 68725987057749) (lf 3506497)) (node (node (lf 1008911880251703440) (lf 128658296356966) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 1663171) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 102265185058846) (lf 92918464454791) (lf 92918464454791)) (lf 3020251149) (lf 114912858300615) (lf 942135)) (node (node (lf 11879456911) (lf 12214362166) (lf 11879456911) (lf 11879456911)) (lf 8855301943827497320616) (lf 14832804051) (lf 3522841)) (node (node (lf 87421711769739) (lf 13825130574) (lf 87421711769739) (lf 87421711769739)) (lf 1414162721943142426) (lf 1843297) (lf 3490127)) (node (lf 1482915) (lf 1876173) (lf 129207851638955) (lf 86871082516496))) (node (node (node (lf 11476787339) (lf 11677319203) (lf 11476787339) (lf 11476787339)) (lf 15906349229) (lf 62128917192781) (lf 16712106200)) (node (node (lf 12013723795) (lf 13087752250) (lf 12013723795) (lf 12013723795)) (lf 133603213631667) (lf 53332287348821) (lf 3309861)) (node (node (lf 17044242358287) (lf 15704342614) (lf 17044242358287) (lf 17044242358287)) (lf 68723839311901) (lf 8929260084949279064226) (lf 3473761)) (node (lf 127005338443943) (lf 7047094345) (lf 9298240007368016167116) (lf 131951059927056)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 11342766217) (lf 129207314800843) (lf 64329148424243)) (node (node (lf 25840603750411) (lf 15704809578) (lf 25840603750411) (lf 25840603750411)) (lf 62125695688745) (lf 8265082710607389065360) (lf 16980549869)) (node (node (lf 100615985504407) (lf 126456722931776) (lf 100615985504407) (lf 100615985504407)) (lf 3825655847) (lf 1558296054712582170) (lf 3359035)) (node (node (lf 10537345169) (lf 138553498501216) (lf 10537345169) (lf 10537345169)) (lf 175926223011896) (lf 127008761233574) (lf 3342701))) (node (node (node (lf 13355786375) (lf 119857237147676) (lf 13355786375) (lf 13355786375)) (lf 96218878664843) (lf 13758980237) (lf 136905641320629)) (node (node (lf 96217938911367) (lf 119858445107246) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849705) (lf 1089987672217763986) (lf 3514795)) (node (node (lf 50029859676187) (lf 15435874371) (lf 50029859676187) (lf 50029859676187)) (lf 35737953542169) (lf 68725987057693) (lf 3195205)) (node (node (lf 417827) (lf 138553901154406) (lf 417827) (lf 417827)) (lf 630851) (lf 1925227) (lf 3449251))) (node (node (node (lf 1006739467) (lf 113260301500446) (lf 1006739467) (lf 1006739467)) (lf 4094009357) (lf 936862535504150670) (lf 13798705061769037660214)) (node (node (lf 1204243) (lf 119858981978166) (lf 1204243) (lf 1204243)) (lf 8855301943827363070096) (lf 16443449557) (lf 3490077)) (node (node (lf 120407194820755) (lf 15369617486) (lf 120407194820755) (lf 120407194820755)) (lf 12550824091) (lf 193520556802136) (lf 3359063)) (node (lf 1482925) (lf 47834058006599) (lf 62129722712141) (lf 100065222246416))) (node (node (node (lf 13624500363) (lf 12482723875) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417126) (lf 62128917192721) (lf 2072811)) (node (node (lf 15944596496403) (lf 123157785346106) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 48934106505241) (lf 3309863)) (node (node (lf 157232243326990) (lf 16912449622) (lf 157232243326990) (lf 157232243326990)) (lf 106115557187741) (lf 893029) (lf 3162467)) (node (lf 127005875364007) (lf 14564270279) (lf 1657386792527921232) (lf 85772107743256)))) (node (node (node (node (lf 1597579) (lf 136349643374616) (lf 1597579) (lf 1597579)) (lf 1044931881915957384) (lf 8634058123378647646346) (lf 16443662515)) (node (node (lf 43433863667727) (lf 16241680498) (lf 43433863667727) (lf 43433863667727)) (lf 35737416605713) (lf 8855446076609772716176) (lf 139104664395965)) (node (node (lf 711652314142883974) (lf 136352327729216) (lf 711652314142883974) (lf 711652314142883974)) (lf 3691307031) (lf 1810525) (lf 3522875)) (node (node (lf 15100780689) (lf 15705350250) (lf 15100780689) (lf 15100780689)) (lf 12953559217) (lf 108807456308923179341512744) (lf 3457393))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 102816082649227) (lf 14832738445) (lf 136905641074869)) (node (node (lf 6420178585566483398790) (lf 126455514972206) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751766673) (lf 6241820755) (lf 3293453)) (node (node (lf 50029725442059) (lf 16107044931) (lf 50029725442059) (lf 50029725442059)) (lf 66524816023577) (lf 123709890928797) (lf 3162443)) (node (node (lf 1466531) (lf 138554169589866) (lf 1466531) (lf 1466531)) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 3391869))) (node (node (node (lf 5033287691) (lf 10604027934) (lf 5033287691) (lf 5033287691)) (lf 11879686315) (lf 1712209) (lf 8121131065)) (node (node (lf 3422740499) (lf 126456051843126) (lf 3422740499) (lf 3422740499)) (lf 32439284424723) (lf 5973401683) (lf 3440927)) (node (node (lf 8043618171440365453450) (lf 133054732320846) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 35738222026797) (lf 15101305049) (lf 3359067)) (node (lf 1368103) (lf 127007486189767) (lf 110016382146554406048989228) (lf 13087408144))) (node (node (node (lf 86321394720907) (lf 1335363) (lf 86321394720907) (lf 86321394720907)) (lf 1360112928808026126) (lf 123709085573321) (lf 1990875)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 7852171315) (lf 66526963769369) (lf 3309867)) (node (node (lf 10671546511) (lf 126458467762266) (lf 10671546511) (lf 10671546511)) (lf 106115557138589) (lf 1941733) (lf 3178857)) (node (lf 8486285992611741450374) (lf 15638077641) (lf 132507057856689) (lf 95667712540696)))) (node (node (node (node (lf 1105927) (lf 95667980976156) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 6241787981) (lf 1099011914909499570)) (node (node (lf 113809185431691) (lf 16912769148) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446953) (lf 63228026200147) (lf 3195139)) (node (node (lf 48929945346057) (lf 704579) (lf 48929945346057) (lf 48929945346057)) (lf 100617260679318) (lf 53332555816989) (lf 3375425)) (node (node (lf 15101075609) (lf 16643981413) (lf 15101075609) (lf 15101075609)) (lf 614467) (lf 132506789404841) (lf 3277173))) (node (node (node (lf 13745036271623) (lf 10603487262) (lf 13745036271623) (lf 13745036271623)) (lf 8633913990596238000266) (lf 1504246261309063238) (lf 991319)) (node (node (lf 10035244958226898321416) (lf 136351119769646) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 132504104607913) (lf 5973385237) (lf 3522833)) (node (node (lf 32437673615371) (lf 16643981379) (lf 32437673615371) (lf 32437673615371)) (lf 11584825526706189451290) (lf 139103053652125) (lf 3342667)) (node (node (lf 434221) (lf 136355683172466) (lf 434221) (lf 434221)) (lf 1679561) (lf 15906726091) (lf 3539325))) (node (node (node (lf 9597722763) (lf 131951999451166) (lf 9597722763) (lf 9597722763)) (lf 12685025453) (lf 62127843434569) (lf 13872496542763149099064)) (node (node (lf 5570453523) (lf 136351656640566) (lf 5570453523) (lf 5570453523)) (lf 102816619602099) (lf 5839151127) (lf 3178789)) (node (node (lf 10478164998020038606868) (lf 15033172054) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 68723570860077) (lf 1859683) (lf 3539291)) (node (lf 56628540203047) (lf 5973286983) (lf 132507057873069) (lf 123154966773776))) (node (node (node (lf 112711552966797) (lf 1335382) (lf 112711552966797) (lf 112711552966797)) (lf 96768768688294) (lf 123709085573265) (lf 1794235)) (node (node (lf 47830836387863) (lf 138550948364346) (lf 47830836387863) (lf 47830836387863)) (lf 7852236853) (lf 136904298930329) (lf 3408175)) (node (node (lf 12953313437) (lf 136354072559706) (lf 12953313437) (lf 12953313437)) (lf 139101174472861) (lf 7047274535) (lf 3359083)) (node (lf 3825541159) (lf 1663051) (lf 132506990739632) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27163ef82951161 0x22922ecc56f0bb1 0x1f4a4e3c2950546 0x271e4e387cd0526) (w 0xf2a4e4c461087d 0xfb422849cb87ea 0x19244b649cd88aa 0x274632588de939f)) (q (w 0x1c7c4e9c7c10da5 0x275e27b880e93ab 0xe424ecc7c10e3d 0x50c0b549db93aa) (w 0x1ca6358872893bb 0x275e4d689d71309 0x1b6c1c986af0e4d 0x1eb63d787ac93bf))) (q (q (w 0x16224f0c14311dd 0x1f0437e49e38ac6 0x279e4e9876293cb 0x27ae2a989e982de) (w 0x218a4e8c63d13a1 0x190446b49ed8c7a 0x154a4e8c9d1135a 0x1f0438749ef93ce)) (q (w 0xd144f8c7630e1f 0x26a423787e293e7 0x217c23787c693eb 0x1cc43b086e693ef) (w 0x5aa4fcc3b70382 0x27f60a189fb93de 0x272a37ec9d90df9 0x1e4a4ffc4530852)))) (q (q (q (w 0x11ec1e54a018f82 0x18fc4da447b88ea 0x1b7635886dc9407 0xe4a502c9e50f25) (w 0x147c41b4a078526 0x1e6436c4a0992f6 0xd6441b4a0b8e02 0x283e31f89ba941b)) (q (w 0xc72508c63f1319 0x192447a4a1381ee 0x285e2378552942b 0x259250cc63f122d) (w 0x26b250dc63d0c7e 0x5b24e7ca1b139e 0x18fc4564a1b8286 0x237a50fc8bf143b))) (q (q (w 0x2332510c63f0c9a 0x288e510896d0c82 0x27c02f82cd04d1 0x1152512c067015a) (w 0x28940ea49ff93fe 0x88c1394a25802a 0x1c1e3d88706944f 0x28a60e082dd0dbe)) (q (w 0x1a22515c35b0719 0x17c2516c62706ba 0x12a2c9c28f0b26 0x282c0b64a2f805a) (w 0x28ce07e816e9463 0x242a51ac70f0e3d 0x17f251bc1910326 0x1c0413a4a398bb6))))) (q (q (q (q (w 0x28f636c8a3b8d5a 0x166c2ff4a3f82de 0x290e0f7858a9483 0x29161c889d502dd) (w 0x1d92523c9e90aa1 0x1544524c7b70f72 0x248443f801c9497 0x293e35987b4949b)) (q (w 0x1c9c528c76b0ed1 0x1d1252ac55114a7 0x1dac3a347458f32 0x1b4a52cc70314af) (w 0x279c2a84a5b949e 0x1c8252fc16914bb 0xe42530c7b70f72 0x298e3b486af0e4e))) (q (q (w 0x1d8c532c7c10ead 0x29a6357871494cf 0x1b54535c7b90e21 0x29a6534875c94db) (w 0x220e49288830039 0x72537ca650f69 0x72538c89f128a 0x72439c90310e6)) (q (w 0x72442c8851252 0x2172438c8e710e2 0x19144284a738446 0x9fa53bc86114eb) (w 0x110c4274a7983de 0x29f6356870094f7 0x252a51dca3b0e49 0xf2a53fc8850156)))) (q (q (q (w 0x6c0aa4a8188e2 0xb441a14155802e 0x1d463d787509507 0x270a3a7c7c10e9d) (w 0x1b4a3d7c96f0c7e 0x1ac43ce46d39402 0x19344284a858bea 0x72544c845150f)) (q (w 0x1c12436c8c910da 0x8bc1404a8b8d62 0x2334195896c951b 0x19344704a8f920e) (w 0x2a4e0f783229523 0x1eda54ac74f0ec5 0x1abc36d4a978f72 0x2a6610881d48db7))) (q (q (w 0x70438687b30dc1 0x2846508895e9537 0x75254ec0b50501 0xeda43fc96310fe) (w 0x227c0ea4a9f8e5a 0x18fc47e489f934a 0x18fc43149a591d6 0x1aa43744aa190a2)) (q (w 0x18ac33346a98382 0x15e43178a988dd3 0x2a660d986670cd6 0x9d4551c9e50ec5) (w 0x5440548178954b 0x1acc3a08442954f 0x2d40bc46b38ec6 0x231432089169553)))))) (q (q (q (q (q (w 0x2344320898c9557 0x241c3228914955b 0x257c322898a955f 0x2ace15983989563) (w 0x1d02524ca490aa9 0x28ec1c84a4f949e 0x2ade3e08740956b 0x1ee43ac4ab98ec6)) (q (w 0x2af63a286d89577 0x166c4b24abf8886 0x2afc0b74ac192d2 0x1d1c0b78a7a9587) (w 0x1c0c35686af0db2 0x1a405b46af8e02 0xf72380c453089a 0x7bc2c64747874a))) (q (q (w 0x2b160f7828494f7 0x114c22883dd00de 0xd6441e4ac7815a 0xd6447d4ac986b6) (w 0xeac2c74acb9072 0x19145654acd874a 0xcec564882d0cda 0x277c0b74acf86b2)) (q (w 0x2a6e54d833893bf 0x21a643488a90039 0x21ee48e887b0039 0x7da568c5e50bf9) (w 0xfdc2d541f78366 0xbaa569c6010bfe 0xa0a56ac3050c2e 0x25aa56bc1e50556)))) (q (q (q (w 0x20ca56cc6490c86 0x2b6e47a885b025a 0x2b762ba85790cc9 0x2b7e08582e50639) (w 0x2b861fa83fb0c05 0xfd4571c429092d 0x1e5a572c45308aa 0x13ac45f4ae78d5a)) (q (w 0x14944b84ae9915a 0x125a575c831131e 0x1dfa576c3c1078a 0x95c16747c18f82) (w 0x2bc61ec845295df 0x2bce1b082230689 0x17c257ac2910725 0x28043bf4af7940a))) (q (q (w 0x1dfe4ec877e95f3 0x17aa57dca61071d 0x1c7c1c74afd8aee 0xe3c51a834295ff) (w 0x2c0e3d8869a9603 0x2c160e080090dbe 0x1802112c21d044a 0x1bf41c84b07850e)) (q (w 0x1a6c0044b0984e6 0xfb43a3469b8d3a 0x2c2e54b87948d3b 0x1a22586c03908a5) (w 0x29f41374b0f8c42 0x115434e84509623 0x2c4e12b823e8d3b 0x1c4458ac7b90dfd))))) (q (q (q (q (w 0xca41958816962f 0x2c6651a83448657 0xafc58dc3870731 0x2c7e0e481cb163b) (w 0x2c8647e8223117d 0x1c5a591c4790795 0x172c34646b18d62 0x6e42b985668e2f)) (q (w 0x2c9638787b48acf 0x1d02593c40f08a9 0x1ab439247419402 0x28061c986ad8f2e) (w 0x1e1257bcaf704e5 0x2cae3898b298f32 0x2cb612c825f0501 0xd12597c20d0501))) (q (q (w 0x1e02595c5b71656 0x17e42f44b318f72 0xd4c38883448bf3 0x1ac41a046ab8d56) (w 0x2cce2ce85fc8e23 0x1e02502ca0504e5 0x172c2fe4781962a 0x1cb43d8874a962b)) (q (w 0x1cde3d887368e97 0x2cd61db84050e5a 0x21a259bc47d0ab9 0x1f9a59cc0b1016a) (w 0xa4c59dc8bb0522 0x271c59d4b3d84d6 0x2cfe2e6868c9677 0x17ca196c32d122d)))) (q (q (q (w 0x14d41e54b418b9a 0x2d0e1b088248a6b 0x11425a2c4cd0795 0x73c1674b47816a) (w 0x2d2e23e86009693 0x2c1a5a6c4fd0795 0x88c4714b078b96 0x14ce2998534969f)) (q (w 0xb2e16681c90595 0xb362c886210cc5 0x19aa29ac5910cd5 0xa1411782cf0426) (w 0x8e41424b518506 0x11de23b8a8096a7 0x2a063898a7d04e5 0x11325aac0b508a9))) (q (q (w 0x2a143824b5788fa 0x20043fa801c8e0b 0x24581872c8feb 0xb5c582472d876e) (w 0x70c00e42d385a6 0xb5e24483ca8387 0x20b2244c5910cc9 0x1592542c95d0272)) (q (w 0xfbc1ed45658ae6 0x298e531854e9607 0x11325acc76b0f35 0x279c2a74b5b881e) (w 0x5aa5afc16b16bb 0xb8418e4b6181fe 0x2d963dc86d496c7 0xd0c5b3ca6d02d9))))))) (q (q (q (q (q (q (w 0xfb42c64b6986b6 0x29b41a24b6b87ee 0x2dbe0968b6116db 0x12425b8c367071d) (w 0xf141e0855d032e 0x17ae21a85ea96e7 0x2dd62208ab90a95 0x12a5bbc5cd0b65)) (q (w 0x180a017c02f07e6 0x2d943ac43f38b36 0x50c28789dd0eb3 0x128c24d872c96cb) (w 0x2d3627c8b4c96f3 0x143a16bc48305ad 0x17aa5bdc403025e 0x17ae30185fd04c6))) (q (q (w 0x142c3c287990eb5 0x17941e547858b72 0x5b25becae10bfe 0x2dfe045846313de) (w 0x143a5c0c12d02d5 0x2cbc1424b838a3a 0x114c0198700965f 0x1b40328450970b)) (q (w 0x2e26533854e970f 0x1c7439f4b8b8a1a 0x2e3600484070d4e 0x10fa3b4cb590ed1) (w 0x162a5acc5531572 0x22da5c7c1eb0b3e 0x7da5c8c8ad0c92 0x3fc4fd4b93841a)))) (q (q (q (w 0x1ee43b2854e972b 0x1da42f747b78f6e 0x1ccc1db4b978a9e 0x2e66530868c8e67) (w 0x4625cdc4570aa1 0x61c4214b9d830e 0x2e864f3816a973f 0x11325d1c4570899)) (q (w 0xd0a5d2c451006a 0x11f45d24ba786c2 0x2eae23085509753 0xf762268ba507b9) (w 0x17ca5d6c9e702d9 0x5f44214baf88c2 0xdc0fb4bb1903e 0x1a325d9c31b063a))) (q (q (w 0x1d9c2a84a4b9496 0x2ed62f787970f32 0x1e5c3cc87670aa5 0x2e7c3fb47978bde) (w 0x2ede074831c973f 0x22825dcc5a30cd5 0x7ac2c54bbb8c9a 0x2e242854bbd8b46)) (q (w 0x17bc58586869713 0x162c01d83da977f 0xf642c74bc18b12 0x2f1632b86889787) (w 0x114a5e3c59b0cc5 0xffc1ee4bc98066 0x50c1a34bcb88ae 0x2f3e10885a8979b))))) (q (q (q (q (w 0xeda5e8c1430a1d 0x1ab41c847318e62 0x110455c855097a7 0xeda5eac4630116) (w 0x1acc2a9474b8e96 0x1d763b5875c8d67 0x1d5a4f8c9f1068d 0x10fa3abc38f13b2)) (q (w 0x2c9434549d987a2 0x2f662cd85fc97af 0x5b25edc08b02d9 0x159a55fc08b157e) (w 0x83c51745678756 0x15960dc8564841f 0x7d2175c1b705d5 0xea425641f58366))) (q (q (w 0x18e62bc8638895b 0xf6a2b4c1b90ad1 0x6d411d43db874a 0x8fe0da823e8477) (w 0x105211ec1b50479 0xea42574415874e 0x12c61d484b0895f 0xbb20fcc1b303f1)) (q (w 0xe9c20b42ed836e 0x17a62bb85e8882f 0x16b22d4c5750b51 0x15dc2f345ad8aea) (w 0x16ae2ba85aa8bcf 0x2cea517c1b715a9 0x2ac59c4ad58712 0x2c4e0da8b129673)))) (q (q (q (w 0x8aa581c3a51605 0x15b42cb422b835a 0x10261cf84088b2f 0x1012203c39f080d) (w 0x6b41164405873e 0x16662b68598845b 0xb72314c5710c51 0x15bc2eb42dd835e)) (q (w 0x129e1d084a68baf 0x78a114c1ad0451 0xe741ea41e38356 0x6c60d8856087ab) (w 0x2d4a2b0c5770bf1 0x6bc51445f98152 0x2cee29b8b729453 0x2b1a5b9c39f1719))) (q (q (w 0x6b41124ac7802e 0x2de61d08b78844b 0x225a8c0a916a1 0x1a9c00446a58d4a) (w 0x1a7e34f80088d4f 0x22350c6a10011 0x1b0407040098d46 0x1a8e36f81c081c3)) (q (w 0x702360c6e10381 0x1b940e046df8dc6 0x70637381c08dc3 0xeda12ac6fb04a9) (w 0x1e9432743b78e5e 0x1b963d4864e8dc7 0x1b32327c7ab0c9d 0x1ee407046cd8f72)))))) (q (q (q (q (q (w 0x1af63cc86bc81c3 0x1afa367c76b0d9d 0x1cac36346bf8e56 0x1b4639586d08d8f) (w 0x1baa373c7b10edd 0x1ec437846eb8f62 0x1bee3d987708de3 0x1ce2379c7b30de5)) (q (w 0x1ecc34f472b8f66 0x1b063d986c08d3f 0x1a821dbc7b3076d 0x1e9c36f46a18f4e) (w 0x263c880088dbf 0x1ada370c7910dc1 0x1d8435d46b78ec2 0x1cbe3b087348d77))) (q (q (w 0x1a9239ac7610e79 0x1d8439846a58ec2 0x1be638e86f88e63 0x1a9a385c71d0e15) (w 0x6cc00e46a78e3a 0x71e0e3801c8367 0x720dcc1b90039 0x6dc00e41b5836a)) (q (w 0x7160e2801c836f 0x7238ec8770039 0x210400e4739910e 0x1d86445801c8e7b) (w 0x723b5c8970039 0x207400e476f9126 0x1e4644d801c8ee3 0x723ccc88f0039)))) (q (q (q (w 0x3c0ea401d8f96 0x5600a81d4801f 0x75200cc01903a9 0xe8c0d841d590f2) (w 0xeac2b241b18ad6 0x15a62b985688acb 0x1c720dcc3ab0371 0x24ac39c439b8736)) (q (w 0x75649681d48e3b 0x1cf22b0c4330ac1 0x24c43b04739909a 0x1d8649e876a8e7b) (w 0x1dc23b5c9390edd 0x25043c8476f9052 0x1e4649a87988ee3 0x2b1a00ec7d70039))) (q (q (w 0xc2400c47998016 0x1e9e20189d88f4b 0xd0a3d4cabb0e85 0x4e45d347ab94d6) (w 0x1e7436e89dc8f63 0x5400781b68f67 0x210c0a18b608f73 0x1f2e0c981810fee)) (q (w 0x17ca3ebc4350c01 0x1c2240ec3910d5a 0xc82414c2dd0d4a 0x1eac36a484183ae) (w 0x21de55e816c8f57 0x1a420b4879888a 0x287a443c453089a 0x98c57e488b969a))))) (q (q (q (q (w 0x1442447c5fd0c06 0x271c2f948938eb2 0x1aa244bc45708fe 0x29bc287489b86ca) (w 0xd8429281390d1a 0x207c4458b3a9257 0x228c45d85cd1256 0x19dc45788ab0806)) (q (w 0xf2c33c866d1182 0x19d445c88a9116a 0x149407f8b64925b 0x67c40f88430fee) (w 0x2f1a498c199031a 0x2b1e50f89d98c5a 0x2e3608a81130371 0x2e44496888b158d))) (q (q (w 0x24b645488b50796 0x2b1e2698667143d 0x2d8452dca5b0d19 0x1fdc1b085250272) (w 0x6340cf881f1086 0xd6c5e94ba78332 0x11fc45289c7112e 0x225c5d388ac912f)) (q (w 0x157459b88bb0b9a 0x222c46088b9158e 0x22d41e58675125a 0x19e4451866d1152) (w 0x2dea445c677115e 0x2e142c648978a4a 0x2b1e5cc8390925b 0x1a225bdc0e90959)))) (q (q (q (w 0xd6c4ed4ba79616 0x2f76143839097a7 0xd125efc2031451 0x1a9c3a64b6796ce) (w 0x3c434474d894e 0x1102434c0150032 0x2f86045887790ee 0x21da5f1c00d02ad)) (q (w 0x2d825f2c08b08ca 0x50c5f24be7825e 0xba4089831c97d3 0x6045f4884297d7) (w 0x1734201892b103e 0x11c43e688bb1156 0x19d445c84850906 0x19b433c88a31182))) (q (q (w 0x16c452d44859116 0x296e1b08b6f02da 0x2ce25f4c59b0bd5 0x20c52d884317d6) (w 0x4e420188ab08a2 0x2ce40b68b9e9673 0x19343df88a10dba 0x4e41b085cd0d1a)) (q (w 0x14e45f4881f1176 0x22b446088b50a2e 0x100c45584510106 0xc725cfc3ff1172) (w 0x2da408b8bed85a2 0x66405b88a50026 0x142452d881f032e 0x19343a888a109c6)))))))) (q (q (q (q (q (q (q (w 0x50c07f816d0dae 0x1fdc04188ad1086 0x172c1438ac68a13 0x296e2cd85fd0c06) (w 0x207c2928b391775 0x13fc3fb85090302 0xf345cf855d09ca 0x22b4228844d174a)) (q (w 0x22e41ff84031156 0x173449545099182 0x14e45f4881f1176 0x2b1e46088b9116a) (w 0x24ac52d85cd1175 0x28a259cc35b0a4a 0x128c194832f0666 0xd0c288838f043e))) (q (q (w 0x29ac55d871f068a 0x210c36a89d30286 0x2ce440f81810f96 0x1fdc49888a506b6) (w 0x2b1c2ae84ff115a 0x228c50f84850a12 0x22cc33686791182 0x2e4433a88b90c0a)) (q (w 0x83418d44859116 0x1f2e33b88ae8a13 0x13e44ec4485890a 0x222e3ae850c8fef) (w 0x1432498c6451159 0x1ca41ca4ac78eb2 0x1d1c22943958f7e 0x2e7e034800b1673)))) (q (q (q (w 0x24c445e4bbb882e 0x14325f8c48517df 0x183e34587b10c1e 0x27560b589d5071d) (w 0x2fce2f78741087d 0x284a5fac0330365 0x1cc43bd4bf785a2 0x175c398878c97f3)) (q (w 0x2fee2e685ee8baf 0x184c3048bd70f61 0x18843334bd78a4a 0x149409c860e97fb) (w 0x4bc292850c8c1f 0x30060b8884297ff 0x129a434c8b510d1 0x75c2c544a78e96))) (q (q (w 0x14f429f83ca8e97 0x14fe2e686868a7b 0x300e1f883ed0bf9 0x301630083f70bfd) (w 0x153a603c2c30c05 0xb8c18e4c0994a2 0x10fc02b84089817 0x11842a940578886)) (q (w 0x3036354877c8813 0x153a3dbc7b70d15 0x162a607c38f14a6 0x5aa608c58f07e2) (w 0x298a609c0f70dba 0x14bc2a74c1586b2 0x306652e816a982f 0x28e61fa83fb1471))))) (q (q (q (q (w 0x223a60dc0eb0639 0xc6a60ec3bf0b3a 0x2af42204c1f85ce 0x2b1e563816a9843) (w 0x1992611c6a90f45 0x2a5c3458c258c42 0x296c22b85510eca 0x1b7c37a822a94b7)) (q (w 0x296e2cd8a5a984f 0x30a602b8737153d 0x17ca5fccbf90b31 0x292a615c4410e82) (w 0x7d2525c52f06c2 0x7d62c585890076 0x30b608a81f30641 0x1622617c5a50795))) (q (q (w 0x139c2a54c318b42 0xfbc5e04c338a4e 0x13ec1e54c358b12 0x10c44e54c378a02) (w 0x169433549cb899a 0x30ee2ee85fc9873 0x2ff61ad8bfd0d15 0x5ba61ec6390ccd)) (q (w 0xe3a08fc0c3023e 0xd6c1c84c3f86b6 0x310e2cd8c349883 0x1bba622c6350cc9) (w 0x16442c44c478d4a 0x1a1c16685ee9893 0x1d9454b876715ce 0x312e1838638859b)))) (q (q (q (w 0x2fc2626c5a70cd5 0x72c31c4c4f8782 0xb342a84c518b52 0x314e1ad8a62859b) (w 0x2c0a62aca670a1d 0xb5c61d4c578072 0x316631786669877 0x2fba57dcafb0d15)) (q (w 0x17345cb4c5b8cea 0x166c5c84b9788c2 0x287c2c88b971176 0x317628e84e51172) (w 0x296a3abc35b0ead 0x18543324c5f86b6 0x3072630ca1f17de 0x318461a4c6387ea))) (q (q (w 0x22b432488b718ba 0x10ec4588c5b1182 0x13742854c5d9152 0x1d8c55b8a651392) (w 0x31722a5c4610a96 0x2ed262ecbef0cda 0x2fca5dac4610b9a 0x11842e6854b09b2)) (q (w 0x100c2c8859b1176 0x152e32488b70a3a 0x22b42a5866b143d 0x19b445c8a1f1182) (w 0x316c4588bef18ba 0x18a41da85988a97 0x2fce07e816a876b 0x154a62eca510f0d)))))) (q (q (q (q (q (w 0x152c3e54c6189da 0x11845fd454b97de 0x31961b1838e8f97 0x152c24285a11721) (w 0xe625c8ca1f17de 0xb9c5d94c6786da 0x31ae3a4844298d3 0x19aa636c67717dd)) (q (w 0x152c24284fd1722 0x1a8a2a5ca1f17de 0xd8430746e78dce 0x50c09c8bb08c1f) (w 0x2ec610985a89723 0xf72637c5dd0795 0x1152638c44d07de 0x13241e54c73813e))) (q (q (w 0x2a7c39b840698eb 0x169c2cd81f68e6f 0x31e63b485f298ef 0x1aa263dc06708a1) (w 0x28a263ec299053e 0xa1c2f84c7f85e2 0x19941cc85911903 0x1df43d183b49907)) (q (w 0x17cc102824b0d52 0x207a102c2ff0bde 0xd6c1b088a5032a 0x1f341dac6791146) (w 0x22b4324820508de 0x2b9c30288671166 0x2a5c34686870ece 0x230445c85cd0eca)))) (q (q (q (w 0x20c0528c00840b 0x143c26f83ff08a2 0x1ed436e8a650a1a 0x2e441da868d0f7e) (w 0x19dc45786791146 0x18a21dac54b1156 0x153a3d0c7310f42 0x2fbc4588c5b040a)) (q (w 0x8165f7866d1176 0x81240fc42b1689 0xed43e64205943a 0x16445df845708de) (w 0x1734333866b0c42 0x22ec45686751172 0x20c22843b589ca 0x22fc1da88c090cf))) (q (q (w 0x228e6118628876b 0xbfe17f84bd0f41 0x1a1a459c41308a1 0x22c217fc68d05fe) (w 0x19b41028bef076a 0x194457443b597de 0x8164588205076a 0xc721dac42d0bf9)) (q (w 0x18b430b85030246 0x19d4631859b0cca 0x19344508649116e 0x22861028bef115a) (w 0x223a45cc4731645 0x22ee1e584790b4a 0x22ec434847315a1 0x27645dc8c590cea))))) (q (q (q (q (w 0x22a432488b70b36 0x22ac45088ad116a 0x22fc1028bef0a96 0x81650e8bef0cda) (w 0x223a1dac3b5111d 0x19dc33a888707e2 0x154a434c479077e 0x31b445748a189d6)) (q (w 0x22c410288c10a3a 0x22be0f98bc2840b 0x22c60f983d90b19 0x199245fc3d71861) (w 0x19b45f748c18b46 0x17d2102c205143b 0x11bc50b8ad18ed2 0x2c8e0cb820495d3))) (q (q (w 0x24b25a2c4fd143d 0x287c45b83d70b42 0x2fc40c088ad0c92 0x22ac1028c4f08ee) (w 0x2c8c45488b50a96 0x24b65348344916f 0x11dc2a18b450ab9 0x22d42a588ab189e)) (q (w 0x12141df88b71152 0x8161028931117a 0x812242c0ff02dd 0x81649888bd0cee) (w 0x221a2a5c2d10635 0x22ae1df83ef1472 0x199a102ca1d0409 0x18d434c48b58c6a)))) (q (q (q (w 0x24c626983ca916f 0x28761e584350bf9 0x2d3250fc59b0b11 0x133c31c4a3988e2) (w 0x285a5a2c6651647 0x1eda5c8c46f18f2 0x2b442a947b78a5e 0x2fc609c850c9787)) (q (w 0x6ca600c5910be9 0x314a611c03701d2 0x13642a94c318a3a 0x14bc5314c4f8886) (w 0xcdc46f4c5386ce 0x31b632188d698b7 0x31e628e8a551881 0x3102642c2190501))) (q (q (w 0x192446b4b999732 0x32263568b40990f 0x1a9a2cbc5970cbd 0x319232fc13b027e) (w 0xbec3454c658662 0x1a8a645c363071e 0x3102646c289051a 0x1a92647c35b1632)) (q (w 0xf2a648c13d0282 0x14de2ae85390a6e 0xe3a29cc51f1829 0x70260ac355065e) (w 0xe42649c289051a 0x544364c9586a6 0x2e2a64bc8d50032 0x3c64b4c998a3e))))))) (q (q (q (q (q (q (w 0x31262af8c48992f 0xa0264dc29118f1 0x2b422a4c9d8552 0x328626284ac993f) (w 0x328e59781f90509 0xa12652c0df1451 0x2d32653c2831626 0x1802654c4f91876)) (q (w 0x13145bd45c18b82 0x32ae214841696f7 0x2bca46ac8d5192d 0xadc05b4c978272) (w 0x32b6009800d054a 0x1142657c12f02d9 0x2c9459f4cb1816e 0x9d2659c36115e6))) (q (q (w 0x292459f4cb583ae 0x31443334a4988de 0x1c1413a4c518cd6 0x2d041118a048e0b) (w 0x32de214848e940b 0x6da58ccb190721 0x32ac2294cb981ce 0x329a65dcb551957)) (q (w 0x9145824cbd80d6 0xa8c6448c40997f 0x33060f783209913 0xa12661c4310a29) (w 0x2d52662c1b50366 0xd125aac3a5074e 0x88c4c34cc7962e 0x332e33a89869993)))) (q (q (q (w 0xa444c484810fbd 0x2c5c1a04ccd8526 0x1e063c085b6962f 0x7dc0e582eb0639) (w 0x76c5824ccf8642 0x1da42aa41db83c2 0x14bc65941e19682 0x2c1614a87d08aab)) (q (w 0x16443108ba70be1 0x26825d3c66b0cce 0x10c424b4cd195ba 0x3356545826e99a7) (w 0x319a37ec6fd04dd 0x23413a4cd78572 0x336e1b0883699b3 0xc8234bc6971895))) (q (q (w 0x9da625cccf0066 0xd42c74cdd962e 0xa446204cdf8066 0x4540898a4c99c3) (w 0x2c009811899c7 0xd040eb854a99cb 0x2a2c358854b84de 0xc6c08a8cb899cf)) (q (w 0xfc42294ce98642 0x162a23cc479111e 0x75c1374ceb8b36 0x83458d4ced850e) (w 0x4540fb81cb0392 0x2bc2677c31d0636 0x2b846374cf18162 0x33ce1f8874698df))))) (q (q (q (q (w 0x2d3267ac5cd0d11 0x1d1a67bc451081a 0x3bc0af4cf987de 0x16942fe4cfb8266) (w 0x2bde1498af699fb 0x26a267fc649121d 0x1f1a680c9690c92 0x1f62681c08d012e)) (q (w 0x3416681884f0112 0x17d2683c3d10885 0x11843cb4d0988ca 0x192432588cc8f2f) (w 0x259432688d69a17 0x4b44154d0b9a16 0x20da686c8e9109e 0x343e47c885f025a))) (q (q (w 0x3446467864d12b9 0x2802548ca9112dd 0x19244a84a018526 0x3456324895e9a27) (w 0x345e48280971091 0x8a611486a50ded 0x1bde3f482b11229 0x267400a800f0ec1)) (q (w 0xaac152800e9a33 0xaac15287b89a37 0x347e12c823e9a3b 0x23cc00a800f10e1) (w 0x143c3d484409a43 0x6d40d9827e9a47 0x34960ea8015001e 0xa0413f806517e9)))) (q (q (q (w 0x12862508b8a97eb 0x3492690c0191a41 0x5439c4d258032 0x1102693c859001e) (w 0x646934d298e82 0x644394d2790b2 0x34ae486800f002a 0x2bf2696c0af10e5)) (q (w 0x17fc3018d2f8866 0x34b60548d2c9a63 0xa0c11780af0369 0xf2699c2a904fe) (w 0x30441ed403d87b2 0x34de2b1858e9a6b 0x12b265eccbd0509 0x8c465344c7898e))) (q (q (w 0x11bc4aa4d39850a 0x147c41e4d3b88c6 0x13dc3f74d3d8a3a 0xb5c3014d3f9076) (w 0x350e28a86809a83 0x6c26a2cab70881 0x10fa6a3c6a90eea 0x2a400e4d498806)) (q (w 0x6a26a5c0af0146 0x14bc4c04d4d82c6 0x26ca69ecd3d105e 0x19f411e4d4f8c46) (w 0x354e37587769aa3 0x7526aac5910b15 0xf042a14d578556 0x34f45754543877e)))))) (q (q (q (q (q (w 0x34f62af8d5495d7 0x2e426acc5cd10b9 0x7c41414d5b89ee 0xdc14141f199be) (w 0xaa46934d5d8062 0x19d42b34d5f855e 0xfec5e74d618b92 0x19aa6b1c6650cce)) (q (w 0x18e426783c1179e 0xefc24a4d659ac6 0xf1424744938926 0xaec1608d26892b) (w 0x35a61b883989acf 0xf041dc82d71839 0x35b632288609ad7 0x15726b7c64310c1))) (q (q (w 0x1abc13a4d7185ae 0x35ce3368d6e8d5f 0x216a6bac64910a1 0x190c42d4d739ae6) (w 0x21443368d6c9aef 0x35ee20188529af3 0xf2a6bec4030a1d 0x166c42d4d7f8916)) (q (w 0x36064288aa10c92 0xd14421821914f1 0x211409c8361192e 0x2cc65c4a79950e) (w 0xa0c18d8321015a 0x1efc3588a78950f 0x78c0de82dc94f3 0x36c35286ef0e12)))) (q (q (q (w 0x9cc1a08345004a 0x1c7c4f2870f04de 0xd126c1c223071a 0x2794387827300a6) (w 0xe346c1871f1b0b 0x88c6c24d838446 0x361e11185b49b0b 0x162a6c4c51d10a5)) (q (w 0x1b40ac4d8b8b46 0x11fc05384509b1b 0x36466ba885a9b1f 0x215449585371035) (w 0x216442687cb0806 0x14de2e685ef08ae 0x214c33c8a79108d 0x29e633a885d0cee))) (q (q (w 0x210c3e380a71659 0xdec42482930546 0x14dc4278a791036 0x214c33c884704be) (w 0x2b9c33a885d0cee 0x1a246c885a10f76 0xd4c42f85cd174e 0x14de33a885d0b22)) (q (w 0x21443458a4f0f4d 0x22e442a884f0a3a 0x180442d845705ae 0x214c42e85370b36) (w 0x213433b86750c5a 0x99c310835310b2 0x1984348886504be 0x14f41c186988a6f))))) (q (q (q (q (w 0x7441338ad28f4f 0x13ac27888089087 0x205c276898c89e3 0x13dc4024a4f89e2) (w 0x17ec1404a7992be 0x34226c9c3f70b52 0xf142484d9595ce 0x29e44b644918782)) (q (w 0x100c4db4d97949e 0x200c27689469b33 0x3676182831a9b37 0x367e4c384ed1021) (w 0x368640a84ed1315 0x368e152837d0731 0xbaa033c06704fd 0x3696190831b01ce))) (q (q (w 0x1a626d3c4570ab9 0x349a2b0c55d0ac2 0xa0a6d4c37b06ee 0xae4693406780ce) (w 0x12346824d27857e 0x19d44304dab88fa 0x31ba6d7c63b1b5b 0x19ac6988665099e)) (q (w 0x36941a5831a98df 0x84c10882829b63 0x33cc6c984529b67 0x11e61df847899e7) (w 0x36d61df84171399 0x365a6dbc5a71a61 0x198a6dcc4e50cd6 0x15e41e485750a06)))) (q (q (q (w 0x140f143c98786 0x1ddc3bc86eb076e 0x162b682010b32 0x36ee15f82b911a9) (w 0x36f646d84611195 0x15a2040c0630101 0xea461145698756 0x1a5e26986969847)) (q (w 0x29e25e7c575179d 0xe9c40f44f189e2 0x1ee600c87b8903f 0x129a455c3f51155) (w 0x15c43d044a78742 0x1cde1cf87368f43 0x358a114c1ad0451 0x7443d34a7995ba))) (q (q (w 0x358e0e48db68f4f 0x76a5bec1d116f9 0x7543dc41db8356 0x2f5e1b08bd68f73) (w 0x33ca65dc0b51975 0x23cc6904cf3965e 0x36de50a88ea9a43 0x2f8a68fcd1f04f9)) (q (w 0x14bc6044be38016 0x37061bc83989b7f 0x118c3f64dc39a4a 0x19dc4294dc592b6) (w 0x37265a686669b8f 0x2d6e5ad85431ae1 0x24aa1dfc3bf15f9 0x44c5b14d718806))))))))) (q (q (q (q (q (q (q (q (w 0x257c525896e96c7 0x3ac1754dcb905a 0xbac00681f69b9b 0x37461818db11b9f) (w 0x374e2ba85770bfd 0x16aa6eac0310641 0x2a5c59f43bf877e 0x7bc53c4dd78eca)) (q (w 0x376e0c088249bb3 0x377608982e90645 0x17342da4d2d9a5a 0xc741828dcc8b6b) (w 0x36d43a34dcd82f2 0x1a7265dccbb1b6b 0x37641904ddf80de 0x378e2e285689bc3))) (q (q (w 0x16b62c58c110b59 0x1f1a6f2c3d112bd 0x626f3c8550342 0x147c3ee4b6396c6) (w 0x303660685989bd3 0x6ca6f5c5690b11 0x33126f6cce903da 0x19926f7c113022a)) (q (w 0x11944a54df1860e 0x2b439c4df38fbe 0x2cc58647398166 0x1994182831c9beb) (w 0x156433785609bef 0xc6a2acc3790ab6 0x1586171862f1bb2 0x546fcc0191989)))) (q (q (q (w 0xa9415581d51a36 0x5400c87709bf7 0x163a3b8c9a1001e 0x44c60d49a19a6a) (w 0x2c209869c9837 0x37bc60d8aa89a6b 0x37f65aa80b51bda 0x15a26ffcbbd059d)) (q (w 0x17345c84e018c3a 0x381620185109c07 0x187a703caed0a05 0x147448c46318c62) (w 0x5a42018c209c13 0x12e1fe804a82d3 0x3086240847d0349 0x382e1b6836b1a49))) (q (q (w 0x4c0728d5106a1 0x38362018d449aa3 0xb22707c1951035 0x83460f4e118342) (w 0x640dc4c6998d2 0x15ce2b9800f002a 0x6ca709c2df0f71 0x75400a8e158032)) (q (w 0x38661528c669c2f 0x255a70dc4c90c71 0x25fa70ec7e908ca 0x1c6270fc83b0a4a) (w 0xe942264e218dc2 0x1be43994c7198e2 0x388e01d84528df3 0x2d02712cdd71755))))) (q (q (q (q (w 0xa02585cb3f1616 0x2b9c5a04e27856a 0xdcc16f83509c53 0xadc15e8e129c57) (w 0x38be0ca87c69c5b 0xc72718c0390641 0x38ce01b81e91c26 0x15a271ac7691681)) (q (w 0x13343334e378cfa 0xcc6ea4e398c66 0xfdc1fa866a9bab 0x38f627f81169c77) (w 0x38fe17382df0c71 0x38aa720c1ed0509 0x39418e4e2b8296 0x1f1a721c2e506a2))) (q (q (w 0x84c2d64e45852a 0xefe1df8d309c8f 0x384a724c1ef0635 0x392e18e832103d6) (w 0x19aa4f6c9ed10b5 0x39362d38b45968a 0x2172727c63b10c5 0x19aa728c8610cea)) (q (w 0x168c5a24e539646 0x100c09c8d229cab 0x395e2e688109a47 0x1fd608981150fe9) (w 0x1e4272cc4e102dd 0x265c00c8015001e 0x6400781b4932f 0x54007887a9cb7)))) (q (q (q (w 0xe6272ec94f0032 0x17dc3324e5f857e 0x2342018b748bef 0x1134442887b08c6) (w 0x220c2fd84e50aae 0x145c3328667126a 0x17dc34c866f0ce2 0x6c1d388a9003a)) (q (w 0x21ee00883a5002e 0x22a63b086430e79 0x1f44228808d11d1 0x9bc13a82230106) (w 0xb6409c834696eb 0x23d441989ab0446 0x2dd437f8a6b0c96 0x398663688dc96eb))) (q (q (w 0x11444a84b7596ea 0x29f45138083011a 0xb6409c83470e26 0x1f8c4d58991044a) (w 0x76447a8833125e 0x2dd473081df03ba 0x2dd6170831a844b 0x8944be864312ed)) (q (w 0x118c2368736844b 0x143c2a68221093e 0x2aec528834717e2 0x4e437f870314d6) (w 0x234228895288db 0x77c23682750106 0x261c4d9897905b2 0x269c4ca88f711b2)))))) (q (q (q (q (q (w 0x89611288350fca 0x3ce184812501e5 0xb6645482ed001e 0x33c00c82ef0449) (w 0x89610284e505b2 0x3400c8c7716e9 0xc8408881a485b3 0x4b4417430999d2)) (q (w 0x127e0b68a1b08db 0x190c47a454d947a 0x35e4682854d11f6 0xc240eb803702f2) (w 0xb0c1438ba51baa 0x89416c81571152 0x19c4337866d050e 0x207c2cd85fb0a2e))) (q (q (w 0x16941e584190a7a 0x38e43288cd10cca 0x397c16182b910f6 0x1a643338557040a) (w 0x89655986730732 0x333c16cc1230a05 0xc2417680f28613 0x8940058013002a)) (q (w 0x16942cd85570a7a 0x38e466886650cce 0x1944339866d0d32 0xe6416182b910f6) (w 0x289a079cab31cbe 0x3ca112c2230f02 0x36ea079c3990bee 0x7540d986470636)))) (q (q (q (w 0x540078d190572 0x18ac31a87b90032 0xae472f80f30af2 0x164461240f38732) (w 0x19b43238d1885db 0xdf43288cd10032 0x2352184c0f306f2 0x3c0d983090636)) (q (w 0x334400a87b90032 0xde41be81d50ca2 0x190c4b2430981e6 0x4b441a441992d6) (w 0x169c34886648bef 0x1992079c30901e6 0x88c59543098c56 0x252c20189708f03))) (q (q (w 0x21ee2c08442903f 0x22a64d98643134d 0x7d2236c14308d9 0x191c4664b2b8b36) (w 0x19244d54c2592d6 0x2344ab4dbb8c8a 0x41c07e88049c73 0x397e325896481fb)) (q (w 0x235a730c64b12ed 0x2362731c6430c8e 0x2742732c8c30446 0x3c44249d183ea) (w 0x237a733c0150032 0x2372734c9bf0c8e 0x39a6734863b0c82 0x2632735c63b1029))))) (q (q (q (q (w 0x206a736c98b0c76 0x25fa737c1390286 0x208a738c97d0c76 0x3fc4754e73825e) (w 0x233273ac7fb108e 0x3f607e87f901fe 0x286a73bc6950bfd 0x399a73cc2731416)) (q (w 0x2a8c13949839306 0x399e73b83989547 0xd1268cc0191a31 0x88c7378dab1502) (w 0x9cc52c84409503 0x15a407989d094b3 0xacc15f866d0cde 0x12940704e779cce))) (q (q (w 0x76c07780f905b6 0x153436a821b0442 0x20d40448caf1cf2 0x664408885d1cde) (w 0x1f94177819f031a 0x265449989b3134e 0xffc2db40e1932e 0x17f422885cb01df)) (q (w 0x289c0418dab1a0a 0xd1c3898a7d1652 0x19bc07082231cde 0xae416182870cda) (w 0x399c15f82b3040a 0x18ec47e40e18ce2 0x66407081db91f6 0x3cc5d982d1031a)))) (q (q (q (w 0x399c15f82b30cda 0x28f465740e18ce6 0x66442388230112 0x29ca10dc7d1031a) (w 0x29ac36d83471436 0x88613a86ff0e06 0x26cc16dc64512cd 0x1bfc53583470446)) (q (w 0x1f94044885c894b 0x1294137854d8446 0x86c0cc8e6f0442 0x19bc2b4858b03ae) (w 0xb0c15982050cda 0x8863398e67050e 0x1a544cb8a810bf9 0x19bc1a9837f06f2))) (q (q (w 0xacc10282b9050e 0x1aba252ce67057e 0x1a5622b847d1b56 0x141408b84d10f49) (w 0x1a4c347855d07de 0x67c34a85fd0aee 0xb4418e80f7094a 0xf3410d818d0442)) (q (w 0x162c2c481d703e6 0x19bc2b480f301c2 0xae416182870cda 0x399c15f82b3040a) (w 0x66424f40e18ce6 0x22451387030db6 0x23b43ee818d10a6 0x19cc10280e112f2))))))) (q (q (q (q (q (q (w 0xb0c143866f0ce2 0x39e2070ce670566 0x384736421b8112 0x38633680f31cee) (w 0x255c110c645128d 0x162c19081150d3a 0x20c0eb83ff0806 0x1d74513826f0a1e)) (q (w 0x88c389871514fa 0x9bc6048702894b 0xc6c08781d71b72 0x12941a382d1063a) (w 0x20e2252c2230a8e 0x147c282c83b0c76 0x4e428244a5894a 0x26d2252c9d1094a))) (q (q (w 0x3cc25289b30c76 0xa1c336866f0ad2 0xacc0708205057e 0x3cc0ed817f1cce) (w 0x3cc73886730cda 0x286a070c66d0ce2 0x88c10d44a58112 0x26cc3f488610437)) (q (w 0x1fac10d88628a0b 0xa1c282863b136a 0x38473881db0586 0x19b473382b3040a) (w 0x3cc33786730ce2 0x76e240860281c3 0x2eac282c09713d1 0x1a4e04b84448d1f)))) (q (q (q (w 0xe3a34ac2930721 0x16411546af8652 0x16623d2c3410686 0x28fa4cbc57f0402) (w 0x107439b49d1812e 0x2a0604b816e94e7 0x36ae148808913bd 0x1e8a733c8bf0795)) (q (w 0xbdc16e86290e16 0x191c326896a8e17 0xf4420189a69cdb 0x244a738c4430882) (w 0x361a4e3cb3d138e 0x19d446e4e778b9a 0x19c6744e7b91b2 0x28e0518e269cfb))) (q (q (w 0x5b2496c92d0a1d 0x20c4e64e278112 0x100c36d89471436 0xd14496871507fe) (w 0x3a0604488509cff 0x226a741c5270e61 0x154116489b86c6 0xa9c156887e80ab)) (q (w 0x14ac29387329d0b 0x9bc02a82749d0f 0x3a0e2958e8280ab 0xc8258bcb1704dd) (w 0x3a2e0f98e898222 0x351a746c6051b49 0x188e34486230c4e 0x391a6a3c18f0fb5))))) (q (q (q (q (w 0x78a723ca4303de 0x3a3e1378273004a 0xa8c748c1970fb5 0x17bc1f485529d27) (w 0x36cc2d64e9588d6 0x118459a4e978b16 0x3a5428e852b0a4e 0x2b9c5288b3f1682)) (q (w 0x1c843928727152e 0x129a59ac5cd0722 0x1a2c25c860901ba 0x257428e8b830a16) (w 0x11ac2308947081e 0x1c7c53283ff12c2 0x3a3a304c721152e 0x3a663518e958dd6))) (q (q (w 0x25aa74dc0831611 0x25b44e7863b0ac6 0x3a7e0508af09d3b 0xe32750c799194d) (w 0x1e543948a97178a 0xe543444bc58f3a 0x2f142f886530cb6 0x2f1633b895c872b)) (q (w 0x14742a84ea38a3a 0x3a9e05682809d4b 0x7d2754ccdf1341 0x197460441f5841a) (w 0x2bee3458afb0f7a 0x2bec32b8655181d 0x2bee20884508cab 0x199209fc13f0d35)))) (q (q (q (w 0x120c3004c0f8b36 0x199c5a684fd0b52 0x13fc3334eab8cca 0x362e0f38d8a9d5b) (w 0x34c2757c12d1059 0x2b0412eca4104ba 0x1802758c57b12d2 0x21fa759c7db091a)) (q (w 0x1e9275ac2af0552 0x397c46647a58dea 0xd0c18a89dc9d6f 0xe3c38f89d30e1e) (w 0x3ae60a1835b119a 0xc4418687ab13b9 0x19dc4ae81431d72 0x2144483835b119a))) (q (q (w 0x3aee33d895c9d73 0x23ac4668eb91cd9 0x3af60c08a849d73 0x2d1a75fc17b1509) (w 0x2e0c2a883ff08ae 0xd0c38a875d14a2 0x3afe4ae851d1d7e 0x3422760ca5b12d1)) (q (w 0x62c3ed4ec38546 0x1b7c59f87a49d8b 0xa6418686b1152e 0x2eac63c876d0eca) (w 0x258452d896908c2 0xc9c28e835b10fa 0x2cfc7604325864a 0x16c428747a58a3a)))))) (q (q (q (q (q (w 0x6044164ec18d1a 0x3b04764c5251d8f 0x1e944af8ebd068a 0x1c3c5328a971446) (w 0xd6c1c7871f0e42 0xc3475f47a592ba 0x61c4af8325128e 0x1e945478329100a)) (q (w 0x241c1ad826b119a 0x19d44b3867712ba 0x309475c88eb1d6e 0x27740c880fc864b) (w 0x1e963fb82d68653 0x20b2547c37b10fd 0x6644af4eb78332 0xd140418c849d73))) (q (q (w 0x4b475b4c8582da 0x3afe0ca87da9d6f 0x10841f284c30f41 0x1a342a8815f0d16) (w 0x2c2a765c52f0a9e 0x25a43ed8ecd88de 0x3b3e14382b30562 0x3b4636e86b11909)) (q (w 0x25a43108bc712c9 0x1a2c511864b09ca 0x1db43df854f167e 0x233428e8ecf1da2) (w 0x1ecc2f84ecf8286 0x199427f859101fa 0x1734511862f174e 0xaac152896910fe)))) (q (q (q (w 0xfca769c2870566 0x2cfc4b48ed588fa 0x20b444b8525128e 0x288c32589650332) (w 0x3b443af87bf119a 0x259c767895f1da6 0x19d433b895d0286 0x17345ec89689d9f)) (q (w 0x192c17f89650b96 0xf9422b8a230c82 0x2e0c2a785510802 0x23344b0891f0a3a) (w 0x2aec54b87631d72 0x20b419486d513a6 0x259c0a18ecf06c2 0x181433b867512ba))) (q (q (w 0xca6428832511d6 0x39b2200c377151d 0x5c2194c8cd0652 0x3ae61a28a8f94da) (w 0x288c767c4e518b1 0x17340c6895f1722 0xa1c194867512ce 0xa9443f82b10fb6)) (q (w 0xc9415989690556 0x3a962378ea49da7 0x3b4e4668ed31cd9 0x2d44a384631a45) (w 0x17346e54d238106 0x348c1408eb108de 0x19dc33a895d12ce 0x192c736852f12ca))))) (q (q (q (q (w 0x257c3ed882d1446 0x23340c6818902fe 0xca419288eb0d06 0x19d44b343259da6) (w 0x348e33b8a848653 0x34401183e50e59 0x1a2c211804f0986 0x5b40b5854f0aa2)) (q (w 0x29443da816102be 0x1c5438786cf0db6 0xd84096852f0686 0x50c28e8c188047) (w 0x3461818ab2809f 0x1ed40af80f11d95 0x1c5438786cf14a2 0xe041c1887e81e3))) (q (q (w 0x274c3878c848703 0xc94336896e8707 0xff41fc8602864b 0x274c38f86ae87f3) (w 0x147c5f843fd97e6 0xc961928c248847 0x3502357c12d0685 0xc341a146cf8b4a)) (q (w 0x334c2284c25871e 0x2e6c3004c85939a 0x334e1be887e9737 0x154c2e5845717b1) (w 0x19ac31084e50d12 0x25944b48ac1181e 0x9bc18983409d63 0x3b4e2678b7c9d97)))) (q (q (q (w 0x29046078c6f0cd6 0x24844b189691582 0x1fdc6a04ed792ca 0x24844b189691582) (w 0x19d47364ed992ca 0x1c3c7654edb919a 0xc3c58b4edd93ca 0x3b7438f8a2b061a)) (q (w 0xa4c76b430f86b6 0x259c111830f050e 0x288c72f857b1db6 0xc9445688cd11d6) (w 0x3b12187c90712de 0x22475f4a2b8522 0x28cc0c88804962f 0xc540b74a338db6))) (q (q (w 0x1c0c53586db0682 0x39dc76b4e5f8dfe 0x1c4c3ba8b290362 0xc4c75c83410cbe) (w 0x9dc14381dd062e 0x21f448f8e5f04e6 0x397e325860512de 0x3b164b48ac103b5)) (q (w 0x1cd63b987350809 0x2cfc0d8841d0a3a 0x2ca43da8e770b6e 0xb4c1a087130e1e) (w 0x3b142e6828b051e 0x21f44b0891f050e 0x1cd40d8428f928e 0x361c2db84270a3a)))))))) (q (q (q (q (q (q (q (w 0x1ed42e982550d1a 0xbbc2358c0c84ab 0x21fc2e68b410be2 0xb0c15e82b712d2) (w 0x17c2169c87d12c2 0x3b142e68e771a7a 0x1c4c594825505a6 0x9bc76581d703b2)) (q (w 0x25944a386050ca2 0x95676e87930c96 0x29ac1a281431789 0x1f6c14782550dfe) (w 0x23c04980970112 0x22b433a89671cbe 0xc3c475896f064a 0x956466864b0c0a))) (q (q (w 0x4fa147ca330e05 0x2a3c1a3413b8276 0xc4c0ec86a30276 0x17c209fc1dd062e) (w 0xa3c13b41d98b9a 0x21f44b0891f027e 0xd741af88cd115a 0x20b458b8361105a)) (q (w 0xc94456825506c2 0x4fe18788eb12de 0x4fc0eec2230651 0x257c19288ad11d6) (w 0x95609d86a2827f 0x2334511813f1cd9 0x2d2c4b4413f90a2 0x3b62147c5cb0b9a)))) (q (q (q (w 0x9cc13b828703be 0x331a0efc273052a 0x22441681df06c2 0x23340d087db0332) (w 0x288c0ee88511d6e 0xc3c09f896f115a 0x233473688eb064a 0x23ac0bf8d22827f)) (q (w 0x3c20eec30f027e 0x2bcc19440f18a5e 0x20b4402836101e2 0x181448f817f030a) (w 0x77e28e868a81e3 0x22b447581dd01e1 0xc3c09f896f064a 0x39b4511865112be))) (q (q (w 0xa545a040f1919a 0xb4e14a87da83bb 0xc3c09f818d01e1 0x4fe2f083ca81e3) (w 0x22e2078c66d01e1 0x3c4736430f8c66 0xde466940f1919a 0x24c04786a48627)) (q (w 0x17c41f38598862f 0xc9612582510be6 0x21421aec18110a1 0x1e4c684435f81fa) (w 0x1cd623e8602884f 0x9ca3b9c3591d8d 0x8646474a339416 0x2d2e7518654951f))))) (q (q (q (q (w 0x25b2669c51d0ca9 0x23ac4b7835b1696 0x100c4964b4b92be 0x34f631d896c9a47) (w 0x25aa72fc63b12d5 0x2d2e5a58d3d9a7a 0xd12751ce831925 0x3b1654b8eb79d82)) (q (w 0x1c7c390870f14ca 0x154473f8bca9d8f 0x1efc0f78ec117a2 0x3b44543875f0eda) (w 0x50c7638c41050e 0x19dc4b3895d0a3a 0x25bc1ad89210cea 0x2f2e078895f11d6))) (q (q (w 0x50c28e8ec70651 0x1d7c2018bd09cff 0x50c33a8ed112ce 0x31041438ecb91d6) (w 0x25bc1ad851d1cfe 0x2f2c4a3895f11d6 0xad43004bcb978a 0x115c23185cb0fb6)) (q (w 0x2eac2a8868d12d2 0x1c9c5288721152e 0x3b6e17686889db3 0x2f425e5cbcb10a1) (w 0x1a341ff87b514ca 0x18042d285cb07ba 0xa1c3ed848103b6 0x39fc62f8c4119c2)))) (q (q (q (w 0x257c1ad89210a3a 0x2d2c4b788eb178a 0x3b765e588ad10a2 0x17346c28b350b6d) (w 0xe4438f87c10446 0x2f1259ac35b0526 0x25a414983911cfe 0x23ac4b7835b1dba)) (q (w 0x2f2c456895f10a2 0x3b7606f870a9cff 0xd0c286868b0972 0x1b545358abb152e) (w 0x3b7e28e81431436 0x180430185e5185d 0x30be2438d7e8bcb 0x3b7c5e24d7f8bca))) (q (q (w 0x22b473f8947012e 0x257c18588511796 0x1944475896f06b6 0x2f1630280f11696) (w 0x21fa5cdc5cb1735 0xaa41578c311d9e 0x187a5e5c8eb050e 0x302c73fc31916f6)) (q (w 0x8bc43f8a990c5e 0x2f2c73e8d630502 0x15945f58ded0152 0x147462f89210cea) (w 0x3c45e2867712ba 0x23ac5a5896f12be 0x302e11183409797 0x1e840df82f70bae)))))) (q (q (q (q (q (w 0x1a343458421097a 0x1c841f2870f152e 0xe4463c8c310e3e 0x1a320dfc51d06b6) (w 0x1c9c54b8a511736 0xb8c5d944bd8e42 0x180c2ef85a710fe 0x322c45145d78c02)) (q (w 0x1d942598a970d16 0x121c24585510796 0xb443884b9b88ae 0x1a345d982230f7e) (w 0x175c2e585a712ce 0x12f45cd86010c06 0xa4414682890fb6 0x2f2c45681bf050e))) (q (q (w 0x19dc4ae851d18be 0x21f44b18961123e 0x25bc1ad895f1242 0x18145a5865111d6) (w 0x31fa0dfc5ed01e2 0x12f61a2834101b6 0x1c8454b8b3f0651 0xa04117887e8baf)) (q (w 0x39f46f68d4b03ca 0xa1c151856117d6 0xd6c49085d71882 0x14740df896911d6) (w 0x2d2c5e2867712ba 0x175e4b7895f01e2 0x175c4568b350651 0x257c4758961123e)))) (q (q (q (w 0x6fe0df896912de 0x2a5c52886431d61 0xa1c1c887210e4e 0x23ac4b7835b12be) (w 0xca60df896b1696 0x2b6476b45d78bda 0x6fc5a585d71737 0x86456245d78bda)) (q (w 0x29141a08bc58106 0x330418d80f705a2 0x1c3c321896503de 0x25bc1ad83910e3e) (w 0x3c40df896b11d6 0x2dd46ae8a4c9797 0x7bc6608da500ce 0x2f2c1438ad912ca))) (q (q (w 0x2f2e07888ad037e 0x251c5a384131bf9 0xe4463c8ed908ae 0x257428e88eb06b6) (w 0x25bc4af80f10cf6 0x39f40f7841898ff 0x2f2c4288c7f050e 0x22b40df80f11242)) (q (w 0x31fe2c88a429797 0x190c57389650be2 0x23ac1ad83910e4a 0x15a4456896b01e2) (w 0x2f2c4b385cd037e 0x175e2eb896912de 0xc6c0338d5d1971 0x10645e5c1ef1982))))) (q (q (q (q (w 0x3c445689211a97 0x175e2eb8287037e 0x2d2c5cd8329120d 0x2dca194c907037e) (w 0x24c04780d708ce 0x31e45e88bab0686 0x14740a18a1b13ba 0x1c7c532870f13a6)) (q (w 0xa4c1c8872714a2 0x16bc1948ebb06b6 0x23ac4b7895f10fa 0xca642889070bae) (w 0x2b6454b8a511d61 0x257c1c887210e4e 0xa1c5cd4b7386b6 0x2d2c4b78b7317a3))) (q (q (w 0x259c59a88eb037e 0x23ac4b0891f0652 0x241c2eb896f12be 0x1f6c05284508653) (w 0x119c23789470c12 0xe4463c845708c2 0x259462f89690526 0x19ec4ae851d15b2)) (q (w 0x175c4af81bf06b6 0x18264758b4b12de 0x2594560874b04dd 0xe4438f8ad913ca) (w 0x2d2c4b78bd106b6 0x259c11181bf0ad2 0x2cd42eb88eb0c12 0x175c194860912ce)))) (q (q (q (w 0x257c4758961123e 0x35920dfc90712de 0xd12194ca79060a 0x175e0a18a1b178a) (w 0x1c3c4ee8bf70685 0x50c1c8871f13a6 0x1d2e3368e5e8c13 0x8fc13f4b4b92da)) (q (w 0x2d2c0df4b7380ce 0x2f463368ad89697 0x25a475a8c451582 0x3ac65e8896497ef) (w 0x24845a58bf71796 0x29325fbc1bf01e2 0x19b42b44eb58216 0x2f2c74e8e469d9f))) (q (q (w 0x3c44568921139e 0x3b3c7234e9d8bda 0x3c42f689211796 0x2fdc0df8e9d139e) (w 0xfec5d84e47915a 0x199a5d8c6e90612 0x311431a85a907f6 0x164457487da9d3b)) (q (w 0x1ba41848e8509ca 0x158614385ed0ac2 0x32e4742c0cb0f31 0x73c01c83db059e) (w 0x36945de8c110b1e 0x2f2c18d85610ad2 0x19bc75881ef1982 0x22b45fb85ed1c8e))))))) (q (q (q (q (q (q (w 0x6fc4af80f11242 0x2fde33781be8ac3 0x1c7c19a870f0979 0x391e11183911b06) (w 0x2dac1ed8047042d 0x7ac30181db0b1a 0x122c30140478b3e 0x196c2f842178b3a)) (q (w 0x2b9c7238d830ba2 0xa4c1c887250c76 0x15a4302864e9d9f 0x9406d858b0d4e) (w 0x9bc1a2834103ae 0x1c7c4f2870f1b0a 0x88c2bd83911612 0x178c023887e9daf))) (q (q (w 0xa1c1488a410fb6 0x23ac43e891f1dae 0x166c62286510616 0x1e9a023c96701e2) (w 0x2f646018bc1061e 0x2ef42c4887f0bc6 0xd64416866d0ad2 0x166c622866f008e)) (q (w 0x23ac49089631d62 0x4e420247a781e2 0x16e42e78461105a 0x18442f885f50702) (w 0x3b5c37285910b46 0x1a8439d8eb10af6 0xd0401280db0d4a 0x3614573826f068a)))) (q (q (q (w 0x1c944f2870f0f82 0xd4c1c88b090e3e 0x1944185887d123e 0x259c111829301e2) (w 0x1c3c2a5438191d6 0xa4c1c8871f13ca 0x23ac4b3854b8446 0x11444a34c0381e2)) (q (w 0x1e5c219842d0106 0x1a642e585e915ee 0x1684333853d09ca 0x21fc62286350b22) (w 0x20b43368569177a 0x24844b18c0306b2 0xe0475889670446 0x257c07887a712d2))) (q (q (w 0x50c202438191d6 0x1cec30880990b72 0x1a9435086e50d72 0x36c2e7846108de) (w 0xd042f885f5004a 0x3614573826f068a 0x16444f2870f0f82 0x2c2476b871f0e4a)) (q (w 0x15ec11182930722 0x140c50b8d46880b 0x19ac31984e507de 0x9bc3818a510cca) (w 0x257c2c5858903ae 0x14f63d389690526 0x20c0528e7910a1 0x11bc4a387db08a6))))) (q (q (q (q (w 0x1e4c2fa845708c2 0x75c2c2826f13ca 0x16443388da512ba 0xa4c078895f0a7a) (w 0x19b40e787a712d2 0x20b4336856911d6 0x3ac41c0840506b2 0x25a45fb89670446)) (q (w 0x15845a586510f4e 0xc2c475887d123e 0x6fc483895f01e2 0x1684280866a837f) (w 0x1016181831a8703 0x3104280c2871795 0x18ec33a896a8a7b 0x2d4750456192da))) (q (q (w 0x2a3c56245cf88fa 0x6fc48388eb1d7a 0x187419145e981e2 0x2bc67189a10647) (w 0x21442e785e90152 0x6fc33b895d0bae 0x1c3c4e981ef06b6 0x3c4483853d0e3e)) (q (w 0x35ac280892111d6 0x158431d896b12c6 0x273c49080f112da 0x20b22e7c1bf12de) (w 0x14942ebc5d706ba 0x25a433b8b3f12ba 0x259c31d896b0b9e 0x274c3878a970ac2)))) (q (q (q (w 0x273c29e871f0e42 0x25bc1ad81bf1242 0x3c44b6890711d6 0x3af44284561915a) (w 0x6fc33b895d0286 0xa4475945cf91d6 0x172c2e98e47050e 0xc2c43e8961123e)) (q (w 0x23ac1ad81bf01e2 0x188c6c345e9920e 0xa341448b290f6a 0xd1464787130e1e) (w 0x17a42e7822306b6 0x19d44b38ecf12d2 0x21f44b0891f0c0a 0x23ac1ad80f10616))) (q (q (w 0x273c2bd896d120e 0x25b472f896f0ac2 0x257430785d68ac3 0x1c3c5328a970cf6) (w 0x14f438f872113a6 0x19d44b58ad912ca 0x25bc1ad81bf1242 0x175e078890711d6)) (q (w 0x10622f4c0971435 0x32a433546238cea 0x258c31186b98b36 0x188e2b081bf1242) (w 0xd74372c4a51d21 0x19ec4ae860f105a 0x1c8454b8a650e1e 0x1c7c4e9867512d6)))))) (q (q (q (q (q (w 0x25a40df82931882 0x25bc2eb88ad0c46 0x18221aec8eb120e 0xd6c38f8383050e) (w 0x175e475814301e2 0x13f451c842d07b9 0x18847558667169a 0xa3c543868903ca)) (q (w 0x3292147c92112c6 0xd141a1821f05e2 0x25406c874c8c47 0x1b6c50d89dd0122) (w 0x144429086230e2a 0xa3c4a384031d96 0xe0c76887b50ebe 0xe3c29e82870406))) (q (q (w 0x247c0a185d71882 0xc2c490887d12c2 0x23ac4b7835b037e 0xd744b38561120e) (w 0x23aa06cc60501e2 0x3b24763428f9d7a 0x18bc73f438386b6 0x1ac43f8a9902f2)) (q (w 0x7940548281045e 0x15945f58e7d1bda 0xe0c620853d050e 0x1a0406c8851051e) (w 0x23ac4b781bf1242 0x259c0788561120e 0x1c5a06cc95d06ba 0x123441686010a4a)))) (q (q (q (w 0x1ed44b487db0dca 0xa1c14982910db6 0xd1464787150e1e 0x1a021c1c35b0286) (w 0x21445158c8f0b9e 0x36445682230706 0x6fc48388eb12ba 0x3661ae896712de)) (q (w 0x2b042e68e930be1 0x190c4b28a430b22 0x25bc0df872515ce 0x25ac4b38561120e) (w 0x3c406c86770ad2 0x14f420c438386ba 0x4b441683830833 0x241c475896f1242))) (q (q (w 0x3c406c88ad0cee 0xd145e289648707 0x274c387864302da 0x106229ec0f111d6) (w 0x24841c1853d0e3e 0x241c475896f06b6 0x364456867712d6 0x3204141438381e2)) (q (w 0x164456080b50b9a 0x7bc6168a431342 0x1c943218ae712ca 0x3c44b3856112de) (w 0x10641ae856912d6 0x22b433b838310a2 0x241c475896f1242 0x3b5a1c1c0d901e2))))) (q (q (q (q (w 0x25a45608a41050e 0x18443448e770b96 0x2a5c1a089650c16 0x1c8438787c10c86) (w 0xc2c43e891f0e3e 0x88c078865106b6 0x2e6a20cc96711d6 0x106462082870526)) (q (w 0x241c475896f12d6 0xe0c33b835d0ac2 0x25b43a580d981b2 0xe0e33780d886bb) (w 0x277420cc0f70641 0x86405a8ac48a7b 0xa3c61683451342 0x7bc29e88510ee6))) (q (q (w 0x25ac2b4864312ca 0x274c07889070cda 0x257433788eb0e1e 0xd12147c1bf01b2) (w 0x274c0a186e5159e 0xd1229ec2230e1e 0x14f442887731d7a 0x22b4111895d0e1e)) (q (w 0x259c4758907051e 0x19c40df80d90cde 0xa1c6a5428f81b2 0x14f607889210722) (w 0x17c42e588b71b49 0x290c2c88ac10a02 0x14ec56c896503de 0x14f41a98359105a)))) (q (q (q (w 0x1e4c0df89071242 0x364336856911d6 0xd74147871f0706 0x11c4b2450181e2) (w 0xe44149896917a2 0x21fc03f8438808f 0x18cc31a83cb08ee 0x14ec49089630d32)) (q (w 0x100c2e58947117e 0x14446c38bbd07fe 0x2b64309861112ca 0x29ac55d8b31068e) (w 0x214437281430daa 0xd4c1ac8773105a 0x3c44b58569008e 0x3644ae81bf120e))) (q (q (w 0x23ac28088ad0446 0xa3c38f838312ce 0x19c406c866d06ba 0x7946d2404781b2) (w 0x5bc0eb841880ff 0x88c6638a2681b3 0x14745ae84a4837f 0xd7663785fe851f)) (q (w 0xe0e2cd82b31765 0x1066148808d04e5 0x140631f8645137d 0x163229dc63f12fd) (w 0x18fc3f5453d879a 0x173e2cf81da8ac3 0x9da2ebc4670f41 0x26b2308c16f1416)))))))))) (q (q (w 0x22451f46238c86 0x1c5e14182048dcb 0x2e2c2a784df1741 0x135c26d8ac68e77) (w 0x3964221473b8e76 0x1d8c3a5c6dd156e 0x1364561474d8eda 0x1d363a6855309b6)) (q (w 0x26f23b9ce2106d1 0x2b4597479788de 0x22b60448a448f4f 0x1eda45bc3671055) (w 0x29024b1c62109ca 0x4b6c26704be 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,297137347494770285183347638311),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(17,2535548817783202240660741470543901),(23,109412682498185),(30,69823103782471361639809159),(35,12886425686),(37,1049431082355728518),(39,37782510941179011878084630),(42,747805852612901954708832616486),(43,827043686533867342118183862342),(51,96768768655499),(63,8929061901823508865193),(64,918845935957803149),(81,1085463728873529489),(104,1085473625216540847),(108,1288130101359403022),(112,139104396050625),(119,1630414672786972714),(120,12483739734),(121,139104932995265),(126,100065758928919),(143,5801442612927300169785577878724622),(157,117570471193471488694116358),(159,76473450488747293545136322),(170,878304192523108507),(180,264946674421302464850402918414),(216,194621209362531),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(223,32340979549718945017839630),(224,14905419600110310195234),(225,873791246241448070),(226,873793445264703622),(227,873797843311214726),(234,107214464712872),(236,13577366650333239771184),(237,1085495067438088337),(238,111225787599529898594918417),(239,14020088509750865256508),(240,309519165923789313520106602544),(241,10847144912192706764806),(248,1040455770549117063),(250,70126220951324129169359015),(251,1035923583082487942),(252,1035927981128999046),(258,1425454),(263,109962371203209),(267,1085494517279621265),(269,32342123247851515010080785),(272,13825368142),(274,32644945066125572801159182),(276,163425616307353245215308726278),(277,10994736874783114616842),(278,10994736881380184383498),(285,1053944579064430763),(286,1053937981860438154),(287,1053944578930204810),(298,16616688732437931716369072554770653190),(302,623997044324487282614945054891),(327,309514329630174494103362068497),(357,1080969475564880016),(358,616559426170573551440616980560),(361,648580474520084527),(363,8892357587952331268290),(364,1008925627771322519),(365,15704416362),(366,11289920813158069854226),(373,1089973376486105234),(374,16711065705),(383,517249969341432039186687935647780430217282),(388,139104933011688),(391,626472924550663518751311913154),(393,1139516821281767510),(395,122406174417886809864421391),(401,1094499516303065238),(402,911232676665532739478851264552),(404,623997044361407791260415451303),(405,1116976274834137143),(406,9150449786876590481433),(430,623997044324478273214184030380),(431,819742003801276439),(448,136904701452441),(449,616566985941803192001534238888),(458,37783396483989135304392752),(461,80273610948675),(474,9298244509318241714379),(475,14499591248083033849922),(479,5111781311226231937892171847663784),(484,136904567423128),(490,12027736546106405347334),(493,113263121064070),(494,8486439136441897910466),(505,1121528813870252208),(508,132504641470601),(510,2398346975798534291481),(512,869298643206905942),(514,103916131229862),(515,12175328513094859710474),(516,1585329197751664719),(522,981897982156300426),(523,1053962173263995018),(524,11142189240628413808657),(529,12765583798204147130397),(531,15200626080674470035473),(566,981870484633411611),(571,8412728724089973891266),(572,9298244509316563935374),(573,8412670175645416308881),(578,1288077324264349710),(580,16712106089),(584,1080981022584717456),(585,1080987069898670224),(586,8265100726655300206736),(591,10552519480646496935950),(592,34760196396652087829258266),(594,10551947470166701629457),(595,282280555275775397087943393298),(598,119860996235410),(599,133055135768722),(600,133055538421906),(606,52174511276858908223245567086349860904),(611,121510666330258),(632,123155503849561),(640,16644980823),(642,1589814102325452822),(644,100617260769449),(665,8412728729038447247554),(666,16711876713),(667,616568195236737835388193980446),(668,29319808829428677921341469),(669,136354072313943),(670,127558852329543),(671,14020088509751939129436),(673,1135028616763613340),(677,55312525693450841385033775),(678,70727990267133884027461647),(682,309519165923789295375412863002),(684,626471412655375103085052829868),(688,136349106233360),(690,15705358563),(691,16242229475),(692,16242262243),(697,124806650757288),(713,13577348635934796931113),(715,62481017768964913116192491671568973864),(716,13282196222757367775272),(724,1080992019110232232),(725,1117020816129196200),(726,9150666051479267508390),(730,13356005721448725102634),(736,1085496716772638891),(743,8892371088853192482961),(747,19940793260981850029514220887196844084),(748,13429788191944845393964),(754,616566985757421333402327842989),(755,1135039063399416012),(756,10551947481162623344671),(757,76171219020335037466517712),(763,8633778846316015902747),(764,1058442130840871051),(772,55311713847557664968933407),(775,940939013525403965817992208413),(776,1734183115005848895502),(785,136354877866099),(788,13724918087124272185396),(792,8966135550450710519986),(796,1135041812513849524),(807,15053083658781287170102),(810,4612231007314788229180),(815,123615100291544634567647238),(839,34155733486838173420216342),(841,12322780866295170981919),(842,1441214007528095791),(843,134706416558269),(845,14351864145614343323654),(846,1035941727305842822),(847,14499438098204019736582),(848,14647012050793696149510),(849,14315123789751604543522),(850,14942159955973048975366),(851,15089733908562725388294),(852,15089887040847405711394),(853,1878104952422088730),(854,3023169),(855,11584825526706189361181),(856,3547451),(857,3579064711052628901902),(859,3318029),(860,75264524660127115457077442),(861,3318031),(862,3481873),(863,3547409),(864,14499591230488700059682),(867,3547417),(870,3416349),(871,616566985757479882396976824496),(872,3547421),(873,3023135),(877,3514655),(878,3547423),(879,14647165183078376472610),(880,14794739135668052885538),(881,14462787848422581518390),(882,1771099121151404851217),(883,13097638680886774136866),(884,139104933011672),(885,3186983),(888,3186987),(889,3219755),(891,8929021365024385925136),(892,11031603362225638146114),(893,3219811),(894,1445681871819456550),(896,62871780463815627174445190),(898,34155991687194967395319822),(899,3186995),(901,36272091640008663909163026),(903,3383611),(904,1950091627960090666),(907,96768164479022),(910,80273610948709),(916,3547457),(917,3219787),(918,2028448957264014187361744988487686),(919,3318087),(920,14942313105852063088706),(921,15052993570294320398402),(922,1085495068646301872),(923,262473514573395310948597170186),(924,7637740263321761865758),(925,3579082731498988888090),(926,1035908187906162790),(928,3023183),(930,3481935),(931,126457260597382),(933,130881457375745645599776782),(934,3579060207453001211918),(935,3383639),(936,3449175),(939,1562817794536857656),(940,2842911),(942,3514715),(944,1089951383434608754),(948,3023201),(949,1080944184179867760),(951,702641815480746012),(952,1116991675178483832),(953,2515266397298923014271456770277404),(959,2974017),(960,32644945066126123295170586),(962,32342381650910976496189482),(968,1053922586415644778),(971,9298239945236414078993),(972,7674777889749484298379),(976,297140974714950986839901093940),(978,616567590700032066023480500418),(979,932341341543014539),(980,2842959),(981,1292566082363998234),(982,3449209),(983,16913465468),(984,11585118278274758623261),(985,1661878294238453782),(987,4612208489316382900253),(988,1026919683100868776),(992,3383659),(997,111225787599529900205940815),(1003,1085489020191482032),(1018,6752224486891466080280),(1019,9187573055923462873301),(1038,4169450593402942357552),(1039,8265123242997524987979),(1044,2312358119223893354409706884513798),(1056,12282150951),(1057,74962293182682366792278184),(1075,114363102478351),(1076,1135040712935071945),(1078,819735405792378934),(1080,837749804301860922),(1081,864771402066083904),(1083,2951834876848101343246),(1084,2914918868503522131982),(1085,12322888955985366671374),(1087,98967590600790),(1089,981864992377716826),(1090,1008886590141939808),(1091,8634058125577939419334),(1093,1932094823784398874),(1095,9298244509318241714380),(1097,1292583126337929242),(1099,104576695564619044209549341),(1101,123617277192009961460531234),(1103,1135006073687965820),(1104,1585333595798167632),(1105,2434178864865468816020628893401122),(1108,133056612319338),(1109,9335137988668561154249),(1110,19647258394225191952760849),(1111,1040455772629557383),(1112,1044962121035997319),(1113,1058460275534053515),(1114,139104932790453),(1115,7600761188634916823101),(1116,8892357580805304344770),(1117,5111783787106199801156788100366530),(1119,1121523315976560841),(1120,136905574113449),(1130,819754099772031030),(1173,4612172457219889520669),(1174,27808651491857247890653210),(1176,9039931538342447481026),(1201,9039881945962806476829),(1206,1121528813870096557),(1217,1008905284121591904),(1227,1621361843598065703),(1232,1040455772562309254),(1234,16644522042),(1250,8264925050529462878257),(1251,8855301942176215605295),(1252,12322934001327489499206),(1253,1026942225639678146),(1254,113813011112078),(1255,2031846),(1256,2914801762269296582678),(1257,3383583),(1258,2398346976348290105366),(1259,9150621011629736509529),(1260,9187573055923462799573),(1261,157784281153584),(1262,1288079525166702614),(1263,2398328957551734079502),(1264,8264979067335235330075),(1265,1094503917638443206),(1266,3383599),(1267,2892063),(1268,194065882857486),(1269,3579064711049407283214),(1270,136354878177310),(1271,157786428866640),(1272,1589803107410591770),(1273,1589803657770385434),(1274,8855473062466563088465),(1275,8855148803293056737310),(1276,2028448957264014187371642338213922),(1277,3579064711049407315990),(1278,29319808829436924258410518),(1279,68916778559838786648817806),(1280,1661890389269217327),(1281,136355146186839),(1282,309519165923712734181814820878),(1283,1441214007528063023),(1284,8855419025868775497821),(1286,8855139778499468304443),(1287,136355548889175),(1288,16644833376),(1289,12282380311),(1290,126456320155706),(1291,1585329197751664657),(1292,136352327458880),(1293,1288079525166702606),(1294,596757225045801650684908077250),(1295,1121528813870399686),(1296,16644489303),(1297,2031798),(1298,39881627086777164891029225775240962187),(1299,11142315338119512449038),(1300,282280554095039643588122443794),(1302,14020088512500382261301),(1303,134702658117778),(1304,166578092195854),(1305,1292559484488859662),(1306,2629947),(1307,86321931223104),(1308,75264044999737504878420162),(1309,1445681871819423758),(1310,1292559484488826894),(1311,1771099121151404851214),(1312,1121528814205984944),(1313,1044962122311065775),(1314,2398346971950243561486),(1315,3579082725447916765198),(1316,309519165923789313520106438673),(1317,4612172460518827057181),(1318,80273610948694),(1319,1117015863091470423),(1320,3514721),(1321,2892097),(1322,176478126571600),(1323,3514703),(1324,24181431311148993462222862),(1325,616566985867709923647262564412),(1326,157786428899408),(1327,29319845686869334409003022),(1328,3121473),(1329,3579082729848245289008),(1330,3383643),(1331,2892123),(1332,2842939),(1333,3416379),(1334,2580767),(1335,3121499),(1336,1134987379708313724),(1337,262473514905463726972644950026),(1338,10604142622),(1339,16241639454),(1340,1121530463741853863),(1341,1044962120432017583),(1342,3481903),(1343,67705712620638843091812430),(1344,1288072927291629590),(1345,1414228693312036890),(1346,981870486445580315),(1348,12215107614),(1349,3547439),(1350,792729753295634571),(1352,16912924796),(1353,1040432131183337622),(1354,2892119),(1355,3416445),(1357,2434136757675242939008448914014232),(1358,932341891634380959),(1359,14315123807345938333762),(1360,16644292638),(1361,1589797059895312398),(1362,1589797059895279630),(1363,842269348257251467),(1364,932341340804694166),(1365,136352328237120),(1366,136354475720800),(1367,16241918016),(1368,16242180192),(1369,132504104698031),(1370,2398346971951317434382),(1371,3383631),(1372,2892111),(1373,3416411),(1374,2744607),(1375,2951834874649078087697),(1376,1121524407836917846),(1378,1040432130981970062),(1380,1134992872366907451),(1381,8929061886975671803965),(1382,15503745190),(1384,1589832797848731696),(1385,74962293209726508034556072),(1386,1080959577744744497),(1387,869295345141883022),(1388,1982567),(1389,8486340030308973068315),(1390,2040037),(1391,102816619372691),(1392,132505715417264),(1393,8855446076609705607312),(1394,72543814295617704243101838),(1395,3481969),(1396,4169432588351825117201),(1397,1135030266030686301),(1398,1080987070167130256),(1399,8855301943827295961232),(1400,1040445877024571527),(1401,94905289007684416478355482),(1402,1441187618644942865),(1404,3023211),(1405,986402681496125579),(1406,1135037413930401964),(1407,226503757889592),(1408,2398346977999235465242),(1409,119310837670022),(1410,6862837375892594237487),(1411,132505110683697),(1412,2398346971951317467150),(1413,37783101309053563100954672),(1414,936862532081139847),(1415,1711502556964683836),(1416,1914056233065988134),(1417,1053944579265749130),(1418,132506722107501),(1419,7121150324875538456591),(1420,2398346977998698528794),(1421,76169447916702588443394204),(1422,623994624701744420907103101084),(1423,9298244486775166017692),(1424,9150422825756194070571),(1425,1135041812513890484),(1426,3121467),(1427,1058466322848465038),(1429,75264524642109965081100456),(1430,103915594293390),(1432,3416427),(1433,1085497268072218825),(1434,2535581007247792759327058047754287),(1435,1085491220020134095),(1436,8486439136441763217542),(1437,8855450584058294812829),(1438,1080943079768596527),(1439,14020088508102268911676),(1440,13577366650333239574576),(1441,7084252354570109820987),(1442,1135044011537268916),(1443,936862535503962271),(1444,8855301946026721869968),(1446,9187505493132019597506),(1447,7084387452663326171179),(1448,5050914267817201515230301978230923),(1449,1058442130840731787),(1450,113812541137055),(1451,1085491219147604166),(1452,3579064711052628934726),(1453,23021338347661456369435631926623548306756984127644),(1455,3579082729845963309078),(1456,1288077324264357913),(1457,8412539550912639918227),(1458,3394610777814538117142),(1459,2213875024314985824270),(1460,37781330205426611837419534),(1461,127007620407462),(1462,1292566082363932698),(1463,26296350451642499535708185),(1464,1441220604597829661),(1465,8633913992795529773222),(1466,100617462005907),(1467,13356005721448725102666),(1468,2028466291749516060052333485178886),(1469,119861331779735),(1470,72846340898429289400500397),(1471,3579064710499651502097),(1472,1288061931101593622),(1473,12765709902292852490266),(1474,62871780463815627778539664),(1475,114363102093451),(1476,3579082731499056414794),(1477,3579082731499056414746),(1478,1022417731398590602),(1479,1085494518957400233),(1480,4169450602750334599185),(1481,1035925232752582790),(1482,29319698144468880494641177),(1483,309519165923820841466545766479),(1484,37782916774043986845720624),(1486,8301854575722788700294),(1487,8486439136441965019275),(1489,113813011087441),(1490,114363102478471),(1491,75263601827462591728287792),(1492,1085491219147604103),(1493,1585329197751697487),(1494,194065882890254),(1495,13577312604388260962352),(1496,9335174031211019157681),(1497,1035928531555958952),(1498,37783101309060161311834191),(1499,116010759110803),(1500,136904701575337),(1501,579425459663903088503338655944),(1502,1121523315976364201),(1503,37783212016548400826384464),(1504,8560329705973794537666),(1505,4169432588351825379376),(1507,1121530463808970968),(1508,936862535235461255),(1509,1040438178832842927),(1510,11584965138294637936671),(1511,1080992019110232231),(1513,1292601816894627888),(1514,3579082724901046706193),(1515,4612203982417885093917),(1516,1121528814205984976),(1517,1288072926217846801),(1518,175933739245628),(1519,2312442300053332916468614301057042),(1520,2951834876848101343249),(1521,981886983818403975),(1522,4169319985712931749905),(1523,10551947485558790660121),(1524,623997044324487282064988283088),(1525,133602944999571),(1526,12282150963),(1527,16241770542),(1528,12765561280206010277917),(1529,1288059732078313497),(1530,7158129430352400441490),(1532,2434149150677748508063339809095720),(1533,13577366650333239771216),(1534,114857140314784724117102651),(1535,12765709898993713274909),(1536,1657452763560935472),(1538,132506990485680),(1539,1085495067505336465),(1540,235851754471512),(1541,11585037196439035723823),(1542,2434149150677748454006948261855266),(1543,136905574195431),(1544,127008761258150),(1545,238054401105946),(1546,1441187618846318617),(1547,1585335794821431325),(1548,3579082725447916797974),(1549,100615985520787),(1550,9298244509318174605513),(1551,133603213631654),(1552,8892272009660182266008),(1553,116009685147786),(1554,96725650417215588662698010),(1555,2150183021712667094620374800023562),(1556,454634856505781752285016908601761049657410),(1557,34156139261164601313984526),(1558,127005875232903),(1559,8892357580805304238225),(1560,37782510941183410327478320),(1561,12987070831177098764368),(1562,8560329705974532784322),(1563,9187505488733100589209),(1564,136905372664009),(1565,596758131887771846590951170242),(1566,9298280542512233480372),(1567,1441220604597854264),(1568,1441220604597854256),(1569,75264524642109967430172866),(1570,139104932921525),(1571,10883876259756947619846),(1572,127006881423459),(1573,599232499111764944048062873743),(1574,136905372663977),(1575,106397794988025603334725646),(1576,623997044361407791259610415304),(1577,4612122915974116933661),(1578,1589821252104175642),(1579,119310837670039),(1580,136905506881717),(1581,9150404751430072582169),(1582,2974049),(1583,616566985867709923647262564411),(1584,1585320400987488281),(1585,9298244509318174679241),(1586,1441220608355999797),(1587,106115422879917),(1588,8966153550553756868782),(1589,1945599024791339022),(1590,126456051949622),(1592,1035947225267167434),(1593,932356186828841099),(1594,9039931532844889342146),(1595,9187564044322335940742),(1596,37782510941179012280967216),(1597,936862535503929483),(1598,123616834470152191827386402),(1599,1040455771018879081),(1601,111230362982079015997546604),(1602,72543814313632103021019278),(1603,126456051720246),(1604,37783101309046965024546833),(1605,14020966716625669070901),(1606,117269494144196338226946082),(1607,4611978784841981575194),(1608,122407096840658888262115334),(1609,122105197422654854925770786),(1610,175934544551984),(1611,94905289007702009469853725),(1612,3579078226249758515226),(1613,309514329630138468605683425297),(1614,1085463729074946190),(1615,932356186829086859),(1616,119861331779730),(1617,8486322025257252274310),(1619,8633913992245169733770),(1620,616566986015765833424005963970),(1621,70730204160228680669446282),(1622,7121240444704291709071),(1623,1288079523287638030),(1624,515045625707151570402731442310),(1625,309519165923766777377276010522),(1626,1360178899908419598),(1627,8265082710607321956496),(1628,873796744135131270),(1629,4746653365566657063391271668760710),(1630,8633913992245169840270),(1631,16616688737389691836617105506075492358),(1632,127005875363990),(1633,8080619775119255486618),(1634,7158124910807975280774),(1636,8634085085593119088683),(1637,133605696028768),(1638,67707557569739948162424879),(1639,599232499111764944048062873734),(1640,1876088),(1641,4612231007314721120316),(1642,1950085030084952102),(1643,132504104689837),(1644,11142189231282564939793),(1645,8855139785649448001595),(1646,18136064235225958058344462),(1647,127008760782983),(1648,11806479192865622056977),(1649,824246153117778006),(1650,100065759912075),(1651,130872971751863002314694698),(1652,873798944165191818),(1653,1121528813870399654),(1654,1360184405452513322),(1655,5111736730875826031219038575911068),(1656,1040445877024710791),(1657,70428415427167397363171462),(1658,14020088509751939129404),(1659,5050884559977264246081635560308875),(1660,126458401448070),(1661,85837127803408787347546131),(1662,1121528814205796553),(1663,126456722808896),(1664,16108011632),(1665,711647911263723535),(1666,927828394320977935),(1667,12322888959833724805134),(1668,13577312602188029493265),(1669,1884342),(1670,7600896314770914394139),(1671,8855274911783164182555),(1672,14631223386),(1673,126457662333006),(1674,15033229408),(1675,7600923336362504347663),(1676,8929251051358054056050),(1677,8412584591307564245127),(1678,564559297937638673671957897362),(1679,579413066993516285054074077322),(1680,837768498281513018),(1681,264946977058585754074440089626),(1682,8412526042313250930856),(1683,8892199937224012447774),(1684,1661872248267030542),(1685,864790096045736000),(1686,601696894284332867983982583872),(1687,1135037413930442924),(1688,9298244509318241452204),(1689,72844938756707060769087634),(1690,1058472370161959051),(1691,1094503917571063974),(1692,6862977020473640075402),(1693,1080977166776803345),(1694,16644980822),(1695,9150287705671201398812),(1696,72846340947976033335263408),(1697,623994928445985477490598428826),(1698,1860030631871332366),(1700,12322906976431257542726),(1702,4543804502870635753196970512089228),(1703,8929278042715825545322),(1704,56826413405907541311021203),(1705,2957607),(1706,127008760971369),(1707,7195099482442733838508),(1708,8633787863964255625246),(1709,36574175493945280184918033),(1710,96768768532615),(1711,8892141388779454971934),(1712,1062978720112394410),(1713,9298280541963685331113),(1714,623997044361407791260415459495),(1715,8892141388778314014750),(1716,139101174456496),(1717,76171219020334487710736585),(1718,133051510874142),(1719,133051511005214),(1720,37782916841612276182507549),(1721,139103657246750),(1722,10604044318),(1723,126454441336862),(1724,16979836958),(1725,8043492043707663343646),(1726,12765628834750780792858),(1727,616566985757421325704538464401),(1728,132506788806686),(1729,1271288134118283426971757827006145081196797986),(1731,13355929156955920621615),(1732,8043492053604476100638),(1733,1121523315976298665),(1734,8043694749126906568850),(1735,1013423729169260689),(1736,15436333086),(1737,70428415436174596618125454),(1738,15680241426590918377489),(1739,136354475475033),(1740,9298212923638247186507),(1741,927825092632322126),(1742,134702456807590),(1743,8634085116382599127127),(1744,8929233021562488823895),(1745,139101174358189),(1746,1089973376687440038),(1747,123709823844433),(1748,7121294485151041167390),(1749,2398328957001978265617),(1750,129203220398110),(1751,129203220455454),(1752,1089975025954881702),(1753,128104850071694),(1754,579425459663898580501503492230),(1755,15436562490),(1756,127558382452825),(1757,16242229335),(1758,8855364996965891448886),(1759,1932112966128959517),(1760,139101174407344),(1761,76472970675214403706912936),(1762,9298086833846011830353),(1763,133601266712606),(1764,9187577552375861838018),(1765,76170591479687581155328059),(1766,74055635513297859050127502),(1767,599232499111751435999570624679),(1768,599232499222458924238951006376),(1769,16175112368),(1770,12282093703),(1771,13023964328121953124412),(1772,9187577558970112794791),(1773,1013415479945461788),(1774,1094475325906346131),(1775,8486434613047034208390),(1776,9187577558970112794774),(1777,16242204843),(1778,1008862947822919751),(1779,869281595943796752),(1780,8043428987816261165072),(1781,1089999768255258822),(1782,7158160955549053763722),(1783,58639654547857848767987850),(1784,136904768463029),(1785,8265069165717538734161),(1786,936862533691826311),(1787,1121523862846480534),(1788,4624869764775942602002249773301894),(1789,8412584591307564245134),(1790,932345739924988042),(1791,5050914272351927793952714355212432),(1792,15705333939),(1793,37783101309056312416796689),(1794,12765628834200420999194),(1795,72543814295618803889012880),(1796,9298023757610624966720),(1797,68915893012529460567990440),(1798,15237492540077366697998),(1799,869281599232131100),(1800,72543851081002966320513192),(1801,8412557571359201657000),(1802,564559297457987292910505246854),(1803,8412526040113757872262),(1804,106115422871725),(1805,1135041812513841332),(1806,8929151952371149840465),(1807,9150566931049000927325),(1809,936862533154881671),(1810,37783101309056312685486140),(1811,1288055334031802385),(1812,15680295474736128458800),(1813,6899906541816393212043),(1814,68915893003520062491336849),(1815,869281600037437456),(1816,109413689245831),(1817,8412557571358731853959),(1818,13023964328121953026096),(1819,16242204859),(1820,8929151935873978343439),(1821,16711819465),(1822,75263934283211826116313222),(1823,9298262511619103187123),(1824,824254950485901447),(1825,846779546565165203),(1826,5829819707764255350814),(1828,127005875388591),(1829,8523422685585472848022),(1830,9298280542513910939817),(1831,136350045986846),(1832,86869069873182),(1833,9298280544163245916340),(1834,9298280542513239851177),(1835,8633760842366491402264),(1836,1288077326948753422),(1837,68915929865476964667949194),(1838,927840490828922958),(1840,126458467663927),(1841,15436529779),(1842,8633913996085943459883),(1843,616563963442935349424070164674),(1844,16644980918),(1845,133051108499480),(1846,1982519),(1847,711654509138894875),(1848,827014676888993628745944915982),(1849,6862891406993494630427),(1850,837756402310529047),(1851,109412398870107956040917039),(1852,27505239328232134907518990),(1853,100063209406518),(1856,711616023278788623),(1857,122408351372412926619615298),(1858,62569290686942593944789131),(1859,123315045737123898500644930),(1860,100616455266439),(1861,127005875183751),(1862,837770148085809267),(1863,747804643539490373091471999016),(1866,963208628226785770182269026344),(1867,74962256293718159898493070),(1868,411078048925814595148352666896638757109794),(1869,5276061572045281288234),(1870,9335174029561080225960),(1871,1040445877024596103),(1873,170157800778040553344717729201773397532706),(1874,12987070839973862924305),(1875,932341891634380939),(1876,1040455772562309263),(1878,136905574064281),(1879,702608824829468699),(1882,6752197464743073595478),(1883,63145348290970494991996903881989120026),(1884,18136064199188363872485390),(1885,15771320406),(1887,106113408876560),(1888,7708172341677700124820318760296474),(1889,13577312602188029632529),(1890,69293027771475730904177011535785713690),(1894,309519165923789313518227292177),(1897,74055598826993988536762541),(1898,9187564043226247192752),(1901,14020646961053199835196),(1902,36272091640008665855344691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574811,get4 s2574811 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574811 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27024d6c6451071 0x2cc1424a0b8c8a 0x22b614888ac9457 0x2a1e46b859b11b5) (w 0x34ec3ec84610fcd 0x254423187e2951f 0x2b0e32289b89533 0x1fa4275812f0941)) (q (w 0x12863f587c50fba 0x1632563c12f16bd 0x134c71f4acf8b46 0x2ca63268c8695ef) (w 0x140a597c64d11b5 0x199c33284cd07f6 0x25ec60789769697 0xcac62d87f896bb))) (q (q (w 0xcac19687fc96bf 0x3f408087f08657 0x19ac2678e3e8203 0xc82196c59b181e) (w 0x3fc5404b9b822e 0xab40f282829743 0x75400a8e5a978b 0x2fde2f1860097a3)) (q (w 0x17c2601c12f0e75 0xb043dc4c5b8d5a 0x147c5634c6f8576 0x32064ce8d18958f) (w 0x321e0eb8cd50ed9 0x3296148808d1611 0x1d825d7c293175d 0x6cc18d4cc78c86)))) (q (q (q (w 0x241404687d299ab 0x34ee6bb88609a33 0x2b462308ad11755 0x1f726a3c4031705) (w 0x21926a5c7ed0a3a 0xd9c4de4d859b12 0x4bc4bd4d89906e 0x192c3f14e21906e)) (q (w 0x1904470464b8f9e 0x14a43994e479386 0x1b7465745298a5a 0x396e31d89c08a5b) (w 0x1cea72fc63b10c1 0x118c64d4e7d8286 0x3a463e788e11cff 0x3a4e3ee8d4b1cf9))) (q (q (w 0x284e1688a131701 0x2ba2750c64912ed 0x4e44154eab8b22 0x19244c24eb19292) (w 0x299454b860e9d67 0x3b1e0f58da49d7b 0x3b2628f863f1075 0x19aa765c84104e9)) (q (w 0x41c4674ecf8b36 0x81c351410792ba 0xe942c442078d36 0x300c41c4ed18756) (w 0x147c41c4c0392fa 0x7cc01e4ed792fa 0xf602281110142 0x20e2022ce131765))))) (q (q (q (q (w 0x340ac4ed98a5e 0x50c46141598016 0x3b86148821a9dbf 0x39f266ac1b719a9) (w 0x25fc4e18ee38a3a 0x2c8659089b49dcb 0x3092773c63b12ad 0x1b544e98a6b0e3e)) (q (w 0xe741cf8878984b 0x173e16085ce90f3 0x199a774c2ef1925 0x140469e4eeb9c7e) (w 0x3bb632288fa9a7b 0x3bbe00b801b0e79 0x3bc64a985cd12a9 0x21fa600c7931801))) (q (q (w 0x19144d5437386e6 0x20b2779cad912ca 0x24dc4fc49ad935a 0x25e24fcc8911332) (w 0x3bca77ac9b70a3a 0x18bc3324ef78cda 0x2f361118bcc9df3 0x17fa77dc5e117b1)) (q (w 0x95c5e84efd84ce 0x3c06096816c9dff 0x1f92296c52d0ebd 0x3c0e47b885d094a) (w 0x3c1647e82231369 0x3c1e28f8a5d195d 0x5b4722ce4510bd 0x3c2654586dd04ea)))) (q (q (q (w 0x270c41d8c9712fd 0x2bca785c8fd136a 0x270c41d8863025a 0x289c4a94f0d91fa) (w 0x88c4d84f0f91d2 0x286c4324f1191f2 0x2345024f1391fe 0x3c564a587df1be6)) (q (w 0x1c42296c52d112d 0xb22388c76d0446 0x211a78bc1cb039e 0x337278cc8e9012e) (w 0x2c1447c4cdd8446 0x251c297868e960b 0x3dc4b4896f105a 0x255414a87d89e37))) (q (q (w 0x3c7e78d88509e3b 0x3c8642886751ad9 0xa543e8812d0f89 0x4b43d54f239a1e) (w 0x23aa792c36102de 0x3c0c4bc4eaf9d5e 0x3c9e75287da9e07 0x1cea794c6451805)) (q (w 0x3b2439dce7d1ce6 0x3cae324885a9d93 0x1c2a796c0f71701 0x183c34580d30976) (w 0x2a5c0af87b117fe 0x1b543668a6b1576 0x12ee1b08089195e 0x1fa450b808913d1)))))) (q (q (q (q (q (w 0x27a627686451372 0x6400a800f1105 0x18fc07f88169e5f 0xe6416181a49e63) (w 0x2e8423089ee9e67 0x200c27b89589e6b 0x254432189569e6f 0x256431f89469e73)) (q (w 0x1dc431f887e9e77 0x25d64ba8f2e8ee3 0x2a2c36e80d904e9 0x1fac27b87c281b3) (w 0x153c2a88f3708c6 0x1b7435f811e9e5f 0x14ee29d895c823f 0x2a164758a850685))) (q (q (w 0x269279bc63f120d 0x1f42772c63f1dca 0x270a79ec16f0112 0x205a79fc81909ee) (w 0x1b7431f8aa11742 0x34140b74f418eda 0x2d827a1c0ff032a 0x2e027a2c8031a1a)) (q (w 0x14bc41d4f4781fe 0x12945b087c29e93 0x2240b74f4b8286 0x3d2c73a8f3c9e9b) (w 0x153c28e8dc49e7b 0x147479f4f4b8aa6 0x13b44b74f2f9e5e 0x3d244e14f3f9032)))) (q (q (q (w 0x3cbe7978f4a9e93 0x1f0a7a5c0ff1e99 0x5b47a7cb610112 0x1f6c71388509ea3) (w 0x3b9e77389589c4f 0x18022b0c5610fb5 0x307c5a24f539842 0x307e0e5820d0426)) (q (w 0x1fac4dd8a491369 0x3a86750895c9eab 0x3d5e4b78649135d 0x20b27acc4ed101d) (w 0x259a7adc83b0c7e 0x3c2c31f882d192e 0x3d7629d87af134a 0x3692507ca0f12d1))) (q (q (w 0x3bc43464f5f880a 0x38ec5994f6192b6 0x133c34385030b96 0x166c607866b0c42) (w 0x3d9633a89109ec7 0x3d9e0b687591af9 0x301a7b4c67712ad 0x1fa477989b90b36)) (q (w 0x118c23086771a7a 0x154c22b86451ed2 0xc740f98116980f 0x3d127b4cbb30636) (w 0x3d0e08e884f1e86 0x19147a2c67710c1 0x1b747a18ba11ed7 0x301e6038f438eda))))) (q (q (q (q (w 0x19ac7b6c6370a05 0x3074607859b168a 0x19dc33d8d3d1de6 0x3dc666887b89edf) (w 0x3fc7b9c19513d1 0x3dd6322867710c2 0x3dbc7ba86771359 0x3dd622b811d0a8e)) (q (w 0x3dd2717c46f1c5d 0x12043f44f758a5e 0x39da7b7cf6f0cee 0x19ec3ba89b30362) (w 0x24ec44a89b90cbe 0x197e7b7867711f6 0x2d840b780890126 0x1924322811d01fe))) (q (q (w 0x1b743e086451e8a 0x3dd42a9876d0ec6 0x153a3bacc070a8e 0x197a603c7751e86) (w 0x22404986450c92 0x151c07f8b6102de 0x1f043b686dd023a 0x301c3ba854f0ec6)) (q (w 0x27023bacf6b0cbf 0x1dd4603c6450cee 0x3d0e61a866a8eeb 0x2d742cd8f458c2a) (w 0x17b44928ea112fa 0x1db436e8ba09ed7 0x147473e854f11d2 0x3dac79a897a9edf)))) (q (q (q (w 0x19243228f6f1292 0x18b4281866a9e6b 0x25f45ae859b10d2 0x3cf25aec5ed1d42) (w 0x153c0ca876d0dba 0x151c5ae851d0e76 0x2d7677286490c8a 0x3dae1bd837712e9)) (q (w 0x6541438b911a95 0x3bd42e68f6b0732 0x2bac4be897b0cea 0x23e27b5c5470a3a) (w 0x20ba7b7c97b1cfa 0x39f45c08e93032a 0x1f440ca873a9d27 0x5bc0448e9311da))) (q (q (w 0x3dac2a7876d0dba 0x3fc08e8f3516ba 0x3a4e3ba8ee50c8a 0xd4c18d8ced0731) (w 0x88c5e6834505a2 0x1b6477a8a6b14fa 0x27740a186750daa 0x23fc4c089c11cfa)) (q (w 0x3fc3ba86451d26 0x140c1eb8b8499db 0xc1431b831b1172 0x166c0ca8b450cd6) (w 0x65458d4e93981e 0x380a7bac2bd1ed7 0x1a0c32f4e03852a 0x380c4bd465f89da))))))) (q (q (q (q (q (q (w 0x1a0c28e8d4b1dea 0x3cf404487dc9eef 0x153c3b686dd02de 0x4744f486751eee) (w 0x2d747ba80ff09da 0x72432f8ee51e6a 0x4743418ced0396 0x19b469e465f89da)) (q (w 0x2b1c0ca89ac96bb 0x3cc336897d13d2 0x2d7432280ff09da 0x27a62768ced0ce2) (w 0x1b541688a6b1799 0x19d44ee831b136e 0x27044d7898103d6 0x191407f88ff180e))) (q (q (w 0x3b1c7794c078c92 0x301c3368ced8396 0x34f232fc65f13d2 0x3d8c7b949e98cf2) (w 0x153c6018765152e 0x270433f897d0a3a 0x4742a386791de6 0x197c32280ff09da)) (q (w 0x197c339865f13d2 0x3da400d8e928cbf 0x2d1418383051e66 0x300e56e8c0f0b36) (w 0x8c1cc837b1059 0x247c4b088eb0572 0x301e43f896f10fa 0x372c14384010731)))) (q (q (q (w 0x25c2e68461140a 0x23ac4a3896712d2 0x2812200c54712de 0x372e044846f052a) (w 0xe1c1cc82bd0349 0x1a3a749c1c90396 0x9840b1468f8a3a 0x694772c37b0732)) (q (w 0x3c4e78989809e67 0x3bf615c8efd0731 0x3a4a79ac2bf1ac5 0x13d42534e93832a) (w 0x14342a780df09e6 0x29ac55d8763179a 0x13c36a89d30836 0x50c28e89dd16ca))) (q (q (w 0x6545288f268837 0x301c416871512d2 0xb441718023179a 0x259c20d80f7063a) (w 0x247c4b088eb0cea 0x18144ae896f10fa 0x352c7bb8796894f 0x26023cbc5530a9e)) (q (w 0x129a793c8ff0286 0x259a253c6770cbe 0x25bc4b088eb0836 0x181432f80f712ba) (w 0x1f4220dc6750cee 0x5ac04487dd0286 0x36e41474f3d82de 0x25744b788eb0fb6))))) (q (q (q (q (w 0x185c53c4f738a8e 0xc841088f729eeb 0x4742a38e930836 0x19e425386770cbe) (w 0x161422689468837 0x153c4b48db908c2 0x2a5c3b183ff1ec6 0x115c36a89d316ca)) (q (w 0x257402789dd0a3a 0x129e2a3896f11d6 0xb240d283770731 0x19ec2534f63839e) (w 0x2ecc18d865f023a 0x166c7a144a784d6 0x2ecc200c9210802 0x15527b9c56904d6))) (q (q (w 0x1f6c0ca882d1d5e 0x259c60189691b96 0x151c135896f11d6 0x14bc0968cb29eef) (w 0x129c7bb8f729ef3 0x197c08e826b1766 0x3aea253c0f70836 0x20b40ca87db051e)) (q (w 0x247c4b088eb0046 0x199c272896f10fa 0x3d8c2cd8ef29d77 0x23ac011882d032a) (w 0x25bc43e891f12c2 0xc14332854704d6 0x129c16880e705d6 0x129e20d865f023a)))) (q (q (q (w 0x275e4eb8643137d 0x26ae31d863d1355 0x129e253841b1a79 0x2702786cf0d1369) (w 0x18ec3f54ed99db2 0x3dee2cd8b449ee7 0x3aea7bec3031ba2 0xe6415c87b9060a)) (q (w 0xb4456e826b1efa 0x134c31c4ebb863a 0x3ac0718ee51696 0x3d8c0d28f7105d6) (w 0x20b2071c31d0ca2 0x247c4b088eb0046 0x38c0ca896f10fa 0xb442a3826b1d76))) (q (q (w 0x37dc5a24b4b863a 0x255c23187e89d77 0x3b943218a989dcb 0x9d43818a510aa6) (w 0x17ec2728b851a0a 0xe6433382870586 0xec1758303060a 0x9ac2cd8c77001a)) (q (w 0x3ddc2004a9983ae 0x15a475d8a990652 0x2b7418e83211696 0x47432f8d3d0803) (w 0x1faa253c41b094e 0x23f44e1897f051e 0x18ec4dc4b4b9356 0x26d46e589ba9eef)))))) (q (q (q (q (q (w 0x3df647e89c30fd6 0x3dfe47f8223136d 0x188e4d58623137d 0xc846258e23199d) (w 0x333e0e58ec69897 0x2d14698867b1695 0x7240e58da50422 0x474749841b199e)) (q (w 0x2d2e25382bf0a8e 0x2d2c0e68d650c45 0x106c0e58da5199e 0x19ac4eb4b4b894e) (w 0x139427b8da50422 0x129c0e58ccf1696 0x129e20d811d0a8e 0x19ac26783ef0a05))) (q (q (w 0x13de2cd8c0f143e 0x106c33e85691a7a 0x275e2a3811d094e 0x11656e8cd70089) (w 0x106c13589d70c46 0x11844f549d7894e 0x38b463349eb812e 0x2ba44b44b4b9c26)) (q (w 0x2d2c63382870fb6 0x3aec18e8e4b0b22 0x2c5c0b74e2395ba 0x153c416876d0dba) (w 0x25bc4ae851d158e 0x2c5e71180f70cfe 0x34f2716cf771375 0x129c20d865f162e)))) (q (q (q (w 0xfec61e4b1793ae 0xb7c5a285a90782 0x9ac61ec6231766 0x129c20d89d7162e) (w 0x72c0f58db0962f 0x3932763c2bf0732 0x3b1c3118f778396 0x3e0e31d89ba9f03)) (q (w 0x3e160e58e551a79 0x3e1e4dc86431351 0x375e2978dd70a9d 0x3e264e089b31072) (w 0x26bc4d38dd71065 0x19f47c38f890c86 0x307c1cc835306de 0x3e143118f811f0a))) (q (q (w 0xdbe20d84a7162e 0x2c5e3b184631a89 0x366c4ae868f12d1 0x1a3e07b867f12de) (w 0x2bdc71f84d51e65 0xc747258b4b069e 0x151c56e86670d1e 0x4742a38d9709ca)) (q (w 0x275c32f836f094e 0x50404986a68d1f 0x1ccc0b5816f027a 0x2efc3df84670dba) (w 0x25a42e6851d0d0e 0x247c4b0896712ba 0x1c026a2c96f10fa 0x115c0f985851696))))) (q (q (q (q (w 0x3dc5df8321063a 0x25a46a285cd0a3a 0x19fc4b7896712ba 0x199c33e85910c42) (w 0x2d2e1358add0cd6 0x4742a3868f1b2e 0x13d427984e5094e 0x30f44eb865f06de)) (q (w 0x129c20d826b13ae 0x13cc20d8f8089e7 0x151c5dc8d9689eb 0x36c41cc468f89ca) (w 0x7340e58c1f1aca 0x13cc27a868f0c46 0x47420d84a706de 0x7540078e1486df))) (q (q (w 0x151c6cb441b802a 0x13ce3158a78894f 0xc6c5d9820d0731 0x18ae336836e89eb) (w 0xa1c416821b1d7d 0xc4c4ae8399158e 0x19c407b88eb12ce 0xdbc32f8ccf0cde)) (q (w 0xa1c588468f8c56 0x2f341cc82230e26 0x23ac189896712ba 0xb4466786710cde) (w 0x1a3c19081d7063a 0xc4e1b7862b0cbe 0xa1c15b821b0fb5 0x259c4ae887f0732)))) (q (q (q (w 0x199c31a869111d6 0x365c66786710cde 0x4742a3831309ca 0xc4e315836f0cbe) (w 0xc4e189862b1de5 0xc4a315cc090e29 0x303a189c36f0ce6 0x2134795859b1e8a)) (q (w 0xdbe1898d6d0626 0x206c32fcdbf0e29 0xe641a98da91816 0x2ecc16882e31a4e) (w 0x1a3e33a885d04d6 0xdbe189836f10a1 0x3d042a787751b09 0xdbc4288313023a))) (q (q (w 0x39121b7c313109e 0x17345a08a4b1c1e 0x16445a2477590be 0x6542fa8f6313af) (w 0x206c6d48399050e 0x333c33d88530c1e 0x19d4430864310b6 0x151c135877510ba)) (q (w 0x11844328847023a 0x2c46189884f10be 0x164c0d8828b0dcd 0x173473b8b41145a) (w 0x18f431d8daf10ba 0x2b9c54b8b1110c6 0x1d943588a650f82 0x154c3b687630ece)))))))) (q (q (q (q (q (q (q (w 0x20fc1b7885f08c2 0x213c423886510ae 0x13b4428428b8626 0xa2e189828b06df) (w 0x140c15f88691805 0x19ac77e835d099e 0x1a3a2c9c59b181e 0x35bc43286751e6a)) (q (w 0x151c135859310b6 0x211c4268859023a 0x206a145c28b0626 0x2b9c64b87751c5e) (w 0x153c3b687670d62 0x19dc42e88531b0a 0x18f642f88650cea 0x1f1c7b189d715d1))) (q (q (w 0x4742a3826b1c8a 0x214a347c31310be 0x2cfc307885d0cf6 0x1d943588a65152e) (w 0xd842a7876d0ec6 0x1a3c0ca881b0a5e 0x211c31e8861199e 0xc4c145885f10ca)) (q (w 0x39145c887c68c7b 0x1c442a7468f90be 0x206c168852f06c2 0x1a3c74981951766) (w 0x4742a3826b0b9a 0xa2c42f884710ca 0x35ba145c63d0626 0x216c145885d0cea)))) (q (q (q (w 0xc4c1b783130c7a 0xafc2cf8d308517 0xa2c550463d8392 0x321c6d2428b8626) (w 0x39143e38f63142e 0x217c08e854704d6 0x153c30989f08dcf 0x206c737851f1716)) (q (w 0x19c442986e7032a 0x19bc42e822301e6 0x333c1898861108e 0xc4c1b7828b0cda) (w 0x184e14583131ae6 0x218c72f866d0515 0x393a145c3130c26 0x320a27bc54709ee))) (q (q (w 0x1a1c59f862106a6 0x1d9c3b28ae7152e 0x65440d852f0a9e 0x17343478e4f0b9a) (w 0x218408e84f710be 0x217433c856910ca 0xdbc189828b0cfa 0x3ddc022436f8626)) (q (w 0x21841b78d7689ef 0x19cc189828b0cf2 0x3b8c43f428b8516 0x18bc4ba889f1a42) (w 0x303c33b863d1dfa 0x1fba189c6750b36 0x372c3e18f79032a 0x2064408836f9026))))) (q (q (q (q (w 0x18f614586138ff6 0x1f9c1b08089037d 0x23e44d88d0f106e 0x2eb450b468f937a) (w 0x20d43f2812d0112 0x3de43e246e791ee 0x1c462e68b910fa2 0x88c0448aa3142d)) (q (w 0x1b9c38888ff0fda 0xe64143819b0d1e 0x197c57946e78322 0x26c40c88d0f106e) (w 0x3cb232fc9bd11f2 0xb443b6831d0dba 0x20d429780230a9e 0x24cc44689950322))) (q (q (w 0x1f123bac8f7136e 0xa5479187d10aaa 0xa540df45558e22 0x20f43f6812d0112) (w 0x6440cd855511fe 0x1b9c1a9865f0eea 0xc4c33a863d0aab 0x18f614788068627)) (q (w 0xdbc16186770f86 0xdbe33a88110732 0x14740a189f30a9d 0x25c230874c8cbf) (w 0x1c4633b88068dcf 0x88c1b783530cbe 0xa2c3fd88191022 0x1ac47ae436f8cea)))) (q (q (q (w 0x19dc575854f0eda 0x64433a83130a8e 0xa54552431386de 0x20da1b7c089142e) (w 0x24dc44889990046 0x206232fc9bd11f2 0x48c3e187fb0c7a 0x3aec18383990586)) (q (w 0x166c607866b168a 0x1004609876c8c7b 0x14740a18e7d0a9e 0xa2c3fd8819100e) (w 0x1dd67578e268803 0x1f843e480230f89 0xdbc3f687d10faa 0xc8416881d70cbe))) (q (q (w 0x1b7479e80f7063a 0x644575854f0eda 0x18f4200819b0a8e 0xc4c667867b0516) (w 0x1fbc3588ebc8803 0x6543b687630eca 0x147414787c30a9e 0x1fec40c8815100e)) (q (w 0x208c09788ec851f 0x1284044816d093e 0x153c3b686dd0eea 0x10042a3819115d6) (w 0xa2c189867b051e 0xc4c145828f0336 0x164c7a1428f8cf6 0x18ec40b44018b36)))))) (q (q (q (q (q (w 0x203440a8401093f 0x10062b4826b1002 0x166c33581231d75 0x151c20084a19a7a) (w 0xc4e14783130516 0xa3c18985550c25 0x1aac1cc428f8516 0x86c25282870daa)) (q (w 0x25fa189c1430446 0x23aa200c4eb1d92 0x259c3ed895d0626 0x66c0c88401094b) (w 0x3b3c33a8677094e 0x34f2200c28f09ca 0x155627284a79d9e 0x2bca200c401051e))) (q (q (w 0x297a2c9c6d514d6 0x1f0c07b808908de 0x204c2a3826b01c6 0x201c28e8143032a) (w 0x333c40c87fb0cf6 0x100433a8815093e 0x182c3d040e38516 0x1a2c27884bf0602)) (q (w 0x11ac3668a9702be 0x5ac60c86d508ce 0x8c168831d01ee 0x1fbc297812d06c2) (w 0x1fec40c881301c6 0x151c40587f30ffe 0x38e200828f0516 0xc0678b83070731)))) (q (q (q (w 0x2e140938f291e3d 0x161426a8aed0092 0xc046d2863903e6 0x19ac33a8ccf04d6) (w 0x2bac1c084e50cce 0x38c0c885470cf6 0x38c0cd828f0802 0x12fe33a8d3c81c7)) (q (w 0x372c47640e381c6 0x3dbc4c089790fba 0x19dc2a38aeb0e76 0x38c20086130322) (w 0x372c47544f18516 0x259c3ed863d92de 0x15ec278865f9582 0xa3c27280e30cd6))) (q (q (w 0x38c20086130336 0x1d3478e44f18516 0x341454780f7147e 0x1245c2865f024e) (w 0x7cc2c284d515da 0xc046d2863903ae 0x199c135857b0a8e 0x2ee4309866b0b42)) (q (w 0x38c200828f09ca 0x184c0cd84f10516 0x13c607184010516 0x259c3ed863d12d1) (w 0x18f67be84eb0c27 0x20447bc81951a7d 0x18f43fd88191026 0xa3c20080e309e2))))) (q (q (q (q (w 0xa3c31e819b0516 0x38e27880e30802 0x9d2147c6431029 0x1e4c5458ab710f6) (w 0x100614a8d090f3a 0x2c6a278c6751de5 0x369231ec1c90426 0x13c232fcadd1aca)) (q (w 0xec0fb46ab81c6 0x1fbc50980228e77 0x1d363ff87f31016 0x1f265d98dcf1b49) (w 0x1fec3e183130e21 0x65414586ab1022 0x1d3409685928627 0xc4c14747118fde))) (q (q (w 0x2064408880f0e22 0x38c355828b0ff6 0x269c6e587e2851f 0xc4e4d488f5135e) (w 0x20ca388c191051d 0x222449789910046 0x184a011c8f5135e 0xb8c3558649180e)) (q (w 0x9ac5d982d10046 0x184a011c0e30e22 0xe6415f83130c92 0xc4e0e581c9070e) (w 0x1c4407186ab0046 0x353a011c28f0336 0x2a6419046138b9a 0x19941cc81230592)))) (q (q (q (w 0xc140e783030cce 0x9ac1898bb30f92 0x8c14786ab01c6 0x8c07186230e22) (w 0x1fc2011c28f0336 0x38e011828b0322 0xa3e7678963181d 0xa3c42f8e451d99)) (q (w 0x21740cd852f0f8e 0x211c40d83610cea 0x1fc40718aa110ca 0x8c53b80230516) (w 0x39aa011c0231b22 0x3cc14588170cda 0x19b401140e38046 0xc4e600866a851f))) (q (q (w 0xdbc13a84e513ca 0x11bc0448da503ae 0x3c5c1478815093e 0xe640ca82870f86) (w 0x38c40987f104d6 0xa2c011837f0322 0x2054322880481c7 0x2ba21b7c28f0516)) (q (w 0x19c44bf437f852a 0x191428f897c893f 0x66c25246ab9e52 0x19bc33889ad0d56) (w 0x26e43738956894b 0x277441746e78c8a 0xa3c25247119702 0x38e01180e306de))))))) (q (q (q (q (q (q (w 0x8a147c6511a79 0x2012011c0e31af2 0x19e440a86450516 0x1282071c28b0046) (w 0xa1c568428b8cf2 0x392c75d8c670b22 0x25a478d89470a5e 0x6444d686e712de)) (q (w 0x3dc563436f8046 0x12d428644a19c46 0x1ed41f28a651696 0x16443108687177e) (w 0x1284272866b0cce 0x259c4ae85cd025e 0x2bac355896f12d2 0x26b41b7867f177a))) (q (q (w 0x64433e85690a8e 0x33441458d3d0046 0x38e01180e30cf2 0x38c77986790045) (w 0x38c32889e881c7 0x84c2c540e38046 0x28c4139428b83d6 0x38c339802286df)) (q (w 0x8c33c8a7681c7 0x18b4281402381c6 0x19d47678c0f18c6 0x3d746cb862a81c7) (w 0x8a250c54715d6 0x19dc25084a582fe 0x12d62a380e30cea 0x18ae4d3864912cd)))) (q (q (q (w 0x2544355c08d19b9 0x251a373c8f50fc6 0x192447587db0d56 0x302c50a46ab8dce) (w 0x1db4358862b150a 0x180457584570aa2 0xe641a982670cee 0x151c3288f710572)) (q (w 0x5fc67782e305a2 0x8c25a826b0cea 0x128633b84a08dcf 0x1b9e25a86e7139d) (w 0xb8c37381c91639 0x9ac25a817f19de 0x16ec50f44b58046 0x140c71d83ef1666))) (q (q (w 0x1b9e7678c0f099e 0x1d361d3841319a9 0x20b44b7860f12b9 0x34f23f9c8eb12d6) (w 0x1b9e25a85470dce 0x318c400c4cf0a05 0x3352402cecf181e 0x34f2406c3a70822)) (q (w 0x151c25a86e7100a 0x3d2431d8ed88dcf 0x1b9c25a8ef2902f 0x1b9e2e68d5a896b) (w 0xa542fa82ed0f6d 0x26c43f2883506c2 0x336a176c8f7136e 0x1ede1118ce71682))))) (q (q (q (q (w 0x21ee40984ed12d1 0x26c43f2846f05d9 0x1f14237883685db 0xd8459f897a90ff) (w 0x11bc47c488d992e 0x227e43f888d0fa2 0x22343e28295106d 0x23e2446c6b10f6e)) (q (w 0x227c44687d103ba 0xbcc51441dd8d62 0xd1413785d10402 0x17cc2fa84a3068e) (w 0x108c09c829508de 0x260441e896f137a 0x268c47f87ed1efe 0x2b9c54b82ed03ba))) (q (q (w 0x1d9454586b114ca 0x1e5c3b687630ece 0x151c57586050616 0x115c2298a8e8f2f) (w 0x227e6cf8966911b 0x1d945738a9703ba 0x22342a8876d0ece 0xc7418d81770b0a)) (q (w 0x3cfc6dc86670c2e 0x19dc575879709ca 0x12d433a80230a8e 0x19d425041dd894a) (w 0x20b20eec4a503ba 0x23aa250c8330c92 0x1f6a3cbc7fb09da 0x18ac68086491492)))) (q (q (q (w 0x27d443f852f06c2 0x25d62e68a4a92c7 0x26563158d010942 0x380c47c496392c6) (w 0x3d5c4b187d111ee 0x1ac4605862a92c7 0x21fc1b0868b0f7e 0x13b441649d78a92)) (q (w 0x275c4ca49f18fde 0x3cfc3cb86670c42 0xb4425a896309ca 0x77413584a519de) (w 0x258a4cac6750046 0x1eda4b1c5471b2e 0x1f1441a8837052a 0x23f414a86e68f6f))) (q (q (w 0x1fec3e888f711f2 0x12d44ca89628dcf 0x77633a81dd094a 0x1fa4310848906fd) (w 0xd84322868b1372 0x1db435889ad0fe6 0x1d9454b876314ca 0x282c2a38aeb0a9e)) (q (w 0x1ac43b28a970fe6 0x153c3b18a650eda 0x1fcc776854715d6 0x1d943588a65152e) (w 0x2bac2a7876d0ec6 0x13b440344898a8e 0xc7416887b1150a 0x29442a8888d02ee)))))) (q (q (q (q (q (w 0x1a2c3df87bd0d62 0x16144f8879706c2 0x199c31083011b4a 0x12242728f3f1b72) (w 0x9ac25a81dd0046 0x34f4252854715d6 0xe62244c1dd0cf6 0x197c6778f170606)) (q (w 0x8c13584890c46 0x122625281dd096a 0x1fce5a283010cc9 0x22363e2837f106d) (w 0x302c59f860b1371 0x2b9c54b82ed0d16 0x1db43b387650d62 0xbb629783610a9e))) (q (q (w 0x258e3f6837f1379 0xbb43e8837f11f1 0x1f6a176c88d12c6 0x154423787c309da) (w 0xd8434587bd14a2 0x3cfc43d89f10a5e 0x139433386210f2e 0x9ac3f9859105da)) (q (w 0x77425a84a50912 0x1ede43f87b685db 0x1a2c7aa86130d19 0x2b9c54b87b706c2) (w 0x153c3b687670eca 0x184e3738e2d102e 0x365c3098e5b1385 0x1294244854705da)))) (q (q (q (w 0x33a20eec4b503ba 0x772176ccd503e6 0x8c0c280230312 0x13dc33e880483bb) (w 0x1d843228ce28913 0x2344ac44a58226 0x38e43f444b58fd6 0x184e055817889ef)) (q (w 0x122469e46e782a2 0x7741358679030a 0x12a244c0230a8e 0x19b4434404b842a) (w 0x1ce605a8738842b 0x1fd23dbc26b138d 0xc2c08047bd821e 0xf0e1e18d6a8203))) (q (q (w 0x35421e3c3c71875 0x72c72a47f581ce 0xe0e2d38382900b 0x2b4a40bc0f31eed) (w 0x15b460648699ba6 0x1b3e1e086ce90ff 0x1562446cf231c89 0x6ec1924559839e)) (q (w 0xc960e885e48377 0x35922f2c1d11afd 0x2b74194499595ba 0xd766e9835c8653) (w 0x1b3a1e3c3bb078d 0xaec2f243b98772 0x12561e084948bcb 0x25a2252c1150949))))) (q (q (q (q (w 0x19e477946cf9586 0x17343f249c783ba 0x1b3c1bf85f113af 0x153c4b1876715ce) (w 0x275e23789d692c7 0x1a1a4f8c5f50be2 0x294454b855113ae 0x18844f8879b0f2a)) (q (w 0x139479f887b0cce 0x19e40c2818912c6 0x19fc57584890cfa 0x151c011817f03ba) (w 0xe641b5801492c7 0x12944b1828718ce 0x15a45de81850792 0x27a43f985910cfa))) (q (q (w 0x151c0ee8679138e 0x9ac01181890912 0x20c552854e894b 0xf14576888692c7) (w 0x199c56886391b36 0xa1c4b184e510f6 0xb7c0eb858518ce 0x5e418e83211c96)) (q (w 0xf243f98591094a 0x19f40c2818913d2 0x2bac13584890cf2 0x8c0bf81dd0cfe) (w 0xc72244c9c70a8e 0x8c2448173069e 0x5417641dd83ba 0x129633981dc8913)))) (q (q (q (w 0x32624b1c46f1bd1 0x2e443e849c78272 0x2d8c24449d791f2 0x16c4138448983aa) (w 0x22fc474808d0882 0x199433586330a06 0x1d8c2c88a8b156e 0x285c237837f0eda)) (q (w 0x23dc47c87d113ae 0xb6c27b42718a8e 0x2a2c13782750446 0xb6e54785530eda) (w 0x275e2298ae308a9 0x199433586330a05 0x154c4b18a0893e3 0x9d43818a510a9e))) (q (q (w 0x27c42c289d70106 0x26b416d88bf0ce2 0x6240bf854704e2 0x75c0798569030a) (w 0xdf41cc82871b4a 0x129467687c90912 0x34f40118add04d6 0x19143ed427183ba)) (q (w 0x1e4c2fa846f0fd2 0x227c111826f13ca 0x1e5c43d8db90b22 0xdf41cc828704e2) (w 0x36943e481d70912 0x6140c48add0a8e 0x129469e8ced01e6 0x9c6135802303ba))))))))) (q (q (q (q (q (q (q (q (w 0xb6e1bc8f170731 0x62416d866f04e1 0x34f4079802304d6 0x9c60ee866d03ba) (w 0x261a1bcc2570479 0x63450844898b9a 0x6543ef44a584e2 0x275e1388a1092c7)) (q (w 0x1b5453586791e19 0x19d431f8f3102de 0x19dc7ae49f18112 0x19d436a8a6b0cf2) (w 0x27cc33c877493e7 0x67c550856113e2 0x34f44eb81990342 0x19bc4c344a5894a))) (q (q (w 0x12965ae84a48eeb 0x1efc59f867715d5 0xd844c489c519ce 0x6240c2883101c6) (w 0x19d44c3822302fe 0x263c135867911de 0x5bc4e28a3293af 0x202407180ff1312)) (q (w 0x23bc33a89870446 0x1f7c044826b0cf2 0x4b42c9816c81c7 0x2240718a371062) (w 0x19d44c383890fbe 0x38e4c7867911de 0x20c42c9c36116dd 0x38c0cd81951012)))) (q (q (q (w 0x88c4c789d710aa 0x19e44778675130e 0x19244c589850cda 0x1294138895f0c8a) (w 0x12ee29284ba81c7 0x12ea4ebcca91d9d 0x1b4c2f849f1825a 0x2242e6829502de)) (q (w 0x1fa44d989b901fe 0x1b4e32288151382 0xa542f880d90f39 0x259c4b480890b9a) (w 0x1644369896f0fb6 0x1fd2369c26b0fe6 0x34c47258f69072e 0x1b4c66b859b065a))) (q (q (w 0x68456e826b0cfa 0x38c0c68a77033e 0xcb62528ef3100a 0x45c21680131961) (w 0xe41e58bd91782 0x133c75d855b074a 0x303c2cd8ecf143e 0x9ac2b486d30786)) (q (w 0x12940cf81a115ba 0x38c0c68a771de6 0x23ec4f8897c8787 0x2572369c9c10fd2) (w 0x1f6c4758eaf0976 0x19ec369864512de 0x1944185832d0786 0x6644d681a1094a))))) (q (q (q (q (w 0xcb6071818d14ee 0x3fc0448295147d 0x191440a87e91372 0xa54111836e8787) (w 0x25a44758eaf0112 0x75c1e187db12ce 0x19bc16d86731b4a 0x9ac53b832d01e6)) (q (w 0x12940cf81a10332 0x17c2196c0e3031a 0x339c3ce87bf1db6 0x88c42f8e450b9a) (w 0x35043178d268787 0xf0c6c08c0f0fee 0xd8442d867510ba 0x219440d88470c92))) (q (q (w 0x19e456e8851109a 0xa541b081be8787 0x23d456d84bb8112 0x12ea369c9af0fc6) (w 0x1f6c25dc8eb1d5e 0x1284369864912de 0x2bc2369c62b1a02 0x45c78787f39baa)) (q (w 0x2d04174845708ca 0x2b9c53e831b0642 0x5bc51f86d903ae 0x23dc47f87d10112) (w 0x1fba4f8c6791cea 0x1c0c09686db090a 0x12161118a2706de 0x2243e285930f85)))) (q (q (q (w 0xc6a4f9c223090a 0x1b540eb8a6b1506 0xd840448b81147e 0x20d43f280ff025a) (w 0x1212408c9f31022 0x20443f689b70112 0x121633c868f13e2 0x88c78882950fc9)) (q (w 0x1b5453583450d1f 0x2c141cc8f5106a6 0x19e42428287111a 0x259c25d8968890b) (w 0x12144b7882d0fb6 0x36da242c6790da6 0x5bc36a8a6b1816 0x1aac0eb832101ee))) (q (q (w 0xd4c1338f531a0a 0xb8c7b882b90732 0x9ac3158bb305a2 0x647b444bb8ca2) (w 0x166c31786171dfa 0x121458f84bb181e 0x19d4135867915ba 0xcb40d081990786)) (q (w 0x1294071819f031a 0x20f2196c32d0cda 0x149441143c38272 0x224657448591da) (w 0x21843f4897d1072 0xdb41b58c80894b 0x72c1098b448977 0xf461e889768d57)))))) (q (q (q (q (q (w 0x2812369c4651a0d 0x4e4659481188ca 0x20cc09c897693e3 0x281617281b693e7) (w 0x23ba2d6c1ef0b59 0x20da275c8eb09d6 0x2826409885f1e8e 0x282e0f78acd1795)) (q (w 0x1221dfc3bf10d1 0x2b469a404987f2 0x21a630e831a87f3 0x273c2d68a1383de) (w 0xcb469e82050556 0x20cc7a3885a943f 0x28b64b288f5101e 0x28264b48a0911f1))) (q (q (w 0x273a518c51d0a9d 0xcb41028a1f1416 0x2c7c42183be943f 0x2dca421c2b31566) (w 0xdec69883bf0422 0x8141598ab31086 0x282a421c6750cf2 0x287c42182050566)) (q (w 0x255a421c32d1a7a 0x4bc0b44a378116 0xa540d087ec82d3 0x343c5ed87e69493) (w 0x297e0c681a110be 0xe6203fc1cb00fd 0x25f2541c37b054a 0xa544084a858cfe)))) (q (q (q (w 0x2a661b086ae9023 0x206c429852513e1 0x27c642f884710ba 0x2a8e4778f15130d) (w 0x27f2552c2ab1795 0xc0f14ac3951e 0x6bc3608a290dda 0x15ac2b78d868007)) (q (w 0x92c17981fd0006 0x289c5e6834504ee 0x29ac5988a7d0446 0xe0a186d50db2) (w 0x5c1d380b708a9 0x2eca0d7c011074a 0x19b431141fd8a12 0x13ac47e424b9086))) (q (q (w 0x2eac5338d7c85e7 0x214a284c1390a3e 0x297a2b5ce6f08da 0xc2f44a5f8332) (w 0xcb41024a67812e 0xd422583da865b 0x34942c7828317ee 0xcb415981ef1b82)) (q (w 0x3b1c2b485750b3a 0x19bc50f866d01c2 0x3472070c8430496 0xc6c5e582e505be) (w 0x279c50d424b83de 0x794033432d9d4a 0x210e173831c8b3b 0x281a37ec6fd0721))))) (q (q (q (q (w 0x27c45949e78e52 0x1db432d89e6943f 0x196e14985531786 0x196432e8a010be9) (w 0x12e439b46598526 0x241225cc50f0a1a 0x197648889091c0a 0x58a3d4c7a91a91)) (q (w 0x1bc63d49e789aa 0x2b4e0c788149403 0x1672571c66d135d 0xffc5d1459d855e) (w 0x2c466328ea295d3 0xd12076c0ed176d 0x19434e4b1b86b2 0x2fb41a1406580da))) (q (q (w 0x6040ab4b1d8e2a 0x102e2058b4c82af 0x2cce0f680b3194d 0x525a5c1530c25) (w 0x18c2546cdfb151a 0x3d40b1463185c6 0xe941d3844c9747 0x15d42bb85fc889b)) (q (w 0x10445c385148aef 0x281c1498a3a975b 0x4c2578bac9477 0x2eb62b48a43016e) (w 0x22ca205c3a70815 0xa4c2f848b38156 0x20ac54c88e8976f 0x4041af4bed909e)))) (q (q (q (w 0xd7e2328c888203 0x2c2a408c08d1021 0xd9c59f4bf78546 0x162c1068d629803) (w 0x1152601cb2b0b36 0xd9c5fb4c07882e 0x3026562820497ef 0x23123d4c7a91af9)) (q (w 0xf0c4c0432b8656 0x24642e68d708787 0x20944848911120a 0x50c2864c0d9226) (w 0x304e6948b408a1b 0x1ea260fce61119d 0x1d7458e47a98286 0x299454b8ec0963b))) (q (q (w 0x4e41b0892c9877 0x812632c403187b 0x88c6324c7b8552 0x88c1ad8ca4990f) (w 0x32c61118ca49933 0x23458bcb170aa1 0x18bc5e34cdb88c6 0x1c7c4e985e899bb)) (q (w 0x28d461f4ced840a 0x29745ed4a358686 0x10c43eb4a5d88c6 0x1f2c1e68c488faf) (w 0x1f045738d490b66 0x11843da87bb156e 0x16ce2018b3f0b9a 0x1eee59f8a6f1af9))))))) (q (q (q (q (q (q (w 0x812537cd5910bd 0x65c3f64c49812e 0x1226244898899df 0x341e1a0830d0979) (w 0x349e4a4846112f5 0x3292694c40316ed 0xd644964d3586b2 0x196432d492d8272)) (q (w 0x196e1ac8afe8cb3 0x1a8a57fc2b50505 0xa4c1c64d3f8662 0xe640ca8f169a8b) (w 0xe36143838c9a9f 0x256a506ca0d1225 0x298434a48b7916e 0x2f562018bd49aa3))) (q (q (w 0x263a0f3c1e7159d 0x354459f4acf8912 0xa4c78c82729aa3 0x22c15189de9ab3) (w 0x356e6bd885c93bf 0x394a6b2cb7b0639 0x2904607859b0bc6 0x35b60188e409ad7)) (q (w 0x18041ee842d1775 0xa04102442d88fa 0x3f408088449777 0x31c42bb840a81fb) (w 0x99c300410188fa 0x31c615c83990ab6 0x187a6b7c2e31ee1 0x31c46b78d659aca)))) (q (q (q (w 0x19dc32886650b4e 0x30f62928c3c98e3 0x30f26b8c03b1c61 0x23d261ec4030446) (w 0x2eca6b9c83306c2 0x7e2022c0451ba2 0x14cc2ae41f98066 0x4042998b369aef)) (q (w 0xee423e8ed5089a 0x100c73889668773 0x5ac4ee8e729af7 0x360674087da9aff) (w 0x21fa6c3c08b02dd 0x17d42f98d9b84a2 0x36c654288fa9b53 0x36e64be86711381))) (q (q (w 0x2c026dfc3670d15 0x2702580c3150622 0x19cc47d4dcb8ce6 0x25f26e8c9c11b9f) (w 0x37a628f8dd78ce2 0x2962701c17d0fd1 0x129252cc4030446 0x1b6c0c68199175a)) (q (w 0x9d40638703058a 0x22f422881d70106 0x2e3c14382631752 0xed45218c430b16) (w 0x15a46a08bd917d2 0x2d3465484f90906 0x237449e899d1d9e 0x3bea5d4c59b1cda))))) (q (q (q (q (w 0x178c5ec44838906 0x31343198c8105ae 0x31142418b4d178e 0x24f44ce859b1752) (w 0x2f2c10244839de6 0x2ea25d6c2871753 0x22f25d4c287052a 0x2f2c25d8f5f196a)) (q (w 0x39b446e893d0732 0x32b40eb8b9a8977 0x2ea445e82c904ea 0x24f44dc8ef30fd2) (w 0x39b446e8dd50106 0x2e6e65c831a8593 0xb240568cc103de 0x5bc36c8a7d0976))) (q (q (w 0x205407f80831baa 0x1fa45d4886112d6 0x39b446e89b91de6 0x8642c942c9927a) (w 0x26741258ac511f6 0x25ac73688dd127a 0x17344d945939de6 0x16446d2867d0be2)) (q (w 0x27044dc8f17168a 0x29f425d8e6d11ba 0x5bc0eb86d915ce 0x164c45e8089147e) (w 0x3fc4e088050592 0x2ea4430896b102a 0x23744dc8ef30fd2 0x15622c9c93d1cda)))) (q (q (q (w 0x329c6d287990c6a 0x86c10281ef0506 0x15a44d982c9117e 0x19bc4be88fb199e) (w 0x2ea42c986710ce6 0x24f40cf81a10fd2 0x120c4dc8e6d11ba 0x1822164c8611de6)) (q (w 0x19cc4be88fb1596 0x156673688dd0ce2 0x274c1a68b8111f5 0xe44041871f158a) (w 0x15644e08367148a 0x2f2c07b831b050e 0x237449e8cc103de 0x23ea2acc8391cda))) (q (q (w 0x3d1c6d845938cfe 0x369c2fa460997ce 0x19ac25285910a66 0x20541c084ff033a) (w 0x1c944e98ae70c12 0xa4c49e899d0e3e 0x3bcc4b58559117a 0x245424189b910c2)) (q (w 0x2b2a252c8390592 0x18261b385599b96 0x1a545d648059072 0x20142528bad8722) (w 0x24f441c82c9122a 0x120c4dc8e6d11ba 0x378c6ff42c99de6 0x2b1414184a584ae)))))) (q (q (q (q (q (w 0x2914102808303de 0x390c6d24be7915a 0x2b14056876116ea 0x39b446e81ef1456) (w 0x28ac2528bca9457 0xa8c5f38353127a 0x120c48a87e91372 0x1d2515ce6d11ba)) (q (w 0xfc06180bf08d2 0x1bac35b81e30002 0x9cc12286a30382 0xccc36c86bd14fa) (w 0x36ac0b78a3f05f2 0x2f9c51588bd0112 0x20543f480ff0546 0x6640c98197122a))) (q (q (w 0x2b6477982c902b6 0x237444a899b12d6 0x218424189b91cda 0x30c1f18442807f) (w 0x2b9c35e87451b52 0x22b436c82f90666 0x25c07f8ba113be 0x1d2c3c940bf8526)) (q (w 0x19ac2c88ec30f3a 0x387405f881509fe 0x26e432888950fd2 0xfc4ab80970906) (w 0x182452240bf90c2 0x65c40a883901fe 0x255c04b80bf033a 0x26e41498861007e)))) (q (q (q (w 0x2a6a05fc96b0906 0xe4c12881ff05f2 0x1c7c2f882750722 0x1b644e98ae714fa) (w 0x15ec05f42c98526 0x11a607b8d86817f 0x163a304cd9d0ccd 0x35b401c8b130b8a)) (q (w 0x13fc16f81170016 0x18246608bcb0636 0x8140f7893d16ea 0x1d2e73688dd017e) (w 0x13f4660803907b5 0x26821edcbb903ce 0x369412b8d6d1c6e 0x277e0f78cc11796))) (q (q (w 0x24f43a583db1902 0x81401f8e6d11ba 0x365436c40bf817e 0x22c332816f0b22) (w 0x3dc14386f7060a 0x33045e58da50636 0x24f44ce824b03de 0x1d2e73688dd122a)) (q (w 0x19944f28591084d 0x2ea478b83010976 0x23744dc893d0176 0x1fa2213c1cb1cda) (w 0x22f404b84270342 0x26e405f89150e96 0x218401f89570906 0x1b742348320884f))))) (q (q (q (q (w 0x3424382879d03ae 0x5a46eb4469812e 0x66441c866f1366 0x25ac07f8b45012e) (w 0x24f45d484690b22 0x109c0d087e91c3a 0xfc4ab874b117a 0x67c40a84831372)) (q (w 0x39b446e80bf122a 0x62c01fcef310c2 0x22f427b8704817f 0xa8c1908cc103ae) (w 0x38743f48e6d11ba 0x109e0c6891482d3 0x164405f84bb82d2 0xfc24189b90cd6))) (q (q (w 0x164425d474b9de6 0x3bcc01f84831372 0x19bc2b48c348977 0x12ec6fb86651646) (w 0x24f473688dd1de6 0x13dc13a44bb8e96 0x23740eb81ef117a 0x14f4221474b9cda)) (q (w 0x13de3a5895709ee 0x12ee01f818b0975 0x13da515c49b0e15 0x2adc5738ec30b22) (w 0x255c38f872513ca 0x13de3f482a31c3a 0x2a6e1b381811071 0x27040c086731595)))) (q (q (q (w 0x3bcc27b86951536 0xfc05f84831372 0x19c5778ac49537 0x8140f783db0152) (w 0x120c1c480bf1536 0x45408987611de6 0xfc73688dd0976 0x25f2213c03f084e)) (q (w 0x210455a44bb8cf6 0x20c05a8177117a 0x5e254dce6d11ba 0x201454d81131836) (w 0x2fc3f482a30302 0x120c0c689151372 0xfc2138e6d11ba 0x2c4e2b4858e95df))) (q (q (w 0x2f9e0f983d90cfa 0x2b125f4ccc10409 0x12960f78067094a 0x88c2e883331a0d) (w 0x115c45989b31b06 0x24ec4cd85f50be2 0x19aa656ce6d112a 0x24f44ce88b31472)) (q (w 0x109c6168aef0ec2 0x39b446e803f1de6 0x88c0eb86fc996b 0x32d42b489b30b16) (w 0x61c40a8cad0b22 0x1c94573871f0e1e 0x1d8425288bd0722 0x201454d8c2d15de)))))))) (q (q (q (q (q (q (w 0x26e43f482a30302 0x63405f857b122a 0x120c01f8ef3084e 0x3002213ce6d11ba) (w 0x25f44e089b30a4a 0x23ec33f86730cfa 0xe443908a97084e 0xa8c0c08839100a)) (q (w 0x63448a80bf0fd2 0x34f424189b9007e 0x2fe04f8452807f 0x20e41c78b710ab1) (w 0x9c41498914884f 0xfc4c58e6d11ba 0x2b9c29a85f48907 0x372a252c16b0db2))) (q (q (w 0xfc4c585358a3a 0xbe41048d9a8ab3 0xe4c1c885f30bea 0x1db43b3872915ce) (w 0x64448a85590aa2 0x50c09788fb1072 0x24f45d48895094a 0x237476789b908de)) (q (w 0x129601f898b1cda 0x114457884110ec1 0x10941058bf88ab3 0x17cc2fa80c30aa2) (w 0x274c57386bd0ec6 0x82e237816f0db2 0x2dac24b880d1985 0x23742ac8aed095e)))) (q (q (q (w 0x28dc779803f1cda 0xc6c0888cb900d6 0x8140f78ac51982 0x25f410580830112) (w 0x24f43f48ba9094a 0xfc4c5893b1336 0x39b446e8ecf1372 0x8e42b4406b9de6)) (q (w 0xc6c0888cb91342 0x8140f78ac51982 0x237449e8957012e 0xc6a252cef31cda) (w 0x19ac3338585145e 0x115473688dd0cfe 0x20e235ecef30822 0x262c28f8805831e))) (q (q (w 0x18246d2480d807e 0x120c0ec89c0946f 0x1d6c45e863315ce 0x142c4d98ac50796) (w 0xffc3a6806f081a 0x39b446e893d133a 0x120c2fa41d98ec2 0x2b143ad88bd15ce)) (q (w 0x26cc39b82350a16 0x27045df85cd0baa 0xf2c31b86331902 0x764228845708ea) (w 0x2ee41c085910c42 0x24f44ce866b0cce 0x10ec76789b91336 0xf43b0880d009a))))) (q (q (q (q (w 0x1af44be8e6d11ba 0x237426b803d0ec2 0x136c0358ef31cda 0x13a42808da109ce) (w 0x192431f803f1316 0x270201ec4e510c2 0x384c45a88fb1882 0xa1c15382ad1902)) (q (w 0x24f40f78bcb0636 0x39b446e819b122a 0x119c6d441d9933a 0x281c100800505f2) (w 0x22f42418a3f0592 0x2b9c38f8bad03b2 0x24f40b786d913a6 0x3b3c4dc88951336))) (q (q (w 0xfc4c5819b122a 0x12920ecce6d11ba 0x1ac0ec8083007a 0x18fc324886109ca) (w 0x262c27384ed09d2 0xfc6d08ef309b6 0x10942f9403d8a02 0x119c3b187930aa2)) (q (w 0x274c5c0880480d7 0x23c34d8a9f00d6 0x24ec4cd81d90126 0x2b7c47d80cf112a) (w 0x22f476789b90906 0x39b446e810b1982 0x82a035c03f1316 0x120c03587e90112)))) (q (q (q (w 0xf40858cc1117a 0x136c7798ecf1372 0x14046d084ed09ce 0x266c324863f09d2) (w 0x262c73688dd1276 0xf643084e5007e 0x2704035c66f1365 0x199c2d28c7483b3)) (q (w 0x25c221420b8cd6 0xb2601e896a846b 0xe0622c851b0aa1 0x3bcc0f7824b146d) (w 0xc147558664884b 0xc6c14386f71b4a 0x26740f78bcb0496 0x262c1388205127a))) (q (q (w 0x39b446e8915007e 0x1092125c4e51de6 0x9c4102893d133a 0x237448a803f1316) (w 0x2452125c24b1cda 0x92c73688dd01c2 0x10965e58ef28497 0x81412589b90566)) (q (w 0x237449e891504e2 0x92e01f898b1cda 0x39b446e893d0849 0x11d66608ef2884b) (w 0xb3a252ce6d11ba 0x26845a3859b0196 0x95c0378a431b16 0x2a42fc82850ad2)))))) (q (q (q (q (q (w 0x454779876103de 0x92c1c484a50226 0x12962128e6d11ba 0x30446078e85059d) (w 0x333c1758569060a 0xc6c12b82370472 0x23741c481ef158a 0x4c12584251cda)) (q (w 0x27f2280cef3015a 0x113c47d897d08ae 0x15a42e38e13164e 0x35b40f3858f04ae) (w 0xc6c65c8dd507b2 0x25ac779803d03de 0x237449e899d0a02 0x129443084251cda))) (q (q (w 0x109607b803f1316 0xe46b68de30b1d 0x3bcc0f7831b1972 0x140673688dd127a) (w 0x2740b78ee513dd 0x15a411c8ac50106 0x3bcc01e81ef1342 0x218473688dd12d6)) (q (w 0x1404005803f1316 0x11d425280f7084a 0x109669e8e6d11ba 0x22423aca3302dd) (w 0x14066ce8c0e894b 0x171e0058013022d 0xbe419982511d31 0x1ca454583930722)))) (q (q (q (w 0x15640be8ed68d7b 0x115c230809b12ae 0x285c2a9854f0fd2 0x1bba04dc03f1316) (w 0x9474780990d76 0x9bc1398b91175e 0xe4c1998a8b0d7a 0x314c6e540998e52)) (q (w 0xfc4c588391596 0x1d406246bb8496 0x11bc43f83b30082 0x1aec0ad8e0306fe) (w 0x26412281c10d6e 0xe4c1c882f90666 0x1d9c39486bf15ce 0x266c241809b0eda))) (q (q (w 0x22f4125898b112a 0x20547798ad9084a 0x44c08a8761009a 0xfc4b58da10c7e) (w 0x39b446e8861021e 0x298c6f489c08083 0x262c41c86bb18a6 0xfc4b58da10496)) (q (w 0x39b446e8861021e 0x98c0f582c480eb 0xfd41f78cfd0b1a 0x3b3c267850315c2) (w 0xe2403a817d181e 0x43c01f84250496 0x3bcc02089b90b36 0x39b446e88611a7a))))) (w 0xeb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,47688366808428672603897123629693132814),(2,297137347494770285183347638311),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(17,869295344000442415),(23,109412682498185),(30,1089957978893394007),(31,16242188402),(32,1089954130602893342),(34,5050919227134547062969875129811112),(35,12886425686),(36,8892123369431062618246),(37,128103306305670),(39,37782510941179011878084630),(42,747805852612901954708832616486),(43,827043686533867342118183862342),(50,1035941724151701638),(51,96768768655499),(53,139104462192746),(58,1089954130602360862),(63,1089973376687399081),(64,918845935957803149),(81,1085463728873529489),(95,936862535235281035),(104,1085473625216540847),(108,15975704552955713937422),(112,16644579511),(113,123158255820847),(118,14161469587),(119,1630414672786972714),(120,12483739734),(121,139104932995265),(126,100066162573335),(128,75264524637605818181296335),(131,981884780364947479),(143,1072082975572320985181528924174),(157,117570471193471488694116358),(159,76473450488747293545136322),(170,878304192523108507),(171,68010120971495980710117514),(172,981886983952621703),(180,4908915114647068470238779657748545),(215,932352336927637648),(216,194621209362531),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(221,111234457600773039487164461),(223,32340979549718945017839630),(224,14905419600110310195234),(225,873791246241448070),(226,873793445264703622),(227,873797843311214726),(234,107214464712872),(236,133049229394026),(237,1085495067438088337),(238,1135013221251162159),(239,14020088509750865256508),(240,309519165923789313520106602544),(241,10847144912192706764806),(243,1121523314097250473),(248,1040455770549117063),(250,70126220951324129169359015),(251,1035923583082487942),(252,1035927981128999055),(254,1035928531555983534),(258,1425454),(259,16616688727486171559200521059907477510),(261,75264524628593670587252930),(263,109962371203209),(266,133606837706953),(267,1085494517279621265),(269,32342123247851515010080785),(272,13825368142),(274,32644945066125572801159182),(276,163425616307353245215308726278),(277,10994736874783114616842),(278,10994736881380184383498),(282,12322785372643577421855),(285,1053944579064430763),(286,1053937981860438154),(287,1053944578930204810),(293,16241279040),(298,16616688732437931716369072554770653190),(302,623997044324487282614945054891),(312,106115153797167),(325,1040455771018895529),(327,1982585),(356,133051511095385),(357,1080969475564880016),(358,616559426170573551440616980560),(361,648580474520084527),(363,8892357587952331268290),(364,1008925627771322519),(365,9335133471322622247056),(366,11289920813158069854226),(373,1089973376486105234),(374,8523269560997508169866),(377,1117015865373171770),(383,517249969341432039186687935647780430217282),(384,9039985566143269421200),(388,139104933011688),(391,626472924550663518751311913154),(393,15201238631798725541936),(395,122406174417886809864421391),(401,1094499516303065238),(402,75264524556531677361733805),(404,76171514204273412018692263),(405,9150449851754151936057),(406,309519165554827392302383767566),(430,76171514199765411928866988),(431,37783101309046415268732945),(439,1771099123350428139534),(441,6973711527561804357718),(444,1053939631262097546),(447,4169432588351825109009),(448,1585320401255915597),(449,75264524651099022461124785),(454,1441249191900184632),(458,37783396483989135304392752),(461,80273610948675),(474,9298244509318241714379),(475,14499591248083033849922),(476,75264524628598618926473392),(479,623996742093032377854448730280),(481,9298140883638609731611),(483,8892389116998885998797),(484,136904567423128),(488,8486484108109022879815),(490,12027736546106405347334),(493,75264155680195898076684457),(494,8486439136441897910466),(505,1121528813870252208),(508,1058472370162229387),(510,2398346975798534291481),(512,279805884750195533073965260814),(514,103916131229862),(515,12175328513094859710474),(516,1585329197751664719),(517,75264044999738604926918859),(522,981897982156300426),(523,1053962173263995018),(524,11142189240628413808657),(525,1026919682631073959),(529,12765583798204147130397),(530,16241778802),(531,11807006164053494603832),(534,4888640139939974774712818837504176),(550,13960339651),(564,3711960763352157328367388253741073),(566,981870484633411611),(570,1771099123350428106766),(571,8412728724089973891266),(572,9298244509316563935374),(573,8412670175645416308881),(577,1089933789570146351),(578,8043618171438351753274),(580,8855491120847081283680),(584,1080981022584717456),(585,1080987069898670224),(586,1008923428546789520),(591,139104864895066),(592,15436316700),(594,1771099123350428106769),(595,133057082089688),(598,119860996235410),(599,133055135768722),(600,133055538421906),(602,9150512881256066572303),(604,470970237928200221631537325737655631298570),(605,133056678477914),(606,52174511276858908223245567086349860904),(607,2031851),(611,121510666330258),(629,1008908579233275962),(632,1925350),(633,9335174031211019157671),(634,8486371572000851640494),(635,6511252715574267120024348101451823),(640,9187564043223428407462),(642,1589814102325452822),(644,34156102444244244965580829),(646,12765561280206010277919),(660,123314123386407213708361757),(662,37782879876059934434238478),(665,8412728729038447247554),(666,8929066367484414369883),(667,616568195236737835388193980446),(668,29319808829428677921341469),(669,16644784218),(670,127558852329543),(671,14020088509751939129436),(673,1135028616763613340),(677,55312525693450841385033775),(678,70727990267133884027461647),(682,133057082089561),(684,599232802560817564702544609394),(688,16644177936),(690,15705358563),(691,16242229475),(692,16242262243),(693,981871590654828571),(697,124806650757288),(699,16175112400),(713,133055604736058),(715,62481017768964913116192491671568973864),(716,13282196222757367775272),(718,1085468127255666827),(724,1080992019110232232),(725,1117020816129196200),(726,74962256293718160435437736),(729,4685546137609459657245335354990652),(730,13356005721448725102634),(736,1085496716772638891),(739,86871620378763),(743,1085494517682217105),(747,19940793260981850029514220887196844084),(748,13429788191944845393964),(754,9187564032778806075537),(755,1135039063399416012),(756,10551947481162623344671),(757,76171219020335037466517712),(763,8633778846316015902747),(764,1058442130840871051),(772,1121515066753458342),(775,940939013525403965817992208413),(776,1734183115005848895502),(777,932332544376094859),(785,16644980966),(788,13724918087124272185396),(789,15705358442),(792,8966135550450710536373),(796,1135041812513849524),(798,76170923687756981402411164),(805,126456052187152),(807,15053083658781287170102),(810,4612231007314788229180),(812,4464621025927287545903),(813,1855518784564428829),(814,856725237389638869256136818714),(815,623997044361407791257596911796),(839,594281947880267333963476230187),(841,12322780866295170981919),(842,1441214007528095791),(843,134706416558269),(845,14351864145614343323654),(846,1035941727305842822),(847,14499438098204019736582),(848,14647012050793696149510),(849,14315123789751604543522),(850,14942159955973048975366),(851,15089733908562725388294),(852,15089887040847405711394),(853,1135044011536818345),(854,3023169),(855,11584825526706189361181),(856,3547451),(857,3579064711052628901902),(860,75264524660127115457077442),(863,3547409),(864,14499591230488700059682),(867,3547417),(870,3416349),(871,16242311280),(872,3547421),(873,100949475365900790123339790),(877,3514655),(878,3547423),(879,14647165183078376472610),(880,14794739135668052885538),(881,14462787848422581518390),(882,1771099121151404851217),(883,932347937874428043),(884,139104933011672),(885,3186983),(888,3186987),(889,3219755),(892,11031603362225638146114),(893,3219811),(894,2398346971951317467174),(896,62871780463815627174445190),(898,34155991687194967395319822),(899,3186995),(901,36272091640008663909163026),(903,3383611),(904,10552519480646496935958),(907,96768164479022),(910,80273610948709),(916,3547457),(917,3219787),(918,2028448957264014187361744988487686),(919,3318087),(920,14942313105852063088706),(921,15052993570294320398402),(922,1085495068646301872),(923,262473514573395310948597170186),(924,932341339932188702),(925,1035937327380496551),(926,1035908187906162790),(928,3023183),(930,3481935),(931,126457260597382),(933,747788932263779966500077453360),(935,3383639),(936,3449175),(939,1562817794536857656),(940,2842911),(942,3514715),(944,1089951383434608754),(948,3023201),(949,1080944184179867760),(951,702641815480746012),(952,136351522848936),(953,2515266397298923014271456770277404),(954,139103254167648),(959,2974017),(960,32644945066126123295170586),(962,32342381650910976496189482),(968,1053922586415644778),(971,837753100084912186),(972,7674777889749484298379),(976,297140974714950986839901093940),(978,616567590700032066023480500418),(979,932341341543014539),(980,264946977058590268120166260767),(981,1292566082363998234),(982,3449209),(983,16913465468),(984,11585118278274758623261),(985,1661878294238453782),(987,1080969473349263407),(988,1026919683100868776),(989,309519165923766794971609792538),(990,824246153117777944),(992,3383659),(996,73148498426729119549341864),(997,111225787599529900205940815),(1003,132505983885488),(1017,1040445877024907399),(1018,6936818040514165268627),(1019,9187573055923462873301),(1024,1103505068572344472),(1032,37783101309046414865981457),(1035,1121529364297031849),(1038,4169450593402942357552),(1039,8265123242997524987979),(1044,2312358119223893354409706884513798),(1056,12282150951),(1057,133603213631638),(1075,114363102478351),(1076,133605897986214),(1078,819735405792378934),(1080,837749804301860922),(1081,864771402066083904),(1083,2951834876848101343246),(1084,355821206282387470),(1085,1080947480969617497),(1087,297137347494716228791800496162),(1089,981864992377716826),(1090,1008886590141939808),(1091,8634058125577939419334),(1093,1932094823784398874),(1094,594267439737468380210417491995),(1095,9298244509318241714380),(1097,1292583126337929242),(1099,104576695564619044209549341),(1101,123617277192009961460531234),(1103,1053965468308422745),(1104,1585333595798167632),(1105,2434178864865468816020628893401122),(1108,133056612319338),(1109,9335137988668561154249),(1110,2398346971400487747601),(1111,1040455772629557383),(1112,1044962121035997319),(1113,1058460275534192779),(1114,139104932790453),(1115,9298086840439994327101),(1116,8892357580805304344770),(1117,5111783787106199801156788100366530),(1119,1121523315976560841),(1120,136905574113449),(1130,819754099772031030),(1173,4612172457219889520669),(1174,27808651491859996669722653),(1176,9039931538342447481026),(1201,1008912429939949584),(1206,1121528813870096557),(1210,37783101309056311880015901),(1217,1008905284121591904),(1226,76171514204273412018700455),(1227,1621361843598065703),(1232,1040455772562309254),(1234,16644522042),(1237,16242229369),(1238,16241623068),(1250,8264925050529462878257),(1251,3579078226249758760989),(1252,12322934001327489499206),(1253,1026942225639678146),(1254,113813011112078),(1255,2031846),(1256,2914801762269296582678),(1257,3383583),(1258,2398346976348290105366),(1259,616566986015765835073474797762),(1260,9187573055923462799573),(1261,157784281153584),(1262,1288079525166702614),(1263,599232802081139155199455518893),(1264,8264979067335235330075),(1265,1094503917638443206),(1266,3383599),(1267,74054823978158554413744268),(1268,2031803),(1269,34155733468823774910734358),(1270,136354878177310),(1272,4868357726708106529163214493966366),(1273,8486484144393913065499),(1274,8855473062466563088465),(1275,8855148803293056737310),(1276,594245071879327059109264850984),(1277,3579064711049407315990),(1279,68916778559838786648817806),(1280,114363102224523),(1281,136355146186839),(1282,7158178974346951868550),(1283,1441214007528063023),(1284,86447051377357769156001904),(1285,127005875372207),(1286,8855301932278463569979),(1287,16644964464),(1288,16644833376),(1289,1094501718279250095),(1290,126456320155706),(1291,1585329197751664657),(1292,136352327458880),(1293,1288079525166702606),(1294,596757225045801650684908077250),(1295,1058460275534078091),(1296,16644489303),(1297,2031798),(1298,39881627086777164891029225775240962187),(1299,11142315338119512449038),(1300,282280554095039643588122443794),(1301,2434178864865136788155144104992786),(1302,86446682442476294964969574),(1303,134702658117778),(1304,1585335794821455960),(1306,37781330209935160945033242),(1308,75264044999737504878420162),(1309,4169256925423617753102),(1310,1292559484488826894),(1311,1771099121151404851214),(1312,1121528814205984944),(1313,1044962122311065775),(1314,2398346971950243561486),(1315,3579082725447916765198),(1316,76170628539817712691847215),(1317,4612172460518827057181),(1318,80273610948694),(1319,1117015863091470423),(1320,3514721),(1321,2892097),(1322,176478126571600),(1323,3514703),(1324,264946674421302480245042307086),(1325,616566985867709923647262564412),(1326,3579082724898160984081),(1327,86447051553017398089875535),(1328,3121473),(1329,3579082729848245289008),(1330,3383643),(1331,2312459644815663563120083932143647),(1332,2842939),(1333,3416379),(1334,2580767),(1335,8855491084563197567006),(1336,1134987379708313724),(1337,262473514905463726972644950026),(1338,10604142622),(1339,16241639454),(1340,1121530463741853863),(1341,1044962120432017583),(1342,3481903),(1343,67705712620638843091812430),(1344,1288072927291629590),(1345,106114617548957),(1346,133053457252442),(1347,9187527987483609186358),(1348,12215107614),(1349,3547439),(1350,68915892971990466314748043),(1351,1080977169931051089),(1352,16912924796),(1353,1040432131183337622),(1354,2892119),(1355,3416445),(1356,11585118260681968443421),(1358,932341891634380959),(1359,14315123807345938333762),(1360,16644292638),(1361,38884462646547523806025379523173154863),(1362,8523269566496677159081),(1363,842269348257251467),(1364,932341340804694166),(1365,136352328237120),(1366,136354475720800),(1367,16241918016),(1368,16242180192),(1369,132504104698031),(1370,2398346971951317434382),(1371,3383631),(1372,2892111),(1373,3416411),(1374,2744607),(1375,2951834874649078087697),(1376,1121524407836917846),(1377,4868288379697495062773497252274198),(1378,1040432130981970062),(1379,3579078226246335963158),(1380,1134992872366907451),(1381,8929061886975671803965),(1382,15503745190),(1383,9298240005718076661856),(1384,4169432588352093806640),(1385,1089957431218159640),(1386,1080959577744744497),(1387,869295345141883022),(1388,1982567),(1389,8486340030308973068315),(1390,2040037),(1391,102816619372691),(1392,132505715417264),(1393,133606098829414),(1394,72543814295617704243101838),(1395,3481969),(1396,113812741693515),(1397,1135030266030686301),(1398,1080987070167130256),(1400,1040445877024571527),(1401,94905289007684416478355482),(1402,1441187618644942865),(1403,9298262516566905512115),(1404,3023211),(1405,986402681496125579),(1406,1135037413930401964),(1407,1085463728604979342),(1408,2398346977999168159767),(1409,119310837670022),(1410,8855274904080005603375),(1411,132505110683697),(1412,2398346971951317467150),(1413,37783101309053563100954672),(1414,936862532081139847),(1415,1711502556964683836),(1416,3568289393054962089273142158938163622671933474),(1417,1089999768187879590),(1418,132506722107501),(1419,29319845686895725909254158),(1420,2398346977998698528794),(1421,11584848044703789326362),(1422,12802864628353636720666),(1423,9298244486775166017692),(1424,9150639005139001606187),(1425,1135041812513890484),(1426,3121467),(1427,1058466322848465038),(1428,15436529751),(1429,75264524642109965081100456),(1430,103915594293390),(1431,131953610063959),(1432,3416427),(1433,70729798237272470224715911),(1434,2535581007247792759327058047754287),(1435,1085491220020134095),(1436,8486439136441763217542),(1437,8855450584058294812829),(1438,1080943079768596527),(1439,14020088508102268911676),(1440,13577366650333239574576),(1441,7084252354570109820987),(1442,1135044011537268916),(1443,936862535503962271),(1444,8855301946026721869968),(1445,986402128519151755),(1446,9187505493132019597506),(1447,7084387452663326171179),(1448,5050914267817201515230301978230923),(1449,1058442130840731787),(1450,113812541137055),(1451,1085491219147604166),(1452,3579064711052628934726),(1453,23021338347661456369435631926623548306756984127644),(1454,2072824),(1455,1116992773347090489),(1456,1288077324264357913),(1457,8412539550912639918227),(1458,3394610777814538117142),(1459,2213875024314985824270),(1460,37781330205426611837419534),(1461,127007620407462),(1462,1292566082363932698),(1463,26296350451642499535708185),(1464,1441220604597829661),(1465,8633913992795529773222),(1466,100617462005907),(1467,13356005721448725102666),(1468,2028466291749516060052333485178886),(1469,119861331779735),(1470,72846340898429289400500397),(1471,3579064710499651502097),(1472,1288061931101593622),(1473,12765709902292852490266),(1474,62871780463815627778539664),(1475,114363102093451),(1476,3579082731499056414794),(1477,3579082731499056414746),(1478,1022417731398590602),(1479,1085494518957400233),(1480,4169450602750334599185),(1481,1035925232752582790),(1482,29319698144468880494641177),(1483,309519165923820841466545766479),(1484,37782916774043986845720624),(1485,7158160950600714502278),(1486,8301854575722788700294),(1487,8486439136441965019275),(1488,10551929466763308425241),(1489,4462655056206179551408873255616652),(1490,114363102478471),(1491,75263601827462591728287792),(1492,8523269560994420367377),(1493,1585329197751697487),(1494,96722588838731328396992572),(1495,111225344855148633803726895),(1496,9335174031211019157681),(1497,1035928531555958952),(1498,37783101309060161311834191),(1499,13577312604388730609711),(1500,136904701575337),(1501,96768432914478),(1502,1121523315976364201),(1503,37783212016548400826384464),(1504,8560329705973794537666),(1505,4169432588351825379376),(1506,824254950418817166),(1507,1121530463808970968),(1508,936862535235461255),(1509,1040438178832842927),(1510,94904624852840169098043423),(1511,1080992019110232231),(1512,1026919682631098536),(1513,1292601816894627888),(1514,32342344757422828875407377),(1515,4612203982417885093917),(1516,1121528814205984976),(1517,1288072926217846801),(1518,175933739245628),(1519,2312442300053332916468614301057042),(1520,2951834876848101343249),(1521,981886983818403975),(1522,4169319985712931749905),(1523,8929264577001349898375),(1524,127005875159086),(1525,133602944999571),(1526,777488611213829415970521333810),(1527,16241770542),(1528,12765561280206010277917),(1529,1288059732078313497),(1530,7158129430352400441490),(1531,309519165923766788923356061713),(1533,13577366650333239771216),(1534,114857140314784724117102651),(1535,12765709898993713274909),(1537,623997044324487282064853745838),(1538,132506990485680),(1539,70730204160229230425260170),(1540,1040432130646196270),(1541,11585037196439035723823),(1542,5111761502069282085085689812615227),(1543,136905574195431),(1545,309519165923712745178675937294),(1546,1441187618846318617),(1547,1585335794821431325),(1548,3579082725447916797974),(1549,100615985520787),(1550,9298244509318174605513),(1551,126458468417626),(1552,8892272009660182266008),(1553,116009685147786),(1554,10588723865274370416666),(1555,2150183021712667094620374800023562),(1556,454634856505781752285016908601761049657410),(1557,34156139261164601313984526),(1558,127005875232903),(1559,8892357580805304238225),(1560,37782510941183410327478320),(1561,12987070831177098764368),(1562,8560329705974532784322),(1563,9187505488733100589209),(1564,136905372664009),(1565,8458787380978076171463203540525082),(1566,37782879876059936313434141),(1567,1441220604597854264),(1568,1441220604597854256),(1569,75264524642109967430172866),(1570,139104932921525),(1571,10883876259756947619846),(1572,95662813470735),(1573,4908912639373555927299068930474130),(1574,136905372663977),(1575,106397794988025603334725646),(1576,623997044361407791259610415304),(1577,4612122915974116933661),(1578,1589821252104175642),(1579,119310837670039),(1580,136905506881717),(1581,1445717610041507888),(1582,2974049),(1583,616566985867709923647262564411),(1584,1585320400987488281),(1585,9298244509318174679241),(1586,309517351981630540618521722909),(1587,106115422879917),(1588,8966153550553756868782),(1589,1945599024791339022),(1590,126456051949622),(1591,8892357563211104788625),(1592,5050924179499573091306492118180023),(1593,932356186828841099),(1595,9187564044322335940742),(1596,37782510941179012280967216),(1597,132503030833198),(1598,123616834470152191827386402),(1599,1040455771018879081),(1600,1089970077414260850),(1601,111230362982079015997546604),(1602,72543814313632103021019278),(1603,309517351981630540618521763869),(1604,37783101309046965024546833),(1605,14020966716625669070901),(1606,117269494144196338226946082),(1607,4611978784841981575194),(1608,122407096840658888262115334),(1609,122105197422654854925770786),(1610,175934544551984),(1611,94905289007702009469853725),(1612,37782879822009044203593745),(1613,309514329630138468605683425297),(1614,1085463729074946190),(1615,932356186829086859),(1616,119861331779730),(1617,8486322025257252274310),(1618,2914878330610391531537),(1619,8633913992245169733770),(1620,616566986015765833424005963970),(1621,70730204160228680669446282),(1623,1288079523287638030),(1624,32341680553021941620269073),(1625,309519165923766777377276010522),(1627,8265082710607321956496),(1628,873796744135131270),(1629,4746653365566657063391271668760710),(1630,8633913992245169840270),(1631,16616688737389691836617105506075492358),(1632,127005875363990),(1634,7158124910807975280774),(1635,1089951383434608743),(1636,8634085085593119088683),(1637,133605696028768),(1638,67707557569739948162424879),(1639,1089998115900416169),(1640,1876088),(1641,4612231007314721120316),(1642,873798942822842502),(1643,132504104689837),(1644,11142189231282564939793),(1645,3579082724901046837265),(1646,9187573055923462799541),(1647,127008760782983),(1648,11806479192865622056977),(1649,824246153117778006),(1650,100065759912075),(1651,130872971751863002314694698),(1652,873798944165191818),(1653,1121528813870399654),(1654,11843593371689775751199),(1655,1135030811692597264),(1656,1040445877024710791),(1657,70428415427167397363171462),(1658,14020088509751939129404),(1659,5050884559977264246081635560308875),(1660,126458401448070),(1661,85837127803408787347546131),(1663,126456722808896),(1664,16108011632),(1665,711647911263723535),(1666,927828394320977935),(1668,13577312602188029493265),(1669,1884342),(1670,7600896314770914394139),(1671,8855274911783164182555),(1672,14631223386),(1673,126457662333006),(1674,15033229408),(1675,7600923336362504347663),(1676,7600923328665922953231),(1677,8412584591307564245127),(1678,564559297937638673671957897362),(1679,579413066993516285054074077322),(1680,837768498281513018),(1681,264946977058585754074440089626),(1682,8412526042313250930856),(1683,8855419053355559501905),(1684,109412398870107956041179215),(1685,864790096045736000),(1686,601696894284332867983982583872),(1687,1135037413930442924),(1688,9298244509318241452204),(1689,72844938756707060769087634),(1690,23878683279856727799078929),(1691,1094503917571063974),(1692,6862977020473640075402),(1693,133056343293982),(1694,2031858),(1695,960678044181140015910979174434),(1696,72846340947976033335263408),(1697,623994928445985477490598428826),(1698,11806425149670160793647),(1699,104576695564622343550132250),(1700,12322906976431257542726),(1701,9298140877039728304144),(1702,4543804502870635753196970512089228),(1703,8855306453474908422301),(1704,37783101309053562094321711),(1705,2957607),(1706,127008760971369),(1707,7195099482442733838508),(1708,6125797787819870336855373083172906),(1709,8634058098081557733406),(1710,96768768532615),(1711,8892141388779454971934),(1712,1062978720112394410),(1713,9298280541963685331113),(1714,73753441132045579616444594),(1715,8892141388778314014750),(1716,139101174456496),(1717,75264561580636857418776749),(1718,824254950485975175),(1719,8965941876972485673080),(1720,13356163207),(1721,8486340029207381065789),(1722,10604044318),(1723,68917073739274111866699970),(1724,16979836958),(1725,827014676888993624897587077134),(1726,12765628834750780792858),(1727,10552375365460568563734),(1728,711647911733485583),(1729,1271288134118283426971757827006145081196797986),(1730,9298140884736309698590),(1731,1288072926217814033),(1732,9298239962829606625341),(1733,1121523315976298665),(1734,8043694749126906568850),(1735,1013423729169260689),(1736,15436333086),(1737,70428415436174596618125454),(1739,136354475475033),(1740,9298212923638247186507),(1743,8634085116382599127127),(1744,8929233021562488823895),(1745,139101174358189),(1746,1089973376687440038),(1748,500915584819723041118006952914951292125218),(1749,2398328957001978265617),(1750,129203220398110),(1751,129203220455454),(1752,133048558108730),(1753,128104850071694),(1754,579425459663898580501503492230),(1755,15436562490),(1756,133049229394010),(1757,16242229335),(1758,8855364996965891448886),(1759,14020088509750529499165),(1760,139101174407344),(1761,76472970675214403706912936),(1762,9298086833846011830353),(1763,133601266712606),(1764,9187577552375861838018),(1765,133053457334386),(1766,74055635513297859050127502),(1767,139104462192698),(1768,133049229393978),(1769,16175112368),(1770,12282093703),(1771,139104462192730),(1772,9187577558970112794791),(1773,1013415479945461788),(1774,1094475325906346131),(1775,8486434613047034208390),(1776,9187577558970112794774),(1777,16242204843),(1778,1008862947822919751),(1779,869281595943796752),(1781,1089999768255258822),(1782,7158160955549053763722),(1783,58639654547857848767987850),(1784,136904768463029),(1785,8265069165717538734161),(1786,936862533691826311),(1787,1121523862846480534),(1788,4624869764775942602002249773301894),(1789,8412584591307564245134),(1790,932345739924988042),(1792,15705333939),(1795,72543814295618803889012880),(1796,9298023757610624966720),(1797,68915893012529460567990440),(1798,15237492540077366697998),(1800,72543851081002966320513192),(1801,8412557571359201657000),(1803,8412526040113757872262),(1804,106115422871725),(1805,1135041812513841332),(1807,9150566931049000927325),(1808,8855419025868774957083),(1810,37783101309056312685486140),(1811,10552249258073597009946),(1812,15680295474736128458800),(1813,6899906541816393212043),(1817,8412557571358731853959),(1818,13023964328121953026096),(1821,16711819465),(1822,75263934283211826116313222),(1823,9298262511619103187123),(1825,846779546565165203),(1826,8855148803289835233310),(1827,138555109589116),(1828,127005875388591),(1829,8523422685585472848022),(1830,9298280542513910939817),(1832,86869069873182),(1835,8633760842366491402264),(1836,1288077326948753422),(1838,927840490828922958),(1841,15436529779),(1842,8633913996085943459883),(1843,616563963442935349424070164674),(1844,16644980918),(1846,1982519),(1847,711654509138894875),(1850,837756402310529047),(1851,109412398870107956040917039),(1852,27505239328232134907518990),(1853,100063209406518),(1854,3579082731498989117471),(1855,309514329630133965006056054801),(1857,122408351372412926619615298),(1859,123315045737123898500644930),(1860,100616455266439),(1861,127005875183751),(1862,837770148085809267),(1863,747804643539490373091471999016),(1864,41874373622328765723465496250787741743),(1866,963208628226785770182269026344),(1867,74962256293718159898493070),(1868,411078048925814595148352666896638757109794),(1869,5276061572045281288234),(1870,9335174029561080225960),(1871,1040445877024596103),(1872,15436824666),(1874,12987070839973862924305),(1875,932341891634380939),(1876,1040455772562309263),(1878,136905574064281),(1879,837755298369495067),(1880,8043708243427744768027),(1881,126458870366295),(1882,6752197464743073595478),(1883,63145348290970494991996903881989120026),(1884,18136064199188363872485390),(1885,9298280542513306984598),(1890,69293027771475730904177011535785713690),(1893,11142657661718971670542),(1895,136905372786904),(1896,15571148995),(1897,74055598826993988536762541),(1902,36272091640008665855344691),(1903,6863008500583537827867),(1904,32342123274879160088256529),(1905,4612122917624860860447),(1906,8929151952371149709393),(1907,136355683876942),(1908,122108185952827929656680482),(1909,76171514087164425658622131),(1911,126456924520550),(1912,8855491110951476633678),(1913,1982694),(1914,9298212975316300472413),(1915,2072806),(1916,136905507012789),(1918,132506721984685),(1919,1026919682966642856),(1920,1288061931101593614),(1921,708172432675303145588157923375),(1922,9150639005135377129515),(1923,3579078221848289452046),(1924,1072128615400135867292757213198),(1925,6369300612288459218998474782474287),(1928,8855491099955487432747),(1929,86447494243346119557873678),(1931,1080963428250927248),(1932,7600896314764337471503),(1934,8855364976073895190575),(1935,5111761493604587513291915127341103),(1936,15771877406),(1938,37781108803954885181751310),(1939,9298140900131283918875),(1943,871585959134056320822714048603),(1944,1116976276310319127),(1947,12885893184),(1948,133056343687246),(1949,16644685902),(1950,86446239720610822038478870),(1951,1134990677303369817),(1955,10551929455767118389273),(1957,10551929449170048589841),(1958,1288055334031769617),(1959,708147646965437005387473829903),(1961,72846488427326089177825432),(1963,16913318012),(1964,8486186877131357364311),(1965,16644276252),(1967,1089975026156232870),(1968,940910601039015841510602686524),(1970,133603548545088),(1971,32342160285471891861487630),(1973,76169447916702588443394193),(1974,75264672184532410771611800),(1976,810746350761476216),(1977,136349106462736),(1978,9187573055373639573671),(1981,9298280542513911357620),(1983,9298212957725321977899),(1985,136355548913776),(1987,133057014972528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574811 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a42ed85df06b9 0x1fa424584811782 0xa1c1488a410c06 0x1044dc859b00ea) (w 0x92c49e8ef31a7a 0x154a020c425117a 0x76c22b89570a0a 0x22f401f898b0c06)) (q (w 0x1d602080f7084a 0x2744041844f12ad 0x16342de81d7147e 0xb641f78c1d0b12) (w 0x3b3c31b8c2f17b2 0xb046408c45181e 0x166c03a82870576 0x22f401f893d133a))) (q (q (w 0x34f477980f7084a 0x1040b2896b007a 0xc5c06e84e280eb 0x9446d481c107c2) (w 0xbe45e185f30412 0xf5424e84e28133 0x24c3978731062e 0x25f45bc84e28137)) (q (w 0x42c2298559079a 0x6ec0e08333102a 0x11ac233809b0ef6 0x20c049808f0132) (w 0xe440b5816f05f2 0x1b743a78ae70726 0x1db43b187670e52 0x237444a893b1336)))) (q (q (q (w 0x120c31f824b1cda 0x59401e89eb12ae 0x109445e80f70082 0x1cb216cc03f1316) (w 0x114a06ec4b701ba 0x25f21eac957079a 0xf86067813d0ab2 0xcf41f7c1ff04dd)) (q (w 0x3a1c0dd83690382 0x1a9c18b87190ef2 0x5741f080090d3e 0x2b9c1c9839105f2) (w 0x1d543a987291516 0x23c06e83d509c6 0x5ac0b780830126 0x92c44a893b1336))) (q (q (w 0x27ac4ab84830c7e 0x153c21288bd01ee 0xb642a9846708d6 0x262c0208165007a) (w 0x2b1c1b440dd807e 0x17642ac822312fa 0x17c4137810b0d0a 0xccc10481ff102a)) (q (w 0x1dec3c681bb0382 0x266c041809b0e36 0x39b446e88951276 0x3dc4f589570c7e) (w 0x154c233846b0a9e 0x1040b2803d05b2 0x1b5c3a8803f1316 0xbe436c8a7d15ce))))) (q (q (q (q (w 0x274c38f83910726 0x109445e848301ba 0x88c1b4409b8496 0x17c474185290bb2) (w 0x70435487190f16 0x91437086df10fe 0x26c51f847503fe 0x1c7c1c9839105f2)) (q (w 0x37436c89d315ce 0x154c2a7846b08ce 0x225449d899b05b2 0x3dc125803f1316) (w 0x1040b2803d0c7e 0x26e21288bd0906 0xe4c1c8809902dd 0x1ca436e874f15ce))) (q (q (w 0x27ec3b687630ece 0x120c04d84570aa6 0x18fc01e80751372 0x266c4b58ad91de6) (w 0xfc4c588951276 0x3dc21288bd0496 0x36e203ac04102ca 0x14646eb40998a32)) (q (w 0x3b941eb85028137 0x154c2c684cf023a 0x166c7678c0f0672 0x3bcc69e863f007a) (w 0xfc4c58e6d12d6 0x274c3b181d702ca 0xbe4360870d02de 0x36ac0448a3f03fe)))) (q (q (q (w 0x22b414884a5048a 0x92c02080750fd2 0x225421288bd01ee 0xb2450b40dd9336) (w 0x1d8c0b2803f1316 0x1fa4044816f13a6 0x3dc21288bd00ea 0x3744dc40418082)) (q (w 0x8410340418082 0x5b406a8051049e 0x2240b780c10186 0x7fc65f402185f2) (w 0x9cc06a80590052 0x2a2c0b7816d04ea 0x25aa028c2f90dba 0x266c351869b0206))) (q (q (w 0x9ba03ac8951276 0x237412280c19082 0x10421288bd1cda 0x310411181d88187) (w 0x37621288bd0496 0x1cec2c286730769 0x37447d867d0642 0x7fc137845108a6)) (q (w 0x22f473688dd03f6 0xe4c5458041084a 0x36c206ec24b0e52 0x27ec0aec13b1922) (w 0x37403a86a30382 0x23c4ab84810186 0x1440418093012e 0xe4417c80210fd2)))))) (q (q (q (q (q (w 0x225449d899b0726 0x1ca421288bd0496 0x1db435f86dd1516 0x8601f898b0aa6) (w 0x3bcc69e859b03b5 0x22f414887e9050e 0x10a0ecc24b084a 0xe3c17e812107c6)) (q (w 0x32343628109065e 0x16c34d80090d6a 0x5b406a8e590056 0x25c54082350882) (w 0xa4414681d912ae 0x1b743638ab70042 0x154c3b687630e52 0x39b444a893b1336))) (q (q (w 0x22f4125803f1316 0xd8c6e84021884a 0x1112015c24b06aa 0x3a1c2c0854f1572) (w 0x16c13b877303c6 0x4ec35280590256 0x2a0406a8a8b012e 0x10e37586a90dba)) (q (w 0x3ec40a818f084d 0xac6498c8d0086 0x225449d899b071e 0x8422e8ee51cda) (w 0xa24146803f1316 0x22f436e8a810496 0x1952015c957084a 0x85c09f40439d0e)))) (q (q (q (w 0x26ac02189c10c02 0x24ec4cd893d133a 0x10e125803f1316 0x1a9402c884104ed) (w 0x12cc021833901f6 0x1aa436087310e1a 0x225449d899b1926 0xa1c0208e6d11ba)) (q (w 0x109445e8289051a 0x10e125838b01aa 0x26fc02dc3f31de5 0x2a0401580430662) (w 0x115c1258a8b0dba 0x109445e80971dca 0x844ab845908ba 0xae143803f1316))) (q (q (w 0x3ba2021c28700b5 0x167c2598c810e62 0x180c2f185e10796 0x270402dc601042e) (w 0x10c31189bf1622 0x2674015876d0a9e 0x225449d899b127a 0x115c21288bd0496)) (q (w 0x255c22c845d1dca 0xa1c01f898b0042 0x24f44ce805a8057 0x92c44a893b1336) (w 0x16e1438425117a 0x1dec19886270b2d 0x27047438e830d52 0x188c4df857b00b6))))) (q (q (q (q (w 0x262c44a893b1336 0xa2414685ed007e 0x10c1258425117a 0x1eb452880438a9e) (w 0x115c01587230e4e 0x255c22c845d1dca 0xae01f898b0042 0x274c3d687630085)) (q (w 0x115c015816d0dae 0x109445e80971dca 0x844ab845908ba 0x1cca015c03f1316) (w 0xfc4c586a90136 0x92c1c9839105f2 0x10e4cd893b112a 0x20544df8c371169))) (q (q (w 0x7ec19983351902 0x16e125893d133a 0x16c02183571b9d 0x10e12583930722) (w 0x1ccc29485190289 0x16400486a70d92 0x9cc51380d50052 0x2794540816d04ea)) (q (w 0x26cc021871f13a6 0x266c2ed85e30bc2 0xfc4c588951276 0x2621288bd012e) (w 0x35401480590d4d 0x2a040b6827504e6 0xa604b89d313ca 0xa438f8c410b25)))) (q (q (q (w 0x2704743851d12fa 0x225449d899b0012 0x117421288bd0496 0x262c010895708b2) (w 0x2b4a004c02b007e 0x314c44d88390666 0xfc4c588951336 0x10e12583930722)) (q (w 0xc7463782e1145d 0x16634c86730c02 0x1644e080431d0d 0x266c4ce839106a6) (w 0x262c73688dd1276 0x145c020824b007e 0x1ccc74380988087 0x24021871f0052))) (q (q (w 0x115c44a893b1336 0x117421288bd1dca 0x262c010895708b2 0xe4a004c02b007e) (w 0x298c3b6872900a2 0x25c01580090a9e 0x225449d899b12ae 0x22f4125803f1316)) (q (w 0x5740b54009884a 0x37403a86a30382 0x30c0418093011e 0x298c1c982f900a2) (w 0x1ca454586dd03b2 0x24ec4cd854f0eda 0x92c01f898b112a 0x8422b8425117a))))))) (q (q (q (q (q (q (w 0x15a473340298012 0x31044e085db0bc2 0x133c1318e4b11f6 0x2f646078ecf07e6) (w 0x39b446e893d133a 0x115c69e824b0082 0x3bcc43080090042 0x15a45de8c808057)) (q (w 0x166c2ed85e3188a 0x1884607404397b2 0x19fc47d835b0d12 0x172c4e0851d12fa) (w 0x3bcc69e8bd90086 0x23740158721152e 0x92c01f898b1cda 0x2184014802108ae))) (q (q (w 0xb24430800903b2 0x862aa8ef28013 0xfca014c4a71de5 0xc82015cbd904c6) (w 0x154c3b68a8b0e96 0x10401f898b1dca 0x3bcc0108e6d11ba 0x109445e87e90522)) (q (w 0x177c52040218496 0x7ac64082bb00b3 0x310c58185690b1a 0x166c73688dd127a) (w 0xaec640405b9a7a 0x166c02d85cf03b6 0x133c607405b9a7a 0x2c8c60740759172)))) (q (q (q (w 0x16c01080750086 0x34f42cd8df7185a 0x267400480291de6 0x10473688dd127a) (w 0x88c62085d88013 0x23ec3c583b30043 0x392c36f887f1d32 0xe4417c820904a2)) (q (w 0x1db43948a8b0726 0x267450b837f1722 0x39b446e88951336 0x104125803f1316) (w 0x22f400489b90906 0x25f2014c57b084a 0x71c4e08b4b1936 0x23ec6408b63116a))) (q (q (w 0xc8472581eb03e6 0x237449e899d007a 0x92c01f898b1cda 0x13940208425117a) (w 0x26e4237802912d6 0x194401f898b0012 0x2b2c0418ab48087 0xbac60d817b02f2)) (q (w 0x244dc84830496 0x75c18e8425117a 0x39b446e80410642 0x2b7c373876080b7) (w 0x368419081f300b6 0xfc73688dd007a 0x1cc062403d8082 0x36a410c83eb04d2))))) (q (q (q (q (w 0xbe410483531d32 0x1afc57383930722 0x1d9c2e587291516 0x285c1bf8b910eda) (w 0x25aa02dc24108de 0x10c0e7805b007a 0x39b444a899b0ca2 0x26e4241803f1316)) (q (w 0xb2c3f4857b117a 0x1094004824b0712 0x27943c98da8807b 0x5a43a583e90412) (w 0x39b446e88950642 0xe4c17c857b0082 0x26fc01e84f70722 0x262c3f4846f0cb2))) (q (q (w 0x244dc8483007e 0xf61258425117a 0x196401e805b0051 0x266c3f482cb08de) (w 0xfc4c58e6d112a 0x26e4241824b0712 0x15ec21288bd0012 0x1542e68dca8053)) (q (w 0x109445e84830676 0x1e3c01088fb1082 0x1a8c35483b30de2 0x8241288e991b52) (w 0xe4c1c885f305f2 0x1d9c3948a8b15ce 0x266c5e185530eda 0x262c73688dd112a)))) (q (q (q (w 0x120c020824b007e 0x109445e80091372 0x26cc2e689c08043 0x244dc8a1f0ce6) (w 0x10e104887e807b 0xb943b0803d0be2 0x30c190831d03e6 0x120c020889505f2)) (q (w 0x115c0148425117a 0x84230895708d6 0x26e401f898b0af6 0xf673688dd0012) (w 0x390c2ac853512f9 0x39b446e803f1316 0x9d413780830432 0x115c241820100ab))) (q (q (w 0x15ec010846112ae 0x281c3938a510a9e 0x109445e80091372 0x16e01f898b0496) (w 0x16c43f83631b95 0x15ec010846b112a 0x92c00489b906a6 0x372a039c03f1316)) (q (w 0x3a543bb40998d0a 0x16c0398599048a 0x29442a780990be2 0x39b401e8a070e4e) (w 0x109445e84830496 0x262c2bd802108d6 0xd4c00489b9007e 0xc840eb8054807b)))))) (q (q (q (q (q (w 0xf43cd8a510a9e 0x109445e84830082 0x84230895708ae 0x26e401f898b0af6) (w 0x39b446e83530012 0x824120887e807b 0x26417c85f11c96 0x1c7c3c9854f0726)) (q (w 0xf438189e514a2 0x39b446e8895133a 0x22f424180410496 0x15ec010846b084a) (w 0x244dc803f1316 0x2f340be88608043 0xb4447d866f1366 0x29ac338831d12fa))) (q (q (w 0x10473688dd0dfe 0xf60148425117a 0x19bc4d982230181 0x120c0208e6d11ba) (w 0xf447d8425117a 0x270456580091372 0x92c01088fb06b6 0xf61f78e988043)) (q (w 0x1ac4e08c310975 0x120c125803f1316 0x88c4d980091372 0x20a2020c425117a) (w 0x2c2402980db004a 0x1041a283410dfa 0x120c73688951276 0x92c34a871f0e1e)))) (q (q (q (w 0x109445e80091372 0x36c0128c4680ab 0x1bf45848e8f00a6 0x6f402083450682) (w 0x39b444a893b00aa 0x1c7c38789e50906 0x244dc824b0d2a 0x2a12020c425117a)) (q (w 0x23ec33989c10a3a 0x262c0108a630082 0x26e4241824b007e 0x15ec21288bd0012) (w 0x60c6d04009851e 0xa401f82c912d6 0x1441c840098012 0x3b2a010c7290726))) (q (q (w 0x2477940299516 0x10633580e0807f 0x1a52028c0a91939 0x843ce405386ce) (w 0x16e28e850a80ab 0x6da035cabd0da5 0x32ac22a4073815a 0x242c2928dda8133)) (q (w 0x118c58b409b8a3a 0x30e0f7858e8183 0x125a062c47d0055 0x16445cb40d58196) (w 0x36e333866509ca 0x1f4a06ec75917e5 0x32a45e34121832e 0x6743f6412b8b36))))) (q (q (q (q (w 0x5160908824827f 0x57600a800f1bf1 0x1f7c4c3821b10a9 0x2c0568dde82d3) (w 0x3b420dec23b047e 0x2d7c19541c78b36 0x166c7688bc083b3 0x50c4498a1a840f)) (q (w 0x157422b84408413 0x3d9c36c85170e8a 0x2bea10bc40302da 0x3b3c77b421b8156) (w 0x2614321898a846b 0x1c446bf88ec8477 0x92e2bc830e848b 0x31dc01d800b180d))) (q (q (w 0x94608a8320849f 0x98e5e083ed0b11 0x5aa139c2a30be5 0x35ec220428f89be) (w 0x79403380b88577 0x268477942c995ae 0x100c60942d98ad2 0xc8462b866a85fb)) (q (w 0xcae1ba8372861f 0x2172198c59f0c05 0x215442f88530a12 0xcd640d884f108e) (w 0x239c49285090edd 0x24e448e8929126a 0x193446c433d8036 0x14946a8436992ce)))) (q (q (q (w 0x19e4736437386ce 0x3c607888cd06ff 0x7e614081f904fd 0x3c21c4c51f0a1d) (w 0x1a3c582438b8c8a 0x3c21d9c27504ee 0x13a439943d58c9a 0x4e41c443e189ce)) (q (w 0xa5c14e8d3e8713 0x3b121f1c391071e 0x286c36a8a6b1576 0x19e44d888f906c2) (w 0x168433543eb8cea 0x100c5f043ed89fa 0x1f9c4d88955151e 0xa1404e82ce87df))) (q (q (w 0x25a21fac23700ce 0x19e436744258c8a 0x2ee462b81e6884f 0x26dc292883483cf) (w 0x120e4f88864889f 0xb1e0e281c3058d 0x122e4bd814311f1 0x2a6224ec29304dd)) (q (w 0x79470544a794da 0x33cc11b81bc896f 0x2d46fe800b07f2 0xfec2d444bb839e) (w 0x197c33281cb09ef 0x14163568bae89fb 0x50c5b28ae91831 0x141628286948a53)))))))) (q (q (q (q (q (q (q (w 0x2bc229ac1111d69 0x19dc6b2455588ae 0x15e675681168ab3 0x19ac109834b0731) (w 0x8140ee8ab08b03 0x38643398117033e 0xb9417385810f72 0x77656e803105be)) (q (w 0xb942c0c123022d 0x3bca0eec1dd0062 0x2b40f3859385ce 0x3dec4ef83f483cf) (w 0x3baa1fac0ad002e 0x2d142d483c107f6 0x1ee22cbc2df05ce 0x165c13f82a915ba))) (q (q (w 0xb7c17381e707ea 0x2a40ee82370632 0xfd615487b883cf 0xb9c6638acd1ddd) (w 0x6de17281b70632 0x22122ccc19f022d 0x222cfc59904e2 0x263ce85f1084a)) (q (w 0x3bca200c4650801 0xfa2dec5690b1e 0x29840ef45cf8c8a 0x1f2c43241df8722) (w 0x176642e884f10be 0x16f2313c2931681 0x191448345bd8cfa 0x6dc01c85bc8d0b)))) (q (q (q (w 0xe620dbc2e70632 0xd2668e827d0692 0x16f610282711561 0x206c2928a6f177d) (w 0x1ab6429885f10ca 0x8f2040c42f0101 0x3bca11ec0cd04b6 0x30dc08b425b9ef6)) (q (w 0xb7c339825a8d6b 0x279c71f425b85ce 0xdd403e86b795ee 0x114c2ad8ae48d77) (w 0x2ac11b82848d7b 0x26245678bb68d7f 0x21ec4c446c59216 0x25742928bf68d8f))) (q (q (w 0x241c4b7882d0fb6 0x115c2e78ac112ce 0xb9c3338af70aba 0x1b2451c8cf68d93) (w 0x5c0c0818d0316 0x15d4339857b0156 0x164c17385690b16 0x3542364c1b70632)) (q (w 0x241c4b7882d06ce 0x1b4e2e78ac112ce 0xb2c0be8aeb17de 0x179c13485bd0597) (w 0x16f61198063081a 0x1f403c8c670351 0xb2c06645e784c2 0x12e005804b0352))))) (q (q (q (q (w 0x1c433983750b79 0x8cc05581510bce 0x12c1b685bc8597 0x179c03884470596) (w 0x19cc3dc82330d92 0x163c2c58bbd0aea 0x2ac35f85930af6 0x43c12d831905be)) (q (w 0xb9c2b481b702a2 0xb2e57586d28097 0x6dc025800b05b1 0x12e33e82e70632) (w 0x12a16cc2850409 0xc64142404b8cfe 0x79a1bac1b7046e 0x8140db83750ce6))) (q (q (w 0x9f4109859686eb 0xb9c5a281e7158a 0x8dc12d831905be 0x36c4d741e7836e) (w 0x8ec56c88a91f0e 0x84c2c7859681b7 0xb9c5a2825b0632 0x8cc134459385be)) (q (w 0x168c06d8f388467 0x10d42c982330f72 0x199c35a8c57086e 0x2c172851715ee) (w 0x12c56e81b7002e 0x15a412d82df168a 0x3d206dc2e70ce6 0x58c333812509a2)))) (q (q (q (w 0x49616f82e50d6e 0x19cc5a285a31de5 0x3c7a119c2df05ce 0x492134cab10b9e) (w 0x1ee4134814b00fa 0xb7c17380db0466 0x2b74025825b036e 0x1f633e867306ea)) (q (w 0xe4206dcb230af1 0x17c4092c9131b12 0x1b644e98ae70e3e 0x241445b8ba68467) (w 0x8cc540895512b6 0x256c33e8ef08467 0x14c48242699502 0x10d64aa882b12b6))) (q (q (w 0x117c11689010df1 0x17d42e685d500a6 0x1be221bc2490ade 0x175421b822d104e) (w 0x117c124856f0b9a 0x4fc08b42498bea 0x11d40928d090492 0x2b9c38f8435012e)) (q (w 0x8cc13486d913a6 0x13400580f70676 0x1edc0ce8116824b 0x36c5a28591024a) (w 0x166403e41258016 0xb940db800b0096 0x2e9c33e8a6e827f 0x206c43283670526)))))) (q (q (q (q (q (w 0xdd4092885f1092 0x199c71f84b304b6 0x2c025807d01b6 0xb9c17282df036e) (w 0x199c71f8b3b027e 0xb7c17282e701b6 0x12c12d81b70016 0x1f61a5867300fa)) (q (w 0x262206dcd8510a9 0x38d2092ca8f1be6 0x2ac209fc5510526 0x45c0cf82050046) (w 0x7741a4800b05ce 0x6dc00b8add0096 0x8e17282df0632 0x172c004c0210011))) (q (q (w 0x29dc4b0891f10fa 0x16442d18a25155e 0x173c04f87b70106 0xd2c56c85cf12ca) (w 0xb7c5a28add036e 0xb9c0258023040a 0x96c33981e700fa 0x1c4208897683bb)) (q (w 0x70403b82191922 0xd9409487e31d32 0x3d34049883306c6 0x84029839102d6) (w 0x1e743948a8b0dba 0x264414985cd0be2 0x26bc42d892f1112 0x2b647c388a9121e)))) (q (q (q (w 0x3dc185859703f6 0xb7c5a28591036e 0xb9c0258023040a 0x19cc0f3807d0cfa) (w 0x220fdc1dd04b6 0x25a44b38d810b9a 0x25bc4b0891f10fa 0x1edc2e78aaf14ee)) (q (w 0x1aec0ce82ca8013 0x1c420686b50cce 0xd341a7800900f2 0x168c33f87b9022e) (w 0x19f40ee81fb0af6 0x6dc00b800b05ca 0x164456e807d04b6 0x81416f82e7168a))) (q (q (w 0x12c011867303ce 0x25746c08cae8013 0x8e2e78a77135a 0x8a025ce4b0651) (w 0x12c19040798db6 0xb7c17387b91c9a 0x2a3c523404b8012 0x1f65a980ad0106)) (q (w 0x2f520dbc40310ed 0x2ec46d241dd8a3a 0x9c411d41fb841a 0x5a44b8423389e6) (w 0x252c643883082d3 0x23bc4b88987131e 0x341451f424995d6 0x9a6226891c84b7))))) (q (q (q (q (w 0x274c097828f17fd 0x19d4537428f94ca 0x1c8454b868d051e 0xb2e29285cf0e3e) (w 0x172c27c82d70bf9 0x1a345e3859b10aa 0xd9c31082cb14b6 0x2164426885b1b7e)) (q (w 0xa3c54b88631092 0x18fc324871f0e42 0x3b4c69842cb8a4a 0x217c2cd8c0f1d9e) (w 0x2a244268675175a 0xb961c882870b9e 0x21d44488bad10d5 0x18a4607879f0dc2))) (q (q (w 0x94c26185710c42 0x57c6df8c8b0d1a 0xa3c36587b502c2 0x191432682e5025e) (w 0x80c29286830c7e 0xb965b883670722 0xa24173c4c31145 0x8140af8dbf1916)) (q (w 0xa3c5e586cb0f6a 0x267c44c8941025e 0x1934172886311be 0xa1c292863f0c8a) (w 0x2dc41b383910406 0x1a3412982e685cb 0x5840af8dbf1916 0x4bc14786cb0f6a)))) (q (q (q (w 0xb94444885b1322 0xd9c5b883910406 0x149431f86490c8a 0x1734607891284a7) (w 0x1a2c31086751222 0xb9648b85250d1a 0xd84173c67911c5 0x243c14787b505ca)) (q (w 0x173c16582531092 0x242a129c63f0c92 0xb5c3e9890503ba 0x240c4868c2f1172) (w 0x19e473e88e2851f 0xa3c3fb890b0a3a 0x172c2e6891317b2 0x5ac26f8510851f))) (q (q (w 0xa3c7b242cb8eba 0x212431f89170b9e 0x173a147c649121e 0x1b7416542e58cea) (w 0xb2e2db87890f0e 0xd260a1800302d9 0x19241a480890241 0xb3a090c64d0c8a)) (q (w 0x1e6451c847d1772 0x100c4828d8f139a 0x864117806f0596 0x24345628ca70506) (w 0x18fc48b89111206 0x243c32688c503de 0xba418d42cb8c92 0x173c05980ad10e6))))))) (q (q (q (q (q (q (w 0x243c32688c503de 0x1374222434f8c92 0xd3c482865d0806 0x1b5436c8abb0e8a) (w 0x2294165808302da 0x50c771890b0242 0xb9c48885070676 0x2094424828f05ca)) (q (w 0x303a090c2530b9e 0xaa147c5e50c5a 0x110a165c1d10f4a 0xf9c02142e788ca) (w 0x1734313834f8be2 0x1bd40f18001045a 0x7fc36086df0dda 0x1a5423a8a3f06c6))) (q (q (w 0x1b645738293140e 0x60b789d30e3e 0x15ca1bac6790b9d 0x21a40f585831df2) (w 0x193418d88c2886b 0x10de1ba85cf0c3a 0x14742298457027d 0x2243e8819711de)) (q (w 0x192432680010106 0x814478863f10de 0xc7430c8664827f 0x1934461813f01ee) (w 0x23dc31f88fd108e 0x192447a85cf0ac6 0x34a40108788827f 0x21bc42388e91e32)))) (q (q (q (w 0x4fc14988f111ca 0x173c2b188f70abe 0x4fe102864911ea 0xa1c3b68d050041) (w 0x2df42a98c2f1172 0x115c477862d09ca 0xac1658c0f1d9e 0x161c102813f11f2)) (q (w 0x90421b81ef0b06 0x230c09085cf086a 0x208c32488f50c9a 0x21bc42388e704a6) (w 0x23c4472863f11fa 0x348209fc37511e6 0x310c1318c590056 0x10d65c7859b11ce))) (q (q (w 0x276221bc62f181d 0x348401588b900ea 0x239c5c78435086e 0x19d447b407591e6) (w 0x2e2a0f0c1e1086b 0x11ac5bc84e302ce 0x24c04781e108ce 0x1db43b180210e9e)) (q (w 0x2394437851d0a9e 0xa4c2c483cd11e2 0x1d447c8a43040a 0x192447a863f11fa) (w 0x59e2e7864d1186 0x39d43e880890001 0x59c47784ff032e 0x23c4437884709ca))))) (q (q (q (q (w 0x18fc47e807511f2 0x23d452182050b9e 0x19ac32688c30c92 0x2b12000c63f11fa) (w 0xc6c12b8cb9015a 0xf644738bcb1982 0x193446181ef0b1e 0x31620b3c64911ea)) (q (w 0x3484171862f0ab2 0x23f45de85cf02ce 0x23d432688c30c7e 0x359462c41678c92) (w 0x35920f0c2e30c5e 0x90469044758cc2 0x192447a8001177a 0x230c31f88fd03c2))) (q (q (w 0x62e785070c9a 0xa4c78c80550be1 0x23c4472886f108e 0x139c27485d680ab) (w 0x147451885510d0e 0xd8c3e8819711de 0x294454b8bad0112 0x1e6c3ca87290042)) (q (w 0x230c32285f10f3a 0x239c32488f50c9a 0x23c4472863f10de 0x10d2120c8f90526) (w 0x59c10243638b9a 0x23e442383630482 0x23d4000859100ea 0x230c31f88fd0c92)))) (q (q (q (w 0x34e20b3c5cf0c9a 0x7bc4d0800b19be 0x8141b180548483 0x168c69081670482) (w 0x23e40f080010b22 0x208c47e813f00ea 0x19341ba88c311ea 0x141c31f86490b9e)) (q (w 0x1a2a000c12104a6 0x33ec54c8bff1456 0xcec2508d730a4a 0x18fc32486450c9a) (w 0x2a5c55d8a6b0d9a 0x1560a18b610daa 0x26140cf880f0332 0x101a03ac6491dc6))) (q (q (w 0x13bc2d884e3079e 0x148c31487330d12 0x128c28685110a42 0x28a439f87a3000e) (w 0x305410182430d52 0x1d4438f8c3f1882 0x1b5c4e98abb152e 0x193407f8b610daa)) (q (w 0xd6c0a1863f0c8a 0x1b5453583450686 0x12840c9880f16c2 0x1d4487825306b6) (w 0x22240a18ee3130a 0x19244c8885b125e 0x1d60e38938800f 0x133c57082d70a05)))))) (q (q (q (q (q (w 0x374c6078ecf07e6 0xfe411c8ac4827f 0x59e05a8b551bde 0x102032c00b00c9) (w 0x7bc13d858119e6 0x7947094239806e 0x906190831d1c32 0xca21b1c649128d)) (q (w 0xc147b88da30c2e 0xc746f08cc103ca 0xdd607086510642 0xd8e505836312a1) (w 0x18bc56c43cf854a 0x7946ec89511cba 0xfe61e780e103de 0x38f44278ac31295))) (q (q (w 0x2b146b6894902ee 0x163c2b48de30cf6 0x315c33283fb0b52 0x35bc304830509ca) (w 0x194415882ab1a3a 0x39c48e80f715ba 0x2522203c0e10636 0x252c547804f0cee)) (q (w 0x6540bf8199109e 0x19b4474895b070e 0x101c1cc84051ebe 0x3dc47483cf07f2) (w 0x7945b943cf86ea 0x33d44b343f99a4a 0x1b5454b840792de 0x10d607b88510e22)))) (q (q (q (w 0x19247508007135d 0xfaa21ac435000f 0x388441b89bd0a4a 0xfae33b885f12f6) (w 0x18841f584351b6d 0x9fc54e80831bb2 0xfe45418259165a 0x19b433b856503c2)) (q (w 0xd4c5058add0cea 0x197a21ac0e10732 0x3d7c6ec8691060e 0x3845058399086a) (w 0x10467c89fe886b 0x2b7434e8cf3074e 0x9ec32f863701c2 0xdc0f78dd904f2))) (q (q (w 0x63470344a381c2 0xe40da85811402 0x6d609182850d7a 0x2b340da803100e5) (w 0xc1433284fd07f6 0xc6c6d280e70c12 0x1ce15880e10946 0x6d401c80b5022d)) (q (w 0xfec2d48acd0b1e 0x39c3048c450246 0x15a4070831b1b4a 0x18d46fd41b58cde) (w 0x1cc0da8dd904f6 0xaac15880e115ba 0x9ec3178dfa80e7 0x1cc6b7831b1bb2))))) (q (q (q (q (w 0xf3c21a82ab054a 0x38456e865106ea 0x16142c0804080e7 0x1034038845502e6) (w 0x38456e81c50796 0xe9c22a41b5806e 0x10a42294375874a 0x325c3e243cf88aa)) (q (w 0x1f443f687e50fba 0x28fc36a808914d6 0x140c0cc84831e7a 0x42c1e785850082) (w 0x22fc1e581b50226 0x38456e862d0c2a 0x19d41ba81d701ee 0x35920dac6770cda))) (q (q (w 0x6d433386650b06 0xc6410280e10cee 0x19942c286bc836b 0x2142214c0e10cce) (w 0x10d62e78d81147e 0x1af41eb8503031a 0x3dc1028123099e 0x130e2e78d808947)) (q (w 0x125c0c684350409 0x16842c28453079e 0x6d421484a30082 0x3bfc70b8261056e) (w 0x2b7414381fd041a 0xdc0eb80f701c2 0x6344e244cf8632 0xb4c21a44d18312)))) (q (q (q (w 0x2b044af818d0342 0xf3c1e5862d0b9e 0x10433385a10b0a 0x75c102827115ba) (w 0x106070857b06ea 0x1f0c3e2868f16dd 0x120c14a8b050fb6 0x18e433a8677036a)) (q (w 0x8140d084f90852 0x9941be825906a6 0x104091839906f6 0x2b7401b81eb1c2e) (w 0xb4e07084cf01ee 0x257c5798ccb0b9d 0x4b45c086d514d6 0x2154477898f1062))) (q (q (w 0xdec1be827105a6 0x3dc56e8e170732 0xdc0f580e1099e 0x6d425142d3840a) (w 0xb4c0c484d10852 0x9640eb820504e2 0x385c020839904ca 0x38456e803703d6)) (q (w 0xfaa0dac0f7099e 0x10a43f386390112 0x6340d084f910be 0xdec02081b51312) (w 0x2b740f58e1706fa 0xdc07b820504e2 0x6d607084cf0732 0x23bc4c489c502d1))))))))) (q (q (q (q (q (q (q (q (w 0x5fc0cc86750cee 0x1a441c38b45032a 0x2ecc53c81c90422 0x3842678399036a) (w 0x5a618c820504e2 0x2ac20dac3010851 0x199c33285830ab2 0x9943178ab084cb)) (q (w 0x6d413880e10342 0x8140b481cb03ee 0x26120b4c319006e 0x28fc42a41b59a2a) (w 0x171a132c989138a 0x5dc05b8265033e 0x20c01b81d701ee 0xe62169c20504e2))) (q (q (w 0x6845584429818e 0x332475c443584e2 0x23bc418812d0cea 0x6840ca8de7086a) (w 0x2ec052842906a6 0x9c40b4808305a6 0x167a0b4c0f7040a 0x39c01880a5013e)) (q (w 0x10a6073859e85a7 0xc6c214819b0b8d 0x3d7c6058cca8853 0x8ea21ac8ef06a6) (w 0xaf415b8af11ade 0x29ac21a83990196 0x23bc4188b810daa 0x10a40d081951bce)))) (q (q (q (w 0x194405d82d30312 0xc6c16880f704e2 0x2c3c64142bd81c2 0xd84673879d0f7e) (w 0x5fc418898f159e 0x261c11184a510aa 0x9c447787df1312 0x2e02169c399050e)) (q (w 0xe44ff4429894e 0x15e427c80111baa 0x634251ca2f0cce 0x369433a866d05a6) (w 0x3dc56e83991e2e 0xaf4070831b01ce 0x128a169c20502d2 0x128e07380e115ba))) (q (q (w 0x2bac59f44a7831a 0x5fc3368677131e 0x1c3c25287b510aa 0x27144c384350446) (w 0x129c47787df1312 0xb4c1a98f5f0cea 0xc6c16880f704e2 0x5a61028169057a)) (q (w 0x1c4c53e8a4904dd 0x3dfc47f89bd0682 0x149433b87dc857b 0x1f9c3f287c51966) (w 0x1c4c53e82770112 0x2c14347888d0682 0x15341d942d39c8a 0x17dc42e443584de))))) (q (q (q (q (w 0x1bfc5358c0b0686 0x39d451f44a7886a 0x133e3e888470112 0x6640c682d3094e) (w 0x75c1a982bd0342 0x3d2c41642bd85a2 0xb4e40d87c50fde 0x20644328f4712dd)) (q (w 0x1b6c16984a706c2 0x63426784350e06 0xe6414381a10332 0x1b6c71344dd833e) (w 0x22341a087150b9e 0x10473a84a70d1e 0x14540d0840b016e 0x385c340837b0a66))) (q (q (w 0x3ac0f5818d117e 0x3400d801301da 0xaf417583290ad2 0x2b7426e83530606) (w 0xb4419081d7040a 0x5a4070819f063a 0x1f6c14a84a68083 0x3d3c13b40eb92d2)) (q (w 0x1c4c38a8a7d0db6 0x3914347888d067e 0x8a075c0eb094e 0x10d438186db0ce2) (w 0xd4c1cc82870cda 0xb440eb820501d6 0x5a4190819f063a 0x133a011c0410332)))) (q (q (q (w 0x6340118041960a 0xc840eb82050342 0x1c12011c169033e 0x161438084570986) (w 0x1b3c0eb82050b22 0xd0c03c871481d7 0xa1c446839906a6 0x8140cc804101d6)) (q (w 0x19ec0cf82d103ae 0x19d41948ebb03e6 0xc84011866f063a 0x6840c680e102d2) (w 0x1c545eb888a8047 0x25c44c581390f62 0x19ec33a898f15d6 0x263a03cc8310cde))) (q (q (w 0xd8409c89710ce2 0x1bfc5358341068e 0x1e44c3822304de 0x5fc03cc2711062) (w 0xb4419081d7138a 0x26244778169063a 0x62410282710046 0x83415b8f7081d7)) (q (w 0xcfe07f895e857b 0x3dc41be898f0852 0x2154418831d05a2 0xc2456c437b91de) (w 0x7ac1088387130a 0xaf41cc837b0392 0x65407583210ca2 0x5a418e819b1012)))))) (q (q (q (q (q (w 0x814138802301c2 0xe6414380788337 0x75c0ca819b0606 0x5a418e82d10642) (w 0x814138802311de 0x64419f880880f3 0x1c0c36d8f011062 0x27140448a3f04ea)) (q (w 0x3ac42a80790fbe 0x75c01188ef1312 0x81413881690642 0x1e633a8da48047) (w 0x29f44a9827503ae 0x3c041b786d90446 0x20ac4278d0d1a0a 0x252c4748199031a))) (q (q (w 0x8140118f1d04e2 0x1eac78040eb80e6 0x20ac4278d0d1a0a 0xe640cc818d06a6) (w 0x3c5c075416991d2 0x9c44a582d102d2 0x3ae03982050046 0x5a60c6825b109d)) (q (w 0xc7418d80f703ae 0x8c4a58f1d01d6 0x684039820504e2 0x81413880231296) (w 0xadc1cc402380e6 0x3c740b4407386fa 0x63471e40eb9296 0xb4407b842882d3)))) (q (q (q (w 0x2f3a0cdc31b0642 0x316477c831b07f6 0x5dc59c425b85c6 0x31c40da425184a2) (w 0x303c13882eb0c3a 0x3840738a2f0cce 0x944251823a856f 0x101417183990bf6)) (q (w 0x303c33285a5056e 0xc6c19080e7145e 0x94601180e104e2 0x37dc60785fb1895) (w 0xc6417082e3060a 0x22cc23c8502856f 0x5a466a811702ee 0xaf656e88b90246))) (q (q (w 0x2dc22885bf0769 0x2f6415e80130226 0x3b3c60786371172 0x7f41c1803700ea) (w 0x17b416182b7063a 0x303c5d9407595ba 0x1d41cc8303060e 0xdc4b68e1680eb)) (q (w 0x93a05bc31d1766 0x375433a867708e6 0x99c63b80450c02 0x2dc7b88efd12da) (w 0x11656e86510732 0x2b7402282b90835 0x3c04169404580ea 0x9d438186db00eb))))) (q (q (q (q (w 0x94402280e0816f 0x2f22022c023040a 0x39d2127c1f70e76 0x358a03ac16f00ea) (w 0xafc07088170cea 0x382022c023008a 0x8c022825181e6 0x9461288022808b)) (q (w 0xb444a986b91765 0x1b545358bed15e6 0x213c6868d051e02 0x6640c6882b163e) (w 0x9444ad80e10342 0x253c48e82050046 0x252a128c04511d2 0x814022825104e2))) (q (q (w 0x1141598362808b 0x368c6e142518046 0x6940538452856f 0x199c09187471842) (w 0x7b418e85a50976 0x3446f8830706ee 0xacc5058ab3080a 0x3c1c3b742bd81c2)) (q (w 0x55442685151106 0x15141d4801b1252 0x14a20aac4fb186e 0x239c494892501ee) (w 0x18b430b88b9063a 0xb0e3408aeb0a6e 0x13545fa80e5024d 0x18e434b8515077a)))) (q (q (q (w 0x199c16186771c36 0x11242258d6102aa 0x3d4c024845708e6 0x29c05680b30c02) (w 0x2cb41338a9d0106 0x34945418efd04b2 0x374c15b80e1057a 0x1261598a0b1566)) (q (w 0xfe433a881701c1 0x374c02481cb0392 0x176c1fc40498566 0xacc6e981cb163e) (w 0x2b841f88b5a82ab 0x17746e485ab0782 0x11f430087351ba6 0x199c23a8680857b))) (q (q (w 0xaf42b283bf0772 0xadc69280d1060e 0x9a4300826702aa 0x12423e87350332) (w 0x374c1288ab31416 0x8e01180450566 0x8a022c3771a9d 0x1aac2cb40498ce6)) (q (w 0x5561cc84f518d2 0x260c18d82111689 0x3841b6834b06d6 0x19e455842518cf2) (w 0x8c134c20504e2 0x5cc11c8f38856f 0x96c13c8e4306a2 0x7bc70b836b0732))))))) (q (q (q (q (q (q (w 0x12c18d81e503da 0x2b7415b8e190482 0x126011804901c2 0xe6413c8e43022d) (w 0x7940f68e1706d6 0x9040c680090636 0x5ce56e819f1c32 0x8e6024802301c2)) (q (w 0x28fc40980ff12d1 0x1ab414384c30e0a 0x157470b845718ce 0x134c2c8821103e6) (w 0x18e45a289951646 0x2b7410286210602 0x6340cc81a1033e 0x3fc4a3421183ae))) (q (q (w 0x2e14075884f1006 0x199c33285850ab6 0x151c0eb821114f2 0x6340d0819f040a) (w 0x8e433e867f0ce6 0x126011804901c2 0x2618d80090641 0x19e401180e10092)) (q (w 0x19e401140498046 0x5a4091880081d7 0x1fd47678c0f18c6 0xe6433e8ab303fa) (w 0x3ac40b8e1706d6 0x335c0258e33063a 0x8c56e80f30012 0x5e2011c0e10092)))) (q (q (q (w 0x169c30140498162 0x2fe05f870081d7 0xf1a108c1e9049d 0x8bc0284239878a) (w 0x9e60e382ca80a3 0x4aa15bc52518c9 0x338c428412b838e 0xb0e2bb85ea857b)) (q (w 0xb2e5cf844d07b9 0x98a169ced11869 0x7540ae42639da2 0x7560d68c2682bb) (w 0xa3a105c3a90415 0xdc4128428f838e 0x2fe00580be84a3 0x1562170c0b51975))) (q (q (w 0x15c425c433f85c6 0xd8e04684008697 0x35842ff85830b91 0x9fc2ef8c9d00d2) (w 0x35aa1b6c2a90462 0x71c6214371839e 0xcfe317833e86f7 0x16ca155c2ab0591)) (q (w 0x276c0b642c98a3a 0x12921dcc0890522 0x166c1ae43bd8522 0xfcc1478d2e86bb) (w 0x60c3e8428f9482 0xf1e54e8204877f 0x89442343dd850e 0x110c1e8895c844b))))) (q (q (q (q (w 0x3fc40342bb8576 0x72c0fd80e087a3 0x168c1848cce83f7 0x106c18d430981c2) (w 0x3843288cd11ee2 0x7ee18481fa87e3 0x37041fdc66d1b49 0x340c0c687de8803)) (q (w 0x368c0398205011a 0x2343f344358046 0xfc4336807e8893 0x19fc710444b9b46) (w 0x1f9c0458a5f02da 0x63442f80230342 0x240e783fa88eb 0x241fd41cf81c2))) (q (q (w 0x315c58943fb81c2 0x72c45a8e9d05c6 0xc8418d80230876 0x10a442d447981c2) (w 0x2142251c833135e 0x1924416896f0852 0x19d420344a78946 0x2e0436a8ef3152e)) (q (w 0x20b44b7885106c2 0xffc28a8976880f 0x203c42d8be500aa 0x19244d787e315b6) (w 0x29e431084068973 0x5a461180e50972 0xc7418d80370b8e 0x6340cf84a705a2)))) (q (q (q (w 0x38401181990342 0x192440741698aae 0xc847ba8328880f 0x3840b480f7063a) (w 0x16a412d863c82d3 0x10ec24883f718a2 0xca6070866b0046 0xfde40780ff0945)) (q (w 0x18f42d486770a85 0x1574070866b04b6 0x5a40d081990652 0xb5435043299b76) (w 0x17411581d50dea 0xd4c1a28343035a 0xa6c2b785cd0732 0x34242f782870542))) (q (q (w 0x1b641e98a6b15ce 0x2f9443c8abf0daa 0xd8c045846517b6 0x19dc56c405d8046) (w 0x8ae0cc846d03ab 0x1644115805d12dd 0x25943ed80e10cd6 0x21440d081690652)) (q (w 0x361a02ec18d0652 0x22c73a88eb00d6 0x1743e888f5108e 0x6840c6819f0046) (w 0xfac2e7405d9a02 0x8c42f808b12d2 0x3c82035c199031a 0x14946e34169831a)))))) (q (q (q (q (q (w 0x5a442e8b0b14ee 0x219442683611752 0x1740cc818d1036 0x5a6011806b08ca) (w 0x173c4d6819b12dd 0xf6c50582a51ade 0x8c21d81ef1c92 0x1632115c0e10ca2)) (q (w 0x2dc2c881d7061e 0x8ac102829508d2 0x67c21d81690116 0x6640d0818d01c2) (w 0x8c035846500ba 0x1b6471488f682d3 0xc045a280750cea 0x81423485910cca))) (q (q (w 0x11940cc81a1033e 0x1ac4738ba911fe 0x211c045805d01c2 0x23aa035c023031a) (w 0x282c1528d6f0b9e 0x239c0358e49154a 0x174070865102d2 0x163c2e28ca680d7)) (q (w 0x2f5c28641699ada 0x19d43ee803f0a4a 0x1b6453e83b30cf6 0x34147848f010ebe) (w 0x66c0eb81ef040a 0x1f443f68de7025a 0x10ec02e806b0f8a 0x6840c685470046)))) (q (q (q (w 0x1ae33e805d8332 0x1f94296867f0fb9 0x341403587ed0046 0x10ec3e28de70f9a) (w 0x6840c685470046 0x17400481ef0332 0x19e4591406b81c2 0x7bc332866b0602)) (q (w 0x11d20cdc0e10012 0x279436d87931a12 0x75c0cc82750e06 0x34140cd859100d6) (w 0x17400481ef040a 0x10ec0c681a101c2 0xdac1f8406b8046 0x1aa0cdcc670732))) (q (q (w 0x240f5819b050e 0x552035c0e100ba 0x1ac02e80e102e6 0x8ae33c899482e7) (w 0x24035817306d6 0x3bca02ec0e100ba 0x1746b4840109e6 0x368c3e4406b81c2)) (q (w 0x2ec40fd8e9d07e2 0x1ac339817381c2 0x19cc02e406b80ba 0xa8633685ce8537) (w 0x10468280b71af1 0x67c21d818d0342 0x81402e82870332 0x1060eb80230536))))) (q (q (q (q (w 0x7ec02081cf1c21 0x11e2020c05d0536 0x368c0f783f10cde 0xa6c0fd8041016f) (w 0xfc2020c06b00ba 0x37046b4837d0612 0x17403580410732 0x1f7c4e28cd88083)) (q (w 0x81411983fa80bb 0xdf41f883090082 0x3846b48dc10732 0x1ae6e08d690896) (w 0x1ac0b981fb016d 0x39e41118774816f 0x19c46f38971012e 0xa1c16d80bb0312))) (q (q (w 0x9c4477802300d6 0x5ce02080b7040a 0x10d452c867112e1 0x19bc03989871be6) (w 0x2624477817307e2 0x7ec05b820504e2 0xa1c02080230876 0x6d2035c67300d6)) (q (w 0x1ce020820504e2 0x19d44c3881112c5 0x3c9441880451b4a 0x23bc07b8855012e) (w 0x241908ce905a2 0x262407080230636 0x814138898f1252 0x2ac2022c06b0082)))) (q (q (q (w 0x104102827105d2 0x23bc1118cca816f 0x2ac430882870336 0x44c42a809713a2) (w 0x221405b831d01ee 0x1140eb81eb03e6 0x8c102827100e6 0xe40b440458082)) (q (w 0x245668cb91baa 0x3840f78e491982 0x28bc27e860880e7 0x334433a8d5d1bf6) (w 0x114039806b0ca2 0xc6c19080e70012 0x199205bc0e11baa 0x1fc182860909ee))) (q (q (w 0x114039806b0cbe 0x5a607080090636 0x346c0b9cd1f0731 0x19446688dd5016e) (w 0x1cc0b4825b0012 0x5ca05bc0e1008a 0x355a0b9c0e10012 0x6543b741cf854a)) (q (w 0x5cc0bb8a4b0172 0x1e4423085cd039e 0x221453888710ed6 0x96c05b867519aa) (w 0x2419080e702d2 0x384011843b0636 0x114020807300d6 0x1d8c55b82ba816f)))))))) (q (q (q (w 0x25c2073cbab08c2 0x23bc404895f00aa 0xcd408580e7131e 0xcf40bb8cd507d6) (w 0x185c33b8aeb063a 0xc1c1fc89951506 0x20c13d83990336 0x10ec035865119a2)) (q (w 0x29e40f681e50046 0x1140208073016e 0x2cb41cc405581c2 0x38412d83f1054a) (w 0x11403980b703ca 0x1140398ef300aa 0x116022807309e2 0x19d431589751ead))) (q (q (w 0x36dc7798d010942 0x8c21d806b151e 0x1560bf8041036a 0x25c440f814317c1) (w 0x261c33b80738876 0x37cc42a8ad90cea 0x26243ef88ef130a 0x154011843b0082)) (q (w 0x2e4408f879c816f 0x203c1cc82871682 0x1734419819106ee 0x197c56c89af12ea) (w 0x10ec54780e10cee 0x8c045806b016e 0x1cf 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084261361771176714298),(1,47688366808428672603897123629693132814),(2,297137347494770285183347638311),(3,9298194960921280569403),(4,136901748514982),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(16,8782530966338704686193726175043598),(17,12953509966),(20,15975704609030874193934),(21,1121528813870252205),(23,109412682498185),(30,411078048925822023393198867443441444667426),(31,1982578),(32,131956496408759),(33,297137347494716231541116469282),(34,131954348843146),(35,12886425686),(36,932332544376094855),(37,76171514141193877023252652),(39,37782510941179011878084630),(40,1085463729074856075),(41,11806479219254303776797),(42,72544035548448651822227600),(43,827043686533867342118183862342),(44,9187564045425672847533),(45,12765709902292852555850),(46,6125842350033990642884361899597862),(50,126457729998987),(51,96768768655499),(53,139104328622263),(57,4543799525417410410648927822143505),(58,5801229708097317846266337474895886),(60,1058448179295846566),(62,39881606673133523814349289646949916694),(63,1089973376687399081),(64,111611974221965),(76,8634058125027579117706),(77,7084265865370938335296),(81,1085463728873529489),(91,72544035548448651822104672),(95,7674777888649368551563),(96,3579082724901046591502),(97,1040455772025577647),(98,9187564043226247192749),(104,1085473625216540847),(106,8855446076609772716209),(108,15975704552955713937422),(109,9298167939323516395550),(110,1562779309347913753),(112,16644579511),(113,123158255820847),(115,2676402519992773390605257574070271063437336593),(117,1121528812326486185),(118,14161469587),(119,1630414672786972714),(120,1491030),(121,139104932995265),(126,100066162573335),(128,75264524637605818181296335),(131,981884780364947479),(144,7084261361771176714304),(146,1080987069696835665),(149,75264635367615354703216865),(157,117570471193471488694116358),(159,9187564043224166563992),(162,1013415473569824784),(170,5111783786803820614661358690427054),(171,68010120971495980710117514),(172,981886983952621703),(174,8412526041763293757582),(179,8670902060383414247575),(205,869297544702066856),(215,932352336927637648),(216,194621209362531),(217,873790146729820294),(218,15436873824),(219,32342123342444148541308942),(220,124804368777350),(221,111234457600773039487164461),(222,8634112168222302503083),(223,32340979549718945017839630),(224,14905419600110310195234),(225,873791246241448070),(226,873793445264703622),(227,136905372786883),(234,1794151),(236,1116998272919207993),(237,1085495067438088337),(238,37782879903088132489469969),(239,37783211944481458322112560),(240,9187573047676252905653),(241,10847144912192706764806),(243,76171513956544093009338519),(248,1040455770549117063),(250,70126220951324129169359015),(251,1035923583082487942),(252,8486322025807343861928),(254,1035928531555983534),(258,1425454),(259,9187564043226314293448),(260,3357676757270472679438),(261,9187564041576375804108),(263,109962371203209),(264,69520909405721580577022087),(266,133606837706953),(267,557138303620693416452764680206),(269,986402681496264843),(272,13825368142),(274,3772919407976569945140582282412046),(276,163425616307353245215308726278),(277,76171514195260712320139431),(278,10994736881380184383498),(282,139104932995288),(284,1085496718383653069),(285,133056343834720),(286,4746598883509989897574609851596936),(287,1053944578930204810),(288,8412584595156257595542),(290,10552519497145680912406),(292,5111746643766496111482519551737903),(293,76473745672688416541237442),(295,8486439136440018600103),(296,8265010643666361311328),(297,7084261361771176714269),(298,16616688732437931716369072554770653190),(302,623997044324487282614945054891),(305,1044962122311278798),(306,39881383564149585715570954143646531598),(308,1008912431953928366),(312,106115153797167),(313,13577312604387119996945),(316,9187573055923462873261),(325,1040455771018895529),(327,623997044398305785206686482577),(336,2072663),(341,510089633608669632947941408902),(347,37782879876059936313393181),(349,100953940049995798590119950),(350,824241754198425630),(353,9298244509318241820880),(355,594269858843580798572375916678),(356,571966081251154743316013768764),(357,1035942277397676171),(358,616559426170573551440616980560),(361,1044962122311344334),(363,8892357587952331268290),(364,93469629595694),(366,11289920813158069854226),(368,579425459663898567308504809606),(370,1925207),(371,12322933991431280402446),(373,1089973376486105234),(374,8523269560997508169866),(377,1117015865373171770),(382,309519165923762285324668370958),(383,517249969341432039186687935647780430217282),(384,9039985566143269421200),(393,15201238631798725541936),(395,122406174417886809864421391),(401,1094499516303065238),(402,75264524556531677361733805),(405,851283145185796182),(406,309519165554827392302383767566),(408,1085494517749383337),(415,9187573047676185796789),(420,2312459644815663473045342135771150),(421,57491484122092335728539755907505143818),(423,500915584819737903047902408737638804979746),(430,76171514199764862173053100),(431,37783101309046415268732945),(436,15704965226),(438,1085496714558021771),(439,1771099123350428139534),(440,9187568552323835101357),(441,37783101309053012338401309),(442,13893132430),(444,1053939631262097546),(445,9187564043226314383566),(447,1531959),(448,1585320401255915597),(449,75264524651099022461124785),(452,12765583798203610259485),(453,1491059),(454,1441249191900184632),(458,37783396483989135304392752),(461,80273610948675),(474,9298244509318241714379),(475,14499591248083033849922),(476,2398346971400487780369),(478,2398288421856552861713),(479,837756952133451792),(481,9298140883638609731611),(483,932341891298746414),(484,136904567423128),(487,113813212414094),(488,8043465012764586795031),(490,1490999),(493,75264155680195898076684457),(494,932338592024764462),(496,123314123386405015691821122),(497,960738189015586725194300145681),(502,136904701649097),(503,4868357723079779336619114633617434),(504,869295345477451944),(505,1121528813870252208),(506,72846193157825370428661928),(507,41875347212669896010082181074974556191),(508,579424854020289055635369484460),(510,2398346975798534291481),(514,103916131229862),(515,126454038454296),(516,1585329197751664719),(517,75264044999738604926918859),(522,981897982156300426),(523,1053962173263995018),(524,11142189240628413808657),(525,1026919682631073959),(529,12765583798204147130397),(530,16107069552),(531,16107659376),(532,4611951758295274070038),(534,4888640139939974774712818837504176),(539,1121529914053157045),(548,8855085735304879267855),(550,13960339651),(551,9298212941231439978587),(566,981870484633411611),(571,8412728724089973891266),(573,8412670175645416308881),(577,5111761502069281994995005567393822),(578,8043618171438351753274),(580,8855491120847081283680),(581,8855419042361449373723),(585,1080987069898670224),(586,1008923428546789520),(590,11142342363015744405542),(591,139104864895066),(592,15436316700),(594,1771099123350428106769),(598,119860996235410),(599,133055135768722),(600,133055538421906),(602,9150512881256066572303),(603,564558995558641344821335548071),(606,52174511276858908223245567086349860904),(607,2031851),(611,121510666330258),(616,7121226926205807886385),(629,1008908579233275962),(632,1925350),(633,9335174031211019157671),(640,9187564043223428407462),(642,34156139337725794375401519),(644,34156102444244244965580829),(646,12765561280206010277919),(662,37782879876059934434238478),(665,8412728729038447247554),(666,824242854582894678),(668,29319808829428677921341469),(669,16644784218),(670,127558852329543),(671,14020088509751939129436),(677,55312525693450841385033775),(682,1040445322906624081),(688,16644177936),(690,15705358563),(691,16242229475),(692,16242262243),(693,981871590654828571),(697,124806650757288),(700,75264635295515424098238598),(718,1085468127255666827),(726,74962256293718160435437736),(730,13356005721448725102634),(736,1085496716772638891),(739,86871620378763),(743,1982551),(748,7464550728467797728603775821422622),(756,10551947481162623344671),(764,1058442130840871051),(772,1121515066753458342),(775,940939013525403965817992208413),(777,932332544376094859),(785,16644980966),(787,111225787599529898595065903),(789,15705358442),(792,8966135550450710536373),(805,126456052187152),(807,15053083658781287170102),(810,4612231007314788229180),(812,4464621025927287545903),(813,1855518784564428829),(834,12885844032),(841,12322780866295170981919),(842,1441214007528095791),(845,14351864145614343323654),(846,1035941727305842822),(847,14499438098204019736582),(849,14315123789751604543522),(850,14942159955973048975366),(851,15089733908562725388294),(855,11584825526706189361181),(856,3547451),(857,3579064711052628901902),(858,5050884557558932928429125058838662),(864,14499591230488700059682),(866,7464550728467797809687260811755567),(867,1080987066072694873),(872,3547421),(877,3514655),(878,3547423),(881,14462787848422581518390),(882,1771099121151404851217),(884,139104933011672),(889,3219755),(893,3219811),(894,2398346971951317467174),(898,34155991687194967395319822),(899,3186995),(901,36272091640008663909163026),(903,3383611),(907,96768164479022),(910,80273610948709),(916,3547457),(917,3219787),(921,15052993570294320398402),(922,1085495068646301872),(923,262473514573395310948597170186),(924,932341339932188702),(926,1035908187906162790),(928,3023183),(930,3481935),(931,126457260597382),(935,3383639),(936,3449175),(939,1562817794536857656),(942,3514715),(948,3023201),(949,1080944184179867760),(952,136351522848936),(953,2515266397298923014271456770277404),(959,2974017),(960,32644945066126123295170586),(962,32342381650910976496189482),(968,1053922586415644778),(971,837753100084912186),(972,7674777889749484298379),(976,297140974714950986839901093940),(979,932341341543014539),(980,264946977058590268120166260767),(983,16913465468),(984,11585118278274758623261),(985,1661878294238453782),(987,1080969473349263407),(988,1026919683100868776),(989,309519165923766794971609792538),(990,824246153117777944),(992,3383659),(1003,132505983885488),(1017,1040445877024907399),(1019,9187573055923462873301),(1032,37783101309046414865981457),(1035,1121529364297031849),(1038,4169450593402942357552),(1039,8265123242997524987979),(1057,133603213631638),(1075,114363102478351),(1078,819735405792378934),(1080,837749804301860922),(1081,864771402066083904),(1089,981864992377716826),(1090,1008886590141939808),(1091,8634058125577939419334),(1095,9298244509318241714380),(1097,1292583126337929242),(1099,104576695564619044209549341),(1101,123617277192009961460531234),(1103,1053965468308422745),(1104,1585333595798167632),(1109,9335137988668561154249),(1110,2398346971400487747601),(1111,1040455772629557383),(1112,1044962121035997319),(1113,1058460275534192779),(1116,8892357580805304344770),(1117,5111783787106199801156788100366530),(1119,1121523315976560841),(1120,136905574113449),(1130,819754099772031030),(1173,4612172457219889520669),(1174,27808651491859996669722653),(1176,9039931538342447481026),(1206,1121528813870096557),(1210,37783101309056311880015901),(1226,76171514204273412018700455),(1227,1621361843598065703),(1232,1040455772562309254),(1234,16644522042),(1250,8264925050529462878257),(1251,3579078226249758760989),(1252,12322934001327489499206),(1253,1026942225639678146),(1255,2031846),(1257,3383583),(1258,2398346976348290105366),(1259,616566986015765835073474797762),(1260,9187573055923462799573),(1262,1288079525166702614),(1264,8264979067335235330075),(1265,1094503917638443206),(1266,3383599),(1268,2031803),(1270,136354878177310),(1273,8486484144393913065499),(1274,8855473062466563088465),(1275,8855148803293056737310),(1276,594245071879327059109264850984),(1277,3579064711049407315990),(1280,114363102224523),(1281,136355146186839),(1282,7158178974346951868550),(1283,1441214007528063023),(1284,86447051377357769156001904),(1285,127005875372207),(1286,8855301932278463569979),(1287,16644964464),(1288,16644833376),(1289,1094501718279250095),(1290,126456320155706),(1291,1585329197751664657),(1292,136352327458880),(1293,1288079525166702606),(1294,596757225045801650684908077250),(1296,16644489303),(1297,2031798),(1299,11142315338119512449038),(1300,282280554095039643588122443794),(1302,86446682442476294964969574),(1303,134702658117778),(1304,1585335794821455960),(1306,37781330209935160945033242),(1308,75264044999737504878420162),(1309,4169256925423617753102),(1310,1292559484488826894),(1311,1771099121151404851214),(1312,1121528814205984944),(1314,2398346971950243561486),(1317,4612172460518827057181),(1318,80273610948694),(1319,1117015863091470423),(1320,3514721),(1321,2892097),(1322,176478126571600),(1323,3514703),(1324,264946674421302480245042307086),(1325,616566985867709923647262564412),(1326,3579082724898160984081),(1328,3121473),(1329,3579082729848245289008),(1330,3383643),(1331,2312459644815663563120083932143647),(1332,2842939),(1333,3416379),(1335,8855491084563197567006),(1336,1134987379708313724),(1337,262473514905463726972644950026),(1338,10604142622),(1340,1121530463741853863),(1341,1044962120432017583),(1342,3481903),(1343,67705712620638843091812430),(1345,106114617548957),(1347,9187527987483609186358),(1349,3547439),(1350,68915892971990466314748043),(1351,1080977169931051089),(1352,16912924796),(1353,1040432131183337622),(1354,2892119),(1355,3416445),(1358,932341891634380959),(1359,14315123807345938333762),(1360,16644292638),(1361,38884462646547523806025379523173154863),(1362,8523269566496677159081),(1363,842269348257251467),(1364,932341340804694166),(1365,136352328237120),(1366,136354475720800),(1367,16241918016),(1369,132504104698031),(1370,2398346971951317434382),(1371,3383631),(1373,3416411),(1375,2951834874649078087697),(1378,1040432130981970062),(1380,1134992872366907451),(1382,15503745190),(1383,9298240005718076661856),(1384,4169432588352093806640),(1386,1080959577744744497),(1387,869295345141883022),(1388,1982567),(1389,8486340030308973068315),(1390,2040037),(1391,102816619372691),(1393,133606098829414),(1395,3481969),(1397,1135030266030686301),(1398,1080987070167130256),(1400,1040445877024571527),(1401,94905289007684416478355482),(1402,1441187618644942865),(1404,3023211),(1406,1135037413930401964),(1407,1085463728604979342),(1408,2398346977999168159767),(1411,132505110683697),(1412,2398346971951317467150),(1413,37783101309053563100954672),(1414,936862532081139847),(1417,1089999768187879590),(1418,132506722107501),(1420,2398346977998698528794),(1421,11584848044703789326362),(1422,12802864628353636720666),(1423,9298244486775166017692),(1424,9150639005139001606187),(1425,1135041812513890484),(1426,3121467),(1427,1058466322848465038),(1428,15436529751),(1429,75264524642109965081100456),(1430,103915594293390),(1431,131953610063959),(1432,3416427),(1433,70729798237272470224715911),(1434,2535581007247792759327058047754287),(1435,1085491220020134095),(1438,1080943079768596527),(1439,14020088508102268911676),(1440,13577366650333239574576),(1441,7084252354570109820987),(1442,1135044011537268916),(1443,936862535503962271),(1444,8855301946026721869968),(1446,9187505493132019597506),(1447,7084387452663326171179),(1448,5050914267817201515230301978230923),(1449,1058442130840731787),(1450,113812541137055),(1451,1085491219147604166),(1452,3579064711052628934726),(1454,2072824),(1456,1288077324264357913),(1459,2213875024314985824270),(1460,37781330205426611837419534),(1461,127007620407462),(1462,1292566082363932698),(1463,26296350451642499535708185),(1464,1441220604597829661),(1465,8633913992795529773222),(1466,100617462005907),(1467,13356005721448725102666),(1469,119861331779735),(1471,3579064710499651502097),(1473,12765709902292852490266),(1475,114363102093451),(1476,3579082731499056414794),(1478,1022417731398590602),(1479,1085494518957400233),(1480,4169450602750334599185),(1481,1035925232752582790),(1482,29319698144468880494641177),(1484,37782916774043986845720624),(1485,7158160950600714502278),(1486,8301854575722788700294),(1488,10551929466763308425241),(1489,4462655056206179551408873255616652),(1490,114363102478471),(1493,1585329197751697487),(1494,96722588838731328396992572),(1497,1035928531555958952),(1498,37783101309060161311834191),(1499,13577312604388730609711),(1500,136904701575337),(1501,96768432914478),(1502,1121523315976364201),(1503,37783212016548400826384464),(1505,4169432588351825379376),(1506,824254950418817166),(1507,1121530463808970968),(1512,1026919682631098536),(1513,1292601816894627888),(1518,175933739245628),(1519,2312442300053332916468614301057042),(1520,2951834876848101343249),(1521,981886983818403975),(1523,8929264577001349898375),(1524,127005875159086),(1525,133602944999571),(1528,12765561280206010277917),(1533,13577366650333239771216),(1534,114857140314784724117102651),(1537,623997044324487282064853745838),(1538,132506990485680),(1539,70730204160229230425260170),(1540,1040432130646196270),(1541,11585037196439035723823),(1542,5111761502069282085085689812615227),(1543,136905574195431),(1546,1441187618846318617),(1547,1585335794821431325),(1548,3579082725447916797974),(1550,9298244509318174605513),(1551,126458468417626),(1553,116009685147786),(1554,10588723865274370416666),(1556,454634856505781752285016908601761049657410),(1557,34156139261164601313984526),(1560,37782510941183410327478320),(1561,12987070831177098764368),(1563,9187505488733100589209),(1564,136905372664009),(1565,8458787380978076171463203540525082),(1566,37782879876059936313434141),(1567,1441220604597854264),(1568,1441220604597854256),(1570,139104932921525),(1572,95662813470735),(1574,136905372663977),(1575,106397794988025603334725646),(1578,1589821252104175642),(1579,119310837670039),(1580,136905506881717),(1581,1445717610041507888),(1582,2974049),(1583,616566985867709923647262564411),(1584,1585320400987488281),(1585,9298244509318174679241),(1589,1945599024791339022),(1590,126456051949622),(1593,932356186828841099),(1595,9187564044322335940742),(1596,37782510941179012280967216),(1597,132503030833198),(1598,123616834470152191827386402),(1599,1040455771018879081),(1602,72543814313632103021019278),(1604,37783101309046965024546833),(1605,14020966716625669070901),(1606,117269494144196338226946082),(1607,4611978784841981575194),(1608,122407096840658888262115334),(1610,175934544551984),(1612,37782879822009044203593745),(1613,309514329630138468605683425297),(1614,1085463729074946190),(1615,932356186829086859),(1616,119861331779730),(1617,8486322025257252274310),(1618,2914878330610391531537),(1619,8633913992245169733770),(1620,616566986015765833424005963970),(1621,70730204160228680669446282),(1624,32341680553021941620269073),(1627,8265082710607321956496),(1630,8633913992245169840270),(1632,127005875363990),(1634,7158124910807975280774),(1638,67707557569739948162424879),(1639,1089998115900416169),(1640,1876088),(1641,4612231007314721120316),(1642,873798942822842502),(1643,132504104689837),(1645,3579082724901046837265),(1646,9187573055923462799541),(1648,11806479192865622056977),(1650,100065759912075),(1652,873798944165191818),(1653,1121528813870399654),(1654,11843593371689775751199),(1655,1135030811692597264),(1656,1040445877024710791),(1657,70428415427167397363171462),(1663,126456722808896),(1664,16108011632),(1666,927828394320977935),(1668,13577312602188029493265),(1669,1884342),(1671,8855274911783164182555),(1672,14631223386),(1673,126457662333006),(1675,7600923336362504347663),(1676,7600923328665922953231),(1678,564559297937638673671957897362),(1681,264946977058585754074440089626),(1683,8855419053355559501905),(1684,109412398870107956041179215),(1685,864790096045736000),(1686,601696894284332867983982583872),(1688,9298244509318241452204),(1689,72844938756707060769087634),(1690,23878683279856727799078929),(1691,1094503917571063974),(1692,6862977020473640075402),(1693,133056343293982),(1694,2031858),(1696,72846340947976033335263408),(1697,623994928445985477490598428826),(1698,11806425149670160793647),(1699,104576695564622343550132250),(1700,12322906976431257542726),(1701,9298140877039728304144),(1702,4543804502870635753196970512089228),(1704,37783101309053562094321711),(1705,2957607),(1706,127008760971369),(1708,6125797787819870336855373083172906),(1709,8634058098081557733406),(1711,8892141388779454971934),(1713,9298280541963685331113),(1715,8892141388778314014750),(1719,8965941876972485673080),(1720,13356163207),(1722,10604044318),(1723,68917073739274111866699970),(1724,16979836958),(1726,12765628834750780792858),(1728,711647911733485583),(1729,1271288134118283426971757827006145081196797986),(1730,9298140884736309698590),(1732,9298239962829606625341),(1733,1121523315976298665),(1734,8043694749126906568850),(1735,1013423729169260689),(1736,15436333086),(1737,70428415436174596618125454),(1739,136354475475033),(1740,9298212923638247186507),(1743,8634085116382599127127),(1749,2398328957001978265617),(1750,129203220398110),(1751,129203220455454),(1753,128104850071694),(1754,579425459663898580501503492230),(1755,15436562490),(1757,16242229335),(1758,8855364996965891448886),(1762,9298086833846011830353),(1766,74055635513297859050127502),(1770,12282093703),(1774,1094475325906346131),(1776,9187577558970112794774),(1778,1008862947822919751),(1779,869281595943796752),(1781,1089999768255258822),(1782,7158160955549053763722),(1784,136904768463029),(1785,8265069165717538734161),(1786,936862533691826311),(1787,1121523862846480534),(1792,15705333939),(1796,9298023757610624966720),(1798,15237492540077366697998),(1804,106115422871725),(1807,9150566931049000927325),(1808,8855419025868774957083),(1810,37783101309056312685486140),(1813,6899906541816393212043),(1821,16711819465),(1827,138555109589116),(1828,127005875388591),(1832,86869069873182),(1835,8633760842366491402264),(1836,1288077326948753422),(1841,15436529779),(1842,8633913996085943459883),(1844,16644980918),(1847,711654509138894875),(1850,837756402310529047),(1851,109412398870107956040917039),(1853,100063209406518),(1854,3579082731498989117471),(1855,309514329630133965006056054801),(1860,100616455266439),(1861,127005875183751),(1862,837770148085809267),(1864,41874373622328765723465496250787741743),(1867,74962256293718159898493070),(1869,5276061572045281288234),(1871,1040445877024596103),(1872,15436824666),(1874,12987070839973862924305),(1875,932341891634380939),(1876,1040455772562309263),(1878,136905574064281),(1879,837755298369495067),(1880,8043708243427744768027),(1881,126458870366295),(1883,63145348290970494991996903881989120026),(1895,136905372786904),(1902,36272091640008665855344691),(1903,6863008500583537827867),(1904,32342123274879160088256529),(1905,4612122917624860860447),(1907,136355683876942),(1913,1982694),(1914,9298212975316300472413),(1915,2072806),(1919,1026919682966642856),(1920,1288061931101593614),(1921,708172432675303145588157923375),(1922,9150639005135377129515),(1925,6369300612288459218998474782474287),(1928,8855491099955487432747),(1929,86447494243346119557873678),(1931,1080963428250927248),(1932,7600896314764337471503),(1939,9298140900131283918875),(1943,871585959134056320822714048603),(1944,1116976276310319127),(1947,12885893184),(1949,16644685902),(1950,86446239720610822038478870),(1951,1134990677303369817),(1963,16913318012),(1964,8486186877131357364311),(1965,16644276252),(1967,1089975026156232870),(1968,940910601039015841510602686524),(1973,76169447916702588443394193),(1974,75264672184532410771611800),(1977,136349106462736),(1983,9298212957725321977899),(1985,136355548913776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574811 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ec07381d5134d 0x1b7450d8ea081cf 0x3bcc33a82bb0e92 0x2dc21d8a8f01ce) (w 0xfba045c0230116 0x3bcc4bd848b0cea 0x22c01180b70876 0x22e04589a903aa)) (q (w 0x1f6a073c1d50fc5 0x39c3ee8d4b1cfa 0x22e03580b70116 0x176442e857d1a91) (w 0x2b6455b8ae70cea 0x214c2a887630ece 0x1ac011843b1b0a 0x39c0ea885a81cf))) (q (q (w 0x2a3c02a808b10b6 0x36dc011843b016e 0x99407b884280ab 0xc041388d05132a) (w 0x104011843b040a 0x2453c81d700d6 0x2efa045c0e100aa 0x2b444c78df30912)) (q (w 0x2bac091866b0b22 0x38ac143867f034a 0x19f40f283f10336 0x8dc21382411c32) (w 0x1ac3288cd10116 0x104011843b008a 0x1540048a790c42 0xe5c0cd408b81c2)))) (q (q (q (w 0x8dc0f381e506a2 0x384004806b154e 0x8aa05bc04502a2 0x29e404580b70602) (w 0x1ac07080550012 0x554138825080ab 0x384020806b040a 0x794158819a8117)) (q (w 0x15407080090116 0x7941838a8c8117 0x2743288cd114f2 0x3841588399008a) (w 0x8bc1c340b780aa 0x65405b840504fa 0x1ac158809d0732 0x2de0458055008a))) (q (q (w 0x6546f384291061 0xc840c482d101ee 0x39e47780bb0636 0x2e4c0e581c91ed5) (w 0x9c44c780e703ee 0x15404580b7040a 0x114005806b0082 0x38400480e680ab)) (q (w 0x3c5c03c8aa28117 0x24011843b050e 0x263c045898901c2 0x104035820504e2) (w 0xe6433a8f5e80f3 0x22c03c89c51546 0x8141388989131e 0x1ac02080230876))))) (q (q (q (q (w 0x342203cc0e10012 0x1f7c42a89710f66 0x217a045c98911de 0x145c0458ad100fa) (w 0x2d4c35a805f0872 0x16ec2e185f90cf6 0x315c2c8858f0ad2 0x35bc24986090cca)) (q (w 0xa941588d1d145e 0x1e45058aa5050e 0xc6c004832101ee 0x194466880230876) (w 0x5c005804101c2 0x11602a80450026 0xf3418089e31645 0x164422186650cd6))) (q (q (w 0x234381870514ae 0x1f7c6f98aa300ba 0x75c070843b138a 0x9c44c789890046) (w 0x15402281ef040a 0x3c0202ec04100d6 0x62442a8097147a 0x20c447781d70046)) (q (w 0x814138805d032a 0x10402a804503de 0x262c307897080bf 0x2aec54b86750cf6) (w 0x25c78086d514d6 0x8c02f84d110aa 0x20c4477898f1312 0x814138805d032a)))) (q (q (q (w 0x1ac02a804503de 0x1834385405f8082 0x2cfc34481310a62 0x2a5c5798c0b1cee) (w 0x1e61b08a6b1662 0x9dc268809710a9 0x88c03c86ff04de 0x20c402f8489130e)) (q (w 0xc2c477805d032a 0x8c0eb80e10ca2 0x814138898f1312 0x10402a804503de) (w 0x19fc4b8405d80d6 0x263c01180970a5a 0x814138867d130e 0x114020806b03de))) (q (q (w 0x30aa02fc05d00aa 0x1f7c6f9881f011a 0x8c21d81890cfe 0x261c4c784891312) (w 0x7bc10282710cfa 0x66c143804100d6 0x17402a804503d6 0x1e4c6f98b4080f3)) (q (w 0x9d441889e5032a 0x1e442a809700be 0x19f40cd8987050e 0x9c44c4898f00ba) (w 0x75c0f581ef040a 0x1040358055008a 0x2aca020c0230876 0x194466882b3096e)))))) (q (q (q (q (q (w 0x11607080090082 0x25b41ae405584d2 0x10dc62b8dea80bb 0xc740fe83831d9e) (w 0xfc407080230876 0x17e02082b9057e 0x194415c82bf1add 0x8ea035c04101c2)) (q (w 0x10433a82b31416 0x32da03cc0e3040a 0x18042e48415090e 0x16942ef823106da) (w 0x8c21d8b4507e2 0x159c40b867b01e6 0x1041598a0b0cea 0x1f607080e3040a))) (q (q (w 0xc1c333833f15b1 0x1e42b289851566 0x81402082b31416 0x350a045c0e101c6) (w 0x2de0d980ed05d2 0x5dc0288175063a 0x96413f8dd51252 0x301424787d7196e)) (q (w 0x2cb413386010192 0x1e46b1808b07e2 0x10ec0708ab301e6 0x38c10282b30046) (w 0x2afa073c04100aa 0x39c42a812d1bca 0x180422b80c90fbe 0x2a0c59682671062)))) (q (q (q (w 0x1e46b1808b07e2 0x3cc01188ef130a 0x8141598a0b1566 0x384020805501c6) (w 0x22e2978a5c80f3 0x21443ed882d025a 0x22c41940e792de 0x26bc56d885b0fc6)) (q (w 0x192407388ea8117 0x99c30080c90116 0x3cc0118a83165a 0x8141598a0b1566) (w 0x1e4070805501c6 0x305c416408b8082 0x5bc4e9876312de 0x1e402080f3057a))) (q (q (w 0x38418e80f70106 0x2bf433a8dba81cf 0x18040738503078a 0x48c0d2809d0192) (w 0xc742d2866709ca 0xe1c0688df1060e 0xacc5598a0b01e6 0x38402a80e3040a)) (q (w 0xfc204ec08b0082 0x2740ca83770556 0x2acc011843b1baa 0x22c02080e3040a) (w 0x1b741228d3a813b 0x19ec575854f0eda 0x48c2e3823f0cea 0xc7433380f709ca))))) (q (q (q (q (w 0x2f440688377060e 0x22c04e828115ae 0x2acc079865119a2 0x38c10282b31416) (w 0x1e4070804100aa 0x170457e860080f3 0x199c28183c5092a 0x2f446f883070b4a)) (q (w 0x8c21d8281165a 0x624559865119a2 0x1e40bf8b1f030a 0x15407182050566) (w 0x22e02080e101e6 0x123c1dd87d7016d 0x99c3008c05196e 0xc8406883f100fa))) (q (q (w 0x5dc0ba80a9063a 0x5fc58f808b1baa 0xacc55980790312 0x10ec02a80e3040a) (w 0x38402080f30046 0x1e6316866680ab 0x99c300855b05ae 0x334406882eb07e2)) (q (w 0x11455980550ca2 0x11607080410566 0x4c02281170639 0x63415580b9002e) (w 0x67c011843b0342 0x275a022cdd500aa 0x7f41c1805f038e 0x154070865119a2)))) (q (q (q (w 0x3bca02fc0410566 0x17c0358305181e 0x38415c82bf07e2 0x11464e405f8082) (w 0x17c1cc82590082 0x28b403a8d7480d7 0x23ac757834280eb 0x19241fb88f480fb)) (q (w 0x1b545358d9100fa 0x81421d8d0500ea 0x3cc011838700d6 0x6340cc81a1033e) (w 0xb441a9804100aa 0x38402f83990606 0x334466b804a8047 0x38402080f30ca2))) (q (q (w 0xe1c4b680230097 0x10407983030096 0x17c1cc80550332 0x71c02e402381c2) (w 0x19ac2ad86028097 0x38402f80550082 0x4c2e0823e80bb 0xa0433385790ab6)) (q (w 0x66c1f88045060e 0x10402e85a718ee 0x17c1cc8055031a 0x8c18e831b006e) (w 0x1ac5d9404581c2 0x8c02580450392 0x104079805f0732 0x1c50a402381c2))))))) (q (q (q (q (q (q (w 0x1160be87e28083 0x1f7a025c6490e79 0x1ad4105405580e6 0x201a02ec013002e) (w 0x15442768f3f0a3a 0x299c47f405f8aa6 0x256c43289b71302 0x1fec19b88fc80d7)) (q (w 0x1fb463c87dc80e7 0x212203ac7d10fa6 0x214c423886518f2 0x261c02a88ee80fb) (w 0x2e202ac8551296 0x2602045c00d0026 0x2f846a5409d9b32 0x31542a840b781b6))) (q (q (w 0x1d205bc403016e 0xff203ac7df151e 0xa8c3e340c986b6 0x1f4068c84910be) (w 0x38628e895a80fb 0x38e42f809712a9 0x2b24411836711fd 0x386070894881cf)) (q (w 0xfd2076ce091211 0xd6c5cc40f3855e 0xfb4498855c8217 0x11f411c812b1952) (w 0x272c50e411f8b36 0x8c0784123899a 0xa4c1024047808e 0x244c23089048257)))) (q (q (q (w 0x5a65a6866a82ab 0x3aa0b9c46111f1 0x93435140eb855e 0xe3c101868d1916) (w 0xcdc43141758722 0x2c941a241898fe2 0x4046bb41918d1a 0x66e129881a832b)) (q (w 0x208a0d0c00b0131 0x11b4476812f1cde 0x7263228046834b 0x73e41583591209) (w 0x11a0eac22312a5 0x18fc4a041e58b9e 0x7ee76f88ce83cf 0x17ca0fec46504e5))) (q (q (w 0x1394518422b8526 0x34c17a8bde8463 0x57c1c78391048e 0x34e368872902c2) (w 0x57e41d817d0fd5 0x190432583f30fd5 0x115c09282050566 0x4bc29680b7012e)) (q (w 0x1f7c341843b0f8e 0x2de01187cf0a0e 0x8a2119c679007d 0x4dc099824304da) (w 0x35f42db8b41004e 0x29943e08ae71a92 0x2eac3b18767156e 0x1f543f381250b9a))))) (q (q (q (q (w 0x100c3ef852f0876 0xe241bf87d0804f 0x8c3e784030fbe 0x117458a82fe8267) (w 0x191c320859b08ae 0x3cbc2a883810a9e 0x4cc53287630f6a 0x1a0c21d87e10faa)) (q (w 0x192c3e787df0a5e 0x9c70641338046 0x4945d585090ec6 0x1f7c297843b0fce) (w 0x2dc0c28132804f 0x37444b4027804e 0x67c3e387c3025e 0x8c3e78027031a))) (q (q (w 0x1fac32b8b70804f 0xc2c06940b78fa6 0x2902069c7d30fc2 0x1f3c325830d071a) (w 0x1a2c30580b701a6 0x1ca435887b50f62 0x172c3af8a650fce 0x4e44958d7d0f76)) (q (w 0xd9c2928403056e 0x1fb2013c0270fa6 0x8c3e9835b0cda 0x2dc33c87d0816f) (w 0x290421983f2816f 0xd14387865a81a7 0xec0d040dd86b2 0x4be05a82851946)))) (q (q (q (w 0x2caa099c63b122d 0x4de6758a41041a 0x68623f847d0f6d 0x3b633b866d01d9) (w 0xf640f983230b1d 0xf3c33b84168453 0x34dc114803108aa 0x192448783d903e6)) (q (w 0x21cc4838aaf0046 0x50c28842298046 0x12608a8048846f 0x8e614880890041) (w 0x3bca11dc3790479 0x8e211ec67917ce 0x1f8c49788891322 0x34e456e800e8473))) (q (q (w 0x2cc0f6800b047a 0x2f146f681a6847f 0x340088023047e 0x37d211fc0b30016) (w 0xa0c01182cf0196 0x7b419081cb0166 0x90457f81a68483 0x2cc0f68d390046)) (q (w 0x34008823f1bda 0x7b4744823d0016 0x8fe2158ba483db 0x8fa120c041008d) (w 0x19244c9423f8862 0x13541e54243808e 0x30dc0938e3b0cce 0x4412783cf0486)))))) (q (q (q (q (q (w 0xcc0f68111047a 0xb401d81e903e6 0x2cd44d7402d9d12 0x24bc4c8898511ea) (w 0x11c680862b0c92 0xee09d8b608067 0x217c60a825516c1 0x24dc4cc889111f2)) (q (w 0x166c45841279026 0x250c01d8c8c83d3 0x268c44e88651032 0x11a01dcc3f06aa) (w 0x91e11e82438542 0x7a4123803b1429 0xe3c1468289024e 0x8a400f8a070726))) (q (q (w 0x8f4023800b001a 0xee01681ed040a 0xa4c09381e91429 0x2f0a00fc01f0512) (w 0x164447c81278aaa 0x192447a88b103d2 0xccc0b78083003e 0x23bc3cb8e75108e)) (q (w 0x2c00682290ff6 0x7b4102823d008e 0x49a00fc03b005a 0x8a414988b10b22) (w 0x7b4102800b001a 0x19b4003403b8a8e 0xec33b81650b9e 0x8f402384ed0b9e)))) (q (q (q (w 0x2b540df82048077 0xf3c74f80830166 0x1e2093c3d908e2 0x4409383cb169a) (w 0x2622093c35b1362 0x91c4de81271dc6 0x2c00682290916 0x7cc1ec8d370b42)) (q (w 0x22c42ba80470b9e 0x7a44bd823d11f2 0x217c0588098824f 0x34dc0f4800b024e) (w 0x11c2e781f307b2 0x2e544094127847a 0x7920dfc85f1312 0x11520f2c6770cfe))) (q (q (w 0x105c44384970142 0x2c0168503078a 0x79445885a107b2 0x2ddc781424783d2) (w 0x1c7c7bf89d30f82 0xd4c1c88b09024e 0x3d456a866d02c6 0x378418f820505c6)) (q (w 0x56411488af0abe 0x8fc27c81e5047a 0x7a417680230346 0x1984756800d0016) (w 0xffc57880831d3e 0x2d3451c8ba5085e 0xf640f98d37048e 0xc400888b10aea))))) (q (q (q (q (w 0x441238a3915e2 0x7cc69b88b10aea 0x17c4c7412787b2 0x1b74528801f1882) (w 0x17d43ce879b0e52 0x8a445885910526 0x8f4023800b001a 0x79401681ed040a)) (q (w 0x1b1c24581be803f 0xbb4374801f10be 0x11c008800d0016 0x7940168127047a) (w 0x115c3f9401f83d2 0x8fc443401f803e 0x1e423b41598aba 0x34dc093801f02b2))) (q (q (w 0x15d41ec81f30022 0x11c2e781e51162 0x19b4020401f847a 0x3bca020c047003e) (w 0x122020c041003e 0x34005804102ae 0x11c33b85ce8083 0x10611e804100f3)) (q (w 0xc82093c0311619 0x7b400f81270422 0x18b477941578082 0x2b8a0acc4e50cce) (w 0x173c32487e319c2 0x154c3b68729142a 0x81445c81591d66 0x11c0f6802d0792)))) (q (q (q (w 0x115c240823d0452 0x44006800b02ae 0x19920abc041003e 0x45467484f31b9a) (w 0x1db411c885b0162 0x2c5e185530b22 0x26a41358ad50022 0x56600f815713ea)) (q (w 0x7c023802d1eb1 0x1ca467041bf8082 0x154c0ac876d135e 0x27d43f188f5037e) (w 0x56611e801f02ae 0x192456c8679008d 0x2c9c5f1415982b2 0x216c024817d1ae2))) (q (q (w 0x192440788f50076 0x7c0168d01008e 0x8f405081570082 0x3bcc3368032805b) (w 0x7c0ac802d047a 0x7b2016c1570082 0xb40da403b8082 0x7c01d82050082)) (q (w 0x36005800d0452 0x244a00fc22510b9 0xb648587d3142e 0x2f0a01dc00b1665) (w 0x280403840418526 0x27c5c3840d00f6 0x27e322882c80f7 0x2d22050c0a90409)))))))) (q (q (q (q (q (q (q (w 0x294c20440a98396 0x3ec19c4157940e 0x28a4352870d0c76 0x35c17881c10d82) (w 0x172c5208b2881f7 0x305446f86890212 0x1a8c1f186c305f6 0x234c1ad869b0d3e)) (q (w 0xa7414388c710d6 0x40c0234159852e 0x1c7c3da810382b2 0x2da41a180870e1e) (w 0xd6c19d822701f6 0xa74463886b11a6 0x21c0814159852e 0x1c7c3da816d010a))) (q (q (w 0xd1438a870f0db6 0x40e1ad833b02b2 0x1b0c16e86450211 0x1a9434f83330e12) (w 0x21c06b82f101f6 0x274c387816d0686 0x323c38f8227043e 0x234c1ad81030722)) (q (w 0x235207dc8c710d6 0x172c2ff82a9055e 0x166c17782f70d12 0x19145108b2905ba) (w 0x194c3854103808e 0x182c26082a30be2 0x236c2e68b3f0d12 0x35c35287090206)))) (q (q (q (w 0x5b41a18085010e 0x274c3878a9715ce 0xcec38f87210e4a 0x21ac1ad83b9040a) (w 0x3ec46d4085918e 0x214620838f0546 0xdc4698408586b6 0x18147318e690b36)) (q (w 0x47409f81f8810f 0x23243288d630672 0x16bc341870d0432 0x144433b88ce81af) (w 0x237c32b86890b62 0xfc16e80df01ae 0x1b0446d8707010e 0xa1c14e82a30d46))) (q (q (w 0x31041c7821f05e2 0x2a5c38f83450686 0x1b544e98a6b1576 0x234c435808502d6) (w 0xee410286830b5e 0x2c040b5408586b6 0x2161ad8085184a 0x348a043c677007d)) (q (w 0x35e47e89b51642 0xfa06fc675007d 0xc2c1ea40fb8cda 0x106c2b98cea8207) (w 0x4760fa858a8213 0x28d20acc35b1849 0x5644ee83150622 0xa8c3f641b586b6))))) (q (q (q (q (w 0x6fe61f8393137a 0xe6c3c88b3510e5 0x7a6538876b0e3a 0x5f40928c890fbd) (w 0x1f7401387c483db 0x7ce7ac8984804f 0x34220fac4ed1711 0x2b144e741f98e82)) (q (w 0x8960878cc08423 0x98a113c59b04b9 0x8e62cd83f30e6a 0x8fe01182e5120d) (w 0xb9a123c023155d 0x19b448c41f983f2 0x48433b8908849b 0x91c483866d1232))) (q (q (w 0x48601188a5016a 0x3ca127c0231a59 0x3ce7248a0b05c6 0x8c12388a5121a) (w 0x16d457c8bfa84a3 0x157c53d8591049a 0x86443981f1006a 0x22940f7827f00ce)) (q (w 0x244c123823f1222 0x396448340358046 0x34240fc879d0dba 0x1f4c48988490b22) (w 0x1e4c5a0824c83e3 0x29ec1e682e7156e 0x8fc488828703e2 0x22940f78247049e)))) (q (q (q (w 0x2414128891308ca 0xd401187d30242 0x7bc123824f0116 0x9444898465114a) (w 0x8c3e98121120a 0x22e509828a806b 0x2b1412b8247059e 0x22940f780350506)) (q (w 0x3cdc48b41218046 0x4841578d2b086e 0xd41418ac504ae 0x8c452824703de) (w 0x4860118f36806b 0x8c6958437059d 0x91c09089170116 0x20c1418ac504ae))) (q (q (w 0x8c45281ef006a 0x34ac1718e48806b 0x8c45282a7055a 0x22945058035048e) (w 0x50c0b840358046 0x4e441240038006 0x18043948bdc8117 0x4e428785cb0ebe)) (q (w 0x4861ad85251256 0x5c61598b470345 0x76a0d1c2d11c91 0x34dc01f41f1856a) (w 0x8fe33d8b1283f3 0x2472123c47d08a1 0x9361d283a716ae 0x422127c18d1089)))))) (q (q (q (q (q (w 0x238a128c02b19ba 0x32244da4255981a 0x50c1ad834284af 0x96e1ad834484b3) (w 0xfa12ec44912a9 0x18bc01f426585c6 0x9a630f803e84cf 0x15a2136c563007d)) (q (w 0x186401f42718c0a 0x9ee30d803e84e7 0xfa13ec61d007d 0x12a401f42818c2a) (w 0xa6e255803e850b 0x12c214ec605095d 0x181434042a18c0a 0xaa6316803e854b))) (q (q (w 0xfa155c2e9007d 0x1fdc01f42af93b2 0xace5f5803e8563 0x34f210ac215007d) (w 0x181477942b58c0a 0xaee30286228573 0x1fa15ec6051dcd 0x1814667407f8c0a)) (q (w 0xb56318803e857f 0xfa16dc6051cd1 0xa3c01f42dd886e 0xb8e3028b44851f) (w 0xfa13cc279007d 0x2dc01f41e183c2 0x3b6076803e816f 0xfa174cddd007d)))) (q (q (q (w 0x181411f40f381e6 0x946128803e847f 0x23e201fcc59007d 0x88c24e42eb941a) (w 0xbb6476897b12f2 0x3ada177c4e50cd1 0xbd609c852506c2 0xa9e15682a70029)) (q (w 0x244448282b71049 0xb742b281e0855b 0xbfe326804685ef 0x41e07b8a93020d) (w 0x20ea180c6730485 0x812181c98d0846 0x8c0f7890905da 0xd3c2f942ed83ae))) (q (q (w 0x61c0c681d8860b 0x97e12f838483b3 0x296201fc4ff007d 0x21c4674307811a) (w 0x2382186c1430613 0xc34042830f81f6 0x6044228199118a 0x23640cb87cf0716)) (q (w 0x8cc1c588c301be 0x8bc753430d8716 0x22e0458908862b 0xc8e41d813912fd) (w 0xca634a829318b5 0xe2a19acdb302b9 0x271c41b43398046 0x5f404f433d91f2))))) (q (q (q (q (w 0x81c1bd8c38867f 0x39c5a189188687 0x299454b82f4869f 0x7340e9877086bb) (w 0xa820e6cadd03a2 0x2bb20e8c2330cfe 0x1760e683c500ba 0x12b426486671541)) (q (w 0x21a0e9c0e91942 0x224a0e9c1d314ea 0x1f4479e83618286 0xd844ee43638fba) (w 0xdae48488e306c3 0x3a408b800d139d 0x444025853486db 0xf2a025c0e906da))) (q (q (w 0xf3c1388b6b050a 0x163c1d48b27024e 0x301a088c1cd0062 0x12b415083c503f2) (w 0x163c0dc80310222 0x12e61180e90096 0x1e9c6c98669139d 0xf046508799158a)) (q (w 0x1bc07484ad0992 0x2c6a034c04b00d2 0x25e4476882f0446 0x29ac55d85111212) (w 0x49e12281a50daa 0xd4c1b188ad06d5 0x8140938163031e 0x104c031806d00d2)))) (q (q (q (w 0x8c24c80f707fe 0x132c26381d30b8e 0x3a402581d1095a 0x874000877280d3) (w 0x1b941de82f903fe 0x1f4445682911b56 0x21bc47188f718e6 0x81402388ed11e2)) (q (w 0xc484406d993e 0x22411183bd0c92 0x3ec4db4003840a 0x814001891119c2) (w 0x49e4e9871f193e 0x88c0a180b70689 0x29ac09387e50fba 0x8c1858f3d0daa))) (q (q (w 0x1b464f8205008e 0x37c0c7815b0046 0x3c2c756805c80db 0x2c31f80bf01f6) (w 0x1b545358c9f040a 0x132403680df048a 0x7440238069095a 0x12c07485c70542)) (q (w 0x1a463980f703a6 0x11c32280870096 0xef2025c0e903a2 0x158448b80df1642) (w 0x1e202ec0470c7e 0x912034c0e903a2 0x11a036c18f0466 0x63c18140b78466))))))) (q (q (q (q (q (q (w 0x199c0ce897f134a 0x1b205fc4c90932 0x8cc05f406d8dba 0x12b405b8ca10c7e) (w 0x1b43af40b78542 0x2862036c2a1016e 0x64c7ad40b78046 0x274c38f8bad06b2)) (q (w 0x49e0c98244817f 0x49c50780bf1349 0x3ab40e88047016e 0x131c65083a9166e) (w 0x81205bc4ad0992 0x2bb4011879900ba 0x13a4539405d8782 0x14344cf83610006))) (q (q (w 0x18fc29d85611422 0x2aec3a884e305e6 0x81479e86d50dae 0x10ec02e80f3008e) (w 0x1341e6830b0932 0x199c0e680230966 0x1d1c03680b70466 0x12b415083c10992)) (q (w 0x74c07b80691942 0x12c0748039022e 0x12c01c83a919aa 0x39c471400381d2) (w 0xc685404b869e 0x46c01c80370222 0x342a02ec00301d2 0x115420b806983f2)))) (q (q (q (w 0xc401c80370016 0xf1415080030236 0xe074805d095a 0x5dc67280df180d) (w 0xa140018471030e 0xe40e683a908ee 0xc07481870232 0x17633d82a08017)) (q (w 0x2e72005c38b0015 0x33c4685406d81d2 0x2e005800300da 0x3a42ae8513098d) (w 0x2de14e808680db 0x3a40368ca1098a 0x2c841918c8e80db 0x3ec31f89a50f5e))) (q (q (w 0x191414240bf8542 0xa8411980be81cf 0x11a05fc18101ce 0x2fa08bc0e903a2) (w 0x2fe26284c90cce 0x2c2a02ec05d01bd 0x3ec02589190136 0x24440c082a11212)) (q (w 0x2fc0e880e71226 0x115c01182050342 0x7341d4847708fa 0xc540f781bc8137) (w 0x199c10840bf8506 0x1314264869d00de 0x9ea073c3a9198a 0x2d441678e9700fe))))) (q (q (q (q (w 0x2b140f7822f0506 0x26c66281d101ce 0x13140bb811700ba 0x1b423f847708fa) (w 0xea40058023022a 0x2e0e6800301d2 0x1b605a80bf1539 0x1e6204dc0b70959)) (q (w 0x26c1e083c501aa 0x33140b381d100da 0x2c07483a9016a 0x1b1205bc003022a) (w 0x1c9c5738a5100be 0xcf44bd40bf8e4a 0xe4434a8ccd0d8e 0x238c4ba891881ab))) (q (q (w 0x39e48589111226 0x164431f86631e15 0x2fe38f80bf0e1e 0x2fc06a80e71049) (w 0x126414280fb0096 0x74422b8205022e 0x11ec26484c501d2 0x8c005817d0752)) (q (w 0x73405b8003021e 0x3a402e81170c8a 0x174576809a80bb 0x1cf202ec00b01d2) (w 0x1042c886490b16 0x8a4442876b09da 0x3a461187bd171a 0x45c00181150016)))) (q (q (q (w 0x138a05fc0b7040a 0x1ff206ac553152a 0x3cfc3ff880b166a 0x1b1c276889f0f2e) (w 0x1edc64a802c81cf 0x153c575817d02c6 0x1d543a787290ec6 0x132c07d80e709c6)) (q (w 0xa8425684c700c6 0x86c5c38451079a 0x2c24c80f708a6 0x81408b810f0046) (w 0x22cc07481d10156 0xb605b800300ba 0x263c2db877f1881 0xa841ff80fb159e))) (q (q (w 0xa4c055821b08a2 0x88c4c480231216 0x81407481d111de 0x22cc0168987016e) (w 0xb6005800300ba 0xbc066817d0101 0x74052845308a2 0x1dac16380bf08de)) (q (w 0xb444281c50386 0x3a41d480b700ba 0x45408780230016 0xea45cd402d8006) (w 0xbe00181151846 0x365c2768bc7080d 0x22e42a984c50992 0x1760e683a908ae)))))) (q (q (q (q (q (w 0x365c3cb854918bd 0x138c02f8f3f0596 0x12b41e680fb0782 0x17410d84530542) (w 0x1c7c393874f14a2 0x1760e880ab0932 0x131c03184cb1a99 0x86c5c38451095a)) (q (w 0x31043d740818156 0x73407d820b00e6 0x22e423984c50c8a 0xe4c1c883530102) (w 0xea405d829100ba 0x1760e681d10046 0x19242b08bc70fc5 0x120445c84c50992))) (q (q (w 0x352a040c1cd0752 0x1d8c2a78aeb02fa 0x2f1c52784e30e9e 0x3ec1e084c90596) (w 0x2dec15084ad079a 0x3dc040821b08a6 0x43c00580e90932 0xbc055802d022e)) (q (w 0xa840f040818006 0x29ec2088565139e 0x2f1c6cb40a588aa 0x2941e6874701aa) (w 0x13243cc84570bf6 0x57404d83c1098a 0x59c2ce805100da 0x126407b805d040a)))) (q (q (q (w 0x45c08a810f0016 0xbc0e880ab005a 0x73404080e90006 0x3ec70481f480bb) (w 0xffc20882a11212 0x352040c0230932 0x115422b809b879a 0x1ff4276808108a2)) (q (w 0x3dc01780ab00ba 0x43c01180e90932 0x1b2017c1170006 0xe4c102828702ce) (w 0xcdc3aa872915ea 0x2f1c527898d09c6 0x22e43ef84c50992 0x3dc228869d0902))) (q (q (w 0xb408b84990752 0x8c485843b14fe 0x22140e8810f1012 0xc0058115005e) (w 0x284202ec1cd01d2 0xf0426482cb178e 0x111c2088b7b095a 0x3a40178885005a)) (q (w 0x1740058003022a 0x2f1c759405d879a 0x22e426284c91422 0xbc53f805d08a6) (w 0x10ec08a8117005a 0x2c00180e90752 0xe4034402d839a 0xb407481190542))))) (q (q (q (q (w 0xbe2098c23081e 0x3a9202ec65911bd 0x32aa034cb410ed2 0xdc0168d0b0222) (w 0xbc01c80030162 0xb4074811919ca 0xde326886c805f 0x2dec01686671445)) (q (w 0x1b607484ad0992 0x4340368411006d 0xc01780f101d2 0xe2c043402f805a) (w 0x115c1664037805a 0x14742e680ab08a2 0x234446d88e110da 0x19341b48bc701f6))) (q (q (w 0x1d1c06f8a211a22 0xa8425683c10992 0xc074803901e2 0x2dec017802d0016) (w 0x5dc22a400b806e 0xe001802f0016 0x9a2005c46f00d1 0xf2a016c0df0aca)) (q (w 0x73416b402f839a 0x660e68018806f 0x3a00ac1cd0029 0x73445d400f839a) (w 0x1a60e68c368073 0x1ee2036c1cd1951 0x73445c4081839a 0x2c60e68d40814b)))) (q (q (q (w 0x14ca05bc1cd0815 0x7340ae40bb839a 0x3360e68efe817f 0xfe206ac1cd08f5) (w 0x73420d40e7839a 0x4360e686b481d3 0x48a088c1cd0329 0x7340b44117839a)) (q (w 0x46e0e6811e8233 0x3ca084c1cd0211 0x73412840f3839a 0x48e0e682a6823f) (w 0x69a093c1cd0669 0xe7c11b415b8902 0xe7c02d415d8742 0x3ec4a1405b8742))) (q (q (w 0x5de0c587d482d3 0x209a0c3c0df1265 0x247a0cac1390302 0x11940bb41a18c9a) (w 0x247a0bbc745087e 0x57447241a78c92 0x1d740c082331096 0x14943c38927104e)) (q (w 0xe7c3c285b90a3a 0x248c4a183a10746 0x88c06f8933010e 0x239406f8933114e) (w 0x68446380f30466 0x69c49741bd81f6 0x2ff20dec1bd034f 0x13b45ac41c38462))))))))) (q (q (q (q (q (q (q (q (w 0xe7c1ce892708c2 0x7163ff81bd126e 0xba404182091095 0xe7c0e6c39b194e) (w 0x239404389230742 0x684463800d0466 0x2b14117801483a3 0x2ef40f081d1015a)) (q (w 0x68446381ef010e 0x138c09382ee83a3 0x1d4407b826504e6 0x16e43c18cc11c92) (w 0x2b45628219045e 0xe841d1839f073a 0x6844638649125e 0x37c49981d1039a))) (q (q (w 0x248c1d0839f03de 0x3411988e5010e 0x192449781a1118e 0x17340b44127923e) (w 0x1e4c13780050be2 0x16e43c487c11516 0xebc1d1839f0446 0x8cc47283b1075a)) (q (w 0x231c01189010526 0x61c0de89370342 0x24fc3248127114e 0x49e48d891f0c7e) (w 0x2b144a1821904b5 0x50c011890101f6 0x1a4c453875f0d62 0x248c0ae875b0e8a)))) (q (q (q (w 0x49c11988e5010e 0x684463839f073a 0x5ec0e24187834e 0x2aec2118827123e) (w 0xe7449389c90e86 0x8cc47283a1073e 0x24dc09380871246 0x6860c3884b037a)) (q (w 0x239404381951245 0x6840c3884b0466 0x14440bb875a834f 0x61c42581a1034e) (w 0x248c1d0839f073a 0x6f449b8127010e 0xe840ca851082ef 0x1d0c55d815d1096))) (q (q (w 0x49c0bb8083088a 0x21c491839f073a 0x5a20aec23311ca 0x2aec0ae892700b6) (w 0x5dc04184450e86 0xe740438923024e 0x191448f405b873e 0xd64357405b80b6)) (q (w 0x2440a0816c824f 0x50607d89188123 0x11a0aec51d19b5 0x5b648781698c92) (w 0x16bc11182ad0281 0x2db412241778876 0x5aa0c3c33b0ad6 0x27dc03e419596da))))) (q (q (q (q (w 0x6860a1819480fb 0x25920d3c0fb1379 0x18fc02341bd83e6 0x7363a48c4e838b) (w 0x21a0e8cb751d19 0x80c25e41d3884a 0x1ca43588391071e 0x236c326896883e7)) (q (w 0x7e60f782e883eb 0x82628e8a55187d 0x25a4105c6450565 0x322108c969165e) (w 0x26f411988f90916 0x69a064c8db01f6 0x392468041a786b6 0x122c0d383b9040a))) (q (q (w 0x84442f81d311f2 0x65c3f381991226 0x244c06482330556 0x74c0c981991026) (w 0x812064c21110be 0x109406441a79c92 0x86e21280fa8193 0x67c10d82531379)) (q (w 0x32441b897b12d2 0x7d210dc1d30422 0x3ec6c441f58046 0x244c71088db07fa) (w 0xcbc5148126843b 0x275410f8a6b0666 0x282407f8b6f0daa 0x8cc47c82eb12d2)))) (q (q (q (w 0x37c4d8821d0616 0x86c40981f51226 0x388441b8999019e 0x74c108885f0192) (w 0x16c35240c9884a 0x74e02d86a6824f 0x1cca0fac05b153d 0x16c1db421b80b6)) (q (w 0x87e02d869a843b 0x30a2114c05b0f41 0x16c648423180b6 0x91602d8d82846f) (w 0xc5a128c05b1669 0x16c09d425b80b6 0x8602d80208277 0x26c202dc05b07c1))) (q (q (w 0x2b43b5426f81be 0xa0e19d804684f7 0x692142c32b008d 0x1c14141a582ca) (w 0x23fc6a888f6800f 0x2442141c8e311f2 0xa7642e87e50772 0xa86011807f059d)) (q (w 0x21a153c2b9010d 0x7bc28042ad9cc6 0x5440a3804a858f 0xb3632180de828f) (w 0x23a44238ba10ff5 0x356c537801e85af 0xba65a78910803f 0x2932177c21f0d45)))))) (q (q (q (q (q (w 0x5a439e42f38c8a 0xbe41f48042862f 0x1d8c1c883930812 0xb0419840438e3e) (w 0xcae6fb82e28583 0xcc6484814311c5 0x812199c46514b1 0x5dc4884335994e)) (q (w 0x28e0518204866f 0x81219dc2a90059 0x84c2c640a7814e 0xd5c1c84213841a) (w 0x5947718000867b 0x303c7b68ece869f 0x3ae075820486c3 0x25c2093c1270ddd))) (q (q (w 0xafc2d6436393c2 0xd8c647898e857f 0x7c62cd81f086d3 0xdae4bc8ef51cf9) (w 0x9de0d681ab04ed 0x1aca007c00f1341 0x7ca1b6c4db09c2 0x334c55643718512)) (q (w 0x2aac46f8e4706b6 0x23bc6a388f686ef 0xdee07b8cc086f3 0x1b5453581a304b1) (w 0x8140d1c37b13ba 0xdf60ce8f3084b3 0x6be2268481035d 0xdfe4ad80e10ca9)))) (q (q (q (w 0x9ac01a81a30f5d 0x6841be8a108703 0x15843d7835b1dc6 0x280c50c82231dc2) (w 0x26940238381040a 0x288c15a8b5d01be 0x10c2fa41a18a76 0x16c327404388c2)) (q (w 0xd5c1aa804318fa 0x146c573871f175a 0x30644fd86d913a6 0x50c185857b13ba) (w 0x3ec4ad437d88c2 0xe0e677804a8703 0x1021c2c03d140d 0x17c21c3c46b0b2a))) (q (q (w 0x9ea1c4c56d0ade 0x37c48840b38166 0x1164295855084f7 0x10e3c98042871b) (w 0x10a15fc2bf0409 0x812021c71f067a 0x1bc65340c38186 0x49c0f1433d958a)) (q (w 0x7bc0e88cd4824f 0xad404381a083a3 0x416082816e8343 0x6ae0d5849d1121) (w 0x24b21cbc1971069 0xec10243998a3e 0x6860d089ce8077 0xe6e2b8856f0d11))))) (q (q (q (q (w 0x256c3f68f2716fd 0x313408f439d931e 0x99e1338664823f 0x30746078281040d) (w 0x81e0d080fb01be 0x166c5e3828104c5 0x98e0d081c9040e 0x23b447481dd11ed)) (q (w 0x1ca41438c410fa2 0x154c017876d01a6 0x98c2728c63073a 0x81c22b849500aa) (w 0x37c0e3816501f6 0x42202ac1a10392 0x166c01582c104ce 0x77602a81a10392))) (q (q (w 0x2bac0258a5b0491 0x3ec065828e840f 0x72406f805503ba 0x18cc01740558342) (w 0x2a2c13b802083bb 0x68c6768bac8043 0x25c44c7898906b6 0x98e47789291296)) (q (w 0x27ea133c29f0725 0x3b8c023427786f6 0x5ce0b988e8851f 0x68c1028a6704dd) (w 0xc2c2bd8955137a 0x94406f895284df 0x25344ad81a3040a 0x349c0b9826f08c2)))) (q (q (q (w 0x2b4463f8204853f 0x23dc63e8d5904da 0x34a46458365045a 0x1f0454b8bad0122) (w 0x6c43948a8b0dba 0x1bcc3b687630eca 0x1b8c32785510df6 0x23a447c851d0002)) (q (w 0x239c478886f11fe 0x15ec0d0865102ca 0x4ac63c41b18616 0x9dc624412b8346) (w 0xdf402384db06da 0x256c4d1889d128a 0x6c413781430256 0x15a095c1a10ca2))) (q (q (w 0x8741ef83e917f6 0x4ec0b540578e56 0x13a426d809503ea 0x149c02b86e3039a) (w 0x29442a98551071a 0x1ca44e98ab715ce 0x2eb438f87250e4e 0x25244c0897b06b6)) (q (w 0x23b4492888112e6 0xc2c131829f0256 0x72407d857b0ca2 0x2e0a02bc1a100aa) (w 0x277421e83110eae 0x11844de81591436 0x298461f412b8286 0x277406f83111ec2))))))) (q (q (q (q (q (q (w 0x256c1ad814302b2 0x349c0b9812b01c2 0xc9c13340e19b7a 0x7040dd81748257) (w 0x322c11b821f0ef6 0x254082413b827a 0x4ec06f8378812b 0x2a5c048812b012a)) (q (w 0x1ca436e8a6515ce 0x1db43b187670eca 0x23e4461851d0aa2 0x23c443788ff11d2) (w 0x1eec73d40918af6 0x232c46d835b0a3a 0x13a04ac14311c2 0x25454882090622))) (q (q (w 0x3ec07086510122 0x68402a81c91a22 0x6d4468404f80ae 0x23bc4b88363131e) (w 0x72407d8057009e 0x3ec0b28240809f 0x2612027c04f0572 0x1e4027405582d2)) (q (w 0x13e043804e80af 0x2344048cee3061d 0x3f403c88cf033e 0x230c0e48165008e) (w 0x24446140958046 0x24601188cf008e 0x208446c82f5061d 0x244468819901be)))) (q (q (q (w 0x1b545358abb152e 0x72403c88cf13ba 0xbfc04a80231186 0x75c2c8853c8123) (w 0x25613a8d0905ce 0x1f44005c2950015 0x35f44d340e191da 0x25e2082c97713e6)) (q (w 0x4ae4db88350f62 0x4442ae85a50585 0x812080c47d0202 0x9fc10240af815e) (w 0x4ee13582c48223 0x81209ec1ef0409 0x2d410240ad815a 0x5661178204816b))) (q (q (w 0x8120b2c26b03ed 0x2d5410241698bf2 0x5ce6af820482d7 0x8120bacd330409) (w 0x19c10241999b1e 0x67e39c820480cf 0x8120d1caa90409 0x9ac63b41b19bda)) (q (w 0x6ee1708204836b 0x8120e6ccf30409 0x9ac5c941ef8b3a 0x7de1358c0283eb) (w 0x81210ecd8b0409 0x2fc102421f87b6 0x1460288204817f 0x812073c0e70409))))) (q (q (q (q (w 0x9ac09b416782ce 0x35e13580d6826f 0x8ea097c12f0409 0x9ac08e422d84d6) (w 0x3ce0798204823b 0x8120b8c1710409 0x48c1024107820e 0x8be18a82048247)) (q (w 0x81211bccbd0409 0x7e4102423b96e6 0x98e150820483f3 0x812133c2c70409) (w 0x7c41024225844a 0x6be13581ae83e3 0x812059c0b30409 0xcf4102407f80fe))) (q (q (w 0x7460e8820484d7 0x7762d081dd0ccd 0x37a007c573001d 0x8c46c82058392) (w 0x13b4078426d8206 0x1d94358835c81e3 0x3c460b876d0ec6 0x90c4708079119e)) (q (w 0x5fc41088d11186 0x24442281850ff2 0x3c613680230206 0x5fe09c85250f75) (w 0x2440788103049d 0x8641ee40918046 0x6160be804a81e3 0x70a127c18b1679)))) (q (q (q (w 0x1c543878a510f6a 0x23e40ab88e88387 0x1a40ee866a84db 0x24403e885480d3) (w 0x77628e8c5e80fb 0xc120d5c1ad0355 0x11020d6c5cd06ca 0x7f404684650b62)) (q (w 0x21c06d41fd8832 0x65c41b40db9c4a 0x7f43f6426f967a 0xf5c0174275936e) (w 0x1784034813e84ef 0x1a62cd8137023a 0x33aa08ecc7b0649 0x27b209bc1b90366))) (q (q (w 0x218a09fc0910342 0x6ce04881a11b5e 0x6cc511816717d1 0xafc16d4167939e) (w 0x59e4e7816704e2 0x6ce04881a11541 0x3ec0438377119d 0x2440b388c30373)) (q (w 0x154c477427f8206 0x1c9c3878a510682 0xb441a983910e3e 0x2bb407a81a702c6) (w 0x32c0d48c850152 0x28041438d9708ae 0x1c5c087821900c2 0x302419a823704d6)))))) (q (q (q (q (q (w 0x4f401a81f917d2 0x37c0d980b504fe 0x59e04889cf02ce 0x12f213fc1e50549) (w 0x8bc07342958432 0x3ec0438240845f 0xcb400e429f8572 0x2cc4418a71110a)) (q (w 0x7605680a70106 0x1a3414c81f30f7d 0xd6c2e6851d0216 0x3ec73d821911c2) (w 0x21c06f88cf025e 0x230c46988db11a2 0xae40818091118a 0x15045d140b3853e))) (q (q (w 0xc6401681a90552 0x48c16c8003021e 0x18c20681a304be 0x4c032822f00de) (w 0x15940f0869d0376 0x3407d81e501be 0xae414f80b50166 0x98a016c1670122)) (q (w 0x1c5c0ac8a010196 0x18e09e8c09066a 0x2384023834f0611 0x72446880910486) (w 0x8640f940b38206 0x1efc1438299078e 0x173428e8b3f0216 0x21c47088cf06b6)))) (q (q (q (w 0x2364059884501f6 0x234c46d88d101be 0x40c04888c51186 0x447640b38392) (w 0x872000c09111fe 0x69c132808104fa 0x37c604833502b2 0x72401680b3027a)) (q (w 0xaac0d3408182ce 0x29c03e801d0247 0x11c00680010102 0x59c0e480fb010e) (w 0x58a00ec02d0166 0x32140d480f504be 0x1840658aed0152 0x1c5c19a826b1402))) (q (q (w 0x8940fc823705b2 0x3ec06f801d016a 0xb40e480b3027a 0xb3446b401d8122) (w 0x1f3c1ff8198805b 0x2141568c1f1256 0x4b407d88e10b9a 0x2364731830d1042)) (q (w 0x24446288c311b6 0x186081801d09e2 0x149415185cd0215 0x3ec46787cf11c2) (w 0x18442280870316 0xc3446c88211cc6 0x24446288c311b6 0x186278801d0206))))) (q (q (q (q (w 0x273a03ecdb50131 0x1bc20681cd0232 0x5ac0f2869d0376 0x18401d829f016a) (w 0x37a030c4f1003a 0x2ec2ae406f8716 0x233c0cc847f016e 0x238404282530f9e)) (q (w 0xfb402381c901f6 0x18442281a1025a 0x7418688211192 0x23644618091118a) (w 0x42a040c10300de 0x4e4292819101e2 0x21c47088cf0b9a 0x236404081c901f6))) (q (q (w 0xc34410835900de 0x24446288c311b6 0xf42040c01d0206 0xafa042c16f1436) (w 0x29c38b409984e2 0xd6c1ca828701a2 0x26407d886514de 0x684431884710be)) (q (w 0x20401a813d0122 0x74204cc20500c2 0x4f45668063015a 0x18404082050076) (w 0x13fc5dc80be80c7 0xcd42e38159007e 0xfe09e8be91812 0x2912059c12314e1)))) (q (q (q (w 0x1f7415582a3020e 0x9641ad897b1106 0x67a059c0350166 0x29c05680b30246) (w 0x3ec000803f0106 0x2640238063010e 0x81401d8061003a 0x9f40d340638102)) (q (w 0x98c167828b0133 0x1c5c13581590332 0x18c05a82d9066a 0x244040813d040a) (w 0xc2200ec061003a 0x18e470806183ba 0x230c462801d0486 0x21140d081c91a16))) (q (q (w 0x5c2040c0910206 0x3ec08f83b509fe 0x234423e830d0e6a 0x68454381f10102) (w 0x742f68091108a 0x342c2bd806f0206 0x2441bb40818392 0x482053c1031186)) (q (w 0xc34123882107fe 0x77405340ad88fa 0x233c47080ad11a2 0x20405a808701f6) (w 0x23144618d0b0392 0x20600e81030122 0x7bc00a8c7b045d 0xa6c19d40a7803a)))))))) (q (q (q (q (q (q (w 0x4740758018815b 0x6c15580ad014a 0x6606f808705ee 0x29c00c800710e1) (w 0x3406f808705ee 0x7415c80fb027e 0xb5401740078102 0x68c20682150006)) (q (w 0x1f405380650d3a 0x37c01d856503ca 0x1c0b580b5003a 0x162001c0810572) (w 0x33ac084827118f6 0x7415a826700fe 0x3cc0408003027a 0xe00e80810006))) (q (q (w 0x6e2003c09105d1 0x40c04888c30392 0x7660a803c8033 0x5ec7858a690605) (w 0x6cc00184d71b2e 0xdc43b6402f8c7e 0xd6c0178a311862 0x3ec04387af0a76)) (q (w 0x18fc4cf89171e0a 0xad40238a11134a 0xc0818091040a 0x1f040778450805f) (w 0x207438f808308ae 0xd6c2e68c411612 0xad414980fb0f5e 0x323a01dc9b51376)))) (q (q (q (w 0x387c1918191160e 0x21c3d7818106b6 0xec23e82b501f6 0x23f448b84bf1e0a) (w 0xc048802f038a 0x90c470402f8366 0x81401dc8d904a2 0x24446988c3118a)) (q (w 0x166001810311b6 0x4b458c82051cc9 0x2344186882106b2 0x231446d829300b2) (w 0xc08188451186 0x70c1a240598122 0xd6c46781fb0a3a 0x31b407d88e1010e))) (q (q (w 0xbc4618091118a 0x40c03780031cca 0xe2c07d806280cb 0x230c04888c500ca) (w 0xb2031c02f0206 0x234401788c90236 0xbba016c10300c6 0x24c04780f9065e)) (q (w 0x65406e8289051a 0xb47328b1916ce 0xee43e7819d0ff2 0xc344108359025a) (w 0x211402c806311a2 0x2314461886b11a6 0xb600181030122 0x5b202cc0890289))))) (q (q (q (q (w 0x29941a540638122 0x1c7c0ef846b08ce 0xd6c63c804d0286 0x1e4477a89791882) (w 0x2192032c987136e 0x215442e825101f6 0x211c42b884910be 0x1f6048868480df)) (q (w 0x2424023834f0281 0x244485807d010e 0x1fe17c81ac80fb 0x21c1218001008d) (w 0x7a444240018392 0x3c9c4b982508103 0x3fc04d40a78286 0x3cfc40c845508ae))) (q (q (w 0x58c0c78d8d170e 0x11c24c84ad0996 0x1ec13b409b80ee 0x1ee00b80d508a6) (w 0x16e40c78c5d00bd 0x115422983ff08ae 0x17c2c3831a80bf 0x11c01682690abe)) (q (w 0x17e017807b0552 0x1c3c53e871f0709 0x17c16883470e26 0x39f43f685170136) (w 0xd4c025835506ae 0x260402380830112 0xdbc58c889d1346 0x88c1b480a7191e)))) (q (q (q (w 0x40c04880650102 0x15ec017800d0876 0x90c04380030526 0xa7c03e81c90002) (w 0x261a02fc02d040a 0xe1c10d406586d6 0x70428d851900b6 0xd541ab8e7d03a6)) (q (w 0x2604049808f04b6 0xdbc58c889d1346 0x88c1b480a7191e 0x17c067804700ca) (w 0xa4c0008243010e 0x72403e8003040a 0x794147897a80b7 0x262407d89bd11f2))) (q (q (w 0x219202dc1c900b6 0x215442e82511af2 0x211c42b884910be 0xc102809100b6) (w 0xc1cb8f0280b7 0x16202fc05b040a 0x2464484834904a6 0xc08180911222)) (q (w 0x11c2bd820501f6 0x16c0e4829f010e 0x3b841c140598002 0x26047bf89b71632) (w 0x1f600180911e4e 0x2444bc825300bd 0x7240438047040a 0xf9c260822880bf)))))) (q (q (q (w 0x16dc344841d05e2 0x302c31382450652 0x17c11185cd1aa2 0x1f0454b8ae70356) (w 0x1c944e989e50e1e 0xd6c620871f0e42 0x3ec328810300fa 0x21c2bd802f040a)) (q (w 0x402d81c9053e 0x17e00180590526 0x26f4647825304dd 0x17c788848b12f6) (w 0x11c043800100b2 0x81404881c901f6 0x29d4000c05b0006 0x78c6a9899680b3))) (q (q (w 0x8041f380250afe 0xca440e8b090dfa 0x3ec4328a6f06b6 0x2174149822300b2) (w 0x4423884910be 0xbc32881030122 0x8a2000c003040a 0x1a2431382fb07ce)) (q (w 0x107448586c51a8a 0x6443c0851d0a42 0x1c7c3898ae70b9a 0x88c1a2870f0f6a) (w 0xb3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131955288391838),(1,13893058606),(2,297137347494770285183347638311),(3,1053944571681431595),(4,136901748514982),(5,37783101309056312618115089),(6,136903090692231),(7,8523323602544641769638),(10,98967590600843),(12,136354475753654),(14,239480015241173883784077242207703975626181673297920025),(15,326709956585003488761982289980815722135566),(16,130869909614858717284786190),(17,1581239),(19,539789010548616072404778049552),(20,15975704609030874193934),(21,1121528813870252205),(22,113811937214622),(23,16644694202),(25,623994323983120713867791441967),(26,127005874454574),(27,1085491219483205826),(28,623997044324487271618218393794),(29,38883691855539398637203443683258974255),(30,411078048925822023393198867443441444667426),(31,41376968024649068125222249325210255406),(32,34155991763778153507987503),(33,68457675951880885720917222854052151330),(34,1035915336006549520),(35,1523798),(36,932345738851205255),(37,1135012671697158205),(39,67707446821770992806273055),(40,1085462628623540270),(41,11806479219254303776797),(42,126458871103584),(43,8265069192110716493855),(44,1544935115890970581360122697566814686513075409974085410842),(46,614073269779742135784455979055),(48,41377110001503295483540800785214824502),(49,15436562496),(50,623992510225402302376480038943),(51,96768164454446),(52,626472924403044529064843329583),(53,343043510197258061073494111458076421177391),(54,75264524660127665011499202),(55,4868357728521716745615931110449182),(57,9150422813657874776121),(58,41875550200192758055314381945004490768),(60,1794234),(61,8523350638984000815243),(63,500916415729224516758209594190558925291554),(64,41875550224953371713035383351072481327),(66,86446239567457099431796750),(67,1794162),(69,8043645193032022056987),(72,1581242),(74,61151262878699353175269125449089949710),(76,1040456320774193198),(78,9298212975317508284491),(79,10469924892),(80,87420772114478),(81,1085460979356147758),(82,1085484072456282306),(84,1080969475833340048),(87,87420772081710),(88,8892375602350840627376),(96,3579082724901046591502),(97,1040455772025577518),(98,9187564043226247192749),(100,131956496031856),(102,98967926169768),(105,1121528813870227632),(107,41210814413729612334257904226591432730),(108,15975704552955713937422),(109,343041847445118185660863488057382273515550),(111,1925234),(112,4422025850816620014993429206876207),(113,8855364983772758269967),(115,70729023460508926341382190),(116,98967590600871),(117,1121528812326428718),(118,864753807128240192),(121,1085494516071153710),(125,2072690),(126,100066162573335),(128,5111783787106199810171134986019010),(129,55),(130,7018293148323141635529339782684731),(132,9187564043223227007144),(133,4612172457769041354800),(134,616559731316978837805251838086),(136,96768433111086),(139,8892375600152152965314),(141,75264524660127115255603394),(143,9187564043225643221106),(144,596749967690269139898234003485),(146,1080987069696835665),(147,252556089988697558548417167366),(149,777502515631912631258514415666),(153,136352327688256),(155,75264524642092370478841990),(157,7084346956007787855919),(158,127005875298350),(163,9298023791699646570557),(170,8855365002463449587776),(171,34155733468823776118898735),(173,72846045714492564115275928),(174,37782510941178463129034769),(175,1116980126815584272),(178,1035920284480225327),(180,1058437182568620078),(182,126456723619904),(185,8892141388778313203742),(186,72844938747696012753780782),(187,3894608915651711632163347192307759),(191,309519165923762284773637578781),(194,9298023806543322030141),(195,539789615453954977121853235222),(196,9150296712868308394014),(200,37782916774041237999403034),(205,58034269215259760058359838),(208,136352328269855),(210,981886983817388059),(211,127005875388462),(213,1360219033223684131),(215,1085481322737287215),(216,7158160946752088260654),(217,16644522142),(218,9187564044321865908271),(219,32342123342444148541308942),(222,1035951069798907993),(223,96723363809126563359187000),(225,779977484994183502027458879547),(227,136905372786883),(228,1523827),(231,7600923335263932358715),(234,8634004010904221769771),(236,1117016414861123641),(237,1085495067438088337),(238,616566985867709923647195455547),(239,37783211944481458322112560),(242,219),(243,16644595799),(246,326708294806552993308968402850947722125371),(247,1085468126852767790),(249,8782565638935674197615565276020778),(250,1035925232282550319),(251,623997044324487282064853745711),(252,8523220008206661992494),(254,7464753769368126177029977337618449),(258,1925306),(259,188591534561771719399357041503238314765090046245085231),(260,37782510941179012280967224),(261,100615985455191),(263,109962371203209),(264,131952066846832),(265,127006882013353),(266,132505044328562),(267,557138303620693416452764680206),(271,75264155680195898076635182),(272,13825368142),(275,76171514199766513923522731),(277,13577312604387119996975),(278,579418808837617502599097942063),(280,55497419007053436558229603100800909382),(281,1532018),(282,139104932995288),(283,8633913987296629211182),(284,9187564043226314449072),(285,8633913992795328397358),(286,113812004331655),(287,1040451923734741107),(288,1135033564565815454),(289,2072762),(290,155186539809358292502740654338078587346978),(291,1085491219147604110),(292,5111746643766496111482519551737903),(293,76473745672688416541237442),(294,132506252238926),(295,8855450552712280023087),(296,309519165923802827066224107567),(297,7084261361771176714269),(298,5111761502069282085085691826634816),(299,5030616975427359413593165831561233),(300,571983611118188938019704520735),(302,8855364976076176875535),(309,579425761341856577560853463086),(310,4868288392391216155203660253954095),(312,15705333875),(313,134705409581170),(314,500951145502357131265859124032465132855343),(316,9187564043226246914162),(317,105560767545408),(319,138554170097779),(320,16443531378),(321,5111761502068322764266882344632367),(322,103915124400214),(325,1040455771018895529),(330,52175667408880726763549023065208094760),(334,579413972654719174769878884378),(335,15436562590),(339,1884379),(340,136905641074802),(343,9187564043225643262066),(344,9187564043226247241842),(345,100615985455218),(346,2031731),(347,37782879876059936313393181),(348,1884275),(349,16644882547),(350,136353267212366),(356,571966081251154743316013768764),(357,1035942277397676171),(361,1044962122311344334),(363,708163969013848118374596821039),(365,16644489331),(366,1121528813870030962),(369,1135044010865754227),(370,1925207),(371,12322933991431280402446),(373,8855301948774091194429),(374,6125881982252345275668867631603802),(377,80273610948723),(378,940939013525403961419945697309),(379,75264524655616365983866994),(382,309519165923762285324668370958),(384,253),(387,264946674421302480245042307089),(390,123707273224246),(391,100063880560694),(393,15201238631798725541936),(395,1035930178675622022),(401,9150566931048664883227),(404,4169450606597081890863),(405,9298280537012460241011),(408,8043645209524696244251),(409,2292177231887023076820097089806350),(411,4746559263381889697719562751402031),(412,1581171),(415,87420906135580),(417,1121528813870399694),(420,2312459644815663473045342135771150),(423,7084112727590310699039),(431,37783101309046415268732945),(432,75264524642108866777489560),(441,37783101309053012338401309),(442,13893132430),(447,623987673857604203093976162364),(448,113258020094030),(452,202317723639856),(453,1491059),(460,29319808766378283138105373),(461,208915598712892),(474,9298244509318241714379),(479,837756952133451792),(481,9298140883638609731611),(505,1121528813870252208),(516,1585329197751664719),(524,11142189240628413808657),(529,12765583798204147130397),(530,16107069552),(534,4888640139939974774712818837504176),(551,9298212941231439978587),(577,5111761502069281994995005567393822),(578,8043618171438351753274),(590,11142342363015744405542),(591,139104864895066),(592,15436316700),(594,1771099123350428106769),(602,9150512881256066572303),(629,1008908579233275962),(632,1925350),(642,34156139337725794375401519),(668,29319808829428677921341469),(669,16644784218),(671,14020088509751939129436),(677,55312525693450841385033775),(688,16644177936),(693,981871590654828571),(739,86871620378763),(756,10551947481162623344671),(772,1121515066753458342),(777,932332544376094859),(787,111225787599529898595065903),(789,15705358442),(810,4612231007314788229180),(834,12885844032),(842,1441214007528095791),(872,3547421),(894,2398346971951317467174),(903,3383611),(907,96768164479022),(916,3547457),(923,262473514573395310948597170186),(926,1035908187906162790),(930,3481935),(949,1080944184179867760),(980,264946977058590268120166260767),(983,16913465468),(987,1080969473349263407),(992,3383659),(1032,37783101309046414865981457),(1038,4169450593402942357552),(1039,8265123242997524987979),(1075,114363102478351),(1080,837749804301860922),(1095,9298244509318241714380),(1101,123617277192009961460531234),(1104,1585333595798167632),(1109,9335137988668561154249),(1119,1121523315976560841),(1120,136905574113449),(1173,4612172457219889520669),(1206,1121528813870096557),(1227,1621361843598065703),(1232,1040455772562309254),(1234,16644522042),(1255,2031846),(1257,3383583),(1266,3383599),(1268,2031803),(1273,8486484144393913065499),(1276,594245071879327059109264850984),(1280,114363102224523),(1281,136355146186839),(1282,7158178974346951868550),(1287,16644964464),(1288,16644833376),(1291,1585329197751664657),(1299,11142315338119512449038),(1309,4169256925423617753102),(1311,1771099121151404851214),(1317,4612172460518827057181),(1318,80273610948694),(1319,1117015863091470423),(1320,3514721),(1324,264946674421302480245042307086),(1329,3579082729848245289008),(1330,3383643),(1338,10604142622),(1342,3481903),(1349,3547439),(1355,3416445),(1370,2398346971951317434382),(1371,3383631),(1383,9298240005718076661856),(1391,102816619372691),(1395,3481969),(1397,1135030266030686301),(1412,2398346971951317467150),(1420,2398346977998698528794),(1421,11584848044703789326362),(1422,12802864628353636720666),(1438,1080943079768596527),(1439,14020088508102268911676),(1459,2213875024314985824270),(1467,13356005721448725102666),(1475,114363102093451),(1479,1085494518957400233),(1480,4169450602750334599185),(1488,10551929466763308425241),(1494,96722588838731328396992572),(1498,37783101309060161311834191),(1499,13577312604388730609711),(1501,96768432914478),(1502,1121523315976364201),(1513,1292601816894627888),(1524,127005875159086),(1528,12765561280206010277917),(1541,11585037196439035723823),(1543,136905574195431),(1547,1585335794821431325),(1560,37782510941183410327478320),(1561,12987070831177098764368),(1565,8458787380978076171463203540525082),(1566,37782879876059936313434141),(1568,1441220604597854256),(1570,139104932921525),(1579,119310837670039),(1584,1585320400987488281),(1589,1945599024791339022),(1596,37782510941179012280967216),(1604,37783101309046965024546833),(1607,4611978784841981575194),(1612,37782879822009044203593745),(1613,309514329630138468605683425297),(1618,2914878330610391531537),(1624,32341680553021941620269073),(1645,3579082724901046837265),(1652,873798944165191818),(1653,1121528813870399654),(1663,126456722808896),(1664,16108011632),(1666,927828394320977935),(1669,1884342),(1671,8855274911783164182555),(1673,126457662333006),(1675,7600923336362504347663),(1676,7600923328665922953231),(1690,23878683279856727799078929),(1701,9298140877039728304144),(1704,37783101309053562094321711),(1706,127008760971369),(1715,8892141388778314014750),(1726,12765628834750780792858),(1728,711647911733485583),(1736,15436333086),(1739,136354475475033),(1743,8634085116382599127127),(1750,129203220398110),(1755,15436562490),(1758,8855364996965891448886),(1762,9298086833846011830353),(1792,15705333939),(1832,86869069873182),(1835,8633760842366491402264),(1836,1288077326948753422),(1841,15436529779),(1842,8633913996085943459883),(1853,100063209406518),(1854,3579082731498989117471),(1855,309514329630133965006056054801),(1861,127005875183751),(1862,837770148085809267),(1864,41874373622328765723465496250787741743),(1869,5276061572045281288234),(1872,15436824666),(1876,1040455772562309263),(1878,136905574064281),(1880,8043708243427744768027),(1902,36272091640008665855344691),(1904,32342123274879160088256529),(1905,4612122917624860860447),(1914,9298212975316300472413),(1915,2072806),(1922,9150639005135377129515),(1928,8855491099955487432747),(1929,86447494243346119557873678),(1932,7600896314764337471503),(1949,16644685902),(1951,1134990677303369817),(1963,16913318012),(1965,16644276252),(1977,136349106462736),(1983,9298212957725321977899),(1985,136355548913776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574811 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xac4b6824b0d31 0x2ef4015c0e90bc6 0x45c337827119d6 0x8d462286711156) (w 0xd3c476405b8b36 0x17e04888ef11fe 0x120403ec3b508a1 0x3b840418d4b011f)) (q (w 0x263c4c083491cfa 0xc08180911232 0x2422049c05f00ca 0x56a04dc90b1dc6) (w 0xe444782af09f6 0x72406f809101f6 0xbc2cd8003035e 0x2c22053c29f0002))) (q (q (w 0x11cc14383b510ce 0x29c056c59b01a6 0x88c049809b06b6 0x21c07d805f00ca) (w 0x15ec2cd804701be 0xc04881c9053e 0x364402fc02f0002 0x214c0ee886480cb)) (q (w 0x19453a808701f6 0x17c423884910aa 0x17e000802f0122 0xa2c12380c70275) (w 0xfcc02d83b504e2 0xae42cd80c50236 0xc0d7802d0122 0x402f847d005e)))) (q (q (q (w 0x37c080824080b7 0x16c07d805f005e 0x1960008003035e 0x4245c782811181) (w 0x19406282dd0127 0x17c017802d00b6 0xcc00140018002 0x18c15c84f101f6)) (q (w 0x234401d88da805b 0x24446288c311a6 0xce00182050206 0xee048808110e1) (w 0x5f4025808b00b1 0x2464484800b0fa6 0x238c48989111216 0x19140f286510122))) (q (q (w 0x8141218001008e 0xa0a02cc02f0006 0x14740be805b8096 0x23fc47b88ed01c2) (w 0x79400080030122 0x4a40a38b1880bf 0x2a2c00e81be80cb 0x2e443b685d10e52)) (q (w 0x20f40be87ed142e 0x43c79f88190a72 0x3dfc4db80650c26 0x24444e89a31302) (w 0xc14981e50206 0x142a00ec00100be 0x119c26b84e70e6e 0x3bd463c8c3108d6))))) (q (q (q (q (w 0x2a5c1cd825112f2 0x310438f872114ca 0xa4c02f801d06b6 0x79402680030876) (w 0x135c60b401d808e 0x20dc3af876d0846 0x2cf4144817d03e6 0x1361ad89990c8a)) (q (w 0xbec21085d313f1 0x77c1f284e703fe 0x30c437e82450216 0x14741ad804d18f2) (w 0x25ec4de8f111362 0x40c00e889111f2 0x19140f280010006 0xf9c002401d808e))) (q (q (w 0xca42918521009b 0xd6c37e810b103a 0x25c44c782930446 0x23bc4c48acf130e) (w 0xec0f28059003a 0x15ec32881030486 0x340018205005a 0x11a00ec02f0066)) (q (w 0x4019801d0416 0xb61c580fa803b 0x2384685838b00c1 0x231446188d1005a) (w 0xbc00e81030122 0x311408b802a805b 0x166c0e38ceb177a 0x19c445582711dee)))) (q (q (q (w 0xb400e823501f6 0x9fa015c205005e 0x1f8a019c02b040a 0xb2c22b84811936) (w 0x3a847ab88f50e7a 0x340488cff0c92 0x11c0018215010e 0x74016802b0066)) (q (w 0xb400082b3005e 0x71c09b40598066 0x1861548c0e80bf 0x2ac03e81c7014a) (w 0xac102800d00be 0x166c01680010066 0xacc017801d00b2 0xae01680010066))) (q (q (w 0x18401c402d80aa 0x3ec4c7835b015a 0x88c01680470c8a 0x23bc494890b130e) (w 0x24400e82050056 0x1200ec02f0006 0x20cc1f3841f0a62 0xca440e810b0dfa)) (q (w 0xd6c11181810526 0x3d5c47a890f0b9a 0x11c3158d010c92 0x24415c84f101f6) (w 0xbc32880030206 0x33a2015c01d0002 0x854165842d03ea 0x342c00680df010e)))))) (q (q (q (q (q (w 0xac126847d0572 0x7400080030876 0x94093402b805e 0x914098813503fe) (w 0x236458c8b090dfa 0x37c14983591cca 0x21ac46d830d1042 0x40c04888c51186)) (q (w 0x74015857b0006 0x14940c840258392 0x1734412804b0116 0x244400389090302) (w 0x24447189131232 0x16a003c0010006 0x24447f8181090a 0x21c06f80fb0006))) (q (q (w 0xb600e80010392 0x148c290804d0df9 0x2cfc31382230652 0x20f441788350b9a) (w 0xf0c58c40338526 0x21c00380031efe 0x3ec025802d01be 0xe6048801d0392)) (q (w 0x2fc4345849b1db9 0x1364bc812b089e 0xbd416882ed0635 0xcc01c804d1816) (w 0x1c3c5328a9715ce 0x1c7c390872513ca 0xc0818293175a 0x1c023857b0ca2)))) (q (q (q (w 0x12c01680df010e 0x401280fb0302 0xbc00e802b0392 0x93c64740258122) (w 0x25ec41b8f110272 0xc0c08025137a 0x3ec06f8087000e 0xb400e81c90002)) (q (w 0x88c1ad8e9a804b 0x24d44a283750526 0x1c01680251272 0x72407d80df010e) (w 0x33aa003c01d0006 0x4ec607820d0502 0x3141f981c90316 0x74015800708fa))) (q (q (w 0x401780030122 0x231402788448003 0xe00081030122 0x241419881b71211) (w 0x1ea2003c0910002 0x242428e8bb50afa 0x243c07d8919010e 0x242c4888155006a)) (q (w 0x15c4718913120a 0xc00082050122 0xd6c06d40038392 0x215442e80fb10ca) (w 0x211c424884f10be 0x410280910006 0x21c00340038392 0x242c48881551a2e))))) (q (q (q (q (w 0x4102809100ae 0xc03780030392 0xe04882050392 0x1e00081d511d1) (w 0x3ac400381cf1631 0x76000809111d2 0x5b2012c02918d5 0x40c04888c5006a)) (q (w 0x23841ad82c88057 0x342c04380fb119e 0x230c46580df11b2 0xac0e480010206) (w 0x322402284a0805b 0x25442e684611496 0x19243158f5711ea 0x3ec023802b0002))) (q (q (w 0xbe10280030392 0x2fa408a80991341 0xb40178039827a 0xb60e480030002) (w 0x8c2017c0011a25 0x102461984e909b2 0x141439385d514a2 0x10c1ad8c41156e)) (q (w 0x22244c8825118f2 0x3ec3248f5711ea 0x18c149802f08c2 0x72402389cf0ca2) (w 0x21c484402f805a 0x40c6de805c809f 0x346452c40558002 0x1660bb817d0f6e)))) (q (q (q (w 0x25344a982510701 0x238a02dc00111d2 0x244000890500b2 0xb40e4805984f6) (w 0xc048800102aa 0x13e0e48091009e 0x3cea02ac02d00aa 0x2341df405d8002)) (q (w 0x1cc450876d0052 0x447e84eb04da 0x11840018293008e 0xb4027805500ba) (w 0x57c0948b1a8053 0x289c20c808302f2 0x26d402189e50e1e 0xa4c31f88991e0a))) (q (q (w 0x15ec0e4802901be 0x13c02e8003008e 0x280a014c02d005e 0xd5c01e822301be) (w 0x2a2c34a81ab05f2 0x1cc3b6856d0e52 0x293c0ab84090082 0x1742308029021e)) (q (w 0x724001810300aa 0xa4c023802f0af6 0x39ea014c02d009e 0x234c07d88e104a2) (w 0x13c0e481031186 0x37c02d403d805a 0x106016804f0392 0x12c630817b0ff5))))))) (q (q (q (q (q (q (w 0x17343cd850514a2 0x23fc06f88f70c4e 0x15607d84610122 0x2adc54581ab0085) (w 0x2062021c2930e92 0x12c74585051cae 0x53c0a981490076 0x1364012808302f2)) (q (w 0x1184149809109da 0x10400180df01f6 0xbc023804f007a 0x127201dc1c9005a) (w 0x2a2c0eb8c411efe 0x10243b683210e52 0x3ec149803b00b7 0x104001805501be))) (q (q (w 0xb4023804f007a 0x202c128403b8392 0x1762768f3f1b3e 0x1a54620818504e9) (w 0x1d9c3948a8b15ce 0x43c02e84090eda 0x37c07d82930122 0x15ec00180550086)) (q (w 0xa401e80410ca2 0xb40178047009e 0x60c03a40298392 0x136402e8025011a) (w 0x3ec23082930122 0x104001805501be 0x4023804f007a 0xa401d81c9005a)))) (q (q (q (w 0x15406f802900b6 0xa4c01e804101f6 0xc0168047009e 0xa668080258392) (w 0x4544d08e01034d 0x814014813d17d2 0x9446d80030002 0x97452c40298206)) (q (w 0x20dc0be81250f6e 0x26c478884030732 0x244c04380df12f6 0x44aa88f90122) (w 0xa400180250392 0x24ac0f68830804b 0x37c4c38acf103e 0x26244b880fb131e))) (q (q (w 0x24448588ef010e 0x72401280030002 0x1c5c057876a8007 0xa012c21100ce) (w 0xd7c01340298316 0x19244a88d01004f 0x62c023862b1eae 0x3ec6db809104aa)) (q (w 0x37c14f81810002 0xb600182b9054e 0x12a017c18105d5 0xc04881970602) (w 0x1f440fe88f68077 0x233c0bf88e0807b 0x21c07d835911b2 0x232c16d882101be))))) (q (q (q (q (w 0x24446288c3061a 0x95a020c0010206 0x15843d7863f08ca 0x3ec0238f3b134a) (w 0xd401482b501be 0xb400180010082 0x912014ca0f0366 0x65c0c4881b06b2)) (q (w 0x1f1a020c83f033a 0x214c0208d050666 0x18ec04382931ca2 0x217c4238849109e) (w 0xc000810310c6 0x2440d0802d0af6 0x4e458c40418052 0x37c1ac88cf1cca))) (q (q (w 0xb6c1498821010e 0x24446288c3061a 0x16448440438206 0x62c3e98465010e) (w 0x404889050266 0x13e00180290082 0x62c7b984b50129 0x1c944f28ab715ce)) (q (w 0xa4c4e18c410e3e 0x18ec47e8001057a 0x119452c849e80ab 0x62c4da8f73096a) (w 0xaf447e80550cde 0x37c14980010c76 0xb40148041009e 0x6047ad40558006)))) (q (q (q (w 0x18fc4da854b06b2 0x13c4d28055008e 0x10401480030086 0x3c440178b088087) (w 0x62c06f87b704ba 0x10402189131f06 0xc00080910052 0x11c129830e8053)) (q (w 0x20840e48087119e 0xc0818091061a 0x3c4c0cd88528083 0xfc07b808302de) (w 0x1c7c4e9804717d2 0x2440cb803b175a 0xa404380df006a 0x10401681c901f6))) (q (q (w 0x3ab42e3403b8006 0xc475480b90502 0x37c01d8be9007e 0x4020813d0392) (w 0xc60018029005a 0x23b447b81a5042d 0xee00088471e32 0x274c42e85e912f1)) (q (w 0x1a5458c871f0446 0x3ec025403f8526 0x3fc25240418122 0x400388030fb2) (w 0x1e7453e81fc800f 0x23dc01086d90e92 0x341447882d70fa2 0xb9a021c0070002)))))) (q (q (q (q (q (w 0x202c3e180210e92 0x9d2010ce591742 0x1d1438f8c4101f6 0x1b644e98ae714fa) (w 0x341400380430042 0xd2448840078002 0x238c4248d171212 0x8600081030122)) (q (w 0x274c16b856b007d 0x7402086950e3e 0x11c0008197033a 0x37c03c80210526) (w 0xb42bd81c90006 0x69414e403f8062 0x120c025803b004e 0x841498091003a))) (q (q (w 0x407d806b007e 0x72406f81030af6 0x1e40188003005a 0x10c5e980848077) (w 0x1060008d050526 0x64c020801f109d 0x40c07d806b0076 0x1e40108293008e)) (q (w 0x15ec0e4800301be 0xc401f8d05005a 0xccc42e401f8002 0x211c42788530f8e) (w 0x13fc00380011a0a 0x84149803f003e 0x72402380df00f2 0xb42bd80030062)))) (q (q (q (w 0x182474640078052 0x21c11f832118ae 0x1c46d813d0002 0x7e01680290206) (w 0x25ec12c83011379 0x40c46d802d003e 0x217c47c80911226 0x65c687401f800e)) (q (w 0xd6c6528b670fce 0x37c07d8f11137a 0x24448980030392 0x38c42f895511f2) (w 0x1e0008007003e 0x246200fc0030316 0x24143e989111022 0xc6000809111c6))) (q (q (w 0xee000803d11d1 0x232c73d802711c1 0x24446288c3061a 0x3ec01c80010206) (w 0x399469a40278002 0xc3446587cf1042 0x40c04888c51186 0x60400340398002)) (q (w 0x134023403d8006 0xec13a854b0066 0x2adc5328a9715ce 0x1c8439289e50e1e) (w 0x12c00e86950e3e 0x40c07d8031007a 0x2443db86510af6 0x37c01480270072))))) (q (q (q (q (w 0x7c01681c900f2 0x1c200ec0070006 0x334130826b046e 0x87c00780a102d2) (w 0x9408a80a90ed6 0x4048813d17d2 0xc0648029005a 0x1c081801d11b6)) (q (w 0xbc652400f803e 0x3c0e480df1e22 0x244c4aa801f0fce 0x40488007003a) (w 0xd6c4a240038006 0x24d4322854b01f6 0x24e4061804705ca 0xe94464890311ce))) (q (q (w 0x24401680030756 0x24402b40038206 0xd446240078002 0x3e00381030122) (w 0x21c2bd80df0041 0xa7c0e4800f000e 0x3ac16e8108800f 0xc158803704f2)) (q (w 0xd6c0c3400f8366 0x3f40438e6511c2 0x24446288c3061a 0x315c18f401d8206) (w 0x303c106821304e6 0x3c00e82dd0212 0x13fc03682d301f6 0x9e401b80b1023e)))) (q (q (q (w 0x400381c90562 0xc14f81b30b36 0x442007ca75000f 0x4f40b980fb044e) (w 0x214a00ec2dd1b5a 0x123442a808703ba 0x32943e38d6707e6 0x88c07d886506b6)) (q (w 0x3c72882dd003a 0x21144238849109e 0x40c048829f000e 0x1e0d980030002) (w 0xa44183400f82fa 0x7e0e480f2803b 0x64010c003139e 0x304201827a804b))) (q (q (w 0x24643e98d190a3a 0x244482890b1212 0x3c0e480fb0002 0xdfa013c02500f2) (w 0x23a44ac895b06b6 0x100c0ae40298002 0x23b447b88ff0fa2 0x1fb46e2801c805b)) (q (w 0x352a00ec981136e 0x1faa017cef51962 0xbc32a897f1cfe 0xa4016801d06b6) (w 0x32644c3401d8002 0x23bc4a5898f0fbe 0x9401380df003a 0x72407d8001001e)))))))) (q (q (q (q (q (q (w 0x14e47ad400f80f2 0xa1c29d89a51b2e 0x5d411d8a11021e 0xd409e80df17d2) (w 0x1c00181c903f2 0x24240bb827a803b 0x404888e3120a 0x195447f40258392)) (q (w 0x3dfc1cc402791fa 0xbe41e8981013a 0x19544bf832301ad 0x9240148027005e) (w 0x2bac00e8025040a 0x3ec03c800f0096 0x72400080910032 0x30ec15b400f939e))) (q (q (w 0x238438f87210a4a 0x4e40ec80fb071e 0xd6403c88cf1cf6 0x230c465830d1042) (w 0x40818091118a 0x6600781c9000e 0x3e0038181001d 0x35a00cc0210031)) (q (w 0x3d6c31f81390a4a 0x3cec3d7853b134a 0x3c0258019008e 0x24407d80df010e) (w 0x2422007c1c90002 0x2444718905066e 0xa545dd40198002 0x20c1438203052e)))) (q (q (q (w 0x118c060820918f2 0xd6c0e1817d0f9e 0x3ec20188e10a3a 0x3c00380df11b2) (w 0x230c04888c50392 0x234400088cb11a6 0x760818079119e 0x1c07d817d1d21)) (q (w 0x230c04888c50392 0x233c46880011196 0x7600e810300f2 0x5842a880bd0f9d) (w 0x1b443b180a30722 0x299410c8e650e52 0x100c6be83990ebe 0x147c09c820511b2))) (q (q (w 0x20841ac8079119e 0x1c00188d1003a 0x232c4618091118a 0x342a00ec1030002) (w 0x2382010c0370562 0x24446280fb0242 0x1c0c088211186 0x233c10288d90806)) (q (w 0x40c00088cb00f2 0x724007801d0042 0x3b466d401d8006 0x64201817d0fa6) (w 0x244401580791212 0x404889051216 0x6600381c901be 0x39c15980510361))))) (q (q (q (q (w 0x5f40164021850e 0x1c03c80df01f6 0x447488ef0392 0xc00f801c804b) (w 0x6f40108a62803f 0x26140bd851d06b6 0x7c47a8ea11eae 0x6407d80470c92)) (q (w 0x1c06f807905ee 0x74001800f0392 0x112012c0250043 0x88c1ad8951194a) (w 0x11c3158f570c92 0x9400c81c901be 0x1c00080210486 0xd0c1408c0e8043))) (q (q (w 0x72400780010042 0x7bc00a40218006 0x44c58e401580a2 0x23d44f981b1020a) (w 0x4023864912a2 0x84121804b15d6 0x1e417b80150122 0x7400781c901be)) (q (w 0x7e00f8003000e 0x19244a88c3d11e9 0x3a843158f570942 0x9606f8001008e) (w 0x1e401082430392 0xbc4ad4027803e 0x924013820711fe 0x1e40108243003e)))) (q (q (q (w 0x37c00080910032 0x600181c9001e 0xbdc00a82b30361 0x3c00380df010e) (w 0x9400181c9003a 0x60403c82430392 0x24a003c0070002 0x1e417b800704f2)) (q (w 0x3c00e80df0002 0xc5a000c0030392 0x400880170036 0x1c0e381e6800f) (w 0x60008003008e 0x19f4000400385be 0x3e0a88000800f 0x2008c14b0001))) (q (q (w 0xd440004015829a 0x661198000802f 0x200dc34d0001 0x24000401d95be) (w 0x7e11e80008013 0x2010c9e90001 0xae400c4001940a 0x9e1c58018804b)) (q (w 0x84013813d0011 0x7ac0044021804a 0x9e0118132804b 0xa4c55a807f1475) (w 0x8e01186848053 0x226c344402b8716 0x804002877d0c4a 0x2edc22f845b132e)))))) (q (q (q (q (q (w 0x162e686270052 0xe244b3896f10fa 0x191406c879d0f7e 0xc2c04b802b0526) (w 0x1c180857b0ca2 0xae411080210716 0x9e1c580270057 0x267c18080051385)) (q (w 0x1e743df89b51132 0xc2c04b80d90c76 0x15ec01382bd0526 0xac00380210716) (w 0x29d4212802b0576 0x1c1388342800b 0x1615a82b9000a 0x17340eb8d55176d))) (q (q (w 0x25bc4b3887d0052 0x8414980d90f3a 0x8c32186450ca2 0x19144b4830104e2) (w 0x3544292809e804f 0xa63228353050a 0x115c4f287930455 0x5c10c822d093a)) (q (w 0x740eb820f01ca 0x45268009063a 0x2243ed88bf001a 0x7944ae80290b9a) (w 0x25a4180896f12ce 0x9401380830c8a 0x7601082710046 0x2e1c1718003002d)))) (q (q (q (w 0x189c5db84570b22 0x2dda001c5cd0602 0x14741ff853f0c0e 0x4403b895f00e2) (w 0x2a5c029809f032e 0x1e4c3ca87290f82 0x25bc01080030f3a 0x19140f2895d0602)) (q (w 0x279408683128007 0x280424e831d08ae 0x75c00182190036 0x4c03d83c50012) (w 0x7944ae8029003a 0x25a44b789670526 0x9c04180890fb6 0x8c322800d0042))) (q (q (w 0x141808025000e 0x76c3ed40038716 0xcaa006c2870522 0x3602008ca3f01ee) (w 0x340088083011e 0xc2cd8ceb03ae 0x8c32280210602 0xe2c002800704e2)) (q (w 0x5940e582e28007 0xae2002c009036a 0xe53a82b50006 0xcfa004c1e512b9) (w 0x2c6a887db06ce 0x25a428e800712ce 0x1a144b7895d12be 0x8418081e50c8a))))) (q (q (q (w 0x1a40fb400b8006 0x1c1388e630042 0xae2006c2db0016 0x1c13880118686) (w 0xb8a009c2b50016 0x1445f859b06c2 0x840878301056a 0x1c138800b0006)) (q (w 0xc72002c38b0026 0xc00286130002 0xe2c02480130716 0xbca000c0030026) (w 0x54009800d003e 0xce40018001001e 0x119417e80088003 0x259c4b787db011a))) (q (q (w 0x1edc322894712d2 0xad401082710022 0x4003818b0602 0xdcc4b740058006) (w 0x27c4b3895d12d2 0x4ea004c6850c8a 0xae411c80c5171e 0xc040c582710012)) (q (w 0xc0c081e50042 0x141c582b50002 0x6340014005800e 0x248400c80050002) (w 0x190c8a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h59 h80 h92 h107 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574811 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3927,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z974 18),Z1860,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z298 u66 66),Z3997,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2047,(R u125 Z3175 125)⟩,⟨⟨Z522,Z4065,Z522,Z522⟩,(R u18 Z1308 18),Z2269,Z3540⟩,⟨⟨(R u80 Z807 80),Z4132,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1545,(R u59 Z2614 59),Z3803⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3944,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1037,(R u34 Z1917 34),Z2965⟩,⟨⟨Z333,Z4017,Z333,Z333⟩,Z1201,Z2076,Z3321⟩,⟨⟨(R Z591 u16 16),(R Z4082 u107 107),(R Z591 u16 16),(R Z591 u16 16)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2335,Z3615⟩,⟨⟨(R u80 Z823 80),Z4150,(R u80 Z823 80),(R u80 Z823 80)⟩,(R u34 (R u1 Z1668 1) 34),Z2681,Z3848⟩⟩,⟨⟨⟨Z159,Z3962,Z159,Z159⟩,Z1076,(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R Z377 u16 16),Z4033,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1227,(R u34 Z2134 34),Z3403⟩,⟨⟨Z633,Z4100,Z633,Z633⟩,(R (R Z1469 u31 31) u61 61),Z2376,Z3680⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4166,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u98 Z1736 98),(R u125 Z2735 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3978,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1114 82),Z2019,Z3111⟩,⟨⟨Z429,Z4049,Z429,Z429⟩,Z1264,(R u59 Z2190 59),Z3489⟩,⟨⟨(R Z695 u16 16),(R Z4116 u107 107),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1510,Z2512,Z3756⟩,⟨Z936,(R u34 Z1802 34),Z2793,Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3931,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z985 18),Z1877,(R u59 Z2915 59)⟩,⟨⟨Z308,Z4005,Z308,Z308⟩,Z1184,Z2054,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z536,Z4069,Z536,Z536⟩,(R Z1337 u92 92),Z2281,Z3560⟩,⟨⟨(R u80 Z811 80),Z4137,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1606,(R (R Z2641 u119 119) u123 123),Z3809⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3948,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1044,(R u98 Z1932 98),Z2989⟩,⟨⟨Z340,Z4021,Z340,Z340⟩,Z1212,Z2096,Z3328⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,Z1400,Z2342,Z3619⟩,⟨⟨(R u80 Z829 80),Z4154,(R u80 Z829 80),(R u80 Z829 80)⟩,(R u98 (R u65 Z1694 65) 98),Z2696,Z3856⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3966,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1083 18),Z1988,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u80 Z388 80),Z4037,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1231,(R u98 Z2151 98),Z3446⟩,⟨⟨Z648,Z4104,Z648,Z648⟩,Z1478,Z2446,Z3688⟩,⟨(R u82 Z906 82),(R u98 Z1742 98),(R Z2749 u119 119),Z3898⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3982,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1126,Z2027,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨(R u65 Z447 65),Z4053,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1277,Z2228,Z3496⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4120 u107 107),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z1525,Z2539,Z3762⟩,⟨Z951,(R u34 Z1813 34),Z2802,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3935,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1000 82),Z1893,(R u59 Z2927 59)⟩,⟨⟨Z315,Z4009,Z315,Z315⟩,Z1190,Z2060,(R u125 Z3210 125)⟩,⟨⟨Z546,Z4074,Z546,Z546⟩,(R u59 Z1351 59),(R (R Z2302 u47 47) u61 61),Z3591⟩,⟨⟨(R u80 Z815 80),Z4141,(R u80 Z815 80),(R u80 Z815 80)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2647,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3952,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1053,(R u98 Z1942 98),Z3001⟩,⟨⟨Z344,Z4025,Z344,Z344⟩,Z1216,(R Z2116 u107 107),Z3339⟩,⟨⟨Z624,Z4092,Z624,Z624⟩,Z1407,Z2348,Z3639⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4158,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u34 Z1716 34),Z2710,Z3866⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3970 u107 107),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1094 18),(R (R Z2008 u111 111) u119 119),Z3071⟩,⟨⟨(R u1 Z408 1),Z4041,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,(R u98 Z2158 98),Z3458⟩,⟨⟨Z658,Z4108,Z658,Z658⟩,(R Z1494 u95 95),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3719⟩,⟨(R u82 Z912 82),Z1763,Z2757,Z3902⟩⟩,⟨⟨⟨Z244,Z3986,Z244,Z244⟩,(R Z1152 u55 55),Z2039,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z471,Z4057,Z471,Z471⟩,(R u18 Z1290 18),Z2233,Z3517⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4124,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1530,(R u34 (R u18 Z2561 18) 34),Z3767⟩,⟨Z962,(R u98 Z1828 98),(R (R Z2881 u55 55) u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3939,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,Z1905,Z2947⟩,⟨⟨Z322,Z4013,Z322,Z322⟩,Z1197,Z2064,(R Z3229 u128 128)⟩,⟨⟨(R Z562 u107 107),Z4078,(R Z562 u107 107),(R Z562 u107 107)⟩,Z1381,Z2330,Z3602⟩,⟨⟨(R u80 Z819 80),Z4145,(R u80 Z819 80),(R u80 Z819 80)⟩,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2671,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3958,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1065,Z1955,Z3016⟩,⟨⟨Z348,Z4029,Z348,Z348⟩,Z1223,(R u34 Z2125 34),Z3385⟩,⟨⟨Z628,Z4096,Z628,Z628⟩,Z1418,Z2370,Z3663⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4162,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 Z1730 98),(R (R Z2726 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3974,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1107 82),Z2013,(R u59 Z3079 59)⟩,⟨⟨(R u1 Z421 1),Z4045,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1248,(R u59 Z2178 59),Z3464⟩,⟨⟨Z670,Z4112,Z670,Z670⟩,Z1503,(R u80 Z2476 80),Z3735⟩,⟨Z922,Z1791,Z2778,Z3906⟩⟩,⟨⟨⟨Z276,Z3992,Z276,Z276⟩,Z1156,Z2043,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z513,Z4061,Z513,Z513⟩,(R u18 Z1299 18),Z2261,Z3525⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4128,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1539,(R u98 (R u82 Z2587 82) 98),Z3794⟩,⟨Z967,(R u98 Z1838 98),Z2901,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3928,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z981 18),Z1866,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z300,Z3998,Z300,Z300⟩,(R (R Z1180 u95 95) u119 119),Z2051,Z3177⟩,⟨⟨Z525,Z4066,Z525,Z525⟩,(R u82 Z1319 82),(R Z2271 u107 107),Z3542⟩,⟨⟨(R u80 Z808 80),Z4134,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1546,Z2624,Z3805⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3945,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,(R u34 Z1918 34),Z2966⟩,⟨⟨Z334,Z4018,Z334,Z334⟩,Z1202,Z2077,Z3323⟩,⟨⟨(R u80 Z598 80),Z4083,(R u80 Z598 80),(R u80 Z598 80)⟩,(R (R Z1393 u95 95) u123 123),Z2337,Z3616⟩,⟨⟨(R u80 Z824 80),Z4151,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u34 (R u1 Z1669 1) 34),Z2682,Z3849⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3963,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1077 18),(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R Z378 u16 16),Z4034,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1228,(R u34 Z2137 34),Z3424⟩,⟨⟨Z634,Z4101,Z634,Z634⟩,(R (R Z1470 u31 31) u61 61),Z2380,Z3682⟩,⟨⟨(R u82 Z901 82),Z4167,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u98 Z1737 98),(R u125 Z2743 125),Z3895⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3979,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1115 82),Z2020,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4050,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1265,(R Z2192 u47 47),Z3491⟩,⟨⟨Z722,(R Z4117 u107 107),Z722,Z722⟩,Z1513,Z2525,Z3758⟩,⟨Z941,(R u34 Z1803 34),Z2794,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3932,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z986 18),Z1880,(R u59 Z2916 59)⟩,⟨⟨Z309,Z4006,Z309,Z309⟩,Z1186,Z2056,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z541,Z4070,Z541,Z541⟩,Z1341,(R (R Z2297 u47 47) u61 61),Z3561⟩,⟨⟨(R u80 Z812 80),Z4138,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1617,(R (R Z2642 u119 119) u123 123),Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3949,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1046,(R u98 Z1936 98),Z2992⟩,⟨⟨Z341,Z4022,Z341,Z341⟩,Z1213,Z2100,Z3331⟩,⟨⟨Z620,Z4089,Z620,Z620⟩,Z1401,Z2343,Z3620⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4155,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u98 (R u65 Z1695 65) 98),Z2697,Z3857⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3967,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1087 18),Z1991,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R u80 Z399 80),Z4038,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1232,(R u98 Z2152 98),Z3451⟩,⟨⟨Z652,Z4105,Z652,Z652⟩,(R u125 Z1480 125),(R (R Z2456 u47 47) u64 64),Z3697⟩,⟨(R u82 Z907 82),(R u98 (R Z1745 u66 66) 98),Z2753,Z3899⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3983,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1129,Z2028,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4054 u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1286,Z2229,Z3498⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z4121 u107 107),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1527,(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨Z952,(R u34 Z1815 34),Z2804,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3936,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),Z1894,(R u59 Z2928 59)⟩,⟨⟨Z317,Z4010,Z317,Z317⟩,Z1191,Z2061,(R u125 Z3211 125)⟩,⟨⟨Z550,Z4075,Z550,Z550⟩,(R u59 Z1356 59),(R u125 Z2308 125),Z3594⟩,⟨⟨(R u80 Z816 80),Z4142,(R u80 Z816 80),(R u80 Z816 80)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2665,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3955,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1057,(R u98 Z1943 98),Z3003⟩,⟨⟨Z345,Z4026,Z345,Z345⟩,Z1217,Z2117,Z3341⟩,⟨⟨Z625,Z4093,Z625,Z625⟩,Z1411,Z2356,Z3641⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4159,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u34 Z1719 34),(R (R Z2721 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3971,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1095 18),(R (R Z2009 u111 111) u119 119),(R u59 Z3073 59)⟩,⟨⟨(R u1 Z414 1),Z4042,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1236,(R u98 Z2160 98),Z3460⟩,⟨⟨Z659,Z4109,Z659,Z659⟩,Z1500,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3721⟩,⟨(R u82 Z914 82),Z1765,Z2762,Z3903⟩⟩,⟨⟨⟨Z247,Z3988,Z247,Z247⟩,(R (R Z1153 u31 31) u55 55),Z2040,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R Z507 u66 66),Z4058,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u18 Z1293 18),Z2236,Z3519⟩,⟨⟨(R u80 Z751 80),Z4125,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1532,(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨Z963,(R u98 Z1829 98),(R (R Z2883 u55 55) u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3940,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1025,(R u34 Z1906 34),(R u125 Z2955 125)⟩,⟨⟨Z328,Z4014,Z328,Z328⟩,Z1198,Z2065,Z3317⟩,⟨⟨(R Z564 u107 107),Z4079,(R Z564 u107 107),(R Z564 u107 107)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2331,Z3603⟩,⟨⟨(R u80 Z820 80),Z4147,(R u80 Z820 80),(R u80 Z820 80)⟩,Z1659,Z2678,Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1071,Z1958,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z353,Z4030,Z353,Z353⟩,Z1224,(R u34 Z2126 34),Z3388⟩,⟨⟨Z630,Z4097,Z630,Z630⟩,Z1447,Z2371,Z3665⟩,⟨⟨(R u18 Z890 18),Z4163,(R u18 Z890 18),(R u18 Z890 18)⟩,(R u98 Z1731 98),(R u125 Z2731 125),Z3877⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3975,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1108 82),Z2014,(R u59 Z3080 59)⟩,⟨⟨(R u1 Z423 1),Z4046,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1254,(R u59 Z2180 59),Z3465⟩,⟨⟨Z671,Z4113,Z671,Z671⟩,Z1504,(R u80 Z2479 80),Z3738⟩,⟨Z924,(R Z1794 u107 107),Z2781,(R Z3907 u107 107)⟩⟩,⟨⟨⟨Z277,Z3994,Z277,Z277⟩,Z1161,Z2044,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z517,Z4062,Z517,Z517⟩,(R u18 Z1303 18),Z2265,Z3527⟩,⟨⟨(R u80 Z804 80),Z4129,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1540,Z2594,Z3799⟩,⟨Z970,(R u98 Z1839 98),Z2904,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3929 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z983 18),Z1874,Z2912⟩,⟨⟨Z302,Z4000,Z302,Z302⟩,(R (R Z1181 u95 95) u119 119),Z2052,Z3197⟩,⟨⟨Z529,Z4067,Z529,Z529⟩,(R u82 Z1323 82),(R Z2273 u107 107),Z3543⟩,⟨⟨(R u80 Z809 80),Z4135,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1548,Z2630,Z3806⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3946,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1039,(R u34 Z1922 34),Z2971⟩,⟨⟨Z335,Z4019,Z335,Z335⟩,Z1210,Z2083,Z3325⟩,⟨⟨(R u80 Z604 80),Z4084,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1395,Z2339,Z3617⟩,⟨⟨(R u80 Z825 80),Z4152,(R u80 Z825 80),(R u80 Z825 80)⟩,(R u98 (R u65 Z1689 65) 98),Z2690,Z3852⟩⟩,⟨⟨⟨Z172,Z3964,Z172,Z172⟩,(R u18 Z1081 18),(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R Z379 u16 16),Z4035,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1229,(R u98 Z2145 98),Z3427⟩,⟨⟨Z643,Z4102,Z643,Z643⟩,(R (R Z1471 u31 31) u61 61),Z2381,Z3684⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),(R u125 Z2744 125),Z3896⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3980,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1119 82),Z2021,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4051,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1273,Z2223,Z3493⟩,⟨⟨Z724,(R Z4118 u107 107),Z724,Z724⟩,Z1515,Z2537,Z3759⟩,⟨Z948,(R u34 Z1810 34),Z2795,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),Z1882,Z2921⟩,⟨⟨Z310,Z4007,Z310,Z310⟩,Z1187,Z2057,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z543,Z4072,Z543,Z543⟩,(R u59 Z1345 59),(R (R Z2299 u47 47) u61 61),Z3582⟩,⟨⟨(R u80 Z813 80),Z4139,(R u80 Z813 80),(R u80 Z813 80)⟩,(R (R Z1628 u31 31) u64 64),(R (R Z2645 u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3950 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1048,(R u98 Z1937 98),Z2994⟩,⟨⟨Z342,(R Z4023 u107 107),Z342,Z342⟩,Z1214,(R Z2112 u107 107),Z3335⟩,⟨⟨Z621,Z4090,Z621,Z621⟩,Z1404,Z2344,Z3632⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4156,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 Z1714 34),Z2699,Z3860⟩⟩,⟨⟨⟨Z194,Z3968,Z194,Z194⟩,(R u18 Z1089 18),(R (R Z2005 u111 111) u119 119),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z402,(R Z4039 u107 107),Z402,Z402⟩,Z1233,(R u98 Z2154 98),Z3452⟩,⟨⟨Z656,Z4106,Z656,Z656⟩,(R u125 Z1491 125),(R (R Z2457 u16 16) u47 47),Z3706⟩,⟨(R u82 Z909 82),Z1746,Z2755,Z3900⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3984,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1132,Z2029,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u65 Z452 65),Z4055,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1287,Z2230,Z3500⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z4122 u107 107),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1528,(R u34 (R u18 Z2557 18) 34),Z3764⟩,⟨Z960,(R u98 Z1826 98),Z2859,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3937,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),Z1900,(R u125 Z2943 125)⟩,⟨⟨Z318,Z4011,Z318,Z318⟩,Z1192,Z2062,(R u125 Z3212 125)⟩,⟨⟨Z555,Z4076,Z555,Z555⟩,(R u59 Z1357 59),(R Z2324 u111 111),Z3595⟩,⟨⟨(R u80 Z817 80),Z4143,(R u80 Z817 80),(R u80 Z817 80)⟩,(R (R Z1632 u16 16) u64 64),Z2666,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3956,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1059,(R u98 Z1948 98),Z3004⟩,⟨⟨Z346,Z4027,Z346,Z346⟩,Z1218,(R u34 Z2119 34),Z3351⟩,⟨⟨Z626,Z4094,Z626,Z626⟩,Z1412,Z2357,Z3649⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4160,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u34 Z1720 34),(R (R Z2722 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3972,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1100,(R (R Z2010 u111 111) u119 119),(R u59 Z3074 59)⟩,⟨⟨(R u1 Z417 1),Z4043,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1241,(R u98 Z2163 98),Z3462⟩,⟨⟨Z665,Z4110,Z665,Z665⟩,Z1501,(R (R Z2461 u16 16) u64 64),Z3724⟩,⟨(R u82 (R Z916 u66 66) 82),Z1769,Z2767,Z3904⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3990,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1154 u31 31) u55 55),Z2041,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R Z509 u66 66),Z4059,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1296 18),Z2241,Z3521⟩,⟨⟨(R u80 Z752 80),Z4126,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1534,(R u98 (R u82 Z2583 82) 98),Z3774⟩,⟨Z964,(R u98 Z1836 98),(R (R Z2884 u55 55) u64 64),Z3921⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3942,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1027,(R u34 Z1910 34),(R u125 Z2956 125)⟩,⟨⟨Z329,Z4015,Z329,Z329⟩,Z1199,Z2068,Z3318⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2332,Z3613⟩,⟨⟨(R u80 Z821 80),Z4148,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u34 (R u1 Z1663 1) 34),Z2679,Z3832⟩⟩,⟨⟨⟨Z139,Z3960,Z139,Z139⟩,Z1072,Z1962,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z369,Z4031,Z369,Z369⟩,Z1225,(R u34 Z2131 34),Z3395⟩,⟨⟨Z631,Z4098,Z631,Z631⟩,Z1455,Z2374,Z3668⟩,⟨⟨(R u18 Z891 18),Z4164,(R u18 Z891 18),(R u18 Z891 18)⟩,(R u98 Z1732 98),Z2732,Z3878⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3976,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),Z2016,(R u59 Z3081 59)⟩,⟨⟨(R u1 Z424 1),Z4047,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1259,(R u59 Z2184 59),Z3467⟩,⟨⟨Z681,(R Z4114 u107 107),Z681,Z681⟩,Z1507,(R (R Z2482 u111 111) u128 128),Z3739⟩,⟨Z934,(R Z1796 u107 107),Z2782,Z3908⟩⟩,⟨⟨⟨Z281,(R Z3995 u107 107),Z281,Z281⟩,(R Z1176 u95 95),Z2045,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z518,Z4063,Z518,Z518⟩,(R u18 Z1305 18),Z2266,Z3536⟩,⟨⟨(R u80 Z805 80),Z4130,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1541,(R u59 Z2602 59),Z3800⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),(R (R Z2906 u119 119) u128 128),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3930,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z984 18),Z1875,(R u59 Z2914 59)⟩,⟨⟨Z305,Z4003,Z305,Z305⟩,Z1182,Z2053,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z531,(R Z4068 u107 107),Z531,Z531⟩,(R u82 Z1332 82),Z2276,Z3553⟩,⟨⟨(R u80 Z810 80),Z4136,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1551,Z2636,Z3808⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3947,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1043,(R u34 Z1923 34),Z2978⟩,⟨⟨Z336,Z4020,Z336,Z336⟩,Z1211,Z2088,Z3327⟩,⟨⟨(R Z615 u92 92),Z4085,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1399,Z2341,Z3618⟩,⟨⟨(R u80 Z828 80),Z4153,(R u80 Z828 80),(R u80 Z828 80)⟩,(R u98 (R u65 Z1692 65) 98),Z2691,Z3854⟩⟩,⟨⟨⟨Z173,Z3965,Z173,Z173⟩,(R u18 Z1082 18),Z1985,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u80 Z387 80),Z4036,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1230,(R u98 Z2148 98),Z3439⟩,⟨⟨Z646,(R Z4103 u107 107),Z646,Z646⟩,(R (R Z1473 u31 31) u61 61),Z2435,Z3686⟩,⟨(R u82 Z903 82),(R u98 Z1740 98),Z2745,Z3897⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3981,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1120 82),Z2025,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1274,Z2224,Z3495⟩,⟨⟨Z735,(R Z4119 u107 107),Z735,Z735⟩,Z1516,Z2538,Z3761⟩,⟨Z950,(R u34 Z1811 34),Z2800,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z999 82),Z1892,Z2922⟩,⟨⟨Z314,Z4008,Z314,Z314⟩,Z1189,Z2059,(R u125 Z3208 125)⟩,⟨⟨Z544,Z4073,Z544,Z544⟩,(R u59 Z1350 59),(R (R Z2300 u47 47) u61 61),Z3589⟩,⟨⟨(R u80 Z814 80),Z4140,(R u80 Z814 80),(R u80 Z814 80)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1052,(R u98 Z1938 98),Z2995⟩,⟨⟨Z343,Z4024,Z343,Z343⟩,Z1215,(R Z2114 u107 107),Z3337⟩,⟨⟨Z622,Z4091,Z622,Z622⟩,Z1406,Z2345,Z3633⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4157,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 Z1715 34),Z2700,Z3861⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3969,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1093 18),(R Z2006 u111 111),(R u59 Z3042 59)⟩,⟨⟨Z406,Z4040,Z406,Z406⟩,Z1234,(R u98 Z2157 98),Z3456⟩,⟨⟨Z657,Z4107,Z657,Z657⟩,(R u125 Z1492 125),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3716⟩,⟨(R u82 Z910 82),Z1751,Z2756,Z3901⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3985,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1151 u31 31) u55 55),Z2031,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z460,Z4056,Z460,Z460⟩,Z1288,Z2232,Z3505⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R Z4123 u107 107),(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1529,(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨Z961,(R u98 Z1827 98),(R (R Z2880 u55 55) u64 64),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3938,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1021 u92 92),Z1903,(R u125 Z2945 125)⟩,⟨⟨Z320,Z4012,Z320,Z320⟩,Z1196,Z2063,Z3222⟩,⟨⟨(R Z560 u107 107),Z4077,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u59 Z1361 59),Z2329,Z3596⟩,⟨⟨(R u80 Z818 80),Z4144,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u80 Z1646 80),Z2670,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1063,(R u98 Z1949 98),Z3007⟩,⟨⟨Z347,Z4028,Z347,Z347⟩,Z1222,(R u34 Z2122 34),Z3378⟩,⟨⟨Z627,Z4095,Z627,Z627⟩,Z1413,Z2368,Z3661⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4161,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3973,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1103 82),Z2011,(R u59 Z3075 59)⟩,⟨⟨(R u1 Z420 1),Z4044,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1247,(R u59 Z2173 59),Z3463⟩,⟨⟨Z669,Z4111,Z669,Z669⟩,Z1502,(R u80 Z2474 80),Z3733⟩,⟨Z917,Z1778,Z2776,Z3905⟩⟩,⟨⟨⟨Z275,Z3991,Z275,Z275⟩,(R (R Z1155 u31 31) u55 55),Z2042,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,(R u18 Z1297 18),Z2242,Z3524⟩,⟨⟨(R u80 Z755 80),Z4127,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1538,(R u98 (R u82 Z2586 82) 98),Z3793⟩,⟨Z966,(R u98 Z1837 98),Z2898,Z3922⟩⟩⟩,⟨⟨⟨⟨Z88,Z3943,Z88,Z88⟩,Z1032,(R u34 Z1916 34),(R Z2962 u123 123)⟩,⟨⟨Z330,Z4016,Z330,Z330⟩,Z1200,Z2070,Z3319⟩,⟨⟨Z574,(R Z4081 u107 107),Z574,Z574⟩,(R (R Z1391 u92 92) u123 123),Z2333,Z3614⟩,⟨⟨(R u80 Z822 80),Z4149,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u34 (R u1 Z1666 1) 34),Z2680,Z3847⟩⟩,⟨⟨⟨Z146,Z3961,Z146,Z146⟩,Z1074,(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R Z374 u16 16),Z4032,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1226,(R u34 Z2132 34),Z3399⟩,⟨⟨Z632,Z4099,Z632,Z632⟩,(R Z1468 u31 31),Z2375,Z3670⟩,⟨⟨(R u18 Z894 18),Z4165,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u98 Z1735 98),(R u125 Z2734 125),Z3879⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3977,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1113 82),Z2017,(R Z3097 u64 64)⟩,⟨⟨(R u1 Z426 1),Z4048,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1262,(R u59 Z2186 59),Z3488⟩,⟨⟨(R Z694 u16 16),(R Z4115 u107 107),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1509,Z2488,Z3741⟩,⟨Z935,(R u34 Z1801 34),Z2783,Z3909⟩⟩,⟨⟨⟨Z293,(R Z3996 u107 107),Z293,Z293⟩,(R (R Z1177 u95 95) u119 119),Z2046,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z519,Z4064,Z519,Z519⟩,(R u18 Z1306 18),Z2268,Z3538⟩,⟨⟨(R u80 Z806 80),Z4131,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1542,(R u59 Z2603 59),Z3801⟩,⟨(R u18 Z972 18),Z1852,(R (R Z2907 u119 119) u128 128),Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
