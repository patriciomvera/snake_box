import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 126456320278586) (lf 155659) (lf 155659)) (lf 1417261) (lf 114912858284177) (lf 3522841)) (node (node (lf 7674638247921714299016) (lf 917605) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 14564384921) (lf 3195211)) (node (lf 120407194837147) (lf 35738222026781) (lf 1892455) (lf 3416479)) (node (lf 352291) (lf 8560262142083443769480) (lf 7718330419) (lf 10603724830))) (node (node (node (lf 92919001391241) (lf 13825065027) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 133055269994707) (lf 3260709)) (node (lf 99516339658901) (lf 1499191) (lf 120960977617050) (lf 3277145)) (node (lf 121506572230805) (lf 1441187618913452080) (lf 127008761233574) (lf 9664462864)) (node (lf 30239724216359) (lf 128656686547147) (lf 942183) (lf 524323))) (node (node (node (lf 94568470151309) (lf 128656685744206) (lf 94568470151309) (lf 94568470151309)) (lf 96218677297294) (lf 14832836821) (lf 3522863)) (node (lf 14429659287) (lf 100617260679318) (lf 121510733455517) (lf 3309923)) (node (lf 720663361889681550) (lf 125358554317000) (lf 130307900334251) (lf 117657945423896)) (node (lf 3825541159) (lf 14832771277) (lf 15638143161) (lf 117659421818926))) (node (node (node (lf 11745353871) (lf 126458467762266) (lf 11745353871) (lf 11745353871)) (lf 97318323159184) (lf 118211661586583) (lf 3408193)) (node (lf 7969822186296669536392) (lf 1531963) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 53328528777241) (lf 1646665) (lf 110016824868412175078228012) (lf 10469531676)) (node (lf 58827026571307) (lf 114363102478478) (lf 3482023) (lf 12214599734)))) (node (node (node (node (lf 1368201) (lf 12483264570) (lf 1368201) (lf 1368201)) (lf 4094042157) (lf 1728595) (lf 3391773)) (node (node (lf 1543675923) (lf 1015909) (lf 1543675923) (lf 1543675923)) (lf 4094107701) (lf 1794139) (lf 3359055)) (node (lf 119857371906203) (lf 68723570860061) (lf 7047274535) (lf 3383707)) (node (lf 434211) (lf 58829979623499) (lf 134706483585203) (lf 119857371365406))) (node (node (node (lf 1812062219) (lf 1876035) (lf 1812062219) (lf 1812062219)) (lf 26941189349391) (lf 5973385299) (lf 3211559)) (node (lf 1237015) (lf 3691405351) (lf 53332555817045) (lf 3490139)) (node (lf 6936696433977169445004) (lf 581699) (lf 13282128667113555558440) (lf 9664593936)) (node (lf 100617059377319) (lf 5436448843) (lf 843831) (lf 14630469667))) (node (node (node (lf 43432789811215) (lf 119861129461846) (lf 43432789811215) (lf 43432789811215)) (lf 35737416622097) (lf 16443416725) (lf 3359031)) (node (lf 118209782210711) (lf 35737953558553) (lf 121510666272924) (lf 3309929)) (node (lf 87421510402190) (lf 56630687948871) (lf 129758144315562) (lf 15369175064)) (node (lf 7046832169) (lf 14832738445) (lf 1711436585663037500) (lf 15369355310))) (node (node (node (lf 1187857) (lf 14630748250) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 118211594469526) (lf 3522881)) (node (lf 50029859676187) (lf 1414163272302936090) (lf 128658297356515) (lf 3277173)) (node (lf 35736342700049) (lf 5973352521) (lf 62129722499121) (lf 10469769244)) (node (lf 58827026554891) (lf 53331750412365) (lf 3195149) (lf 128655075131446)))) (node (node (node (node (lf 1630351) (lf 14630469696) (lf 1630351) (lf 1630351)) (lf 7315234829) (lf 50033618214931) (lf 3408159)) (node (node (lf 5570224147) (lf 133056342933606) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 12765561280206010400794) (lf 3539279)) (node (lf 51129237069837) (lf 95509714816837451367415836) (lf 128108608643271) (lf 95667175669776)) (node (lf 1417385) (lf 99739700883462732043010058) (lf 134156727763122) (lf 126454441230366))) (node (node (node (lf 5033385995) (lf 16241279043) (lf 5033385995) (lf 5033385995)) (lf 1360113478899384334) (lf 7852466261) (lf 3195179)) (node (lf 47832447000599) (lf 101717107957927) (lf 68725718605909) (lf 3375457)) (node (lf 8117414157133615890572) (lf 630857) (lf 1925227) (lf 86871619387416)) (node (lf 127005875314855) (lf 7315529805) (lf 2007257) (lf 917539))) (node (node (node (lf 43433863667727) (lf 126458199326806) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446957) (lf 5973401671) (lf 3391803)) (node (lf 48932092846103) (lf 101717107974297) (lf 53332287299617) (lf 3457387)) (node (lf 53328528793629) (lf 13893181639) (lf 68727060930667) (lf 133051108442136)) (node (lf 12416524455) (lf 44535523139599) (lf 3162371) (lf 133052584837166))) (node (node (node (lf 82209907429036952849055752) (lf 15704342624) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 92487031319405306755432466) (lf 53332287348761) (lf 3227973)) (node (lf 32437673615371) (lf 102816351084699) (lf 827491) (lf 3211639)) (node (lf 88521357631641) (lf 14027399367) (lf 1657386792527724592) (lf 128653330300956)) (node (lf 90068884532266470469812234) (lf 62128917192783) (lf 3522833) (lf 12482773050)))) (node (node (node (node (lf 891803995751956616) (lf 15704342592) (lf 891803995751956616) (lf 891803995751956616)) (lf 15906218155) (lf 133605092925651) (lf 3522847)) (node (node (lf 82814444134824463330082835) (lf 15704490090) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170901) (lf 121510733439131) (lf 3342675)) (node (lf 85837127663781805736280076) (lf 103915929829532) (lf 127558852821190) (lf 9664225296)) (node (lf 1876141) (lf 129206509478091) (lf 13724904574675183108148) (lf 10604216350))) (node (node (node (lf 24740957921293) (lf 13825212494) (lf 24740957921293) (lf 24740957921293)) (lf 96768768688294) (lf 14564368595) (lf 3359023)) (node (lf 10671562903) (lf 101167352135846) (lf 68725987057741) (lf 3514795)) (node (lf 1288047087694594070) (lf 1745097) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 15503581351) (lf 14027432139) (lf 16443449529) (lf 102266258800686))) (node (node (node (lf 13892722831) (lf 14362312790) (lf 13892722831) (lf 13892722831)) (lf 97318524526737) (lf 5839052823) (lf 3277117)) (node (lf 84628054252200188107210760) (lf 12416639129) (lf 1585320401054597152) (lf 3342701)) (node (lf 35736342749201) (lf 127008023109831) (lf 68726792478765) (lf 95667980976156)) (node (lf 11879653513) (lf 1504246261309030414) (lf 3260675) (lf 12214362166))) (node (node (node (lf 114910844559497) (lf 15435874405) (lf 114910844559497) (lf 114910844559497)) (lf 133603213631667) (lf 14564384981) (lf 3162439)) (node (lf 50031738707979) (lf 102816283967642) (lf 1876195) (lf 3187075)) (node (lf 88521290514584) (lf 14564335817) (lf 7852679251) (lf 10603487262)) (node (lf 129205167055019) (lf 62128917192777) (lf 3326229) (lf 119859250413626))))) (node (node (node (node (node (lf 1161964990027153418) (lf 128655343566906) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 3288703019) (lf 114912791199888) (lf 3244315)) (node (node (lf 7674638256168252850316) (lf 1876080) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3825639475) (lf 14564368537) (lf 3244363)) (node (lf 120409073885339) (lf 68723839311931) (lf 7047274595) (lf 3473789)) (node (lf 417827) (lf 1663051) (lf 7718199347) (lf 10603749406))) (node (node (node (lf 900812294652559497) (lf 14362001475) (lf 900812294652559497) (lf 900812294652559497)) (lf 15906218125) (lf 133055538430163) (lf 3309861)) (node (lf 117108525703317) (lf 3825655859) (lf 120960977551514) (lf 3359067)) (node (lf 121506840682645) (lf 1441187618913452064) (lf 1908841) (lf 15369109520)) (node (lf 56628003282983) (lf 128657491853515) (lf 942167) (lf 548899))) (node (node (node (lf 112161729937549) (lf 13825343566) (lf 112161729937549) (lf 112161729937549)) (lf 1450033) (lf 16443449557) (lf 3162419)) (node (lf 118209782161559) (lf 1515577) (lf 121510733389981) (lf 3342691)) (node (lf 87971601793174) (lf 1630279) (lf 129207851638955) (lf 119856968712216)) (node (lf 7046766631) (lf 15906513101) (lf 134155989614776) (lf 119858445107246))) (node (node (node (lf 13892837519) (lf 128657491050586) (lf 13892837519) (lf 13892837519)) (lf 1466419) (lf 118761685926086) (lf 3440961)) (node (lf 7969822190145161576584) (lf 33539064422427) (lf 106994141352965631956762658) (lf 3482023)) (node (lf 35736342732817) (lf 5973286983) (lf 130307900154029) (lf 113260167282716)) (node (lf 58827831877675) (lf 114363102445710) (lf 3514795) (lf 12214640694)))) (node (node (node (node (lf 1630345) (lf 548928) (lf 1630345) (lf 1630345)) (lf 3288702989) (lf 50033618231379) (lf 3490077)) (node (node (lf 1812111379) (lf 1876092) (lf 1812111379) (lf 1812111379)) (lf 3825639445) (lf 51133398212635) (lf 3408207)) (node (lf 119859250954395) (lf 68723839311925) (lf 6913024071) (lf 83572547584016)) (node (lf 368681) (lf 58829979639883) (lf 133605898215603) (lf 10603986974))) (node (node (node (lf 2885804043) (lf 15435874371) (lf 2885804043) (lf 2885804043)) (lf 26941189316623) (lf 7852433491) (lf 3309863)) (node (lf 17044108140563) (lf 3691405335) (lf 53332555817037) (lf 3539291)) (node (lf 8117288054694580748428) (lf 614467) (lf 15638257865) (lf 133050571571216)) (node (lf 11745435815) (lf 6241755211) (lf 712759) (lf 786467))) (node (node (node (lf 43433863553039) (lf 14362083414) (lf 43433863553039) (lf 43433863553039)) (lf 62126769446959) (lf 9003002018649834406036) (lf 3522871)) (node (lf 14429905047) (lf 35737953542169) (lf 121510263619740) (lf 3342697)) (node (lf 1318945) (lf 12027736550504451858498) (lf 1062978719843958954) (lf 126454038577176)) (node (lf 7046897705) (lf 15906480269) (lf 1711436585662906428) (lf 126455514972206))) (node (node (node (lf 26940249612303) (lf 827488) (lf 26940249612303) (lf 26940249612303)) (lf 63225878470707) (lf 1777753) (lf 3547567)) (node (lf 50031738724379) (lf 1414162721943142426) (lf 133056343867619) (lf 3309941)) (node (lf 53328528744465) (lf 7047094345) (lf 62129454063665) (lf 10469810204)) (node (lf 58827831861259) (lf 62127843434573) (lf 3244303) (lf 12214730806)))) (node (node (node (node (lf 1368215) (lf 786496) (lf 1368215) (lf 1368215)) (lf 11879686315) (lf 63228026183699) (lf 3440927)) (node (node (lf 3422773267) (lf 15436054630) (lf 3422773267) (lf 3422773267)) (lf 7852171285) (lf 1558296054712647706) (lf 3342673)) (node (lf 51131384569883) (lf 103916399665309) (lf 128108608643239) (lf 100065222246416)) (node (lf 1482921) (lf 99740291179273090748661770) (lf 133605831098546) (lf 128653464518686))) (node (node (node (lf 5033517067) (lf 1015875) (lf 5033517067) (lf 5033517067)) (lf 1360112928808026126) (lf 5973385237) (lf 3244331)) (node (lf 47830836371475) (lf 101717107957911) (lf 68725718605853) (lf 3408225)) (node (lf 1302559) (lf 696393) (lf 59930564976683) (lf 10200834072)) (node (lf 15503532199) (lf 5436448781) (lf 2007225) (lf 16241279011))) (node (node (node (lf 9961593105863934074890) (lf 128657222615126) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 35737416572945) (lf 5973401623) (lf 3473723)) (node (lf 84626873552489231146975240) (lf 12416639157) (lf 1585320401323098192) (lf 3506539)) (node (lf 18144022437905) (lf 127008023060679) (lf 62129722712141) (lf 10201563160)) (node (lf 11342766217) (lf 43435743043599) (lf 3187075) (lf 11677958190))) (node (node (node (lf 114910844559501) (lf 917600) (lf 114910844559501) (lf 114910844559501)) (lf 102816619602099) (lf 53332287332377) (lf 3260741)) (node (lf 50029859659787) (lf 103366643826858) (lf 860261) (lf 3252619)) (node (lf 88521357631633) (lf 14564270279) (lf 1657386792259289136) (lf 10469900316)) (node (lf 102816082665643) (lf 53331750412305) (lf 3424531) (lf 12482797626)))) (node (node (node (node (lf 40133852274697) (lf 917568) (lf 40133852274697) (lf 40133852274697)) (lf 12685025453) (lf 133605361361107) (lf 3178789)) (node (node (lf 29138736029715) (lf 16241279088) (lf 29138736029715) (lf 29138736029715)) (lf 16443154611) (lf 121510733373595) (lf 3359063)) (node (lf 88521223397525) (lf 35738222010417) (lf 127558852821158) (lf 113259361976336)) (node (lf 1876149) (lf 129207314784459) (lf 16443662549) (lf 11677319203))) (node (node (node (lf 9887797121271134789642) (lf 13825253454) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 792729753094504590) (lf 14832804051) (lf 3408175)) (node (lf 100615985504407) (lf 101167352135830) (lf 53332555702301) (lf 3539297)) (node (lf 1288047087694594062) (lf 1876169) (lf 1630362445917274154) (lf 10201071640)) (node (lf 15503646887) (lf 14832738507) (lf 1908953) (lf 11677466670))) (node (node (node (lf 96217938927759) (lf 14630518874) (lf 96217938927759) (lf 96217938927759)) (lf 97318524493969) (lf 12617969311018801217558) (lf 3326269)) (node (lf 84122774184073) (lf 12416622745) (lf 12986944727638820388896) (lf 3285391)) (node (lf 53328528793617) (lf 14430101703) (lf 68727060930637) (lf 100066027552796)) (node (lf 15637815465) (lf 1504245711217672206) (lf 3293443) (lf 113261912113206))) (node (node (node (lf 114910844690577) (lf 15436914790) (lf 114910844690577) (lf 114910844690577)) (lf 102266796671155) (lf 119311441764505) (lf 3211591)) (node (lf 85231410240267290920763402) (lf 1548349) (lf 1908965) (lf 3219847)) (node (lf 88521290481808) (lf 15638077641) (lf 7852679219) (lf 95668115193886)) (node (lf 102266259734699) (lf 62128917192721) (lf 3162391) (lf 12483035194))))) (node (node (node (node (node (lf 1171593) (lf 12483166266) (lf 1171593) (lf 1171593)) (lf 4094009387) (lf 114912791167120) (lf 3277083)) (node (node (lf 7674638256168252850312) (lf 16241279077) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094074931) (lf 14564270233) (lf 3293515)) (node (lf 120409073901723) (lf 68723570860085) (lf 57731273482279) (lf 3506557)) (node (lf 811043) (lf 50033081294923) (lf 134706483716307) (lf 113260301500446))) (node (node (node (lf 1006739467) (lf 14630469699) (lf 1006739467) (lf 1006739467)) (lf 8707709976289488486540) (lf 133055538446547) (lf 3326245)) (node (lf 116560313385109) (lf 3825655847) (lf 120410617757850) (lf 3391835)) (node (lf 121508719763613) (lf 1441187618913386528) (lf 62129454243913) (lf 126453501706256)) (node (lf 56628540203047) (lf 128657491869899) (lf 942135) (lf 13825064995))) (node (node (node (lf 1171471) (lf 133054732320846) (lf 1171471) (lf 1171471)) (lf 35737416622125) (lf 16443482325) (lf 3309875)) (node (lf 12282224791) (lf 35737953558581) (lf 121510666338508) (lf 3178857)) (node (lf 87971601793166) (lf 47834058006599) (lf 129758144512202) (lf 10201333784)) (node (lf 3825606697) (lf 14027432077) (lf 68726792364093) (lf 11677728814))) (node (node (node (lf 13892968591) (lf 14630649946) (lf 13892968591) (lf 13892968591)) (lf 32439284441139) (lf 118761685926038) (lf 3473729)) (node (lf 1269787) (lf 1414163272303001642) (lf 106994141370980030466244642) (lf 3506545)) (node (lf 53328528777233) (lf 7047028807) (lf 130307833233580) (lf 117658213859356)) (node (lf 32438747488267) (lf 113813011087502) (lf 3547567) (lf 15369420854)))) (node (node (node (node (lf 1237135) (lf 13825065024) (lf 1237135) (lf 1237135)) (lf 7315267629) (lf 63228026200147) (lf 3522845)) (node (node (lf 1812127763) (lf 128658296356966) (lf 1812127763) (lf 1812127763)) (lf 7852204085) (lf 50033349713947) (lf 3457359)) (node (lf 119859250970779) (lf 68723839311917) (lf 6913024039) (lf 85771570872336)) (node (lf 434217) (lf 50033081278475) (lf 134156727894226) (lf 10604027934))) (node (node (node (lf 5033287691) (lf 15704342595) (lf 5033287691) (lf 5033287691)) (lf 1360113478899417126) (lf 5704933397) (lf 3326247)) (node (lf 30238650343447) (lf 3691307031) (lf 68725987057755) (lf 3244381)) (node (lf 8117414157133615939724) (lf 680003) (lf 15638257833) (lf 9664692240)) (node (lf 127005338443943) (lf 7315497035) (lf 1684408939645157430) (lf 15435874339))) (node (node (node (lf 25840603750411) (lf 14362124374) (lf 25840603750411) (lf 25840603750411)) (lf 62125695688721) (lf 1761367) (lf 3211577)) (node (lf 963870386419859607) (lf 35737953443865) (lf 53332555800657) (lf 3359083)) (node (lf 18144022470681) (lf 118211393167559) (lf 129207784521898) (lf 128653061865496)) (node (lf 7046766601) (lf 8707854109071898132620) (lf 1711436585126035516) (lf 128654538260526))) (node (node (node (lf 82209907429036952849072140) (lf 1876064) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225878437907) (lf 53332287348821) (lf 3178821)) (node (lf 32437673615379) (lf 103916399648939) (lf 133056612303075) (lf 3342709)) (node (lf 53330676293657) (lf 7047159881) (lf 1657386792527921232) (lf 15369207836)) (node (lf 90067113590792198824411146) (lf 53331750412361) (lf 3457297) (lf 133053121708086)))) (node (node (node (node (lf 1630359) (lf 1876032) (lf 1630359) (lf 1630359)) (lf 12684992683) (lf 102158438002440724053245970) (lf 3473695)) (node (node (lf 5570256915) (lf 15704391786) (lf 5570256915) (lf 5570256915)) (lf 12416622771) (lf 1558296054712582170) (lf 3162451)) (node (lf 51131384569877) (lf 103916399599773) (lf 128108608413863) (lf 102264245534736)) (node (lf 1876137) (lf 99740291233316286277107722) (lf 2007157) (lf 10604118046))) (node (node (node (lf 1155085) (lf 117661569302606) (lf 1155085) (lf 1155085)) (lf 97318524510351) (lf 7852499029) (lf 3309867)) (node (lf 47832447049751) (lf 101717107859607) (lf 68725987057749) (lf 3473761)) (node (lf 18144022454287) (lf 11953940565911115726914) (lf 58830516477995) (lf 95667712540696)) (node (lf 12282355879) (lf 7315628109) (lf 16443580633) (lf 1015843))) (node (node (node (lf 10671497359) (lf 14362214486) (lf 10671497359) (lf 10671497359)) (lf 62126769446953) (lf 5839151175) (lf 3506491)) (node (lf 84628054144109948558278664) (lf 101717107875993) (lf 1585320401323098144) (lf 3539307)) (node (lf 35736342749209) (lf 14430052551) (lf 62129722712109) (lf 86871887822876)) (node (lf 15637749927) (lf 1504246261309063238) (lf 3195139) (lf 102266795671606))) (node (node (node (lf 97317584773257) (lf 16241279072) (lf 97317584773257) (lf 97317584773257)) (lf 133602945179827) (lf 53332287234073) (lf 3293509)) (node (lf 50031738740763) (lf 103366643826842) (lf 893029) (lf 3342711)) (node (lf 88521357598865) (lf 15638012103) (lf 1990771) (lf 133051376877596)) (node (lf 129204361732267) (lf 62127843434513) (lf 3178773) (lf 113262180548666)))) (node (node (node (node (lf 10268844169) (lf 16241279040) (lf 10268844169) (lf 10268844169)) (lf 15906250925) (lf 133605361377491) (lf 3195173)) (node (node (lf 10182981059645284720658) (lf 1015920) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12685090997) (lf 120410684874907) (lf 3178841)) (node (lf 121506840682651) (lf 35738221944865) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 125356406571176) (lf 129207314800843) (lf 16443662517) (lf 12214255651))) (node (node (node (lf 95118293082253) (lf 15369617486) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688270) (lf 16443416787) (lf 3457327)) (node (lf 118208171548823) (lf 828762948696850582) (lf 68725987057693) (lf 3162467)) (node (lf 1288047087694561294) (lf 1745101) (lf 1630361895557480490) (lf 10201096216)) (node (lf 1384489) (lf 15906480331) (lf 1908921) (lf 11677491246))) (node (node (node (lf 113810124972175) (lf 14630559834) (lf 113810124972175) (lf 113810124972175)) (lf 97318457409680) (lf 119311441748167) (lf 3350935)) (node (lf 7969714099905612644488) (lf 12416524441) (lf 1859683) (lf 3375473)) (node (lf 53330676293663) (lf 15503843527) (lf 68727060930605) (lf 102265050841116)) (node (lf 15637881001) (lf 114363102478534) (lf 3326211) (lf 117659958689846))) (node (node (node (lf 6493974569610265067656) (lf 15704342629) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133053122248883) (lf 14564384969) (lf 3342663)) (node (lf 85232590957988797898440714) (lf 35738222026805) (lf 1941733) (lf 3375485)) (node (lf 88521156264080) (lf 15638143177) (lf 64329148424243) (lf 100066161770526)) (node (lf 128654538801323) (lf 101553310987325458780586000) (lf 3211543) (lf 12483076154))))) (node (node (node (node (node (lf 1237129) (lf 133053390143546) (lf 1237129) (lf 1237129)) (lf 7315234859) (lf 114912656949392) (lf 3375389)) (node (node (lf 7674638256168252833928) (lf 16242221170) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852171315) (lf 977398781112287384) (lf 3342667)) (node (lf 102265185861787) (lf 68723570860077) (lf 7047274567) (lf 3539325)) (node (lf 368675) (lf 58829174317131) (lf 134706483716275) (lf 117658348077086))) (node (node (node (lf 5033271307) (lf 786499) (lf 5033271307) (lf 5033271307)) (lf 1433647) (lf 1744981) (lf 3162407)) (node (lf 116560313417877) (lf 3825655831) (lf 1810525) (lf 3473755)) (node (lf 121506572181645) (lf 1441187618644951072) (lf 62129454243881) (lf 128652524994576)) (node (lf 10847144912192706764834) (lf 1679437) (lf 843863) (lf 14362001443))) (node (node (node (lf 25840603766799) (lf 13825441870) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622121) (lf 14832803989) (lf 3326259)) (node (lf 14429708439) (lf 35737953558569) (lf 121510666338460) (lf 3211625)) (node (lf 87971601760398) (lf 56630151028807) (lf 129758144512170) (lf 10201374744)) (node (lf 3288670217) (lf 15906611405) (lf 1711436585663037532) (lf 11677769774))) (node (node (node (lf 113811198828687) (lf 133055537627226) (lf 113811198828687) (lf 113811198828687)) (lf 63225878454323) (lf 118761685827734) (lf 3506497)) (node (lf 32437673631771) (lf 1414163272303001626) (lf 133606435250403) (lf 3539313)) (node (lf 53330676293661) (lf 4899528713) (lf 130307430383788) (lf 119857237147676)) (node (lf 58827831894059) (lf 1712209) (lf 3383707) (lf 126456051843126)))) (node (node (node (node (lf 1368207) (lf 14362001472) (lf 1368207) (lf 1368207)) (lf 7315365933) (lf 63228026216531) (lf 3359007)) (node (node (lf 3422740499) (lf 15435956326) (lf 3422740499) (lf 3422740499)) (lf 4094074901) (lf 1558296054712647754) (lf 3490127)) (node (lf 1286173) (lf 68723839311901) (lf 6912794663) (lf 86871082516496)) (node (lf 10773348927599370633250) (lf 58829174300683) (lf 134156727894194) (lf 15369224222))) (node (node (node (lf 2885902347) (lf 917571) (lf 2885902347) (lf 2885902347)) (lf 1360113478899417102) (lf 6241853525) (lf 3162411)) (node (lf 47830836387863) (lf 11437233557518980268054) (lf 53332555816989) (lf 3318163)) (node (lf 8117414155484147122316) (lf 811075) (lf 1049465172316979368) (lf 85772107743256)) (node (lf 12282306727) (lf 6241787981) (lf 2007273) (lf 15704342563))) (node (node (node (lf 43432789794827) (lf 15369683030) (lf 43432789794827) (lf 43432789794827)) (lf 35737416605713) (lf 5973401683) (lf 3359035)) (node (lf 1253401) (lf 11511025036863824265240) (lf 53332555735073) (lf 3391851)) (node (lf 35736342749213) (lf 127007486189767) (lf 1941613) (lf 10201464856)) (node (lf 11879653543) (lf 1695823) (lf 14020088509751603462204) (lf 11677859886))) (node (node (node (lf 82209907429036952849072136) (lf 15435874400) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 92487031301390908245950482) (lf 53332287348809) (lf 3195205)) (node (lf 50029859659795) (lf 103916399583387) (lf 1876069) (lf 3162487)) (node (lf 53330676293649) (lf 7047028745) (lf 1657386792527921200) (lf 126454307012636)) (node (lf 90068884478223274941366282) (lf 62127843434569) (lf 3490065) (lf 12214829110)))) (node (node (node (node (lf 1630375) (lf 15435874368) (lf 1630375) (lf 1630375)) (lf 11611234445) (lf 120410953392339) (lf 3490079)) (node (node (lf 5570453523) (lf 133056611369066) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 1558295504352788506) (lf 3277139)) (node (lf 85837127663781805736280084) (lf 103916332548268) (lf 127008828350631) (lf 9664200720)) (node (lf 1482925) (lf 120410416455883) (lf 68727329415221) (lf 133051511095326))) (node (node (node (lf 15944059559947) (lf 119860592590926) (lf 15944059559947) (lf 15944059559947)) (lf 792729753094504590) (lf 7852433429) (lf 3326251)) (node (lf 10256777044238889312274) (lf 828762948696850582) (lf 53332555767837) (lf 3490145)) (node (lf 17044242358287) (lf 1679561) (lf 1630362445917470794) (lf 100065759117336)) (node (lf 127005875364007) (lf 7315496973) (lf 16443580601) (lf 100067235512366))) (node (node (node (lf 11745239183) (lf 133055269191766) (lf 11745239183) (lf 11745239183)) (lf 62126769446929) (lf 5839151127) (lf 3522875)) (node (lf 84628054252200188107210772) (lf 12416639145) (lf 1585320401323032608) (lf 3244397)) (node (lf 53328528793625) (lf 15503794375) (lf 68726792478797) (lf 10469269532)) (node (lf 12416589993) (lf 1504246261309063182) (lf 3227907) (lf 12214337590))) (node (node (node (lf 114909770817673) (lf 1015904) (lf 114909770817673) (lf 114909770817673)) (lf 133603213615283) (lf 12691760790363645214744) (lf 3342661)) (node (lf 50031738707987) (lf 103366643761306) (lf 958565) (lf 3449251)) (node (lf 88521223381137) (lf 13490512009) (lf 7852679267) (lf 10469998620)) (node (lf 129205167038635) (lf 62128917192781) (lf 3277077) (lf 117660227125306)))) (node (node (node (node (lf 13490135177) (lf 1015872) (lf 13490135177) (lf 13490135177)) (lf 12684992653) (lf 119861130461395) (lf 3227941)) (node (node (lf 10182981059645553156114) (lf 16241361010) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 9002857885867424759956) (lf 120960977617098) (lf 3211609)) (node (lf 86322065875085) (lf 35737953509409) (lf 127558852591782) (lf 119856431841296)) (node (lf 1368103) (lf 119860593524939) (lf 1103514964915290292) (lf 12482723875))) (node (node (node (lf 112710479126669) (lf 126457662455886) (lf 112710479126669) (lf 112710479126669)) (lf 96768768655502) (lf 14295916693) (lf 3506479)) (node (lf 12282175639) (lf 101167352037526) (lf 105180088500219139439820828) (lf 3195235)) (node (lf 88521357615255) (lf 1876173) (lf 130307900334283) (lf 113259898847256)) (node (lf 3288670247) (lf 13758980237) (lf 1777849) (lf 113261375242286))) (node (node (node (lf 113811198713999) (lf 15369715802) (lf 113811198713999) (lf 113811198713999)) (lf 97318457376912) (lf 119311441748119) (lf 3375425)) (node (lf 7969822190145161576596) (lf 833265998702641304) (lf 63229100089443) (lf 3408241)) (node (lf 35736342732825) (lf 15503909063) (lf 110016382146554406048989228) (lf 10469507100)) (node (lf 1400875) (lf 936862535504150670) (lf 3350935) (lf 119858981978166))) (node (node (node (lf 7674566190327676371080) (lf 15705350250) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133053390684339) (lf 119311441666201) (lf 3162443)) (node (lf 102815008792731) (lf 35738222026797) (lf 2007269) (lf 3391869)) (node (lf 319523) (lf 15638012041) (lf 7718330451) (lf 102265185058846)) (node (lf 128655344107691) (lf 114912858316945) (lf 3424537) (lf 15369453626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1582450c41d08c5 0x95c3dd48a389ea 0x92c38b48a5849a 0xf52452c8a50e22) (w 0xde41a048a787e2 0x22ae06084669153 0x183a456c047045d 0x22c632f88af8e12)) (q (w 0x1c2432f48b38272 0x22de4588324916b 0xf8245cc0f50271 0x22f602f88bb87fe) (w 0xc9c45fc5e50cd1 0xc9c2f186669183 0x3d43fd48c38c2e 0x231e2738518918b))) (q (q (w 0xf8c464c00d08cd 0x11fe23f83409197 0x1362466c7090c71 0x22bc35848cf82ba) (w 0x193a469c13d11a3 0x2356358864f8e12 0x235e44783fb0e49 0x23663ca83fb0e1d)) (q (w 0x63c33a86af0c45 0xf8a46ec33511b7 0x22d431c48df801e 0x238e1ce849e91c3) (w 0x22a2472c2c30575 0x23a61f188e78772 0xd02475c7090db9 0x1862476c3ff0802)))) (q (q (q (w 0x1bcc36b46198bca 0x158619a85610ce2 0x9022f7c6b90bdd 0x69411648ef83f2) (w 0x23ce0ef82f691e3 0x151247ac2790575 0x1b7247bc49f0b0a 0x92c19348f9919a)) (q (w 0x2194257877291f7 0x18f4371861491fb 0x2406180877291ff 0xb02481c0a90575) (w 0x169c4004905833e 0xfec0b584d8920f 0x242e07a813a9213 0x23a41f2490d82ba))) (q (q (w 0x243e0f3822e91d3 0x24460ae81590e41 0x190a489c1b90a3d 0x63c137861b0df2) (w 0x245606481488c87 0x106423284430b19 0x24661818320922f 0x4f248dc8ff0275)) (q (w 0x9ea48ec157015a 0x193c32f491f852a 0x1d8c1ce87709243 0x18f411849238ece) (w 0x249609e86150bc2 0x19c2473c43911cd 0x12fc19a86ad0de6 0x1ab60db851a897f))))) (q (q (q (q (w 0x249e19288b10279 0x24a637f87010d65 0x1f04495c0bd0285 0x179c37e492d8ef6) (w 0x24c62d587d6925f 0x24ce3f785ab10b1 0x199c49ac6b90d6d 0x1a3249cc4d7126f)) (q (w 0x16ac3b2468d8dc6 0x179c31c82309277 0x24f619286398cbe 0x1ac42f3868907b1) (w 0x1a3e35c868e927f 0x8c41ec89418c7e 0x24be497860e9287 0x19824a2c8d109ad))) (q (q (w 0xc924a3c6ff0e02 0x252635b85e30cce 0x1ac44a5c7090d45 0x253e2f18654929b) (w 0x18444a8c7010ca1 0x253e4a786a892a7 0x1f7a4aac94b0df9 0x204a4abc8490b56)) (q (w 0x177c33b4959864a 0xf724adc625066a 0x168c3c3495d86b2 0x11fe23d847e92bf) (w 0x192231ec5e10c79 0x98c17346498e12 0x1a6e384869a92c3 0x1b9a307c8eb0c1d)))) (q (q (q (w 0x19a44b1c5730bca 0x24c6498880e8cd3 0x25963be85ab0f0d 0xb024b3c5e50c81) (w 0x1a6c3584969836e 0x25b638086fe92d7 0x187230bc5e30c2d 0x25be0c7864d0df6)) (q (w 0x6724b8c2d90575 0x19b419a4973909e 0x25de445819c92eb 0x177e0c785df0c49) (w 0xa2e19a828b11b5 0x13e4312c4ff0b1d 0x25e646686b091b7 0x20724bdc1f90a91))) (q (q (w 0x1f824bec80f0b46 0x135c425897f8b56 0xc9433385e30d6e 0x139c2a345e39262) (w 0x260e0db823e9303 0x1ac44c2c7090d11 0x262638086a4930f 0x18524c5c34d07c5)) (q (w 0x4f41ec898d8d1a 0x26460db851e931f 0x1dda4c9c1b70481 0x1dba4cac3030602) (w 0x201a4cbc8010602 0x1f4a4ccc7750602 0x4f24cdc759061e 0x25bc167499d9186)))))) (q (q (q (q (q (w 0x267e14c80a692df 0x26863b480e910b5 0x268e2d385a110ad 0xf941bc83b9080d) (w 0x178437049a587c6 0x216a4d4c573134f 0x26ae3b488770966 0x26b619c833d080d)) (q (w 0xf8a4d7c7090d99 0x92419349b186ba 0x26d631c83269367 0xf944dbc3b90745) (w 0x23ac36649b987c6 0x26f629c856f1377 0x26fe05e81710285 0xe824e0c8b50d99))) (q (q (w 0x270e25084a50776 0xc8a4e2c35b0031 0xf9c1f149c7928e 0xa5414e82f49393) (w 0xc8c49082e69397 0x273e37c85d0939b 0x27460c780030c36 0x1c7a4e9c1e103d2)) (q (w 0xc924eac10500aa 0xada4ebc22f11c2 0x174400142b784c6 0x1b3429d45d18ba6) (w 0x1b364b686de8ba7 0xf8a2e9c5e70ba5 0x18f411649d9802a 0x84c0ff49db8ca6)))) (q (q (q (w 0x1944380863a83ff 0x277649083228ca3 0x1f524efc92105d1 0x41425049e18592) (w 0x17962f2865693c7 0x1bf2275c4f909d5 0x18c0a346578c9e 0x77c2a7854693cb)) (q (w 0xc3c40949e78b92 0x27ae2a785c893d3 0x1a224f6c39d07c9 0x27be2b988eb91d6) (w 0x9022f0c5e10cc9 0x5c11f49f183be 0x27d60fc823c93e7 0x7660e781d91389))) (q (q (w 0xc9c2f0c5e10dc1 0x2716022822e8dc3 0x194c4fbc6e30da1 0x86c11e49f98a7a) (w 0x73c11e49fb842a 0x9ae13582e693fb 0x1b3a4ffc1e70a75 0x23e411746cf8e02)) (q (w 0x19b437c869491f3 0x19fe37c867e8d2b 0x280619a83910cda 0x280e3e782490e51) (w 0x280a502c2270496 0x15442e64a03914a 0x28261a68466940f 0x15c2505c41d0949))))) (q (q (q (q (w 0xd641f24a0d8aa2 0x2846184875e941f 0x4c509c01708d1 0x285e2208340942b) (w 0x203250cc06707c1 0x65c1304a1b80c6 0x239e4738466943b 0xd0250fc35b08d1)) (q (w 0x64412e4a218876 0x23e42b8425d84be 0x288e03383e484bf 0x1732320c9630c81) (w 0x19b22f3c5e70dfa 0x258e19a8003139e 0x9a6132826913a1 0xbe24e7c2790581))) (q (q (w 0xb2439a4a2584f2 0x13e42744a278f6e 0x25264a484d489d3 0x131e263833d0991) (w 0x1b92264c3fb09b1 0x10742324a298d72 0x22ae23f88aa9457 0x1284516c4450b19)) (q (w 0xdcc2324a2f8836 0x11c3894a3188d2 0xf041e480809467 0x28de46884d4946b) (w 0x28e625283bb0941 0x164a51dc0af0271 0x1c043084a3d84f2 0xe141c68962947f)))) (q (q (q (w 0xdec1b8851e9483 0x29164a982e89487 0x127a523c0e71476 0xc3c19143a18742) (w 0x123c2f386a29493 0xf5c4c384d28bcf 0x154429b4a4b87e2 0x293e22984d4949b)) (q (w 0x29463eb83030fdd 0x22e4352ca3f0d49 0x258a51fc0f5092a 0x1a9a529c4110816) (w 0x1b4624786d10dc6 0x136252ac38b0a7a 0x296609d8a5791a2 0xe7a52dc0e70271))) (q (q (w 0x20a52ec341082e 0x11a2002c087000a 0x12b424a4a5f86b2 0x27f64fe824094c3) (w 0x124c531c94d09a9 0x299e0ba814694cb 0x28a435b4a6980ba 0x29ae1cb88ba9453)) (q (w 0x11da536c2790b1d 0x1c0433083230596 0x63c18585cd0dfe 0x1abc37d86230d3e) (w 0x29be19a86750cde 0x29c629283f90ad9 0xc9a539c0ff0289 0x1eec12a856f0396))))))) (q (q (q (q (q (q (w 0x256a53ac6dd0cbe 0x29d426a818f0862 0x1ac43e3879b0f7a 0x29ca4adc3f907ee) (w 0x52c0ae877b00ba 0x1f4c4ad85c694e7 0xa34191495b8dfa 0x1bf432f830b0b9e)) (q (w 0x29d608081448b9f 0x1f4c26b85cf12b5 0x1f0a2e7c6b10f76 0x5743dd495b883a) (w 0x13644c383d494ef 0x29ee0b787ba94f3 0x16a43db4a7d8e22 0x4e2540c7cb14ff))) (q (q (w 0xfc42b64a8394ae 0x2a1e2d387c0950b 0x1352544c1570e69 0x169c3e54a8b8d66) (w 0x2a3e0b687ba951b 0xb560d782d5057d 0x146a33bc6770669 0x2a4e28c8a91802e)) (q (w 0x139c54ac59b0b19 0x159c0c8852e952f 0x164423282b30b86 0x1f2419e859b08f2) (w 0x2a6e4a385cc9533 0x2a0254ec3e709ad 0xc0c3dd4a999532 0x1f2c54c8a86953f)))) (q (q (q (w 0x2a8632b85cc9533 0x2922551c8d10271 0x192a552c6bb117e 0x54232464b8cd6) (w 0xf9c1ee4aa788c6 0x1cd416c85c29553 0xf8400883dc9557 0xd6c00683e4955b)) (q (w 0x2a9426a4aaf943e 0x2ac618482e6954b 0x134a559ca8d0f81 0x1ee255ac56d1452) (w 0x2a5c54c4ab785e6 0x90c0418710952f 0x1ae022806b0296 0x1c4454cc05d0ef5))) (q (q (w 0x2aee07a8a829573 0x32439a877b02ae 0x11a423584810152 0xafa55ec7b908c6) (w 0x2b0600b8abf802a 0x1efc1f882d7157a 0x9e40ce8aad150e 0x1f3c3e48a8104ea)) (q (w 0x74c0434abd8f96 0x67416b82b9114a 0x15c40a582430b3a 0x2ab43df83f109ae) (w 0x1c0435986df14fe 0x16442ca85c70dfe 0xf0c1de854f157a 0x1f2c3e783cb0ac6))))) (q (q (q (q (w 0x2a5c1a087d3095a 0xfc42b841d38f92 0x2b0e00982ba957b 0x74c3e24ac58572) (w 0x74c24f87c283a7 0x2a5c1a083c7077a 0x14b454941d38f92 0x16342c9829b033a)) (q (w 0xd042b181d309ce 0xb920e9c7c9152e 0x77c3dd83031542 0x162c13c854d0f72) (w 0x2a5e0e9854f04c6 0x124c550c94d09ad 0x1dea563c0f502ba 0x1acc06484d702ba))) (q (q (w 0xaec37f8701083e 0x12242ca85b30b8e 0x2ada564c7bb095a 0x2aaa55bc2fb0606) (w 0x15b4235816d0a46 0x1acc36f84d309ae 0x2adc2e686ff0e02 0x1eec564858f0a82)) (q (w 0x2ab43df83f1152e 0xf0c3e984ad1502 0x1f3c0e9854f067a 0xd0420c8a868a83) (w 0x74c3e485410dff 0x1bfa2a0c7c50f96 0x74c3e48541077a 0x2d409c45418f96)))) (q (q (q (w 0x1f0c20e8a868dff 0x15063e581d30a82 0xcd435e86f90cd9 0x1af60eb82be8cdb) (w 0x2ad4291835f0a31 0x257425687bf07e2 0x1f0c1de83c30fa6 0x1f2420c841d0682)) (q (w 0x150427381d30a9e 0x2a5e21e841e9503 0x179c10c83830a99 0xcf418185671557) (w 0x163c13c841f0f72 0x122425687bb152e 0x1edc204854f0f92 0xb02564c7c10b56))) (q (q (w 0x6ec13c8521002a 0xef42b1854d03f6 0x2b2e273841b0682 0x2b2c3e18ac90fa5) (w 0x2a043e085ab0f6e 0x150427381d30f92 0x10c45374a818f9e 0x171c1b682510392)) (q (w 0x1b94382856d0ae2 0x29be26b86b70d72 0x2f4564c055028d 0x5bc3bd87350e22) (w 0x2b360a5815d02da 0x1efc1f887bb14de 0xe9c1de83c312ba 0x1ef43e084190682)))))) (q (q (q (q (q (w 0x153c3e487c70f36 0x29be256854103a6 0x1ee40ce83031555 0x170c13c82750a5a) (w 0xb6454b87bb0b1e 0x16ac23887b70e6a 0x12242568a6f089a 0x74c204854f0f92)) (q (w 0x29be235854109ce 0x1f04555c5ab0f6d 0x74c3e4841d1596 0x29bc3e941d38a82) (w 0x74c3e187cf1502 0x6c428d41d38f8a 0x9d42c745418a5a 0x19c419a4a6f8b3a))) (q (q (w 0x2a062918a928ce3 0xb92565c35d0a41 0xe645574a9f953e 0x2a26544877a959f) (w 0xaf253fc0cb14fd 0x1522568c5910b72 0x2a7c45381df0706 0x1ae438486550d12)) (q (w 0x12b426986b70d62 0x2b4413187d307e2 0x11a41a189cf0f72 0x16a43db8a150196) (w 0x11ac3df87cb03a6 0x1f241a08acf154e 0x29243dd46898f9e 0x285406582bf0586)))) (q (q (q (w 0x5843e585a90f6e 0x199c55384810e6a 0x11ac26986b70d72 0x2abc3df8aa707e2) (w 0x129c26187590fa6 0x1a243e1839b093e 0x1f143e787c90682 0x1ade2dc82ba8d13)) (q (w 0x1fa384c0f505d5 0x1a245434a9f803a 0x75429746898f96 0x2b462ca85ca959f) (w 0x2b4e2ce82750b21 0x125256ac5950b8d 0x19d419a4ad781ea 0x2b661cd849e8ceb))) (q (q (w 0x2ae256dc4dd0b19 0x2b2255cc15d02de 0x261c26b4add818e 0x1a5419a4adf87ae) (w 0x24fe49f84d88d2b 0x1aa2570c479154d 0x2b8455946a98d72 0x22d435146898d12)) (q (w 0x112a45ac3230d47 0x2354173444b8146 0x2ace1cf854491ab 0x7ea570c19f0571) (w 0x118a176c2ed042a 0x16bc5494ae386b2 0x1a2634484e70b1a 0xf62572c0490275))))) (q (q (q (q (w 0xb241934ae78686 0x167e27f859e95d3 0x159a297c4fb0a5d 0x13f42b2456789fa) (w 0x7be0c081ee8acb 0xe521a5c3290695 0xcac1c943958656 0xe4619583908727)) (q (w 0x14a20f8c18103e1 0x13dc2cc452989e6 0x9c60c182708b33 0x157a137c18304dd) (w 0xcb420a455f89ea 0x7b60c081ec882b 0x138a0d3c17f034d 0x61427044e3830a))) (q (q (w 0x6160c284e489c3 0x190a16ac0bf05a9 0x6044e944e58306 0x274e1958a408c87) (w 0xa520c32d14a5 0x177400145db8bb6 0x17562ea80028bbb 0xa2ebc5d70005)) (q (w 0x17cc04c40038bb2 0x176630d818e8133 0x63a2f9c61d031d 0x18840c7461b8c3e) (w 0x63e311818e8c3b 0xcd230fc66f0669 0x1bc42d643358ce6 0x188e37a85ac8c43)))) (q (q (q (w 0x18222d6c6ef0b59 0x1bdc2ff46098e02 0x26637b80988bff 0x182a2f6c6e30bd9) (w 0x19ac2f8460b8d72 0x180633586008be3 0x19e2306c66b0c19 0x1be42fd466b8df2)) (q (w 0x189e37c86268bf7 0x16b2317c6f90c5d 0x1bec35f45ad8df2 0x17a637d85e88cdf) (w 0x1a02318c6fb0c61 0x1bec2ea46738df6 0x17ce37d85f28bab 0x175a30fc6fb0c3d))) (q (q (w 0x1bcc30d45d78de6 0x19c637986708c37 0x1872001c6db0005 0x1b6c19a461d8db6) (w 0x19e63578684866b 0x19d22edc6af0bb5 0x19742fc46758d5e 0x18b632e862c8bf3)) (q (w 0x191a31bc65d0c6d 0x197432d46478cba 0x177632e85dc8cb7 0x1382271c32f09c5) (w 0xcbc0c244e1865e 0x138e27884e2830b 0x612270c4f109c1 0x13e4276418589e2)))))))) (q (q (q (q (q (q (q (w 0x19760a68a4689db 0x1a2a340c1bb04f5 0x3ac55846859312 0x1ae6159891e8d5f) (w 0x1afe17386570b91 0x7f236dc2150631 0x1b8e17c82f5042a 0x15c2171c2e30a75)) (q (w 0x1912377c3250bc2 0x67c15f46f18bb6 0x1bd61cb8aac8de7 0x164a37bc43b1459) (w 0x4ea37cc58f087a 0x1c061ed86fb931a 0x1dea48fc0e50289 0x1a9424b4a2d8276))) (q (q (w 0x294e0ef8ab6948f 0x2ac609e80b30bb9 0xc9255bc30d0bbd 0x1252575c8a51336) (w 0x12cc07585cd12aa 0xd144b14aed8612 0xc0c2f0832495df 0x2bce20c8ae295e3)) (q (w 0x293256dc40915b5 0x13745404af593ee 0x1b3c36e8a4d0ada 0x2bde2a8868b130a) (w 0x1b0a57cc4dd0b25 0x173257dc4e30bba 0x24bc09d4afd85f6 0x10242c8492f8b9a)))) (q (q (q (w 0x148c0cf851e95ff 0x1bee37d83d69603 0xfd437d4b038092 0x102457c4b058092) (w 0x144c15c4af984c6 0x239613188e4960f 0x2c2629c80330721 0x1d6418181030f71)) (q (w 0x11a2585ca490646 0x104c4e94b0d86be 0x2c46342848e961f 0x179e2a8838b0bcd) (w 0x1f02351c6a30925 0x1a942494b138b46 0x2c5e2d087ca962b 0x2c6609c88b10645))) (q (q (w 0x2c6e2b688eb07a9 0x159a58ec1390ef5 0x15142a68b1f8432 0x2c8e05484669643) (w 0x1b22481c2631205 0xe742514b258cea 0x2ca624e8aac964f 0x23762ae855b11b9)) (q (w 0x15b2595c96d0b91 0x3942514b2d8aa2 0x127a598c383165f 0xe745904b338706) (w 0x2cd620484649643 0x124a334c669064d 0x4c259bc0e90966 0x442344b39814a))))) (q (q (q (q (w 0x2cf63e4819c9677 0x105259fc1671291 0xe2c24746958d2a 0x24d42694b418812) (w 0x2d1605e84649687 0x123a5a3c409091d 0x139c20485450706 0x19ec1a54b498d12)) (q (w 0xc8a5a5c61f07aa 0x25b42e34b4d82da 0xd0c2048462969f 0x157a5a8c8a7091e) (w 0x1024249455f8dae 0x2d145aac0e516a7 0x1462496c77b125a 0xcdc5594b5786a6))) (q (q (w 0xb4616882ba96b3 0x2d6e1af81bb0a41 0x119a5aec34b07a9 0x2d645a44b5f86be) (w 0x1eea5acc48909ce 0x25457d4b61959a 0x125424785370052 0x26144a589af07ae)) (q (w 0x2bee1c584d30d62 0x19ec20a833316b9 0x25400185d50d2e 0xf5c24a848f0052) (w 0x134c35889851296 0x2d96273854496c7 0xf525b3c0c308cd 0x1a221d7c3af0756)))) (q (q (q (w 0x2da63e483410836 0xf641ea802d0729 0x31c0608a88805b 0x2dae0658b0c9513) (w 0x1b2a5b6c41d154d 0xe6c5b44b6f8bbe 0x2dc649484d496d3 0x24dc26a4b738b96)) (q (w 0x231c1be846296eb 0x1eea5bbc68906a6 0xcdc2b34b79919e 0x2d942a681d30432) (w 0xd5c2904b7b89ce 0x2dfe27381bb16fb 0x2aca59fc301167d 0x2e062738b650776))) (q (q (w 0x25825c1c9450271 0x2e16250859101ca 0x1eec0b18aeb0f75 0x1f32575c7110eb2) (w 0x156c2b64b878aa2 0x2cd25c5c3eb1713 0x9e415c4b358152 0x2cd659a8492971b)) (q (w 0x1bb258acb150271 0xb0c1914b8f8bbe 0x130c26083409723 0x51400681429727) (w 0x15341e38b1e972b 0x168c3e84b1f8a8a 0x186c31981ee972f 0x2e6e0638b5e9733)))))) (q (q (q (q (q (w 0x16ec28f4b9d88d6 0xd7c5af81bb173f 0x1dec2d287b70192 0x2e8e06384669743) (w 0x2e863e88ba1162d 0x1f025d2c1bb0a3d 0x50a5d0cb971742 0x52c3e0877b1512)) (q (w 0xb433f89749513 0x2ea61aa8466974f 0x1732592cb250a51 0x12f418484d71252) (w 0xafc14a827e9757 0x3140dd8bad8582 0x2ec623584d8975f 0x1d625d9c3f10f9d))) (q (q (w 0x7b41b08bab1726 0x1b2c319838f0a52 0x177c30d8a4d0a72 0x72410485970aee) (w 0x15b42b885c70b9a 0x1e6c3e387c90aa2 0x1ad44d386b1135e 0x129c26b86b312da)) (q (w 0xd4c23e8466976b 0x119c0228ae6976f 0x11e41a04ae78292 0x158c0fd4bb988fa) (w 0x14625ddc5450a9a 0x14ac5ab4bbd8a56 0x2efe0658b5e96af 0x1f442d28bc18f6e)))) (q (q (q (w 0x6ec5134bc38f82 0x22fc22e8b0b0a3e 0xe6c35d849f0946 0x16ec5dc8481119e) (w 0x168c3e08bc308d6 0x1f3c3dd83f102ba 0x2e843e287d10f92 0x134a513c7d30f86)) (q (w 0xd025e1c4b508da 0x2c5a242c4850906 0x22a2513c7d1144e 0x1f02454c4410782) (w 0x1f442d185a51782 0xc941218004978b 0x1eec0bc8aeb1336 0xf24261873502ae))) (q (q (w 0x1f0445f8bb90902 0x22a426985a30d76 0x1f443e48bc508d6 0x1f3c1f884a70266) (w 0x289c3e88b170f8a 0xc8a513c7c31742 0x7245924aeb8606 0x2f1e2b6857106da)) (q (w 0x29e25e4c3030649 0x11ac1a1845d1666 0x2ccc0dd851c9667 0x1f043db856d0a46) (w 0x1ad42d185a5134e 0x29dc1f8846b09b2 0x1f445e287cf0aa2 0x2c5c3e987cd09da))))) (q (q (q (q (w 0x2e843e287c30fa2 0x2ed43e74bc5944e 0x1f442808bb314ee 0x1f4458b87d30f9a) (w 0x1f143e18a27178a 0x9f41794a279742 0x1eec4528bc894ef 0x176431781ec9743)) (q (w 0x2f162918518976b 0x3242328b5515cd 0x2cd659a813896ab 0x16842d28bc10f95) (w 0x2e5e3e88b970f82 0x2d564c2894b16a9 0x2f06174894f0925 0x2932578caf10ae5))) (q (q (w 0x15dc29b4bcb935e 0x2c3e2068b0e979b 0x36406a8289013d 0x3243bd80e9026a) (w 0x32458e41358152 0x144c15f4b1d8152 0x25d41b38134979f 0x174423485cb0bee)) (q (w 0x15e420684130006 0x123c1a180290812 0x25b41ea83d714c2 0x1acc30089851296) (w 0x1f1c26986bb0d62 0x1f04256879b0f7a 0x1f442d287b70b46 0x175c319413588d6)))) (q (q (q (w 0xbac2ae81ef081b 0x104c2c1848d0b8e 0xe2c3cd87bd0af2 0xc0c4a445f7871a) (w 0x5cc3dd88a517a3 0x1dec06481431512 0x39407580f50eb2 0x16943db85f70926)) (q (w 0x17943e885a30f82 0x25b4358894b0d76 0x289c25684d30d66 0x15122fbcb9708d6) (w 0x153c15f84690a2e 0x15e424685c7163a 0x1edc2d187c10812 0x2cf2246c3830b4a))) (q (q (w 0xafc15d81b104e6 0x2bf228bc1f70196 0x145c2a482f70a9e 0x1ee4246849301ca) (w 0x1f3c3dd85f702da 0x252c35d86190b7e 0x134c359896d0d62 0xe2c3e6838308d6)) (q (w 0x16943db8bb3026a 0xe9c2408735095a 0x1f442d187c11772 0x4d65138b970f92) (w 0x1f4a246c5c1179d 0x1f4458b87c5026a 0x17de2738a92826b 0x123a35bc6b70b1d))))))) (q (q (q (q (q (q (w 0x151435883831296 0xaec1f8858b09a6 0x11ac25685bf0f9e 0x10240e985a90f6e) (w 0x1f0423e868908be 0x16ec2fb87cb0b4e 0x11f4344895b026a 0x17dc3e585a70f82)) (q (w 0x135a513c1350b76 0x1acc1eb857300d6 0xefc1dc868d134e 0xe0c55986a71312) (w 0x2dec0e98b4907e2 0xf3c273852b0f9e 0x148c3e984ad0912 0x1a241ba846280d7))) (q (q (w 0x9e406582ba9513 0x2cd407a87b915fb 0x18644a58b550ef6 0x2b3426b86bb0d62) (w 0x16f43e787bb07e2 0x1f4c2568a27026a 0x1ac3e585a90f6e 0x1ac3e58a87026a)) (q (w 0x271c2e5406b826a 0x9e40fb82f2938f 0xbec18187b9150f 0x1cd40b689c7179f) (w 0xb5c16c87bb167a 0x2e4415d49c78586 0x9e417a80cb05f6 0x2cd407280f50f72)))) (q (q (q (w 0x252c09a8b550ef6 0xd4c0e98b58966b 0x1edc2d487cb118e 0x22fc30c894b166a) (w 0x2b3426b86bb0d62 0x1f2a59ac135079e 0x2d563e085a70bee 0x1f3c3dd83f1166a)) (q (w 0x289c09a84ad00d6 0x1074544406b8fa6 0x14ac5b48b7a9513 0x2a243e085a70f96) (w 0x119453f87ca9513 0x2d5453fc41d16ee 0x289c03587c31512 0x1ae09a87c50fa6))) (q (q (w 0x289e1f885511569 0x1e6c3de8bb316c5 0x1ac2544c1350aea 0x289c26985031796) (w 0x5b45e84ab587e2 0x22d618188b4966b 0x11345448ab50f9d 0x12b423587cd0716)) (q (w 0xfc42a88afa9513 0x1f042d387cf095a 0x1e6c3de87d31512 0x1f343e281350aea) (w 0x123a544c46b00d6 0x26144a588a708aa 0x11561f884d30d62 0x2ad64c2894b16a1))))) (q (q (q (q (w 0xfc456684d70d62 0x1f341c587cf0f76 0x229a566c7d3095a 0x1154228844f1622) (w 0x12b456687c10f9e 0x2a243e6838b0fa6 0x14a222ac06b0f8a 0x1404544c5990666)) (q (w 0x17cc27486e90d8e 0xa44104858d0c3a 0x171c2e681c90b2a 0x1acc4d3896d0ae2) (w 0x154451384d30d6a 0x4e2566c57507e2 0x2b343e74afb815a 0x11ac3e6879b0f8e))) (q (q (w 0x2c463e98135083a 0x289e2918a270f9d 0x25b429c8a530b99 0x162c35886b3135e) (w 0xfc42a88acd09a6 0x2a4c3e787bb09ba 0x1e6c3e387d3144e 0x1f2c23581350f9a)) (q (w 0x1f0c58887c10b4e 0x289e3e2806b08aa 0x2a0c529c0a908d1 0x1284072846b1666) (w 0x4043bd81571766 0x107424084a10e6a 0x19b633684e29623 0x154458d8a4d068a)))) (q (q (q (w 0x4045bc877a868b 0xd141c184a31637 0x1b7437289af126a 0x1ef43e385230ada) (w 0x12e425a846b0aea 0x1d6458887c10b4e 0x1f0c51384a7097a 0x1f141f8813508aa)) (q (w 0x2cce03587cd0aa2 0x2c6c5a8c9350da5 0x128424f8383149a 0x2c6e23587cd0f8a) (w 0xae25aac16d09b1 0x137458d858b0376 0xfc459985bf1526 0x169c3e585ab0f6e))) (q (q (w 0x12f43ac8b110f82 0x11543e18a27094e 0x1f3c09a87c500d6 0xf041a04a278fa6) (w 0x127c25385cc9623 0x29343dc83830606 0x16342c884dd04f2 0x26bc09a85af0f76)) (q (w 0x15b436f896d0dba 0x148c3e7855107e2 0x1eec2388b549637 0x163a599c2d90e6a) (w 0x129c5974b07960e 0x1ee418185cd05ce 0x1eec583826304f2 0xd141c18b330b5e)))))) (q (q (q (q (q (w 0x2c6c20d8341074e 0x26bc49a896d1786 0x1b7437286df0bca 0xfc42a8856d0dce) (w 0x1f24291852b0f9e 0x4d42ba87bd0f8e 0x9e417a43458f96 0xbec18187b9160f)) (q (w 0x5b445f83231616 0x2ccc39a87bb0d76 0x2c2e09a82c305b2 0x2bdc45383431749) (w 0xfc43e6849f0706 0x229c1c38bc695ef 0x11b42288985134e 0x171c56686fd0e06))) (q (q (w 0x1ef43e38af7094e 0x1f2c2d587b70f36 0x15441f887c10b4e 0x2a4a1c3c5950f9a) (w 0x2c2c2e183870b0a 0x1edc1a287cb07e2 0x2db43e085a70b56 0x1f3c3e687d3026a)) (q (w 0x1ac22a87c3144e 0xfc4596406b8f8a 0x167413b8590826b 0xe1e20f858c868b) (w 0x2d5a22ac2791589 0x1a441ec4a2789ce 0xf840ab8a98959b 0x2ee424083990e6a)))) (q (q (q (w 0x5cc0a24a998f92 0x1dec3ac805d15ef 0x2c2e07280f501d6 0x2ee41cc895d162d) (w 0xd6428c4b1b8f92 0x1efc5898b17165f 0x18c5164b1780d6 0x145c3dc4a2d808a)) (q (w 0x1cd44528549166a 0x2c6c1cc83ff0786 0x1edc2768bb90902 0x169458b87c10f96) (w 0x1efc3e485a30b42 0x1eec23587d100d6 0x16ec2df87d30f9e 0x8640fd45178f8a))) (q (q (w 0x232e1ad88ca962f 0x2c6e2918b2d0f9d 0x170a55ccab91361 0x145c5cb4b338586) (w 0x2d560728a2c8a2f 0x128a5abca290ae1 0x98c15d4b599726 0xe745aa84a296c7)) (q (w 0x238c59484a296ab 0xd6446f4b29873a 0x94412a85de96d3 0x2e4605a813c96f3) (w 0x74e51381d31691 0x1a225a4c28309c9 0x29fe53f841d08fa 0x32c15d82d3138d))))) (q (q (q (q (w 0x172c18187b904f2 0x2c745b149c78fa6 0x2e84585830305ce 0x1ac3df84550f72) (w 0x1eec2f28619117e 0xc8c5e78b3c9617 0x2c2c16182d305ae 0x1f2c2d487bb0f6e)) (q (w 0x1f4c53f87c303a6 0x252c35d88bf0a2e 0x74c4ad4b1d8d62 0x2d8458e41d396ee) (w 0x1a224adc7cf0f8a 0x1f0c247840916fe 0x1edc5bd8383073a 0x1a262d385ab0f96))) (q (q (w 0x1ac3df895b0f82 0x256e358894b0a2e 0x232a58ec38307c1 0x135403587bf1532) (w 0x134c1fd871107ce 0x2a663e787c512b6 0x169c3e58ab90f75 0xf9c26a8a990f82)) (q (w 0x1efc3e2895b09a6 0x2b6c247495b80d6 0x1bb45444a99949a 0x72410485df0d96) (w 0x1b2e148856d0ae2 0x2ee454c83970f85 0xf9c4ae88cb0706 0x1f1c3e485010d96)))) (q (q (q (w 0x26bc4a585750f36 0x173435a89a70d62 0x1acc4b685c70b2a 0x18c0a44a898aa2) (w 0x3d43bd80c91573 0x1f0c3dc8a6501ca 0x1edc204841d04f2 0x13a42d4858d0b1e)) (q (w 0x171c2ca8a890f96 0x1f342a886b312da 0xe0c02c83e095b7 0x2c1a54cca99167b) (w 0xc0c4cd87b90206 0x1c4454c87c30f76 0x1b2c3db83e707f6 0x2b6c3e085a70b56))) (q (q (w 0x1ac3df879b0f8e 0x1ac44d7894b0aea 0x171c2ca86b5134e 0x1acc4b685cd05f6) (w 0x2a663e987cd0aa2 0xc0c4cd8a730f71 0x1b2c1fd87110f76 0x15d43cd87c70a02)) (q (w 0x1acc4b685cd0b8e 0x1f4c35a89a70aa2 0x120407a892c9337 0x1f0c3dc87350926) (w 0x102420e8279151e 0x16342c787c10f6e 0x1f2c27485a70b52 0x165454c814b1336))))))))) (q (q (q (q (q (q (q (q (w 0x1acc4a5896d0b8e 0x154403587bf0d62 0x1cd23dcc7d30f9a 0x24b654788cb0902) (w 0x1bae33a86eb0b31 0x30c4cdc35b08cd 0x24b43df4a738902 0x2ec5344a9980d6)) (q (w 0x5740b6877b0e6a 0x1efc5558adb8f76 0x1c4454c87c100d6 0x135426983e707f6) (w 0x145c3e2895b0f72 0x2bcc1a047b98f9e 0x1cd41ff84010902 0x29ec547892d0e22))) (q (q (w 0xeec50b44018f92 0x256e1ce8b7a925b 0x1f3253dc39d155d 0x1ac44a58a8903a6) (w 0xa441fb86ea83a7 0x15442e685c70d96 0x1ef43e386890f9a 0x15d403587bf0f36)) (q (w 0x1ac44a587d30f9e 0x1acc4b686b5134e 0x74c3e0846f08da 0x1efc3e985010f9e) (w 0x100426b41d380d6 0x1eda200c8cb07ce 0xd7429085ab0376 0x2b6c53e468989ce)))) (q (q (q (w 0x2932544c4d70d97 0x1b042718b3d0da2 0xfec1fb87110cea 0x1ef43e38a8907ce) (w 0xc342e646d18aea 0x27dc4d787030b9e 0x29322e7c7bb0fa6 0x19fc27185cf1612)) (q (w 0xfdc33a89750d82 0x1edc36886cb09ae 0x1ef43e385ab089e 0x11b423785010aea) (w 0x1efc23584010f82 0x1f343e9855100d6 0x10043e087cf0d12 0x1ac3df846b03a6))) (q (q (w 0x10065c7859883a7 0xc9c185830d04aa 0x10c458582c30646 0x1e6c3e387bb138e) (w 0x1aec45f87d30aea 0x169c3e086b312da 0x1f2c2d487b70d96 0x10022e7c06b0f7e)) (q (w 0xa4421885270412 0x17342e3856d0ae2 0x1f1c2e787cd0aa2 0x1f2c3e985750f36) (w 0x1acc4b686b5134e 0xb0c14883228b9f 0x1f1c2188b0b0dd6 0x1edc45f85750f7a))))) (q (q (q (q (w 0x1f2c2d387c10b52 0x271c5c3467f8f76 0xfdc3dd867f0b8e 0x1efc36585cf06d2) (w 0x25b435d87d300d6 0x1f042d487b70d66 0x1baa2e7c7cb0b4e 0x2b52148c2910862)) (q (w 0x1f34274858d0aa2 0x173c3e18a7f083a 0x1f4c3e785a70f82 0x145c3dc81d30f96) (w 0x173e359896d0f8a 0x1b2c26b83e71195 0x1a2620c8a948cff 0xa462e682910b8d))) (q (q (w 0x169c3db867f0f81 0x173c3e5846b0b52 0x1f1403587bf03a6 0x22ea0e9c7b90a2e) (w 0xe641ee45178732 0x173e568838687bb 0x288233fc8c10d75 0x28a426c46cb8776)) (q (w 0x2da41f386d18ada 0xd6459785210a46 0xe461c885368e23 0x1aec1f2861916a9) (w 0xe741f384d906b6 0x12b43e184a71652 0x1ac3df87c503a6 0x154438887ca8f37)))) (q (q (q (w 0x1e6c3e684ed0b42 0x1f443e2806b0f7e 0x2eec59047118f9e 0xf940068b5f09d6) (w 0xe74251810306b6 0x119c00985208f37 0x16843e583590f73 0x1c44235879b09da)) (q (w 0x1f0c25e8759094e 0x1f140e987d3095a 0x1c463e8806b0f7e 0x2c4a3cdc35d07c9) (w 0x14f2388c7d10e22 0xe5c5dc47c783d6 0x1f245b6841d093e 0x1c4403587bf094e))) (q (q (w 0x74c3e984ad0f86 0x256c54648bb8f8a 0x1f0c388806b0f7e 0x1f140e987d3095a) (w 0x2b2a460c8bb0f82 0xd445d248cb8376 0xe5c20d83410a56 0xd463e484a30942)) (q (w 0x24d451689c909b1 0x1efc36a86d30c32 0x295c51647c980d6 0xe0c55683e507ce) (w 0x3941ae87c9149a 0x1edc46584dd06a2 0x129c2d385ab0f96 0x74c3e984ad0f86)))))) (q (q (q (q (q (w 0x1c4403587bf0f8a 0x1f343e788bb0f82 0xd7428f47c99182 0x269c58d47cf8376) (w 0x6ec09c851f0c2a 0x4043e6877b06ba 0x232c1a884e701ca 0x16ac22987cb0f6e)) (q (w 0x133403587bf0b4e 0x1c4445d87c10f92 0x12b425e87c30eb2 0x74c25387c50fa6) (w 0xd4621c842283a7 0x15ca388c34f1779 0xfec26487599452 0x1dec05c8a688f93))) (q (q (w 0x1eec0b6815d0e6a 0x1ac3df87c503a6 0x1ae3e281d314fa 0xae20e9c94f05d1) (w 0x2d5c264473584c6 0x5945b9477b87f6 0x1d6426c47bf897a 0x1f2e0ef85388f8b)) (q (w 0x124a3e6c3bf0085 0x6e427447d381d6 0x52245dc1f9047e 0x12f43f748c1818e) (w 0xfec4e3c4d712b7 0x1c4c3f08667126a 0x272619281750fd6 0xd6c3f385a70fb9)))) (q (q (q (w 0x1eda510c3e306ba 0x28b6121824b047e 0x1f5253ec3f10fd5 0x2f4253fc2fb05ee) (w 0x12b44a44a89895a 0xa2a546ca510fde 0x71410583b30866 0x51a105c119022e)) (q (w 0x1df439b80550172 0x5bc0ae816d0e26 0x15243f4428b8296 0x29fa219c54f0aa2) (w 0x8ba53fc3251792 0x22fc4b38a7f03be 0x2a3e12487d694ff 0x129c25684a30fbd))) (q (q (w 0x1aec1eb84d70706 0x52c3eb8a7f0d22 0x136253fc7e10286 0x1aec54cc3d908a2) (w 0x3fc3ad4aab8d22 0x2f2419287d5061e 0x1f5c1458aab117e 0x2a3c3f787e114fe)) (q (w 0x1edc38987e107e6 0x18c03080550fb6 0x2a9253fc045001a 0x12f44a44aa5897a) (w 0x7e43f44aaf861e 0x252412587ea95a3 0x1d6c3eb830f097a 0x16843f34ad582e6))))) (q (q (q (q (w 0x19ac287834a95b7 0xa240e083670bb2 0x8c403783d9040a 0x26141928327045e) (w 0x1ac445f89670be2 0x1e7414584d90d76 0x1f5c54783f30fc6 0x119c3ed871308d6)) (q (w 0x3403180550022 0x29fc3ee80450fc2 0x11ac1a1893e8517 0xbe21b3c46508d2) (w 0x1843db4a7f83f2 0x2f243eb428b8516 0x1f7c08287d515e7 0x2c2607284090926))) (q (q (w 0x2c24232848102f9 0x1aec35888bf1296 0x52c3f084bd09ae 0x1d6c034828b028e) (w 0x16843f64b098fde 0x12f453287df083a 0x119c3f3846b0fc2 0x285400b81b90812)) (q (w 0x90c54787b7047e 0x3943ad87ef1612 0x2c2614581470296 0x2f22585c2570fd5) (w 0x1fbc589c4ad1272 0x1f7c3ea8b0b1637 0x40407f87e10fae 0xa2c0a3814b1612)))) (q (q (q (w 0x2ca6009823e9613 0x2a3e1218a8f0f6e 0x1d6a59ec4e70a99 0x1f7c4a484bd14ea) (w 0x11c45468a510fde 0x4fc14587e102da 0x2e439b80c70fba 0x252418787ee94a3)) (q (w 0x57c3ee8471095e 0x4143ad87df0fc2 0x31c52887d501fe 0x1f6a528c0b90e6e) (w 0x29443eb4a8d87ca 0xe0c1c58a8c94a3 0xf941ff83a2951b 0x12bc3f04b5587c6))) (q (q (w 0x28b651687ea96af 0x4c5b0c7d70516 0x2da618485cc96c7 0x8f2528cb6314a1) (w 0x92c3db82e903be 0x90c07285e50fd6 0x5cc3ad87d50602 0xa2c52881470fae)) (q (w 0x12f42e64b638e26 0x1f843f587ef0ad2 0x5cc3ad87d50602 0xa2c52881470fae) (w 0x271c5b187070e26 0x5cc3ad814b0fc2 0x1c4c1458a51028e 0x2d8e0828b630d76))))))) (q (q (q (q (q (q (w 0xd6c233843911d1 0x27d43db4b77943e 0x90c5aa87eb0496 0x2d5400b8a2c96ab) (w 0x1252516c28b0fae 0x7e44a587e9151a 0x1edc4e3823d0d62 0x5c3f5824b07e2)) (q (w 0x3940858a2d0fb6 0x2d5c12187d70296 0x1f7c5b081730eb6 0x29440a387e116c6) (w 0x271a516c7130516 0x10241f88493129a 0x2ddc23287eb0fb6 0x1f9423584710fba))) (q (q (w 0x1f840ba873701ca 0x5cc3ad8b570296 0x1c4c1458a51028e 0x15445688432951b) (w 0x2b542e684338f6e 0xe0c3f587ef061e 0x1acc4a5896d092a 0x42c54684d50d62)) (q (w 0x1d6c072848916ae 0x1c4c3f087d702e6 0xa2c52881470296 0x2b4653e87da951b) (w 0x24d44e383e71442 0x1f5418083250cce 0x1d6c54687df020a 0x1f843eb8a2d02e6)))) (q (q (q (w 0x29440a3814b0e26 0xfec3f549c78516 0x271a516c4d71443 0x156c5204a519612) (w 0x17342498119004e 0x252c4b6830f14c2 0x1aec35886b30c1a 0x28b63f1879d145a)) (q (w 0x2c4c3ad80ff0fa9 0x1fbc3f58257145a 0x288452887dd08de 0x288609f89c701ca) (w 0x93c129828709c9 0xc0c59a85cb05ce 0x2994208840f0fde 0x3fc0b887d50e6e))) (q (q (w 0x17944e380e50fc6 0x1354359896d0d76 0x17d404e424f9442 0x102c3df82930ba2) (w 0xdc08b8a650822 0x135435d860d0232 0x5f406787ef061e 0x1f643ee824f0eb6)) (q (w 0x271c03480e50f3a 0xfcc58440379442 0x1f9401b8b770fb6 0xde09f89c70516) (w 0xdc04ec4ad0fdd 0xc0458589c8806f 0x4043ea875b02fa 0x1a401b87df020a))))) (q (q (q (q (w 0x2cfc3ea4037938e 0x2a3c53a81050eb6 0x1a614589c7028e 0xb3404f8039031d) (w 0x1c406c80d50596 0x176c2e8801b0bea 0x1f6c1f9838d13a6 0x1044205838307ca)) (q (w 0x1a43ef8a65092a 0x1ac42f886011296 0x1e743ec84d50d76 0x2a3c05480e50fc6) (w 0x1f742388015138e 0x51c05c8737018e 0x27400dc28b006e 0x29d44ad875a8073))) (q (q (w 0xdc00d80390fbe 0x6e3f087d70516 0x1f5a01bca9b1791 0x2e439b403982d2) (w 0x6c0a581470072 0x1f9a00dc28b138e 0x15cc291851f0b4e 0x1f5c12b80150026)) (q (w 0x132435a89a707f6 0x1cdc23881450296 0x52406387dd0172 0xe63f5828b0036) (w 0x541f383e315a1 0x1a6145801b0292 0x1f5c25e830f0bc5 0x5cc3ad801316c2)))) (q (q (q (w 0x52c03480390e26 0x6c0a480c7028a 0x6e3f087ef0516 0xc9401cc5e11419) (w 0x35610685cc80d3 0x93e07680f10bb9 0x172a129c30b0645 0xa2e1858323051a)) (q (w 0xa4e12282470bb1 0xe3618189df1791 0x902205c05f0479 0x10460dc85210a86) (w 0x178e07780f30bb5 0x17d626b894d0921 0x183617e82cb0645 0x1efe1228247031d))) (q (q (w 0xbe245ec3991179 0x2f124adc2f7052e 0x10e42c649c789ba 0x15c11f44438886) (w 0x274e0fc82f69393 0x13924efc439083d 0x7fc1204a21812e 0x24a42e441ff847e)) (q (w 0x25342474a2d89b2 0xe7a528c4d51483 0xf5a546c547077a 0x1f940ce4987930e) (w 0x2a6e005807e951f 0x2b5613b859d0b1d 0x2c260a3801108cd 0x2cd611e800f0471)))))) (q (q (q (q (q (w 0xd0259fc0e90275 0x16fc233434f869e 0x12043a24b55857e 0x1641ef4b578592) (w 0x1641f14b6186b6 0x67c1184b6386b6 0x2dfe009846696f7 0x23e2320c6410461)) (q (w 0x119a47cca0d03ce 0x10ec5884b8786a2 0x9ea588c4a50946 0x2e3e2c9858d0536) (w 0xf8a4dbc9b707c5 0x287c51188e791ce 0x10742c94a2386b6 0x163414d8592972f))) (q (q (w 0x8144e84ba1883a 0x2e8413d8592974b 0xe45e44ba1883a 0x6dc15f403984ae) (w 0x19c0638a229767 0x2eee0b687429447 0x119a5abcb570fc1 0x2ef61ad8a1f0872)) (q (w 0x15125e2c65105c9 0x147a58bc54d162e 0xd642904bc786fa 0xf841b88b109797) (w 0xd4c1a0437187ca 0x283451484da86a7 0x2f3e126871489b7 0x21ea5e8c62f0bb1)))) (q (q (q (w 0x2cbe27c84fb165e 0x297a5e9c24b15d1 0x239e1ac8a0f11ce 0x147a470c8e10459) (w 0x1dc0114bd586b2 0x1de11085668047 0x14825ebc00f1759 0x275a5ecc00f0022)) (q (w 0x9245e44bdb85f6 0x2f7e062814897bb 0x271258ec3e71639 0x31415f49c583be) (w 0x2f8e1dd83e097c3 0x26c25f2c2c91021 0xef42a64be780c6 0x169c40b43bd8a8e))) (q (q (w 0x223a5f5c80f17d3 0x1c3a5f6c8550b4e 0x1c6a5f7c04b00a2 0x2fbe5f78785008e) (w 0x205c5f8c5a90fad 0x1f6c2d4883e97e7 0x1f842d4886e97eb 0xd261a483d897ef)) (q (w 0x223a5fcc3f50ae5 0x1b425fdc7eb0b52 0x261c26c46d187e2 0x56c38b498787e2) (w 0x1e425fec8130f02 0x1f725ffc7870b4e 0x300e2d38c018b52 0x300c42885ab0fcd))))) (q (q (q (q (w 0x50c4ea81469807 0x1d0c48481570f12 0x3fc0a149d58296 0x1d4c3bb81570f32) (w 0x52c4ea84ad095e 0x27561f884d309b2 0x1fd43c280e70ec5 0x1e540738772980b)) (q (w 0x12f426a4c07900a 0x302e056899c9813 0x1e42370c24b0dc1 0x303e3be8c0d8b52) (w 0x224c608c5a90fdd 0x30561f883d69827 0x203260bc5a7107d 0x12741cf4c198496))) (q (q (w 0x306e17883bd0a9a 0xef42a3807705ed 0xde41bd85c280ef 0x2034028878086f3) (w 0x163460d807686f7 0x10340f64c1b8b1e 0x3076443819c881b 0xbe260fc7ff0339)) (q (w 0x1840a34c21820a 0x7cc59a4c238172 0x309e3c7819c984b 0x672614c8eb07ad) (w 0x30b640a8c2b83e6 0xb02617c8150339 0x62618c1b5017e 0xddc28f4c3386ba)))) (q (q (q (w 0x139c290437786fe 0x30d6273851a86ff 0x8e261bc29d05e5 0x2b2261cc1d703a2) (w 0x7d40ff4c3b82ea 0x27ec17b4c3d8482 0xa5461b49fb83e6 0xfcc1fd8842986f)) (q (w 0x12b42578776987f 0x11942dc858c9883 0x177c36184e29887 0x311e1c583d4988b) (w 0x2e1a624c38b07ad 0x5225c3ca15002e 0x31360638c4b80c2 0x6d41604c4f820a))) (q (q (w 0x1d9c25e886898a3 0x165457f4c419882 0x26ae62089aa95ff 0x1e4a629c4dd0a71) (w 0x6e411f4c558aa2 0x6ac4e44c5797b2 0x8de02b823698b3 0x2ca262dc25b0356)) (q (w 0x8646134b29801a 0x100c19b840498bb 0x10161f884d68807 0x317e3cb85a50ef9) (w 0x1e42630c5ab0ef9 0xe2c24a4c638b42 0x319e08184a098cb 0x19140d3818d04dd)))))))) (q (q (q (q (q (q (q (w 0xba404985db0c56 0x2334327822d05ca 0x18ae0f383210cbe 0x193c117802905d1) (w 0x18ac32f8c69919a 0x31a2190c1e70642 0x79c29c462b83ce 0x31ae256878898d3)) (q (w 0x107a636c52d0a35 0x8c2637c3410736 0x14b462e4c719282 0x31bc54983bd16ca) (w 0x1e3c1af83570682 0x31762ce859b09ce 0x139c613852d1521 0x5415f827a9523))) (q (q (w 0x7dc54985150b6e 0x1e3c1a083bd1522 0x139c2c9859d0b36 0x31822dbcc5d06ae) (w 0x2a46273858f04ea 0x9ec62ec5bd057d 0x31862738a930b1e 0x309c63081f71835)) (q (w 0x54549852d1522 0x16dc1af8787002e 0x7ea2dbc35d09ce 0x309c548cad50372) (w 0x139c29081d50432 0x2a4260dc5b7118e 0x16dc2738521032e 0xe6c5bf8a969523)))) (q (q (q (w 0x1be429585b50682 0x2d943c786810b1e 0x2a4461381f71836 0x231c273852103aa) (w 0x1a0429045b58b6e 0x1a042da85928d03 0x7545488c2703ee 0x16dc46384e70a42)) (q (w 0xd0434489648b6b 0xef42db88c70a56 0x2a463c784e70b6a 0x1be454882790d01) (w 0x159c0cb852b0682 0x151c2db88c70f1e 0x16d627385b5077a 0xf822dbc39d07c1))) (q (q (w 0xe2c44c468180be 0x1cfc23888349523 0x21c4238874c952f 0x1d4423888749837) (w 0x318613f82b8984f 0x1e44637c5b50f2d 0x76c0ea823e98e7 0x2bee0a68afa83ab)) (q (w 0x31d625384a11355 0x14a43628627034d 0x5bc3c54c778386 0x1522488c9110e1e) (w 0x1443ed4c7983be 0x31f61f884d898f7 0x2b3a22fc45f13bd 0x24445fe4acf89f6))))) (q (q (q (q (w 0x2ff605c8c3a9223 0x1a5261dc0cb18a1 0x13dc3754695865a 0x10360c0840c8dd7) (w 0x2cea557c167155d 0x13d446e4c51801a 0x175c2f5805291bb 0x17ae0da8bac80a7)) (q (w 0x13521b8c39d06e1 0xe2c5764c7f926a 0x1acc4b68a069903 0x32162a885389907) (w 0x1d7a643c1011021 0x2ec0a14c8982c2 0x32360fd85469917 0x2f825b7cb6f0a51))) (q (q (w 0xfd441c4c8f836a 0x1944ec4c918e42 0x151c1de85669927 0x325e1c58496992b) (w 0xaea64cc38b0a79 0x13e40ce4c9b8186 0x327e139819c993b 0x21122cfc43d0b3d)) (q (w 0x2ed2650c72b07ea 0x10f414f4bb5840a 0x7e459a4ca3887e 0x329e20e858c994b) (w 0x128a641cc830809 0x1b345064ca98206 0xc5464f46cd940e 0x902655c2f905ee)))) (q (q (q (w 0x9e41794cad80ae 0x32c664f8ac4995f 0x4c0d78c9f0575 0x32d65bc86769967) (w 0x11942348373142d 0x32de1af851e942f 0x5b45324cb989d2 0x3c00682be9977)) (q (w 0x32fe0da8240997b 0x330664a821d0a8d 0xae2661c2730571 0x6c464f4cc5836e) (w 0x172a663c2bb057e 0x1e4a57fc49315fe 0x2eca664c7970b6a 0xb5c64e4ccb8192))) (q (q (w 0x15443a64ccd85a6 0x1d263a4819c999f 0x672668c4590279 0xe2c42d483d907a) (w 0xe2c51f4cd39072 0x335e0ef823899ab 0x224266cc04b1089 0x2b43a04cdb8b52)) (q (w 0x3d43aa4cdd816a 0x2bc3fb4cdf81d6 0x1f72670c7390efe 0x337666e8737015e) (w 0x338e3f48c490fb5 0x33960a981570e41 0x339e11788ff1215 0x8ba674c86d0339)))))) (q (q (q (q (q (w 0x21ec0ce497992f2 0x8bc4a083d699d7 0x33b61c1853a9283 0x1282673c04719cd) (w 0x285e20e8a39142e 0xdf61ba837d1141 0x282c1be892d16d9 0x234a1bec41d0942)) (q (w 0xf6a469c40500a2 0x16cc5364cef80a2 0x33ce0ef822c99e3 0x10746288a1511dd) (w 0x33de125832499eb 0x33e616481550645 0x1722660ccc11669 0x1b0c2ca85df0aba))) (q (q (w 0x33ee26e81850b1e 0xb94173802f03dd 0x33fe1e5856699fb 0x340628481c30a51) (w 0x2492681c0511071 0x1a9459b4d0580a2 0x924023899c9a0f 0x166432386ec9a13)) (q (w 0x215a137c28704de 0x206a323c5a50b56 0x2062685ca05114a 0x31a2686c8991232) (w 0x9e42c84d0f8aa2 0x344e0e984949a23 0x339a0d5c1ab047d 0x14344ed4d1583ce)))) (q (q (q (w 0x9e43fb830305ca 0x16cc56249db84c6 0x216426e89db0b1e 0x276e40788550496) (w 0x77c29a854d10a5 0x300229ac38309ba 0x2c8229ac53513b6 0xf9c1f888350dea)) (q (w 0xe7441a46f590aa 0x12d433a49db8a8a 0x345e1ce88489803 0x330255bc30b156d) (w 0xc0c3fb8d1983f2 0x57461187869a37 0x34760b687410296 0x5bc3c38bfd0e39))) (q (q (w 0x3fc5ca4d1f82ba 0x7dc16a8cb09a43 0x2e2216ac84f0a8e 0x27cc1f14b8987ee) (w 0x77c67649f380b2 0x17c11e83e11963 0x348e5bc86ec99db 0x59c3c38d210ec9)) (q (w 0xc9c692c14b02ba 0x34a62b785e11a4f 0x2a141f389f31069 0x349c3fb49f38ada) (w 0x109c2e74d279232 0xfe44248675095a 0x1b042b98b890dea 0x168442b81850a06))))) (q (q (q (q (w 0x137442688230606 0x215442c880f1096 0x269c330896d10a6 0xac0f844278cca) (w 0x8c42ae822d0b9f 0x14162b985710a0a 0x16a42048a3d0fb9 0x1bd442484ad091e)) (q (w 0x61436186370a0a 0x1f044d185750a6a 0x269c21387f71a32 0x197c33288cd1296) (w 0x215442c884b09ba 0x347c3a0442790a6 0x2f2429ac16d0a0b 0x345a68fc8590deb))) (q (q (w 0x11543ee4d2b94c2 0x347c3fb85a91346 0x212c2138d270586 0x276a213c859101e) (w 0x153c2b48849005a 0x172c4edc5c9095a 0x18dc5bc8cfd050e 0x2e2436086c30cf2)) (q (w 0x269c0c285030a16 0x193c4c285a112da 0x213432f86610cca 0x346c128884b0f4e) (w 0x92c3e08d190fee 0x214c4078855084e 0xa2a68fc85909ba 0x1a3437e8b8913b6)))) (q (q (q (w 0x33f4329864f134e 0x18dc5bc8283051a 0x61436086c30cf2 0xc8c2d085030a16) (w 0x346468e87f71a3e 0x92c12887c11a36 0x1e9c4268853084e 0x2164407884b09ba)) (q (w 0x133c503418590aa 0x1bf432f83031792 0x25ca213c6dd141a 0x133e676825904b6) (w 0x14d45e484550fed 0x1b9c45f8d270586 0x16a428187dd0ade 0x21642a8880f1096))) (q (q (w 0x61426f885710aa 0x12d414686ea8cf3 0x281c2e483230972 0x12d433b49db8aa2) (w 0xf9c6764d1f8972 0x4d42b68d2d906a 0x197c33289af134e 0x348c2cc4d2f8aa2)) (q (w 0x135c2e484b5051a 0x1b9436f893512da 0x26bc6764d238ada 0xfc44ed88350dfa) (w 0xc8c69183e707f2 0x15443d3884d1046 0x95c38e8d2f1a3a 0x276e121824b0f82))))))) (q (q (q (q (q (q (w 0x1fdc676ccf108a9 0x140c3ee89db0606 0x137c42b86790b52 0x203c42584dd030a) (w 0x32520c2c85510b2 0xb9426fc20103be 0x173c118467999fa 0x12e460045cf845a)) (q (w 0x25cc0fa85469803 0x6f4698c54f1a47 0x16542ce8cfb0b92 0x215c310858f04ca) (w 0x215433c82630b02 0x214c26e87a7109a 0x138436186370cde 0x25b432f864f030a))) (q (q (w 0x8fa132c7c10cc2 0xb9233cc5210022 0x13742c0857713ce 0x19844b6865f0c9e) (w 0x77c0cb8c9493cf 0x163c13182e504f6 0x67c6798546992b 0x16bc2e4851b0a9e)) (q (w 0x18841508c950b2a 0x25b413289e710ae 0x197c33088cd0c9e 0x19bc429885109ba) (w 0x279e3fb818509c2 0x1bd25e2cbc50459 0x212c3fb830313ce 0x67c63689728deb)))) (q (q (q (w 0x15742a385cf03ee 0x214c42884dd0a9e 0x61427086c30c6e 0x30024f3c85505c2) (w 0xafa679c57107f2 0x34ce0dd8cfb817e 0xb1c16687dd0e82 0xc94185830d0bbe)) (q (w 0x1e9c4268d270586 0x9cc5704d359a4a 0x15744f385cf05a6 0x16942bb87dd0b92) (w 0x61427086c30c6e 0x34643e0885505c2 0x1732570c4dd10a6 0x215c56a89e719e6))) (q (q (w 0x215468c87c115c2 0x214c26e884d1046 0x2b860c284e10d82 0x1f744f385bd1985) (w 0x67c0d08d290a36 0x177c2e781c10386 0x3464185830d0f82 0x25b44d38ae110aa)) (q (w 0x197c3308665119a 0x212c37a82e11a6a 0x214426e87a7109a 0x1384361863710a6) (w 0x92c3e041a1830a 0x21520e1c8551a32 0x68418182650496 0x6dc2ba8c6084cb))))) (q (q (q (q (w 0xb0c16287dd0c42 0x1f041408d1d0646 0x212c42a824b16f2 0x1bd642887a7109a) (w 0x70c3fb830304ca 0x1384361866f0342 0x6860c284dd10a6 0x2eca0e1c1b91595)) (q (w 0x72c5b742659652 0x349c506856f07f2 0x13862a887a7109a 0x279e2028d2d09ad) (w 0x19b2570c1a70459 0x12e425a857707f2 0x269c50385c9141a 0xc94330866512da))) (q (q (w 0x21344118d1d18c3 0x330e0d08551030a 0x12d42bb836d0cd9 0x281c2e484d90972) (w 0x34bc4b689350ad6 0x213441186610cce 0x19b61218551030a 0xa362bb828d1889)) (q (w 0xfe42b6836d09b1 0x347c30f86f4988b 0x279c25c84b5188a 0x1c144d789a7126a) (w 0xa342e486fd0e06 0x95438e866d0646 0x330c121825104ae 0x2134411884b1a3a)))) (q (q (q (w 0x21542a881850f4e 0x1bd63fb83030342 0xaa404985dd0c45 0x8b417282e90b02) (w 0x109c466864f0c56 0x6143d388231096 0x6840f3824b0606 0x21543fb86f50f82)) (q (w 0x1f7456a86468b03 0x20d438e86ad099e 0xf9c1f883fb0a46 0x26bc4d38a0d0ade) (w 0x214426e865f0cca 0x133e4258551030a 0x215c1638a6d0fb9 0x21342ca8577051a))) (q (q (w 0xa360c284dd0f4e 0x40c2518cb105ed 0x171c25384ad1092 0x1b7c4d7896d051a) (w 0x15de69384e10dba 0xc3c1868765099e 0x212c66182fb0616 0x68442a8551030a)) (q (w 0x14a44f944cf8b02 0x279c6228c010d92 0x1c144d789a7126a 0xa342e486fd0e06) (w 0x2134411866d0646 0x94412181a10aa2 0x1c744258d2504aa 0x6142c084cf04ae)))))) (q (q (q (w 0x16f415c428d90aa 0x1ab40db866d993e 0x138c2d287dd0a82 0x2cd45bc81f30d86) (w 0x133c121828d0616 0x13743d3884f109a 0x160442a818510a2 0x133e2a88c60851b)) (q (w 0x148c41a835d0a31 0x269c506856f07e2 0x61442884dd0cca 0xc343b285770aa2) (w 0x133c17d830b061e 0x2134411884b1a4a 0x16040d08551030a 0x215414687c10496))) (q (q (w 0x2afc290418590b2 0x8b426f85ce8343 0x6160c2880e851b 0x1ab40db85bd0341) (w 0xae40d489728343 0x98c2c785b30b3a 0x33040ef81f505ca 0x193c0d088511346)) (q (w 0x346c3fb83250cbe 0x212c68e88591a32 0x12d41f88a00899f 0xcc26fc4ad0972) (w 0x14e45038a0d14e2 0x26bc4b689a7149a 0x2f2421386610cca 0x2bbc5510606))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(2,936845490254913676),(13,12215115830),(17,7711639835105849180297),(22,827043686533867342118183862342),(27,309517654212968340240143351840),(28,309519165923712737481087778833),(41,193138595101796551330933891082),(52,309519165923712737481155018784),(53,1425454),(59,1058470169796755610),(76,127242468005662085500534803),(78,819708464737247286),(106,14020088496554242351149),(154,111225787599529900205940815),(194,14362107990),(199,14905419600110310195234),(208,127008761110703),(211,1324114369164148775),(213,96768768680078),(225,127008761307311),(233,1562782060006162458),(234,128104850071694),(236,7933032294136094572686),(246,10994520702001000833034),(247,10994736874783114616842),(248,10994736881380184383498),(255,1053944579131490446),(261,212523165492200682788326650029407069528578917757329434),(283,792729753094504593),(295,15089733922307694649371),(297,11806479192865420779552),(302,11879694480),(303,34156139261147557071765518),(306,1040432681274704047),(308,2028404386284037923462673126932490),(309,11585073225236054728730),(311,4317051569788667977746),(312,11289920815357093109778),(325,114859759342597481028821024),(326,6126025583598948862770140057821222),(328,63140865383266934065693321275441217602),(329,117269494144196338226946082),(347,828762947891413043),(360,824258249557745814),(362,4787230566592463205745147621089366),(369,109411771653769707727052827),(374,103915862737067),(400,1271288134118283426971757827006145081196797986),(410,14794739153262386675778),(418,133604757168309),(420,12322888959833724805134),(421,1468229559387750471),(423,8523422699330979070151),(424,133055538471123),(425,8523422700980582056135),(435,532377691032703401500782886926),(440,8670996655768945770638),(443,127007083249801),(444,134154445988024),(445,927828388952268815),(446,8966167083895043580058),(447,1094503917571063974),(451,9003105606939157643476),(454,37781330205425513064038426),(456,7343049349592778218679346689310730),(457,12175328513094859710474),(458,12175328519691929477130),(464,8634067138824709456076),(471,1504253408134668358),(478,129207784546474),(494,1058460275534569670),(512,289712427268365146958739079202),(513,14027440272),(514,12987016787981905813536),(517,932341891634380945),(518,19949416053143706691321866),(520,8671010157771131052174),(522,12470512451469814947858),(531,1020100375472462402827751743536),(537,500184299868538469886584078382),(545,133605831155925),(549,73752592536779443454320793),(554,133603213639863),(559,119861331779735),(575,1026940026482163865),(578,125358889861273),(582,8597223194671707512982),(607,2028478672963555933725056765018140),(611,14832844956),(612,12987016787981636993041),(615,581900130668967674243495501872),(621,2535581007247682056356713288040480),(623,20771479594041850892540831609899204618),(624,33618106069145009582322096114794204290354862489644),(625,194621209362531),(626,282280554095039643588122443794),(628,15705358563),(629,16242229475),(630,16242262243),(642,7895643359994905370648),(651,1058459725644046478),(660,1621353597059530792),(663,128108541313192),(666,963823652343128097),(672,127008761110697),(687,14610325769466728251436),(688,2515288693821595292415957181939756),(690,15906717868),(691,15906472108),(699,1393950400318525989961523878127404759239753760),(716,1675403390463148084),(719,134706416476340),(726,1751962934055714870),(730,1094503917570736158),(731,1058466322915647630),(743,747805852612901954708832616486),(744,1751936541212688394),(745,1860046026913169450),(746,1769950939722170378),(747,1787965338231652362),(748,14315123789751604543522),(749,1823994135250616330),(750,1842008533760098314),(751,15089887040847405711394),(752,3023169),(753,14942272563556993196059),(754,3547451),(755,309519165923766794971811274812),(756,3219725),(757,1089973376687399062),(758,3481873),(759,3514641),(760,3547409),(761,14499591230488700059682),(762,240188176272891670371462545434),(763,133606435258599),(764,3350805),(765,3186967),(767,3449113),(768,3547417),(772,3416349),(773,3514653),(774,11806208973589042167833),(775,3023135),(779,3514655),(780,3547423),(781,14647165183078376472610),(782,14794739135668052885538),(783,14499591248083033849922),(784,1765473732937826358),(785,1837531326975754294),(786,133606032556210),(787,3186983),(789,124825538748690652589318155),(790,3350823),(791,3186987),(792,3219755),(795,3350827),(796,1445681871819423758),(798,3481903),(800,34155991687194967395319822),(801,264949393987766175309473579026),(803,16242098231),(804,3383607),(805,3547447),(807,3383611),(808,2580783),(811,3121467),(813,3350845),(814,26296350451642499535708185),(820,34155991687204313848217632),(821,3187015),(822,70428341550123508158496934),(823,3219811),(824,14647165200672710262850),(825,3219787),(826,14942313105852063088706),(827,15052993570294320398402),(828,1040455770549117094),(831,1589806406348177440),(832,936862535503962257),(834,2842959),(836,133605831139541),(838,3481935),(839,3514703),(842,282280555275775397087943393298),(845,3383639),(849,1445706064028385306),(850,2842911),(852,3514715),(854,1044962122311065775),(855,11585118278274758623261),(859,8966135552647921811606),(860,102266997989527),(862,824256049930616982),(863,37783211994004011390222362),(869,1026942225236975816),(870,37783101309053563100954672),(871,3416427),(872,34156139369260888915304480),(877,103915929821340),(880,13614206068893428342816),(881,1053945129088696474),(885,35365286459720864111280180),(887,34156139261156903793066016),(888,1382641371768307722),(889,101167351906343),(891,133605831188693),(892,133605831123122),(893,24181431311140196295327758),(895,10551929453568162258970),(896,23879015370781403396653070),(900,11584965138294637936671),(904,127008761307337),(922,101167352037427),(932,810742502202212376),(940,1589832797848731696),(957,34156139337730741036646417),(973,127007486197902),(988,1040455773233799366),(991,122105197422654854925770786),(994,34155991763778153507848224),(995,13355924648406880313355),(996,34155991763778151360233489),(997,1630397080600928354),(998,111611974123661),(999,127558852665527),(1001,12765561280206010277917),(1054,927840490828922958),(1104,1094495120471548102),(1105,13429788191944845393964),(1106,95667176218673),(1107,12322934001327489499206),(1108,125359158403281),(1109,1026938926232289433),(1110,11142049619144025038865),(1111,3383583),(1112,2629919),(1113,1445673074652561430),(1114,12802603372845937917984),(1115,1292568831210160160),(1116,10551947470165694996502),(1117,8375664079363223412878),(1118,1058459725644292241),(1119,3547457),(1120,118208171557006),(1121,1292568830941724704),(1122,837722313356206107),(1123,1094503917638443206),(1124,118761685827727),(1125,127008761307319),(1126,3383599),(1127,12986944725439260139551),(1128,2892063),(1129,279803768724178316658479456278),(1130,1589803657770450970),(1131,1035907085978312785),(1132,711647912471961630),(1133,16309330098),(1134,2535581007851665260734022372622370),(1135,114363102445735),(1136,1445681871819456550),(1137,1058466873409683663),(1138,100615380738099),(1139,8523422700980246069390),(1140,8412692695292820635790),(1141,3023183),(1142,1026937277300465809),(1143,1058448728514674830),(1144,11142297321521979711530),(1145,103366643630123),(1146,1094477526137757846),(1147,74055672631994579234283722),(1148,309519165923712734181814820878),(1149,11806425149669892284448),(1150,981870488190722141),(1151,2482463),(1152,702623118883528763),(1153,101167351095319),(1154,100617260548135),(1155,126456320155706),(1156,12987016787981636935697),(1157,10551947470165694996494),(1158,86441775180659589822799886),(1159,11142315338119512449038),(1160,10604380193),(1161,127558852591791),(1162,968374535870169230),(1163,1094498968695120022),(1164,11806479192865622130736),(1165,1364608281359892494),(1166,10551974489564368805902),(1167,87971601694747),(1168,2629947),(1169,7490080713748104462364),(1170,14508844000472858901004302),(1171,19647258394216945615552526),(1172,3121505),(1173,968361891486449817),(1174,1026942225639629000),(1175,309517654212945806846964482062),(1176,14362787904),(1177,14362787964),(1178,3514721),(1179,2892097),(1180,1445708812874547232),(1181,117658213605404),(1182,19647258394225192422604814),(1183,29319698112943135964528654),(1184,24181431311148993462222862),(1185,24181431293134594952708110),(1186,1292586425543950368),(1187,3121473),(1188,29319845722916825407553568),(1189,3383643),(1190,2892123),(1191,2842939),(1192,3416379),(1193,2580767),(1194,3121499),(1195,119861130215514),(1196,1441204661343617056),(1197,102816485294234),(1198,1040449725382910154),(1199,117658348314654),(1200,1414228693312036890),(1201,247613398103517356855681761290),(1202,117659959279646),(1203,3547439),(1204,1040432131183337622),(1205,2892119),(1206,3416445),(1207,247605237042488134778759692312),(1208,100617260572822),(1209,963869287847886934),(1210,14315123807345938333762),(1211,98967590600828),(1212,1589797059895312398),(1213,1062978718233223343),(1214,16242098240),(1215,12214599767),(1216,1094504467595583658),(1217,1040432131049119886),(1218,3383631),(1219,34155733468823776722681870),(1220,3416411),(1221,968388282987126926),(1222,2744607),(1223,24181431293125797785813006),(1224,1044962120432017583),(1225,1040432130981970062),(1226,85766269542459),(1227,8486340029205837258813),(1228,8929061886975671803965),(1229,118761685901462),(1230,19647110820264355939139598),(1231,116560246309013),(1232,981870487116439579),(1233,16242098279),(1234,977394931881607310),(1235,3481969),(1236,1914091971019407408),(1237,14631010397),(1238,14295900304),(1239,3383659),(1240,127007553347726),(1241,11806208971939372072977),(1242,19647110820272602746191886),(1243,8634058125027915120782),(1244,1053962173465280654),(1245,3023211),(1246,34156139382775536758947882),(1247,968361341596418201),(1248,2974017),(1249,1053962723422486682),(1250,1360181105307025455),(1251,127006881423459),(1252,96768768655505),(1253,102816753819802),(1254,19647258443769736931311642),(1255,1094477526070509718),(1256,247607957051759260403119570954),(1257,1058449279075868826),(1258,7139947978865406967813683114868815),(1259,19647258394225192691040270),(1260,114363102060686),(1261,291302477584231965642934744574133545697329),(1262,1418669620776599584),(1263,119861331804371),(1264,6863008486290155315225),(1265,990912328639144095),(1266,113810192195734),(1268,68725919686685),(1269,1711498158918238268),(1270,1058466322848465038),(1271,1508768004556062768),(1272,96218408665131),(1274,1058448728581857422),(1275,3481963),(1276,1418692713071067178),(1277,842269349196808334),(1278,96218677321870),(1279,13355929156954310008879),(1281,95667175825457),(1282,79169199677487),(1283,14020088508102268911676),(1284,972895730905194646),(1285,1094495120404332698),(1286,13577366650333239574576),(1287,1040449725315760270),(1288,702630265642000443),(1289,118211594215574),(1290,14430126247),(1291,8966144560948835467414),(1292,936862535503962271),(1293,87420771614784),(1294,99517681959056),(1295,118211594543254),(1296,282280555164959807612756787240),(1297,1026938926433427615),(1298,1094477526070542490),(1299,1094503917571203273),(1300,3023201),(1301,1094495120471548054),(1302,309520072655047510439846445088),(1303,1094498968963555482),(1304,118211594494102),(1305,6715263390866586460175),(1306,8154384215269987958920),(1307,1292586425544015904),(1308,120410617782426),(1309,10551929440923711389721),(1310,1094498968359362743),(1311,27808651491856696322809878),(1312,1589821252104241226),(1313,127007620407462),(1314,1292566082363932698),(1315,1292583126337929242),(1316,11806479192865420607517),(1317,34155733486843123370377230),(1318,13356005721448725102666),(1319,12986944727638752886807),(1320,29319845736440270149992480),(1321,118211594469399),(1322,32342381650910976496230442),(1323,1292586425275514912),(1324,29319698112917294823981070),(1325,10551803340134145040406),(1326,68916704768358342830153928),(1327,1040449725517127830),(1328,12765709902292852490266),(1329,1562802403186245664),(1330,29319845736440270149648410),(1331,716156463458951310),(1332,932332544308986001),(1333,986402131606118542),(1334,1099011914909311159),(1335,133605830877365),(1337,118211393020057),(1338,986376289995956366),(1339,8929070911221921120426),(1340,29319698112943136233275424),(1341,1058466323385434319),(1342,819708463931842614),(1343,1058448728716075162),(1344,15503999081),(1345,29319698112917294823981078),(1346,13577312604388730871887),(1347,8966176069101918019757),(1348,309514329630174497402702397472),(1349,1873550777474809888),(1350,8670987648019868508330),(1351,819754099772031030),(1352,1053910488633172043),(1353,15571149026),(1354,133605831123154),(1355,7896134288640320413774),(1356,871610736541905742518072639502),(1357,7674741838959682371724),(1358,1585381974309830688),(1359,7674566194725924225164),(1360,1562802403186180128),(1361,1589788262728417302),(1362,37782510927659966457446429),(1363,14497276114),(1364,113813011087441),(1365,130567567578587403869487118),(1366,13960339658),(1367,4612122915974116933661),(1368,8296213655892576140887563882840074),(1369,8707921672962785788108),(1370,8377170021389043374715695199281226),(1371,123617277192009961460531234),(1372,113810125045910),(1373,240187873930747283524966146070),(1374,13577312604388260962352),(1376,13356171447),(1377,101167352135847),(1378,12349530290),(1379,240188176272891670370858786847),(1380,87971601760401),(1381,127008761307302),(1382,1945599024791339022),(1383,128108541313191),(1384,927841585306673206),(1385,133604757135541),(1386,133605830910133),(1387,12765561280205473407007),(1388,1058466873409683661),(1389,126456051949622),(1390,118208238706833),(1391,29319845686895725909377038),(1392,747804643539490373091471999016),(1393,1040450275608510671),(1394,10551893412126692425745),(1395,827009236169709322316370542671),(1396,11806208971389683367961),(1397,11806479192865622130720),(1398,4612172457219889520669),(1399,16617114724944771795730637837180223498),(1400,309519165813032273038830600224),(1401,96720780746995556891885600),(1402,15680295474736128606282),(1403,716158662750642318),(1404,133597307232307),(1405,10551785325185745502233),(1406,1094492919501881527),(1407,7708172377343631389729685710012442),(1408,127006881423399),(1409,24181431311140196295327761),(1410,34155069322960886986653713),(1411,1094478076094898330),(1412,972895727750733974),(1413,819690869933613073),(1414,127008023134358),(1415,284756435538809092576119423010),(1416,8412701700842472407194),(1417,309514329630138468605683433504),(1418,27808651527870649867649046),(1419,1058470170803519662),(1420,19647258430245742634549270),(1421,3691638735738239548982752413351968),(1422,113808983597131),(1423,129207784677578),(1424,1058470171944542412),(1425,118761685827607),(1426,259998239548057189669654773800),(1427,1058466873409659034),(1428,11812593815),(1429,1878069771875745852),(1430,13577366650333239771216),(1431,125908511481958),(1432,120960976511003),(1433,134155989614649),(1434,11812593834),(1435,12765709898993713274909),(1436,544757697290793403921059741836),(1437,118211594076303),(1438,1094503917571096746),(1439,10551947455322220896270),(1440,12766097217358431739983),(1441,1932097572630626384),(1442,972895731106177177),(1443,1558361475721683018),(1444,282280554205729115229634494482),(1445,454634191891773956306766173656031850725442),(1446,11806353092076122865689),(1447,1878069771875745884),(1448,2974049),(1449,1558361475721682970),(1450,968382783818088598),(1451,8006855301971831169081),(1452,8412701696994047139994),(1453,127008761372855),(1454,827042477460455760500823244872),(1455,127008090284182),(1456,968388282987135121),(1457,118211460325521),(1458,1094504467595583690),(1459,972895730301067417),(1460,14020088505352482938909),(1461,127008023134391),(1462,133605361385687),(1463,259998239548003133278107533346),(1464,1715924790516842528),(1465,37783211944482009621430304),(1466,1445708812874612768),(1467,1026938926433222798),(1468,123616834470152191827386402),(1469,1360178899908419598),(1470,127008761258150),(1471,118761685827751),(1472,73450951463264434129682638),(1473,29319845686869884500394006),(1474,777500098112323837167787278395),(1475,1089990971020861590),(1476,13577366650333038387277),(1477,13577366650333038239821),(1478,1094477526137757862),(1479,1094498968359354550),(1480,10551929453568162258958),(1481,1026942225773822109),(1482,10738720922),(1483,1094498968963571890),(1484,2150183021712667094620374800023562),(1485,127008090284191),(1486,127008022716505),(1487,127008157253798),(1488,8966135553749580988598),(1489,118761685827743),(1490,2028404386888390116774549011972106),(1491,454634856505781752285016908601761049657410),(1492,118761685852310),(1493,37782916796570231252451357),(1494,1089973376687325334),(1495,1089998115900416159),(1496,1585386372356243488),(1497,1040432681274695830),(1498,2028392006581302911773276692037642),(1499,127008023060630),(1500,125358889951436),(1501,8043465016613079097377),(1502,118211795869846),(1503,127008090284215),(1504,27808651527886044909617178),(1505,12987070831177098764368),(1506,18136064235226508149735462),(1507,1040450824424702118),(1508,11806479192865622065184),(1509,1040455773166624934),(1510,13355969693751284949066),(1511,6862837375892594237487),(1512,11031603344631304355874),(1513,96718234826095207838384153),(1514,1044962121573064870),(1515,1089973376687194255),(1516,15503999119),(1517,57124143269719434202447886),(1518,96718677547955175890878481),(1519,100615985512590),(1520,101167352037535),(1521,995409880751382670),(1522,981834200615673881),(1523,127007553347743),(1524,15435751488),(1525,15436791872),(1526,15436791920),(1527,927828394320977935),(1528,12214657088),(1529,15436529728),(1530,126457663111246),(1531,15436529760),(1532,13577312602188029493265),(1533,15436529776),(1534,10671562897),(1535,126458199785502),(1536,122408351372412926619615298),(1537,15436791990),(1538,7600896314770914394139),(1539,837756402579406875),(1540,12987070831177165439005),(1541,160949132097932079029763121166),(1542,126454440845342),(1543,126456052301854),(1544,12214829159),(1545,15436529788),(1546,12322934001327489499150),(1547,126457662333006),(1548,927803650880184367),(1549,1053925882802675799),(1550,1089970077414260850),(1551,837768498281513018),(1552,986391134678106271),(1553,96218006151321),(1554,102816149790893),(1555,1089954680358510679),(1556,1661872248267030542),(1557,8412557569709665771688),(1558,6899893027719043416128),(1559,98967590600768),(1560,100617260753049),(1561,8523328098446211137672),(1562,1094503917638443174),(1563,102816753819818),(1564,101716571013289),(1565,118209782366383),(1566,837765749569536142),(1567,113256207884305),(1568,119857237205085),(1569,8966135551550222180502),(1570,111234162421339913628229664),(1571,12322906976431257542726),(1572,12322906976431257542670),(1573,96217939001494),(1574,118209245339802),(1575,986406528444915871),(1576,14430126223),(1577,1630427866926506026),(1578,8633787863964255625246),(1579,127008761053359),(1580,96768768680081),(1581,96218677321873),(1582,128105386918038),(1583,133053122068510),(1585,126454441336862),(1586,12765628834750780792858),(1587,990912328639144093),(1588,13355929156955920621615),(1589,8043492053604476100638),(1590,127008760996006),(1591,1058472916629209118),(1592,1508732266602610702),(1593,1058432781501906974),(1594,115459191160925),(1595,472934040799199271),(1596,129758144315435),(1597,7600878243190485016591),(1598,12987016787981637378080),(1599,1932097572630626336),(1600,37782916841612276182507549),(1601,309519165923789313519502458912),(1602,13356005721448725102634),(1603,716158662817300544),(1604,702614872478982169),(1605,824246703410593945),(1606,8707921672960638042284),(1607,101167352111263),(1608,927820695659610193),(1609,114363102257303),(1610,6369280803736710307912736110510139),(1611,12765628834200420999194),(1612,13355924648408021327914),(1613,968375087236792473),(1614,124806650757288),(1615,8412557571359201657000),(1616,8929151952371149840465),(1617,7859263338288086687922),(1618,129205167063215),(1619,1099011914909573335),(1620,990912328102273181),(1621,68915671624569631903293594),(1622,96218677297297),(1623,1094478076094898346),(1625,8412557571909225906343),(1626,18777373889419200718953653516160606242),(1627,127558852731046),(1628,1053969871388991654),(1629,240188176272918693068134367257),(1630,12349530255),(1631,100617059385486),(1634,1040432681274720431),(1635,69823878640316744065187990),(1636,1040418382992457758),(1637,8523364137141049614495),(1638,124806986391724),(1639,8633760842366491402264),(1640,10551929462364255281166),(1641,981897975645864011),(1642,264946977058585753522872246294),(1643,96768768655403),(1644,8929151935873978343439),(1645,133056342933559),(1646,963870386016215063),(1647,711654509138894875),(1648,7896044219949998620695),(1649,827014676003959742973000204302),(1650,79167052046361),(1651,225322920576877649162462814225),(1652,98967590600800),(1653,1035926881885814886),(1654,133605830910135),(1655,12322780866295170981919),(1656,1094498966815842487),(1658,8966176086146227331247),(1659,11806425149670160719904),(1660,11806208974138932191257),(1661,101167352037529),(1662,777516413555760094553181634604),(1663,15906209933),(1664,197919140020263),(1665,927794302950825999),(1666,23878056036510077672480790),(1667,10588994098295986184221),(1668,19647110815760756311769105),(1669,95667175694383),(1670,11806970107764993884208),(1671,109412398870107956040917039),(1672,1099011913835569335),(1673,27808651491857247890653210),(1674,264946673646399610962649014289),(1675,8670933598776823857238),(1676,129207784399023),(1677,581900130668931617958685843517),(1678,7895994646814563770401),(1679,123315045737123898500644930),(1680,102815075917981),(1681,584378731273494039821167165526),(1682,7896048690010092216353),(1683,792346307286115673470891655216),(1684,35560641977649476175531317892213047344),(1685,57493877713855375860888194889378512922),(1688,581900130668954163450116677718),(1689,127005942538393),(1690,67963272227569975117583155594365771824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15dc3fb8ced1345 0x133c42981a110a2 0x208c42588591a3a 0x6864078185109a) (w 0x146c2a781ad1a45 0x16542d7859d0b92 0x16a43238851192a 0x197c330864f12da)) (q (w 0x346468d87f7064a 0x212c68e88590fba 0x283462284de899f 0x24d401984df940e) (w 0x293429c896d134e 0x26bc33086650cce 0x208c18184271792 0x15444258185109a))) (q (q (w 0x24d426f457790b2 0x1994333896d134e 0x137e2a883250cc2 0x34a429181b90a35) (w 0x137c1858bb5058e 0x208c52685390066 0x89c0c287a7109a 0x16063fb85511a3a)) (q (w 0xb1c162830d16dd 0x349c1928c450ade 0x26bc45f89350dba 0x14042c086d50da6) (w 0x154468e87a7109a 0x16042d488508b03 0x347426788530aee 0x6843ee884b10b2)))) (q (q (q (w 0x345c41a41a1901e 0x2f7c3c3805101ea 0xe344eb80e5008a 0x25434a44cf8606) (w 0x123c2e5842b0af2 0xe7442484ad14c2 0x21341fc83f1106a 0x25b432f894b0706)) (q (w 0x146c42845818cc2 0x1bd60cf85230a12 0xa404a842912c5 0x13544248a61091e) (w 0x160441a85c5073a 0x1bd42b983f907e2 0x269c49a822d045e 0x199433388cd1296))) (q (q (w 0x1e9c42688230cbe 0xe0c2a381df0ab6 0x268a4f3c54f0a8a 0x8b4570819f171a) (w 0x23724f9c2a1119a 0x1ac426a847508e6 0xb342ec862713e6 0xc2c2e282d50e82)) (q (w 0x279c69383250586 0x15140ef84cf0fee 0x208c2a7855d0a8e 0x14d43e087a7109a) (w 0x15e437542d59096 0x123c18585c70856 0x21241c18581095a 0x77c02285b70a9a))))) (q (q (q (q (w 0xfc41168231106a 0x311437a83e707ee 0x269c49a856f0ae2 0x199c466894b12da) (w 0x208c32f86610cca 0x40c5308848899f 0x153403b838301ca 0x189c4f948dd9096)) (q (w 0x77c11681c10bb2 0x2134466894b11ba 0x13524f9c2c30f4e 0x300433a85c70862) (w 0x15c40e583f7031e 0x1b7437e8c450ade 0x1fdc3b289f30d62 0x2f24185830f061a))) (q (q (w 0xb542678d27064a 0x2134411884b0a6a 0x68440787c10f4e 0x279c69287f685ab) (w 0xa941548d2705ca 0x153c2a381df045a 0x133e32788cd1096 0xc946928c950fed)) (q (w 0x16bc2b786e7117e 0x193c2678a930a46 0x2144323884b0f82 0x1412267c7dd0b52) (w 0x197c69383250592 0x133e42587dd099e 0x237429681f712e5 0x16be4a585059526)))) (q (q (q (w 0xa3431d89890a09 0xb1c15285d90c5e 0x2b542d7865f1a4e 0x1d942d4864710a2) (w 0xc0c187830d0fee 0x213442584cf0616 0x1f7442987c10f4e 0x133e0818b26851b)) (q (w 0x203c42982d50519 0xd7441a428d8342 0x21440dd838b0a42 0x1d9408189a31092) (w 0xbec18782f7195e 0x14e401981df09be 0x6144268823149a 0x14d42bb87f70aa2))) (q (q (w 0x77c65742d59096 0x1bd45b7822d1346 0x72c17d830b061a 0x349c192856f188a) (w 0x22fc4b389350dba 0xb5436a86d3135e 0x212c29a85770fee 0x203c2a887a7109a)) (q (w 0xb5614681a10f82 0x2f641c5879b1069 0xbdc3b281031092 0x349426f82fb061e) (w 0xe0c01987f703be 0x208c5268d0f0a72 0x14162a88185109a 0x3494270830d0649)))))) (q (q (q (q (q (w 0x109c69387f7058a 0x1b544d788bf0dba 0x16a4428884b0a0a 0x203c14682d50fba) (w 0x2b820d0c1a10f82 0x2162146c5d90c4e 0x2a409c41a18342 0x141603288ee85ab)) (q (w 0x17c4c9854307c1 0x16be1f383fb0e3a 0x12f442484cf0ec9 0x34a267c4a7095a) (w 0x734160809f0152 0x98c133826d0396 0x1a7c67e852908ee 0x187c31a86c90bf2))) (q (q (w 0x12f425a8c011a3e 0x135c2ad855d06da 0xc0c578857109b2 0x19944d386630bfe) (w 0x27e5e48667126a 0x34e1f885af1069 0x264410e852d0cd9 0xf641c1834312f6)) (q (w 0x8e441a8045182a 0x1fdc0fc850511de 0x212c68e80d3013e 0x215c4d184eb036e) (w 0x193c427884d1046 0x27e3e08853130a 0x15242e181f51999 0x2e9c41a839d11ee)))) (q (q (q (w 0x156c23584a7096a 0x148c29285070a9e 0x15c426c84d71092 0x21344118b1315e2) (w 0x24d433289a710a2 0x212c68e8bc90cce 0x1c72069c85309ce 0xfec2c088350d02)) (q (w 0x99e1f383f707e2 0x34741818bc901a6 0x20d2069c8531096 0x12b425a84cf174e) (w 0x135c29285070ab6 0x213441185730ae2 0x24d4133850590a6 0xc943328667134e))) (q (q (w 0x1fdc0fc8caf05f6 0x21444258d1d01a6 0x214c4c2809f09ce 0x139c428409f8f82) (w 0x20d2069c5a90c8e 0x15241ca839d16ba 0x1a0c33581df03ca 0x31dc3388975045a)) (q (w 0x153c2ad836d096a 0x15c426c84d71092 0x21344118b1315e2 0x269c4298985119a) (w 0x2f2433389350cca 0x20d20f2c84b0a6a 0xfdc1f88581155a 0x2f240f2826787ce))))) (q (q (q (q (w 0x268c3ee809f0606 0x214c069884b0a6a 0x31dc31a85ce83cb 0x135c2ae836d1802) (w 0x24d42b9857109b2 0x16be3328667134e 0x347c41a83630059 0x135c25684b9099e)) (q (w 0x214c426882309b2 0x69c2e745f98d0e 0x186c2ec86330c4e 0x1ad44d385730396) (w 0xc9c185830d0bf2 0x208c2d78d35064a 0x261446687a7109a 0x16be3fb884b0a6a))) (q (q (w 0xf840ef804513ad 0xfdc1f385810a92 0x17e642583f1106a 0x18ce2a489c507c1) (w 0x150c17b80e51a55 0xbec31986638706 0x14d44a588cd0bf2 0x212c1f8883507ce)) (q (w 0x11463b82308bf3 0x153c29f856f07c2 0x233433289a70bf2 0xfe41f389a301a6) (w 0x14fe42583f1106a 0xc9417d86631559 0xf9c1f888350a7e 0x14d40f287f70b5e)))) (q (q (q (w 0x252c4d184eb1096 0x214c06987dd013e 0x20d41ce854883cb 0x12d41168ba703be) (w 0x1494283854f0ab6 0x15c426b88490a12 0x21344118b1315e2 0x269c4298985119a)) (q (w 0x2f2433389350cca 0x27c1818bc904ce 0x212c29a88510fba 0x214c06981e509ce) (w 0x269c49a850484cf 0x1152282c6650cce 0x198a29fc3270586 0x153c319858105f6))) (q (q (w 0x20d426784d50522 0xf9c1fb83f907e2 0x199c282896d126a 0x99c3fb853f0cc2) (w 0x139c428884b0a6a 0x208c04f81e50aea 0x252c4c288cd109a 0x216442980d30fba)) (q (w 0x26c204fc1a1101e 0x347442541e580b2 0x61468787c10aee 0x1e6a133c7f710b2) (w 0xe2c09d8835008a 0x40c07f88490f0e 0xc3c17b876501ca 0x212c69284df05f6))))))) (q (q (q (q (q (q (w 0xe0c29c81df0066 0x21344118a4d0aa2 0x216429884e9030a 0x22bc4d7809f04ce) (w 0x135a019c1a1101e 0x13aa04fc5710b8a 0x20d438e81e50a7e 0x27c1f383f107f6)) (q (w 0x14d45e483250fee 0x34c42588590fba 0x197c0d0880f10a6 0x27e01986dd0d62) (w 0xc94185830d09c1 0x216421387f71a4a 0x140436e865f1096 0xcc04f853109d2))) (q (q (w 0x1582019c80f0342 0x34c42e4409f876a 0x191c64a85950b3a 0x19e40d681b70fba) (w 0x197c32782e110b2 0x1cd20d0c66112da 0x77c0fa82e5199a 0x34c3ee81b70472)) (q (w 0x68632f864f0342 0x92c3e0824318ad 0x34c13287dc84cf 0x68419182c304ce) (w 0x212c68e88530486 0xc0c019824b0f82 0x27220d0c859101e 0x21442d487dd036a)))) (q (q (q (w 0x1c7412181a104cf 0xcc12587c104ae 0x6d43ee41a1901e 0x34640fc80d30472) (w 0x1f0412181a10fee 0x214c40780330496 0x6860dc89c881a7 0x26bc29c81df1669)) (q (w 0x154418183230cbe 0x61442588591a3a 0xcc12587c10486 0x28b20c2c0d3101e) (w 0x1bb4199836d0b32 0x276c5bc8b6f0ad6 0x1f742a885a5058a 0x19e40db884b10b2))) (q (q (w 0x90c3d3884d0a02 0x92c3e0825504a2 0xcc18f831b01a6 0x90c0c28267101e) (w 0x95c38e824b0f82 0x6820c2c80f0066 0x1c7412587c10486 0x13a4407803304ae)) (q (w 0x6160698531030a 0x33c447a80131391 0x21442d489a30fba 0x68427442678342) (w 0x14c40c287f704ce 0x95c3e0871d01a6 0x203c01982430496 0x34e25684d68067))))) (q (q (q (q (w 0x6162ee867d0695 0x2ab2133cb2b0cc1 0x1940ff431b87ce 0x32f40da823e863f) (w 0x109e1ce8aac8667 0x26bc1748b310a79 0xcc42a44cf8c9e 0x138607885d08067)) (q (w 0x139c282c1ad18d9 0x14fe30d855e8a6b 0x2fe22afc3e71431 0x1be420f456184ae) (w 0x14cc24a456b8b26 0x262457f45778b9a 0xfec069458192da 0x2241b4896281a7))) (q (q (w 0x172c1d98025086e 0x4ec09c84d509ae 0x24d437e8119022e 0x1954327860b0c2e) (w 0xc2407384bd05ce 0x3d42568b82804b 0xece1fb8cb48113 0x1f4a2d7c8af0275)) (q (w 0x39c17345f9895e 0x18ce0dc823a8c17 0x198e19182a305cd 0x193c11682a905c9) (w 0xa945e242a9919a 0xaa432f89190546 0x3b427042a98606 0x176a336c5d909c3)))) (q (q (q (w 0xdac294404d809a 0x82410785710ade 0x19f666e87868cf3 0x1602340c8ff045d) (w 0x3d44b084ad01ea 0x1bb61c58ad68d3f 0x1bd6109821d0a91 0x154431584df0a75)) (q (w 0xc9432f89af03ce 0xb9226fc3030496 0x24c5a4462b83ce 0xb9a37cc2e905ca) (w 0x22bc32788b91206 0x1c7607a83250cbe 0xa5e14b829d0571 0x160239ac0511215))) (q (q (w 0xa0c510479b8966 0x1f061c589fe8f4f 0x8c23e9c5030add 0x194417447dd8a12) (w 0x8ba328c1e7121e 0x9c2426c2490096 0xc5454746f18de2 0x12b451b48dd8626)) (q (w 0x23de1a1851e91eb 0x1b6e17a86db05f1 0x8fa47fc3f70dd5 0x8fc035490380ca) (w 0x1140cf822b12c7 0x24c378422b8486 0x115c55140938306 0x2c52378ca6509aa)))))) (q (q (q (q (q (w 0x1bc6378844f08a6 0x18644c28cd107b1 0x263a4b9c6bb0d62 0x25cc26c845308a2) (w 0x263e25685ca92e7 0x15224e2c047124d 0xc3c3b145638ac6 0x276e4fd806a9393)) (q (w 0x1dd24f3c1f91959 0x7dc2b149f38b46 0x2806032824093ff 0x1ca24e2c2491389) (w 0x286661f871b07e2 0x1faa510c52d0a3d 0x16ac39b4a2d8b56 0x29c612c823c946f))) (q (q (w 0x31ec3be4aad83e6 0x2b860cf88f6957f 0x113466e80b10e61 0x2bfe028813c8163) (w 0x6a411f4b15815e 0xb740704b2784b6 0x6cc5be40218042 0x92402589d69657)) (q (w 0x2af61258abc9663 0x2ed6406804b0e2d 0x10125e2c5a110dd 0x318655e8c3f9452) (w 0x31b62028a291509 0x101263dc24b06f5 0x298264ac3f10eb2 0x12b438f4cad8716)))) (q (q (q (w 0x31ac3cc4cb18e5a 0x2334156823098d7 0xc3c44e4cb58cbe 0x24dc47d4cc18ee6) (w 0x16a43924cc3880a 0x12dc33b4ced8e26 0x129c26b44b78976 0x197c07285ae8977)) (q (w 0x1bc607a86f08b5f 0xd260d28c710691 0xb9a638c5a710c1 0xb0c15f4cf38506) (w 0x8c41938cfd833e 0x345e181869e9a1f 0xba268dc5a91001 0x199c32a83250452))) (q (q (w 0x348e18580929a3b 0x30ca692c5ab0fb5 0x7405f80590376 0x349e1f3807e9867) (w 0x34a619188fb1981 0x1f5263fcc7f0c7d 0x12b43784d2b81ea 0xe4e01883928de3)) (q (w 0x34b615282a71a09 0xc9c65accb51339 0x17f405b4d2f9a5a 0x6040bf82328bfb) (w 0x254432f86629a63 0x3ea331c611115e 0x3ee04a85d70c06 0x175e0b3816f0e19))))) (q (q (q (q (w 0x1e52301c1bb09d1 0x31ca69ac523026a 0x124a639c5a90b4a 0x210a587c495161e) (w 0x101269bc8410aa2 0x168c4484d39926e 0x1d92428c9a310a2 0x28c06f49f393e6)) (q (w 0x12b44314d3b8906 0x16a440b4d3d9132 0x35060a8875e9a7f 0x1d7a384c1e70e11) (w 0x25542e34d43895e 0x351e109819c9a8b 0x1fb256dc5a515b5 0x2cfa66dcadb19b6))) (q (q (w 0x22526a4c4af128a 0x1e626a5c80503ce 0x1e626a6c8091216 0x1dfa69ac7931a6a) (w 0x20126a7c7f500a2 0x16844464bcf979e 0x354e639877c9aa3 0x97a6aac4fd1919)) (q (w 0x281a12fc1df0a9e 0x5b440d4d578dfa 0x55c39d4d598e9e 0x5b43984d5b82ba) (w 0x16a43a54d5d82ba 0x5443974d5f8e6e 0x5843aa4d6182ae 0x6726b0cd610e62)))) (q (q (q (w 0xfc452b4d639106 0x359e42f819c9acb 0x6726b4c5a1102d 0x8645b247238e46) (w 0x12f44234d6b967a 0x12f43b94d6d8ec6 0x11c442c4d6f913a 0x5ac3984d718ea6)) (q (w 0x55c3854d7382b6 0x21226b9cd730e1e 0x169c449484998e2 0x11c43a54c7190b2) (w 0x20dc025871e9aeb 0x277e4ef8ad29aef 0x1dca6bccd37108d 0x17326bdc74f02c2))) (q (q (w 0x28ea6bec8471a6e 0x1a946324d7f81ca 0x4b422380a48d4b 0x344e74d818252) (w 0x284e50982be9b07 0x2dda6a6cd4d10d1 0x1444c34d8580b2 0x20240f38898930f)) (q (w 0x36262d0888e9b0f 0x16844224d8b9136 0xd642334d8d907e 0x36462d088929b1f) (w 0xf626c9c35911d1 0x259c4c282310a1e 0x2fe46cac6e70dba 0xfec5064d97849a)))))))) (q (q (q (q (q (q (q (w 0x1f2612687c89b33 0x366e0d881db0a35 0x67248dc91b045d 0x169c4294d9d8eda) (w 0x11c442a4d9f911a 0xfec3b94da18e9e 0x281c4324da38e1a 0x1dbc2d387649b4b)) (q (w 0x1ce423887f69b4f 0x1cbc23887648fef 0x31465e81469b53 0x2f860dd8be09b57) (w 0x51a6d6c0c51591 0x36c602a8daf8192 0x33fa66cccd90e55 0x89c6854cff8446))) (q (q (w 0xdf627d837c9a17 0x2dba058c2a10161 0x13d429f4b6f89e6 0x27e27a809e8a7f) (w 0x34224e2c1591389 0x5440124d0982b2 0x19e60c58678804b 0x1632134c18304d1)) (q (w 0x59c5524db389ce 0x35260a88d48954b 0x2e1a6dac3f307ad 0x6725c3c0c9020a) (w 0x154443842198432 0x36e60578a5a9b6f 0x79c6a5824d0e4d 0x36f606289e49b77)))) (q (q (q (w 0x1da247cc3f511f1 0xd0c591414d829a 0x36fe1fd8cb09647 0x23e26e0c1df05d1) (w 0x107424f48f9849a 0x182e184860a9b87 0x18a62f98629034d 0x13d463441838306)) (q (w 0xa140df818309e2 0x1c2417482330412 0x1b3c31e81e7121e 0x3d4308861512a2) (w 0x1e020c1c0510e6a 0x1c5a0dfcd5b1aba 0x31ec119428582d6 0x5b439c44f1845a))) (q (q (w 0x24d463e47098fe2 0x299e02d8a6698d3 0x31ee2568b71131d 0xbd45edc1df17b5) (w 0x23841924dc585f2 0xa16142873a91c3 0x20426a0cd410f01 0x5743aa4d439a86)) (q (w 0x1e126a0cd4102ce 0x1e426e3c80d02ba 0x9826e4c81702ba 0x14244a14dcb8dea) (w 0x1a1462349438a0e 0x37360b88c8a8d0b 0x1d7a554c3831551 0x1c2a6e7c81f097a))))) (q (q (q (q (w 0x1e126e8c16f02da 0x13126e9c79318ca 0x59438b4dd58dee 0x20522ebc5d70ebe) (w 0x345a3c7c78f02ba 0x23941734d1792a2 0x239633386550646 0x8fc12081d71855)) (q (w 0x376600b84669baf 0x376e5de8423143d 0x355627c81991aa9 0x162c28f85c10579) (w 0x117424f42bd9796 0x23ec12586389bbb 0x377e125856e8c73 0x1e143b1860b0fe9))) (q (q (w 0x378e2a786ee9bc3 0x174a66bc24319ad 0x2a458645d383be 0x2c6058867c9bcb) (w 0x23e233ec551169d 0x2f453348f98096 0xcf420d83a094cf 0x1ca40b4874e969f)) (q (w 0x37a605c89e49bcf 0x22826f5c2570d99 0x95c38a435386a6 0x37be18186cc9bdb) (w 0x1f526f8c0e505cd 0x37ce3f787eb15e2 0x31926fac3c30a89 0x319443446858d0a)))) (q (q (q (w 0x1f526fbc899108e 0x27741744d1b9a36 0x36966d2886293bb 0x37e61c581e71281) (w 0x26246fb84931b49 0x71430e4dfb92da 0xa2c10184f70d2e 0x172c21584151792)) (q (w 0x4446446978646 0x207c2a88c809193 0x1d7c4088819101a 0x25c34b4c819036) (w 0x37fe07a84929bfb 0x2452614cc291419 0x16a44304e019192 0x79c1544e038fbe))) (q (q (w 0x1d14672878a9c0b 0x16a44464ce59ae6 0x371c41c4d738fd2 0x21c40ae88189b8f) (w 0x38260ae88109c0f 0xe2342c0f50d09 0x204c43987211922 0x20340b7871a9c17)) (q (w 0x32446f54e0d9072 0x21cc43887210606 0x5bc4084deb9026 0x5bc3934e0f8e3e) (w 0x384e04784e49c23 0x7141288283054e 0x2f2419188b905ce 0x1c1c45f86190bca)))))) (q (q (q (q (q (w 0x203407a83031afa 0x1e1441d8843106e 0x2b5c4aa8a069c2b 0x21c4669878b0606) (w 0x385e409887310b6 0x2a470cc6a911c9 0x382670487889c37 0x3192703ce070f25)) (q (w 0x251c5754e1d9296 0x3ac1848d129c3f 0x2042711c38b1c43 0x18ec181898918ca) (w 0x1c9a328c90f0ca2 0x194440c816f17fa 0x114072806100d6 0x52c05e81470286))) (q (q (w 0x357c0b68bf28ca3 0x2eee5dd88109c4b 0x389e40c816d0e99 0x38340b68bfd0e7d) (w 0x35f4382893509aa 0x38a6423880d0606 0x2a2440d83f109b5 0x10ac2ac840089b7)) (q (w 0x17340e287b11102 0xa2c5758a07131e 0x1544171442b8606 0x136c215881b140e) (w 0x22fc632838b091e 0x1ac44d7894b0d76 0x10ae26a86b312da 0x136e40883031b49)))) (q (q (q (w 0xfc45a1cb430e09 0x2ba2715c86509b6 0x371c70a4ae984ae 0x24434b4e15908e) (w 0x22e46ff830305d2 0x1e4c3d7881901ea 0x17944a5896d0856 0x1ac435988bf0c32)) (q (w 0x281a34bc4d50d76 0x5743ca83f11686 0x25342694b438606 0x1e041f88ad71c5b) (w 0x381c1c58b431036 0x250234bce2b0d2e 0x2b8411849418096 0x2194376879495c3))) (q (q (w 0xe2c1718c648ddb 0x1c52171c9af1296 0x1fc4384816f17fa 0x33e405688b29687) (w 0x38be2d487de9c0f 0x1312718c9610b01 0x123a719c3370672 0x79c315853d15f2)) (q (w 0x26bc4a5864f0716 0x3846708887095f3 0x38440b68bfd0e99 0x38d606381469c23) (w 0x37443a281690e41 0x38de0a58b949ba3 0x22fc57585e50df1 0x139c1e38dd49c73))))) (q (q (q (q (w 0x25842c84b819702 0x1c1c21d84450bca 0x153c1e385cd098a 0x193c7184445894e) (w 0x2baa4b0c65f0cc2 0x22bc39a4dd58586 0x2baa718c06b0cbe 0x2b92490c2e71242)) (q (w 0x1aa71dc3f3128a 0x74c6ff4e3d80a2 0xc0c6be41d381ea 0xd0c6234e3f901a) (w 0x102437e8463130a 0x39061f885e7140e 0x3804064811d1611 0x380635984049613))) (q (q (w 0x390e5038af90df9 0x1cfa722c36d16dd 0xe245a2869508ea 0x125404b84090852) (w 0x15d422682e70926 0x134436643899076 0x3134035824b09be 0x17944a5838901ca)) (q (w 0x38fc71487070dfa 0x20844218841101a 0x1baa1c4c8391076 0x10ac2fa843107da) (w 0x308c6ac44d18716 0x164420484d10296 0x155c2ca8873105e 0x172c5038263050e)))) (q (q (q (w 0x1bf403582e70b9a 0x1aac4a581e70bca 0x15d41c58c651a26 0xba46fe82e689a3) (w 0x1aec35985e51bf6 0x17d62028929080a 0x1ebc44a88711c22 0x13462ba896109a2)) (q (w 0x135c34ac3ed0d29 0x199c4a58935091e 0x7142004dfd8cbe 0x37f45758bc90516) (w 0x15641c5842b0862 0x155e2e685cb0aae 0x135c21483e90d29 0x1c144a58935091e))) (q (q (w 0xe2c21585570dfa 0x52c4958d588853 0x21cc3d888810852 0x13745c74557889a) (w 0x26bc2328a4d0192 0x281c2f386fd0812 0xb842ba838b0aae 0x1c9c0308af68aaf)) (q (w 0x1566125825700d6 0x2c4c0b686510e99 0x225443883f10ab2 0x134407280f70aae) (w 0x390440944d1889a 0xe24268881b1032 0x4d40e48e448713 0x1ac436e8a0d09a6))))))) (q (q (q (q (q (q (w 0x204c2a882e307e2 0x1e84406881b1032 0x7261818305060e 0xb9a171c5010712) (w 0x22e421485e5011e 0x345c0ae86ab0c22 0x22043ca86ed01ea 0x390440d85750f62)) (q (w 0x25842fa4307889a 0x20643c980f502ba 0x10a62ba87af112a 0x14dc09a8343138d) (w 0x26144d789a7188e 0x15441f886fd0e06 0x10a209ac38b140e 0x385c70a8307860e))) (q (q (w 0x131c5c081c905c6 0x15d4253844d0a02 0x13461818bf285c7 0x155e2a88d4518c9) (w 0x5cc58982570e49 0x3945e045598296 0x205c1f88559172a 0x16a40ef886f111e)) (q (w 0x129c1c4801b0a92 0x13141dd83c70812 0x2c245fa8aa70876 0x2c2426882e3098e) (w 0x20a1c4c4c705c6 0x1cfc0bb80df024e 0x2a4068871b07ce 0x135c1618243008a)))) (q (q (q (w 0x243445c84d501a6 0x18443598aeb1792 0xc0c07a8d1712c2 0x210c40687851b8e) (w 0x385a041c4a71072 0x326a06fc44d060e 0x95471c412785b2 0xfc42028b130d76)) (q (w 0x49c0df8b1304a2 0x1e343c58c7307e2 0x162c0e98d530f2a 0xeec2a4854503be) (w 0x102421d84c5078e 0x15d425380df154e 0x37e26383890106 0xc1e503895518c9))) (q (q (w 0x10243658c7903a5 0x11141838429154e 0x206c3c0881301ea 0x129c22680df102a) (w 0x131c1c480831c66 0xd1c1d386ea81bf 0x1a142ab8431098a 0x13a440c86970dee)) (q (w 0x205c4058575094e 0x3d4409881b07e2 0x356c20241d38f02 0x252c2c586b1024e) (w 0x10243658dff163e 0x16a43eb81d3154e 0x206c3c088171026 0x37c1818305102a))))) (q (q (q (q (w 0x131c71983890106 0x20e253844d05c6 0x184406fc9510d3d 0x55c05688d283a7) (w 0xc1662a879485c7 0x24d42028b9b1c11 0x216c5c084db0e0a 0x20c4328837094e)) (q (w 0x94463c86f8868f 0x2f2457584db04aa 0x16a445f85e512da 0x217426b86bb0d66) (w 0xe26408830310ca 0x383c5dd88c9153d 0xf1c1e483890296 0x10ec36584c50782))) (q (q (w 0x217c2ba84a7154e 0xfc4719834710c2 0x20c432883710b6 0x5745508ad68107) (w 0xd1c5cd8798868f 0x2e041f888990716 0x21a442384a710ee 0xd1e041889d103e)) (q (w 0x30421c4cc3b00d5 0x1e62214c8931612 0xfc42048429158e 0x129c2638877154e) (w 0x227440f884710d2 0x37ba041c3470106 0x1a5c70b43478496 0x38fc0b68b708853)))) (q (q (q (w 0x10c641c880d0e7e 0x21c2222cdb710e5 0x3562268c8731c86 0x15d42158af91aae) (w 0x92c0b68b128ab3 0x22543a683f11032 0x724268c4d10ab2 0x17d6715885a8ab3)) (q (w 0xc1c0b9805b123d 0x19464398deb10e2 0x1a5621581351ab1 0x22fc40c82c91699) (w 0x1d341f884d30d76 0x6c3288695112a 0x156403585bf1996 0x10c421485f50392))) (q (q (w 0x11342808b810902 0x131c2358575094e 0x345c54541c98106 0x18aa2acc7851b8e) (w 0x1024131848f129e 0x172c2ca858d0b1e 0xc0c1c58af90dfa 0x1aa34ac81310e2)) (q (w 0x204c34a83030ca2 0x1a566d88e248ca3 0x323a34bc14b1ba2 0x10ac6b9869f8b7e) (w 0xc0c268806b0d2e 0x12042358575094e 0x38940228dae89a3 0xe2c2158a4b0296)))))) (q (q (q (q (q (w 0x194426888191036 0x13a421884c70aea 0x20c23584810392 0x129c21885f5094e) (w 0x10ae041848108d6 0x20e441b85591019 0x129c226842b0852 0x10a6041846b0aea)) (q (w 0xaec0ef858b0a95 0x1f6c37c80c91426 0xb0c16482cd041a 0x17944b68b4d0b9a) (w 0x252435d86b3117e 0x1cfc181816d09aa 0x15d441c883b101a 0x24f42c589048857))) (q (q (w 0x3940a480451676 0x2f243f089610192 0xc0c437824b0b52 0x16a4647801a8863) (w 0x10c42a244d18b7e 0x10c643784d100d6 0x37442d48db10fc1 0x21bc43984310296)) (q (w 0x10c625384811026 0x31e417282a30df1 0x2bac2e681c5041a 0x13dc45f85e512da) (w 0x25245b986bb0d66 0x1a5c268c30309aa 0x152e240846b094e 0x32448a811d028d)))) (q (q (q (w 0x15445282308ab3 0x156402283d90a1e 0x206c1f8869f00d6 0x1ac43eb8967130a) (w 0x129c26a85a90d76 0x17d640b808308d6 0x52c0b586950e2d 0x10c42a5873b0bea)) (q (w 0x120421584c70aea 0x72421484a708d6 0x110426283c70776 0x92c432442b8106) (w 0x25243ef869f00d6 0x216c0b683030b52 0x10ac3a1881110c2 0x12040e4846b094e))) (q (q (w 0xccc035442b8106 0xb0c439824b0863 0x1f845e48aeb0486 0x3d40aa8e0712c2) (w 0x204c3c587450606 0x152e24084a710b6 0x11ac1dd83c709a1 0x16fc50944d1894e)) (q (w 0x16a405484090fae 0x1e0440b88b91bfe 0x18644a584d11022 0x6fc26a86bb0d62) (w 0x1204214842b0a96 0x11ac2ba84a70392 0x7260418441098a 0x1b1a214c5510f81))))) (q (q (q (q (w 0xfc4432442b8bd2 0x1bb444a44d1906e 0x17a61c58a4c8a97 0x17d642d87350f15) (w 0x19460ae8a6315ad 0xb2406b842d0829 0x17743f780a90d32 0x1141a1891508d2)) (q (w 0x102444e8a4b114e 0x3d407b848f0f32 0x37dc1c580e501f2 0x1ed42ba844d1132) (w 0x180443488471066 0x1ac44a589850d76 0x12043a9816d09aa 0x15ca07bc4a708d6))) (q (q (w 0x1ac022824b0fba 0x25da07cc69f0ab2 0x6d45698b27187a 0x114396806b0812) (w 0x3d457287351bfe 0xfc407c87991a9a 0x259c2638869113a 0x1ac44a586bb0c32)) (q (w 0x5b426a86b5134e 0xb8442385a90fde 0x11ac25384810ea6 0x207c07b8b811126) (w 0x20e0e4808310ee 0x2a4a07bc3551155 0x21c207cc4f909f6 0xc0468941c99c4e)))) (q (q (q (w 0x17e43b1435581d6 0x53c3c5442d906e 0x1a566a088130ed2 0x1a5e3c283f10f29) (w 0x235234fc0cb1751 0xa1440946cb84c6 0x337c17342859ba2 0x1c0e480881a8ddb)) (q (w 0x1aa38dc1b5057d 0xfc46ac47af9322 0x2fd45a0858c8f83 0x211a452c4e91ae6) (w 0x37644e748d59392 0x1d3c16487ea9203 0x247e4a38cf6920b 0x30aa495c5a90edd))) (q (q (w 0x2ca45af494784ee 0x319401480fa929f 0x26144a583d7091e 0xe2c1f984d70d62) (w 0x1e4c3c187790e1e 0xbdc4a382f481f7 0x255613c8c3a928f 0x38ec09d86a50e4d)) (q (w 0x6ec06589ce8d4b 0x5745a1877e92c3 0x1ada4e3c7f10ff6 0x272658482790192) (w 0x3724607815d17e1 0x117c35b4a4b97ee 0x26fe07f89be8d6f 0x2832531c3f11129))))))))) (q (q (q (q (q (q (q (q (w 0x24d436e8405063a 0xc761f886d3135e 0x28340178e1d0db9 0x1b0c31b8b7903da) (w 0xc74526853b09c6 0x15441f8830d0616 0x20143fd838b026a 0x200c3fe88090fe2)) (q (w 0x89c280879f0fea 0x14b414f8c9c83db 0x244c09081f30b7a 0x162c17a82f306be) (w 0x14b465c41218b0a 0xc4c18a819d0372 0x7b455384f90242 0x244a090c4a70aea))) (q (q (w 0x18de2dd81ed86be 0x34dc29c41218242 0x3ea361c8471082 0x6b451046a58d4a) (w 0xd7c0dc85209443 0x131c04181211517 0xfc418e86cc8243 0x1fec03585e90496)) (q (w 0x200c40487f1100a 0x2dd45e94a938fea 0x1f6c39f816d158f 0x2be641c880d1086) (w 0x2d5c2f489c111f5 0x21dc438881310e6 0xf641c58a629683 0x1a945a04a6387b6)))) (q (q (q (w 0x47403f891117de 0x1a9608784a701ca 0x1e643c985e90f29 0x18644d78aff1687) (w 0x2d0426a86bb0d62 0x2be43528d810296 0x2a4063800700d6 0xd7c4b08c5108d2)) (q (w 0x12045dc88a90792 0x13e41a28aa708d6 0x131c09084dd1526 0x1d32352c4a70106) (w 0xb8e3f4889505c6 0x11d4330896d0521 0x1cfc57c8dc717a6 0x203469b88430fb6))) (q (q (w 0x20e441d8821108e 0x4ec07d878a9683 0x1aac4888bef0c32 0x39408e849300fe) (w 0x2d0417a810f094e 0x2d7c46480c1000e 0x3ee03584a71736 0x47643881c909a9)) (q (w 0x13520e4c44510ed 0xe2c29b81c9037e 0x252c4fb86b1023a 0x39407f84930d4e) (w 0x11ac2408af905ea 0xf244b0806b01f6 0x162c26283a70782 0x15d435284090876))))) (q (q (q (q (w 0x131c09084dd1526 0x374a07dc4a70106 0x147a08ecc6505c6 0x3274296835f0366) (w 0x2a4c07d8313062a 0x131c04184a709ba 0x120455a40fb8242 0x283463086dd0e12)) (q (w 0xe2c12583f10aa2 0x1fc440287fb00d6 0xb8e3fa88031012 0x2502222c91f140d) (w 0x21cc390838b1922 0xd7c3dc46a590e2 0x92c0288c0a8f73 0x21cc5ab878b0e8a))) (q (q (w 0x2bfa48fc8130fc2 0x1e543a78941815a 0x55448f4a938fd6 0x247e409878b0e8a) (w 0x6fc26a894d0239 0x2be407280ff123e 0x31fc117411d88d6 0x5240ef80450d4a)) (q (w 0x5cc06382f71a16 0xab467146a58296 0x147469a805111a6 0x13c255ac3f1033e) (w 0x269c5498ab511e6 0x1ad44b38619130a 0x247c26a86bb0d62 0x4746c0814b0d4a)))) (q (q (q (w 0xd7c4b0806b15f2 0x11ac56a83c9094e 0x1adc51e411d8902 0x6cc28e44f184f2) (w 0xc541af819d0a5a 0xb8c56a87b9023a 0x3ec37b84c5067e 0x131c04184a70242)) (q (w 0x2a147048c3e81f7 0x147c4a3852301fe 0x217c1af81b91442 0x8e426e87ca823b) (w 0x90c0d68505135e 0x36943668d670dfa 0x47417d8313062a 0x21941f888630aa2))) (q (q (w 0x38244df8bba823b 0x216c08e87c318c2 0x204443188650aa2 0x3ec41b88690ff2) (w 0x3ee2638083094e 0x313208ec0ff1181 0x16a43ea412181fe 0x156603085588a3b)) (q (w 0x26bc453850b0bd1 0x57420286b1130a 0xb8c28e85590efe 0x200c1c584a70fe2) (w 0x1fec40488050fea 0x174c17b42e39002 0x155c2e380e50dfa 0x2752285c5510716)))))) (q (q (q (q (q (w 0x117c4a58bf70d62 0x11ac274858d114a 0x80c202895888bf 0x67462d840d1222) (w 0xcb404a81df005e 0x26bc49a85e70a76 0x1c1417d8315117e 0x171c28587070dfa)) (q (w 0x154422f85950aae 0x304c113838b17f6 0x13a456a84811ae6 0x135c2838dc888bf) (w 0x1a343588c470ada 0x252c2a883f1134e 0xe2c2478bfb0d4e 0x10245fb8d730a17))) (q (q (w 0x48422f8aa71826 0x1bdc2628bf5067e 0x3ec04182e309d2 0x205a22fc4a7098e) (w 0x38942d4855118c2 0x6c6098bfb1ae6 0x19f4359451d937e 0x165423584d517f6)) (q (w 0x142c204858d154e 0x14745258c131ae6 0x117c03584e917ee 0x131c17184a717ea) (w 0x240222fc0fb0106 0xb8c22f84f10196 0x3ec2748083098e 0x21844aa8e2e85c7)))) (q (q (q (w 0x3ec04182e30ff2 0x38bc4e48e0888bf 0x129c408885b18c2 0x218404187f9106e) (w 0x117c3e188690aa2 0x13a4171886310ca 0x2cd207dc4c701f6 0xeec4bd42e38486)) (q (w 0x1104553445f878e 0x20c68d44418876 0x50a278c0fb1702 0xbdc092850b818e) (w 0x10145fb412581fe 0x18fc49a850b0296 0x77c08e8045045e 0x1ac253824b024a))) (q (q (w 0x4965fd8bf301fe 0x330a285c05112f1 0x246a28ec16d0592 0x1440ae8dc501ca) (w 0x2fec1258bf71aa6 0x232408e8bf317ea 0x77c0358aa70b16 0x354c28584048aaf)) (q (w 0x2fcc48f824b1aba 0x120457c812517f6 0x1ac253855708d6 0x117c2a2854903be) (w 0xeec1e384c709e2 0x3ec5c08441098a 0x92c6a7822e824b 0x2c242c5838908bf))))) (q (q (q (q (w 0x13c63f881df154e 0x1f12285c0cb0e35 0x92c11685578a12 0x11ac2df850b00d6) (w 0xfc435d896709e2 0x1fec4e38805080a 0x129c3fa88010fe2 0x151409284c70106)) (q (w 0xeec1e3854903be 0x3ec5c08441098a 0x27fc6668afc8107 0xf1c1dd85450106) (w 0x49407d8441098a 0x3ee12b899c8107 0x6c3be41258092 0xb8e17183268883))) (q (q (w 0x13c63b9816710e5 0x142e3f0815d0ef9 0xb0416182631399 0x32fa2acc1b71766) (w 0x8f4035456d801a 0x3374058877c8ba7 0x179e2598e208163 0x19f63b783091001)) (q (w 0x20043c8865d0edd 0x12409e465d8e96 0x15c41078b6e8d4b 0x11c09e46b78ae6) (w 0x1ee61cb895c8d9b 0x2ee42768b7f1795 0xd644438397073a 0x8ee11d806a8f87)))) (q (q (q (w 0x226c33482430496 0xf9c27685430a46 0x148428f81550592 0x207462f875107c6) (w 0x31c060800d0026 0x191c1ac87c31bb6 0x8c23e1c2a119b6 0x1f4412687c51602)) (q (w 0x186448e879700ce 0x5ac48486bb12ce 0x1d441ff889b0e56 0x11ac2408bb910ea) (w 0x25741f38359110e 0x336c3e18a0f008a 0x283c46486470542 0xa8466d86470f86))) (q (q (w 0x92c65a88fa82d7 0x1f0e125881c87ff 0x1441258d2d07fd 0x1f2e18785ca87ff) (w 0x229615582a71399 0x336a479cb2307b1 0xa84323848116be 0x336a480c6470182)) (q (w 0x19da484c2a11736 0xeac48dc47308ea 0x33e426c8405156e 0x1a3432f86b107ae) (w 0x267430a88af04aa 0xb241f880ad027a 0x2adc1d7891a923b 0x1ac467c84d9080a))))))) (q (q (q (q (q (q (w 0x6721d7c3f10cbe 0x201c0498aad0502 0x192409c82af04d2 0x8fc0d683af115e) (w 0x90c12882550456 0xffc0358cdb110e 0x2b416481250e56 0x6fc48e804f008a)) (q (w 0x21d444d889f103a 0x20c43d989010ea2 0x317c0b58845110a 0x93c48d42698542) (w 0xeb444b897b100e 0x22142b88a0d0a9e 0x1b9c1c187b31062 0x22bc49a813909b2))) (q (q (w 0xc9c32f8667117e 0x4e469182ae875b 0x18643258cf915d6 0x8ac1348691117e) (w 0xfc405683d3075a 0x13c1ff806b0592 0x227c40e81bf123a 0x24043a888751136)) (q (w 0x211444288310f66 0x9a61508c5f02d6 0xc2c1158093055d 0x33e457583270272) (w 0x2b445f86190c96 0x12e45a540938592 0x1364202847308ea 0x9a404986910d76)))) (q (q (q (w 0x6fc1f8891d009e 0x21d444d889f103a 0x1ecc418888518be 0x21142d585a90542) (w 0x24e480875102d6 0x4045ae83830945 0x187c3ba88670cf6 0x129c25e84b9095a)) (q (w 0x1364202847308ea 0x16a441888850d76 0x24c48087510b56 0x8ae0b5884507e2) (w 0x95c07f8af70e55 0x292419388070eea 0x24043a882c915d6 0xeb640e82698126))) (q (q (w 0x8ae022822b117e 0x1dd4433817314e9 0x227a1d7c4bd095a 0x227a115c8750456) (w 0x1a4445f8045075a 0x5cc4cc422b8456 0x1cac02d8e35189e 0x2f4c1918ae900d6)) (q (w 0x207416480930c8e 0x24221d6c9010ea2 0x1364049864708d6 0x21d41d68667126a) (w 0x21141f88874875b 0x844254809e87a7 0x34c20283650716 0xf641eb857100da))))) (q (q (q (q (w 0x26144d385ed126a 0x197c33286670cd2 0x191e1648ae904ae 0x1ac45f805b04d1) (w 0x12b42028cc30d76 0x21d4323872b113e 0x207416483ad10ce 0x24043a888451062)) (q (w 0x8ac0b5809307a6 0x20740b6887482d7 0x226c480875102d6 0x8ae132806a82d7) (w 0x8aa134c2c30486 0xc8a115c243049a 0x9a61928cf704d2 0x83c0e0828912dd))) (q (q (w 0x15bc1188325064e 0x22bc4d3863d0cbe 0x6821d6c24b0c2a 0x96c13243d384b2) (w 0x1fb41e98c1d05ae 0x5a43a843d382d6 0x1fb416182d90cd2 0x19020b4c25702d6)) (q (w 0x2ecc0cf87d119b2 0x1fb412b8169057e 0x5a6650872b02d6 0x6dc3e88cd90461) (w 0x191e0b587ed033e 0x211466c88f707b1 0x269c2b085230c8e 0x197c33288cd130a)))) (q (q (q (w 0x1cac12b8ca1108a 0x192e030806a8ac3 0x4f233dc1a100d5 0x22bc4c288f791e6) (w 0xed40e68b249203 0x15c42b9806f09ae 0x22bc4d385ed0d62 0xfec0ad813d0c2a)) (q (w 0x1ac05f8bb282b7 0x8ac0ad8047039b 0x21d441888850e56 0x5ac3f682d91136) (w 0x1440e6415b90a2 0x21440b587ed108a 0x5ac61987ec839b 0x11b4229815b10a2))) (q (q (w 0x169c43a846f184e 0x2072115c797089a 0x227a2f6c87502ba 0x96c64f88071792) (w 0x99415c824304b2 0x1fb440e82d9036e 0xeb2484c88702d6 0x1f443e1892518ee)) (q (w 0x4f4457865f1212 0x17b444d87b3110a 0x7321d6c16b103a 0x1e5c0ad83ad0456) (w 0x11b4238846f0b4e 0x1134428845310ea 0x5ac3f68c2705b2 0x135c1da857082b7)))))) (q (q (q (q (q (w 0x7361fb86b10dba 0x4f409d808d016d 0x170c010852e816f 0xd341a0843d087e) (w 0x11c028872b108a 0xe9c0e688af016e 0x17ec2d683350a02 0x1194233869d0d42)) (q (w 0x33c16c80c308ee 0x11ac4188885110e 0x20740ae815b10ae 0x21d43cb816b0fda) (w 0x2de065899a8043 0x215c3cb8051108a 0x227a115c16b0fda 0x33dc33b82cd156e))) (q (q (w 0x221432f81cd11f6 0x21d440e87b31062 0x34041fb89a8866b 0xc9c36289750cca) (w 0x2ac068802f0ba2 0x4f4118813b045e 0xcd445788cd0456 0x20c444280210ea2)) (q (w 0x5740ad846b0f66 0x8643a8797103a 0x135a115c05107b1 0x226a19ac3e90956) (w 0xa6c2cf40218042 0xa6e2e182bb08ca 0x1fb413280cb10a1 0x263460a43ad82d6)))) (q (q (q (w 0x1fb41d6871a876b 0x1c6c3f643ad82d6 0x5ac3f680c502d6 0x219c1f38aba887b) (w 0x327c4f683df100e 0x148410984ed0a86 0x32f41ae856d1442 0x21440ad81b70572)) (q (w 0x1fb444380cb10ae 0x1e5c0ae83ad02d6 0x2a443a881d087a 0xfc4578889e88ef) (w 0x148c64f889b100e 0x15b44c88a210426 0x21440db82b9002a 0x5ac3f688870196))) (q (q (w 0x1e5c0ae83ad0486 0x211443a881d087a 0x5ac3f6871b08ee 0xeb416983d2875b) (w 0xf4e428816b0fda 0x267439582571135 0x30f43cb804507a6 0xb0405480cb018a)) (q (w 0xb5c1698c1d0586 0xeb416c875102da 0x207443a816b0fda 0x10f6073813a87a7) (w 0x135a23bc0ab0bb9 0x9fc1e9459f9356 0x1fb40da83ad05a6 0x30740f983d382d6))))) (q (q (q (q (w 0x5ac3f682d705a6 0x96420545ed875a 0x34c202872b108a 0x40c655440b895a) (w 0x16dc02f872a8bf7 0xf9c1fd8897108a 0x12f426b8a07080a 0x219c2fd8775061e)) (q (w 0x199c4b689350816 0x17b41e982e30cc2 0x1d440b6889b113e 0xb4c16b82d9183a) (w 0x21d444383ad0586 0xeb60b587ed103a 0x1d421e9c6810279 0x5740b687970176))) (q (q (w 0x207443a816b0fda 0x1fb406287968817 0x359457f45ed82d6 0x13404a845a8d03) (w 0x83c35b818f06ca 0xa243e285710396 0x1a7602289b0812b 0x1aec30c86a1827a)) (q (w 0x4cc0ad8681108a 0x1f44054840b0bda 0x8b2362c875075a 0x1a8442249098382) (w 0xeb43e880a90d02 0x102c2f6813302b6 0x1a7442246a190ea 0x4cc0ad80a90d02)))) (q (q (q (w 0xeb43e888750bda 0x79c188469d8816 0x15bc60084b71146 0x63c2ef86590dae) (w 0x81430e861b16de 0x1a7449283d30382 0x197c19383250512 0x1a8430a88af134e)) (q (w 0x136426a83f907ee 0x1ecc41888850d8a 0x102c054881d10ea 0x1f0c2f6813302b6) (w 0x4f234ec3ad0fa2 0x269c1938325012a 0x1ad445f86190d36 0x136454186bb0d62))) (q (q (w 0x226c3e1869d07ce 0x215c4d1885102b6 0x21d43d98831110a 0x2a41d687d1103a) (w 0x2562f681330816 0x2540b580cb0fd9 0x11d42398020812b 0x861d687d110ea)) (q (w 0x7842aa87d30a71 0xbc0e08ba48817 0x4ec118822f011a 0xa2430c8967027a) (w 0x193405582ce8aab 0x22142ec85f30ba2 0xb3e0b587b31062 0x19dc25b84a901f9)))))))) (q (q (q (q (q (q (w 0xe00185dd0c0a 0x8bc046802f0bb9 0x22bc4668aff0276 0x155434840fd80a2) (w 0x197c1158327064a 0x221423389010686 0x25440e87b31062 0x1440ad885708d6)) (q (w 0x12de3cb83ad0fa2 0x17b60f38bc91145 0xa3440386d70662 0x83c663861b16de) (w 0xc9416182890396 0x1aec45f8967064e 0x221c26487c90ef6 0x5ac3f687b3110a))) (q (q (w 0x1f0c04a881d10ea 0x14041d687d11136 0xb640dd82be8be7 0x2540b587ed184e) (w 0x18146c788568c0b 0x2542f9860588d6 0x89401a80708c37 0xa3435b81df06de)) (q (w 0xc9414481cb05f6 0x259c2f889a7064e 0x1aec35a854f117e 0xfec26487c90ef6) (w 0x186c30280718402 0x21d40b587b3110a 0x1f4444d87c3012a 0x207412e872b0a02)))) (q (q (q (w 0x1b7435b4225875a 0x191c1b681cb119a 0x1fb43d982bf02d2 0xb0c280809502d6) (w 0x158419283270512 0x21d439583fb044a 0xeb43e8889b0f86 0x1c42f94169903a)) (q (w 0x2214395825d02d2 0x207443a816b0f66 0xeb43e8889b0f86 0x154444f40718a02) (w 0x1f443e182e10b9e 0x17b440386f3075a 0x177c198862f0db2 0x83c14686b70bb2))) (q (q (w 0x15c416182890396 0x259c4d38327064a 0x136435d86b5117e 0x1fb43d988850f8a) (w 0x25440e887502d6 0xeb43e8889b0f86 0x72e0e58b6e82d3 0xa32107c5c5113d)) (q (w 0x79442242259212 0x21d40b483e707e2 0x5a603885011136 0x1f443e18b9d096d) (w 0x21d41f88169075a 0xb645f0425d9136 0x12dc12e8857184e 0x21d40b587ed07e2))))) (q (q (q (q (w 0xeb43e8889b0f86 0x29a4613425d82d2 0x21146c7885702b6 0x1c40b4846b04ba) (w 0x11ac05b4071812a 0x1c4428816b0fda 0x1c405b885082b7 0xc920b4c16b0fda)) (q (w 0x97645f83270aaa 0x2ac06b808b0271 0x219c1cb8b608117 0x1cac0b98775095e) (w 0x136426a84c907ce 0x1c4428889b10ea 0x1145bb433182b6 0x1c44288887012a))) (q (q (w 0x22fc4b38d0e896f 0x17419881468aab 0x214444381691772 0x1aec264872b00e2) (w 0x2543e184b70aaa 0x1fb440e83ad0fa2 0x21d444d815b02d6 0x83c284856e8663)) (q (w 0x18f432f8231064a 0x207409d8615115e 0xeb43e8889b0f86 0xb3a107c0711122) (w 0x347c492831101e2 0x18742ef819f0cb2 0xb2c1668113057e 0x221419383250586)))) (q (q (q (w 0xfe43a887b31062 0x224436a840b09b2 0x2ee428b8897041e 0x1324395888702d2) (w 0xcc43cb807110a2 0x21d40ad86bb09aa 0x226c3e185550dce 0x20741d687d1012a)) (q (w 0x44e25b816b0fda 0x243c05581e90005 0x22bc466813d045e 0x225c10781130cbe) (w 0x1ecc41888850a2e 0x5a45dc83a70ea2 0x1b9c0388851110e 0x1cac26c83f909aa))) (q (q (w 0x12dc2aa86bb0992 0xeb43e880950f86 0x56c0b587ed103a 0xcc43cb88751136) (w 0x1aec264872b00b2 0x5ac3f684b70aaa 0x1f0c04a881d10ea 0x56c1d687d11136)) (q (w 0x21440b587ed14e6 0x2b3c62e400380e2 0x44e233829b06ea 0x27a0adc48105b2) (w 0x1e5c2998473075e 0x2af426c804519b2 0x26d411688a70456 0x23344c289a7126a)))))) (q (q (w 0x199c29285090402 0x19a460e865f0cca 0xb4c16b88fb1986 0x119c1a181130586) (w 0x1f443e1881d1062 0xc42283f11122 0x56c3a8889b10ea 0xeb404a807110a2)) (q (w 0x1362089c16b0fda 0x84028825d0d76 0x1ecc41888850f2e 0xfc43e887c3103a) (w 0x226c43a8003108a 0x1c4428815b0ea2 0x5ac3f683ad012a 0x43))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,133054799429664),(2,936845490254913676),(13,12215115830),(16,133051511095328),(17,7711639835105849180297),(18,2535548817783202240660741470543901),(22,827043686533867342118183862342),(25,1753174),(27,309517654212968340240143351840),(28,309519165923712737481087778833),(38,122406174417886809864421391),(41,193138595101796551330933891082),(52,309519165923712737481155018784),(53,1425454),(56,133056410042400),(59,1058470169796755610),(65,1094496220117393614),(68,309514329630138465305336471574),(69,708186330525489717430808944659),(73,133051511095351),(74,16241582194),(76,127242468005662085500534803),(78,819708464737247286),(79,307042076882487431396084695084),(88,963870386419859479),(91,118761685901495),(105,106390084321065885076029457),(106,14020088496554242351149),(111,1032515439619671655611281924127),(123,1026938926232314009),(124,1892581),(125,279794095989244148338743451662),(126,8377647825138995449960361045000223),(137,133055403409440),(142,968376734893449358),(144,968376735967207581),(146,279798327561762279809043578897),(147,118209782366361),(154,4685546137609459657245335354990652),(166,702614320642777113),(181,16241279031),(193,2170470394864720200476963125854239),(194,252565762575990229080561827850),(199,14905419600110310195234),(208,127005405601937),(211,1324114369164148775),(213,96768768680078),(223,86871619936289),(225,127008761307311),(228,15704367200),(229,31738066224965565326655522),(230,15200626076826045120544),(233,710651029405472784137509625887),(234,128104850071694),(236,7933032294136094572686),(242,127007553347729),(246,127558852731055),(247,10994736874783114616842),(248,10994736881380184383498),(255,1053944579131490446),(261,212523165492200682788326650029407069528578917757329434),(268,1067478468093370536),(274,411078048925822023393198867443441444667426),(277,12322785372643577421855),(283,792729753094504593),(285,792727004046802990),(295,15089733922307694649371),(297,11806479192865420779552),(302,71946493676246668789299004826024402958),(303,71635164107590728847581198),(306,1040432681274704047),(307,1445724207648178236),(308,96722588789153246367678496),(309,11585073225236054728730),(311,4317051569788667977746),(312,11289920815357093109778),(322,10201727009),(325,114859759342597481028821024),(326,411078048925814595148352666896638757109794),(328,63140865383266934065693321275441217602),(329,117269494144196338226946082),(331,103916131229862),(333,73148572348830995663216790),(340,37781330205429361757511722),(347,828762947891413043),(350,40379986145916227773438749987652812950),(360,824258249557745814),(362,1288112508703596570),(369,11806704430571753766944),(374,103915862737067),(386,1053929182612791326),(387,309519165923766794971609792538),(397,13893189713),(398,7362824205291480153206371719323709),(399,1053956124741853350),(400,1271288134118283426971757827006145081196797986),(409,101167352119471),(410,12986944727088460570656),(418,133604757168309),(419,309519165923766788923356307503),(420,255041945181199821217651351566),(421,1468229559387750471),(423,8523422699330979070151),(424,133055538471123),(425,601708682971479263127449272524),(426,27808651491859996669722653),(435,532377691032703401500782886926),(440,8670996655768945770638),(443,127007083249801),(444,134154445988024),(445,927828388952268815),(446,1094502817254269082),(447,1094503917571063974),(451,9003105606939157643476),(452,118209782366254),(454,37781330205425513064038426),(456,7343049349592778218679346689310730),(457,12175328513094859710491),(458,12175328519691929477130),(464,8634067138824709456076),(470,16241778802),(473,153824247165813226898073070772647151149090),(474,10588940058398791647246),(478,129207784546474),(489,14508844018487257410486286),(494,1058460275534569670),(511,34155069282441135797829663),(512,289712427268365146958739079202),(513,14027440272),(514,12987016787981905813536),(518,19949416053143706691321866),(520,8671010157771131052174),(522,12470512451469814947858),(531,129207314809039),(532,896306371543924372040243961903),(533,2957581),(534,856720401243413320762238025787),(536,101167352119342),(537,500184299868538469886584078382),(542,10551803340134145040398),(544,12214255646),(545,133605831155925),(546,309519165923766780676683456544),(549,73752592536779443454320793),(554,133603213639863),(559,6125797787819870336855373083172906),(571,123615100178952994213257226),(575,1026940026482163865),(578,125358889861273),(582,8597223194671707512982),(605,1585388571379499040),(607,2028478672963555933725056765018140),(611,14832844956),(612,12987016787981636993041),(615,1022604971449958754996294475818),(616,981897974974726225),(621,114856586921469712085499963),(623,20771479611373918284407259527203119136),(624,14351864159359312584731),(625,194621209362531),(626,282280554095039643588122443794),(628,15705358563),(629,16242229475),(630,16242262243),(632,85769423691809),(642,127008761045161),(645,819741997962543137),(651,1058459725644046478),(654,279803768724178326555627741209),(660,1621353597059530792),(663,128108541313192),(666,1094503917570875561),(671,277331515939561726010775109666),(672,127008761110697),(677,856725237389422652494229135419),(682,1072111387911702669827462397966),(683,279805582297415729878999031840),(684,4685689757393953241241532473016346),(687,932356185285451857),(689,1058458625931321514),(690,15906717868),(691,15906472108),(693,1094498968896454834),(694,100617059385495),(699,7708172341677700124820318760296474),(704,1032515441575152628765896966170),(716,1675403390463148084),(719,12987489698378708287520),(726,1751962934055714870),(727,1445740694684819470),(730,1094503917570736158),(731,1058466322915647630),(743,747805852612901954708832616486),(744,1751936541212688394),(745,96768432914478),(746,1769950939722170378),(747,85771571437601),(748,14315123789751604543522),(749,1823994135250616330),(750,1842008533760098314),(751,15089887040847405711394),(752,3023169),(753,14942272563556993196059),(754,3547451),(755,4612095886679368613917),(756,109412398870107956041179215),(757,1089973376687399062),(759,3514641),(760,3547409),(762,708167594758010030823435526176),(763,133606435258599),(764,12765583798204147130397),(765,68916852234211894783967389),(766,14462634693044667080722),(767,3449113),(768,3547417),(769,128658095661223),(772,3416349),(773,11585118260681968443421),(774,11806208973589042167833),(775,3023135),(779,3514655),(780,3547423),(782,14794739135668052885538),(783,14499591248083033849922),(784,1765473732937826358),(785,1837531326975754294),(786,133606032556210),(787,3186983),(788,252569993152190513141984321570),(789,11585037196439035723823),(790,3350823),(792,3219755),(793,1040428282691272846),(795,127008157393071),(796,34154552733070276633559054),(798,3481903),(800,34155991687194967395319822),(801,264949393987766175309473579026),(804,3383607),(805,10671480878),(807,3383611),(808,240188176272918688670088126495),(811,3121467),(813,3350845),(814,4665414770292824302502204343287850),(817,86742825904327642453377050),(820,34155991687204313848217632),(821,3187015),(822,2028404386283927211470834052096027),(823,3219811),(824,14647165200672710262850),(825,3219787),(826,14942313105852063088706),(827,15052993570294320398402),(828,13578424996245335941165),(829,127005405356078),(830,8486340029207381065789),(831,1589806406348177440),(832,279803768576604364068803043350),(834,264946977058590268120166260767),(836,133605831139541),(838,3481935),(839,3514703),(842,10604478497),(843,927828391167139870),(847,118761685852343),(849,1445706064028385306),(850,10551893412126692392977),(852,3514715),(854,1044962122311065775),(855,11585118278274758623261),(860,102266997989527),(862,824256049930616982),(863,37783211994004011390222362),(865,13356496664934795034666),(869,1589869078779486234),(870,10551749296938616537105),(871,3416427),(872,34156139369260888915304480),(877,842272098311438490),(880,13614206068893428342816),(881,1053945129088696474),(885,35365286459720864111280180),(886,94906506713487256108621874),(887,34156139261156903793066016),(888,37782510941182860168790047),(890,129206173704365),(891,133605831188693),(892,52174511276858908223245567086349860904),(893,24181431311140196295327758),(895,10551929453568162258970),(896,23879015370781403396653070),(897,85769423659067),(900,837753100084658209),(904,127008761307337),(909,101167352111254),(910,3732416480631746550397719739105311),(913,810742502202146832),(922,86441553765684210439553055),(932,810742502202212376),(940,1589832797848731696),(957,34156139337730741036646417),(967,125904685375521),(973,1032515441575152628214060523546),(979,282280555164973319511150526504),(983,1044962120432017454),(988,8523382168583667310797),(991,122105197422654854925770786),(992,684600475110727713),(993,1089933789570146351),(994,34155991763778153507848224),(995,13355924648406880313355),(996,34155991763778151293124625),(997,14020088509750529499165),(998,111611974123661),(999,127558852665527),(1006,11142306355109513519118),(1019,7896044216647773003834),(1054,927840490828922958),(1060,126458468679770),(1062,11142189240628413808657),(1064,16242229462),(1104,1094495120471548102),(1106,19647258443769185967489047),(1107,12322934001327489499206),(1108,125359158403281),(1109,1026938926232289433),(1110,11142049619144025038865),(1111,3383583),(1112,2629919),(1113,1445673074652561430),(1114,12802603372845937917984),(1115,1292568831210160160),(1116,10551947470165694996502),(1117,8375664079363223412878),(1118,1058459725644292241),(1119,3547457),(1120,118208171557006),(1121,1292568830941724704),(1122,837722313356206107),(1123,1094503917638443206),(1124,14497276047),(1125,127008761307319),(1126,3383599),(1127,12986944725439260139551),(1128,2892063),(1129,279803768724178316658479456278),(1130,927827290380312637),(1131,1035907085978312785),(1132,711647912471961630),(1133,16309330098),(1134,6973711533059362496566),(1135,114363102445735),(1136,19647258394225192691089440),(1137,1058466873409683663),(1138,1059731987518848873676346228762),(1139,8523422700980246069390),(1140,8412692695292820635790),(1141,3023183),(1142,1026937277300465809),(1143,1058448728514674830),(1144,11142297321521979711530),(1145,100953275899579284265820174),(1146,10588994101595125514272),(1147,6775032974612055878588697816588302),(1148,37783101309046414865981457),(1149,11806425149669892284448),(1150,981870488190722141),(1151,2373324208111935957114982991675444),(1153,113811266068646),(1154,819738702581866553),(1155,126456320155706),(1157,10551947470165694996494),(1158,86441775180659589822799886),(1159,11142315338119512449038),(1160,10604380193),(1161,127558852591791),(1162,968374535870169230),(1163,1094498968695120022),(1164,11806479192865622130736),(1165,123314123386405014953541657),(1168,309504657079788838461712367642),(1169,7490080713748104462364),(1170,14508844000472858901004302),(1171,19647258394216945615552526),(1172,3121505),(1173,126454306627612),(1174,1026942225639629000),(1175,309517654212945806846964482062),(1176,14362787904),(1177,14362787964),(1178,3514721),(1179,2892097),(1180,1445708812874547232),(1181,117658213605404),(1182,19647258394225192422604814),(1183,29319698112943135964528654),(1184,86441110935733452277014553),(1185,31738103154494604124217358),(1186,1292586425543950368),(1187,73450656103665879947215002),(1188,29319845722916825407553568),(1189,3383643),(1190,2892123),(1191,1040450275608232111),(1192,3416379),(1193,2580767),(1195,119861130215514),(1197,102816485294234),(1198,1040449725382910154),(1199,117658348314654),(1200,1094501717473976503),(1201,96768164479022),(1202,117659959279646),(1203,3547439),(1204,1040432131183337622),(1205,2892119),(1206,3416445),(1207,247605237042488134778759692312),(1208,100617260572822),(1209,29319661219454985995280398),(1210,14315123807345938333762),(1211,98967590600828),(1213,1062978718233223343),(1214,16242098240),(1215,12214599767),(1216,1094504467595583658),(1217,1040432131049119886),(1218,3383631),(1219,279803768576604378913216659487),(1220,3416411),(1221,968388282987126926),(1223,14020088509750865256508),(1224,1044962120432017583),(1225,1040432130981970062),(1226,85766269542459),(1227,8486340029205837258813),(1228,8929061886975671803965),(1229,118761685901462),(1230,19647110820264355939139598),(1231,116560246309013),(1232,981870487116439579),(1234,977394931881607310),(1235,3481969),(1237,14631010397),(1238,14295900304),(1239,3383659),(1240,127007553347726),(1241,11806208971939372072977),(1242,19647110820272602746191886),(1243,8634058125027915120782),(1244,1053962173465280654),(1245,3023211),(1246,34156139382775536758947882),(1247,968376734893449369),(1248,2974017),(1249,1053962723422486682),(1250,2398346971400487747601),(1253,102816753819802),(1255,1094477526070509718),(1256,247607957051759260403119570954),(1257,1058449279075868826),(1259,19647258394225192691040270),(1260,114363102060686),(1261,842268248410013742),(1262,19647258443769736394440730),(1263,8966099523852983263413),(1264,6863008486290155315225),(1265,990912328639144095),(1266,113810192195734),(1267,1058448728514674833),(1268,68725919686685),(1269,1711498158918238268),(1270,1058466322848465038),(1271,1508768004556062768),(1272,96218408665131),(1273,133055269535772),(1274,1058448728581857422),(1275,3481963),(1276,1418692713071067178),(1277,842269349196808334),(1278,96218677321870),(1280,113811198918822),(1281,95667175825457),(1282,79169199677487),(1283,14020088508102268911676),(1284,972895730905194646),(1285,1094495120404332698),(1286,13577366650333239574576),(1287,1040449725315760270),(1288,702630265642000443),(1289,968389380955103382),(1290,14430126247),(1291,8966144560948835467414),(1292,113259362132049),(1293,87420771614784),(1294,99517681959056),(1295,118211594543254),(1296,127006881996969),(1297,1026938926433427615),(1298,1094477526070542490),(1299,1094503917571203273),(1300,3023201),(1301,1094495120471548054),(1302,12214730839),(1303,1094498968963555482),(1304,118211594494102),(1305,6715263390866586460175),(1306,8154384215269987958920),(1307,100065759387672),(1308,120410617782426),(1309,10551929440923711389721),(1310,1094498968359362743),(1311,27808651491856696322809878),(1312,1589821252104241226),(1313,127007620407462),(1314,1292566082363932698),(1315,1292583126337929242),(1316,11806479192865420607517),(1318,13356005721448725102666),(1319,12986944727638752886807),(1320,29319845736440270149992480),(1321,118211594469399),(1322,32342381650910976496230442),(1323,1292586425275514912),(1324,29319698112917294823981070),(1325,10551803340134145040406),(1326,68916704768358342830153928),(1327,1040449725517127830),(1328,12765709902292852490266),(1329,100953939450947229094297614),(1330,29319845736440270149648410),(1331,968370137823649937),(1333,986402131606118542),(1334,1099011914909311159),(1335,133605830877365),(1336,788225053955334286),(1337,118211393020057),(1339,8929070911221921120426),(1340,29319698112943136233275424),(1341,1058466323385434319),(1342,819708463931842614),(1343,1058448728716075162),(1344,15503999081),(1345,29319698112917294823981078),(1347,8966176069101918019757),(1348,309514329630174497402702397472),(1349,127008761372847),(1350,8670987648019868508330),(1351,819754099772031030),(1352,1053910488633172043),(1353,708156714425885718883279953952),(1354,133605831123154),(1355,7896134288640320413774),(1356,871610736541905742518072639502),(1357,7674741838959682371724),(1358,1585381974309830688),(1359,7674566194725924225164),(1360,1562802403186180128),(1361,1589788262728417302),(1362,4612122915974116999197),(1363,14497276114),(1364,113812741693515),(1365,130567567578587403869487118),(1366,842269349196734606),(1367,4612122915974116933661),(1368,8296213655892576140887563882840074),(1369,8707921672962785788108),(1371,123617277192009961460531234),(1372,113810125045910),(1374,111225344855148633803726895),(1375,7600878300365559554063),(1376,13356171447),(1377,101167352135847),(1378,12349530290),(1379,2292152473388800892537029227970585),(1380,87971601760401),(1381,127008761307302),(1382,1945599024791339022),(1383,128108541313191),(1384,927841585306673206),(1385,133604757135541),(1386,133605830910133),(1387,12765561280205473407007),(1388,1058466873409683661),(1389,15436529779),(1390,118208238706833),(1391,29319845686895725909377038),(1392,91282459710525253729247246),(1393,1040450275608510671),(1394,10551893412126692425745),(1395,827009236169709322316370542671),(1397,11806479192865622130720),(1398,4612172457219889520669),(1399,16617114724944771795730637837180223498),(1400,309519165813032273038830600224),(1401,96720780746995556891885600),(1402,15680295474736128606282),(1405,10551785325185745502233),(1407,10551893420373096783894),(1409,24181431311140196295327761),(1410,34155069322960886986653713),(1411,1094478076094898330),(1413,819690869933613073),(1414,127008023134358),(1415,7017998479299053705295269300813850),(1416,8412701700842472407194),(1417,309514329630138468605683433504),(1418,86441406191725022686732313),(1419,1058470170803519662),(1420,19647258430245742634549270),(1421,3691638735738239548982752413351968),(1422,113808983597131),(1423,129207784677578),(1424,1058470171944542412),(1427,824254950418817166),(1428,11812593815),(1429,127008761258153),(1430,13577366650333239771216),(1431,125908511481958),(1432,23878683284360327426474001),(1433,134155989614649),(1434,11812593834),(1435,12765709898993713274909),(1436,544757697290793403921059741836),(1437,118211594076303),(1438,1094503917571096746),(1439,10551947455322220896270),(1441,109416420462973059682918430),(1442,972895731106177177),(1443,1558361475721683018),(1444,282280554205729115229634494482),(1446,11806353092076122865689),(1447,8966171583096624423118),(1448,2974049),(1449,1558361475721682970),(1450,968382783818088598),(1452,8412701696994047139994),(1453,127008761372855),(1455,127008090284182),(1457,118211460325521),(1458,1094504467595583690),(1459,972895730301067417),(1460,14020088505352482938909),(1461,127008023134391),(1462,133605361385687),(1463,31738066224962816010682402),(1465,37783211944482009621430304),(1467,1026938926433222798),(1468,123616834470152191827386402),(1469,1360178899908419598),(1470,127008761258150),(1471,118761685827751),(1473,29319845686869884500394006),(1474,777500098112323837167787278395),(1475,73147945028910507017625755),(1476,13577366650333038387277),(1477,13577366650333038239821),(1478,1094477526137757862),(1479,1094498968359354550),(1480,10551929453568162258958),(1481,1026942225773822109),(1482,10738720922),(1483,1094498968963571890),(1484,2150183021712667094620374800023562),(1485,127008090284191),(1487,127008157253798),(1488,8966135553749580988598),(1489,118761685827743),(1491,454634856505781752285016908601761049657410),(1493,37782916796570231252451357),(1494,1089973376687325334),(1495,1089998115900416159),(1496,1585386372356243488),(1497,1040432681274695830),(1498,927820692370874383),(1499,127008023060630),(1500,125358889951436),(1502,118211795869846),(1503,127008090284215),(1505,12987070831177098764368),(1506,15435980896),(1507,1040450824424702118),(1508,11806479192865622065184),(1509,1040455773166624934),(1510,13355969693751284949066),(1511,837748699420827695),(1512,11031603344631304355874),(1513,96718234826095207838384153),(1514,1044962121573064870),(1515,1089973376687194255),(1516,15503999119),(1517,57128054056024804384047118),(1518,96718677547955175890878481),(1519,100615985512590),(1520,127005942538399),(1521,995409880751382670),(1522,981834200615673881),(1523,127007553347743),(1524,15435751488),(1525,15436791872),(1526,15436791920),(1527,927828394320977935),(1529,15436529728),(1530,126457663111246),(1531,15436529760),(1532,13577312602188029493265),(1533,15436529776),(1534,10671562897),(1535,126458199785502),(1536,122408351372412926619615298),(1537,15436791990),(1538,7600896314770914394139),(1539,837756402579406875),(1540,12987070831177165439005),(1541,160949132097932079029763121166),(1542,126454440845342),(1543,126456052301854),(1545,15436529788),(1546,12322934001327489499150),(1547,126457662333006),(1548,927803650880184367),(1549,1053925882802675799),(1551,837768498281513018),(1552,986391134678106271),(1553,96218006151321),(1554,102816149790893),(1556,309519165923712745178675937294),(1558,6899893027719043416128),(1559,98967590600768),(1560,100617260753049),(1561,1040445325658235025),(1562,1094503917638443174),(1563,102816753819818),(1564,101716571013289),(1565,118209782366383),(1566,837765749569536142),(1568,119857237205085),(1569,8966135551550222180502),(1570,111234162421339913628229664),(1571,12322906976431257542726),(1572,12322906976431257542670),(1573,96217939001494),(1574,118209245339802),(1576,14430126223),(1577,1630427866926506026),(1579,127008761053359),(1580,96768768680081),(1582,128105386918038),(1584,279807093454708262015361998880),(1585,126454441336862),(1586,12765628834750780792858),(1587,990912328639144093),(1588,15827815375332908326944),(1589,981871586695684126),(1590,34156139369260889183739936),(1591,1058472916629209118),(1592,15436791932),(1594,115459191160925),(1595,472934040799199271),(1596,129758144315435),(1597,37783211944481459865616416),(1598,12987016787981637378080),(1600,8634058124475004092475),(1601,309519165923789313519502458912),(1602,13356005721448725102634),(1603,716158662817300544),(1604,702614872478982169),(1605,824246703410593945),(1606,8707921672960638042284),(1607,101167352111263),(1608,927820695659610193),(1609,114363102257303),(1610,34155991763780352463994912),(1611,12765628834200420999194),(1612,13355924648408021327914),(1614,124806650757288),(1615,8412557571359201657000),(1617,7859263338288086687922),(1618,129205167063215),(1619,1099011914909573335),(1620,990912328102273181),(1622,104576695564622343550132250),(1623,1094478076094898346),(1624,981863890114289680),(1625,8412557571909225906343),(1627,127558852731046),(1628,1053969871388991654),(1629,240188176272918693068134367257),(1630,12349530255),(1632,85769423691837),(1633,279803768724178326555694850080),(1634,1040432681274720431),(1636,1040418382992457758),(1638,124806986391724),(1639,8633760842366491402264),(1640,10551929462364255281166),(1641,981897975645864011),(1642,264946977058585753522872246294),(1643,96218407903275),(1644,8929151952371149299727),(1648,7896044219949998620695),(1650,86871620321313),(1651,225322920576877649162462814225),(1652,98967590600800),(1653,1035926881885814886),(1654,126456052187152),(1655,12322780866295170981919),(1656,1094498966815842487),(1657,11584825526706659303450),(1658,8966176086146227331247),(1659,11806425149670160719904),(1661,101167352037529),(1662,100615380738087),(1663,1941645),(1664,197919140020263),(1665,927794302950825999),(1666,23878056036510077672480790),(1667,10588994098295986184221),(1668,2398328957001978265617),(1669,9664077871),(1670,11806970107764993884208),(1672,1099011913835569335),(1674,264946673646399610962649014289),(1676,129207784399023),(1677,126456320933946),(1678,1059696320886729280101571313679),(1679,123315045737123898500644930),(1680,102815075917981),(1682,113261912186958),(1683,5903611203607747166289),(1684,11806618804453869215776),(1685,6863008500583537827867),(1686,23878388113937700028153887),(1687,195614173281016867888986054670),(1688,166029410197518),(1689,127005942538393),(1691,1053955570891857998),(1692,11843318655411913613344),(1693,7859141725703172726934),(1694,1053962166686457949),(1695,15435563063),(1697,981870487184056384),(1699,1026919682966642856),(1700,3579078221848289452046),(1701,1053944574902657067),(1703,7600896314764337471503),(1704,128658296430698),(1705,129204831371294),(1706,129207985717422),(1708,83570400698401),(1709,83569393541151),(1710,711652310518341665),(1711,126456052252696),(1712,711654513232846881),(1713,98967590600816),(1715,981883686357368922),(1716,15435980864),(1717,1094503917571096749),(1718,927827291655610446),(1719,85769423954013),(1720,963853891463290969),(1721,128658296979562),(1722,8486186877131357364311),(1723,8043708236831480209423),(1724,128656685768782),(1725,702645112270495777),(1726,14020579451587936239676),(1727,10552235715935009497113),(1728,56826155070416369027842188),(1729,1094477526070509711),(1730,1026938926433222801),(1731,1053944575707963435),(1732,15435980912),(1733,16242229360),(1734,133056343687246),(1735,1040450275608486038),(1736,15436054643),(1737,69823878775441777262977166),(1738,111527207249060129654824974),(1739,279805884750195533073965260814),(1740,111225787599529899735777297),(1741,1040455771018895529),(1742,810742502202245148),(1743,128658297241706),(1744,963853890657984601),(1745,702640713217220636),(1747,126458199769116),(1748,7895909108658951888924),(1749,101167351988383),(1750,100616052662417),(1752,968374535937319057),(1753,1099011915513651410),(1754,12322861933837510909966),(1756,86441406101644783734988825),(1757,70729023284802011896602667),(1758,113811735707807),(1759,8043428996612623147089),(1760,1414224295265525786),(1761,1094495670428688586),(1762,463043377573595008880301309966),(1764,1035914782559707169),(1765,1058456974986117264),(1766,824246153520562329),(1767,85768417288256),(1768,83572547919905),(1770,11806749441829015871520),(1771,68915671633582329186009230),(1773,1089990971021189270),(1774,8117553800062038524103),(1775,13577312604388730609711),(1776,777488611213829415970521333810),(1777,71633024136651145304473632),(1778,127008023134231),(1779,684626315714240545),(1780,113810192195737),(1782,6862837375893064073265),(1784,1414215499172503602),(1785,460568704576237018929451892768),(1786,1058470171273437386),(1788,264946674421302480245042307086),(1789,1032512722968162813316231036954),(1791,12765561280206010277919),(1792,15348200029416728420384),(1793,126458468417626),(1794,37782879758955350617096239),(1795,19647258425742143007178777),(1797,62264992935455414584565792),(1798,113259361976353),(1801,282280554095039643588122443799),(1804,859185701154617269142688104474),(1805,859185698018648258062359674903),(1807,14056981969858187427872),(1809,309517351981630540618521722909),(1810,1035927980054683681),(1814,1562802403186245712),(1816,97022716900882642953830431),(1819,10671570977),(1822,95662813470735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc0b98b871331 0x33641618915028e 0x15541938325008a 0x11ac26c86bb117e) (w 0x21141f880210226 0x1f0c03888510006 0x21d40b587ed1136 0x2541d687d1103a)) (q (w 0x1d445fe872a8007 0x5740b6816f0f2e 0xe43a881d0006 0x4f2010c3c30a91) (w 0xb2419140718c32 0x44e0288700812b 0x33da0adc3f1127d 0x92c12e4169861e))) (q (q (w 0x83e12688ac82d7 0x128a167c25d0dcd 0x12b42474331820a 0x5946d68716875b) (w 0x23ac1ec43af8296 0x102e25688128787 0x148225bc2fb140d 0x2e1c15f4561836e)) (q (w 0x17a22e2c0c708aa 0x34543c545ed96a2 0x242a2f9c72110e2 0x33aa302c0f5148e) (w 0x1684400461b8b42 0x1d144d08e068c5f 0x381a323c8130fc2 0x92c334464d82aa)))) (q (q (q (w 0xb8e0fc82e28cb3 0x15c234dcc191085 0x7d4538469d84ae 0x1ade0aa8a3a8d43) (w 0x2bea362c4570271 0xe2c61446d781d2 0x26cc171806a8db3 0x1c0625684d48de7)) (q (w 0x21408f800d01b9 0x2e0a042c01d010e 0x376054800d1a4e 0x330a08fc8c30275) (w 0x16ac3f4472b8586 0xa94116475190a6 0x1e5e45f8967064e 0x28823d9c0511a5d))) (q (q (w 0x10123e1c94706ba 0xe5c1a747d1895a 0xd3e47683e107c6 0x12523e9c3fb09ad) (w 0x6e450047ed895e 0x207612b8d98900f 0xca0fec1fd05e5 0x36ec5e748318b46)) (q (w 0xca422c2310466 0x3144e748538b56 0xe7424a881090af 0x5c4e744958706) (w 0xba42a78c7890cf 0x1fc243ac30916d2 0x17944b6887510ce 0x52c26b86bb0d66))))) (q (q (q (q (w 0xf941f380c5028e 0xf8a433c0e507c2 0x215c00b83af153a 0x219c24a894b0d62) (w 0x373c5ef80e50ebe 0xe74085881f1026 0x204c6e78bdf10ce 0x2fa21d7c81f0ebe)) (q (w 0x252c24a83e506ba 0x1cec23884d50d62 0x52c0b8840b1026 0x3145bb8147101e) (w 0x205407281011022 0xebe40f83af17be 0x102e236846f0ced 0x136224ac41d04f9))) (q (q (w 0x3ac3f6485788e2 0x82414789d08fdb 0xc9c04580d7038e 0xdcc496408b81b2) (w 0x128206cc3e107c6 0x86c6b141c7820e 0x82614e82391872 0x362c147cbd91325)) (q (w 0x358c0f989cf09da 0x6d4139871b05ae 0x1bcc4588ae490cf 0x1ca46f3879501ca) (w 0x279c030820913a6 0x2804421886711de 0xb6416b8d6303e6 0x9cc40d871b0586)))) (q (q (q (w 0x9ce0da82c1036a 0x358a045c08b0645 0xbca379c2d305ae 0xacc37981f30412) (w 0x82622a8273056a 0x32c159c5a310a9 0x826104889b04e6 0x1d543b38ad70eb9)) (q (w 0x219407a880484e7 0x1bce6ad8812856b 0x8b2433c9e90ed1 0x341c36b422d8496) (w 0x22164a9860a90eb 0x2af2443c5a10005 0x3822f0ccf70bc2 0xb246054891803e))) (q (q (w 0x8f40e788ee912f 0xf9c4d8489b83f2 0x228e26b885a913f 0x258a366c1590d99) (w 0x211a456c2430496 0x2b92461c877182a 0x1bca45bc257116e 0x6fc3a2878b02aa)) (q (w 0x1bce2d18002837f 0xca480c24b1419 0x9e406589098de6 0x247e2d1880e923b) (w 0x21ca4aac5a31069 0xc3c22249599b42 0x25e6120806a92c7 0x263640d8cc10649)))))) (q (q (q (q (q (w 0x266644e824b103d 0x21b24d0cc6b0f15 0x3244439478f8f1e 0x15cc4c649a39432) (w 0x26ce1e283de9353 0x205c3c889c50e49 0x27266618854938f 0x1bb24e6c38b0df5)) (q (w 0x1e2c42d8db912a6 0x1fec3a2884b0ed2 0x27462d3887a8ddb 0x22bc07486c5166d) (w 0x16d418246c59296 0x19844b685cd0d8a 0x16d625986f30cbe 0x16d24e9c109160d))) (q (q (w 0x1b143c08791061e 0x1e522dac5a70cbe 0x2756226896504d2 0x18743d882690f39) (w 0x10dc27b85990dd2 0x1f2c14585cd0422 0x181c37e8119022e 0x16ac4ea80e90d8a)) (q (w 0xc940e284b30b46 0x100227bca49061e 0xa2c2e68211086e 0x1bf408c81170f96) (w 0x21e407486c50c0e 0x71427b87ad0f22 0x168c1878a49064a 0x1fc2074c4b30b4e)))) (q (q (q (w 0x77c1c18a6d0bce 0x45e4c08b6509ce 0x2064108c5511035 0x172c2a78595022e) (w 0x1fc208bc4b30b9a 0x45c17d830913a6 0x1e0440b86c50dfa 0x43c2da80e90fae)) (q (w 0x12242d386f30b56 0x10ec086812e81d3 0x139c6d98387087e 0xe1e244841e822f) (w 0x1aa409c8457092d 0x98c17586550c2e 0x45c2cd83870b26 0x85c10a87f101ea))) (q (q (w 0x29bc0ce838783ee 0x139c0ef83830a82 0x84440c898116ca 0x1224379844d0a9e) (w 0x16ac3eb80e90ebe 0x169c40b8781102a 0x1e040ef83868423 0x11340ce8d6b0706)) (q (w 0x139c5378541102a 0x205c24485ab0fae 0x1aa1c3c6f30b4e 0x1ab440683430226) (w 0xd042958711118e 0x45c3f8859b01ea 0xef41118221150e 0x35ac1c183870a8e))))) (q (q (q (q (w 0x139c2a08a6f033a 0x1f5c24486f3089a 0x205c3c088150b56 0x1bc440941138b4e) (w 0x30b418a8cae8443 0x2e3416b82d3033a 0x15aa111c815036e 0x113465781df18a6)) (q (w 0x2e321c3c6f304f2 0x30ba200c2d70362 0x1cea21bc1fd0626 0x1b5416c86191afe) (w 0xc54583838708aa 0x9e41118401086e 0x44c40c82210fe2 0x1f5c3c088170422))) (q (q (w 0x169c37985ab0ebe 0x1e52089c0e90912 0x22fc30c88fb0272 0xe0c1f288428423) (w 0x77c29e8c851932 0x5400684dd195e 0x11342b581bb139e 0x886379848904f2)) (q (w 0x22543c988b311f5 0x2a410886d50442 0x11540dd82c3139e 0x32bc07281f300d6) (w 0x1bcc18a8a87160e 0x84408486da8423 0x9e40cb81130912 0x13a42b542118de6)))) (q (q (q (w 0x11346d38315150e 0x122410886f304f2 0x3743f0421181d2 0x4c407284a7000e) (w 0x3340bb877d0252 0x234c12c806a800f 0x23b43f087db095a 0x1fac006807d00fe)) (q (w 0x5dc00380a301b6 0x2a43be8199007a 0x1b340354007819a 0x1aec0728619128e) (w 0x12b406983fb1706 0x6443f587e10147 0x1df405483150332 0xc5437980070e26))) (q (q (w 0x1faa003c5ab089a 0x28e0cc81910146 0x124c2a886830725 0x113c1488671091e) (w 0x10141fb83f908da 0x1aec38384d709aa 0x1f8c3ec85a30d56 0x1312066c4ad0b56)) (q (w 0x34ec09688ed17c6 0x63c166873702ee 0x1343ed82c30512 0x1ac46988fb19ee) (w 0x3940778045128e 0x22fc30c8139027a 0x1c4c01e87eb019a 0x64437984890146))))))) (q (q (q (q (q (q (w 0x1f643be82010332 0x1c18a87e30f3a 0x12b408980e90eb6 0x1e2d582110fc2) (w 0x1764035824704b9 0x25b42e889470516 0xc40728137117e 0x294453286bb0d66)) (q (w 0x2cc2298457149e 0x44c3f084ad000e 0x8040cc81910de6 0x1f8c3ce87d90efa) (w 0x16ac108875b062a 0xfd41ec400781d2 0x15bc1b581ca8147 0xc2c0e0862881b7))) (q (q (w 0x92c47d8cf7124a 0x37609e88af0cbe 0x4c656a85050339 0x1f6c4b684b70f85) (w 0x293c072815b0d66 0x4f409d8cd108a6 0x1f8425680cd0c32 0x1f942268c030de6)) (q (w 0x139c3f487eb0b56 0x113460186f30262 0x1f82098c5ab0fca 0x92c12e80cd819a) (w 0x1f8c3ce87d90efa 0x4c403587eb0b56 0x1f6a098c5ab0efa 0x96c389804906ba)))) (q (q (q (w 0x1140d68a21047e 0x6462d5844d1806 0x190c2f180b30271 0xc2c186828d031e) (w 0x22fc4b38619064a 0x1bcc61a87e9019a 0x1f8c3ce87d90b4e 0x300c2d587eb0496)) (q (w 0x64403581b3089a 0x113460181bd0a5a 0x139c13b81fc8167 0x270464240cd95aa) (w 0x90c16187eb064e 0x107c0ef88bb1946 0x139c3f480cd05e6 0x9dc56a834509ba))) (q (q (w 0x1140598a8f11ba 0x1df43ad8c030262 0x1bcc24485ab089a 0x33613c856a8167) (w 0x3343798ccd08a9 0x672098c44d0de6 0x2ca0c8c1d11396 0x3a424480070262)) (q (w 0x277c2e140078226 0x6c42898c9d0b3a 0x9d415c40b3999a 0x6b600a851e8263) (w 0x4c40ce82bf0a5a 0x4c60598ccd0ffe 0x6f62d582b90fa9 0xf944d783831499))))) (q (q (q (q (w 0x15bc3fa80450dba 0x1e7c12588d301ba 0x15b20e0c5510ffa 0x70403582650426) (w 0x14443fd80a9095a 0x1f542e1852318ba 0x139c40184dd0b56 0x1bcc2c388050402)) (q (w 0x6b20e0c5a71002 0xafc2d388010b76 0x16ac3ea81bd0382 0xac29c41ad8efe) (w 0x18044d7813d0116 0x1aec35888bf0c32 0x1e7c25687f709aa 0x1fec39c87fd0fe6))) (q (q (w 0xb6467082c30aa2 0x16ac3ea8131035a 0x1bcc27388030912 0x169c400877f09ba) (w 0x20142268113000e 0x16ac3ea81bb000e 0x22e00385a71002 0x1f54098c1bb0a35)) (q (w 0x6b62d388010b56 0x16ac3ea81b71595 0x15ba0dec5a71002 0x1dfc1258d4f059e) (w 0x7063fe87f30f3e 0x171c236846f11fd 0x1fec256870109ae 0x24d44b682690616)))) (q (q (q (w 0x1b9c37286df117e 0x16ac3ea85a30ade 0x92c3f985a71002 0x166c08b41fd900a) (w 0xe6410b82150682 0x15444018d6b0a8e 0x1aa08bc7ff0a9e 0x201408b81fd037a)) (q (w 0x307c2958523089a 0x169c40081ad0a5a 0x12242d587d514de 0x2f6461e41178de6) (w 0xe0c6b541bd836e 0x1a4422c880319de 0x70412e80dd0aa2 0x6f4035824b1a9e))) (q (q (w 0x307c10081170fea 0x29bc0d685230a5a 0x1fcc3fe808b100a 0x20043ae877f0f3e) (w 0x1bcc2d580070faa 0x1e08980e90b4e 0x1e442d386f110dd 0x169c42488930b4e)) (q (w 0xf941dc83e28117 0x3a64428a5a81bb 0x263a089c01711bd 0xb9c08bcdff0afa) (w 0x18444a8898912da 0x6b6256890b01ea 0xafa0e0c515159d 0x544e741fd923a)))))) (q (q (q (q (q (w 0x16f428f4211802e 0x11542748cf08443 0x42418a8ccc8447 0x15ac2a18caf05f2) (w 0xf94110822313da 0x4c06580c5001a 0xa36108845504f2 0x252c49a84911145)) (q (w 0x34a4204865f0cce 0x27941d78d110296 0xc5408489ab0b66 0xbe461b80e5193a) (w 0x11541618543195e 0xe0c0da806b035e 0x9e4160800f13da 0x88c1f38cf10422))) (q (q (w 0x3c0dd811307ca 0x115413c828d0582 0x3c6c142238422 0x33c411084e8851b) (w 0x85416b883c8443 0x3945128b071396 0x23ec32f88af0d6e 0x55411088ef00d6)) (q (w 0x31439f88350f0a 0x8444e780bf0196 0x210c14684550586 0xc543b14221901a) (w 0x211c54b8aa5150e 0xb6441c883d16fe 0xb0c10882d30b7e 0x8840d7880d08aa)))) (q (q (q (w 0x16cc2c742cf8446 0x8840dd82cf09d2 0x88613c84550446 0x644167cc9d0c49) (w 0x74413c8a25042a 0xaec1608b07053a 0x1214448419184f2 0xbbc59a429d85b2)) (q (w 0x7f60fe82b885df 0xe1e1a08bb90d3d 0xe4e0d782d703f9 0x67210cc4fd0431) (w 0x92c6a542cf859e 0x207c0ae8876875f 0x24e2d280928803 0x3da21bc4b31c45))) (q (q (w 0x55444b40f7866e 0x10fe0c08b988877 0x365a042c1770109 0xaf452f445787ea) (w 0x3de19d80f6857b 0xa72092c1590249 0x12c22b429d817e 0xaf61ac82bc8677)) (q (w 0x2db209ac4ad0269 0x11ac63e44578902 0x6ae03281aa8923 0x29a05cc0b91895) (w 0xed409e40a78236 0xed620e8b0c8237 0x2dfa259c8ed16c5 0x2f2c5ec83591b26))))) (q (q (q (q (w 0x7061ba81c0896f 0x1e421bac04b0e51 0x13163b7889301d2 0x1d9442c80e90f0d) (w 0x2eaa262c4c50b4e 0x14161f884f78aa2 0xcc28dc08b120d 0x15f635c85908a87)) (q (w 0x1fea2c3c47114f1 0x5343a2458f8e12 0x3724437414d9ac2 0xc0c0e9890c8b33) (w 0x1d0c05687de83a7 0x171e556806a8b6b 0x1c5c3968b130e3d 0x2c4c3c045e78e2a))) (q (q (w 0x18063c4877f0f32 0x1af2303c0f5192d 0x7cc12041cf839e 0x185e0228bef00d6) (w 0x171a30eca9110d1 0x11430b85c780a2 0x227430e88c28c2f 0x32445814625908e)) (q (w 0x1e2c41c88730e42 0x216c41c88710716 0x19561538aea8c53 0x179e3908a190bcd) (w 0x1aa34fc3030c99 0x95c38746ab9306 0x180435bc7810f2a 0x1ae6681878a8c03)))) (q (q (q (w 0x210a35ec4ad108d 0x204a362c79500a2 0xc3c40446cd8d3e 0x20da374c9950eba) (w 0x5cc6d646bd8d7a 0x15bc1f88d788e13 0xc0c01b47118ae6 0x151410c854c806f)) (q (w 0x1d96125806a8433 0x1f0626a87c109a5 0x1da440981630e41 0xfc440641638bae) (w 0x1ba43f845d79036 0x1f2e1f888048f87 0x38a2b1c1f50ac5 0x2fc16c801f014e))) (q (q (w 0xd24447401f853a 0xfb468f40a79086 0x176214ec4d509b2 0x7142e6828b041a) (w 0x172241ec3250646 0x21664b686cf179a 0x2db4442c39b1771 0xb9c1318b9709d2)) (q (w 0x21ec6e184a101ca 0x2ee45b6488f883a 0x98c17380e51472 0x129c2e585950b22) (w 0x254443d841d111e 0xdb468f488f92da 0x3f42028c7d15e2 0x24d432f824b07e2)))))))) (q (q (q (q (q (q (q (w 0x22461818cf70cce 0xb940178203087d 0x421f489785ce 0xda4105400189ca) (w 0x173432b82e88417 0x10fe2d287de86d3 0x171a272c88710c1 0x2f943a145c7808a)) (q (w 0x228e0ac88b68caf 0x972459cd2b0fbd 0x20bc685872902b2 0x56640d87b11102) (w 0x53e3ca814f0ee5 0x15c234ec3f50d39 0xb6469948b78496 0x87c10b8cae9187))) (q (q (w 0x135c10584d4842f 0x197c35883250646 0xc0430888af0c12 0xc065058082843f) (w 0xea61d483b10a6d 0x24d43e9811100d9 0x1192088c3fb0bde 0x9a21d8c41908f6)) (q (w 0x24642c7447b926e 0x59c39d4537864e 0x1da22c7c72f0e8a 0x2aa452c415f82be) (w 0x31422f7c0f50c0a 0x104c0c24605883a 0x31942478029081e 0x26144a58c4907aa)))) (q (q (q (w 0x97c2a640298716 0xb6467d425f8a8a 0x14662dd8518881f 0x2f9c46180230031) (w 0xf3c50d80c51b7a 0x1f3a011c35d0376 0x101a2a6c1bb18ba 0x153400689b101ba)) (q (w 0x205c3e7852b06ba 0x2d4426c454d8b4e 0x204c0df853d08e2 0x1ac1f3838303ce) (w 0x7941f287f103fe 0x148426e83cf0442 0x2064619873b00b2 0x15341ae81bb06fe))) (q (q (w 0x1f3c295852d0046 0x203c4be85a7102e 0x52c6de81be8047 0x41c5c988e28a9b) (w 0xdc619c83710836 0x283246ec0f5092d 0x2ae246fc81b1a16 0x11c12e48e3818a)) (q (w 0x41447148ff8492 0x27b40068c5c920f 0x24660dd835d0f9e 0xb6407084490b85) (w 0x1dba224c0bf003a 0x24224c1c893061e 0x7f24e0c3cf0442 0x21e447f49d38b7a))))) (q (q (q (q (w 0x1e44392882b0f5a 0xb040ee8c9e93ab 0x11220eec4fb057e 0x44c06e88ed090a) (w 0xce4297444980b2 0x38c0708177133e 0x25dc5448d668a5f 0x327419f84711642)) (q (w 0x6746748749183e 0x7fc61e80330046 0x6d411f82431382 0x1bb23a4c54d00ca) (w 0x277e4d586e91292 0x15163e68cff0a89 0xcc37485a70cb9 0x1f344d980428cbb))) (q (q (w 0xc5c086865d1b02 0x323c560817b13da 0x76c0eb8b270f9e 0x7fc61e80230e92) (w 0x8fc50081df1382 0x4a2021c065036a 0x984649807b00e6 0xa5c0c98065047e)) (q (w 0xb4c15c8299057e 0x27b40868c3d036a 0x1940da81ff1582 0x270402182d3191e) (w 0x1fdc074873080e7 0x1bb46b88da908e2 0x8c03986e913be 0x153411f82430066)))) (q (q (q (w 0x98c15f80a9191e 0xb4c56089ed0572 0x6d44e081ff0086 0x10e0da840f00ca) (w 0x132a039c5f30ff5 0x38407184470246 0x3a616c80bf090a 0x220c445834710fd)) (q (w 0x13f43ff81fb0a8e 0x129c07484f90332 0x2403589c10046 0xf9c00b800f01ba) (w 0x3a6021840f0226 0x1122086c9d10065 0x6ec16c80bf0a5e 0x48e0048017035e))) (q (q (w 0xde42c484a10a35 0x101c4cf801f1b9a 0xa6413f8123135a 0x3a40898033158a) (w 0x1214071814b01c2 0x3744e081bb021a 0x103c0048017001e 0x224a00fc2d9017e)) (q (w 0x21e4437880109be 0x2fb46cf85a71056 0x19b451d40e18066 0x1ec440287950c1a) (w 0x3a63a7882f1102 0x23ec1938247048a 0x1ac4e080330046 0x3a2086c01f0086)))))) (q (q (q (q (q (w 0x1f12074c2450496 0x148c4028123913e 0x3a42d388010f9e 0x1dfc166813d008a) (w 0x1ce43fd87f719c2 0x1ac4e080330046 0x3a6086801f0086 0x92c3e785230245)) (q (w 0x436021806b0046 0x271a091c1330115 0x16dc1b8830311da 0x21ec09180e11126) (w 0x169c3798023021a 0x11c4021806b0266 0x4364e08033015e 0x48e0dd80c518b9))) (q (q (w 0x18ac6a5838313f1 0x98c03583e50606 0xae418f800d113a 0x13743e78c5d0b7a) (w 0xdfc44a88051196 0x892094c35d0376 0xbf444487b51b0e 0x18640748cf71792)) (q (w 0x15cc37388bf12ce 0xf9c094824b0cd2 0x1ac4d880230402 0x32c2a68275033a) (w 0x34cc15c831f001a 0xdfc0918c5d0b7a 0x140415083cf0442 0x148c296835d0376)))) (q (q (q (w 0x2424074c7cf09f6 0x3a448c84ec8247 0xaf46ed40e99196 0x48c0dd80cb16be) (w 0x22c445c40e981d2 0x344ec412395d6 0xcc00f8d748253 0x6be074846b016e)) (q (w 0x1aec44988bf17b9 0x1c9440081af09b2 0x1aea0fdc0e911ae 0x108c26c890713aa) (w 0x287c5de822108d6 0x7ec4e080b70196 0x7ee07483cf11ae 0x259c0ac85570461))) (q (q (w 0x26920acc4d90d76 0x5662358159008a 0x1804100c0631349 0xd6c1138a0302b2) (w 0x32c50f841d016e 0x221c2d382230066 0xd6c100415983f6 0x16fc05b4201816e)) (q (w 0x9fc08982be84ff 0xcc065815907ce 0x2122089c1fb0b4e 0x224c07087010b6e) (w 0x6bc49a84d907ce 0xcc47d85a70cce 0x16407489c117da 0x56613f82c30226))))) (q (q (q (q (w 0x42a0d7c0cb1b09 0x238c3848ac113da 0x1d2c400810d0f22 0x7c5f680330b4e) (w 0x43602c80e9035e 0x4344e080cb16ed 0xd44234410d80b2 0x2c8448e89c108aa)) (q (w 0x170c5628d551582 0x13e427f833f09f6 0x329c4e0410d821a 0x137c1d187ff110e) (w 0x21fc560888b07ca 0x13bc414887b1106 0x13a402c84ff067e 0x89c0898159021a))) (q (q (w 0x6bc4e041fb81d2 0x9fc0d780e084ff 0x44c0ac810d03f6 0xf8a070c0e9044e) (w 0xd6c4d2801900f2 0x8fc02180b70196 0x6ba021c065036a 0x10c03580e110da)) (q (w 0x88c1008072821b 0x21cc125835110b6 0x2dc021806b01c2 0x1ce08680cb143e) (w 0x43405b835b1349 0xe640ef80208227 0x216c0398ce707ba 0x221c111841d0ff6)))) (q (q (q (w 0x1c8408980630f16 0xd6c50f8bb9021a 0x21bc43680b70196 0x384439824b01d2) (w 0x212a010c04300d6 0x38443780210b4e 0x86074804300d6 0x11403185ef0f01)) (q (w 0x10241ad881516ee 0x10743f88811143e 0x204c1e788870442 0x2dc23580e9102e) (w 0x8401180cb143e 0x1534539801e8043 0x92c3e2401f8042 0x1ce0658a1e8043))) (q (q (w 0x1ba403582431849 0x2de1918d29064e 0x7f2070c8870edd 0x2b0c13c80e10376) (w 0x36b40b140e183fa 0x1aa074c14b0d2a 0x3a467b810d836a 0x98c173864f0cbe)) (q (w 0x1ba43b982bb057e 0x394070875d0ebe 0x3a4062810681d3 0x322c2c740e981c2) (w 0x44e0a5869502da 0x5660748cbd17bd 0x27cc26285231869 0x2a4065826315e2))))))) (q (q (q (q (q (q (w 0x7fc15f82b90486 0x224403581b50666 0x7c65e876307e2 0x3a408981590eaa) (w 0x1d5c3b580e10eba 0x1ddc3b987690ec2 0x141c3b740e18ebe 0x2bc403580e98822)) (q (w 0x229c44880450686 0x128c1c18923182a 0x2c4c26b8767094e 0x1da43b087570ed6) (w 0x24d432f89850ee6 0x1d7c3bb8bc90cce 0x14c409982e1020e 0xe0c4d582728227))) (q (q (w 0x1d8c02c83e10b6e 0x44c1f383f11b46 0x4cc17087730ed2 0x1ddc5e4865f1296) (w 0x107401940598ebe 0x310463a85ab0126 0x41c02c8771140e 0x3843ad87730ed2)) (q (w 0x25b4099830305c2 0x1d7c3bb8bc90cc2 0x1c340d0892a80b3 0x90c125825700d6) (w 0x1d6c3b980590127 0x1dca02cc75f01c2 0x1d7c070875b0126 0x2fe41a180e88127)))) (q (q (q (w 0x1da40698923114e 0x269c32f89850ee6 0x2f2433389350cca 0xe0c3b8875f0eee) (w 0x36a41a18ba281d3 0x1da463e88a708d6 0x36a454441138ee6 0x44c3b189231446)) (q (w 0xe0c074870d17fa 0x197c4c287690eda 0x1ddc5e48667126a 0x24ea074c0610ebe) (w 0x1dd20acc76d1446 0x36a462085a516da 0x1d8c63e840508d6 0x2f24333893502b2))) (q (q (w 0x372c11e41598eee 0x3941c681df13fa 0x3a40ac80b917fa 0x1ddc3b987690ee2) (w 0x1d8a05cc0610ebe 0xf9c1f8801707c6 0x2e42988a0d03fe 0xb843b9876900c2)) (q (w 0x1ddc5e48665134e 0x139c28c40b98ebe 0x1dbc1af80c716be 0x16a43b880330eea) (w 0x1ac26f85ab0b4a 0x1643aa80930172 0x1dcc3b487610ed6 0x3843ad875f0eee))))) (q (q (q (q (w 0x58c5fe858e80b3 0x164049c69502da 0x2e7a02cc75f0ed2 0xd7c20e88a1142a) (w 0x28545cf8aa68173 0x162c37140e986be 0x16ec28c8913118e 0x1544636876282b3)) (q (w 0xdfc29187711372 0x5644648b7f0a3e 0x1dcc3b486950212 0x2e44d5835f0eee) (w 0x39465d41af81d2 0x11ac24081590e5e 0x3a420481af1736 0xd7c05c87671356))) (q (q (w 0x16a401987750ede 0x1d7c3b485ab0b4a 0x2d8c3b140b98eb6 0x1dcc1f383f11b46) (w 0x16405c875c81d3 0x107463a405981c2 0x92c2e940e19882 0x157c3b141598486)) (q (w 0x199c49a840509ae 0x1cbc6ce816d016e 0x1da416c82d305ae 0x164161875f0ee6) (w 0x7440308dd6835f 0x7ee02c876d1b3a 0x2e20d7c1af0171 0x88e02c820185a6)))) (q (q (q (w 0x31643b181250e19 0xb7c05681d70356 0xb0c3af87730eb6 0x2da092c72f00b2) (w 0x7c6ce87631a72 0x1d7c3b9876905ae 0x1d8a0d5c0590586 0x24d420284d70636)) (q (w 0xb746ce80b70cce 0x1dcc3b481ab024a 0x88c02c82c30ebe 0x4960d787550d2a) (w 0x24c0d5c1ab0171 0x36a20d7c75f0ed2 0x13540cf876f17aa 0x233449a822d11e2))) (q (q (w 0x147432f86670ec6 0x1d6c397816d17a6 0x30dc16982db03be 0x494035824b035e) (w 0x16f43af87730ed2 0x8bc035412580b2 0xf840ef804500be 0xf9c6d185690a92)) (q (w 0x135c3b8854f0ec6 0x24d450385cd080a 0x198433388cd12da 0x1dcc3b483230cbe) (w 0x1ba402c82c30eee 0x1da404981250ebe 0x24c3af41258ebe 0x31c49d41af8ed2)))))) (q (q (q (q (q (w 0x1546d681470eb6 0x1dd46e18032847b 0x9ce3ad826b0b56 0x6ec00b8b7f1b4d) (w 0x8f409f82730582 0x197c32782e704c6 0x1cbc374875d169a 0xb0c3af8bfd0662)) (q (w 0x128c07280590b7e 0x49425387691882 0x22bc2e3813a827f 0x6743b180b70cbe) (w 0x1db416982d7003e 0x39402c82c30ebe 0x4fc0838755035e 0x129c3b48c410946))) (q (q (w 0x4fc08380b9024a 0x129c3b48c410946 0x378c2a44107824a 0x1ba43ae82e903be) (w 0x129c62084a301ca 0x197c3278da3024a 0x19944d3881d0ee2 0x1641618257064e)) (q (w 0x1c343bb875f035e 0x4fe3b98769020e 0x2e411ec01f0ec5 0x4fc198875515ca) (w 0x95c193865f115e 0x3940d781070e1a 0x4942538c410946 0xb0c3af87730ed2)))) (q (q (q (w 0x270405c410780b2 0x7446ce41258ec6 0x88c09fcaad1bae 0x1c34022805100d6) (w 0x2a9c0928b050df6 0x1dcc3b68109093a 0x1d541c180590b7e 0x3a40924223820e)) (q (w 0x1da4111827387e2 0x9cc3b442238ee6 0x125455342738ee6 0x16fc3b18125003e) (w 0x88c02c89cb0db6 0x14409f806a824b 0x2c1437d870d008a 0xe0c3b68273024a))) (q (q (w 0x88c4e58755020e 0x6aa092c77300b2 0x88c4e581251356 0x247405c412580b2) (w 0x1c3209fc1050292 0x1d8c491805d103a 0x4fc1c18045182a 0x29843b381050db6)) (q (w 0x19944c2894b134e 0x1ddc3b987690cbe 0x17608383830ebe 0x34a405b81fb00d5) (w 0x164161875f00ba 0x17602c8201024a 0x272c0fd806113f5 0x1640d7805d01ca))))) (q (q (q (q (w 0x7c0898762824b 0x261449a80b905b2 0x1ac47d865f0cce 0xb0c3af8773024a) (w 0x6bc083838300b2 0x261430b8c148173 0x2dc00f865f0ec6 0x1da416b82b11b3a)) (q (w 0xe0c161875f0ee6 0x3944e586db020e 0x1d5402c81af00ba 0x38426b40b98172) (w 0xcc13e80e181d2 0x1da433389350b56 0x17407289cb0db6 0x2e43ad8059035e))) (q (q (w 0x367462c870c8173 0x2dc121825700d6 0x272c05c83271a52 0x1dcc0d7805d01ca) (w 0x17602c82c30ebe 0x126c24e8b850ee9 0x16cc072810b04d6 0x1d7c374810700b2)) (q (w 0xca05bc05d0eba 0x24d43b485ab01c2 0x17437483230cce 0x2dc02c82c30ebe) (w 0x197c32785a50eea 0x1d7c02e86e90646 0x24c3ad80590586 0x2d52049c75f0ed2)))) (q (q (q (w 0x36a45bf80b78196 0x1dcc4538c7d0686 0x5b408383830b7e 0x199c49a865f130a) (w 0x24c16c872f169a 0x1ba402c82c30ed2 0x24c11e875f00ba 0x1760c98a1c80b3)) (q (w 0x52416082f10481 0x31f2049c061036a 0x9ba05cc8fb126e 0x281c2e4857b086a) (w 0xb9c04787eb0aa2 0x197c330864f12da 0x2c2c5e440e18606 0x3a2070c0e101d3))) (q (q (w 0x38409c88af0cbe 0x198c452813881c3 0xed2070c30301c2 0x31c01940e9818e) (w 0x16c46d941078b56 0x496545806a8227 0x9342b98d010461 0x6ae1818662827f)) (q (w 0x22e415582a71241 0x2a0a0d7c3030356 0x12045a241fb815a 0x5440b087911abe) (w 0xa842d580330b52 0x80644786b282a3 0x389443742238cfa 0x11e420c8aa6847b))))))))) (q (q (q (q (q (q (q (q (w 0x205c181809484d7 0x134a04ac6bb117e 0x370c25384c30446 0x11ac5dc839b1126) (w 0x16a441f83f110f6 0x10745c784e917f6 0xcc2d2800305c2 0xcc5b682a10b56)) (q (w 0x21bc2d280030b56 0x80460442238b52 0x2e4c3b7867d02a2 0x2ee41cb88931b86) (w 0x88c5b6846b08fa 0xcc20e887b05c2 0x21bc2d280030b56 0x2ff439241518b52))) (q (q (w 0x205c6e48e2502de 0x8062d482a110de 0x281c12a82a3112d 0x2c4c191828b19ee) (w 0x16a443c8bfb0606 0xa840a88e03095a 0x22fc2f2896d102e 0x80420286bb0d66)) (q (w 0x224c43783f1095a 0x16a441f8e0317f6 0x8f2100c2a102a2 0x16ac01984810b52) (w 0x195445c42238542 0x3d406f81ab0cc2 0x169400187911b92 0xc0c15081511c06)))) (q (q (q (w 0x8f62d48893102e 0x21bc11e80c71335 0x16ac01982010b52 0x8f605688b88403) (w 0x88c26a80951abd 0x12b4100846b0902 0x380c2d5803310de 0x16a444982a102a2)) (q (w 0x79c64c86c2812b 0x2104025872682a3 0x1cba0a8cd7702a2 0x195c16482e701d6) (w 0x22fc2f283230546 0x320426a89950d76 0x120423582019356 0xc27385ab0066))) (q (q (w 0x364a111c0950b4a 0x3432137c4f900c6 0x544422890f054a 0x1ac445f8967135e) (w 0x268c68584d90d76 0x5cc564415185c2 0x11ac31b806b02a2 0x9bc083822309ba)) (q (w 0x25407484e708f2 0x16ac01985a50006 0x227412b872c820f 0x1c2a0a8caeb064e) (w 0x1d3c3a9874d0072 0x14620a8c1510592 0x252089c11308ba 0x41c2d580331516))))) (q (q (q (q (w 0x9ce0b98adc8447 0xcc240846b0402 0x2cbc25b42018b56 0x9f4089820084fb) (w 0x2545d085a908f2 0x169400182e1020e 0x80615085ab0066 0x54440f88df1031)) (q (w 0x1ad445f89a70226 0x8044d184d90d76 0x41c111806b04fa 0x2542d280030b52) (w 0xcc23c848108d6 0x2f4c40941078b56 0x21dc21486d5117e 0x16a4035827d1072))) (q (q (w 0x12043a2887308f2 0x2545d0885b10e2 0x41c2d2800305c2 0x2a2c15085ab0066) (w 0x5462d58033012a 0x21c423c826f1c15 0xcc04a887702a2 0x1da413981070b56)) (q (w 0x21cc43b855115da 0x21c423c826f19a6 0x2540a880e910b6 0xcc08385a50006) (w 0x139c08941078b56 0xc2d58033020e 0x170a083c0950b4a 0x2e6c04a41138afa)))) (q (q (q (w 0x5462d58033020e 0x2fe2100c06103fd 0x1d6426b422391d6 0xa5e45f816884ff) (w 0x12841c184a715bd 0x12ec24f4299894a 0x1bec45783830d62 0xa6614c80e50276)) (q (w 0xaae009800d11dd 0x28605082db053d 0x246a14ac29512d1 0x6e44f3429f88ee) (w 0xf5c29189ee8563 0x1c5c00883f50a3e 0x327c37a82590706 0x23bc022881503ae))) (q (q (w 0x280440682390486 0x7f40fc881b036e 0x15b44b442bd836e 0x25f215ec1f9057a) (w 0x25a400a8c3b06fe 0x8744c042db836e 0x315c0ed8d47185e 0x205461a84e704ea)) (q (w 0x2eb210ec2db036e 0x87415e81b70196 0x8763dd821d12fa 0x1ab411a85bd04c9) (w 0x8d63dd821d09da 0x7fa0a9c1530d49 0x1eec10e81b7046a 0x7746cd8b28846b)))))) (q (q (q (q (q (w 0x205411a81f3193e 0x87427686ad036e 0x30ec4be41dd8f76 0x28a0eec7bb03ba) (w 0x13b414742238446 0x7763dd81dd043a 0x2cb211ac0650f75 0x148c40f8c851376)) (q (w 0x315c00884dd1322 0x1eec0db823903be 0xa3e40d821d1032 0x2284407891119a1) (w 0x18644c28c491022 0x88c37386dd0686 0x1e0429185c117f2 0x88e38b881b07ea))) (q (q (w 0x261436e8a0d103d 0x88c4c883430146 0x18410e88190486 0x206c1fa87bb03ba) (w 0xa3c38b8235101a 0x8d4406881b07ea 0x2642051ccbd0e2e 0x9840ed81d71582)) (q (w 0x28c11f89930426 0x2032051c7bb036e 0x1e0401182238092 0x1140ff89cf018a) (w 0x28c38b81dd043a 0x88a011c7bb036e 0x3244c8878106b2 0x11411f81cf03b6)))) (q (q (q (w 0x9d461d41cf836e 0x84c01181cf185e 0x28c0228993047e 0x7743dd81b70e2e) (w 0x9d41698cc48047 0x1eec12c825b185e 0x8c0d0802303ba 0x3ac3af40238f76)) (q (w 0x3ae1318cc48147 0x1a920e7c2ab00d5 0xa0edc04911e6 0x16ac3a041dd86fe) (w 0x12a425589748427 0x2624227848e8447 0x2b7410942358d16 0x35740a58dad0e6e))) (q (q (w 0xd4a109cdd10e8a 0xa3e26184c11772 0xa155c2130e75 0x1243ed40df81be) (w 0x12c05342bd8e26 0x29e1e787eb0e52 0xa16dcb3b0291 0x29c42142dd8b26)) (q (w 0xb7e46a8d7c814f 0xc5e07a830305cd 0x210a18dc3131939 0x2604001431f86ea) (w 0xcce20e80028663 0xa13ac2750005 0x1674001427784ee 0xdc62c68002868f))))) (q (q (q (q (w 0xa1bac5910005 0x15d4276437989ce 0xe362c5800286ff 0x108a1f1c5850005) (w 0x106400144078aea 0x104620d8002881f 0x109220cc5750841 0x9e4001441b8aea)) (q (w 0x10762cd800284f3 0xa210c9170005 0x15d427544239416 0x10a651e8002884b) (w 0xa223ca2f0005 0x2b4c0014449939e 0x11764638002889f 0xa242c6f70005))) (q (q (w 0x289c00144958d12 0x129645080028937 0xa254c575175d 0x115400144bb970a) (w 0x110e221800288ab 0x2eb2262cba10005 0x2b5400144d38aea 0x13ae2ba8bd689cf)) (q (w 0xa276cc430005 0x2db4001451b8bee 0x151e65380028a5f 0xa2a6ca6d0005) (w 0x2e340014557995e 0xd161a280028abf 0xa2b4cb8f0005 0x2a1c001456d99ea)))) (q (q (q (w 0x161651580028afb 0xa1bec37d0005 0x29bc0014589942e 0x15ae2b580028b17) (w 0xa2c0c5810005 0x14d4001458d967a 0x163e2ba88508a6b 0xa2c8c5751b19)) (q (w 0x258400140838106 0x166e5a780028b27 0xa2cecdc30005 0xd4c00145b3928e) (w 0x16de512800286a7 0x29da14dc5750535 0x30d400145c78aea 0x17be58380028ba7))) (q (q (w 0xa110c2210005 0x1e6c00140b38166 0xb3e16780028be7 0xd420c8c1910005) (w 0x115c00143518aea 0xa36146800288af 0xa2fbc8db0005 0x2a5400142118422)) (q (w 0xc0618080028c2f 0xa272c57509c9 0x74c0014217842e 0xed61da800283a7) (w 0xa2bac5750bd5 0xec400141138226 0x9ae13580028763 0xa074c0e90005))))))) (q (q (q (q (q (q (w 0x181400140cd819a 0xe14780028bd7 0x24a147ca651c05 0x139c1674093818e) (w 0x641af84e915b6 0xd0203ac26100ea 0x3dc1e68adb0842 0x1040f68cb9074a)) (q (w 0x7540ec840302fa 0x159403a819504b6 0x8fc47781f305e2 0x131c06381470482) (w 0x41404980610242 0xa3c4374075989a 0x102400d814b0b52 0x5c5bf8a1508d6))) (q (q (w 0x4844d580750372 0x51c626810501ca 0x1860308093018e 0x26140148365188d) (w 0x135c2a886b118da 0x1f7c3f587e90fde 0x1f643ce87e10fb6 0x270a014c5a10b4a)) (q (w 0x11ac2e140758666 0x3de2f28dc08127 0x206440684370ebd 0x36e06d85708243) (w 0x84a0ecc3f90765 0x30bc674821382da 0xb3e1f88a78851f 0x1f82178c5a50fa9)))) (q (q (q (w 0x5a43eb43b38b4a 0x684389442180d6 0x1fbc557824304ae 0x1f843ad846b15b6) (w 0x1faa263c7d70fd6 0x302435d88bf0842 0x1cdc3f081610fde 0x131c3ad846b0902)) (q (w 0x2ee420c41619062 0x40c3f2812d077e 0x2ee220cc43902c2 0xc4c052812b077e) (w 0x32a463384390832 0x4ae0b081030fca 0x20c4095847d1725 0x20c424081610fca))) (q (q (w 0x106624088308257 0x17440e8ca50fd1 0x1c4c47f806b0fd6 0x1fbc3ec879d0fc6) (w 0x379409c44218fae 0x108401f812d01ca 0x186456d816106a2 0x1c0435a89a70d76)) (q (w 0x4ac3ef87ef1772 0x4b63f287e108d6 0x1b44bd8a030fad 0x1c4c4d18029057a) (w 0xf2c1e2803f12ba 0x4b459c8035077e 0x17c456d84ad02c2 0x1f945dc87010d76))))) (q (q (q (q (w 0x55c23587ef08f2 0x1f7c39b85a30066 0x10ca01ac7e10256 0x29443f5838319ee) (w 0x31ec2e687d70af2 0x1aec45f84ad05f6 0x4b638086b312da 0x83c12180050e25)) (q (w 0x1ac0ef8051045e 0xfc4014897b0a92 0xf244ae87eb0fb6 0xd445483c70776) (w 0x2b6c4b38bb9025a 0x1fbc25687010d76 0x1cdc0ab85a30066 0x1f9409587df0832))) (q (q (w 0x163be87e108d6 0x295a014c24b0fad 0x1f5a01acb1508e2 0xdd2095c01b0a16) (w 0x26140ed412d84c6 0xde468c41db915e 0x28e0518810841f 0x57a1b9c373178d)) (q (w 0x3224409415f82da 0x2ee20afc2ab02be 0x14bc1998a390fca 0x1fbc5518c088557) (w 0x278c3ad80e50efa 0x2a40958c670942 0x1f84235833308d2 0x1fa1ddc4c5094a)))) (q (q (q (w 0x287c00582bd02f2 0x4ec054804508d2 0x22bc3be812b0272 0x11ac26a86b1020a) (w 0xf041e4852f08ae 0xaac07281030996 0x129c26283330256 0x29e20bcc7e1090a)) (q (w 0x11ac3ed87e114fa 0xe0c1a1852f06b6 0x4ac0bc859d0776 0xd7c44284e882f3) (w 0x5e419987e508d2 0x2212155c52f0b3a 0xeee297859d0fca 0x26c43ed8c7d0fd5))) (q (q (w 0x2a0c1f383bb09d2 0x4e445787e10d62 0xaac05480c70efa 0x4ac2f5852f08d6) (w 0xccc25080e502f2 0xb9c2ca812c8557 0x4ac3ea830916e6 0x279c274412d8fde)) (q (w 0x2afc1af82bd0f6e 0x1f6c095834302b6 0x28545c18a530efa 0x39409681050efa) (w 0x2e4c496875b0602 0xfc425381790666 0x1f8463e86bb0bca 0x11ac3ed87e50556)))))) (q (q (q (q (q (w 0x4b63f5847d0256 0x1f9445485eb01b1 0x366297812d0556 0x1f942d18bb90065) (w 0x168413e8ada825b 0xd641ee837e82f3 0x2b6c19e88ed02f2 0x261457083d882f3)) (q (w 0x8c456e8abe84fb 0x1f14291851f033e 0xf3c3db824300f6 0x31f435d896707e2) (w 0x148c28f407b8256 0x1f43eb80090042 0x4ac0228abf02e6 0x1f5a03ec3f1079e))) (q (q (w 0x4ac23585230042 0x67c01482308557 0x1edc03d807d0a3e 0x4ac63e86bb12ce) (w 0x100c155835f078a 0x2b6c3db812d02c2 0xfc41e785a30066 0xa623587eb0fc2)) (q (w 0x2a6c03f80090a3d 0xd0c007851e80f7 0x3e03d804502b6 0x1f5c3be8abf02d5) (w 0xfc155800f02e6 0xf3c3ec879d0fc6 0x4ac63e86bb07e2 0x10ac09f400f88d6)))) (q (q (q (w 0xdbc2ae80270076 0x12c036806f1b6a 0x1c4c3e4824d0ef6 0x26144d38029001e) (w 0x1ac435a89670be2 0x11ac1f88c7d0d76 0x1f840b0810f0256 0x1fbc3db812d074e)) (q (w 0x2f52007cadb0fd6 0x1aec291896716f6 0x1c4c26487c9049a 0x11ac6c98179008a) (w 0xcf43f087e50256 0xcc56d87b7025a 0x1f6a013c7eb0b46 0x2a2a007c027001e))) (q (q (w 0x5ec56d82b106fe 0x4b419e8337090e 0x160028419001e 0xb9c175820503dd) (w 0x2746ff8c650b06 0x17944a585db0c6a 0x2a0c35d86b10156 0x13c3f583f118fa)) (q (w 0x1e740228d930fb6 0xcf43f2812b0fb2 0x120439b8adb01ea 0x1df400287d51062) (w 0x11ac3f0812d044e 0x17c6c94027801e 0xfc41fd87db0e26 0x2b6c0138a590fd6))))) (q (q (q (q (w 0x1f94095846b01ea 0x3c096833d0fc2 0x20c400287d50efa 0xf9c3dc8ad0804f) (w 0xee0958af28053 0xe6c2bd89eb0799 0x1b63f187e9112e 0x216428c83831bb9)) (q (w 0x1b4298855106fe 0x95412b8713007e 0xec3eb860d0606 0x120439b82270fde) (w 0x25b42f281610986 0x1aec45f87eb0d66 0x3c418802909b2 0x1f84235812b025a))) (q (q (w 0x1f5401387df15b6 0x77c319403b800a 0x29641748243008a 0x1f5c0728bc90606) (w 0x179445f87e51622 0x1fbc09584d90d76 0x2b6c014803b0772 0x3c19b87e108d6)) (q (w 0x4b400287d50efa 0x6c41880270fbe 0x3e0ea819c800b 0x9e3748a11103d) (w 0x7c2014c303190e 0x13ec098403b840e 0x1ab430d406d89f2 0x13ec27c85a50fca)))) (q (q (q (w 0x1be0cd8199032a 0x1ee0cd827b0bed 0x1c8a03ec0cb0ae9 0x5bc3c7828f14ce) (w 0x6640cd8195185e 0x151c559407f90da 0x33ac2d38043109e 0x3554037807b0d5a)) (q (w 0x13fc0ca84f90336 0x13f427d833f0332 0x135416180928087 0x1c1445f893515d6) (w 0x12b403f8a070e0e 0x169c427854710be 0x13ec27f84f919d6 0x25dc181888310da))) (q (q (w 0x6640cd8195185e 0x1bc021887f0ffe 0x1fc356807a80ff 0x1be27d84f900de) (w 0x1e3c3f28dad0e45 0x137c702814b02de 0x21fc037806b0496 0x13bc3ff89770086)) (q (w 0x66c0ca8c2f1052 0x10e441886d0332 0x30c16c84810535 0x1684036887a80df) (w 0x10c27f84f90a9a 0x12b42a88c608087 0x16a407c887a80db 0x135a021c0430fca)))))))) (q (q (q (q (q (q (w 0x3d4523407b9482 0x10441a0407f9172 0x4a406e837f1486 0x10c006852113da) (w 0x9e01387c28127 0x4c049801f1805 0x774601409d802a 0x4c1f283a301f3)) (q (w 0x106c00f800d002a 0x27604e841f067a 0x43e3908cb109ad 0xf941f3838300f5) (w 0x1ee00680150252 0x10c04e840f0965 0x4b6060809c8253 0x304c03dc4ad00f5))) (q (q (w 0x33942048bf71c06 0x118400981dd0252 0x4a600f812d013a 0x1ec098c5a50fdd) (w 0x4a4204843f0766 0x4b40df407b803e 0x344f6407b80f6 0x1ee04e846100f6)) (q (w 0x7c0098bcb15b5 0x27403d833306fe 0x21a403f88088253 0x4fe04a8d1a825b) (w 0x4a4230800d1371 0x6a03dc09d00f6 0x169400d409d8b56 0x1fc427b881e8253)))) (q (q (q (w 0x1d7c40988191036 0x13644b5845a82c3 0x5e6063807a82d7 0x5ee5068a2901a5) (w 0x7c6018093136d 0x5403d80630026 0x106c07c409382f2 0x4c00a8093073a)) (q (w 0xca049c01f02f2 0x1ec230809d813a 0x18c1f240f9803e 0x1ee07c809300f6) (w 0x304c049c3fb02f5 0x2fec6b98e0319da 0x2243f740f997ee 0x4ac3f087df0faa))) (q (q (w 0x101c04141798efa 0x10c5dc8aa682f7 0xcf4261817a832b 0x666021834082f7) (w 0x22aa0cdc04308fd 0x10c52e41ef8086 0xa3e02188e8840f 0x2ee20cec0430339)) (q (w 0x10c45442ab8086 0xbae0218b928563 0x239a180c04316ed 0x10c49643098086) (w 0xd060218c9e867f 0x16221b7c0431965 0x10c5ac43a38086 0xefe02185b28777))))) (q (q (q (q (w 0x17ea1a9c04306a5 0x10c6a343c58086 0xf2e02188ec8793 0x12da1eec0430965) (w 0x10c1c343e58086 0xd3e021834e870f 0x3a001c0430005 0xccc019400f8086)) (q (w 0x101e55b83228087 0x65c169836f03f9 0x2b8c03d8d8e86df 0x208a20dc2ab0833) (w 0xcac46e44218b56 0xcac1d6442b865a 0x16a441543ad865a 0x1e0c0ae88268873))) (q (q (w 0x2b740b1445b9016 0x116e0a5845b1a42 0xc9c0f0830b01b5 0x22fc3cb86dd064a) (w 0x29342a886d5135e 0x92c3d1832f0656 0x116c41985a9105e 0x116e2d588231016)) (q (w 0x6741af81b303b9 0x12540cc83bd03ee 0x16ac41184e70936 0x169421c882d06f2) (w 0x20ca0d9c7bd08b6 0x92c0d987f31c0a 0xef221cc82f0f7a 0x1254154819903be)))) (q (q (q (w 0x20b424d83791066 0x1694405824b0872 0x1ef441782a1027e 0x6ce21081b30fe6) (w 0xde420c844307c9 0x1941ad828e8553 0x10e61bc85188843 0x293441082a91059)) (q (w 0x1a9c34689f7114e 0xcac1948833075a 0x208c2d2882f065e 0x110e2d4882b0b56) (w 0x116e1bc820f0989 0x106402f8a6b0555 0x229c40e88210e32 0x1b4c4d7868f0dba))) (q (q (w 0x202c22d882d149a 0xca422188251066 0x20bc150832f0656 0x20ac2d588230b4a) (w 0x6ce41381b30b52 0x2082221c33316d5 0x6cc3ec845b803e 0xcbc526883288c3)) (q (w 0x209c453868b0d9e 0x185a23fc3290656 0x2df40cc84858822 0x162c10c839b0376) (w 0x11fc41683790a82 0x208c2d3882b08c2 0x11fe41781b30fb2 0x11ac39e816d059d)))))) (q (q (q (q (w 0xcac194852f08ae 0x20bc23f88271016 0x121e1998a7a82db 0xccc0b680731041) (w 0x1ce0d987d908fe 0x2a820b6c1050321 0x38b223fc3ad095a 0x161a24dc3ad095a)) (q (w 0xca441383f10426 0x1cf4417880b0656 0xbec07285ee8967 0xfc4109847e896f) (w 0x49c11088271066 0x20bc03988251016 0x49e0d987d904f2 0xfc425682350935))) (q (q (w 0x8844138833114e 0x1cc412832b0652 0x208c0d987d9105e 0x32c3ec4127824e) (w 0x229c41342138366 0xca421586a70d1a 0x1fcc03988250656 0x8d64178461024e)) (q (w 0x12cc0b880bb0281 0x3943b089151046 0x1a2c4c484970bf2 0xcac1948827114e) (w 0x209409387f3065a 0x1e0c417846100e6 0x49e0d987d9046a 0x262441383ad1065)))) (q (q (w 0x49c02283db0d16 0xca4039882508c2 0x11ac46440738656 0x5cc38c83f314f2) (w 0xca448a81430296 0x6cc3ec80c90656 0x5c1a88466824f 0x40407f84d3142a)) (w 0x6cc3ec80c900e6 0x93c1270283 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,8523391177982414659698),(2,119309226369078),(3,5829734127279257632800),(7,1049437680969285774),(13,12215115830),(15,1695927),(16,279805884528870633537433624608),(17,127005874454574),(18,2535548817783202240660741470543901),(19,12483526717),(20,56220917374822364020711483),(22,827043686533867342118183862342),(25,1753174),(26,240186664709775253519741476889),(27,37782916774043986778521632),(28,309519165923712737481087778833),(29,10994750418568285085706),(33,120410684145750),(38,122406174417886809864421391),(41,193138595101796551330933891082),(44,1277980),(46,12148154512),(48,118210050777247),(52,309519165923712737481155018784),(53,1425454),(54,2535581007247682051848164851703840),(55,1044953323332116595),(56,1950076232918024206),(57,933955),(58,8634062633025789968498),(59,1058470169796755610),(61,14161666199),(62,968376186748395635),(63,27506087995559712257204246),(65,995415378846400626),(66,65289668897444495090720913),(68,309514329630138465305336471574),(69,69521278372114502424944672),(73,309519165923789312967666040849),(74,15435522103),(76,127242468005662085500534803),(78,14362787999),(79,307042076882487431396084695084),(80,9002857884217955819673),(81,981870484969185307),(83,4665464295147507733390974425366575),(88,963870386419859479),(89,571996912733853104283539791986),(91,118210789040294),(92,279803768576604373966018437152),(102,8338910223695779127410),(105,106390084321065885076029457),(106,14020088496554242351149),(108,986406528108871734),(109,7464206541237453734074509424951330),(110,113813212414094),(111,1032479775902164654429017956383),(112,3691708065215589379378009461702673),(116,1040451924875534450),(117,1040432681274695731),(123,1950152650922614810),(124,70730646931614497103020064),(125,279794095989244148338743451662),(126,8377647825138995449960361045000223),(131,977368534273679392),(134,12282290222),(135,12987489691780497276944),(136,8701433523733667265032464413892622),(137,73753035258635561605455986),(139,517286689366230118061172669833153459150879),(141,279803768244540444497489870862),(142,968376734893449358),(143,19647110820264355939172366),(144,579418203821215273038163435562),(145,309512515282083774287235506198),(146,127008761372718),(147,7932816110354032091203),(148,12215115891),(149,12214255649),(150,539798076754199746246133145622),(152,12214829171),(154,571966081251154743316013768764),(159,126456320933943),(160,968361341596426307),(166,711654513232322591),(167,711654510548230177),(168,87415134281760),(169,10551893411576533925905),(172,765690009562390577),(173,34155733468823776454246414),(175,10470228001),(176,8633913981794037268512),(177,10470162465),(180,96718677764131256539545629),(181,240186967199498103152342990870),(182,8080516178031087370354),(188,65893320177534708943863830),(189,8154429270511809306781),(193,2170470394864720200476963125854239),(194,252565762575990229080561827850),(199,14905419600110310195234),(200,842273745968218226),(202,14430126284),(204,14228750536),(205,119311441690777),(206,12081004712),(208,127005405601937),(211,1324114369164148775),(213,86745039536134485736423450),(214,2535585955985303143781221217329166),(215,309512515282083773737479692314),(217,548919),(222,8523413677836462317741),(223,10604445729),(224,15637995687),(225,127008761307311),(227,8117553796211801309340),(228,15704367200),(229,31738066224965565326655522),(230,15200626076826045120544),(231,129205166858286),(233,309519467786282299260091490318),(234,128104850071694),(236,18777373921608059924054163248659177506),(237,1022603762376443580140264611857),(238,1058472919313989746),(242,127007553347729),(246,127558852731055),(247,118211191816345),(248,10994736881380184383498),(253,240186966941122062539573903385),(254,102816686727334),(255,1053944579131490446),(256,1053944579131490463),(259,7933050324479871901896),(260,102816619552880),(261,25942769225122153660669548427196984680334556897306),(263,1058472918575865970),(264,109413957820530),(265,14429642819),(267,842273747243212914),(268,1058470170803470504),(270,1058472918306521134),(271,390660774542806199975480254115423709274138),(272,102816619053134),(273,117269494288334069109948482),(274,411078048925822023393198867443441444667426),(277,12322785372643577421855),(278,11142342363015744405542),(283,792729753094504593),(285,792727004046802990),(286,86441553675610017862246425),(295,15089733922307694649371),(297,11806479192865420779552),(302,71946493676246668789299004826024402958),(303,581900130225930512271197724686),(306,1040432681274704047),(307,1445724207648178236),(308,96722588789153246367678496),(309,14430150770),(311,69823841881953629843873951),(312,11289920815357093109778),(313,118208171581585),(314,100617462112370),(315,102816485367922),(316,102816619585650),(318,8377382952218088548518203918508046),(319,34155991763780352531103776),(322,10201727009),(325,114859759342597481028821024),(326,102816619290738),(327,977397681265098894),(328,63140865383266934065693321275441217602),(329,117269494144196338226946082),(330,8523229028602338467990),(331,130870832168244530724995101),(332,542281209391555010140188172302),(333,70125667499463421895819379),(334,8276094665860160089353458796740640),(335,16617317561419301641822435184342130698),(340,1058472920455176306),(341,14564384972),(344,14832836817),(345,14362239088),(346,981886980864598043),(347,828762947891413043),(350,7600878292668978028559),(359,34155733468823776722993184),(360,824258249557745814),(362,1288112508703596570),(365,968389379277144214),(366,124258908258418),(367,114856586867443558987186241),(369,96722736381154319414001696),(373,121510733349021),(374,103915862737067),(375,851283145722814619),(376,102266796138554),(384,118211392749710),(386,1053929182612791326),(387,309519165923766794971609792538),(388,1040449725315334286),(395,94905288935630121780789279),(397,8375673092609590755485),(398,7362824205291480153206371719323709),(399,927820695592099855),(400,1271288134118283426971757827006145081196797986),(408,1062978720179241074),(409,120410953375858),(410,12986944727088460570656),(413,4169432591649756012561),(415,121510599155912),(416,842273747646120104),(418,115461271756914),(419,16443154546),(420,255041945181199821217651351566),(421,1468229559387750471),(423,8523382166934332252302),(424,119861331779699),(425,69823546729544850863652978),(426,27808651491859996669722653),(435,532377691032703401500782886926),(436,37782916774041237999403034),(439,12550856885),(440,134155586912370),(441,127008157278374),(442,134154512908402),(443,127007083249801),(444,129208120270962),(445,927828388952268815),(446,1049459124130234482),(447,15705333875),(451,118211728736439),(452,118209782366254),(454,124808731189362),(456,7343049349592778218679346689310730),(457,12550856873),(458,12175328519691929477130),(464,8634067138824709456076),(465,986406526230118514),(468,1630361895557537869),(471,8633913931764177690667),(472,968391028141899890),(473,12214755424),(474,1040451924875460722),(477,986399382491603098),(478,129207784546474),(479,6936818041063652671602),(481,1661872248266997774),(482,8080516178031825715357),(484,98967926169768),(485,116562259992721),(489,14508844018487257410486286),(494,118211728760977),(497,134705409843314),(498,1040455773166665935),(511,34155069282441135797829663),(512,8321769503),(513,14027440272),(514,12987016787981905813536),(515,8296297847301297351307029624668192),(517,123314123386405015691821122),(518,19949416053143706691321866),(519,118211795902578),(520,120410819158130),(522,12470512451469814947858),(524,127008090284239),(525,127008023109836),(526,16443416690),(528,977399330868158639),(529,986406529451376754),(530,15436898419),(531,129207314809039),(532,1017928977057505394),(534,856720401243413320762238025787),(536,101167352119342),(537,500184299868538469886584078382),(539,37782879876059936313393181),(540,1058472920589320306),(541,2398324453952106733582),(542,10551803340134145040398),(543,119858982183002),(544,12214255646),(545,1040451924875731058),(546,309519165923766780676683456544),(547,1017933926604423282),(548,842273746773524594),(549,73752592536779443454320793),(551,115461003321458),(554,102816686727282),(555,120410952900722),(557,12281561155),(558,1058473471284658290),(559,6125797787819870336855373083172906),(571,123615100178952994213257226),(573,106696226800973937059004448),(578,124259512524914),(579,1058466323385409650),(582,8597223194671707512982),(584,12987485171139580911648),(586,124259244089458),(594,986407080079966322),(596,1040433780786192499),(603,842273743283134491),(605,777500097263769101223275757627),(607,2028478672963555933725056765018140),(610,8338914727845095194738),(612,12987016787981636993041),(615,1022604971449958754996294475818),(616,981897974974726225),(617,837770147146154099),(621,114856586921469712085499963),(623,20771479611373918284407259527203119136),(624,14351864159359312584731),(625,194621209362531),(626,126458467868762),(627,124257364779122),(628,15705358563),(629,837770146072354931),(630,8338896710697739272306),(632,85769423691809),(642,309519165923789306371334471709),(651,1058459725644046478),(653,129208187412594),(654,279803768724178326555627741209),(660,1621353597059530792),(663,120411020517490),(666,1058472917770510450),(667,96720928442581621129281584),(671,277331515939561726010775109666),(672,127008761110697),(673,8486484176285388226592),(674,1058470168789909645),(675,1099002568590942322),(677,856725237389422652494229135419),(678,1099002566443196530),(682,1072111387911702669827462397966),(683,846779546565165170),(684,4685689757393953241241532473016346),(687,842274297670320242),(688,1040455772025577647),(689,1058458625931337901),(690,15906717868),(691,15906472108),(692,1017928976990388338),(693,1017933376915914866),(694,8670956121171934175346),(699,7708172341677700124820318760296474),(702,8670816494190054449266),(704,1032495794575179479632694444058),(706,986407080079573106),(709,124257096343666),(710,1058472919582457970),(711,15436791923),(712,126457662562382),(713,1040449723973427314),(716,126454441230369),(717,8634067138824910782578),(718,990912328974811250),(719,12987489698378708287520),(726,1751962934055714870),(727,1445740694684819470),(730,8043600154838469697559),(731,842273747041992818),(738,7932942225992777457819),(739,6936818044912748806259),(743,747805852612901954708832616486),(744,1751936541212688394),(745,1058473471284396146),(746,1769950939722170378),(747,113256207884352),(748,14315123789751604543522),(750,1842008533760098314),(751,15089887040847405711394),(752,279807093454649707523289243680),(753,14942272563556993196059),(754,3547451),(755,65894058065304357106352144),(756,109412398870107956041179215),(757,120410952818802),(758,106692315775975040398090319),(759,846779546565034098),(761,1032495794575179479080858001434),(762,708167594758010030823435526176),(766,14462634693044667080722),(767,3449113),(768,539798078008857579082884579358),(769,128658095661223),(771,104576031409769848825667615),(772,3416349),(773,11585118260681968443421),(774,11806208973589042167833),(775,3023135),(780,3547423),(782,1053962167894270027),(783,14499591248083033849922),(784,1765473732937826358),(785,1837531326975754294),(786,12323479003411378044942),(787,3186983),(788,579421832443497172223551340570),(790,3350823),(791,126456320385082),(792,3219755),(796,34154552733070276633559054),(798,3481903),(800,34155991687194967395319822),(801,264949393987766175309473579026),(803,539796869009287016404792639519),(804,3383607),(805,10671480878),(806,2398346975798534291481),(807,3383611),(808,240188176272918688670088126495),(810,96718677547955176427749399),(812,34155991687204313848209440),(813,3350845),(821,3187015),(823,3219811),(824,14647165200672710262850),(825,3219787),(826,14942313105852063088706),(827,15052993570294320398402),(828,13578424996245335941165),(829,127005405356078),(831,1589806406348177440),(832,279803768576604364068803043350),(834,264946977058590268120166260767),(838,3481935),(842,10604478497),(843,927828391167139870),(845,113254932553775),(846,13577312604387052888081),(847,37781330205429360616488985),(848,1058442131310518414),(849,1445706064028385306),(850,10551893412126692392977),(852,3514715),(853,1040432131048849454),(854,1044962122311065775),(855,11585118278274758623261),(859,86871082672158),(860,927828391099752463),(862,981897974974750798),(863,37783211994004011390222362),(865,13356496664934795034666),(866,927828392173494287),(869,1589869078779486234),(870,37782473903561930608689177),(871,3416427),(872,34156139369260888915304480),(875,10551947467966604615705),(876,309519165923762285324668370958),(880,13614206068893428342816),(885,35365286459720864111280180),(887,34156139261156903793066016),(888,37782510941182860168790047),(892,52174511276858908223245567086349860904),(893,24181431311140196295327758),(895,10551929453568162258970),(896,12987070831177367224352),(897,85769423659067),(900,100615985537169),(904,111229809408576032768532528),(909,101167352111254),(910,3732416480631746550397719739105311),(917,458071970269077539887304269856),(922,86441553765684210439553055),(936,128657223237738),(946,95665095450673),(957,34156139337730741036646417),(971,130868618297737561342558240),(979,282280555164973319511150526504),(983,1044962120432017454),(985,23878683261842879380979743),(988,8523382168583667310797),(991,122105197422654854925770786),(992,12987192428367373336655),(995,13355924648406880313355),(997,837722862441324602),(1000,106390084321065885076414496),(1001,12987016787981905428497),(1006,11142306355109513519118),(1014,12765583798203610259485),(1027,127007485976746),(1038,111225787599529899735916561),(1048,1753203),(1054,64475265903537215234865257122017591328),(1062,11142189240628413808657),(1065,1753143),(1067,12986944724889504055321),(1075,85770296361021),(1082,37782289539703984942719001),(1101,1058448728514699406),(1105,34155069282443883503108113),(1107,12322934001327489499206),(1110,747675611052908593),(1111,3383583),(1113,8043618185727237677083),(1114,12802603372845937917984),(1115,13577312604387119996975),(1116,10551947470165694996502),(1117,8375664079363223412878),(1118,1058459725644292241),(1119,3547457),(1120,118208171557006),(1121,15503646873),(1122,837722313356206107),(1124,14497276047),(1126,3383599),(1127,12986944725439260139551),(1128,2892063),(1129,279803768724178316658479456278),(1130,927827290380312637),(1132,711647912471961630),(1136,19647258394225192691089440),(1138,1059731987518848873676346228762),(1143,1058448728514674830),(1146,10588994101595125514272),(1147,6775032974612055878588697816588302),(1148,37783101309046414865981457),(1149,11806425149669892284448),(1150,981870488190722141),(1152,111225787599529898595065903),(1153,113811266068646),(1154,819738702581866553),(1157,10551947470165694996494),(1158,86441775180659589822799886),(1159,11142315338119512449038),(1160,10604380193),(1161,127558852591791),(1162,968374535870169230),(1165,123314123386405014953541657),(1166,102816619585687),(1167,14362239040),(1170,14508844000472858901004302),(1171,19647258394216945615552526),(1172,3121505),(1175,309517654212945806846964482062),(1176,14362787904),(1177,14362787964),(1178,3514721),(1180,1445708812874547232),(1182,19647258394225192422604814),(1183,29319698112943135964528654),(1184,86441110935733452277014553),(1185,31738103154494604124217358),(1186,1292586425543950368),(1188,29319845722916825407553568),(1189,3383643),(1190,2892123),(1191,1040450275608232111),(1192,3416379),(1193,2580767),(1194,117661569540174),(1195,119861130215514),(1196,117657945636953),(1197,102816485294234),(1198,1040449725382910154),(1199,117658348314654),(1201,309519165923766780675810918429),(1202,117659959279646),(1203,3547439),(1204,1040432131183337622),(1206,3416445),(1207,247605237042488134778759692312),(1208,100617260572822),(1209,29319661219454985995280398),(1210,14315123807345938333762),(1211,98967590600828),(1212,93469629595694),(1215,12214599767),(1217,1035913683047817277),(1218,3383631),(1219,279803768576604378913216659487),(1220,3416411),(1221,968388282987126926),(1222,1441237650182111264),(1223,14020088509750865256508),(1224,1044962120432017583),(1225,1040432130981970062),(1227,8486340029205837258813),(1228,8321900591),(1229,118761685901462),(1230,19647110820264355939139598),(1232,119857371389982),(1233,13825605713),(1235,3481969),(1236,111232982023371780029546528),(1237,14631010397),(1239,3383659),(1240,127007553347726),(1242,19647110820272602746191886),(1243,8634058125027915120782),(1246,34156139382775536758947882),(1247,968376734893449369),(1250,2398346971400487747601),(1252,4340675843357545881435299715080224),(1254,264946674421302465400494309390),(1257,128105655492774),(1259,19647258394225192691040270),(1261,842268248410013742),(1262,19647258443769736394440730),(1264,6863008486290155315225),(1272,96218408665131),(1274,1058448728581857422),(1277,842269349196808334),(1278,96218677321870),(1282,79169199677487),(1283,14020088508102268911676),(1284,972895730905194646),(1286,13577366650333239574576),(1287,1040449725315760270),(1289,968389380955103382),(1290,14430126247),(1292,113259362132049),(1296,127006881996969),(1300,3023201),(1302,12214730839),(1304,118211594494102),(1305,6715263390866586460175),(1306,8154384215269987958920),(1307,100065759387672),(1308,120410617782426),(1311,27808651491856696322809878),(1314,1292566082363932698),(1316,11806479192865420607517),(1318,13356005721448725102666),(1320,29319845736440270149992480),(1322,32342381650910976496230442),(1324,29319698112917294823981070),(1328,12765709902292852490266),(1329,100953939450947229094297614),(1330,29319845736440270149648410),(1343,1058448728716075162),(1344,15503999081),(1345,29319698112917294823981078),(1348,309514329630174497402702397472),(1349,127008761372847),(1350,8670987648019868508330),(1353,708156714425885718883279953952),(1356,871610736541905742518072639502),(1359,7674566194725924225164),(1360,1562802403186180128),(1363,14497276114),(1365,130567567578587403869487118),(1366,842269349196734606),(1368,8296213655892576140887563882840074),(1371,123617277192009961460531234),(1374,111225344855148633803726895),(1375,7600878300365559554063),(1379,2292152473388800892537029227970585),(1382,1945599024791339022),(1384,927841585306673206),(1388,1058466873409683661),(1389,15436529779),(1390,118208238706833),(1395,827009236169709322316370542671),(1397,11806479192865622130720),(1399,16617114724944771795730637837180223498),(1400,309519165813032273038830600224),(1402,15680295474736128606282),(1405,10551785325185745502233),(1407,10551893420373096783894),(1415,7017998479299053705295269300813850),(1417,309514329630138468605683433504),(1418,86441406191725022686732313),(1419,1058470170803519662),(1420,19647258430245742634549270),(1421,3691638735738239548982752413351968),(1422,113808983597131),(1423,129207784677578),(1424,1058470171944542412),(1427,824254950418817166),(1429,127008761258153),(1430,13577366650333239771216),(1432,23878683284360327426474001),(1433,134155989614649),(1434,11812593834),(1437,118211594076303),(1439,10551947455322220896270),(1441,109416420462973059682918430),(1443,1558361475721683018),(1444,282280554205729115229634494482),(1448,2974049),(1449,1558361475721682970),(1450,968382783818088598),(1453,127008761372855),(1455,127008090284182),(1459,972895730301067417),(1461,127008023134391),(1463,31738066224962816010682402),(1468,123616834470152191827386402),(1471,118761685827751),(1473,29319845686869884500394006),(1476,13577366650333038387277),(1477,13577366650333038239821),(1480,10551929453568162258958),(1482,10738720922),(1491,454634856505781752285016908601761049657410),(1496,1585386372356243488),(1497,1040432681274695830),(1498,927820692370874383),(1499,127008023060630),(1503,127008090284215),(1505,12987070831177098764368),(1506,15435980896),(1508,11806479192865622065184),(1509,1040455773166624934),(1512,11031603344631304355874),(1513,96718234826095207838384153),(1514,1044962121573064870),(1516,15503999119),(1517,57128054056024804384047118),(1519,100615985512590),(1520,127005942538399),(1524,15435751488),(1525,15436791872),(1526,15436791920),(1529,15436529728),(1530,126457663111246),(1531,15436529760),(1533,15436529776),(1534,10671562897),(1535,126458199785502),(1536,122408351372412926619615298),(1537,15436791990),(1538,7600896314770914394139),(1539,837756402579406875),(1540,12987070831177165439005),(1542,126454440845342),(1543,126456052301854),(1545,15436529788),(1546,12322934001327489499150),(1547,126457662333006),(1549,1053925882802675799),(1551,837768498281513018),(1552,986391134678106271),(1553,96218006151321),(1560,100617260753049),(1565,118209782366383),(1566,837765749569536142),(1568,119857237205085),(1570,111234162421339913628229664),(1571,12322906976431257542726),(1572,12322906976431257542670),(1580,96768768680081),(1582,128105386918038),(1584,279807093454708262015361998880),(1585,126454441336862),(1586,12765628834750780792858),(1587,990912328639144093),(1588,15827815375332908326944),(1589,981871586695684126),(1590,34156139369260889183739936),(1591,1058472916629209118),(1592,15436791932),(1595,472934040799199271),(1598,12987016787981637378080),(1601,309519165923789313519502458912),(1606,8707921672960638042284),(1607,101167352111263),(1610,34155991763780352463994912),(1614,124806650757288),(1620,990912328102273181),(1622,104576695564622343550132250),(1627,127558852731046),(1632,85769423691837),(1633,279803768724178326555694850080),(1634,1040432681274720431),(1636,1040418382992457758),(1639,8633760842366491402264),(1641,981897975645864011),(1642,264946977058585753522872246294),(1643,96218407903275),(1652,98967590600800),(1654,126456052187152),(1655,12322780866295170981919),(1657,11584825526706659303450),(1659,11806425149670160719904),(1662,100615380738087),(1664,197919140020263),(1666,23878056036510077672480790),(1668,2398328957001978265617),(1669,9664077871),(1676,129207784399023),(1677,126456320933946),(1678,1059696320886729280101571313679),(1679,123315045737123898500644930),(1682,113261912186958),(1684,11806618804453869215776),(1686,23878388113937700028153887),(1688,166029410197518),(1691,1053955570891857998),(1694,1053962166686457949),(1695,15435563063),(1697,981870487184056384),(1700,3579078221848289452046),(1701,1053944574902657067),(1703,7600896314764337471503),(1704,128658296430698),(1705,129204831371294),(1708,83570400698401),(1711,126456052252696),(1713,98967590600816),(1716,15435980864),(1718,927827291655610446),(1719,85769423954013),(1720,963853891463290969),(1721,128658296979562),(1724,128656685768782),(1725,702645112270495777),(1726,14020579451587936239676),(1731,1053944575707963435),(1732,15435980912),(1736,15436054643),(1738,111527207249060129654824974),(1749,101167351988383),(1750,100616052662417),(1752,968374535937319057),(1759,8043428996612623147089),(1762,463043377573595008880301309966),(1766,824246153520562329),(1767,85768417288256),(1770,11806749441829015871520),(1775,13577312604388730609711),(1776,777488611213829415970521333810),(1780,113810192195737),(1782,6862837375893064073265),(1784,1414215499172503602),(1785,460568704576237018929451892768),(1786,1058470171273437386),(1788,264946674421302480245042307086),(1789,1032512722968162813316231036954),(1791,12765561280206010277919),(1792,15348200029416728420384),(1793,126458468417626),(1794,37782879758955350617096239),(1798,113259361976353),(1801,282280554095039643588122443799),(1804,859185701154617269142688104474),(1805,859185698018648258062359674903),(1807,14056981969858187427872),(1816,97022716900882642953830431),(1819,10671570977),(1822,95662813470735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106423584c9105d 0x155435d85a11056 0x208403387bd0492 0x114039880b024e) (w 0x5cc38c814b122a 0x1f6406481410286 0x168c41141278366 0x209c03981270283)) (q (w 0x8d62d18072824f 0xb3c196c46b177d 0x6cc3ec832b0652 0x8d44118821105e) (w 0x1d840b385a11056 0x1cc413880b024e 0x49e0d987d9003e 0xb3e03985a11055))) (q (q (w 0x81e1cd82070941 0xeb65db83bb05d6 0x1a442aa824b105d 0xcac1948cef00a2) (w 0x202c093878302ba 0x116c0d987d9104e 0x5021edc1b30fb2 0x5061ed80730426)) (q (w 0x1b7429e8cd70ae5 0xfc434589850d9e 0xd644178821114e 0xcac19485a31046) (w 0x15840db8827065e 0x14c41bf86ad0a46 0x1ef40d987d900e6 0x1232109c2cf0282)))) (q (q (q (w 0x2f2c20c8bd50196 0x229c417432f836e 0x168c411832f1042 0x1cc19583290d22) (w 0x1ef40d987d9104e 0x134a194c2cf0282 0x1cc5d982c305c6 0x202c093878302ba)) (q (w 0x5043de81b7104e 0x20b40d987d9059e 0x1ce19488bf0426 0x1cc11a80cb1045) (w 0x672039c1b30fb2 0x5061b781278726 0x6ce02780f30275 0xefa109c07308ed))) (q (q (w 0x3e0ea800f0626 0x207a0eac31b077d 0xf3c29881e70242 0xd9401881848243) (w 0x1a040ad8a59011a 0x1cc1f88051130e 0xc4c18a81268063 0x96411b41278aae)) (q (w 0xe746fa8426830b 0xe6c0cc42359642 0x6ec1b984170776 0x230211bcbbf16d6) (w 0x1540a442cf820a 0x27ec4ad819c85c7 0x2a9a18dc1f91136 0x36c2194c3750b62))))) (q (q (q (q (w 0x291409c417382e6 0xcbe2d5812a8657 0x1ce21cec8d90c01 0x22fc544832713c2) (w 0x1f4a1edc7010d76 0x10e2213c16f0cfe 0x2992215cb5f06be 0x3fc0034439895a)) (q (w 0x1fac2f78cc1113a 0xbec42a85a30b56 0x178c09c445b900a 0x1a4454c446180e6) (w 0x11fe0398aee88ef 0x10ac009835f03b9 0x125e4db8a0e891b 0x1d3c54981551035))) (q (q (w 0x4e224dc8430f2a 0x3c40d80e502aa 0x147c24d806b155a 0x54c36b87290ee6) (w 0x1d3c2c987eb06be 0x2a9a007c8430f2a 0x21cc2dd84ad168e 0x18444c4835f0a3e)) (q (w 0x210c1c5889d001e 0x3040638013092e 0xd7c43280a9001a 0x3562007c48d112a) (w 0x11ac2568a510902 0x21cc432838b113a 0x10245af848d112a 0x54e1af800f08d2)))) (q (q (q (w 0x1d3c40d8d0b0875 0x18c03587950902 0xc241ee804500ca 0x11a420781531086) (w 0xd7c3f5800f16be 0x6ec05b400f8b26 0x36243f580b786be 0x10e444e41538b4a)) (q (w 0x1024199887310ca 0x119c23480e508d6 0x2fec10880cb0322 0x24ba0a9c153091a) (w 0x22743ca814f1982 0xa2c1db853e829f 0x33043d8814f0232 0x714308896d0c12))) (q (q (w 0x26343b9889d1492 0x1e5409d88af0cbe 0x197c4c6814f041a 0x4663ca813b115e) (w 0xc9419181c50df1 0x1f020a7c8bf0bca 0x462106c87312b2 0x35ec26a4309980e)) (q (w 0x24e457543b791fa 0x25641db43dd895a 0xad434f43b790e6 0x6cc10942b5900a) (w 0x1cc32144398272 0x12ce03985dc8937 0x19c2263c0731561 0x1cc33a44c980e6)))))) (q (q (q (q (q (w 0x13be03989748997 0x187a27bc0730ced 0x1cc2e844f980e6 0x13f603985d489f7) (w 0x1baa148c0730521 0x1cc5d344ff80e6 0x12fe03984be8a17 0x93a28cc0730bc5)) (q (w 0x1cc206424f80e6 0xc860398320881b 0x347a290c0731801 0x1cc26f453d80e6) (w 0x96039802489bf 0x1382026c0730099 0x1cc04f44e180e6 0x976039825c813f))) (q (q (w 0x3f229fc0731235 0x1cc20540fd80e6 0x14e03980528817 0x82a0ecc07303b1) (w 0x1cc14e420b80e6 0x87e039821e853b 0xa7a111c0730445 0x854059407380e6)) (q (w 0xb0c17a82f903fa 0x116c2c0832301ca 0x1fac13c80cd1036 0xb8442a8bed0b56) (w 0x1aec45f84ad0912 0x2ce44e87010d66 0x13a210ac489001d 0x263a0a9c21502a6)))) (q (q (q (w 0x10242ca8493096e 0x85625684290a9a 0x85414fc00f17f5 0x1ac44a5848902a6) (w 0x227438086b312da 0x28e40ca40b38166 0x45426a41538666 0x22bc2ff86b101ae)) (q (w 0x2b43268afb0c26 0xb0206bc15d0592 0x1d3a08ac2790196 0x40c3b980d708ae) (w 0x21cc40d815301ca 0x4543f5852f08d6 0x1e5206bc333142a 0x35e2f580d7059e))) (q (q (w 0x35c007821117f5 0x26fc3ca400f88ce 0x206c2788d5902ba 0x11ac059411590e6) (w 0x21cc06b8865001e 0x35c14f400f822a 0x4fa007c00f0196 0x4cc0a640b38542)) (q (w 0xa6170802881af 0xca01ac1570069 0x594088408b8116 0x35e06b86468223) (w 0x1f543f780390e25 0x4563f587e90fae 0x1fac3f087d30e25 0x2b6c2628c02827f))))) (q (q (q (q (w 0x54e2d38032829b 0x1e620abc3330941 0x19418041658802 0x1024056812c832b) (w 0x11a43a9879902ca 0xd7c0dc84810402 0x4b63f78c1316be 0xafc0ff85bf1191)) (q (w 0x18740964165836a 0x304c1af84690666 0x4b60ca884702ca 0x4b4006801303fd) (w 0xb5c61e819c801b 0x2d5413a82bf0022 0x304c0658c3b036a 0x15ca006c00d091a))) (q (q (w 0x47a096cd951286 0xb0c4cc8dc501ca 0x884028881f04f2 0x59640484551012) (w 0x5543a982d908a9 0x5940354155903e 0xf9c2cf887682cb 0x12c49e40818102)) (q (w 0x67c040872d0492 0x27d4224806b0012 0x7c14680c5108e 0x49c40f82791842) (w 0x27d471e82208013 0x243cc813b008a 0x197c33388af126a 0xbec10d80e50646)))) (q (q (q (w 0x207c0fb857d0b6e 0xb840b24009842e 0x2a40da84488103 0x16dc17d80e51632) (w 0xb5c4bb81f305e6 0x9e422a82c305a6 0x119a040c081103e 0x8442a680cd0b72)) (q (w 0x25dc00484490c06 0x5b416182d705a6 0x11540408799018a 0x1e6406281908013) (w 0x21da040c00902aa 0x20407f877702ce 0x207c00481550f32 0x20626586c88013))) (q (q (w 0x5560e282031691 0xb9a0b2c38f0f8d 0x1c02017c2e5005e 0xde42b441678a7e) (w 0x1fc40ae877e82db 0x716131858082bb 0x31b2100c3f10531 0x251448542038aa2)) (q (w 0x12045af4215895a 0x72a124c0c1042f 0xc9c63e828906da 0xa7e32f86b1064a) (w 0xc4214ac2951765 0x14fc039865b0312 0x13ba0c4c4ad0956 0xf5c1a583850cd6))))))) (q (q (q (q (q (q (w 0x135c358898507b2 0xc9c19182510312 0x6cc485813d01a2 0x11d423988bf0c32) (w 0xd2a0c4c3f11a92 0xf6419a84ef0cd6 0x11cc0c486910d76 0x15c20c4c3f108ea)) (q (w 0x1a443738c47013e 0x34445c8310813f 0x186419283270596 0x4e204fc09f117e) (w 0x14a407785730c1e 0x61c0c582130966 0x196c363834b013e 0x88c29f84f90cd6))) (q (q (w 0x11cc25684af0956 0x62402783f108ea 0x135c4a68b0e813f 0x26c04c8612830f) (w 0x63c06a89268133 0x22bc32f828b156e 0x26e09e861112da 0x1fc206ac25d0d75)) (q (w 0x17f20c5c81101ea 0x120446442cf89fa 0x119c1a8846885cb 0x1c940b7886e8623) (w 0xb940a3416f902e 0xa12172c14b018e 0xb96172814b15ba 0x24420aec15d0ff5)))) (q (q (q (w 0x740df433585ca 0xf2219ac2e5066a 0x75e11f824103ae 0x6fc2d482d90255) (w 0x3040718b5f0b32 0xb940a581bf066a 0x30617281bf0902 0x662071c3cb07c1)) (q (w 0x92c702423f9462 0xb9603d84628483 0x134a19ac05f00d5 0x2d9c16c829b0382) (w 0x169407441c18186 0xd2e05488e481d3 0x1aa1a8c6f1000d 0x288403541f383e6))) (q (q (w 0xe3e17f8324870b 0x1ac430685df0539 0x22bc12282470cbe 0x2bc0288b15124e) (w 0xc6c03543d98606 0x75418a83be8637 0x83e107806a83ab 0x20143d8888107b1)) (q (w 0xd42057c0af0d02 0x6f403543518266 0xf86291802087b3 0x1c4a200c8c510b5) (w 0x75c5d9445b8126 0x12de16c826488c7 0x1d6c3f485050fd5 0x11da278c7db0faa))))) (q (q (q (q (w 0x12445786190d62 0x166227ec3f30d4a 0x13f438945058b4e 0x116449f44fd8b56) (w 0xaf41f9845988a6 0x13f21f9c0b50e26 0x16ac3ed82bd08b2 0x8cc1d782308a9b)) (q (w 0x15762ac806a875f 0xa560db829508c5 0x118e3fd8cad1005 0x3aa2b4c0a90ab1) (w 0x254409183170586 0xc0c2b488b90c22 0x10ac01940eb81ea 0x34722b4c0a9016a))) (q (q (w 0x32c14a4571926a 0x15e620c80328aeb 0xa7e1f8829f0ae5 0xa7c5bc840b0c45) (w 0x197c13482ff05fa 0x185445784ab134e 0x140445c8b831506 0xbf61f880f50542)) (q (w 0x1bec03580450529 0xa84280838b0306 0xa5403542ff81ea 0xd9e1c683668b03) (w 0x160e02280a90529 0x135a24bc05f092d 0xa721f4c3e90972 0xb2c2ef85878a7e)))) (q (q (q (w 0x81c1dd458987d2 0x4443338326840f 0x4460248257023e 0x305214fc6dd053d) (w 0x97c12e83830d22 0x1ff40998d4f0496 0xa7a12fc3f10f3e 0x5b214fc65f071e)) (q (w 0x132c04d438f8822 0x114c23684cd0816 0xeee0d581388137 0x1ac028824b04b9) (w 0x10f4253821e88db 0x22043b98c07038e 0x14414c83f10f62 0x8b43d841c78266))) (q (q (w 0x10c14c44cb82fe 0x17e02f834e8087 0x17621aac4af06a9 0x12be07a84e110ba) (w 0x1aa213c257084d 0x45c18b44cd80fa 0x1984327894b12da 0xc8a08bc3030cbe)) (q (w 0x32c1d1426784ce 0xf2c4c581988b27 0xafc13a81d68b3f 0x16ce06581b51876) (w 0x16e612580510259 0xb422e6c5b300d5 0x65403542d184ea 0x10542598698832b)))))) (q (q (q (q (q (w 0x17460ef8158882b 0x14ba2eac5eb0b65 0x176e63e85d988d6 0xa0c12882550001) (w 0x197c18b8bc919ee 0xcac30888af12a2 0x3d418181231172 0x2f2404781548003)) (q (w 0x197c18b82e915d6 0xc0c30888af12a2 0x15c035408f81ea 0x1776072859282ab) (w 0x66210fc21f0275 0x6722f1c19b1412 0xaec15f82750352 0x22458e8a3e8bdf))) (q (q (w 0x34c412e45f1895a 0xc0c45145f792ce 0x1004390887710e6 0x2b422fcc7fb1072) (w 0xadc17345fb8b4a 0x104c1368098856f 0x1cc27d843916f2 0x27c255822309ee)) (q (w 0x624239804f030e 0x7d40ce409988ea 0x3ac71e81ac813f 0xfc444e88050606) (w 0xc0c08b8268830f 0x210c3fa88470d7a 0x61e2688187022f 0xc0c0758e3104d1)))) (q (q (q (w 0x20e442d887710e6 0x14fc39c41898ff6 0x2e2c1218b79096e 0x6b63cf87fd0ae6) (w 0x2dbc0fac255064d 0x14040d6836d0396 0x6b6134830d0f3e 0x99411c82d3013d)) (q (w 0x15cc59682431006 0x27e0db85230a5a 0xd0c2ba804502b5 0x11b40d6809f1322) (w 0x22fc4d3896d0516 0x135c35d86b50d66 0x1fe44048805095a 0x38f20adc7fd0f3e))) (q (q (w 0x22740d6c21501d6 0x160c52c41cb90ca 0x7043a944139506 0x1ed4209846b0132) (w 0x113428080eb1112 0x1ed414f409981ea 0x92c39a8b13115e 0x266280809900d6)) (q (w 0x14fc12782d50ab1 0x21743d481c10e86 0xd9429e41c188d6 0x92c07e822b15e2) (w 0x135c1f481c100d6 0x22bc4c28935119e 0xc0c134865f0cce 0x2643d4885d10d2))))) (q (q (q (q (w 0x20da04cc15b0396 0x2644184117822e 0x2660c48187022e 0x1ac4232894b16a5) (w 0xcc26b80a9000a 0x1bc425680890b4a 0xb14257411781ea 0x4c408b843e82b7)) (q (w 0x2641d985fb05e2 0x45e3e587f48133 0x3ac03586c503a5 0x1982098c133113a) (w 0xc0c134818781be 0x45c09883f1108e 0x148c35641c189a2 0x117c1bc8c9500d6))) (q (q (w 0xc340f8880316f2 0x9a40d985e90516 0x259c30c89af12da 0x1ac435984e3117e) (w 0x135c33786310d76 0x12b400386210c46 0x1e7c40487f5100a 0xa8428081330ffa)) (q (w 0x222423a82228397 0x2245418b830ea6 0x7c607a80a90186 0x10ac17f81ad1131) (w 0xa8428085ad03e2 0x1d9458941ad889a 0x104c71e40eb81d6 0xbf4019845308b2)))) (q (q (q (w 0x211c44487b5035a 0x72c09880f501d6 0xdb4596802c81d7 0xb633984f906c6) (w 0x114c27784e10271 0x12d4016862108de 0x24d446784d707d2 0x199c4578985134e)) (q (w 0xc0c134865f0cca 0x217441b886910ca 0x70407587f90f52 0x26428082a10312) (w 0xa9c45a8a60805b 0x6ac48688b907a2 0x3ae07a83f1113a 0x15a41538e1f1af9))) (q (q (w 0xc0c07a81ab1172 0x45c07586bd108e 0x7d2075cad109a2 0x19e441e4131858e) (w 0x146427d86c9031e 0x2e0a0c4c0ef0516 0x4c40c484630ad2 0x252c4d3896d0366)) (q (w 0x1ad435988bf0c32 0x12b426b86bb0d62 0x20243fa88050faa 0x62628087fd0f3e) (w 0xc1c019842b0fd1 0x2a418186f1095a 0x5e43f787db0fd6 0x2220bcc0f50266)))))))) (q (q (q (q (q (q (q (w 0x1aa0d5c3dd054e 0x24cc0d583ff001a 0x6ac44e88470356 0x5e6075818902f2) (w 0x62626b892909b5 0x13da0adc15b15d5 0x19944d38c45049e 0x22fc0ad41ab82b6)) (q (w 0x12d41dd81ab0d76 0x95412881890972 0x123443185510dde 0xc0c432885d0f52) (w 0x85c2da415b8ff2 0x255c3ef815b0152 0x264075817910d2 0x6bc3f04099805a))) (q (q (w 0x1fec42d840110ee 0x1aca016c02d0132 0xd2a04cc4d701be 0xfc42028089126a) (w 0xc0c2568d8901d7 0x164431780f51b22 0x56e01684e5005a 0x261435d861911ed)) (q (w 0x1142d941798d62 0x201420281790313 0x2a42b185ee8357 0x6241eb813d0706) (w 0x26140d582ab0b7e 0x101435d86b10c32 0x6ae4028809095a 0x353c0d6c24b0259)))) (q (q (q (w 0x6be40287f50266 0x6bc03581ab0a85 0x4cc40087f5022e 0x6260c481d28357) (w 0x2620d7c3f1113a 0x6bc0068303095a 0x2640c488468133 0x92c096829e8133)) (q (w 0x18f4698889d07e2 0x14430a88af03a6 0x61c5e441898e6a 0x210c12588470606) (w 0x26604c806b0312 0x61e01986f118e1 0x56c01681ab0132 0x135c28185ec8133))) (q (q (w 0x200c40484ad0406 0x20043fa8805022e 0x152c70d8cd48313 0x3ac07a8133112a) (w 0x3d40068303095a 0x60c44640eb8312 0x1a341d78a630a1e 0x1cd402886150c7a)) (q (w 0x62415080eb00d6 0xc5c1418e1281d7 0x18642f28aeb1172 0x1c1c12a8251117e) (w 0xc0c69b8a07006e 0x210c41d88470d7a 0x62415080eb1082 0xb404c8189030e))))) (q (q (q (q (w 0x2c9c0ce403782b6 0x445aa40998d42 0x22c06581b50b66 0x16e403587f90266) (w 0x2184268883710ca 0xde016815b006e 0x2c9c67482d30bdd 0x242c03580450d42)) (q (w 0x4054808f0bea 0x21cc2d088770bf2 0x1fec15081330a62 0x20e4435802d10de) (w 0x1e9a000c03710b6 0x254438e831704aa 0x1fc30882c303c6 0xa8445c81230656))) (q (q (w 0x24420a407f8606 0x23940d986a90c0e 0x12c403f80a9011e 0xa8443b8303060e) (w 0x20e4226886b0f56 0x21cc0a98cd310b6 0x10040008871178a 0xb401b87fb10de)) (q (w 0x40168ada8003 0x12b406f8e00806f 0x2fd45fd8c130606 0xb401b8e031a36) (w 0xb40008bf70002 0xb60dd8cb68003 0x97435d832d119d 0x1ff403e806b0496)))) (q (q (q (w 0x133201bc8050f3e 0x45c09980371a9e 0x27c1a183c2806f 0x1b9a03fc6ad0ac2) (w 0x27e125890104ba 0x307a01bc0371061 0x97c2c5806b037a 0x3ae3fa83790a82)) (q (w 0x25a42de80151321 0x1fc100838d198a 0x1fc02281fe80ff 0x3ac40487f5036e) (w 0x27a03fc805022e 0x202403f806b1a9e 0x45c01b80eb1006 0x4cc3fe879f100a))) (q (q (w 0x87c3b940378002 0xc2204fcc0700ff 0x462075c4a705d6 0xada08ccc071ade) (w 0x4ec30889510b82 0x81c06580e5177e 0x14c409980eb0232 0x3ae44e83030a56)) (q (w 0x114028857500d5 0x128a075c51301d6 0x3ac5ad4119963e 0x1014013847a81d7) (w 0x1b9a091c4a705d6 0x2bc42b988890bee 0x13340adc0510496 0x3ae29180eb07e2)))))) (q (q (q (q (q (w 0xb20c1c0450531 0x3ae000803701d6 0x4cc25382eb013d 0x1fa04fc8810f62) (w 0x1ec40998c071ade 0xdfc5ad407f9102 0x3782075c83101d6 0x129c17585cb0af6)) (q (w 0x3941038c04830f 0x14f41fc80208313 0xb3c03985cb00d6 0x15ec13682950966) (w 0xb9c022802b0152 0x62409d82e90272 0x148c2958b89030e 0x1e9441d82a10266))) (q (q (w 0x197c32788af089a 0x19944d3866112da 0xb4423830304d2 0x165c0ec40219086) (w 0x17245968711096a 0x25b44d385231afa 0x1ac33086650d5a 0xc0c26f855104d2)) (q (w 0x841bf8841108e 0x20c43d288431076 0x8601b800101d6 0xcdc19c847d06a5) (w 0x77400a8c5c8057 0x60a00ac1bb0ba6 0x9644c9838d1346 0x9d40ce83c9037a)))) (q (q (q (w 0x14b42de8265198a 0x264400881fe80e7 0x1ce00a81b700e6 0x21a04fc123013d) (w 0x2bc3a78177003a 0x11dc1f383ed0136 0x91401f814f0d76 0x275c3948243048e)) (q (w 0x352c03f83031662 0x1443d88881113a 0x2aaa00ec3a700d6 0x92c0ad84f30bee) (w 0x66400e807f87e2 0x1ac028809f0b36 0x5401982a100e6 0x401b80210886))) (q (q (w 0x14ac1ab8990803b 0xfa404d84d480e7 0x9140a786bb08ee 0x352c18189d7048e) (w 0x1443d88881113a 0xfc422c88d2810f 0x1be2043c051010e 0x59419184c712a6)) (q (w 0x53c26786d50cbe 0x1b04123824509c6 0x14f4181852113ae 0x220444a889d1a96) (w 0x21c25380510f62 0x1cc035805100fe 0xa8400a801d06c2 0x8422180330a02))))) (q (q (q (q (w 0xe4200ec001006e 0x1a0c14384e3005e 0x148426484ff0d82 0x172462284b9096a) (w 0x25b44d389351afa 0x1994333864f135e 0x34dc134865f0cc2 0x20ec42188470606)) (q (w 0x8400a801d1082 0x42448501006e 0x3c41d58394803b 0x243c60a8687080a) (w 0x261407e86bb0276 0xa7c2fb88af119a 0x1f403580510496 0x16846c488790f5a))) (q (q (w 0x400e862f0912 0x742c8801d0b1e 0xbe2ec8a828043 0xbc05484ed1425) (w 0x164c072809909d2 0x80402280490e2a 0x169c0198333089e 0xbe4008805022e)) (q (w 0xde00080210ba9 0x9d42f780130571 0x1ce04c86a105a6 0x98c2ca80e50d7d) (w 0x1fe16e83710942 0x93c23f840b02d5 0x13e02780ed026e 0x18445bc895119e5)))) (q (q (q (w 0x2a0c09c8b190816 0x114c63488e4810f 0x102402780870152 0x129c25a84b900fe) (w 0x22342a88c830dde 0x31c4181807309d2 0x25cc02280490e4a 0x169c1f888790f5a)) (q (w 0xbc01b803317da 0xbe0008021003a 0x54c19982011009 0x129201bc0511002) (w 0xe0c67740498686 0x11a426183430b3a 0x1a340e380cb070e 0x164c072813b0c2a))) (q (q (w 0xdc028833304d6 0x25cc1f88bec806f 0x1ac01b803300a2 0x4010801d005e) (w 0xb9c1318328805f 0x1ac67b865f0c9e 0x211c18185dd0baa 0x54c3fa83331086)) (q (w 0x74010802f107e 0xeb4438401d8002 0x243c05480e50ed2 0x92c57f813b087a) (w 0x233403e806b0d72 0xc0c134865f115e 0x4099887310ee 0x20c400e88390ff6))))))) (q (q (q (q (q (q (w 0x182a010c01d178a 0xfac27f84bf050e 0x1aa017c43507de 0x283412181a11202) (w 0x172434e8721005e 0x193c4b689a7140e 0x9a432f86610cca 0x21cc43b81c90606)) (q (w 0x1fec244801510e2 0x33da017c83910d6 0x1ac35c85930b5e 0x4cc43b83030baa) (w 0x21bc0a988730ff6 0x400e8021005e 0x86212814c803b 0xbe12b81db053d))) (q (q (w 0xde0cc852b03d9 0x152435d80e701ed 0x5ec1e384050eb6 0xcaa039c7db094e) (w 0x2a4009805713e2 0x1cc25180e516be 0x2a9c20b80370736 0xbc38987ef0606)) (q (w 0x1e7400287eb15a2 0xdfc28087d50fb6 0x24f41b68c768027 0x1440ad824b0062) (w 0x2a2a017c303089a 0x2b44017806b0026 0x1f543ce87ef0fd6 0x7428080010fb6)))) (q (q (q (w 0x401088310b4a 0x3945414013803a 0xaac39c8a39015a 0x45c297846b0902) (w 0x1932010c0d90666 0x1d3c017ca3901ca 0xc0c29784810556 0x2a0a01bc333113a)) (q (w 0x1aec07288bf0caa 0x11ac1558c7d1472 0xffc035800d0a5e 0x36199803707e2) (w 0xa8c51c85e51be1 0x172413383530e0e 0x14440898595083a 0xc0c1998585094a))) (q (q (w 0xaac017873e806f 0xc0c69b80370902 0xde4010800d108e 0x419980d9098a) (w 0x13f2006c013003a 0x2c2010c7db07e6 0x3941dc8087010a 0x4cc250849f0742)) (q (w 0xbe121879d0fc6 0x148c45f8dd50b85 0x114c63e86d10d76 0x10241f1804f010e) (w 0x129c25a84b9005e 0x13c42a88c830dde 0x1e743f183790ea2 0x1fac3f783030042))))) (q (q (q (q (w 0x2b4401989730faa 0x22b46f940218fb6 0x1fac0dc85d30a46 0x114c54086d0805f) (w 0x1fc204804f010e 0x1bbc25384b50972 0xbc3a885511906 0x1fbc181879d0fc6)) (q (w 0x1ac02287d50fd6 0x2b440198973157e 0x53a017c1330fb6 0x1bbc35d82510ba2) (w 0x1d44235855118fa 0x11401783790042 0x2b443f1803312e6 0x1f6c3f587ef0606))) (q (q (w 0x3401985ab0faa 0x36009801d0002 0x1342010c0d91805 0x1c2017c4d90e02) (w 0x136407a86bb0b6a 0xb942f1404f94b2 0x15e0cc834d0336 0x2012038c0d31125)) (q (w 0x1fe438a880901a6 0xe5c1e0859c80e7 0x168c2bc407d8f72 0x24a043c005010b) (w 0x31a43694099849a 0x93402587dc8137 0x1140a2409f8676 0x34e0d4806a815f)))) (q (q (q (w 0x1aa075c1f900d5 0x6e4035406580ca 0x3c6489806a81db 0x1aa07ac23900d5) (w 0x16c03540f7836e 0x19e033806a80b7 0x1aa089c25b00d5 0x89c176411793fa)) (q (w 0x51645e806a8247 0x2c5a0a7c8bb00d5 0x308c035415b844e 0x5ae59a806a82cb) (w 0x1aa0bdcc3100d5 0x323c035418391de 0x6262b6806a830f 0x1aa0cdc2271919))) (q (q (w 0xefc03541a18a6a 0x6ae4a7806a8353 0x1aa0d7c1ed00d5 0x29fc03541b58e36) (w 0x6e6104806a836f 0x1aa0dec80700d5 0x316403541c185de 0x72e68c806a838f)) (q (w 0x1aa0ecc90300d5 0x18403541c38386 0x7560ea806a80c3 0x1aa0c2c18500d5) (w 0x75c03541db8842 0x77624b806a83af 0x1aa0f1c5d500d5 0x304019405f80be)))))) (q (q (q (q (q (w 0x11ac238857880d7 0x7c65508c6483db 0x135a0fac3b100ad 0x16ac03541f98416) (w 0x7be1ad81ee83ff 0x74e0e980450be1 0x592103c2730e2d 0x2a342c6416582e2)) (q (w 0x7460e8819c8413 0x1fc43fd80130efd 0x1e2a0aec15d0417 0x153c06d4217873a) (w 0xfec19a8716843f 0x206c40880890be2 0x70a044c813103e 0x343fd41c386f2))) (q (q (w 0x123442942238fe2 0x66a113c0b30b4a 0x107c0cb833d0ace 0x70c0b6856b04f6) (w 0x146a0b6c379046a 0x56c1cd81990a56 0x132a0adc379071e 0xc3406d419b8302)) (q (w 0x37b421d40db8aa2 0xa3c39c8045066a 0x10641ac848108f2 0xcc40287f10446) (w 0x8e61508d1b0b56 0x9361ac80dd0835 0x4040ab406780ce 0x12f43fc875d049f)))) (q (q (q (w 0x4d66418135094e 0xb2437388bf0a6d 0x1c5439c82570d3a 0x4d4013827302ca) (w 0x8e43bf80670fea 0x15443f885a50ff6 0x89c40188051012 0xa8468d85ab0066)) (q (w 0x12041ed87f880cf 0x106c20c807d08d6 0x2cc11185ab0066 0x1fec12585a50542) (w 0x1fc440280671012 0xcf413783e4826b 0x1fe20b2c41b0832 0x9c25384ad049e))) (q (q (w 0x5943fa85e118c2 0x1dfc2d58d1b0066 0x1fec4048551026a 0x89c40185a50542) (w 0x19e03388050fe2 0x12c1fa853307ad 0x19a09ac84d0d3a 0x120420c406783fe)) (q (w 0x8e60b288528447 0x222120c24110ed 0x88c03e873b015a 0x7ec39d40898836) (w 0x55c235848101ca 0x7c20fdc0030a5e 0x7ec408818b095a 0x22440685d702c2))))) (q (q (q (q (w 0x2cc0a889310f02 0x206403385a50542 0x226409881f044e 0x130424184110895) (w 0x30449841f1883a 0x2261508089049f 0x204438088d10479 0x88c03e846b0e76)) (q (w 0x2042128c41b0832 0xdec0b081fb042a 0x24c409982510bae 0x207c40980890166) (w 0xa842d28067044e 0x23e410381608267 0x1e040b2880d0bae 0xa8405989310266))) (q (q (w 0x89c40c881b00ce 0x93c0448813103e 0x3ec39640898542 0x77416480ad008a) (w 0xd643a9807d01ba 0x1e6400682230836 0xe0c32840fb844e 0xfec6df895d0e3e)) (q (w 0x11ac022804f07ce 0x106403e80dd03ba 0x34111841b06b2 0x2cc04485a5044e) (w 0x19c15085ab0066 0x1f40ee8216809f 0x1694113841b06b2 0x5442d580330166)))) (q (q (q (w 0x26c526413380ce 0x137401b838308d6 0x129c4d084c50b3a 0xc1409987851906) (w 0x3ec181804f1992 0x2cc04485a5044e 0x16ac019806702a2 0x1f415a404f8542)) (q (w 0x88c20d874f0137 0x13c44e8795001a 0x2cc0a885ab0066 0x13e04480670b4a) (w 0x1d1403e84010d99 0x19c2d282230836 0x39436640fb90ee 0x120415587451472))) (q (q (w 0x42628333006e 0x54404a878b01f6 0x72443b897f0066 0x19c2d282a1009e) (w 0x10ea01bc089044e 0x1d4c3cc80dd008a 0x88c0b2841b06b2 0x8b40408d00809f)) (q (w 0x154c466836d085e 0x2af414f8c7d080a 0x1b9c02788470e22 0x22246c387970d76) (w 0x89c03388990f6a 0x22412580b30a02 0x2062d58033006e 0x1e4c03e823d10c5))))))))) (q (q (q (q (q (q (q (q (w 0x88c0b2841b0e9a 0x34f4024850a812b 0x41c589836d096a 0xfc463e840507d2) (w 0x3442087111992 0x26144d38935012a 0x1994333887d115e 0x2045e48e050cbe)) (q (w 0x169412585ab0066 0x89c01b808900ce 0x26c3ca40498166 0x88c0b2841b0e9e) (w 0x20644e80890b4a 0x1dcc21b80e910c9 0x210c006879504e6 0x28142d580330102))) (q (q (w 0x227444a8d4b1c0a 0x22403380b30092 0x21c2024c227006e 0xdc02488730482) (w 0xde0448067044e 0xda024c1f1069d 0x19e00d803783fe 0x1cda040c01f15b5)) (q (w 0x4fc068814503ea 0x19843598aeb0e02 0x74c25680df0152 0x20460180d90fbe) (w 0x1fbc181877d0fc2 0x22601b87d70faa 0x14c18b80971bfd 0x1bf40f585e51296)))) (q (q (q (w 0x281c1b4890b0e0e 0x17c425680e1011e 0x5342a887df1166 0xf3c04484e90fd2) (w 0x1fac3f1879d0102 0x1fbc181877d0fc2 0x14e01b87d70faa 0x300c58980d90fbd)) (q (w 0xcd4389825707f6 0x1fac3f087ef00a6 0x20401b87d70faa 0x218c40e871e80a7) (w 0x19c00f80528103 0xdc0434053803e 0x194a044c01f00a6 0x127c25d838315ea))) (q (q (w 0x98c012875b05d6 0x1044242837509ba 0x1f8c3ce8339083a 0x1c4c1fd8114804b) (w 0x17a047c0370fd6 0xcc1a887df004a 0xc0c0478335049a 0x1fac3ea87d70fde)) (q (w 0x2240e187e90fc2 0xdc220803700a6 0x168c0354025803e 0x9400f812a80a7) (w 0x3042c74025806e 0x36406f87de80bf 0xc0c5e48c030cc2 0x4ac3ea8adb0fde))))) (q (q (q (q (w 0x1f5c3f5824b0efa 0x5b2044c025006e 0xdc04480870552 0x137c01b87ee810f) (w 0x1f543eb80870fd2 0xdc3f5812b0fc6 0x7c01b87e1004a 0x142428689bc804b)) (q (w 0x1352043c24b045a 0x24d44b680898522 0x1b9436f83f907ee 0x124a04ac56f04fe) (w 0x22bc4a584610122 0x222026c519009a 0x22635886fd039a 0x1aa048c28901b5))) (q (q (w 0x31c18040978a0a 0x19c012406380c6 0x4c3f04025803e 0x9401b87d70efa) (w 0x4c10e8d688027 0x74266895e80cf 0x19c00980250137 0x4006802080cf)) (q (w 0xdc3eb877d0fc2 0x78c0194001804a 0x410e88170b4e 0x1142e6400d80ce) (w 0x340458811042a 0x1e04409881f0bae 0x401287f1043a 0x78c5ff400d80ce)))) (q (q (q (w 0xb0c218402198de 0x1e2458983dd0486 0x1e2c3cc83f10042 0x743bf87850f2a) (w 0x340338001004a 0x39c11b875e801b 0x2efc2358a5901ca 0x20442d0891f102e)) (q (w 0x175c1bd881f042a 0x57400987811026 0xb2010c025001a 0x2bc43c8802d8a46) (w 0x92c3cc85a112be 0x1e143ca878b07e2 0x5740098021003a 0x802010c025001a))) (q (q (w 0x85440880678666 0xdec4b98033103e 0x1e0440688130bae 0x9400687f11036) (w 0x24d42ed408b8042 0x2f2458986670f12 0xfc4125879917fe 0x1e143ca878b18de)) (q (w 0x4045801d0efe 0x36012800d0042 0x2042010c0231ad1 0x94406818b139a) (w 0xcb401886d08117 0x205c40f80318aa2 0xdec4b985a1123e 0x204c40c85d70042)))))) (q (q (q (q (q (w 0x1e8440d8781101a 0x86012800d0026 0x26e00980250136 0x26c059c4df0f31) (w 0x1e343ca878b0f26 0x4c1058021003a 0xafa009c025001a 0xccc065810d09da)) (q (w 0x80c28386848043 0xcc0108811095a 0x205c274881f0b4e 0x204c40c85d70046) (w 0x743f8881b101a 0x4c0008025001a 0x32c2ae84e88043 0xccc0ab807f01ca))) (q (q (w 0x1aac5ff40238606 0x268412181550046 0x320c377870f094e 0x1e6418283030072) (w 0x1e543c5879307e2 0x843bf87810f0a 0x4c0008025001a 0x22c03380328043)) (q (w 0x20642eb837b12e6 0x7440d880d1026 0x4c0008025001a 0x2cc3c940018042) (w 0x1e343c087950f16 0x3401080010efe 0x23c13984f08003 0x401280370fde)))) (q (q (q (w 0xdc00d8000801b 0x7641884cd0027 0x58447c87090e2d 0x425488168043) (w 0x15c2011c5a10026 0x4041188c7d132e 0xc4407288cd08d6 0x245414f819f08ce)) (q (w 0x20043d684d3002e 0x32401284eb0b22 0x2b3200bc24b0b42 0x10b43fa40398aaa) (w 0x24d423284050812 0x197c333846b1296 0x26ac0138cf71292 0x5a033c24b004a))) (q (q (w 0x4c00e80230952 0x155200bc8310002 0x32402280551a16 0x12a400b8d88803b) (w 0x21ba00bc0130002 0xdc3f085a10952 0x173200bc0170002 0x2cec2e640238c96)) (q (w 0x192c2c0407f8666 0x192c16981d68117 0x4c047c187021a 0x162c0ce40138002) (w 0x26e1bc81a107b2 0x1f7a045c0c50115 0x2b4406c824b1636 0x9401b87d70faa))))) (q (q (q (q (w 0xb043658c7c8167 0x285423580e50052 0xccc2c283a3103e 0x20343f880c90912) (w 0x7143574029804a 0x1c243af80a3004e 0x259c2f2809f0e2e 0x12b420286bb0d66)) (q (w 0x205c0148811103e 0x9400087f1101a 0xa600b80130166 0x2b6401384a71291) (w 0x8fc235810109d2 0x16141d18a1309da 0x28e13580c90666 0x1fd441b8b13108d))) (q (q (w 0x1c443040cb804a 0x12c2aa812d0d76 0x5cc4d185e70196 0xa412580a300ce) (w 0x5c00080b30192 0x2fac014c0250026 0x2ce0128c1680e3 0x2f0c23784510a15)) (q (w 0x199c2ad893518fa 0xc0c5e489850bc2 0x21e426f8b13053e 0x169c63888010f5a) (w 0x1c412580b307e2 0xa600980290066 0x1c246858bb51bf1 0x206422188110242)))) (q (q (q (w 0x1f5c2eb80c90856 0x9401b87f1101a 0xa4246800c80e3 0x137c423400d802e) (w 0x1fd441d80b39082 0x2c4c04040cb804a 0x1aec373862500e6 0x179c02585550d22)) (q (w 0x32c1f8806702e6 0x3406484430856 0x4c00080710496 0x3600b8029004a) (w 0x5440c8021103d 0xa400980170002 0xdc3eb880d0fe2 0x1f7a010c0250bae))) (q (q (w 0x137c58987e902b6 0x1f543f18ad10fde 0xa400b8025006e 0x19e00980210496) (w 0x1fd441d80150165 0x8400b8029004a 0x1ce2038c0670026 0x215c3fc81011b9a)) (q (w 0x178449a84ad004e 0x24042a886e518c2 0xfc440480151006 0x259c0cd829e80e7) (w 0x2061258691130a 0xd0c22883e108b9 0x162c10c838307aa 0x2ce1f883790a82))))))) (q (q (q (q (q (q (w 0x230c2f08ccf0ea5 0x1140a48101004e 0x92c23884510072 0x1cc04080b307e2) (w 0x19c03885010002 0xa400680330042 0x8b2013c0170026 0x259c0cf8bc91b0e)) (q (w 0xb0c35d82bf117e 0x9c065c0b918fa 0x1cc04080b30496 0x19c03885010002) (w 0xa400680330042 0x137a013c0170026 0x11c46b88c1b0e8e 0x19c062800081b7))) (q (q (w 0x51c0ba85e681bb 0x36c01c80450096 0x2cc1f8824b08a2 0x140400080730102) (w 0xcc010806700e2 0x4c0128029001a 0x32c06e8027002e 0x1cc04080b301ba)) (q (w 0x84125806700e2 0xa4280800d0066 0x3600b80010026 0x5c04d802317d9) (w 0x401b800d0fd6 0xf7416181868043 0x39470c87ec804f 0x16c0b989150ee6)))) (q (q (q (w 0x227418180271346 0x32403f88650716 0x201440d8bed1086 0x5c01b87eb0002) (w 0x340108895004a 0x343f580010116 0xc7c6fc4021806e 0x1dcc0b989a31a16)) (q (w 0x22546a5838b06aa 0x324221842b10ca 0x201440d80370fd6 0x2b62013c0251086) (w 0x90c502800b146a 0x28c2348b3b047e 0x324010881b0666 0xdc00687eb0002))) (q (q (w 0x2c4a005c01704d6 0x206c01289a31a16 0xa6010800d100a 0x5cc02a810b1229) (w 0x444e88650052 0xa600680370fd6 0x2c50984e909d9 0x5c06480290666)) (q (w 0x401b800d0fd6 0x2aaa005c00d17da 0x268c685831f0aaa 0xdc3f588431036) (w 0x2c0138033004a 0x400b800d0042 0x39438189dc804f 0x2f8417187090586))))) (q (q (q (q (w 0x206c00b80151a96 0xdc00687eb100a 0x9c00580210002 0xdc00687eb018a) (w 0x54c437400b8002 0x1f8400080230016 0x3600b80370016 0xb0450a83330215)) (q (w 0x245407282e704c6 0x27c390817300aa 0x2f2432f88cd0c9e 0x20e43fd88770606) (w 0xdc3f08001004a 0x34125886f002e 0x324005881310e6 0x443785a70066))) (q (q (w 0x3601b800b0fc2 0x2382010c30310ed 0x79c010832119fa 0x1f843d5801510e2) (w 0xdc3fd80170a02 0x21cc009824b001a 0x1f84062800b1026 0x601b80010016)) (q (w 0x36b2005cb430f11 0x25c000400d8296 0x4c46181be8027 0x4e01b80010256) (w 0x3414282d91b55 0x4c01b812b0296 0xfa42c340018002 0x52c6d68284801b)))) (q (q (q (w 0x5e17080008027 0x8600084250395 0x401081891805 0x70410d81408043) (w 0x72c21285570b6e 0x8600080eb0042 0x2011c2770001 0x7dc00040258626)) (q (w 0xa60758000804f 0x201bc1030001 0x3fc0004039820a 0x15617980008097) (w 0x202dc2f70001 0xbe4000406785ea 0x1ce00b827080e3 0x203fc2790001))) (q (q (w 0xc54000408183e6 0x26e21480008117 0x204fc4490001 0x53c00040a388aa) (w 0x1de03b80008167 0x1032065c4e70001 0x60c00040db802e 0x37e4ed800081bb)) (q (w 0x2070cc670001 0x10cc00040e78682 0x3ae2ab800081d3 0x173a07dc55f0001) (w 0xd1400040ff802e 0x40e2be80008203 0x2082c11d0001 0x26fc00041078352)))))) (q (q (q (q (q (w 0x45665480008217 0x208ec5b70001 0x6dc00041218b8e 0x4fe1e280008267) (w 0x20a2c5c50001 0x5c00341478372 0x5361108000800f 0x20a7c3930001)) (q (w 0x2474000415183fa 0x56e0c8800082a7 0x20aec28d0001 0x72c00041618422) (w 0x5b64e9800082cb 0x2066c0cd0001 0x256c0004173839e 0x5e00b803a82eb))) (q (q (w 0x201dc0610001 0x83c000406186de 0x5060a080008307 0x20c4c1d50001) (w 0xc6c0004127824e 0x2600480008317 0x452000c00f0001 0x672007c383094e)) (q (w 0x71a06fc0df022e 0x16c429741138226 0x2b6c01084e90a8e 0x30460141179806) (w 0xb5c06981508323 0x66e040814081a7 0xe242c741a1822e 0x44439241a9822e)))) (q (q (q (w 0x6d408681850586 0x164440b87910ede 0x6a40a980e70b42 0x7c069813f028e) (w 0x39e5e281170342 0x86c086815d0475 0x39c075858b0632 0x13a406981a1027e)) (q (w 0x8604b81170042 0x300a04bc20501b5 0x2a9a06dc173032a 0x12540ca807b03b6) (w 0x2b6c06d84e91806 0x394022818a81b7 0x4ca073c139027a 0x2a4072813706ce))) (q (q (w 0x102450a80dc821b 0x43409d8493008a 0x1ac430c894b01ce 0xfc425684d70d76) (w 0x300c5fa8c131c06 0x36c56d816517f6 0x3bc04b40dd8042 0x26bc0d98a610a76)) (q (w 0x1aec35886191296 0xe2c25684d71906 0x304c70183f10aa2 0x3745fd8bf51ae6) (w 0x64401080db181e 0xe24066409797ee 0x37600f809681b7 0x17a44a5857f091d))))) (q (q (q (q (w 0x320c202831d0d62 0x224c40b838b095a 0x16842c88d5110c2 0x59406e8021028e) (w 0x17c5e28097084a 0x376022815880bf 0x1e24408813b064a 0x1acc45f86190be6)) (q (w 0xbec4d584050d76 0x49c004805901ca 0x534014813301d6 0x3802073c14700fe) (w 0x39417d89ab1bf6 0x66c08e80eb024e 0x39c274809b0812 0x51c0a683cf0042))) (q (q (w 0x2cfa04dc09700be 0x1984308832501ba 0x16407282fb0be6 0x4cc07581270012) (w 0x3760a3807f0052 0x204c06e84e901b5 0x8404d878b10b6 0x8604b805f00fe)) (q (w 0x1fc010817b037d 0x300a010c09700be 0x67202fc0210076 0x163a045c0250116) (w 0x86c0b540978076 0xb4c04b80eb033a 0x17c06981870336 0x5d406f40218042)))) (q (q (q (w 0x4ec37f82bc80bf 0x26e0928830812f 0x1fbc3ed8c830fc1 0x82069c7eb0fd2) (w 0xa6014837f0136 0x1e4c3c480930e1d 0x1e543cc86b70f16 0x17410d81208127)) (q (w 0x554008838504c2 0xa4076897901ea 0x1c4ab40298042 0x15343f040079266) (w 0x25944d1809b8b56 0xd74089835f0066 0x84040819d070a 0xe1410d8c9c8103))) (q (q (w 0x3b40088bd901ea 0x84040805b00be 0x2040de802080b7 0x24c2a6862880bf) (w 0x197c4d440939346 0x36e30a88af134e 0xdc06d809712c9 0x16ec46480330126)) (q (w 0x55407889a30a46 0x5ac4bc82430022 0x394040805f01da 0x84014818300b6) (w 0x17e197806a80b7 0x1c019405b80b6 0x6403c805c800f 0x1940ec89b100f6)))))))) (q (q (q (q (q (q (w 0x1cfa00cc0ed06ba 0x325441b884710ea 0x1e12032c9ab01ae 0x194664878914aa) (w 0x1d429189ab01a6 0x60c00081af0492 0x19602c810705f6 0x1fac3f08ad100d1)) (q (w 0x16ac3a889331262 0xbec0c180650066 0x26c0194065820e 0x1adc07885bb1192) (w 0x2cc33d89a30022 0x77c00c80650486 0x840c981750312 0x40420480cb09ba))) (q (q (w 0x1b0a032c02900b6 0x18644d781390016 0xf9c2b986e70dba 0x2d7c01f83cd0152) (w 0x148c29585bb0332 0x40d7840f0106 0x8433d8243074a 0x16ec02e81aa8017)) (q (w 0x77c00381af0016 0x8c012803700aa 0x32c26e81970aca 0x60c032801901ca) (w 0xa4010805b0202 0x2b4407486ee8017 0x16ac18787eb0fc2 0x17601989331262)))) (q (q (q (w 0xd5c1bb83730701 0x1041e681990a56 0x174121867b0806 0xccc208849d0932) (w 0x6400580590212 0x1594080806501da 0xa40c1805b032e 0x94050400b8042)) (q (w 0xd1c0058695037e 0x2e014805b0046 0x75c008816d0f5d 0x2c07b815105a6) (w 0xec04e400b8042 0x2e005808f0016 0x33dc1028bd101fd 0x661258131045a))) (q (q (w 0x860c084cb0f41 0x197c29188cd04f9 0x9612588fb0cb2 0x1d6a014c49b0465) (w 0x12f41c184a7022a 0x1aec3488c15080a 0x168c5af80328077 0xec30c8aff0152)) (q (w 0x1fac00587db000a 0x92c18786ee8083 0x10602087e080b7 0x1f8456881790fa1) (w 0x1043ef85a30066 0x1f6c3f780050fd6 0x1df456d800b157e 0x169400280850b4a))))) (q (q (q (q (w 0x6c40a8404195b6 0x2dc020405d85ae 0x127455340659062 0x1dc1de82ab073e) (w 0x1840a08219004e 0x1040328425029e 0x204a030c0650b1e 0x207c3d088190062)) (q (w 0xa6a018c44d0a02 0x2a429189350922 0x8c449286410c7e 0x941618151033e) (w 0x96125805107e2 0x92c49e80910c71 0x377c1f7806598ee 0x21dc2fb86e7116e))) (q (q (w 0x1eac43581c910e2 0xa84018824b004a 0x9641880510a02 0x1b9c3888c4500c9) (w 0x1c42018c5f70d76 0x1a6c41c86e7005a 0xb0c0dd8150805b 0xb445f88fb00cb)) (q (w 0x944aa800b101a 0x96030800b0082 0x224c43785510061 0x35442d087ad10f2) (w 0x164412582a100a2 0x2c02080251ad2 0x14540a8402580c2 0x1d3c23382d900de)))) (q (q (q (w 0x220414e853f08d6 0x230c052402d90e6 0x22c01e8417025e 0x172c2538d6f01c2) (w 0x177c14085971ac6 0x4ec05480e5005a 0xc8c32f88af027a 0x342c02e87b11102)) (q (w 0x2c40d8247048a 0x21cc35d83e90e0e 0x30c3a74031913a 0x220414e853f005a) (w 0x2192016c87307d2 0x177c0188597131e 0x1aec383802d156e 0x21cc44e87b11102))) (q (q (w 0x2c40d8247048a 0x77c0d382328063 0x219201ec2a1027e 0xa4c313803d0a32) (w 0x34a409d830b0f7e 0x22fc4b386190646 0x210c3d888810062 0x91c02e8501113a)) (q (w 0x119a018c00b1036 0x120403780c30a2a 0xc60328030807b 0xb340a8803d0e9d) (w 0xc941938ab70586 0x1aec01680fd0cbe 0x220400580310bee 0x206c44e88430f62)))))) (q (q (q (w 0x9436282b31b12 0x892012c00b0082 0x259c09f88fb03be 0xc2c1868755117e) (w 0x178402d86e71342 0x1e642a8890118c2 0xa843c5869700ba 0x1e4c3c2878d0ef2)) (q (w 0x1043c0824b00c2 0x140400580250f2a 0x152012c02518c6 0x249c1e982fb03be) (w 0x101a016c0a902a6 0x3412282470b12 0x8ca018c65f0d62 0x18b410981a703d2))) (q (w 0x189c0d38028807b 0x94a014c2470526 0x1aec45f80290596 0x234123803d001a) (w 0xc4457813b15fe 0xa601888cd00a2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429339760),(1,8523391177982414659698),(2,119309226369078),(3,981902378726047776),(4,12281938034),(5,46),(6,1010265462141132823406800273433),(7,120407060095051),(9,100615985496097),(10,129208119910514),(11,1342132619454013450),(12,3568530311641635819797157393001582385713922080),(13,12215115830),(14,1072121060536168086318673682464),(15,1695927),(16,20267261987),(17,12148170866),(18,113260301803552),(19,15772000427),(20,93545879718851571368623392239188739727705545252266009),(21,1040451924875878514),(22,453131693726432561069451108366),(23,106393515834313753963986976),(24,560806111901621871709627116021657440092185),(25,1753174),(26,29319661219454987001913369),(27,14698127515),(28,14698143899),(29,71782754070736614253770856184708071438),(32,100066162270240),(33,4442129982848297215513963608137742),(36,571994494476128783730333565042),(37,10671595675),(38,8377637925548612413358645560205327),(39,69823399115009826895618096),(41,942113),(43,968390482010407065),(44,1277980),(47,1490977),(49,14430101663),(51,12617924762),(53,704545),(54,2535581007247682051848164851703840),(56,11946770586),(57,1378164161628233746),(58,8634062633025789968498),(59,129207784259738),(62,8523382168583600185458),(63,12282388594),(65,995415378846400626),(67,747749939867752461023859564586),(68,560806112185615229008011314614460590981152),(72,61147023387113378019977310188389924898),(74,20771499908641220517549033045258272800),(76,309519165923789312967598931985),(78,14362787999),(79,100616455241842),(81,12349530226),(83,4665464295147507733390974425366575),(87,87971601793039),(88,963870386419859479),(92,279803768576604373966018437152),(96,1761313),(101,15168086130),(102,1017933376915955826),(106,7159938197743712403565036066562062),(108,986406528108871734),(113,954876934013198478),(124,70730646931614497103020064),(125,101167352037490),(126,1022662088029581465168818470943),(129,1058449278807416946),(130,118208171581582),(133,118208171581593),(135,12987489691780497276944),(140,1058470171944501402),(141,279803768244540444497489870862),(143,19647110820264355939172366),(145,103915862712367),(147,100616723734642),(148,12215115891),(149,12214255649),(150,34155954793723862473629710),(154,7464753769368126177029977337618449),(160,1499308),(162,968375087236636827),(166,12281856078),(171,990912328974418034),(173,100615649935474),(174,12282093682),(175,10470228001),(176,13356163186),(177,10470162465),(179,8276094665860160089355107862577177),(180,96718677764131256539545629),(182,15637864614),(183,126453501706273),(199,14905419600110310195234),(204,14228750536),(206,12081004712),(214,34155954793723863614480398),(223,10604445729),(230,15200626076826045120544),(232,101716906573991),(242,127007553347729),(246,1040445319886348313),(247,118211393192089),(250,7933032308978427805810),(252,32156202863227121072993496880998664564072807374874),(256,542281209981927381692559122446),(260,71032915316054894205812850),(262,12987471681782182281295),(265,15089589791725851959306),(271,7464513551878353782900970876141602),(273,127008023109785),(277,12322785372643577421855),(282,129207784661199),(284,127007485845559),(292,15503909017),(294,127008023109774),(302,8782530966035846037480816169443342),(309,14430150770),(313,118208171581585),(319,34155991763780352531103776),(328,7707625168855826912316079257256008),(331,130870832168244530724995101),(341,14564384972),(344,14832836817),(360,824258247879999602),(365,968389379277144214),(367,114856586867443558987186241),(369,87421510402193),(386,1053929182612791326),(392,981902929555538035),(408,1062978720179241074),(409,120410953375858),(415,121510599155912),(420,255041945181199821217651351566),(444,129208120270962),(445,927828388952268815),(446,1049459124130234482),(454,124808731189362),(465,986406526230118514),(468,1630361895557537869),(472,968391028141899890),(474,1040451924875460722),(475,12987489730268505505904),(485,116562259992721),(489,14508844018487257410486286),(511,34155069282441135797829663),(514,12987016787981905813536),(519,118211795902578),(524,127008090284239),(525,127008023109836),(526,16443416690),(529,986406529451376754),(531,4169401060404111015953),(541,2398324453952106733582),(546,309519165923766780676683456544),(547,1017933926604423282),(555,120410952900722),(557,30242857880608927872891971993631850528),(560,122414291183437625738649622),(579,1058466323385409650),(582,129208120172658),(586,124259244089458),(589,32342455257719094366240786),(594,986407080079966322),(628,15705358563),(635,1837523629186318408),(651,1058459725644046478),(652,1824007879146070043),(653,129208187412594),(654,279803768724178326555627741209),(660,1621353597059530792),(674,1058470168789909645),(699,7708172341677700124820318760296474),(708,3925101312742167678799194081404364583195639833),(711,15436791923),(712,126457662562382),(716,126454441230369),(718,990912328974811250),(719,7933054828629254611086),(730,8043600154838469697559),(747,113256207884352),(748,120410952581209),(749,871575984278145038657843224608),(752,279807093454649707523289243680),(756,109412398870107956041179215),(757,120410952818802),(761,1032495794575179479080858001434),(763,1072086299564922611997035716622),(772,3416349),(785,1837531326975754294),(796,34154552733070276633559054),(798,3481903),(804,3383607),(838,3481935),(842,10604478497),(845,113254932553775),(849,1445706064028385306),(862,981897974974750798),(866,927828392173494287),(871,3416427),(876,309519165923762285324668370958),(880,13614206068893428342816),(895,10551929453568162258970),(896,12987070831177367224352),(917,458071970269077539887304269856),(936,128657223237738),(957,34156139337730741036646417),(985,23878683261842879380979743),(992,12987192428367373336655),(1000,106390084321065885076414496),(1006,11142306355109513519118),(1065,1753143),(1067,12986944724889504055321),(1075,85770296361021),(1111,3383583),(1119,3547457),(1121,15503646873),(1126,3383599),(1127,12986944725439260139551),(1129,279803768724178316658479456278),(1130,927827290380312637),(1146,10588994101595125514272),(1149,11806425149669892284448),(1152,111225787599529898595065903),(1154,819738702581866553),(1162,968374535870169230),(1167,14362239040),(1170,14508844000472858901004302),(1171,19647258394216945615552526),(1176,14362787904),(1177,14362787964),(1178,3514721),(1184,86441110935733452277014553),(1189,3383643),(1195,119861130215514),(1196,117657945636953),(1201,309519165923766780675810918429),(1202,117659959279646),(1203,3547439),(1206,3416445),(1207,247605237042488134778759692312),(1208,100617260572822),(1215,12214599767),(1217,1035913683047817277),(1218,3383631),(1222,1441237650182111264),(1229,118761685901462),(1230,19647110820264355939139598),(1232,119857371389982),(1233,13825605713),(1235,3481969),(1237,14631010397),(1239,3383659),(1242,19647110820272602746191886),(1250,2398346971400487747601),(1252,4340675843357545881435299715080224),(1286,13577366650333239574576),(1290,14430126247),(1292,113259362132049),(1300,3023201),(1302,12214730839),(1305,6715263390866586460175),(1307,100065759387672),(1308,120410617782426),(1318,13356005721448725102666),(1330,29319845736440270149648410),(1359,7674566194725924225164),(1363,14497276114),(1371,123617277192009961460531234),(1374,111225344855148633803726895),(1375,7600878300365559554063),(1379,2292152473388800892537029227970585),(1384,927841585306673206),(1389,15436529779),(1395,827009236169709322316370542671),(1407,10551893420373096783894),(1429,127008761258153),(1433,134155989614649),(1448,2974049),(1471,118761685827751),(1480,10551929453568162258958),(1482,10738720922),(1496,1585386372356243488),(1513,96718234826095207838384153),(1517,57128054056024804384047118),(1519,100615985512590),(1520,127005942538399),(1524,15435751488),(1529,15436529728),(1530,126457663111246),(1531,15436529760),(1533,15436529776),(1534,10671562897),(1537,15436791990),(1540,12987070831177165439005),(1542,126454440845342),(1543,126456052301854),(1545,15436529788),(1546,12322934001327489499150),(1568,119857237205085),(1570,111234162421339913628229664),(1572,12322906976431257542670),(1584,279807093454708262015361998880),(1589,981871586695684126),(1591,1058472916629209118),(1598,12987016787981637378080),(1632,85769423691837),(1633,279803768724178326555694850080),(1654,126456052187152),(1664,197919140020263),(1666,23878056036510077672480790),(1668,2398328957001978265617),(1669,9664077871),(1682,113261912186958),(1684,11806618804453869215776),(1686,23878388113937700028153887),(1688,166029410197518),(1694,1053962166686457949),(1695,15435563063),(1697,981870487184056384),(1705,129204831371294),(1711,126456052252696),(1718,927827291655610446),(1719,85769423954013),(1721,128658296979562),(1724,128656685768782),(1732,15435980912),(1767,85768417288256),(1775,13577312604388730609711),(1780,113810192195737),(1793,126458468417626),(1798,113259361976353),(1819,10671570977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x96020801f0049 0x13cc27a8ddf1101 0x960298024807b 0x92020c35f0621) (w 0x12f44b140558252 0x440b6851e80b7 0x15401281bb17be 0x1aec5d88ae68023)) (q (w 0x32448a801d0d22 0x362440b886f07e2 0x168400885910b1e 0x4602a80250016) (w 0x247c42589c91069 0x2c5f082c30082 0x762d18025018a 0x205c437872b0289))) (q (q (w 0x742c8858f1b12 0xe402589ab0b42 0x9400580550022 0xcc00284188023) (w 0x2b6c00885a30b4a 0x160298011003e 0x56a008c2c30145 0x2bfc09d80a901ca)) (q (w 0x144002814d0016 0x76002814d0016 0x203439d85d70069 0x16ac55f401f9026) (w 0x2c4019824b133a 0x26744578030804b 0x1ec444e87eb1722 0x21cc421874f1102)))) (q (q (q (w 0x2c401980250d8a 0x269c10f8330804b 0x5fc0ef82050512 0x34141e989270c2a) (w 0x1404002805115fe 0x1f6a01ac00b0496 0x2412020c73f0592 0x7c0128041006a)) (q (w 0x2c40198c6f0016 0x960df8005091a 0x2fdc6af80fd0019 0x197c1258bf51826) (w 0x303c47d8667126a 0x23344d38021007a 0x2fcc47d865f0cca 0x40df800b004a))) (q (q (w 0x2b44096400d800a 0x1446968bf70fce 0x2c00280010496 0xb243be40418082) (w 0x345f980410e62 0x9460181bf004a 0x560028014801b 0x42ed87d11021)) (q (w 0x22bc35885a7101e 0x1e044098817003a 0x540028009029a 0x28a012c1bf001a) (w 0x40c0a04041800a 0x104161832305f6 0x1400e88af0cbe 0x11c405c87948083))))) (q (q (q (q (w 0x14e0058005029a 0x330c05c85d91341 0x2c02987870002 0x1e2c3988005029a) (w 0x6fc01280410022 0x2042006c00d000a 0x31241a1846b094a 0x14005822b09b2)) (q (w 0x204c49880258bae 0x1a341bd800d1032 0x250445786b10c2a 0x1cec40687d70f02) (w 0x1f7a020c1bf0016 0x1f8406c8ad10db2 0x92c1ff87e90fde 0x2c02880050002))) (q (q (w 0x1af4148802e80a7 0x311407283f700ea 0x269c49a8139141a 0x199433388af12da) (w 0x35e45e9865f0cc2 0x1400580010d36 0x20e441d8041037e 0x2b40068841108e)) (q (w 0x3402987db0e7e 0x1622029c041037e 0xf4c35882cd03c2 0x4f401488af133a) (w 0x2afc3ed87370fc2 0x1d442d5879d0fc6 0x14c01980b11266 0x6fc005800d0a02)))) (q (q (q (w 0x14c60140298082 0x1b8455e40298052 0x1400583050002 0x6fc006879900a7) (w 0x1df4164878b0f0a 0x259401487310082 0x67c07d40298052 0x92c47d82310586)) (q (w 0x2062020c0050016 0x1440068813004a 0x1a34002814d0016 0x7445786b10c2a) (w 0x2012c029037e 0x2c02880250082 0x185431e8005029a 0x6fc00e88af0cbe))) (q (q (w 0x7c40740258052 0x56a00fc0250016 0xc46b7802d006e 0x21cc440820d005e) (w 0x1ac4004874f12b2 0x7c02080251a62 0x185431e88af0cbe 0x140a68051003a)) (q (w 0x760058029037e 0x140a6801100a5 0x4600280090f16 0x1e5455e8a2918f9) (w 0x443c38471060a 0x7439887810f16 0x3400581bf0012 0x360028029029a)))))) (q (q (q (q (q (w 0x34fc008c0050919 0x7e01c8074803b 0x305429d82291419 0x1ad44c289af134e) (w 0x20441c587d10d62 0x175c40f8551003e 0x2c40680050002 0x3400e88190182)) (q (w 0x38da00ec8130fae 0x24c2012c15f0096 0x2994408401d803a 0xe42048d4308d6) (w 0x28540828b7f01ca 0x27c0ad815d02c2 0x7400680c10192 0x56a014c813000a))) (q (q (w 0xb60028039018a 0x5600e801517d1 0x12b42f48b510f81 0xb4066881109ba) (w 0x206c00a88190012 0x74406800d000a 0x204c014880f08e2 0x31c1d140158e76)) (q (w 0x1145ed401d8072 0x2c0a4806700e2 0x5f42a2812e8053 0x1dc17180270246) (w 0xa41c68023014a 0x9ac060814305b6 0x2c00a80010496 0x14006801d0106)))) (q (q (q (w 0x1aec14b875a8047 0x357c60984050a3a 0x8c02589ab17ee 0x30400a800b018e) (w 0x3400e80110002 0x8e0088bf5000a 0x9c0cc8b2b0339 0x1dc06584470736)) (q (w 0xa600283790232 0x3401180391806 0x674296851a805f 0x8241bc80cb004e) (w 0x8c0178c0306f2 0x2ccc6614023800a 0x664253833f083a 0xac0ab837d1472))) (q (q (w 0x2c01c83330846 0x43a015c0c1000a 0x269c49a8273026a 0x34f462088cd130a) (w 0x330c32f86650cce 0xbe1f880c111f6 0x188c2a88ab70bc1 0x1e743f187e90fde)) (q (w 0x113400582c9059a 0xc600280010182 0x1d4c3a6806d0e85 0x2c015802f0062) (w 0x140400280010182 0x26ac01c81568057 0x9cc4338445094e 0x26144d381350e42))))) (q (q (q (q (w 0x2f4c32f8665119a 0x1d143f0887110ee 0x4060800b0056 0x3400a8023000a) (w 0x9cc6b682de8057 0x25b44d38a0d1432 0x21045e986610cca 0x20e439f87db108e)) (q (w 0x304011800d0056 0x5400280010496 0xb246af402b8016 0x7c5fb8bf5005e) (w 0x34000802b0036 0x14011800b002a 0x1fa450687ee803f 0x2e435a82c9134e))) (q (q (w 0xfc4125847110ae 0x28b44bf8d25146e 0x3400f8033004a 0x7e011800b002a) (w 0x8e00f802d0019 0x1da442d88670be5 0x26ac3308cc3004b 0x39402582c3064e)) (q (w 0x40ad82bb0496 0x53403f800b0192 0x92015c0050012 0x199c49a83b7080a) (w 0xb0c4d58d290cc2 0x56c15d80e50096 0x240a6807f0016 0x7c011802b000a)))) (q (q (q (w 0x34062800d002a 0x7c0068013003e 0xf3c0a68bf28013 0x4f2006c0050012) (w 0x204440f80ad11ea 0x1e0439d87d71026 0x5606a87008027 0x1d143a387330e86)) (q (w 0x1f4005804f0876 0x93402280050836 0x1fba00fc41908d6 0x1f8c3ef87e1002a) (w 0x534005801f0f3a 0x1420d807d079e 0x1064235824d008a 0x2684563878a802b))) (q (q (w 0x92c00a87310efa 0x1f4022846b0026 0x106c12684190002 0x241e7814d0016) (w 0xde411a4013800a 0x240451488ce802b 0x7c1f381e4803f 0x7b42a8877b0e26)) (q (w 0x1f843f487ef0496 0x53442987370fd6 0x2c0028015079e 0x534009893112ca) (w 0x1c0028009079e 0x241e7814d0026 0xac42ce4013800a 0xd6c2f5839707be))))))) (q (q (q (q (q (q (w 0x141998aa70556 0x241e7814d1806 0x32011c013000a 0x103c553400d8026) (w 0x9628b82ab0b3e 0x10ec68480450e4a 0x357c00585a90592 0xae00283cf029a)) (q (w 0x267438980450049 0xf3c0a6800b1a12 0x7340b3402d800a 0x9744578ab70d76) (w 0xbe125813d124e 0x2c02280251465 0x9600283cf029a 0xb34012802f0fc1))) (q (q (w 0xac3ce87e3005a 0x5346098d5f1c06 0x2c1258005079e 0x18d400b822e8057) (w 0x3cc28c88cd1bbe 0x18e408f865f0a12 0x1f8200bc24b064e 0x1b9c00b80d10e02)) (q (w 0x1f9c012825d0d76 0x357c056879d0fc6 0x53401585b51826 0x242988023079e) (w 0x3400280010496 0x5346a9800b0026 0x5e0028009079e 0x14a4157818d00e5)))) (q (q (q (w 0x1914364836b1a02 0x11845068ddf01de 0x22bc32489a70272 0x2f4c3d6865f0cca) (w 0x1405685a90592 0x962a8800b0496 0x2934185848b0889 0x7842818527031e)) (q (w 0x4e423080871bbe 0x22bc46689af134e 0xae2a8865f0cca 0x25402685250111) (w 0x1f840c784ad005e 0xc9416682cb061a 0x92c002802b064e 0x1f8c3ce85510016))) (q (q (w 0xff425a85768057 0x13dc02381370616 0xea44da849b0d26 0x140c28485270426) (w 0x28346ef81e90a4a 0x26bc4b689a7010e 0x198433288cd1296 0x154412583270cbe)) (q (w 0x140c6ef402d8156 0x233436786dd0a72 0xb2c24d80870c76 0xac055802d059a) (w 0x943ce87e30fce 0x304c6af8e030aa2 0x241e7814d1ae6 0x5c607800b000a))))) (q (q (q (q (w 0x5340068c030002 0x4c0028009079e 0x6a006c1bf0046 0xf3c0a6800d0472) (w 0x300a009c0050012 0x241e7814d00c6 0x260028013001a 0x121a006c0510401)) (q (w 0x373c4694013800a 0x115c0044017901a 0x966018023800a 0x3022015c0171035) (w 0x26346b78cc103f2 0xd4423402d913a 0x34a401e802d02d2 0x21da015c00b0056))) (q (q (w 0xac409887302d2 0x18f432f86b10042 0x18544578609134e 0x2c05a86ff0c22) (w 0x17dc01d402b80b2 0x1f6c55f87ef0496 0x1f8c3eb87e10fd6 0xa407280370056)) (q (w 0xcc005800518de 0x300a014c0250046 0xa40028013002a 0x2405f89708027) (w 0x4c00ac00500fe 0x34fc1ff8bf48027 0xa600280010016 0x2afc3f38ad10359)))) (q (q (q (w 0x2fdc01487d70fb6 0x303c00580050002 0x4c00880068053 0x2494152899c8057) (w 0xbe28b81ee805b 0xb4022804719da 0x2fec1258c030012 0x38c67640318016)) (q (w 0x18e42138399008a 0xa9c15681f50762 0x2400580310152 0xc65fd8c03000a) (w 0x68c185830d12dd 0x2c4928927133a 0x28ca01ac009019e 0x2401a8045005e))) (q (q (w 0x1f9c3f1879d0016 0xbc054899a805f 0x12b45f9824b0062 0x2fdc70184810052) (w 0x2c6018c1317f6 0x354c01580130012 0xa602f8013802a 0x742015c0bf0011)) (q (w 0xac04f82bb05a2 0x1403f8127004e 0x4c34a80290012 0x203405a80428027) (w 0x1400b85d706f6 0x24c200bc81b0016 0x5e00480170446 0xdc002800302ad)))))) (q (q (q (q (q (w 0x204c00b89310007 0x34005401797e6 0x35b42228846801b 0x4006884111aa) (w 0x2400282230666 0x20e2006c8530016 0x25fc3d980330446 0x2c00688730496)) (q (w 0x3c08d400d8012 0x214a007c05111a6 0x5c012800d0006 0x114024400d8026) (w 0x2c4e289270e26 0x28ca00bc009000a 0x1400580450092 0x1b9c04840258012))) (q (q (w 0x5c012899d0bee 0x1f8c3ce800f0fb6 0x16c3ad824b0a02 0x794389400f8016) (w 0x7c3bd83e715a2 0x1fbc2a8800f08a6 0x2c3f487eb0496 0x1f5c00280d90066)) (q (w 0x343f080d91806 0x22006c013000a 0x34003800f8492 0xb40228a9e802f) (w 0x2c00280010496 0x7e01f800902ee 0x23ec20481370d45 0xab41538465136a)))) (q (q (q (w 0x15c1e5801f0152 0x16c2568bf50ede 0x3e460987b30b52 0x92c6b98bf71c06) (w 0x242408001092a 0x13a45f9800b000a 0x4c0068017000e 0x1c11187da802f)) (q (w 0x1fbc256855118c2 0x1f7c3eb80090fd6 0x1e00580130fd2 0x63c466804d0fb9) (w 0xc3429285270112 0x154422280950616 0x1fac12587ef095a 0x1f7c3f1879d000a))) (q (q (w 0x1fa400387e70016 0x3400b87d70fc2 0x31ac63040078026 0x1d5411180030f0a) (w 0x1e64182805b12ca 0x1e0400580090f2a 0x4c00387930f16 0x54003877d181a)) (q (w 0x1662003c05f0007 0x1ac00485a71186 0xed2001c0070006 0x1e0048005017a) (w 0x3600180110139 0x1d6a008c0391729 0x16ac3a8893300b6 0x244bf801102e2))))) (q (q (q (q (w 0x24c4516800b0066 0xc00680070066 0x2645fe8716800f 0x206440d881f1022) (w 0xc004800b1026 0x4e5fe80088023 0x1d44499845b12ad 0xcc4bf80130b56)) (q (w 0x1c008824b001e 0x1e005800d0006 0x1c3f5800110a5 0x52c6f44007800a) (w 0x1e02f8006801b 0x2fca007c0130005 0x69400c4011800e 0x844c182890036))) (q (q (w 0x22fc4b38d29064a 0x135c13f86bb09e6 0x24001810b0016 0x42c00e89ab17ee) (w 0x1429880030012 0x2c003800f1a16 0x3c4d18c030022 0x29c0194011800e)) (q (w 0x144d180110002 0x2c003800f1a16 0x403180028003 0x3e2000c0071806) (w 0x40038c030046 0x6005800f1a16 0x268c1a4804b015d 0x5bc68581631c1a)))) (q (w 0x1ac095800d001e 0x2400580010296 0x25c2000c0070006 0xc000807f0176) (w 0x9000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h67 h69 h96 h97 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4059,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1076,Z2044,Z3439⟩,⟨⟨Z402,(R Z4145 u120 120),Z402,Z402⟩,Z1288,(R u124 Z2259 124),Z3663⟩,⟨Z648,Z1503,Z2594,Z3875⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,(R u59 Z2927 59),(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z184,Z4079,Z184,Z184⟩,(R u82 Z1120 82),(R (R Z2114 u73 73) u97 97),Z3493⟩,⟨Z497,Z1341,(R (R Z2325 u111 111) u125 125),Z3729⟩,⟨Z704,(R (R Z1628 u31 31) u64 64),(R (R Z2646 u119 119) u123 123),(R Z3909 u112 112)⟩,⟨Z922,(R (R Z1901 u69 69) u97 97),(R u63 (R u59 Z3029 59) 63),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4109,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3543⟩,⟨(R u67 Z547 67),(R (R Z1393 u95 95) u123 123),Z2362,Z3773⟩,⟨(R Z771 u95 95),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2733,Z3929⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),(R u124 Z3117 124),Z4023⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4127,(R u67 Z343 67),(R u67 Z343 67)⟩,(R (R Z1234 u96 96) u120 120),Z2211,Z3615⟩,⟨Z615,Z1447,Z2511,Z3829⟩,⟨Z790,Z1799,Z2778,Z3947⟩,⟨Z1027,(R (R Z2008 u111 111) u119 119),Z3335,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z4064 u126 126),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u18 Z1087 18),Z2064,Z3452⟩,⟨⟨(R u1 Z408 1),(R Z4151 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1299 18),Z2276,Z3680⟩,⟨(R (R Z666 u69 69) u73 73),Z1510,(R u59 Z2603 59),Z3881⟩,⟨(R u18 Z887 18),Z1860,Z2948,Z3971⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4088,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1132,(R u34 Z2119 34),Z3500⟩,⟨Z512,(R u59 Z1356 59),Z2330,Z3739⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),(R Z2671 u60 60),(R Z3914 u120 120)⟩,⟨Z948,(R u34 Z1906 34),(R u63 (R u59 Z3036 59) 63),Z3997⟩⟩,⟨⟨⟨Z309,Z4114,Z309,Z309⟩,Z1190,(R u98 Z2163 98),Z3572⟩,⟨Z557,Z1400,(R (R Z2379 u112 112) u126 126),Z3799⟩,⟨(R (R Z776 u95 95) u111 111),Z1763,(R (R Z2750 u119 119) u125 125),Z3933⟩,⟨(R u18 Z983 18),(R u98 Z1949 98),(R (R Z3199 u61 61) u64 64),Z4027⟩⟩,⟨⟨⟨Z353,(R Z4132 u126 126),Z353,Z353⟩,Z1247,(R (R Z2222 u111 111) u123 123),Z3619⟩,⟨Z622,(R (R Z1471 u31 31) u61 61),(R (R Z2537 u81 81) u97 97),Z3847⟩,⟨Z794,(R u34 Z1810 34),Z2875,(R Z3952 u112 112)⟩,⟨Z1039,Z2013,Z3373,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z4069 u96 96),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u18 Z1095 18),Z2077,Z3462⟩,⟨⟨(R u1 Z421 1),Z4155,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),(R Z2298 u47 47),Z3688⟩,⟨Z680,Z1525,Z2623,Z3900⟩,⟨(R u82 Z906 82),Z1874,(R (R Z2961 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4097,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2131 34),Z3519⟩,⟨Z522,Z1369,Z2335,Z3758⟩,⟨Z723,(R u34 Z1719 34),Z2700,Z3919⟩,⟨Z952,(R u34 Z1917 34),(R u128 (R u124 Z3109 124) 128),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z320,Z4118,Z320,Z320⟩,Z1197,(R u59 Z2178 59),Z3591⟩,⟨Z575,Z1423,Z2453,Z3806⟩,⟨Z781,(R u67 Z1779 67),Z2755,Z3937⟩,⟨(R u82 Z998 82),Z1962,Z3317,Z4031⟩⟩,⟨⟨⟨Z379,(R Z4136 u112 112),Z379,Z379⟩,Z1260,Z2230,Z3635⟩,⟨Z632,Z1490,(R u34 (R u18 Z2551 18) 34),Z3852⟩,⟨Z804,(R u98 Z1826 98),(R (R Z2883 u55 55) u64 64),Z3956⟩,⟨Z1048,Z2019,Z3399,(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),(R Z4074 u96 96),(R u67 Z139 67),(R u67 Z139 67)⟩,(R u82 Z1109 82),Z2093,Z3467⟩,⟨⟨Z429,(R Z4161 u126 126),Z429,Z429⟩,(R u82 Z1322 82),Z2309,Z3706⟩,⟨Z695,(R (R Z1552 u96 96) u126 126),(R (R Z2641 u119 119) u123 123),Z3904⟩,⟨(R u82 Z912 82),Z1881,(R Z2989 u60 60),(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z261,(R Z4105 u112 112),Z261,Z261⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3536⟩,⟨(R u67 Z543 67),(R (R Z1389 u95 95) u123 123),Z2343,Z3763⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨(R u67 Z962 67),(R u98 Z1932 98),(R u124 Z3113 124),Z4018⟩⟩,⟨⟨⟨(R u67 Z333 67),(R Z4123 u126 126),(R u67 Z333 67),(R u67 Z333 67)⟩,Z1211,(R u59 Z2190 59),Z3602⟩,⟨Z590,(R u124 Z1430 124),(R (R Z2460 u47 47) u64 64),Z3817⟩,⟨Z785,Z1789,Z2762,Z3943⟩,⟨(R u82 Z1008 82),(R (R Z1983 u47 47) u55 55),Z3323,Z4036⟩⟩,⟨⟨⟨Z398,Z4141,Z398,Z398⟩,Z1274,(R u124 Z2252 124),Z3642⟩,⟨Z638,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1836 98),(R u59 Z2915 59),Z3961⟩,⟨Z1064,Z2028,Z3420,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4060,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u18 Z1077 18),(R (R Z2061 u112 112) u120 120),Z3445⟩,⟨⟨Z403,(R Z4146 u120 120),Z403,Z403⟩,(R u18 Z1290 18),(R u124 Z2265 124),Z3665⟩,⟨Z654,Z1504,(R u59 Z2596 59),Z3877⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R u59 Z2928 59),Z3967⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4081,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1121 82),(R (R Z2115 u73 73) u97 97),Z3495⟩,⟨Z498,(R u59 Z1345 59),(R (R Z2326 u111 111) u125 125),Z3733⟩,⟨Z710,(R (R Z1629 u31 31) u64 64),Z2647,Z3911⟩,⟨Z924,(R (R Z1903 u69 69) u97 97),(R u63 (R u59 Z3030 59) 63),Z3989⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4110 u120 120),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1182,(R u98 Z2157 98),Z3553⟩,⟨Z548,Z1394,Z2364,Z3774⟩,⟨(R (R Z773 u95 95) u111 111),Z1746,Z2745,Z3930⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),(R u124 (R Z3121 u123 123) 124),Z4024⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4128,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1235,(R (R Z2217 u111 111) u123 123),Z3616⟩,⟨Z616,Z1455,Z2512,Z3830⟩,⟨Z791,(R u34 Z1801 34),Z2789,Z3949⟩,⟨Z1032,(R (R Z2009 u111 111) u119 119),Z3337,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z4065 u96 96),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u18 Z1088 18),Z2065,Z3456⟩,⟨⟨(R u1 Z411 1),(R Z4152 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1302 18),Z2285,Z3682⟩,⟨(R (R Z669 u69 69) u73 73),Z1513,(R u59 Z2608 59),Z3895⟩,⟨(R u18 Z890 18),Z1866,Z2958,(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4091,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1135,(R u34 Z2125 34),Z3505⟩,⟨Z513,(R u59 Z1357 59),Z2331,Z3741⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),(R u124 Z2681 124),Z3915⟩,⟨(R u67 Z949 67),(R u34 Z1910 34),(R u63 (R u59 Z3037 59) 63),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z310,(R Z4115 u112 112),Z310,Z310⟩,Z1191,Z2166,Z3579⟩,⟨(R u67 Z558 67),Z1406,(R (R Z2381 u112 112) u126 126),Z3800⟩,⟨Z777,(R Z1770 u3 3),(R Z2751 u125 125),Z3934⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),(R (R Z3200 u61 61) u64 64),Z4028⟩⟩,⟨⟨⟨Z361,(R Z4133 u112 112),Z361,Z361⟩,Z1248,Z2223,Z3620⟩,⟨Z628,(R (R Z1473 u31 31) u61 61),(R (R Z2538 u81 81) u97 97),Z3848⟩,⟨Z795,(R u34 Z1811 34),Z2878,Z3953⟩,⟨Z1043,Z2014,Z3385,(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z4070 u96 96) u112 112),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u82 Z1103 82),Z2083,Z3463⟩,⟨⟨(R u1 Z423 1),(R Z4157 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1308 18),(R (R Z2299 u47 47) u61 61),Z3696⟩,⟨Z681,Z1532,Z2624,Z3901⟩,⟨(R u82 Z907 82),Z1875,(R (R Z2964 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4101 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2132 34),Z3521⟩,⟨Z525,Z1370,Z2339,Z3759⟩,⟨Z724,(R u34 Z1720 34),Z2710,Z3920⟩,⟨(R u67 Z953 67),(R u34 Z1918 34),(R u128 (R u124 Z3110 124) 128),Z4011⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4119,(R Z323 u3 3),(R Z323 u3 3)⟩,Z1199,(R u59 Z2180 59),Z3594⟩,⟨Z586,(R u124 Z1424 124),(R (R Z2456 u47 47) u64 64),Z3808⟩,⟨Z782,Z1780,Z2756,(R Z3939 u126 126)⟩,⟨(R u82 Z999 82),Z1971,Z3318,(R Z4033 u126 126)⟩⟩,⟨⟨⟨Z395,(R (R Z4137 u112 112) u120 120),Z395,Z395⟩,Z1262,Z2236,Z3637⟩,⟨Z633,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z805,(R u98 Z1827 98),(R (R Z2884 u55 55) u64 64),(R Z3957 u120 120)⟩,⟨Z1051,Z2020,Z3405,Z4051⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z4075 u96 96) u120 120),Z159,Z159⟩,(R u82 Z1113 82),Z2096,Z3488⟩,⟨⟨Z462,(R Z4162 u120 120),Z462,Z462⟩,(R u82 Z1323 82),Z2311,Z3716⟩,⟨Z698,Z1617,(R (R Z2642 u119 119) u123 123),Z3906⟩,⟨(R u82 Z914 82),Z1886,(R u124 Z2994 124),Z3981⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4106,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1178 u119 119),(R u98 Z2148 98),Z3538⟩,⟨Z544,(R (R Z1390 u95 95) u123 123),Z2344,Z3764⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),(R Z3925 u96 96)⟩,⟨(R u67 Z963 67),(R u98 Z1936 98),(R u128 (R u124 Z3114 124) 128),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z334,(R Z4124 u112 112),Z334,Z334⟩,Z1214,(R Z2192 u47 47),Z3604⟩,⟨Z593,(R u124 Z1436 124),(R Z2461 u64 64),Z3823⟩,⟨Z786,(R u67 Z1790 67),Z2767,Z3944⟩,⟨(R u82 Z1009 82),(R (R Z1984 u47 47) u55 55),Z3325,Z4038⟩⟩,⟨⟨⟨Z399,Z4142,Z399,Z399⟩,(R (R Z1282 u73 73) u81 81),Z2253,Z3644⟩,⟨Z639,Z1500,(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1837 98),(R u59 Z2916 59),Z3963⟩,⟨(R (R Z1070 u69 69) u81 81),Z2031,Z3422,(R Z4056 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z4061 u120 120),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u18 Z1081 18),(R (R Z2062 u112 112) u120 120),Z3446⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,(R u18 Z1293 18),(R u124 Z2269 124),Z3668⟩,⟨Z660,Z1507,Z2598,Z3878⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,Z2946,Z3969⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4083,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1126,(R (R Z2116 u73 73) u97 97),Z3496⟩,⟨(R (R Z509 u66 66) u73 73),(R u59 Z1350 59),(R (R Z2328 u111 111) u125 125),Z3735⟩,⟨Z713,(R (R Z1630 u31 31) u64 64),Z2653,Z3912⟩,⟨Z935,(R (R Z1904 u69 69) u97 97),(R u63 (R u59 Z3031 59) 63),Z3993⟩⟩,⟨⟨⟨Z300,Z4111,Z300,Z300⟩,Z1184,(R u98 Z2160 98),Z3560⟩,⟨(R u67 Z555 67),Z1395,(R (R Z2376 u112 112) u126 126),Z3793⟩,⟨(R (R Z774 u95 95) u111 111),Z1751,(R (R Z2747 u119 119) u125 125),(R Z3931 u112 112)⟩,⟨(R u18 Z981 18),(R u98 Z1944 98),Z3197,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u67 Z345 67),(R Z4129 u120 120),(R u67 Z345 67),(R u67 Z345 67)⟩,Z1236,(R (R Z2219 u111 111) u123 123),Z3617⟩,⟨Z618,(R (R Z1469 u31 31) u61 61),Z2513,Z3831⟩,⟨Z792,(R u34 Z1802 34),(R (R Z2801 u120 120) u126 126),Z3950⟩,⟨Z1037,(R (R Z2010 u111 111) u119 119),Z3339,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z4067 u96 96),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u18 Z1089 18),Z2070,Z3458⟩,⟨⟨(R u1 Z417 1),Z4153,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1303 18),Z2294,Z3684⟩,⟨(R (R Z670 u69 69) u73 73),Z1515,(R u59 Z2609 59),Z3896⟩,⟨(R u18 Z891 18),Z1867,(R (R Z2959 u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4093,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2126 34),Z3506⟩,⟨Z518,(R u59 Z1361 59),Z2332,Z3745⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),(R u124 Z2682 124),(R Z3917 u126 126)⟩,⟨Z950,(R u34 Z1911 34),(R (R u59 Z3042 59) u60 60),Z4005⟩⟩,⟨⟨⟨Z314,Z4116,Z314,Z314⟩,Z1192,Z2170,Z3582⟩,⟨(R Z561 u73 73),Z1411,Z2446,Z3801⟩,⟨Z778,Z1777,(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨(R u18 Z986 18),Z1955,(R (R Z3201 u61 61) u64 64),Z4029⟩⟩,⟨⟨⟨Z377,(R Z4134 u112 112),Z377,Z377⟩,Z1254,Z2224,Z3632⟩,⟨Z630,Z1478,(R (R Z2539 u81 81) u97 97),Z3849⟩,⟨Z796,(R u34 Z1813 34),(R (R Z2880 u55 55) u64 64),Z3954⟩,⟨Z1044,Z2016,Z3395,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z4072 u96 96),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u82 Z1107 82),Z2088,Z3464⟩,⟨⟨(R u1 Z424 1),(R Z4158 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3697⟩,⟨Z690,Z1534,Z2630,Z3902⟩,⟨(R u82 Z909 82),Z1877,Z2965,(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z247,Z4103,Z247,Z247⟩,Z1158,(R u34 Z2134 34),Z3524⟩,⟨Z531,Z1375,Z2341,Z3761⟩,⟨Z726,(R u34 (R Z1729 u2 2) 34),Z2719,Z3922⟩,⟨(R u67 Z960 67),(R u34 Z1922 34),(R u124 Z3111 124),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z4120 u120 120),(R u67 Z331 67),(R u67 Z331 67)⟩,Z1200,(R u59 Z2184 59),Z3595⟩,⟨Z587,Z1428,(R (R Z2458 u47 47) u64 64),Z3809⟩,⟨Z783,(R u67 Z1781 67),Z2757,Z3940⟩,⟨(R u82 Z1000 82),(R (R Z1979 u47 47) u55 55),Z3319,Z4034⟩⟩,⟨⟨⟨Z396,(R Z4138 u112 112),Z396,Z396⟩,Z1265,Z2241,Z3639⟩,⟨Z634,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3857⟩,⟨Z808,(R u98 Z1828 98),Z2912,Z3958⟩,⟨Z1053,Z2021,Z3412,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z4076 u96 96),(R u67 Z172 67),(R u67 Z172 67)⟩,(R u82 Z1115 82),Z2102,Z3489⟩,⟨⟨(R Z483 u2 2),(R (R Z4164 u120 120) u126 126),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1325 82),Z2320,Z3725⟩,⟨Z701,Z1620,(R Z2644 u123 123),Z3907⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1892,(R u124 Z2995 124),Z3983⟩⟩,⟨⟨⟨Z287,Z4107,Z287,Z287⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3540⟩,⟨Z545,(R Z1391 u123 123),Z2345,Z3765⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3926⟩,⟨Z970,(R u98 Z1937 98),(R u128 (R u124 Z3115 124) 128),Z4020⟩⟩,⟨⟨⟨Z335,Z4125,Z335,Z335⟩,(R (R Z1232 u96 96) u120 120),Z2198,Z3613⟩,⟨Z613,(R u124 Z1440 124),Z2488,Z3826⟩,⟨Z787,(R u67 Z1791 67),Z2768,Z3945⟩,⟨(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),Z3327,Z4039⟩⟩,⟨⟨⟨Z400,Z4143,Z400,Z400⟩,(R (R Z1285 u73 73) u81 81),(R u124 Z2257 124),Z3651⟩,⟨Z643,Z1501,(R u98 (R u82 Z2586 82) 98),Z3873⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1839 98),Z2922,Z3964⟩,⟨(R (R Z1072 u69 69) u81 81),Z2033,Z3424,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4062,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u18 Z1083 18),(R (R Z2063 u112 112) u120 120),Z3451⟩,⟨⟨Z405,Z4148,Z405,Z405⟩,(R u18 Z1297 18),(R Z2271 u112 112),Z3670⟩,⟨(R (R Z665 u69 69) u73 73),Z1509,(R u59 Z2602 59),Z3879⟩,⟨(R u18 Z886 18),Z1855,Z2947,Z3970⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4085 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1129,Z2117,Z3498⟩,⟨(R (R Z510 u66 66) u73 73),(R u59 Z1351 59),Z2329,Z3738⟩,⟨Z715,(R (R Z1631 u31 31) u64 64),Z2654,Z3913⟩,⟨(R Z941 u3 3),Z1905,(R u63 (R u59 Z3035 59) 63),Z3995⟩⟩,⟨⟨⟨Z308,(R Z4113 u126 126),Z308,Z308⟩,Z1187,(R u98 Z2161 98),Z3561⟩,⟨(R u67 Z556 67),Z1399,(R (R Z2378 u112 112) u126 126),Z3794⟩,⟨(R (R Z775 u95 95) u111 111),Z1752,(R (R Z2748 u119 119) u125 125),Z3932⟩,⟨(R u18 Z982 18),(R u98 Z1948 98),(R (R Z3198 u61 61) u64 64),Z4026⟩⟩,⟨⟨⟨Z346,Z4130,Z346,Z346⟩,Z1242,(R (R Z2221 u111 111) u123 123),Z3618⟩,⟨Z621,(R (R Z1470 u31 31) u61 61),Z2525,Z3832⟩,⟨Z793,(R u34 Z1803 34),(R (R Z2805 u120 120) u126 126),Z3951⟩,⟨Z1038,Z2011,Z3341,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z4068 u96 96),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u18 Z1094 18),Z2076,Z3460⟩,⟨⟨(R u1 Z420 1),(R Z4154 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1305 18),(R (R Z2297 u47 47) u61 61),Z3686⟩,⟨Z671,Z1516,(R u59 Z2614 59),Z3897⟩,⟨(R u18 (R Z900 u2 2) 18),Z1868,(R (R Z2960 u123 123) u125 125),Z3974⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4095 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2128 34),Z3517⟩,⟨Z519,(R Z1362 u31 31),Z2333,Z3756⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R Z2696 u120 120),Z3918⟩,⟨(R u67 Z951 67),(R u34 Z1916 34),(R u128 (R u124 Z3108 124) 128),Z4007⟩⟩,⟨⟨⟨Z315,Z4117,Z315,Z315⟩,Z1196,(R u59 Z2173 59),Z3589⟩,⟨Z565,(R Z1418 u60 60),Z2450,Z3803⟩,⟨Z780,Z1778,Z2753,(R Z3936 u120 120)⟩,⟨(R u82 Z997 82),Z1958,(R Z3203 u64 64),(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z378,(R Z4135 u112 112),Z378,Z378⟩,Z1259,Z2228,Z3633⟩,⟨Z631,Z1481,Z2541,Z3850⟩,⟨Z797,(R u34 Z1815 34),(R (R Z2881 u55 55) u64 64),Z3955⟩,⟨Z1046,Z2017,Z3397,(R Z4049 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z4073 u96 96),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u82 Z1108 82),Z2091,Z3465⟩,⟨⟨(R u1 Z426 1),Z4159,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3703⟩,⟨Z694,(R (R Z1548 u96 96) u126 126),Z2636,(R Z3903 u96 96)⟩,⟨(R u82 Z910 82),Z1880,Z2972,Z3978⟩⟩,⟨⟨⟨Z249,Z4104,Z249,Z249⟩,(R Z1176 u95 95),(R u34 Z2137 34),Z3525⟩,⟨(R Z536 u3 3),(R Z1388 u95 95),Z2342,Z3762⟩,⟨Z735,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3923⟩,⟨Z961,(R u34 Z1924 34),(R u124 Z3112 124),Z4017⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4121,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1202,(R u59 Z2186 59),Z3596⟩,⟨Z588,(R u124 Z1429 124),(R (R Z2459 u47 47) u64 64),Z3813⟩,⟨Z784,(R u67 Z1782 67),Z2761,Z3941⟩,⟨(R u82 Z1007 82),(R (R Z1982 u47 47) u55 55),Z3321,(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z397,(R (R Z4140 u112 112) u126 126),Z397,Z397⟩,Z1268,(R Z2247 u60 60),Z3641⟩,⟨Z637,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z814,(R u98 Z1829 98),(R u59 Z2914 59),(R Z3960 u126 126)⟩,⟨Z1058,Z2025,Z3417,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),(R (R Z4078 u96 96) u126 126),(R u67 Z176 67),(R u67 Z176 67)⟩,(R u82 Z1119 82),(R (R Z2112 u73 73) u97 97),Z3491⟩,⟨⟨(R Z484 u2 2),(R Z4166 u126 126),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1337,(R (R Z2323 u111 111) u125 125),Z3726⟩,⟨Z702,Z1623,(R (R Z2645 u119 119) u123 123),Z3908⟩,⟨Z917,(R (R Z1900 u69 69) u97 97),(R Z3016 u126 126),Z3985⟩⟩,⟨⟨⟨Z288,Z4108,Z288,Z288⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3542⟩,⟨(R u67 Z546 67),(R (R Z1392 u95 95) u123 123),Z2351,Z3767⟩,⟨Z751,(R u98 Z1740 98),Z2732,Z3928⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),(R u128 (R u124 Z3116 124) 128),Z4022⟩⟩,⟨⟨⟨Z336,Z4126,Z336,Z336⟩,(R (R Z1233 u96 96) u120 120),Z2200,Z3614⟩,⟨Z614,(R Z1441 u96 96),Z2499,Z3827⟩,⟨Z789,(R u67 Z1792 67),Z2776,(R Z3946 u96 96)⟩,⟨Z1023,(R Z2006 u111 111),Z3328,Z4040⟩⟩,⟨⟨⟨Z401,Z4144,Z401,Z401⟩,(R (R Z1286 u73 73) u81 81),Z2258,Z3661⟩,⟨Z647,Z1502,(R u98 (R u82 Z2587 82) 98),Z3874⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R u59 Z2926 59),Z3965⟩,⟨(R (R Z1074 u69 69) u81 81),Z2041,Z3434,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
