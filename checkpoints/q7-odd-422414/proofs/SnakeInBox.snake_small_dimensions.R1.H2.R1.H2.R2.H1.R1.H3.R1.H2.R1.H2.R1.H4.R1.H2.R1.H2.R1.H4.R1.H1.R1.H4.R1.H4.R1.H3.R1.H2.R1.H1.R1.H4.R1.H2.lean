import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 126457662455886) (lf 155659) (lf 155659)) (lf 4094042157) (lf 936862535504150670) (lf 1117027413064843444)) (node (lf 7674638256168252850312) (lf 133603213615283) (lf 119311441748167) (lf 3350935)) (node (lf 86322065875085) (lf 9150449853405299277976) (lf 1008927827197329612) (lf 119856968712216)) (node (lf 319523) (lf 13893181639) (lf 9150634525732254580904) (lf 11677769774))) (node (node (node (lf 11342585993) (lf 123159932829786) (lf 11342585993) (lf 11342585993)) (lf 1433647) (lf 114912858316945) (lf 66528306077785)) (node (lf 118208171548823) (lf 16443154611) (lf 53332287234073) (lf 3195235)) (node (lf 88521357615255) (lf 35738222026781) (lf 15101272273) (lf 117658213859356)) (node (lf 10847144912192706764834) (lf 15638012103) (lf 62129722712141) (lf 15369420854))) (node (node (node (lf 112161729937549) (lf 15033401440) (lf 112161729937549) (lf 112161729937549)) (lf 35737416622121) (lf 8855446076609772716176) (lf 68727262249052)) (node (lf 119307280490633) (lf 101167352135830) (lf 136903761928345) (lf 3342711)) (node (lf 35736342749201) (lf 864795044787683500) (lf 958565) (lf 113260301500446)) (node (lf 3288670217) (lf 129207314800843) (lf 62129655578704) (lf 128655343566906))) (node (node (node (lf 13892837519) (lf 136354877866086) (lf 13892837519) (lf 13892837519)) (lf 132503030849681) (lf 7852499029) (lf 3178789)) (node (lf 32437673615371) (lf 94300641405253634983526424) (lf 53332555817037) (lf 9664503824)) (node (lf 123705863954589) (lf 581699) (lf 127008761233574) (lf 14362001443)) (node (lf 58827026571307) (lf 14832771277) (lf 134706483585203) (lf 12885917760)))) (node (node (node (node (lf 1368201) (lf 136353267253326) (lf 1368201) (lf 1368201)) (lf 7315234829) (lf 1712209) (lf 991287)) (node (lf 3025491222364862709779) (lf 133053390684339) (lf 118761685926086) (lf 3260741)) (node (lf 121506840682645) (lf 32989308600346) (lf 1008927826794610844) (lf 128653061865496)) (node (lf 368681) (lf 127008023109831) (lf 59380809351210) (lf 131953073193006))) (node (node (node (lf 92919001391241) (lf 128657491050586) (lf 92919001391241) (lf 92919001391241)) (lf 25841342136334) (lf 132506252353743) (lf 544999333566283832)) (node (lf 12282224791) (lf 12685058197) (lf 136903762043093) (lf 3211625)) (node (lf 87971601793174) (lf 68723570860061) (lf 1859683) (lf 126454307012636)) (node (lf 12282306727) (lf 15638143177) (lf 110016382146554406048989228) (lf 133053121708086))) (node (node (node (lf 43432789811215) (lf 15705350250) (lf 43432789811215) (lf 43432789811215)) (lf 62125695688721) (lf 120410953392339) (lf 2040049)) (node (lf 6789122479188201341064) (lf 1515577) (lf 50583642456138) (lf 85771570872336)) (node (lf 35736342732825) (lf 35738222010417) (lf 2007269) (lf 10604027934)) (node (lf 11879653543) (lf 128657491869899) (lf 16175177961) (lf 12483264570))) (node (node (node (lf 2951695242168969052168) (lf 15704490090) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 132503030800529) (lf 14832804051) (lf 3309861)) (node (lf 120409073885339) (lf 106115288719529) (lf 68725987057749) (lf 131951059927056)) (node (lf 106113677910161) (lf 11953940565911115726914) (lf 62129454243881) (lf 16107044899)) (node (lf 90068884478223274941366282) (lf 14832738445) (lf 134156727763122) (lf 15033172035)))) (node (node (node (node (lf 1630351) (lf 14362124374) (lf 1630351) (lf 1630351)) (lf 15906218155) (lf 53331750412305) (lf 843863)) (node (lf 117108525703317) (lf 4094107701) (lf 1777753) (lf 3211591)) (node (lf 121508719730837) (lf 102816351084699) (lf 53332488683600) (lf 10201563160)) (node (lf 1876137) (lf 1035945575865450695) (lf 130307900137643) (lf 102266795671606))) (node (node (node (lf 5033287691) (lf 14630748250) (lf 5033287691) (lf 5033287691)) (lf 96768768688294) (lf 132505178579089) (lf 136905641238745)) (node (lf 1253401) (lf 3825655859) (lf 123709622509721) (lf 3285391)) (node (lf 1318945) (lf 95509714816837451367415836) (lf 106994141370980030466244642) (lf 136349911810076)) (node (lf 127005875364007) (lf 1663051) (lf 130307900154029) (lf 12482797626))) (node (node (node (lf 43433863667727) (lf 16242221170) (lf 43433863667727) (lf 43433863667727)) (lf 91880723694654925561987088) (lf 119861130461395) (lf 1974465)) (node (lf 7969822190145161576584) (lf 66524816023607) (lf 121510733439131) (lf 100065222246416)) (node (lf 53330676293661) (lf 35738154827808) (lf 128108608643271) (lf 131951999451166)) (node (lf 12416589993) (lf 6241787981) (lf 16175145137) (lf 119859653066816))) (node (node (node (lf 114910844559501) (lf 136355683172466) (lf 114910844559501) (lf 114910844559501)) (lf 8855301943827363070096) (lf 16443449557) (lf 3326247)) (node (lf 119859250954395) (lf 136901614297257) (lf 68725987057693) (lf 85772107743256)) (node (lf 106113677893785) (lf 1745101) (lf 108807751456828358694338600) (lf 100067235512366)) (node (lf 129205167038635) (lf 43435743043599) (lf 68727597867123) (lf 16241279043)))) (node (node (node (node (lf 891803995751956616) (lf 131955757547606) (lf 891803995751956616) (lf 891803995751956616)) (lf 12684992653) (lf 62128917192721) (lf 2039929)) (node (lf 17044108140563) (lf 7852236853) (lf 53332287348761) (lf 3162451)) (node (lf 8117414157133615939724) (lf 102816283967642) (lf 436899747296051232) (lf 102265050841116)) (node (lf 125356406571176) (lf 5436416009) (lf 129758144315562) (lf 117659958689846))) (node (node (node (lf 95118293082253) (lf 128657893703776) (lf 95118293082253) (lf 95118293082253)) (lf 96218677297294) (lf 8855446076609906966728) (lf 16711884985)) (node (lf 101715094462613) (lf 101717107859607) (lf 123709622493337) (lf 3211639)) (node (lf 53328528793629) (lf 103916399665309) (lf 133056612303075) (lf 100066161770526)) (node (lf 3288670247) (lf 99740291233316286277107722) (lf 1080994217999302828) (lf 123157785346106))) (node (node (node (lf 96217938927759) (lf 1876092) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783081) (lf 5973385299) (lf 3187075)) (node (lf 50029859676187) (lf 66524279119897) (lf 120960977551514) (lf 113259361976336)) (node (lf 53330676293649) (lf 12953526449) (lf 127558852821190) (lf 12214255651)) (node (lf 15637881001) (lf 14027432139) (lf 7852679267) (lf 128655746220096))) (node (node (lf 6493974569610265067656) (lf 63225878437907) (lf 16443416725) (lf 3326257)) (node (lf 3394471143134332141580) (lf 106115288604825) (lf 121510733455517) (lf 102264782405656)) (node (lf 106113677861009) (lf 47834058006599) (lf 136904835915977) (lf 113261375242286)) (node (lf 128655344107691) (lf 43435675926542) (lf 136905641320661) (lf 119860592590926))))) (node (node (node (node (node (lf 1161964990027153418) (lf 128656685744206) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 3288702989) (lf 114363102478478) (lf 991347)) (node (lf 7674638256168252833928) (lf 133603213631667) (lf 119311441748119) (lf 3178821)) (node (lf 103914386186389) (lf 1531963) (lf 1008927827197329564) (lf 123155503644696)) (node (lf 352291) (lf 127008023060679) (lf 9150666052578913616040) (lf 15369355310))) (node (node (node (lf 13490069641) (lf 14630559834) (lf 13490069641) (lf 13490069641)) (lf 26391433527334) (lf 123709085573321) (lf 66528306077753)) (node (lf 12282175639) (lf 12685090997) (lf 66526963769369) (lf 3309923)) (node (lf 88521357615247) (lf 68723839311931) (lf 15101272225) (lf 119857237147676)) (node (lf 100617059377319) (lf 13490512009) (lf 68726792478765) (lf 126456051843126))) (node (node (node (lf 112161730035853) (lf 15435874405) (lf 112161730035853) (lf 112161730035853)) (lf 62125695688745) (lf 1728595) (lf 68727262249020)) (node (lf 119309428007061) (lf 828762948696850582) (lf 9150593986187843240136) (lf 3187075)) (node (lf 53328528793617) (lf 851282596235411612) (lf 1876195) (lf 117658348077086)) (node (lf 7046832169) (lf 119860593524939) (lf 62129655578672) (lf 131953878499386))) (node (node (node (lf 13892968591) (lf 15436054630) (lf 13892968591) (lf 13892968591)) (lf 106114751766673) (lf 6241820693) (lf 3195173)) (node (lf 50031738740763) (lf 106115288719541) (lf 68725987057755) (lf 15369109520)) (node (lf 88521357598865) (lf 614467) (lf 1908841) (lf 14630469667)) (node (lf 58827831877675) (lf 15906513101) (lf 133605898215603) (lf 13825065027)))) (node (node (node (node (lf 1630345) (lf 13825441870) (lf 1630345) (lf 1630345)) (lf 11879686315) (lf 53331750412365) (lf 942183)) (node (lf 29138736029715) (lf 1482805) (lf 118761685926038) (lf 3293509)) (node (lf 121508719763613) (lf 32438948806682) (lf 1843297) (lf 131951596797976)) (node (lf 10773348927599370633250) (lf 14430101703) (lf 59380809154602) (lf 133052584837166))) (node (node (node (lf 110511187435657) (lf 131956025983066) (lf 110511187435657) (lf 110511187435657)) (lf 97318524510375) (lf 123709085573265) (lf 16712114409)) (node (lf 14429708439) (lf 16443220149) (lf 119311441764505) (lf 3309929)) (node (lf 87971601793166) (lf 68723839311925) (lf 63229100089443) (lf 128653330300956)) (node (lf 127005875314855) (lf 14564270217) (lf 110016824868412175078228012) (lf 136351656640566))) (node (node (node (lf 43433863553039) (lf 16107044965) (lf 43433863553039) (lf 43433863553039)) (lf 62126769446957) (lf 133605092925651) (lf 2040033)) (node (lf 7969714099905612644488) (lf 35737953558581) (lf 50583642456090) (lf 86871082516496)) (node (lf 53328528777241) (lf 35737953509409) (lf 1892455) (lf 15369224222)) (node (lf 12416524455) (lf 1679437) (lf 16175177937) (lf 12885450816))) (node (node (node (lf 114908697059465) (lf 133057014022256) (lf 114908697059465) (lf 114908697059465)) (lf 132504104607889) (lf 16443416787) (lf 3326245)) (node (lf 120409073901723) (lf 106115288719513) (lf 53332555767837) (lf 133050571571216)) (node (lf 123705863954577) (lf 1679561) (lf 66528037642313) (lf 16241279011)) (node (lf 90068884532266470469812234) (lf 15906480269) (lf 1099011914909499570) (lf 15435874371)))) (node (node (node (node (lf 1368215) (lf 15369683030) (lf 1368215) (lf 1368215)) (lf 12685025453) (lf 62127843434513) (lf 843831)) (node (lf 116560313385109) (lf 3825639445) (lf 53332287348821) (lf 3162443)) (node (lf 6936696433977169445004) (lf 103366643826858) (lf 53332488683552) (lf 86871887822876)) (node (lf 1482925) (lf 1646665) (lf 129207851638955) (lf 105565330604086))) (node (node (node (lf 2885902347) (lf 15033213024) (lf 2885902347) (lf 2885902347)) (lf 792729753094504590) (lf 123709085524113) (lf 136905641107641)) (node (lf 3246771085906328846344) (lf 3825655847) (lf 136903762043081) (lf 3277173)) (node (lf 18144022470681) (lf 106115557187765) (lf 133606435250403) (lf 10469998620)) (node (lf 15503581351) (lf 58829979639883) (lf 132507057627309) (lf 113262180548666))) (node (node (node (lf 10671497359) (lf 16643981413) (lf 10671497359) (lf 10671497359)) (lf 106114751783085) (lf 133055269994707) (lf 1843393)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 120410684874907) (lf 102264245534736)) (node (lf 35736342700049) (lf 35737886392352) (lf 128108608643239) (lf 133051511095326)) (node (lf 11879653513) (lf 5436448781) (lf 16174948529) (lf 123158187999296))) (node (node (node (lf 97317584773257) (lf 16241361010) (lf 97317584773257) (lf 97317584773257)) (lf 1466419) (lf 14564368533) (lf 3162411)) (node (lf 119859250970779) (lf 136901614297241) (lf 123709890978005) (lf 86871619387416)) (node (lf 123705863938201) (lf 1876173) (lf 136905372803303) (lf 102266258800686)) (node (lf 129205167055019) (lf 43985767317574) (lf 68727597867093) (lf 16643981379)))) (node (node (node (node (lf 1122313) (lf 133055269191766) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 101553310987325458780586000) (lf 8121131065)) (node (lf 47830836371475) (lf 12416622771) (lf 66526426882073) (lf 3211609)) (node (lf 8117414155484147122316) (lf 1548349) (lf 15101305049) (lf 105563585773596)) (node (lf 1368103) (lf 7047159881) (lf 129207784521898) (lf 119858981978166))) (node (node (node (lf 112710479126669) (lf 131956428636256) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 8265082710607389065360) (lf 136904835801273)) (node (lf 119307817394327) (lf 100617327796375) (lf 136903762026649) (lf 3252619)) (node (lf 18144022437905) (lf 103916399599773) (lf 827491) (lf 102265185058846)) (node (lf 3825541159) (lf 120410416455883) (lf 1974385) (lf 12483076154))) (node (node (node (lf 113810124972175) (lf 128658296356966) (lf 113810124972175) (lf 113810124972175)) (lf 97318524493969) (lf 6241853525) (lf 3326211)) (node (lf 50031738724379) (lf 35737953443865) (lf 120410617757850) (lf 117657408552976)) (node (lf 88521357631641) (lf 12953526433) (lf 127558852821158) (lf 12482723875)) (node (lf 15637749897) (lf 14832738507) (lf 64329148424243) (lf 131954281152576))) (node (node (lf 7674566190327676371080) (lf 92487031301390908245950482) (lf 1761367) (lf 3162419)) (node (lf 88521223397525) (lf 136902151184537) (lf 121510733389981) (lf 105563317338136)) (node (lf 123705863905425) (lf 56630687948871) (lf 136904835915945) (lf 117659421818926)) (node (lf 1417261) (lf 114912858300615) (lf 136905641320629) (lf 123159127523406))))) (node (node (node (node (node (lf 1171593) (lf 131955220676686) (lf 1171593) (lf 1171593)) (lf 7315267629) (lf 114363102445710) (lf 991335)) (node (lf 3422773267) (lf 102266796671155) (lf 119311441649815) (lf 3195205)) (node (lf 121506572230805) (lf 32989308665898) (lf 1008927827197264028) (lf 15369175064)) (node (lf 417827) (lf 14430052551) (lf 1925227) (lf 126455514972206))) (node (node (node (lf 11342651529) (lf 15369715802) (lf 11342651529) (lf 11342651529)) (lf 26391433527310) (lf 132505178595529) (lf 66528305946681)) (node (lf 14429659287) (lf 12416622741) (lf 103972048106303450790821912) (lf 3342691)) (node (lf 720663361889681550) (lf 68723570860085) (lf 15101206689) (lf 123155772080156)) (node (lf 11745435815) (lf 14564335817) (lf 68727060930637) (lf 128655075131446))) (node (node (node (lf 1171471) (lf 15436914790) (lf 1171471) (lf 1171471)) (lf 35737416622097) (lf 63228026183699) (lf 68727262117948)) (node (lf 119309428072601) (lf 101167352037526) (lf 9150593986187708924056) (lf 3219847)) (node (lf 53330676293663) (lf 864795044384964764) (lf 1908965) (lf 119857371365406)) (node (lf 7046897705) (lf 128656686547147) (lf 62129655382064) (lf 133053390143546))) (node (node (node (lf 113811198828687) (lf 131957099724906) (lf 113811198828687) (lf 113811198828687)) (lf 132503030833297) (lf 7852433429) (lf 3227941)) (node (lf 102815008792731) (lf 101717107974297) (lf 53332555816989) (lf 126453501706256)) (node (lf 106113677910169) (lf 680003) (lf 66528037642343) (lf 15435874339)) (node (lf 58827831894059) (lf 14027432077) (lf 134156727894226) (lf 14362001475)))) (node (node (node (node (lf 1237135) (lf 119861129461846) (lf 1237135) (lf 1237135)) (lf 12684992683) (lf 53331750412361) (lf 942167)) (node (lf 46730922074131) (lf 3825639475) (lf 118761685827734) (lf 3342661)) (node (lf 103914386137229) (lf 103916399648939) (lf 53332555800657) (lf 133051108442136)) (node (lf 1417385) (lf 15503843527) (lf 58830449360938) (lf 136351119769646))) (node (node (node (lf 900812294652559497) (lf 133055537627226) (lf 900812294652559497) (lf 900812294652559497)) (lf 96218744414351) (lf 132505178595473) (lf 16712114393)) (node (lf 118209782210711) (lf 9002857885867424759956) (lf 123709622509769) (lf 3342697)) (node (lf 87971601760398) (lf 68723839311917) (lf 106993846205060452603936802) (lf 131951865233436)) (node (lf 15503532199) (lf 15638012041) (lf 132507057873101) (lf 12214829110))) (node (node (node (lf 25840603750411) (lf 16108003440) (lf 25840603750411) (lf 25840603750411)) (lf 62126769446953) (lf 133605361361107) (lf 2040001)) (node (lf 7969822190145161576596) (lf 35737953558569) (lf 50583642390554) (lf 9663963152)) (node (lf 35736342732817) (lf 35738154893360) (lf 7047274595) (lf 126454441230366)) (node (lf 11342766217) (lf 5436448843) (lf 16175177905) (lf 113262583201856))) (node (node (node (lf 114910844559503) (lf 136355548954736) (lf 114910844559503) (lf 114910844559503)) (lf 8855301943827497320616) (lf 14295916693) (lf 3162407)) (node (lf 102265185861787) (lf 136902151184567) (lf 68725987057741) (lf 136349106503696)) (node (lf 123708011454623) (lf 1745097) (lf 66528037642281) (lf 16643981347)) (node (lf 102816082665643) (lf 8707854109071898132620) (lf 133605831098546) (lf 15704342595)))) (node (node (node (node (lf 1630359) (lf 126458199326806) (lf 1630359) (lf 1630359)) (lf 11879686285) (lf 62128917192781) (lf 712759)) (node (lf 116560313417877) (lf 7852204085) (lf 53332287348809) (lf 3244363)) (node (lf 8117288054694580748428) (lf 103366643826842) (lf 53332488618016) (lf 95667980976156)) (node (lf 1876141) (lf 5973352521) (lf 129758144512202) (lf 12214362166))) (node (node (node (lf 5033385995) (lf 15369764960) (lf 5033385995) (lf 5033385995)) (lf 96768768688270) (lf 132505178546321) (lf 16712016089)) (node (lf 3246879176145877778452) (lf 101717107957927) (lf 119311441666201) (lf 3309941)) (node (lf 18144022470673) (lf 106115557187757) (lf 128658297356515) (lf 10603487262)) (node (lf 15503646887) (lf 99739700883462732043010058) (lf 1080994218402152652) (lf 117660227125306))) (node (node (node (lf 11745239183) (lf 16644874360) (lf 11745239183) (lf 11745239183)) (lf 97318524526737) (lf 133055538430163) (lf 136355549806784)) (node (lf 1269787) (lf 35737953542169) (lf 120960977617098) (lf 105562780467216)) (node (lf 53328528744465) (lf 292766964886405152) (lf 128108608413863) (lf 136350046027806)) (node (lf 15637815465) (lf 7315628109) (lf 1085497268139327664) (lf 15369502784))) (node (node (node (lf 114910844559497) (lf 16644014200) (lf 114910844559497) (lf 114910844559497)) (lf 63225878454323) (lf 16443482325) (lf 3244331)) (node (lf 1286173) (lf 106115288703129) (lf 123709890977997) (lf 95667712540696)) (node (lf 106113677893777) (lf 125358554317000) (lf 132506789404873) (lf 105564793733166)) (node (lf 102266259734699) (lf 43985767317518) (lf 68727597867061) (lf 1015875)))) (node (node (node (node (lf 1188989886728896521) (lf 136353804124246) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 15906218125) (lf 123709085573325) (lf 8121032761)) (node (lf 10671562903) (lf 12685058227) (lf 53332287332377) (lf 3318163)) (node (lf 8117414157133615890572) (lf 35738222026805) (lf 15101305041) (lf 10469531676)) (node (lf 56628003282983) (lf 14027399367) (lf 1941613) (lf 123157516910646))) (node (node (node (lf 112711552966797) (lf 133055940280416) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622125) (lf 8855446076609906966672) (lf 1121530463204868280)) (node (lf 119309428007063) (lf 828762948696850582) (lf 123709622395033) (lf 3277175)) (node (lf 35736342749209) (lf 106115557138589) (lf 860261) (lf 105563719991326)) (node (lf 7046766631) (lf 129206509478091) (lf 62129722695729) (lf 15369453626))) (node (node (node (lf 113811198713999) (lf 131956831289446) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 7852466261) (lf 3350935)) (node (lf 32437673615379) (lf 66524816023593) (lf 1810525) (lf 119856431841296)) (node (lf 88521357631633) (lf 12953460897) (lf 1044962122311188646) (lf 12885426211)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 134706483716307) (lf 133053792796736))) (node (node (lf 7674638247921714299016) (lf 102816619602099) (lf 5973401683) (lf 3211577)) (node (lf 103914654638235) (lf 136901614182553) (lf 123709890928797) (lf 113259898847256)) (node (lf 8265006124671624741008) (lf 12027736550504451858498) (lf 9150666052579048063176) (lf 119858445107246)) (node (lf 3288703019) (lf 114912858300559) (lf 134706483601589) (lf 13825253454))))) (node (node (node (node (node (lf 1237129) (lf 133054732320846) (lf 1237129) (lf 1237129)) (lf 7315365933) (lf 113813011087502) (lf 991319)) (node (lf 5570453523) (lf 133053122248883) (lf 118211661586583) (lf 3227973)) (node (lf 103914386186381) (lf 32989308665882) (lf 995415378645057692) (lf 126454038577176)) (node (lf 811043) (lf 15503794375) (lf 59380809351242) (lf 128654538260526))) (node (node (node (lf 13490135177) (lf 126458467762266) (lf 13490135177) (lf 13490135177)) (lf 26391433494542) (lf 114912858284177) (lf 66527500640313)) (node (lf 118209782161559) (lf 16443187381) (lf 123709622509781) (lf 3178857)) (node (lf 720663361889681550) (lf 68723570860077) (lf 1013430876934635680) (lf 15369207836)) (node (lf 127005338443943) (lf 15638077641) (lf 68727060930605) (lf 131953610063926))) (node (node (node (lf 25840603766799) (lf 15704342629) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446959) (lf 102158438002440724053245970) (lf 68726725247036)) (node (lf 119309428007049) (lf 100617260679318) (lf 1794139) (lf 83572547584016)) (node (lf 18143888220177) (lf 1581121) (lf 1941733) (lf 123155906297886)) (node (lf 7046766601) (lf 128657491853515) (lf 62129386946608) (lf 136351925076026))) (node (node (node (lf 1187857) (lf 136355146301546) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 14564368595) (lf 3260709)) (node (lf 120407194837147) (lf 136901614297269) (lf 68725718605853) (lf 128652524994576)) (node (lf 123705863954585) (lf 811075) (lf 62129454243913) (lf 15704342563)) (node (lf 90067113590792198824411146) (lf 15906611405) (lf 134156727894194) (lf 14630469699)))) (node (node (node (node (lf 1368207) (lf 123159664394326) (lf 1368207) (lf 1368207)) (lf 11611234445) (lf 62128917192783) (lf 942135)) (node (lf 99516339658901) (lf 4094074931) (lf 118211594469526) (lf 3162439)) (node (lf 121506572181645) (lf 103916399583387) (lf 53332555735073) (lf 136349643374616)) (node (lf 1482921) (lf 15503909063) (lf 130307900334251) (lf 11677958190))) (node (node (node (lf 2885804043) (lf 136354072559706) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 123709085556881) (lf 16712114361)) (node (lf 14429905047) (lf 1499191) (lf 136904298930391) (lf 3244397)) (node (lf 87421510402190) (lf 68723839311901) (lf 106994141352965631956762658) (lf 133051376877596)) (node (lf 12282355879) (lf 8560262142083443769480) (lf 132507057873069) (lf 105565599039546))) (node (node (node (lf 43432789794827) (lf 16241279077) (lf 43432789794827) (lf 43432789794827)) (lf 62126769446929) (lf 133605361377491) (lf 1974497)) (node (lf 7969822186296669536392) (lf 35737953558553) (lf 50033282596890) (lf 95667175669776)) (node (lf 53328528777233) (lf 35738154893344) (lf 7047274535) (lf 128653464518686)) (node (lf 15637749927) (lf 6241755211) (lf 16175145169) (lf 117660629778496))) (node (node (node (lf 114908697043081) (lf 16107143280) (lf 114908697043081) (lf 114908697043081)) (lf 8855234388183685070992) (lf 14832836821) (lf 3211559)) (node (lf 119857371906203) (lf 101717107875993) (lf 53332555702301) (lf 9664692240)) (node (lf 88521223381137) (lf 1876169) (lf 108807456308923179341512744) (lf 1015843)) (node (lf 129204361732267) (lf 1695823) (lf 2007157) (lf 16107044931)))) (node (node (node (node (lf 1630375) (lf 128657222615126) (lf 1630375) (lf 1630375)) (lf 15906250925) (lf 62128917192777) (lf 13798705061769037660214)) (node (lf 1237015) (lf 4094074901) (lf 66526963769431) (lf 3244369)) (node (lf 8117414157133615939732) (lf 103366643761306) (lf 53332220182560) (lf 100066027552796)) (node (lf 1876149) (lf 7047094345) (lf 129758144512170) (lf 113261912113206))) (node (node (node (lf 5033517067) (lf 126458870415456) (lf 5033517067) (lf 5033517067)) (lf 96768768655502) (lf 132506252353681) (lf 16712016057)) (node (lf 3246879176145877778440) (lf 101717107957911) (lf 136903762043033) (lf 3342709)) (node (lf 35736342749213) (lf 106115557187741) (lf 133056343867619) (lf 95668115193886)) (node (lf 1384489) (lf 99740291179273090748661770) (lf 1080994218402152620) (lf 119859250413626))) (node (node (node (lf 13892722831) (lf 1015909) (lf 13892722831) (lf 13892722831)) (lf 132503030849709) (lf 133055538446547) (lf 3162371)) (node (lf 32437673631771) (lf 66524816023605) (lf 120960977617050) (lf 9664225296)) (node (lf 53330676293657) (lf 12953559225) (lf 127008828350631) (lf 10604216350)) (node (lf 12416524425) (lf 7315496973) (lf 1990771) (lf 126456722931776))) (node (node (lf 114910844690577) (lf 63225878470707) (lf 14832803989) (lf 3326251)) (node (lf 3394471143134332141588) (lf 136901614280857) (lf 123709890977949) (lf 100065759117336)) (node (lf 123705863938193) (lf 1630279) (lf 132506789404841) (lf 11677491246)) (node (lf 128654538801323) (lf 43985767284750) (lf 112434528969722038816768052) (lf 117661569302606)))) (node (node (node (node (lf 10268844169) (lf 14362312790) (lf 10268844169) (lf 10268844169)) (lf 8707709976289488486540) (lf 132505178595533) (lf 8120901689)) (node (lf 100615985504407) (lf 12148170901) (lf 66526963769417) (lf 3162467)) (node (lf 1302559) (lf 35738222026797) (lf 15101304993) (lf 113260167282716)) (node (lf 56628540203047) (lf 14564270279) (lf 68727060930667) (lf 12214640694))) (node (node (node (lf 94568470151309) (lf 136354475212896) (lf 94568470151309) (lf 94568470151309)) (lf 62125695688749) (lf 8855446076609906933904) (lf 68726792364093)) (node (lf 101715094446217) (lf 101167352135846) (lf 136904298930329) (lf 3309943)) (node (lf 53328528793625) (lf 106115557073053) (lf 893029) (lf 10603749406)) (node (lf 3825606697) (lf 129207314784459) (lf 62129454063665) (lf 126456320278586))) (node (node (node (lf 11745353871) (lf 133056342933606) (lf 11745353871) (lf 11745353871)) (lf 106114751783057) (lf 5973385237) (lf 3293449)) (node (lf 50029859659795) (lf 66524816023577) (lf 53332555817045) (lf 123154966773776)) (node (lf 106113677910173) (lf 869298094524989600) (lf 127558852591782) (lf 13825064995)) (node (lf 1400875) (lf 13758980237) (lf 134706483716275) (lf 136352327729216))) (node (node (lf 7674638256168252850316) (lf 133602945179827) (lf 5973401671) (lf 3277117)) (node (lf 121506840682651) (lf 9150449853405433594024) (lf 123709890863261) (lf 117657945423896)) (node (lf 8265006124671490523280) (lf 127007486189767) (lf 8855486620552901755048) (lf 123156980039726)) (node (lf 4094009387) (lf 114363102478534) (lf 1103514964915290292) (lf 15369617486))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dfa43bc44f0911 0x16aa43cc6df0492 0x93c3ba487b8a7e 0x91c36a487d8492) (w 0xfca43ec87d0d9e 0xe941ba487f881e 0x220e052848c9103 0x1c1a442c24506a5)) (q (w 0x128c38548878946 0x100a444c86d1076 0x221c41b488b8842 0x35418a488790c2) (w 0x223e07187b8911b 0x1562448c3a50989 0x3424648938a66 0x123a44bc405112b))) (q (q (w 0x12d41ba4899814a 0x227616f83529137 0x1b9244fc1450a2d 0x1b2a450c85d0832) (w 0x1012451c7510832 0x3420348a5801e 0x22a61e084d4914f 0x160a455c2c90581)) (q (w 0xf6444048ad839e 0xdd2458c405115f 0x100a459c421084e 0x1aec35748b58022) (w 0x16ae1b485ab0d0e 0xb0245bc1f30471 0x6bc16248b98506 0x22f620485169177)))) (q (q (q (w 0xd4a45fc4090b8d 0xc8439648c1848e 0xd3c19087229187 0x1cdc0f9873a918b) (w 0x10640aa8516918f 0x181430388149193 0x2184308881c9197 0x181c3bd48cb9196)) (q (w 0x18543d548cd8f1a 0x18243cc48cf8c0e 0x101a468c8cf103a 0x18243d148b19162) (w 0x184c43048d38c0a 0xafa469c8d30f56 0x23560d5855f03b2 0x1b7a46bc1e50449))) (q (q (w 0x145a46cc1450282 0x189c2e348db892e 0x157a313c3530a2e 0x10ac20248dd8366) (w 0x23860b5812c91bf 0x9ec33086c30cf5 0x2b4097427b8316 0x122c23885e48cf7)) (q (w 0xc8c1a648e38896 0x239e153860091cb 0x190a474c2470445 0x2232475c5f5064a) (w 0xa6c142488d8636 0x23be191834e91db 0x22ba0b6c16d0259 0x6c42ad48f188ce))))) (q (q (q (q (w 0x23d617a819891e7 0x4a247bc0a10259 0xbbc06448f98142 0xda432e868c91f7) (w 0xe241ff48fd8cd6 0x23d617c88f491ff 0xdd244dc4ab1135 0x9cc1834901883a)) (q (w 0x207c30388749207 0x20243048796920b 0x1f3c30a8792920f 0x1ce430a87429213) (w 0x1e64168881c9217 0x18543d6490d8f9e 0x24460d882c6921f 0x1e743cc84970f55))) (q (q (w 0x1f4c168883e9227 0x1b1433149158f3a 0x20fa48bc18b0cfa 0x66248cc80f0c0e) (w 0x204c0cc491b84a6 0x247e3418368923b 0x1f1a490c8590331 0x1d52491c7b50c0e)) (q (w 0x2342492c7430c0e 0x1d5225fc4b1097e 0x19aa493c7390c12 0x1a3432ec18b0cba) (w 0x179a149c3690526 0x24a62a1866b8a92 0x1662495c1f30461 0x180c3ee492d83e6)))) (q (q (q (w 0x18243ef492f8fbe 0x182441f49318f26 0x18343ee49338f3a 0x14cc2cb49358f9e) (w 0x218c2b9886e926f 0x69c2bb855e9273 0x11dc08880949277 0x181c409493d8552)) (q (w 0x40c04a493f90aa 0x250e0d8855e9283 0x1cca4a2c1b10471 0x1ca24a3c3230642) (w 0x1e3a4a4c7bf0642 0xb824a5c715065e 0x25364298917922e 0x253e3a9852b0e9d))) (q (q (w 0x4524a8c29f0129 0x15242f2495389f6 0x182c40d49558a86 0x9f418949578c22) (w 0xf6422049598666 0x101420383a512b7 0x1dec24b878c92bb 0x2104273882092bf)) (q (w 0xdc422049618e4a 0xe34202496386da 0x259e197834e92cb 0x25a619481e50611) (w 0x162213bc277060d 0x56c094496b8b3e 0xbfa4b7c0a112db 0x624b8c18d0326)))))) (q (q (q (q (q (w 0x167c32049738716 0x25de0ec83ae92eb 0xc524bcc4090809 0x8a24bdc29b0546) (w 0x1b0c32b497d83ca 0x25fe0c580030cc2 0x260607580530db9 0x260e3ab85f10ea9)) (q (w 0xa4c2c2730579 0x191a32bc6590cae 0x5420246598b3e 0x262610581f8930f) (w 0x1c3a4c5c31b069d 0x1e324c6c2cf05a2 0xdd24c7c7c703ca 0x67c1144991884a))) (q (q (w 0x265626e86409327 0x14da4cbc59d0c8d 0x18409645378a86 0x266e1e084069333) (w 0x8e24cec2d106a5 0xc841a7499f83be 0x7240e989729343 0x268e20c85c692e7)) (q (w 0x8924d2c2d10e79 0x16742e249a7808a 0x26ae0cf82269353 0x26b610682130469) (w 0x14624d7c1c90469 0x1b0c34c45198832 0x1b0c34946998d06 0xda41da86830d27)))) (q (q (q (w 0x1e2412286e8876b 0x26ce11082471363 0x17124d8c87d1361 0xb4c3ef49b590fa) (w 0x184009812e936f 0x26ee22784da9373 0x4a24dec59f0b89 0xe2420349bf8a46)) (q (w 0x270e27a84d89383 0x13524e2c4f506e9 0xca438d49c789ea 0x272e00b848e9393) (w 0x11bc1ba49cd8026 0x274603087cc939f 0x12324e9c5250259 0xe7c24549d5802e))) (q (q (w 0x27660c9827093af 0x12324edc4a70919 0x12b41ba48f191e2 0xe2c24749dd894e) (w 0x278630287d693bf 0x135a4f1c18d0601 0x11a41ba49e587b6 0x27a627989c493cf)) (q (w 0x170a4f5c64b0fbd 0x14a42c349ed8aca 0x27c62cf85c093df 0x101a480c4231201) (w 0xa0c16349f380ca 0x27de2b285c693eb 0x62a4fcc2830631 0x104c2e248fd91fa))))) (q (q (q (q (w 0x27f6273864693f7 0x141229ac5430a69 0x145a281c50306e2 0x113c24545058832) (w 0x280644d888293ff 0x135c501c4750bc9 0xc841a84a05889a 0x28261e083fe940f)) (q (w 0x1b424ebc9d7091d 0x279426d4a0b808e 0x283614185ec93cb 0x157a507c323060d) (w 0x1352508c3a7073a 0x103c1fa4a13878a 0x161e2cf8586942b 0xdd250bc0e30999))) (q (q (w 0x133225cc4bd0972 0x163225ec3b301b2 0xaac1894a198766 0x104428b4a1b8542) (w 0xdd422483c2943b 0x20c002807e943f 0x288e1c4848e9443 0x8e2512c4e30999)) (q (w 0x22d41ff49af935e 0x289e3028784916b 0x16c514c1630259 0x222a516c09d1457) (w 0xa0c2f34a2f8776 0x28ce054812e9463 0x28d62b384170b81 0x1df251bc0e70255)))) (q (q (q (w 0x16bc2c14a39889e 0x28ee2fe85f90332 0xfd251ec40f0b81 0x29060248a3f8822) (w 0x145a521c31b062d 0x159451e4a45827e 0x29262bb855a948f 0x103428b4a4b8356)) (q (w 0x293e2518512949b 0x1bd2528c4e30a25 0x138c3204a53827e 0x295e278851294ab) (w 0xb1252cc4e30f1d 0xda252dc1a905de 0x7c064468d8d1a 0x16e40d68a4894bb))) (q (q (w 0x5c2ad4a498332 0x28ec530c55914bf 0x17942fe8a49031a 0xd3a51dc3710a66) (w 0x298e1918a4982ae 0x1452532c6510ee9 0x138c2884a678812 0x29ae308878494d3)) (q (w 0x1702536c64b0efd 0x2bc2454a6f8812 0x184c3c687710952 0x542454a718c0a) (w 0x29c43c24a738912 0x29d6513878c94e3 0x1dea53bc1570a25 0x29c65388a7994d6))))))) (q (q (q (q (q (q (w 0x1cdc53dc0e3141d 0x29fe3258a7494fb 0x1b3a540c4090a21 0x18443bd4a8380a6) (w 0x277c1c588a6950b 0x2a1e324895e914f 0x1e32523ca470f19 0x17bc52a4a898c0a)) (q (w 0x2a2e0a2834e94ab 0x1dca546c31103e9 0x28ec5384a8f8626 0x17bc3204a3b8f06) (w 0x1e14309877094e3 0x1b3c02d87369523 0x1bd452287369527 0x123c24884b7015a))) (q (q (w 0x541624a458912 0x291454bc017152b 0x291c3bc840f05e2 0x22d454287790f0a) (w 0x1e0c548827f0332 0x17a2522c7850f12 0xf742ce8a4514e2 0x138c2d685b107c6)) (q (w 0x1e0c51d83750f1e 0x291e20785c4948b 0x170254cc4910a21 0x12442894a9b8ac6) (w 0x291453f877e953b 0x2a7e00982c0948b 0x13543be4aa1857e 0xdd41f383dd148a)))) (q (q (q (w 0x2982522c7831476 0x6643008aa38af6 0x14cc2f285ed0542 0x28ec1ba85b1148a) (w 0xc8c1824a3b8f06 0x1dcc32681df0eea 0x9cc2f182830b36 0x38c2654a459476)) (q (w 0xc6c1918a8e954b 0x29542f3858f0c8e 0x2a44522864d0eea 0x163e2ce878f09c6) (w 0x28f43bc8a6f1169 0x1e242c7878d0aca 0x163e3bf87850b3a 0x2a12522c4e31501))) (q (q (w 0x163c2d683750896 0x163e3c28a3b0f06 0x295636781430e6d 0x1e3c547c4e30991) (w 0x28ec221858f0762 0x113c542458f8efe 0x1e1451d858f0efa 0x2754163458f8c96)) (q (w 0x1a7c36186829523 0x163c544468386d2 0xec4264458f8f0a 0x2aa60e882c4954f) (w 0x1442555c2e9057d 0xec42cd4aad881e 0xdc42dc84c90422 0xdd42d88198955f))))) (q (q (q (q (w 0x166a558c46b0bf6 0x6ac2ad4ab383ea 0x179a55bc57b156b 0x2ac255cc5fb04fe) (w 0x14cc51d87831546 0xe3c2ac4aa38b1e 0x1de420785c10ac6 0x11441ee83e311fe)) (q (w 0x14cc2ce878306ea 0x138c5578a3b0b1e 0x28ec2218783098e 0x2abe3c4858f0a66) (w 0x16c42cd8a8d09b1 0x11341ba83dd07ce 0x179c3be8a8d8a66 0x163c2998aa3155e))) (q (q (w 0x29b43c18a3b0f1e 0x1a1e34383689547 0x2abe0c6858314c1 0x1582558c38d0ac1) (w 0x28ea456c559115a 0x22b41c784c708a2 0x2a8c2c787830a66 0xdc455785b89577)) (q (w 0x163c3c185331576 0x160c52f4abb9546 0x2a342f38601031e 0x22b455d877d089a) (w 0x14cc51d87831546 0x22942b04a8d8b1e 0x2aca551c533071a 0x15dc0cc82810786)))) (q (q (q (w 0x2912559c53314c2 0x193c551877f12be 0x179c3248ab30f1e 0x1134225846b0efa) (w 0x2a342d785ad06ea 0x163c2998a3b0f06 0x28ee06a84ca8b1f 0x29ca522c2ed0589)) (q (w 0x145a546c40f1532 0x103c5344a9982ae 0x2a8e1de88a694d3 0x1cda559c4e30a29) (w 0x29a43bc4a5394a6 0x1e3c53984910f12 0x29a63c183751546 0x13744538a8d0ef1))) (q (q (w 0x29a43be83bf09aa 0x29b43c4878306ea 0x29b631982c094d3 0x1b3a546c0e30615) (w 0x1ea551c77502b2 0x29a453c4abb803e 0x271e1df89c694d3 0xb0255ec1cf0afd)) (q (w 0x17a255fc2f30146 0x1312560c5fb04fe 0x2b0e244848f014e 0x1352345c68b06d1) (w 0xa843004ac5877e 0x29d2563c5e50bda 0x2a4a534c64914d2 0x4b2549c14502b2)))))) (q (q (q (q (q (w 0x2b2e0558ac980a6 0x5140ac87370d9e 0x29a453a4acd8262 0x29d602483f494d3) (w 0x29ca34cc69906d1 0x9ac3674acf8952 0x2b460a281430eea 0x29a65348acf14f1)) (q (w 0x29ca53cc0db0999 0x340954acf894e 0x2b560728ad38252 0x18456bc0a90259) (w 0x2b6e04e899895b3 0x2a2256ec3c30b29 0x29ca534c78514d2 0xf044534a8988e2))) (q (q (w 0x2b7e2378a72914f 0x135c1888aaf03e9 0x17e4456838d0786 0x17b42f2837108ea) (w 0xc3410681f488eb 0x1e0c3278474955f 0x11d43258ac688eb 0x24dc29985950f06)) (q (w 0x233223ac58f14d2 0x17942fc847114e6 0x2b8e1c4848895c3 0x2b86534853315c1) (w 0x1e0c456837710fd 0x2982572c7790f12 0x18ae2f28ae50c56 0xef43158649158d)))) (q (q (q (w 0x11d43bf8ae106ea 0x14cc2ca83b10f06 0xd3a23ac58f14d2 0x5c163462b85be) (w 0x2b861bb83f694d3 0x17fa572c2cf06a5 0x152447345ff8a92 0x18062a4860091cf)) (q (w 0x15fa2bec5450af9 0x15142c1457f8a8a 0x16e62a385b88b07 0x16da2dac5470b69) (w 0x15142c045b78a8e 0x26c61a389b08b03 0x15ba0f4c18303d1 0xd841be456f8a7a))) (q (q (w 0xee61b183b886fb 0x7aa1dbc363076d 0x14f42b841eb8306 0x17de2a085f68ae3) (w 0x111a2d4c53f0b51 0x60c0f3444786ca 0x6860c081a083cf 0x14b2297c1870a5d)) (q (w 0x61c298452d830e 0x296e0518a5a8a63 0x253213dc18504f5 0x196c001494d8eda) (w 0x196e330818a8007 0x62a330c6630315 0x199c0c546638cca 0x62e334818a8ccb))))) (q (q (q (q (w 0xda2333c68506d1 0x1af430b43698d12 0x1a1635c86168cd3 0x185a344c6bf0c2d) (w 0x1b0c34f46178d82 0x1a3e361868e8d3f 0x19ca336c6c30cd9 0x1b1435046738d86)) (q (w 0x198636286608d43 0x198a333c6c50ccd 0x1aec34346638d76 0x199635886648d0f) (w 0x197a1b4c6b106d1 0x1a74345465f8d3a 0x19c634086708d17 0x19e233bc6810ced))) (q (q (w 0x1a0400146798d02 0x14be1b3852e8007 0x14c2296c3670a59 0x14ec297453186ce) (w 0x14b629d852c8a5f 0x14e2298c53b0a61 0x50c50e45398a86 0xe3432588ac8d03)) (q (w 0xdd422683c30c9e 0x1ac60da82848d3b 0x22b435cc38f08a1 0xdc41df864f0c96) (w 0x165423a87830d3a 0x1a7653f858f0a66 0xb1a35dc2b711d9 0xecc26446bd801e)))) (q (q (q (w 0xc5410681f68d7f 0x223426546c18632 0x1b1619183508d87 0x280a573c3b3099d) (w 0x11ac2f64a0388d2 0xecc2c34ae98bce 0x2bb62c3878895d7 0x252c3234aef8f0e)) (q (w 0x167c26e84fd15e3 0x193c5764af38f1e 0x1dca576c7870f1e 0x1dc450680ad14fa) (w 0x14a457482730c12 0xecc466848b15da 0x192c3c68a130efa 0x1e243bc8af30f1e))) (q (q (w 0xdd432987750c9e 0x1dce34e87870f06 0x233253ec5290b0d 0x2bce3258aed8896) (w 0x1dcc57ac4a71199 0x192c3c1837515e6 0x2bce196865c8ee7 0x2bd43258ae31199)) (q (w 0xe342034af58c96 0x1dcc5768af495ef 0x192c3c1837514fe 0x2bb619489fc8ee7) (w 0x26d257ac4e70979 0x27ea4dac409085e 0x2bc24fdc6cf10fa 0x27ea578c4dd09fe)))))))) (q (q (q (q (q (q (q (w 0x252c4fe49fb82ee 0x149c4fd894b8e2a 0x1e242cf89b515e2 0x1dcc329864f0eea) (w 0x23324dac69d0f0e 0x27ee20e83db11fe 0x22724a5c94b0ee9 0x5cc0bb86f510fa)) (q (w 0x4c43c687751296 0x1e242cf89fb0a4e 0x1074329864f0c96 0x1dcc53f89b50ef2) (w 0xb124a5c69d0f0e 0x7642c149b5836a 0x27f60da82c693f7 0x1de2578c52915d5))) (q (q (w 0x2be61d883b311fe 0x1e0c1c78a7d1159 0x148457c864b0f12 0x233434e878714fe) (w 0x17a24a5c94b0c96 0x193c4a54a7f8886 0x9cc455494b8f1e 0x2b1c1d889ee9157)) (q (w 0x167c466844f09aa 0x1e0c327878f0f12 0x13d41b8869d0f0e 0x192c3b9894b0efa) (w 0x1dce1c7848e8d3b 0x19124a5c0db0995 0x180c3c64af9865e 0x16e257ec78b15f7)))) (q (q (q (w 0x2c062cd8aff8422 0xb7c1aa4b038b2a 0x2c1e34586aa960b 0x101a584c2c906a5) (w 0x22d24e9c9d3002a 0x59c47b4b0b89a6 0x2c3e055812c961b 0x23f2588c3b307e5)) (q (w 0xd4a2d3c5a70b4a 0x1dea589c2df02a6 0xf045814b158c1a 0x2c5e221848a9607) (w 0x2c6606c84e70995 0x123a58dc0930239 0x1a642234b1d8022 0x1a665538594888f))) (q (q (w 0x1afa58fc5350bc9 0x2c8e3c38b218886 0x1322592c0a10915 0x110c34c4b278886) (w 0x122234cc4750a66 0x16a2594c3770886 0x4c428a45a98d5e 0x2cb622184ca9657)) (q (w 0x19443ba8acd0a25 0x2cc61c18558965f 0x1582599c2e50581 0x14cc59ac38f036a) (w 0x2ce61be83f2966f 0x2c8a441c38f1105 0x1dc4053848b166e 0x1bd430286090f0a))))) (q (q (q (q (w 0x1e34248895f0946 0x2ab4591cafb0f16 0x2cee2998ac6966f 0x2cdc3c48b2f1199) (w 0x14cc2ca4b239646 0x2cde053848c965f 0x145a59ec3830abd 0x29645914b3f8262)) (q (w 0xf441e783f294b3 0xdd422684749647 0x39c26b4b418f06 0x2d16029812a9687) (w 0x16525a1cb430e6d 0x22625a3c5ad077e 0xc41dc4b49871e 0x1ea018c3f707e6))) (q (q (w 0x2945294b4b87be 0x2bc3b94a538156 0x1e2c5a7c44f169b 0x182430187850ee2) (w 0x1df4466878d0c0a 0x113c5394a5994b2 0x1ab632e86ac96a3 0x12225a9c3bf1681)) (q (w 0xa40ee4b558706 0x8441b585b896af 0x14cc597859b0b1e 0x2d6e1c3856096b3) (w 0xe1c4fd4b5d836a 0x2a42b0855b058a 0x2d7e207851693f7 0x2a825b0c2c9069d)))) (q (q (q (w 0xaac3004b6391ce 0x2cbc1ed8adc96cb 0xe3c2464b678a66 0xc5c14e828696d3) (w 0xec443f4b6b8632 0x2dbe06a890296db 0x23925b8c4d70bd2 0x19125b9c24d05ba)) (q (w 0x9341a64b758c4a 0x17d42f985a705ba 0x16e22f9c6470c8a 0x2dde2cd859503e2) (w 0x1dc41c180af0919 0x1e3430286090f0a 0x233457e869d095a 0x296652c877f15fb))) (q (q (w 0xafa5bcc3b109b1 0xecc1fa4b7b8506 0x1ade32e86b696fb 0x1c525bfc4f10a29) (w 0x192452c4b8181ce 0x2e16306878a9707 0x2e1e27d84f906e9 0x2bfa5c4c0e715a5)) (q (w 0x2bfe2ca859b07ce 0x2e2e331867503d1 0x12445c6c0ab16d1 0x18d42af4b8f8a2e) (w 0x2e3e5c787369723 0x1e125c9c0ab0919 0x103c5c78b958c16 0x2e0e3c58b830f12)))))) (q (q (q (q (q (w 0x4c45c7ca530251 0x4b40a78a82972f 0x2e5c07380ab0e2a 0x2a0e39b8b830262) (w 0x1dea5c1c40f0a29 0x2a0e3bf8b851506 0x4c43bd8b8f0e6d 0xc4349891e971f)) (q (w 0x2e5e1c2848c8063 0x15c2541ca830ef9 0x5745a24b07960e 0x1140954b4581ce) (w 0xb1414d82889733 0x2e760da8b9b858e 0x124428b4b9f8152 0x2e8e32487889743))) (q (q (w 0x1145704ba5881e 0xdd2570c12f091a 0x7d25d3c4b30952 0x2ea62ca859b0b62) (w 0x15625d5c491113d 0x15e45984bad8af2 0x2ebe0578b689663 0x1dec3c5860f0ee2)) (q (w 0x1dd4207860d1756 0x1e2c324864d0f12 0x2a0e52c8a830efe 0x2eae27484930a21) (w 0x12ee26084bb06e9 0x13063c58a831729 0x220623783e11101 0x1442229c45309a9)))) (q (q (q (w 0xa1c1894a83974a 0x196c33981e6972b 0x13043258a5883cf 0x2ec656685148983) (w 0x19343c48775081e 0x2e143bd8bb38c92 0x13043c784e314b2 0x56428a44c18efe)) (q (w 0x2ed601480d0970b 0x130652c864b0981 0x1e245dbc40f13e1 0x14cc5304bb98ae6) (w 0x29b653685e69777 0x296424884e31505 0x1dec25984751472 0x18d45dd87850c22))) (q (q (w 0x1a6251cca590982 0x1e3c27185790b1e 0x11d41d084888b1f 0x138c5d98a588d33) (w 0x1e145428bb38f1e 0x163e2608a590b1e 0x224c5ac837716d9 0x2ec43bd86110f0a)) (q (w 0x19343c48775081e 0x2964271858f0c92 0x1a622c7c78f0982 0x2d4c5ac4699889e) (w 0x18443c285730af2 0x1e1234cc6990ef6 0x2d443bd86111776 0x28e42c7877d0d32))))) (q (q (q (q (w 0x13043bf8a590f1e 0x2ab423f887e8b1f 0x2ecc3bd86490f12 0xecc52c878f09c6) (w 0x1a662c7877f0f0e 0x1dfc52c84911505 0x4fc5d28ba09473 0x135c37a80e70e6e)) (q (w 0x14ba541c44f096e 0x103c54d46838d06 0x1e1c2cf877f1537 0x28c4da4b538b1e) (w 0x2db61d8858696b3 0xafa5d2c78709aa 0x14a45d285e3036a 0x1dc45a9863914c2))) (q (q (w 0x1dec30887850c2a 0x137427887151506 0x163c34c877d1472 0x2e8c52c84c10efe) (w 0x1e2251cca590f1e 0x1dd2541c57313e2 0xdd25a9c64d1762 0x126454c4ba587c2)) (q (w 0xbcc17686f50eea 0x29642b18bb89533 0xa0c18a4bb18f0a 0x2a6654c8a589767) (w 0x21fc1bb81b50abd 0x1dc44ca84d50762 0x1dec30887850c2a 0x26562f787870b3e)))) (q (q (q (w 0x18f44ca85dd14c1 0x2ec43c2840f1532 0x1dec30886150ee2 0x1e3c52c84c116a2) (w 0x28e452c8ba30f0e 0x1dfc2c786990efa 0x17ec14085e88983 0x1a6601c80788b1f)) (q (w 0x2a824cac4510bc9 0x14cc5984a398506 0x296432584c09533 0x29660ae812a8983) (w 0x2c0c57f837108a5 0x1cdc5c08b8e9663 0x15625c0c13f0296 0x294c0964b8f8712))) (q (q (w 0x55439b86cf00b6 0x29445d1c131027e 0x2c5424884b70dea 0x4aa5d8c4c10ef2) (w 0x1c5436780e700b6 0x4fc0a581550e6e 0xdc1da405b8262 0x2ee623388a8876b)) (q (w 0x2ef637a8ba30a25 0x1b3a5d8cbb10f15 0x56438a8737168a 0x1df42898151028a) (w 0x19343c787751762 0x7d25d8c77f0922 0xe2c44b4bbf8422 0x12340098560912f))))))) (q (q (q (q (q (q (w 0x2a0a5e1c3891783 0x15c2014a838ac6 0x2f1e5338896978b 0x13043bc8acd0efe) (w 0x19343ba8bb10efe 0x2ec65498964959b 0x2b363c58acd1629 0x1362598c3c11661)) (q (w 0x226c5de4bc9970e 0x2f2e529848c977b 0x2bea5dcc46f1771 0x1dd2566c78b159a) (w 0x2c2c26c4afb9762 0x2292585c3c11152 0x17c43224bb18712 0x294c221848e979b))) (q (q (w 0x294e1ff83b10992 0xffc1dd889b1795 0x11ec5c086f50f06 0x92c126865c9703) (w 0x2f3e146827a9797 0xe345e8c0570809 0x2f56030812e97a7 0x2e8c44b84b70de9)) (q (w 0x1a2c35a85f69747 0x2f5e1c5848c8d6b 0x1de25ecc4b7014e 0x28aa5edc4c11746) (w 0x55c39b86f5013e 0x28ae3268775028a 0x1de451586150ee1 0x2f6c3bd878d0982)))) (q (q (q (w 0x144420484190d9e 0x1e343c4877f0a26 0x2f761ed89ce97b7 0x144c288840914a5) (w 0x1dfc26087790712 0x144c5408b8097bf 0x1dfc1c48bdf0efa 0x186446684c10ef2)) (q (w 0x113c4534b8197b6 0x2f6c5c08a2697bf 0x225c2048b529703 0x18540da877096a7) (w 0x2f6e299838d0ac2 0x28ae515864d1545 0xec45e24be18a2a 0x1a2c351852f0b0e))) (q (q (w 0x102420c84150d9e 0x175c3bb878117c2 0x12542a586150ee2 0x12445a9877b0926) (w 0x1e1c3c784c10ef2 0x2d4c3bd878917b6 0x13043bc84910f1a 0x1ade35b85f696a7)) (q (w 0xa6614c845d0d69 0x1792515ca2b178d 0x19025e2c44b0bf2 0x1dea14cc6470532) (w 0x184c30887711456 0x28ae3c2878d0922 0x2f1e21383810809 0x10845a04bdb80ae))))) (q (q (q (q (w 0xf0402b8bdb0806 0x1de45a98a2a9683 0x2e04566877f0982 0x1dc41c48b369457) (w 0x1bd430286090f0a 0x124430c895f0946 0x1dfc5c084c10ef2 0xef44454a2b9456)) (q (w 0x2f6c02b83751117 0x144c3bf4b538f06 0x11d424083fe9703 0x119c23a4bdb877a) (w 0x2f861de83fe88eb 0x1e324c8c41f1321 0x23fa5f1ca2b0c92 0x2c9c5114be5878e))) (q (q (w 0xec41dd80a50efa 0x294c3be4be791fe 0x2b1c2898481089e 0x2f6c2628be70a6a) (w 0x1dfc3c1836b06e2 0x18642608779159a 0x1e0c5de849117c6 0x124426087790efe)) (q (w 0x294e248877f1502 0x130a5c0c4911701 0x194457d4bbd8752 0x11d42614afb8efe) (w 0x10145498a6488eb 0x119c58f4a65873e 0x2994261847508e2 0x13043bc8b8115f6)))) (q (q (q (w 0x18645158acd0efe 0x12445408a5317c6 0x112c4c844758efe 0x289c3c18ae3112e) (w 0xa12513c4c10ef2 0x28b439b4a53853a 0x5640a286f50d9e 0x144c328877502ae)) (q (w 0x18644af84c10ef2 0x2b343bf8475144e 0x279a23acbe31456 0x9cc2f349e787b6) (w 0x158c5378bb0944f 0x28ae1c48b8f0ac2 0x2bbc2c48a350769 0x13043bb87810a56))) (q (q (w 0xed63c387890b3e 0x1e343c28573171d 0x2c2a516c6030c16 0x138c3be84dd117a) (w 0x13043bc877f08ea 0x167c515878494cb 0x29943c38539076a 0x13b427484c10ef2)) (q (w 0x1e2c3bf847509c6 0x2ea45814a2b8f12 0x101c0068b690a6e 0xf0426c80e90716) (w 0xed45e1878494cb 0x28ac2488a650a72 0x1c5427684e909ba 0x1e3c271877d09e2)))))) (q (q (q (q (q (w 0x13043bc877f08ea 0x15c57b4a2b8f16 0x2cc4229853712c6 0x2c52229cb0b0782) (w 0x1dfa515c78b1456 0x137458584090a2e 0x29be260877908ea 0x10941ba8449150e)) (q (w 0x1e0c58588a9083e 0x11d4271877d09ba 0x22a626087790efe 0x13043bc8a2d0ef5) (w 0x1e3c45485390c1a 0x145a454c78b1456 0x277c006897992f2 0x2d4422784910716))) (q (q (w 0x1df445484c10ef2 0x1dfc23a878f09c6 0x138c537877c9457 0x28b63bf84750f1e) (w 0x22d2537c1b51561 0x14a42c383b1117a 0x18543c2877114de 0x1de43bf878f0c22)) (q (w 0x1e24515877b0982 0x157a516ca2d0f0e 0x1dc4540c1b5071a 0x233430a8a2d0ae6) (w 0x13043bc8a2b0ef6 0x28b6515877b14d6 0xe340da8a830abd 0x1dc453785330f0e)))) (q (q (q (w 0x1de430886150f0a 0x28b4286895f0982 0x1e3c4548a2b0ef6 0x1152454c4750efe) (w 0xea44564a2b88ce 0x4c2464a2d8ab2 0x2a0e1bf8bac94d7 0xdd2543c5050d9d)) (q (w 0x113402b8a2f178e 0x2e8c3bd4a938f06 0x2b36301860d0f1a 0x1e343bd84b71785) (w 0x1cda3c6c6030c1a 0x2992577c143146e 0x22a2229c4531772 0x13043bc877f159a))) (q (q (w 0x2d4c52a4a658f16 0xf0422984d901ce 0x14e43c644538efe 0x13c438a84dd08a6) (w 0x1df4454805b0dea 0x1de43bf847509c6 0x1e363c7878b0982 0x2a8e21686511545)) (q (w 0x114c3c683b50f09 0x13043bc8a651546 0x13b427488a909ba 0x13c438a84e30efa) (w 0x1e2c3bf84750f1e 0x15c0308a54876b 0x1dd432688cc88a7 0x1cdc1fd81451402))))) (q (q (q (q (w 0x2a4c5a28a2f09aa 0x259402d86f50f06 0x1cdc0a186cf08a6 0x22a42298131146e) (w 0x13742788715076a 0x11d43c784e30efa 0x16e26087790efe 0x114c202838b1509)) (q (w 0x13043bc877f1152 0x94237ac05b0f0a 0x15a434681fd0cf2 0x17042e28a350b16) (w 0xec40738737028a 0x167c22684d509ae 0x1084213878706ea 0x1e043c186cf1682))) (q (q (w 0x13b4274850f0eee 0x13c438a83b51152 0x138c3be84c10ef2 0x11d426e877f0f1e) (w 0x9460988aee83fb 0x9443c481fd0de9 0x13c438a88a908a6 0x11d43c784e30efa)) (q (w 0x1e1426087790efe 0x2b445a1405b80b6 0x2c1ba8081089a 0x100c20283bb0702) (w 0x4c43c1805b085a 0xed422982510d9e 0x1c54260877909ba 0x1e3c271877d09e2)))) (q (q (q (w 0x16e3bf88a908ea 0x16e02d864b15f9 0x171a0feca570e29 0x5d45434251881e) (w 0x4b20fec1fd0262 0x77c2c443b5813e 0xea40ea8582884f 0x11d61ef804088a7)) (q (w 0x22b2260c4190a29 0x6cc29a46798a66 0x4ba367c1f3046e 0x244c28946f58156) (w 0x145420484050716 0x19243ce87ad09e2 0x13c43d647798c9e 0x1b440ae87170f03))) (q (q (w 0x138c3d647838822 0x23441c488d28f0b 0xf4c22f82928f0f 0x3e407b81bf0406) (w 0x14c04e812c8407 0x55c36887390dee 0xa4e0988159028a 0x16742cf85990f49)) (q (w 0xf4e2e283f50762 0xf4c22fc1df0449 0x1e36258848c87a7 0x1b44454c41307a5) (w 0x14c3cb877110fa 0x4b4022806100be 0x193c3d38653013a 0x1e9c4d988a8945f))))))))) (q (q (q (q (q (q (q (q (w 0x194c32787930f5a 0x1e4a454c6d10ee2 0x92412287a70ca2 0xfdc23f8516946b) (w 0x1e9a532c29314ab 0x29943c9865107a6 0x104451a87ad0f3a 0x1dc436888a90f3a)) (q (w 0x18402f80530f2e 0x281c3c843d3808a 0x295c38b48a98e2e 0xa4c28b4a6582ba) (w 0x17c3b84a858822 0x2a4e16f87aa950f 0x1b42551c2470c4d 0x28bc02986f71626))) (q (q (w 0x192c3d587ad0246 0x1e4c32787a7048e 0x26fc2464a2f8ca6 0x1e64517800d0022) (w 0x28437b49bf87a6 0x124459f8128945f 0xf4c3cc800d091a 0x1843cb84110022)) (q (w 0x14c36889bf0f3a 0x28d420889f6959b 0x19443d3864d0f56 0x12342488a850f26) (w 0x1b440088799001a 0x1e74030879700a6 0x322568c3d3137e 0x63c17c835f1282)))) (q (q (q (w 0x114c1d484c50b06 0x194456887a30abe 0x48c54287930c9a 0x1b442488467159a) (w 0x44247848d0f2e 0x184029800f000a 0x1e644df879d001a 0x2e84245412387a6)) (q (w 0x25060f9831887a7 0x1e72091c123150d 0x48c096813116fe 0x2c124dfc7ad0e2e) (w 0x1e4c3d586f7065e 0x26fc329864b02ce 0x1c5c091812d0262 0x145c3ce49bf8f5a))) (q (q (w 0x5c24684910a46 0x8ec51a8771046e 0x48c0968131137e 0x2a162518a50937f) (w 0x1e9c32487ad0f56 0x1b143d64a87849e 0x1e4437b8a87159b 0x56c3ce87930f36)) (q (w 0x5840af80e701ca 0x48c0968131137e 0x1c5c073879a937f 0x233e32588ce950f) (w 0x1dc4568c013046d 0x28ba577c23b146a 0x142c3d589130946 0x2bde299859a945f))))) (q (q (q (q (w 0x144c2788a370e2d 0xcbc3d64afb8f36 0x2c1632588d095fb 0x1eb40918a5115f5) (w 0x2c143ce81570932 0x1bdc05587990242 0x19344684afb813a 0x2bee0558afb0f26)) (q (w 0x2c2e2038421078d 0x22c23c0c7810a29 0x277c1c5848d08ce 0x126453287ac9627) (w 0x4c43d08b130f32 0x1e7409681630dee 0x299258ac12311c2 0x19243d687ab0946))) (q (q (w 0x1e740b186f70262 0x48c57d812d11c2 0x103c3c04a658da2 0x1e5c53287818f4e) (w 0x57438b8131162a 0x2bec09688e10f3a 0x1e5a532c6d10246 0x106420887a70ef2)) (q (w 0x2c4c48947798a2a 0x10443d387970c92 0x2bee28587a10832 0x1e424dfc9bf14c9) (w 0x2c56362871701ca 0x1eb43d3824f0ef2 0x2bec4df89130c92 0x4842858a650246)))) (q (q (q (w 0xc22090c7850a26 0x28d43b8823503be 0x1c5c19083510476 0x1e6c07580e70f22) (w 0x299406a81230242 0x1de624c85128243 0x27437b80ab0f32 0x1e140918121025a)) (q (w 0x28dc07588a88f0b 0x4b457787850f36 0x48653281230242 0x1e1627884e3150d) (w 0x22a62b5856d0b4d 0x299432884c10f4d 0x4843c987ad0f0a 0x130612783508243))) (q (q (w 0x193c3d387ad065e 0x1e74329879314ca 0x93c3d68b150242 0x1e4c532864f0f4e) (w 0x486090879d0ca6 0x5543c986530f39 0x27437b478582a6 0x484098812d0f0a)) (q (w 0x1e9a090c12314ca 0x5a436886510a32 0x1eb40af871709e2 0x4c4326812f145e) (w 0x1e7409181210256 0x126428b45198ca6 0x1e5c3c185128f0b 0x540988409080a)))))) (q (q (q (q (q (w 0x1e6404e86f70932 0x484095812f0156 0x1bdc24c85170246 0x1e640958131013a) (w 0x48c090812f0156 0xb7c12783548f07 0x1e9c3688717065e 0x5ac0b087ad0f56)) (q (w 0x1e0c3ce864b0c9e 0x4c4097809d0dee 0x1e4c09181210256 0x14411241218a32) (w 0xd562b786288247 0xa28cc24706a1 0xd3a06ec0dd01c2 0x1912070c2d70656))) (q (q (w 0x15be195834f052a 0x1e0e11e82410cb5 0x6cc2b085930471 0x13fc27e8374937f) (w 0xc7416a834e945f 0x8f4120818a946b 0xc5c14e831894cb 0x13fc57e8716950f)) (q (w 0x2bee32487a695df 0x179257ec0630809 0x8da238c47108ce 0x9143624b1580aa) (w 0x11c2598c159163f 0x119c2284b3f8a66 0x21e043827a9683 0x8e24e2c46f1389)))) (q (q (q (w 0x8da4c4c2371312 0x48439c4b4384c2 0x2d4e0088236968b 0xf1a095c1610255) (w 0xa041894b8187b2 0x165c1ee83c29747 0x6625d8c59b175b 0x2c03d4bc38f42)) (q (w 0xcfc19e8bc2978f 0x2cbc2998b0097b7 0x29841d483749603 0x179a59fc533167e) (w 0x19025f1c2810bf6 0x4424646218c42 0x69c1184be7825a 0x8d4007823097d3))) (q (q (w 0x45c10c804097d7 0xecc2664bed822a 0xbd417c8bc297df 0xdfe1bf837497e3) (w 0x2fce16286390919 0xb3c48a84b70e05 0x31c0eb802c922b 0x2fd60a78712805b)) (q (w 0x10025fbc1e50b11 0x2f425fcc38b00ae 0x93c2e34bd18716 0x2ff61ec843a97f7) (w 0x12325ffc29d0689 0x11a45d24c019456 0x7e25d2c4db09b2 0xa841424c03831a))))) (q (q (q (q (w 0x1012602c5ed0bca 0x27ce4f98b819702 0x190a478c8f10809 0x113c2f64c078b46) (w 0x179415085ec9813 0x7fc4bf4c0b889e 0x302c14285ec92ff 0x93c3624c0d889e)) (q (w 0x30460d882c4981f 0xc6c19183150f69 0x30560ab8ae49827 0x281a60bc1570e01) (w 0x24543ce4c19829a 0x277c233848c922b 0x10b436f4c1b8716 0x307612382451076))) (q (q (w 0x4a260fc3b10b19 0x2efc2ca4c218156 0xea42af4bbf8b36 0x30961c485609847) (w 0xdd2613c90d06a5 0x158c2e14c298706 0x30b6339865a9857 0x2112617c24715c9)) (q (w 0x30c62a18545171e 0xe244e088f11445 0xea41d0848c91e3 0x30d611d86c49867) (w 0x146261bc04b044d 0x7941824c398642 0x30f62cf858a9877 0x2e6a61fc21b0b71)))) (q (q (q (w 0x442b04c41801e 0x91c1124c43801e 0x311e16488c0988b 0x88a624c0150ac1) (w 0x77c4d34c4b8336 0x313e05482c4989b 0x2592628c2730609 0x9141a84c5380c2)) (q (w 0x8e418882c698ab 0x165c1ee859a98af 0x2fee2098bfa87bb 0x316602580510d95) (w 0x31643a080470db1 0x316e20985c698b3 0x20a62eca510fa1 0x50c36a4c5f8076))) (q (q (w 0x270a630c7d30e7a 0x39409449c3877e 0x1d4406b872c98c7 0x16bc2cb4c658f86) (w 0x1e6c30a880c98cf 0x166c26983c298d3 0xc5a635c31107ba 0x30fe1ee8597187e)) (q (w 0x31b61d283a70c79 0x31be3e680510e79 0x179c2f28c6b187d 0x31c6428819898d7) (w 0x66248dc2591235 0x17c0964c738f7a 0x2faa63bc09d18eb 0x1d2c0cc8c7983da))))))) (q (q (q (q (q (q (w 0x31f6234845498f7 0x26f263fc74b0331 0x139c32c4c818826 0x662642c32f1907) (w 0x32263ea8c8783da 0xb1a645c7d50331 0x239a646c1af0146 0x8da647c5e715d2)) (q (w 0x138c32c4c9180be 0x325612b8c909927 0x145264bc05f025d 0xad417f4c998822) (w 0x6264dc1cb0536 0xe8c2af4c9d871a 0xecc5124c9f875a 0x32862998560944b))) (q (q (w 0xc4a651c5330ab5 0x72c1184ca58546 0x58c5644ca783a2 0x32ae02f89889953) (w 0x32a656c46908a1 0x7bc4c44caf804e 0x26b418b4cb18472 0xa6c65249ad83da)) (q (w 0x7440e5822e994b 0x104420c88049967 0x138c2728732996b 0x32e60d78238996f) (w 0xc0265dc1670259 0x1bc265ec17f095e 0x1c0265fc7310946 0x1602660c82f0946)))) (q (q (q (w 0xa6c1634cc39866 0x122c31985e4998b 0x1ee42728718998f 0x1974352852e9993) (w 0x2c3e02c8b0e9997 0x33364e680171801 0x136e26d89e50789 0x3ac64bc0ab192d)) (q (w 0x33460d782c6999f 0x325a016c3ab0059 0x2b463a4cd381ca 0x446008b1c98eb) (w 0x20c266ac0eb1803 0x32de65b872309e2 0x10a66bc04b07ed 0x336603c808107ca))) (q (q (w 0x2aca66dc6590e9d 0x7cc5d84cdd8832 0x337e009812c9763 0x1f7253fc5ef14fd) (w 0xdb42834ce18bd2 0x32dc4b04ce386d6 0x32de32c880a92c3 0x1622672c6591055)) (q (w 0x167c3a74ce78a52 0x33ae0d9823699d3 0x69458a4ced9886 0x33c60f68c7f19df) (w 0x33c667880550469 0xdd2117c055045d 0x2b42679c42f0866 0x64c63d4ad1801a))))) (q (q (q (q (w 0x319a67ac217031a 0xdac21f4cf783de 0x7e4653443d887a 0x91c4f6443f831a) (w 0x9941348c7e93db 0x33ee0f28c1e99f3 0x135a67ec43506e9 0xea42c14cff81d2)) (q (w 0x340e31d81d91a03 0x224a682c4e30e89 0xb12683c3a9073e 0xe3c4924d0983b2) (w 0x343664782c09a17 0x297a687c64f0e8d 0x2cbc1088c7f0af6 0x1d1a52fcd0b0a66))) (q (q (w 0x1d041bb864b10fe 0x297c1d886490ea2 0xe343a5837507ba 0x14cc68585fb0bf2) (w 0x185439c4a5f870e 0x344629985e704fe 0xa14689c6370589 0x34562998a610bce)) (q (w 0x31fc68a81f118d5 0x29842bd85731a22 0xe3c3a18017002a 0x342c1c6853314be) (w 0x16b42ba837494bf 0x160c1b58b0098d7 0x6cc0fa4c6b98d6 0x342a688cbe31a17)))) (q (q (q (w 0x31aa685c5e70502 0x31fc6888d0b0bfa 0x73c3a582110b22 0x297c44985330ac2) (w 0x34440da892698d7 0x14cc52f85610326 0x29ac23584509a17 0x15e43188375077e)) (q (w 0x1ac42f38ae90c02 0x7c46358b2f0e96 0x15840e78d0b18fe 0x18c652f88930a66) (w 0x17b2358c6b10ac1 0x31fc0f886b10c62 0x14cc2b081cf1a16 0xa12318ca5f1126))) (q (q (w 0x31ae0c981b119ea 0x1f436582490b85 0x179c63587371886 0xdb41d383ad0c02) (w 0x15840e785630b06 0x1d442ce8a5f1126 0x16e410e82170326 0x14cc318859707ba)) (q (w 0xdd45e2890a8e6f 0xf7452f88930af2 0x31ae3a585330c62 0x2ba463582830d61) (w 0x64c39b857906ea 0x297c449874b0b72 0x14cc31883dd0b2e 0x165c52f88930b92)))))) (q (q (q (q (q (w 0x100a318c5330c62 0x1dfa358c42b00ba 0xe9c2c1473792be 0x125c24d870292bf) (w 0x1c3c24c883e8937 0x128c37f4a5f8936 0x297c40e8c6b901e 0x342e272894a99eb)) (q (w 0x1fda688c3b310d1 0x20f268ac6fd0932 0xafa68bc70d0932 0x3c1624d198512) (w 0x347604f8d1b825a 0xcf463f4d1f82ca 0x18c43a94d21867e 0x8da692c74d1a47))) (q (q (w 0x1712693c1d5039e 0xdc1124d29849e 0x247c27186930772 0x16941b18bab0a22) (w 0xde42e385c50a7a 0xde620783f507ee 0x15c4353866d0341 0x5643a341bd837a)) (q (w 0xde21dcc8d90d96 0x1e5a1bcc40f137a 0x2f0a2d2c7a7081e 0x25a2349c26304ce) (w 0x35c18346a781ae 0x1e5a4b4c32911b3 0x12b44e24bab80a2 0x34ae2418b40938b)))) (q (q (q (w 0x2fc255ec5451579 0xee46304bf185d6 0x126e24d8c6a8773 0x3342630c09d1951) (w 0xd1c48a4c6b815e 0x2b1e4aa8ac6922b 0x1ad2223c365088d 0x54452b46b58a82)) (q (w 0x33460068b1c9953 0x169a684c1cf1a11 0x14f445445a78a7e 0x32f60628cbc9153) (w 0x27ca696c1570c55 0x104466b49f380ca 0x4e43994cd786f6 0x18042f34d2f9082))) (q (q (w 0x6bc5cd4d3195d2 0x34d632587c69a67 0x1bba69bc0150abd 0x66269cc80b0822) (w 0xf0a69dc2e905c6 0x6bc11b4d3d87b2 0x35060a5871a9a7f 0x350e2ad8b5b0b05)) (q (w 0x21d26a2c00d0589 0x1d1a6a3c8630aca 0x27c0944d498ca6 0x35360fa85969a97) (w 0x313a356c6ad0ae1 0x104c3fd4d4f835e 0x1644704d518dbe 0x354e031898691c3))))) (q (q (q (q (w 0xafa6aac64d0ea9 0xf742dc4d5784fe 0x21540cc4d598b2e 0x17ae2fe85ea9ab7) (w 0x25622fec3b30b15 0xb026aec19303ee 0xa0c6474d5f814e 0x34c40d585349ac3)) (q (w 0x35961418b7b1ac7 0x15726b3c4ff13b9 0x167c2e14d698ac6 0x34ee2a18d3a9ad7) (w 0x6626b6c5430331 0x11ac2ff4d6f84fa 0xdc0ff81e68bff 0x35ce03182369ae3))) (q (q (w 0x2faa6bac1f317d5 0x17926bbc1f306ba 0x13c45c14d79889e 0x35f607484d89af7) (w 0xb126bfc32f0cb1 0x35ba6c0c0a713aa 0x360e18c83170676 0x35ba6c2c0550471)) (q (w 0xc4a6c3c26304ce 0x361c5504d898506 0x35bc5504d8786be 0x6a46b782c09b17) (w 0x18c11c4d8d8026 0x123c1cf89ce9b1f 0x158c62d4d918916 0x365632487509b27)))) (q (q (q (w 0x14d46cbc38f0abd 0x35160078d449b33 0x165a62dc24918b5 0x1b2a6cdcd59042e) (w 0x6bc15f4d9d8492 0x36860d882be9b3f 0x368e19981a918fd 0x35ba6d2c1b51a85)) (q (w 0x369e16082c50356 0x19126d1c3351b45 0xafa53fc4cb14fe 0xccc63f82e91b46) (w 0x2bc1624da3866a 0x19345e687549b53 0x194c3a384f11b57 0xc6c6d182830ea6))) (q (q (w 0x368e3ab83370e26 0x1ce46d6c6130e99 0x1d3a6d1cda31b5f 0x336a6d8c7530c62) (w 0x1d4a66dc4f10c62 0x1d446d18cdb1b56 0xc6c3a384f10ca2 0x336e3ab83370e26)) (q (w 0x368e2cf85f10c85 0x35b26d5c0ad1821 0x35b26d9cca5194e 0x369a6dac2e705e2) (w 0x156c2b081d9002a 0x337c11b4db78356 0x36e6382819899bf 0xbb41748d6d1a61)))))))) (q (q (q (q (q (q (q (w 0x36f63ff81989b77 0x162a6dfc0d70e45 0xecc410458b83ca 0x38c6df4dc18ff6) (w 0x370e1d98a169b7f 0x1be26e2c61310bd 0x1b1a527c7b9149e 0x1c4a6e3c14f0296)) (q (w 0x1b7a6e4c0db01c6 0x6626e5c13b027e 0x12c1fa4dcd906a 0x374642281989b9f) (w 0x374e0f280470449 0x113c4f28d9109ad 0xe841d4887693cb 0xe741d288769bab))) (q (q (w 0x37545ee8b50873b 0xe9622784d71376 0x89c111802f12fd 0x26ee05182c492ff) (w 0x375e6b0862f1461 0x36ec6ecc1f11b11 0x22da6edc35705c6 0x37762278cd1139a)) (q (w 0x377e167813d069d 0x17362cb85cd1b35 0xc14183803303d1 0x7a61f585b88067) (w 0x14021f5c051044d 0x378608b81130076 0x378e30786151035 0x21f64d9887d0fb5)))) (q (q (q (w 0x2fda6f2c1d104d9 0x74c1364de78b3e 0x1d320e9c07f00f6 0x8c26f4c707027a) (w 0x17a26f5c313056a 0xdec1fb4ded8506 0x278e0c989e29bdf 0x37c618e82d70699)) (q (w 0x1fa6f9c61d0b85 0x350a6fac21d042e 0x7d4111818d0336 0x33d428b4df783be) (w 0x20644f687ce9bf3 0x28e24f6c64f0ca6 0x2a826fdc7b51bae 0x1ed46fec283191e))) (q (q (w 0x380663087429bff 0x2bca701c4e90d15 0x17345f54af38656 0xc8c3da8e0583e6) (w 0x51463b87429c0f 0x38260ab86ff0262 0x1bfc3a18c610db5 0x55c705c14502b2)) (q (w 0x7c452d8d8a9c1b 0x1c826c5c8130b2e 0x5140a8874315aa 0x1ed41a98e0f8262) (w 0x152c4654e1191ca 0xbe01781ea9c27 0x207c0f5ce0d0d89 0x255c51c87989c2b))))) (q (q (q (q (w 0xb2470a87b50c26 0x1f3c325880f1c22 0x3856709881f0c9a 0x19dc5e5828d0065) (w 0xd3c30585310d4a 0x381c7028e090f6a 0x3854123824b0ef6 0x14a43b08811102e)) (q (w 0x19343e7864b101e 0x384c3248819103e 0x1b1428786588a63 0x170a70ac9bd0646) (w 0x206440f859f0a9a 0x385e2988e130c92 0x13b427482950d69 0x167c32c8643069e))) (q (q (w 0x13b4274868c8d6b 0x170420b86b49c33 0x1dec704859f0fca 0xc8c6fd46b5848e) (w 0x184c2a687990d6a 0x14c4295881b1c2e 0x192c40786190a52 0x206440f864d0f9e)) (q (w 0x289a295ce130c92 0x77c6ac45318bde 0x28c37f454d83f6 0xb2448682df1822) (w 0x14ac1a3881511ca 0x289e3da864b103a 0x192c3278df70b2d 0x7ec0fa8d589bef)))) (q (q (q (w 0x23945b982d70cba 0x1d8440887b5144e 0x14b435288170a52 0x207432788190a56) (w 0x28c6d34a278c96 0xb5c37f865d03f6 0xb2416e890d05be 0x20543b088131022)) (q (w 0x14ac29686a5068e 0x89a5b9c64b103a 0x66c017c223005e 0xcb432e81b71a86) (w 0x1dec5b9834d0656 0x204451383031c0a 0x205c40a85290ec2 0x14ac29686a50cee))) (q (q (w 0x293233bc64b0c9e 0x13b47014a27893e 0x2dce13f891c949b 0x1ed433b81eb101d) (w 0x1e645ac86fe83d7 0xcb432e82cd05b6 0x384416483510656 0x37ee70787611022)) (q (w 0x23443018dfd1035 0x37ec0f54e03903a 0x1a9440a8677101e 0x1dea0f5c52b0a5a) (w 0x19de40c8e05048e 0x34b40a28e010dfd 0x1b6c070864f101e 0x91c12287831032)))))) (q (q (q (q (q (w 0x19dc3248e029bf7 0x6c42eb8d188cef 0xb2416587990d0a 0x1dec1458e09069e) (w 0x203c40c82471796 0x204430c864b0c92 0x1582342c8150ec2 0x14a40d88b5396a6)) (q (w 0x1dea700c52b102a 0x20744688e011bf6 0x19dc3da83230d0a 0x1a7c35081eb0476) (w 0x204440b852d0d4a 0x7ae29585290ec2 0xf4423085f10d05 0x196432185c3072e))) (q (q (w 0x332a1e8c59f137a 0x190c230c5f10bea 0x14b62cf824b049a 0x203a2f8c1b31561) (w 0xf4233bc64b1c2a 0xc8c29588110fca 0xf460f58677103a 0x27c4341c39b0a2d)) (q (w 0xa545e58e19082e 0x382432c8643069e 0x20443f2864b101e 0x91c3bd859f0ec2) (w 0x350c60182308d0b 0x1a14296881c8d43 0x1d84408881907a2 0x1ed419181eb0a56)))) (q (q (q (w 0x383c342835087a3 0x192c324880f1032 0x350c0c68db68a5b 0x2b4460846858362) (w 0x105c0e286ac9807 0x204470889bd0b86 0x88a6dbc59f0ec2 0x38241a84dfb8342)) (q (w 0x350c0ea86a09c27 0x1a8646888f30362 0xa562ec82951995 0x332e20b86830b81) (w 0x1e6270ac61b0c85 0xa5440d82cd1462 0x1d8440885ef0bb2 0x36da14ac52b0a52))) (q (q (w 0x384c2ecc32b065a 0x14ac30c864b101e 0x23426dbc1eb1032 0xa5432146858d0a) (w 0x92c0f5859f069e 0x36dc325880f1c1e 0x14ac40a83d10d0a 0xa5640c88130a52)) (q (w 0x6c46b78637057d 0x183c3cc8ab711e6 0x2f2c0f686a50a5e 0x8ec14a832b17d6) (w 0x204c40886851b6e 0x14ac40a85290ec2 0xd4214ac3d11032 0x192c4078e0f0bb2))))) (q (q (q (q (w 0xf440f5852b0c32 0x206414a877b048e 0xa5629483d11c06 0x14a447985d11c01) (w 0x19721e8c52b102a 0xd3430d82dd180e 0x34c22ecc3231be2 0x17643c1828b18a2)) (q (w 0x1d84408832303ca 0x1a7c35281eb0a52 0xf443bd852b0a5e 0x234440e86031036) (w 0x206c6ff82950c92 0x192440e88d10c06 0x300a0f5c529052a 0x6c46a181d503b2))) (q (q (w 0xf46294829591e6 0x350a0f5c1eb103d 0x14422ecc55b1a4e 0x2a542b046218c42) (w 0x88c2a6802e8d0b 0x77c6fd877a8a9b 0x6dc0ea8d591c02 0x14a42ad8d43031a)) (q (w 0x18244688651102a 0x180c29786a50ce2 0x7ac3e7864d103a 0x14ac40a81b50a56) (w 0x7ac3e7864d11a2 0x350c0ec86848d3f 0x7946fd47838ab6 0x359470087b50ef6)))) (q (q (q (w 0x63c0db81d503b2 0x2054294855b1a86 0x206c30488d10ca2 0x180c29786a50ce2) (w 0x7ac3e7864d103a 0x18020dbc8170a56 0x28c4506895908d6 0x88c0ef81e50f6a)) (q (w 0x6dc0cd81b10ef6 0x234429588150a52 0x193440e86031036 0x1a7c40b81eb0f9e) (w 0x18a424f8a4c836f 0x23ac19285bd0c8a 0xa2c69882830f6a 0x90c11f84610cba))) (q (q (w 0x380435186a50ef6 0x2344301881b0a5e 0x14a43b088110fca 0x207c329880f0a56) (w 0x193440e86511032 0x6dc11d81eb0f9e 0xd7c557859688d7 0x16742cf8179102e)) (q (w 0xb6469886430dfe 0x197436d828b0522 0x1a943bd823f0492 0x186c40d852f1c02) (w 0xb240df88d10c06 0x20740db823b08d6 0x1944326881f1032 0x1d8440881eb0f9e))))))) (q (q (q (q (q (q (w 0xd420dbc52b0a52 0x203c704881f1c0e 0x30ac47941eb8c96 0xde01b81e6847f) (w 0x1624195832d0ad2 0x167c1a885c30b0e 0x167c11f88150d8a 0x207c70481eb102e)) (q (w 0x1d84408864b101e 0x232a0f3c221036e 0x1f3c2dd81e7052a 0x8fe33b881e83cf) (w 0x162416682cb1ae1 0x204470883510b0e 0x8fc2cf81b70ec2 0x207c70481eb102e))) (q (q (w 0x1e64110864b101e 0x8fe703834c83d7 0x167c2c380370b11 0xcac19685c30ada) (w 0x205c2cf88e5069a 0x6dc3b08811047e 0xde0f5881d0442 0x207a11fc3b1142d)) (q (w 0x79c0f5890d006e 0x127428940378f9e 0x19f4526868b05c2 0xcac19686610316) (w 0xd441cb8415038a 0x1f942e185c51c22 0x383430c87611022 0x169a0f3c64b101e)))) (q (q (q (w 0xb6c28984a1093a 0xcac31f8d8b0dfe 0x1ed470883510592 0x1d843f2859d0d8a) (w 0x7ae325880f1c1a 0x190416cc45d0a25 0x11ae0c58a4d0d16 0x170c2e281c5082a)) (q (w 0xd44195832d1996 0x203c70681eb1c22 0x1d8440887e50c96 0x14ae311864283d7) (w 0x15a62dd81b50f05 0x3942d3c16115a5 0x16746f9834c8b7b 0x232c40e877b1bee))) (q (q (w 0x7ac70187b50646 0x1f3c2dd81eb0caa 0xb3c70541eb806e 0x203c3cc8e1106a2) (w 0x19cc2a646018c96 0x384416682b30cb6 0x18041958323065a 0x1d84408864b101e)) (q (w 0x1e6440b877b0b76 0x180653088148a9b 0x205c0f5854d11a1 0xd320f5c0370f9e) (w 0x156a295c59f0a56 0x158c40a854d836a 0x207432a85c313da 0x1dec3e785bb03ce))))) (q (q (q (q (w 0xabc0f5859f006e 0xa0c50d8d308c47 0x16243da81df1462 0x18a62cf81b71bce) (w 0xcb420a841708d5 0x14b44de82cd0596 0x203c3da8e0f1c22 0x20443f2864b0cee)) (q (w 0x1802235c59f0ec2 0x19542e189ed0ac6 0x1f3c2dd846b103a 0x7ac2cf80370ef6) (w 0x37ea01bc6230f32 0x207a0f5c65b0cda 0x3a43904037806e 0x180618d834c8a5b))) (q (q (w 0x14b6197852d1825 0x184c6f185331029 0xd4c1648a388c47 0x180c299881a8c83) (w 0x1012336c81d1196 0x66c2ab8227008a 0x19ce1648b588ce3 0x18fc28a46778dfe)) (q (w 0x190429b469f8b8a 0x10643fb86db17a6 0x1ed434f8409081e 0x1e6470686c506a2) (w 0x19b4325880f103e 0xdc3e788170c46 0x167c23581e68c83 0x109c6c441e7903e)))) (q (q (q (w 0x1ed418d81b708d7 0xecc406469f8646 0xf3418b841b01d2 0x6dc2c4858703be) (w 0x1ed418d81410b3e 0x1d0c19787210646 0x16f434b869f184e 0xcb43da87210cc6)) (q (w 0x15ac1958323065e 0x142c2e1856d0a56 0x207c32a859f137a 0x14e42dd87611022) (w 0x79c40e80370b0a 0xca01bc7cf0c82 0xf542d540338cea 0xb2c331803283cf))) (q (q (w 0x2d4c0d887990562 0x92c11d87611022 0xc8c123877b049a 0x300c3cc4033903e) (w 0xd3c16480330c46 0x203c70488170476 0xdc123877b0c96 0xce40f87cf0646)) (q (w 0x184c3cc81af1629 0x8ec01983cd902a 0x91c3bd824f0db6 0x1e62019c7cf006e) (w 0x7cc3118231035e 0x8ec01987b51c0a 0x1f3c01b82470ef6 0x19b414a4033902e)))))) (q (q (q (q (q (w 0x205c01988d11196 0xdc123877b0b76 0x167c32140338f9e 0x14ae0d98b148837) (w 0x3824477456b8a6a 0x15b6325880f103e 0x91c3bd85bb0d42 0xcc2c287cf006e)) (q (w 0x15b446545ab8606 0xdc123877b0b56 0x16fc34145ab8f9e 0x183c16586b50d5a) (w 0x6c4407881f0f32 0x1a845a986190c96 0x16ec3b088110a96 0x1dec126824b0476))) (q (q (w 0xd240198585048e 0xf343e780370696 0x91c3bd823b0b56 0x1f3c01b824f0db6) (w 0x15b43bd43cd8606 0x15b63e78037048e 0x23442d5c1b11629 0xb2c34186ac8b7b)) (q (w 0x1ad42df85ab0f32 0x203c40f83490696 0x16f430c864b0ada 0x14e429a85d70a96) (w 0x8ec3b08811079a 0x91c3bd824d0496 0x1f3c01b824f0db6 0x2c521a5c0330b0a)))) (q (q (q (w 0x1e646eb88b90026 0x14ac40a861312ae 0x16141a587b50ad6 0x93c3bd86db0066) (w 0x1f3c01b823b048e 0xde2cf84268067 0x167c0db84270461 0x94c5b982be8697)) (q (w 0x205c1a5835904b2 0x6c414a881b0cda 0x16ec46888cb0c06 0xcc326881d103e) (w 0x16541f188b48697 0x28521e6c3c11606 0x15a4468456b8762 0xcc326866d1196))) (q (q (w 0xd2c314877a8ad3 0x2074301881b11a2 0x207c2b488170c9a 0x83c510456d8066) (w 0xd6c1ac8dbb1b12 0x16f61418b7b06ae 0x379c3da8d5d0ce2 0x103c20c87f70db6)) (q (w 0x203c0db89bd0812 0x23441a5877b0ca6 0x2074301881b1196 0x207c2b488170c9a) (w 0xffa2dfc56d0066 0x10242de855716da 0x6dc5db85c10fee 0x207c2cf8653101e))))) (q (q (q (q (w 0x27d22decd5d102e 0xcd423546239a6e 0x158c31181ab123a 0x379c3da8d5d0b7a) (w 0x15b42df82490db6 0x206c2b488170b3e 0x1dec46888cb0c06 0x193440f881d0696)) (q (w 0x2622019c1b70066 0x18c69f41b780c6 0x11ae6a28d3e8697 0x197470c8b750a25) (w 0x15a6070834f144e 0xd3a2b6c42d17a5 0x19dc1a745bd8c36 0x383446588d11a5a))) (q (q (w 0x19443e7864f101e 0xcc40c8649103a 0x16f62de86448b7f 0x27d4051849b0a25) (w 0x14b440684e3036a 0x16fc19187b50506 0x232c3018e0d1036 0x207c3e7881d11a2)) (q (w 0x193c3288649101e 0x27d2019c0331032 0x57c569449b801e 0x198c2d4452d81ca) (w 0x16fe0a08c0e8b53 0x1142158c2b1060d 0x23ba30dc5ed15d2 0x2e0c3fb462385a2)))) (q (q (q (w 0xac6158834e8c53 0x2d82320c2470d89 0x2fda336c1450646 0xecc2c546718a52) (w 0xacc11146758b3e 0x1c03c467791ca 0x138c0718a7e8d07 0x129234bc0e31206)) (q (w 0x1662252c6670d36 0x33f234dc20b042e 0x2145e7469f8862 0x1fa042c309060a) (w 0x180c40d43058072 0x1a8e0ec8ab48d43 0xafa35ac4dd1705 0x21a3b0c29d0546))) (q (q (w 0x12c1124087851a 0x1e0e62e87e08ef7 0x21c2408c2d10e2d 0x20ba475c6070c1a) (w 0x20ba486c87509c6 0x1e6a4acc87514a2 0x258428949ed94a2 0xc6410683449437)) (q (w 0x9141124a95862a 0x2ba60318cea956b 0x2c56289847d0995 0x19125a9c41910dd) (w 0x16c42cc4b6d89c6 0x2dce197871e8b63 0x16c25e7c1f31b09 0x103c3744c0783e2)))))))))) (q (q (w 0x157a609ccb50db2 0x14144154c278af6 0x185430887a29857 0x138c20887f8996b) (w 0x8d2675c5130a2e 0x1ce267ec1ed04aa 0x2a4c37b4bab9756 0x26dc37d4a93931a)) (w 0x98d931a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008533760098314),(22,119309427933321),(23,90068884532268669761585190),(24,17614299407965097948433072918719152194),(25,1753174),(27,770184263341269090),(45,1425454),(66,2312442300960211771139970346336296),(67,282280555164973319511150526504),(110,15089733922307694649371),(112,563016478237302816),(144,12215115830),(145,355810761995796511),(149,1013397337870123150),(182,1013416029701980302),(197,14905419600110310195234),(208,1324114369164148775),(219,1053956124741853350),(222,4427691511731091587111),(233,4868293345967603203088656224075916),(243,2515288693821595332952751874785324),(244,131957301543053),(245,16949685320931284596141119062757670946),(254,3914935905302320138624826176028704),(257,9135411188751258165245873797788206449078548275226),(279,792729753094504593),(287,914281307998478367),(296,508963939007717424),(315,517946946456313882),(317,282280554095039643588122443794),(329,819708462857895969),(330,9150666051479267631279),(332,20771621605574722358532351492748804162),(344,2398346977999168208922),(364,526974488891007008),(386,62870636653085369849487502),(421,113811735838895),(426,7301967073867089713559838392778792),(436,14794739153262386675778),(444,2535581004225035443403865492676622),(446,1468229559387750471),(447,8523422699330979070151),(462,1094495120404390089),(466,8966167083895043580058),(474,824246703410585742),(475,12175328513094859710474),(476,1008911880251637793),(486,1080993118353580239),(488,9150666051476381884515),(489,7933045790086737297440),(494,129207784546474),(501,355810761995763743),(525,563013732679901244),(531,94015492808802),(542,1080987069898670224),(543,1053944579802652841),(547,282280555275775397087943393298),(553,1117024664621359281),(559,94011465785358),(560,2535600817310809674953263623241762),(565,101167352119471),(568,133605831155925),(570,111611974123661),(589,1094477526070378639),(594,2434136767347830231678982132613144),(604,1026944424662892697),(605,1121521666105114777),(606,3948017612972643049501),(607,123709622239385),(608,508942496047562769),(621,1053962723422486682),(641,123160135155868),(642,508960090112655377),(652,508942496047685664),(661,127005405601937),(662,106115422740637),(663,194621209362531),(664,133605830336563),(666,15705358563),(667,16242229475),(668,16242262243),(678,127558852821175),(692,1393961288191071217219777170139925274085834784),(693,914292853273387022),(694,132506654990481),(695,563000535318700064),(696,13282196222757367775272),(702,1117024664621465800),(703,1080992019110232232),(704,1117020816129196200),(705,1117024664621220008),(707,563012083009732682),(709,486447588594638895),(711,1121529911972421813),(722,8855364996965891448886),(723,123705729720474),(724,2271899778577775211286597128749090),(725,1040432131049119889),(728,1058458625931321514),(730,131957302051020),(731,131957302050988),(732,131957301805228),(734,4612231004564197179424),(735,4612194960923368349713),(742,129207784317098),(748,74962256293718159898493070),(757,8966135550450710519986),(760,127008761307311),(761,20771641885506027784754795814830178338),(763,13724918087124272185396),(766,486447589735653418),(767,134706416476340),(768,103908211359792),(779,15053083658781287170102),(781,1094498968896454834),(784,37783396461469490047844432),(785,4612230989720387510304),(787,36574175444396339576045600),(788,64685131916901119563579424),(789,544971293066526745),(792,1094503917570736158),(800,4612194960923368480800),(811,1751936541212688394),(812,563012083009683516),(813,14315123789751604543522),(814,15089887040847405711394),(815,3318025),(816,14499591230488700059682),(817,14647165183078376472610),(818,14794739135668052885538),(819,14499591248083033849922),(820,14757935753601934344246),(821,133606032556210),(822,6825858310556631916575),(824,1022376496222134319),(825,127005875183673),(826,37783101309053013278023727),(827,37781330205429361757511722),(828,614091710584585833374241325254),(829,968374535870169230),(832,436897547668414481),(833,6493974572909001293964),(834,1040455771086053542),(835,14647165200672710262850),(836,14905509706191610757174),(837,14942313105852063088706),(838,15052993570294320398402),(839,3187015),(841,7121262966551994310710),(843,73446855664506345412321311),(844,53199119357155448965939336),(845,129206173704365),(846,1094498417932353582),(847,1085492868750647441),(848,133055269249110),(849,1040455771153162409),(851,4612167936026263937053),(854,2434149150677748454006948261855266),(856,1013423729169260689),(858,995357646566055968),(859,2434178864865468816020628893401122),(860,1040451374918820039),(861,102266997989527),(862,100617260548239),(863,481935743771099215),(864,1053945129088696474),(865,6899883974884686708797),(866,562985691509030944),(871,8375664079363223412878),(890,118208171557006),(923,9150593984535890436142),(944,103916131229862),(953,127008023134358),(956,436899747228549145),(957,355810761995796497),(960,72542264228613178947534877),(961,8043645160598039691296),(962,436896997979717657),(963,136353335009462),(966,1013428126947156118),(1032,6715317470896962609180),(1083,1094495120471548102),(1084,8264925050529462878257),(1085,13429788191944845393964),(1086,8855301942176215605295),(1087,508960089509019718),(1088,125359158403281),(1089,127008090284185),(1090,292764765259038737),(1091,9150621011629736509529),(1092,9150666047626010296409),(1093,1058459725644046478),(1094,102816283074587),(1095,8264979067335235330075),(1096,9150593986187708997784),(1097,1094503917638443206),(1098,118761685827727),(1099,118761685909711),(1100,118211594469529),(1101,1026940026482163865),(1102,544971292261220377),(1103,436897547735801887),(1104,8855473062466563088465),(1105,8855148803293056737310),(1106,114363102445735),(1107,1058466323385434319),(1108,2535600816102142132265419658395682),(1109,100615380738099),(1110,74962256293719262832951494),(1111,1026940026280878283),(1112,8412692695292820635790),(1113,1026937277300465809),(1114,13960339658),(1115,1058448728514674830),(1116,1094477526137757846),(1117,101167352111254),(1118,114905475383328),(1119,114906549256240),(1120,508942495779250208),(1121,8855139778499468304443),(1122,65892212958507991952719904),(1123,8670739917045080899614),(1124,508960090112598033),(1125,16644882646),(1126,136353804566574),(1127,15100985431),(1128,16644751542),(1129,16644882614),(1130,1040440377856114857),(1131,481917598943272974),(1132,270248416590946333),(1133,544988887064903712),(1134,127558852591791),(1135,1013423728900579470),(1136,1013406134097330321),(1137,1094498968695120022),(1138,562985691509096496),(1139,136355885252793),(1140,508942495175229478),(1141,16644980823),(1142,102266998014131),(1143,562985691509096480),(1144,8523422700980246069390),(1145,1044962122311065775),(1146,1026926830329102489),(1147,968361891486441614),(1148,968361891486449817),(1149,55314591967526261657600136),(1150,2028448957264014187371642338213922),(1151,1040449725382910154),(1152,1026944424327389391),(1153,98410317701146),(1154,16644751484),(1155,136353267761230),(1156,117660630564928),(1157,117659959279646),(1158,1117012562409168989),(1159,12214829143),(1160,1040432131183337622),(1161,9150593984536427307062),(1162,67707852753721205614714937),(1163,2434136757675242939008448914014232),(1164,136354475982944),(1165,1026926829993599151),(1166,963869287847886934),(1167,14315123807345938333762),(1168,98967590600828),(1169,136353804664890),(1170,136353804435486),(1171,136351656951838),(1172,16309330098),(1173,1058448728581857446),(1174,1062978718233223343),(1175,136355683762240),(1176,136352328237120),(1177,136354475720800),(1178,133055269830720),(1179,1094504467595583658),(1180,1121524408642306150),(1181,1085494517078286505),(1182,14832607381),(1183,16644874454),(1184,1058448728716075162),(1185,1044962120432017583),(1186,1040432130981970062),(1187,85766269542459),(1188,8486340029205837258813),(1189,414381199000559645),(1190,614054529363309102598229131288),(1191,8929278060856559296542),(1192,116560246309013),(1193,66196252509633430609363084),(1194,16309330130),(1195,16242098279),(1196,9150566911255912316960),(1197,8855446076609705607312),(1198,72543814295617704243101838),(1199,1117024664621293736),(1200,123159933321309),(1201,1080987070167130256),(1202,127007553347726),(1203,562985691307573277),(1204,562982392370028573),(1205,563012083009732650),(1206,716158662750707862),(1207,968361341596418201),(1208,1116998273120780461),(1209,7933032294136094572686),(1210,563013732679901276),(1211,65289669010057027776749704),(1212,7637843837313809580064),(1213,102816753819802),(1214,481917598876090382),(1215,16616688737389692021116074740439859218),(1216,6899798441129872670736),(1217,1116979576859156510),(1218,828762947891413043),(1219,114363102060686),(1220,1053944579131490446),(1221,103908211359776),(1222,1116998270905163831),(1223,9150422825756194070571),(1224,1085492868750647503),(1225,463901001343385614),(1226,9003105606939157643476),(1227,130300517253180),(1228,113810192195734),(1229,1058466322848465038),(1230,544971292731113504),(1231,96218408665131),(1232,292766415130460189),(1233,508963939007463441),(1234,7084261359569871495198),(1235,78618302996522),(1236,130299711848496),(1237,463901001410535438),(1238,842269349196808334),(1239,96218677321870),(1240,1080959577744744497),(1241,1080943079768596527),(1242,127005942538390),(1244,113810661957786),(1245,101167352037529),(1246,563012083009585200),(1247,8671010157771131052174),(1248,1040449725315760270),(1249,1058469622188712090),(1250,8412728729038447386839),(1251,1058469622188753101),(1252,7084252354570109820987),(1253,118211594215574),(1254,14430126247),(1255,1026942225639637192),(1256,864778549226750016),(1257,8301976199304429428878),(1258,118761685573782),(1259,118211594494102),(1260,8855301946026721869968),(1261,1013428127954157718),(1262,1026944424662982860),(1263,118211594543254),(1264,126456723087424),(1265,1116998273120706712),(1266,8966144560948835467414),(1267,1026942225236975816),(1268,1026944424931451080),(1269,123707944009792),(1270,65893172346843405939556384),(1271,124801818386506),(1272,563012083009781840),(1273,8634058125027579388063),(1274,1094477526070509718),(1275,544997684231667760),(1276,1094477526070542490),(1277,74962256293718160435363999),(1278,127005875388566),(1279,1094495120471548054),(1280,1026938926232289433),(1281,133605831188693),(1282,1094498968963555482),(1283,292766414593589277),(1284,1058466322915647686),(1285,6715263390866586460175),(1286,1094498968359362743),(1287,562985691509047322),(1288,127007620407462),(1289,8634067138824709456076),(1290,508960089509019662),(1291,414381198463688735),(1292,481939042305957930),(1293,8265123215509063139360),(1294,436897547668422673),(1295,68916704768358342830153928),(1296,936845490254913676),(1297,1040449725517127830),(1298,4612167956919938048026),(1299,544988886527975456),(1300,716156463458951310),(1301,133055538471123),(1302,74962256293719262833090758),(1303,1026944424931295389),(1304,1099011914909311159),(1305,100615985512590),(1306,292766414929133593),(1307,986376289995956366),(1308,133603213639863),(1309,85218325913682),(1310,508966138500882511),(1311,436892599530430478),(1312,436892599530545169),(1313,102815746965565),(1314,1121502422369616022),(1315,508966138030972976),(1316,436884902009831449),(1317,1085494518957400233),(1318,122408351372412926619615298),(1319,67706708771828323725033504),(1320,563003285842886688),(1321,103916332564659),(1322,3579060207453001220110),(1323,563003285641101341),(1324,716158662750642318),(1325,12282306713),(1326,6789122479188201341073),(1327,1117015863091470423),(1328,15571149026),(1329,4612122903329330626585),(1330,122105197422654854925770786),(1331,114905475416096),(1332,109413689344150),(1333,118761685827751),(1334,75264598406563314047271062),(1335,127008761307319),(1336,134698563895388),(1337,14497276114),(1338,360331405865246737),(1339,436899747295928345),(1340,414381198463688733),(1341,4612095881731566354463),(1342,1022385842474016842),(1343,73448811145479500027363354),(1344,127558852665527),(1345,1121523315976560841),(1346,4612231007314720849945),(1347,102816485294234),(1348,134704604553426),(1349,436884902009831455),(1350,409860005039521823),(1351,563003285842837578),(1352,972895729294393494),(1353,1116992773347090489),(1354,7084391996402779259034),(1355,13356171447),(1356,9187573052624927908041),(1357,1049400842832846927),(1358,119303521927200),(1359,101167352135847),(1360,12349530290),(1361,36574175444396339576037408),(1362,414381199000559647),(1363,111606604980306),(1364,824256049930616982),(1365,869295345343209638),(1366,508960090381549647),(1367,103915862737067),(1368,127008761307302),(1369,563003285842821152),(1370,292759817121046542),(1371,1121523315976364201),(1372,1121529913046130869),(1373,7674566194725924225164),(1374,1080992019110232231),(1375,136901480038553),(1376,1121529911972389045),(1377,614085967264501865862003212471),(1378,1058466873409683661),(1379,1117026313418997970),(1380,87971601760401),(1381,118208238706833),(1382,6714907609245273161760),(1383,123709488275666),(1384,11812593815),(1385,10738720922),(1386,102815075917981),(1387,100616052662414),(1388,113811735707807),(1389,113810192195737),(1390,8707921672962785788108),(1391,121510465020114),(1392,65289927075298683755561039),(1393,1040450275608510671),(1394,292764215570333721),(1395,481935193411280922),(1396,127007485984943),(1397,4612194984015730270287),(1398,563009333156601885),(1399,68010231737541454230691894),(1400,8375384821547146109007),(1401,123617277192009961460531234),(1402,4612167953620597465117),(1403,1094503917571096746),(1404,563013731270271005),(1405,136901412388918),(1406,114363102445743),(1407,1080993118353596618),(1408,8966198612941531087050),(1409,8855495625552529318092),(1410,15101247670),(1411,2434149150677748508063339809095720),(1412,101709188038688),(1413,70730204169238078947467406),(1414,1013428124329910414),(1415,968370137890807953),(1416,481935193277063238),(1417,1026938926433222798),(1418,3579082731498988896282),(1419,118761685434451),(1420,562999986703556637),(1421,544757697290793403921059741836),(1422,118211594076303),(1423,4611978784841914384401),(1424,950318351422021711),(1425,51132592922694),(1426,972895731106177177),(1427,116004651491402),(1428,118761684885575),(1429,88517196349520),(1430,116004651491354),(1431,1094504467595583690),(1432,4612122903329330552849),(1433,824258249557745814),(1434,127008761372855),(1435,972895730301067417),(1436,98531217821736868208263240),(1437,74962366992199753001500882),(1438,1044962121573015718),(1439,8966176092744169758924),(1440,119861331804371),(1441,1085463728604979342),(1442,12214255646),(1443,1085496717980950733),(1444,127008023134361),(1445,62871706699349633019265160),(1446,127008023134391),(1447,1094501717742641335),(1448,133605361385687),(1449,1080932086800064529),(1450,1040450275608510665),(1451,70124486732194071539032209),(1452,127005942538393),(1453,127008761258150),(1454,127008761258167),(1455,508960090113040416),(1456,101709188136992),(1457,1117027411990864050),(1458,136355885252797),(1459,73450951463264434129682638),(1460,127008090284182),(1461,1089973926376063130),(1462,563013731606028348),(1463,98416693051451),(1464,73753441105024531137265723),(1465,7600761188634916823101),(1466,4612231004565807792185),(1467,8855495625551522644155),(1468,120960977158219),(1469,1094477526137757862),(1470,481935193277063182),(1471,563003285104230429),(1472,8634058125027915120782),(1473,508960090381475872),(1474,436899746759057425),(1475,1026942225773822109),(1476,120407261962397),(1477,2150183021712667094620374800023562),(1478,127008090284191),(1479,1044962122311327951),(1480,1121523315372507302),(1481,118761685827743),(1482,8929070911221921120426),(1483,118761685852310),(1484,87971601793039),(1485,1089973376687325334),(1486,1089998115900416150),(1487,1089998115900416159),(1488,119303521828896),(1489,1094478076094881962),(1490,8412701700842472407194),(1491,1121521666105204940),(1492,8670987640872774353070),(1493,7600878300365559554063),(1494,8670987648019868508330),(1495,127008090284215),(1496,8670987648019868377263),(1497,1094478076094898330),(1498,65288783422205408773849233),(1499,4612194984016132972623),(1500,1058466323519676623),(1501,133606435258599),(1502,9150634522432981614804),(1503,1058470170803519662),(1504,1040455773233799366),(1505,819754099772031030),(1506,1121529913046393045),(1507,7674741838959682371724),(1508,8412701696994047139994),(1509,123616834470152191827386402),(1510,563016481593065532),(1511,1058448728514674833),(1512,118211460325521),(1513,127007553347729),(1514,113810125045910),(1515,118761685901462),(1516,1121514518608273561),(1517,7121294492848293650486),(1518,1026942225639629000),(1519,1094503916765896911),(1520,1058460275534569670),(1521,1121529913046163637),(1522,70730683825120790760251596),(1523,972895727750733974),(1524,1040428282691272873),(1525,11812593834),(1526,66498447071048940483936400),(1527,481935743771074586),(1528,869296444452053046),(1529,9187446931491174793366),(1530,5829873742162616893457),(1531,486447590205251631),(1532,968388282987135121),(1533,508963937799643153),(1534,8265082710607321956496),(1535,864795044317855900),(1536,1089990971020722319),(1537,1040432681274704047),(1538,1094498968359354550),(1539,1058458625931436205),(1540,1094498968963571890),(1541,1094498968963571893),(1542,8966135553749580988598),(1543,4612194960923368357905),(1544,1040432681274695830),(1545,1080977169931051089),(1546,436884901674221593),(1547,8043465016613079097377),(1548,292766414593564689),(1549,118211795869846),(1550,67707557569739948162424879),(1551,111607611670570),(1552,118208238706842),(1553,1040450824424702118),(1554,1040455773166624934),(1555,1121523314097201318),(1556,8523422700980582056135),(1557,72543592394192535630905361),(1558,11031603344631304355874),(1559,4169256924873861890073),(1560,125908511481958),(1561,128107534688406),(1562,797205857883873312),(1563,355810761995763729),(1564,4169256927072885145629),(1565,481918149437308975),(1566,563012083009536042),(1567,8855495625550381531290),(1568,1089973376687194255),(1569,15503999119),(1570,508942495175229454),(1571,833228057832972320),(1572,127008760971415),(1573,91812442529834),(1574,94017841135663),(1575,101167352037535),(1576,98410317701162),(1577,127007553347743),(1578,292766964282294289),(1579,56524034363536096271450254),(1580,927828394320977935),(1581,508963937799495697),(1582,65893541281724880130670624),(1583,62871706577752443885592712),(1584,10671562897),(1585,842261101920100502),(1586,8855274911783164182555),(1587,1085496717980573866),(1588,119861130215514),(1589,118209782366383),(1590,1121530461661241528),(1591,7600923336362504347663),(1592,1089970077414260850),(1593,837768498281513018),(1594,968374536943960223),(1595,96218006151321),(1596,102816149790893),(1597,56523923687580202316316702),(1598,133055739805907),(1599,810742502202261534),(1600,4612194984014454849553),(1601,4612194984015260254237),(1602,4612194984015260295197),(1603,8412557569709665771688),(1604,58035339234529919429312576),(1605,864790096045736000),(1606,100617260753049),(1607,1117026313418776754),(1608,96768768655519),(1609,4612194984015663161404),(1610,1085463729074913439),(1611,118209245339802),(1612,436899746691678225),(1613,1116998273120755879),(1614,8523328098446211137672),(1615,127007083249801),(1616,1094503917571063974),(1617,1094503917638443174),(1618,102816753819818),(1619,101716571013289),(1620,563003285641371677),(1621,1053944579131490463),(1622,121510666354899),(1623,7969898751338826875028),(1624,837765749569536142),(1625,833262149740863630),(1626,15436529751),(1627,7600567523956274872380),(1628,100617059385486),(1629,1013397337601654926),(1630,4401815256244570643064535781703824),(1631,9150287705671201398812),(1632,9150566928848098377817),(1633,9150634525731381903510),(1634,833266548525547670),(1635,75264598406562216347639958),(1636,8264979100320718872634),(1637,508966138030923808),(1638,1089990971020861590),(1639,986406528444915871),(1640,14430126223),(1641,968376735967207581),(1642,73147945028897312072712335),(1643,3800466176182080364561),(1644,53199082463666751791022216),(1645,8265010643666361106462),(1646,4612194978517701885969),(1647,792729752423358606),(1648,9002956969457071571008),(1649,121510666248348),(1650,72543592520302671315025980),(1651,124801818386474),(1652,8633787863964255625246),(1653,65894057790558943997853713),(1654,127008761053359),(1655,96768768680081),(1656,56523923687580201645121566),(1657,1026944424327389329),(1658,1117015867252736089),(1659,1085496717980590253),(1660,8892141388778314014750),(1661,914289554805448751),(1662,842269349196734606),(1663,990912328639144093),(1664,1117024664621359272),(1665,131957033476281),(1666,8043492053604476100638),(1667,1094503917571219657),(1668,128105386942614),(1669,436899197137412125),(1670,9150679559526484951190),(1671,132501755133982),(1672,1053910488633172043),(1673,1121524412602171542),(1674,7896134288640320413774),(1675,8929233021562488823895),(1676,8929061902373466046630),(1677,828762947488833686),(1678,828762947488833689),(1679,869295895434485913),(1680,7121294485151041167390),(1681,1058472916629209118),(1682,1058432781501906974),(1683,128104850071694),(1684,508966136890007569),(1685,119861331779735),(1686,544988885588344857),(1687,1008892086759727135),(1688,1117026313418735794),(1689,1089973376687399062),(1690,123707541356602),(1691,127558852329623),(1692,927820696397815889),(1693,1022423230701822124),(1694,119860794867915),(1696,7084252339176946802713),(1697,9150666051479267508390),(1698,12349530255),(1699,1117019159747502185),(1700,106113476067358),(1701,824246703410593945),(1702,8707921672960638042284),(1703,101167352111263),(1704,8265069165717538734161),(1705,114363102257303),(1706,106113476263966),(1707,1094475876803190950),(1709,1116991675178483832),(1710,8633945524040772264110),(1711,968375087236792473),(1712,9150679559526753444023),(1713,614091710362990689268201234599),(1714,614091710363008705866069606569),(1715,8412728729038313152669),(1716,1040455772025438313),(1717,563012083009781808),(1718,124806650757288),(1719,8412557571359201657000),(1721,113811266068646),(1722,129205167063215),(1723,1058452027854938273),(1724,1099011914909573335),(1725,4612194978516896579613),(1726,990912328102273181),(1727,4612194984015327404061),(1728,972895729361543321),(1729,68915671624569631903293594),(1731,564558995521747857224141897873),(1732,1094478076094898346),(1734,8412557571909225906343),(1735,113811198918822),(1736,8412710711340798935190),(1737,1049400840886288401),(1738,136899801776158),(1739,127558852731046),(1740,1053969871388991654),(1741,1080993118353236138),(1742,5829819707764255350814),(1743,101167352135855),(1744,1040432681274720431),(1745,4612231017211802509372),(1746,9150666051479267631272),(1747,69823878640316744065187990),(1748,118209849516198),(1749,8523364137141049614495),(1750,126454440845342),(1751,126456052301854),(1752,1040418382992457758),(1753,8375664084311025746090),(1754,1121521114201645228),(1756,810742502202212376),(1757,73449364818067722708861100),(1758,927840490828922958),(1759,981870484633411611),(1760,8265123242997524987979),(1761,3948017612972643278879),(1762,133056342933559),(1763,684626314707345437),(1764,711654509138894875),(1765,1008885483583037465),(1766,1008905284121591904),(1767,360331405865377809),(1768,1035926881885814886),(1769,3947868970543292342289),(1770,1094502817254269129),(1771,1094498966815842487),(1772,8966176069101918019757),(1773,73450914380600910689001650),(1774,8966176086146227331247),(1775,292766964819157017),(1776,4543799557155107736773363735101585),(1777,16242098231),(1778,8855301948225745174700),(1779,4612194984015730008111),(1780,8486213926217247629345),(1781,56826413437437686773571754),(1782,1099011913835569335),(1783,463918595744325646),(1786,8744693534779314937998),(1788,74961665921305920362119200),(1790,1117026313418793143),(1802,563016481123041337),(1804,123315045737123898500644930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8da4dbca510e01 0x2d6a69fc25b0346 0x9a40cc4d59835a 0xb444604d7184ca) (w 0x362e5af87509b0b 0x145a523c247148d 0x9143bd4db79826 0x1f3402586d48ef7)) (q (w 0x1bbc27186dc9be3 0x341668287569be7 0x37de396832f10dd 0x37ee27784eb0d19) (w 0x1c7a58ac0e31629 0x1b143ab4a07940e 0x34660d58d189bff 0x1cc2700c6c51015))) (q (q (w 0x381638b8e038c12 0xc12703c1ab16f5 0x6d464e430584ca 0x327600f80a300ae) (w 0x2942704c0390231 0x23046fb4e0b892e 0x2bcc70c4e0d869e 0x1cc419788749c1f)) (q (w 0x384e18d821e9c23 0x45270bc0e30f21 0x23c0644e1b8076 0x387e1228dd29c3b) (w 0x2c520e6c1cd0589 0x263c4334e2189c6 0xd601a83b69c47 0xd4c1dbc2b307d5)))) (q (q (q (w 0x389e30188069c4b 0x357a5dac2ef1769 0x87a714c2e504fe 0x38ae01c81f10b5e) (w 0x1b22716c605106d 0x2072717c15102b2 0x14d2350c8eb0d42 0x183c692481d836a)) (q (w 0x138c4314d258c26 0x49602981249c63 0xce463f4e33813a 0x167c4024e358676) (w 0x20443984e379006 0x38e604880d29023 0x1e6271dc90f103d 0x1e6665a88150c26))) (q (q (w 0x255c40a860d10bd 0x38f6302874c996b 0x1f9c47e4e3f8eaa 0x23f2720c8230ec6) (w 0x23f63b4884b0fde 0x390e43484e31051 0x39161a082190229 0x342723cc4b0589)) (q (w 0x4e438d41cd839a 0x2a360f28a8c9c93 0x662725c4e50e35 0x183c39c4e4d8416) (w 0x182c3d14e4f8ea6 0x37143d44e518c1e 0x7944334dc59ca2 0x18243cd4e538f8e))))) (q (q (q (q (w 0x50c3644e55905e 0x36743a84e578272 0x34be69787569b3b 0x39663e181e510c9) (w 0x396e3d6860910e9 0x1b2a72ecd511379 0x26f25face5717ea 0x14439d4e57881e)) (q (w 0x26f43a84e5f8f66 0x182c42d4e618eae 0x39962a381989cc7 0x3532692cd250e71) (w 0x18243e34e678a8e 0x181c4044e698f22 0x39b630287549cd7 0x1f6a737c14314a1))) (q (q (w 0x1bea738c70b02ae 0x1bca739c145027e 0x21b273ac14502ae 0x1c1a73bc7a70c12) (w 0x36e273cc6f70c26 0x50c09f86c704c6 0x4fc09c86f09cf7 0x1bcc0a587129cfb)) (q (w 0x21340cc4e7f9cfa 0x1bf425188089d03 0x33d45af886c9d07 0x20940cc4e858a16) (w 0x3a2625187c69d0f 0x104437684a30d8d 0x3a2e28985151d06 0x1b22746c6e30331)))) (q (q (q (w 0x371e6e386f102aa 0x3a3e57b8211165d 0x3a4638884a310e9 0x1cc2744ce890df1) (w 0x181c4828e9389e2 0x13c44054e9588f6 0x138c69c4e978e3e 0x1cb274cc5170a26)) (q (w 0x3a4274dc86f09e2 0x207a74ece8b09c6 0x21d274fc7110932 0x3a7474c4e939d26) (w 0x2476303891c9d33 0x1454741840f1111 0x1bca74ec50b0a26 0x1b1a750c14302aa))) (q (q (w 0x3a8e75086cb027e 0x209a735ce6b0fed 0x218a752c80d0c22 0x1c1a753c81f0c22) (w 0x181c4064ea98932 0x181c3904eab905e 0x2d045604ead8e62 0xad615a8d429583)) (q (w 0x55438084e30e21 0x304c5a0c5111be6 0x21b2757c50b19ea 0x3ace40c8eb18c0e) (w 0x3ad6385814b0e59 0x3ade40486051001 0x3ae64058e370c8d 0x3aee4b08dc70a25)))))) (q (q (q (q (q (w 0x44c08c84770125 0x3afe3268e6a9d7b 0x181c32686511d09 0x2c4742c47b1d7e) (w 0x3b063268d5a9d7f 0x3b0e0ba826306bd 0x193443684190dda 0x2a8413f8ec1067e)) (q (w 0x3b1432686a09d8b 0x3a52762c60708f6 0x3a563288ec50c9a 0x145a762c3c1177d) (w 0x2f4c3764e959d2a 0x21b428b84090832 0x11ec30388cb0ca2 0x3a5675f8e9505da))) (q (q (w 0xa2c2e388a90b89 0x98c3a8875518fe 0xd7c328864d0476 0x22a669087350e7e) (w 0x11ec45482ed1249 0x4fc28786cb09d2 0x3a540988e7f1d42 0x2a82287c5130162)) (q (w 0x193449248a984fe 0x143e23d850f027e 0x143c23d864d1209 0xcfc19e8e868a1f) (w 0x3afe45e89649d2b 0x232c0d582c5001a 0x4fc0588e850c9a 0x126428782e908f6)))) (q (q (q (w 0x138c6158df28a1f 0x3a162998dfc9857 0x376e1418ddb1471 0x2f4a763c00d13e9) (w 0x14cc3424ec98812 0x272c16246858356 0x113c765c0af1397 0x2b1a766c50f0066)) (q (w 0x2a245634ecf88e2 0x3b465a785351af2 0xf4a473ca8911cd 0x11cc08e80391826) (w 0x3b41c284c5170e 0xadc4ff89e5091e 0x239c2f285e91ada 0xd5c22789550a16))) (q (q (w 0xb8c176803306b6 0x4fc05886511d9a 0x143c01944738a1e 0x113c1748eca9513) (w 0x3b363268ed09d97 0x11ce2398ecb1511 0x26f2544c4191379 0x3b32765c4190492)) (q (w 0x11cc019844f17be 0x194440c44738a1e 0x207c3fb84e31706 0x138c5c147f7901a) (w 0x2f7e4b08e9c901b 0x33046754e9d8a16 0x3a2c74c8df31062 0x31cc2718aa499d7))))) (q (q (q (q (w 0x3692745ce871242 0xcfc7614da58a66 0x3b362ab848e9d87 0x194474e8ec319d5) (w 0x3b4e0cc8ed18c9a 0x4fc0588ed11d15 0x110c4aa8ed29da3 0x2c4550827f1da2)) (q (w 0x33aa768c13f08e6 0x3782675c13f0162 0x24c6758de181e6 0x2c4285844b1d3a) (w 0x4fc28784730fee 0xd6c171864d0ca2 0x202675ced106ae 0x13146db83710872))) (q (q (w 0x122c00583850922 0x17a415b8b1d091e 0xd6c1ac8ceb11ce 0x142c328864d1da2) (w 0x143c23987f70162 0x6a416248e7827e 0x239c17480af19d7 0x11cc287813f0fee)) (q (w 0x37cc6158b528fef 0x2d4e28b88e78a26 0x30ae3e480e31061 0x22244338ecb0dd9) (w 0x142c5a98e910946 0x21b2444c13f0162 0x145c28288a10c0a 0x3a7605780329b6f)))) (q (q (q (w 0x28b42464ed18a1e 0xe2461885e31da7 0x101276ac54b1446 0x351460d8a6b1122) (w 0x3b44162864d0716 0x143c058850b0066 0x18143e34ed78fee 0x11cc4444ed98f7e)) (q (w 0x3a2c22189549113 0x3c5894e8b8332 0x3b6e1638d0d0a86 0xef42808bed1435) (w 0x12340498bbf0922 0xe2c0798c1b0bc6 0x2c42858edb13be 0xbb41718889027e))) (q (q (w 0xcc057835b0ca2 0x11cc3fb8ed70a1e 0x15c58948898442 0x2224745819517db) (w 0x3b5c1718033015e 0x11ce3fb84730a1e 0x33aa3fbc3710989 0x11ce23982e91da2)) (q (w 0x22260c78d631555 0x27d2555c2e31b75 0x14d4675c0af036a 0x3574019864d1a62) (w 0x11cc6b1c2831bb6 0x217a239c50f0442 0x1bb26ddc6030c0a 0x3b464508e8b8c0a))))))) (q (q (q (q (q (q (w 0x21c26dbc5171b6e 0x180c3764ed78c16 0x1cc276ec6eb1db7 0x3b7e3e3887512d2) (w 0x3b4a770c60310d5 0x21b2769c3891862 0x21d437688671d96 0x1f240f288689dc7)) (q (w 0x257e4af84049dcb 0x1152773c0131a85 0x224623388911412 0x3462504c54b1da5) (w 0x29447434d19831e 0x36ec76b88609da7 0x389e71388089daf 0x21b2774c5450ab1))) (q (q (w 0x389c5af8ee19dc2 0x4fc23986510c9a 0x123444885389dd7 0xcc1c48a091446) (w 0x142c3268eeb1d3a 0x1944239850f0162 0x3a7630288449123 0x102420c8bd11da1)) (q (w 0xcc3268ee10a2e 0x4fc32888911dd6 0x21b2287c4730a1e 0x182c42e48918c06) (w 0x201a775c86b1da3 0x33d2776c8010c16 0x3bbe285864d175e 0x143e28784910162)))) (q (q (q (w 0x3b5a778c3890919 0x11cc2878ef38c9a 0x143e1c488b088e7 0x30ea664ccc90f6d) (w 0x180c3a94ef58636 0x1d043288d8a9def 0x22a463f4d8b88e6 0xd7c1398ef49153)) (q (w 0x1d3c45482671112 0x1d34761864d0c62 0x1cec32687550c0a 0xad464748a988e6) (w 0x22a41748671056b 0x1d34318874f0b3e 0x1d4432687550c0a 0x11cc3ab873b0ca2))) (q (q (w 0x1b2c32687551dee 0x362c0988e7f1d42 0x3552338c4730162 0x19c623986710946) (w 0x379c29480af1411 0x1d3c3a88757124a 0x19443aa8ef70c62 0x11cc39d86710c9a)) (q (w 0x11cc32687551c7a 0x22a630187548ce3 0x28e46aac7530c9a 0x1d3a6c5c4730ce2) (w 0x3a146c48529006e 0x1d4430187531bae 0xb8c63f83350ca2 0xbb43aa867105d2))))) (q (q (q (q (w 0xde23987571b16 0x38f66ec85351ac1 0xcd401b86030ea6 0xbb41748c7f0eaa) (w 0x19c42398d8b05c6 0x36e419e8e7e806f 0x181c5a786fe88e7 0x1c3c28984e30e02)) (q (w 0x19c601b87110c9a 0x8ec15f81e51895 0x36941af827f0e12 0x194437c84731b72) (w 0x39fc7618131006e 0x1a1461d870888e7 0xafc1af82730636 0x1b1c23981ab04ce))) (q (q (w 0x1be433881310286 0xca239c64d006e 0x1a1605386718c0e 0x21bc3e189690e59) (w 0x1a1416082730a0a 0x219c35387308d0b 0xd0e1a1835e969f 0x1c3a239cb5908e5)) (q (w 0x3532625c70d0c06 0xcfc6c5cd6d1cca 0x2d646254da5867a 0x11ce01b84730c9a) (w 0x2d6423984911ddd 0x334236895088e7 0x39960538d5f0916 0x2d3e43a8b4f0f8d)))) (q (q (q (w 0x159420c82490b8d 0x3bbe30287069d43 0x3bde01b8ef58e1e 0x1b9277cc0a71395) (w 0x36dc0a18e8b9d16 0x3bee239864d0ca2 0x3be62f18ef91195 0xd7c137820b0b9a)) (q (w 0x5c41108aa11b4a 0x73405388ca9dfb 0x5c477d84911dfa 0x193423986511dee) (w 0x1bbc27886c8839b 0x9cc76f86850a26 0x19440e68bf51542 0x1a16239864d1dee))) (q (q (w 0x3b7c24b8d810065 0x1a142488aa104e6 0x11cc3268ef7039a 0x9bc10585cc839b) (w 0x3b5a137cda506be 0x736239864d039a 0x173632684731ded 0x1a16550827f1b15)) (q (w 0x36061108ec314b6 0x83410d8ef90b2d 0x2a84342826306be 0x11cc0e681790c9a) (w 0xd0a342c5cd0442 0x1a140c7818d04ce 0x7342e681791b02 0x73632684731dae)))))) (q (q (q (q (q (w 0x218c42d8ecb0dc9 0x1944771860510ba 0x3a740cc43438c9a 0x296c550827f1d82) (w 0x73423983431d86 0x1a9c39443438b9a 0x18143df886310b6 0x11cc1a1864d169e)) (q (w 0x11cc77941cd839a 0x2a2436541cd839a 0x1b2c20c8e608687 0x662239c7511b3a) (w 0x29c71482c50356 0x11cc76189250b9b 0x1bcc3a5864d0ca2 0x734318874f006e))) (q (q (w 0x194432c875088e7 0x11cc38984f10652 0x1cec3ab86310e9e 0x11ce0e68d55039a) (w 0x1d34342c64d1cd9 0x1c220e6c1cd08e6 0xad429485331bce 0x1be438882e905da)) (q (w 0x73417586510e16 0xbb43878eef006e 0xad601b81cd05d6 0xad4239c6030e19) (w 0x73417582ed0e1e 0x193438741cd806e 0xbac5ac42b5806e 0x28e25a7c2b50d4f)))) (q (q (q (w 0x193476b8d5585d6 0xad60e682b5169e 0xdc0e68a3908e5 0x358c52f8512969f) (w 0x18640e6850b0442 0x2d3c15a4a5f856a 0x1c0407486f0969f 0x297c18a84e309e2)) (q (w 0x36e419a87110506 0xdc5a782e305d2 0xdc15a8473039a 0x27d4006868294bf) (w 0x39ec6dc8039036a 0xa0c7428d5d1112 0x39f40a186c70262 0x297c777861908e6))) (q (q (w 0xad40e680370442 0x6ac0ea855a88e7 0x1a9e35384728d07 0xd7a444c7270331) (w 0x36ea52fc33702e2 0xad423986a71aaa 0x2d643a642b5839a 0x19343a887551d42)) (q (w 0x1bcc17586cb0ca2 0x361a239c2b5006e 0xbac3a5817919b6 0x73415a86f308e6) (w 0x206201bc50b006e 0x1cb20e6c70b0932 0x304a15ac6c90832 0x145a239c409080a))))) (q (q (q (q (w 0x2062353cc131d5e 0x1c825a7c85d0c22 0x1ed26aac7290c22 0xad26b1c6f90932) (w 0x21ba15ac51714ae 0xad615a86ef0a0a 0x1c8637884990e41 0x142c6c0ccf50569)) (q (w 0x342c6604d879b8e 0x362e0548d1a9a17 0x272a6cec03702be 0x371c15a4da5815a) (w 0x342a15ac6511b3a 0x2b46d289ff0886 0x124465f8e8919ea 0x193401b850b056a))) (q (q (w 0x2b468d42b59b3a 0xad45cf80369a17 0xad615a864d1dae 0x37d268dc1b5189d) (w 0x16d62db85b507c6 0x5a4564c0a91591 0xad601b82b51b3b 0x369602980ad0259)) (q (w 0xad601b8d1f0569 0x347e2858cf50d4d 0x12342488b410a2d 0x443288c131a3e) (w 0x2664094812d01ce 0xbac01b815f0152 0x1f1a5a0c2b505da 0x18144334a4f949e)))) (q (q (q (w 0x379e2f1855c9a3f 0x33426fac35b0569 0x4b40788e61889e 0x19446c380ad0252) (w 0xbac01b8b411bea 0xdc6ce82b505da 0x252e221894a9683 0x31060568c410259)) (q (w 0x266409480e70d4d 0x33d43288d870152 0xdc2858df51882 0x2d0415a82ed05d6) (w 0x202215ac0371b3a 0x7a2353c6ed0096 0x88443e41e9843a 0xe962a283a490fb))) (q (q (w 0x38aa5a0c8451235 0x14f43564c4184ca 0x61e0c384608d5b 0x79a230c53f0b51) (w 0x50462a41e78a7e 0x31560a088848b53 0x17926b2c18f1ac9 0x59447b4d878a66)) (q (w 0x310619d8c4091ef 0x4b20c3c541030d 0x36026cec12919aa 0x5940b481310c9a) (w 0x142c01b815f0ca2 0x142c3288d8082bf 0x2d4e3288b5282d3 0x2d4c248800501a1)))))))) (q (q (q (q (q (q (q (w 0xdc0b4809f025a 0x82c0fb416982be 0x36060758ad296a7 0x5a268ecd1d1b8d) (w 0x360456a8d1d0c9a 0x2b2401b82b502be 0xc520b4c15f006e 0x39419b8129056e)) (q (w 0x142c1758cf51d76 0x57c6c0816905da 0x57c56482b5006e 0x351433d415f806e) (w 0x2b40758ccc82d3 0x2b41628169199b 0x57c15a803706b6 0x57c05682b51b3a))) (q (q (w 0x6d471e4169806e 0xb0455582ed066a 0x2b40b4828313ea 0xde01b82b502be) (w 0x28fa0afc2110331 0xddc1d741698096 0x1b6c30386ec8423 0xbb648e8d5a856b)) (q (w 0x397236dc59f1071 0x924640487990f2 0x28fe07684d6923b 0x20ea68ec0db0e65) (w 0xcf46e64d9d8ca6 0x20242098dee9b8f 0x37d637688610d4e 0x38ae01b86531231)))) (q (q (q (w 0x145a495c1a31255 0x256441f447388e6 0x39ee0d88d429cbb 0x1ed63da84970f71) (w 0xa0c29a8d5d1a61 0x39f620c8df29abb 0x1b4a65fccbf0e49 0x27745394e8599ba)) (q (w 0x3b9a4e3c44f138e 0x2e3c6128a09039e 0x282622784d4839f 0xb1a750c05111ad) (w 0x6d41c78d031bce 0x342c0968cd116d2 0x2d541ba4de7815a 0x2c5e2488b1696ab))) (q (q (w 0x1e3e3c780371081 0x2b1a757c6031079 0x19bc0d04ebb9406 0x6160c281a18cc2) (w 0x61429d853f17ed 0x8a4100828f0372 0x79446b8a8d0612 0x159462d418581c6)) (q (w 0xa3e3da87c68373 0x14ee41b8605107d 0x19be6e48dbf0e89 0x20fa3dac04b11ad) (w 0x1440c24a8d9d5e 0x1e240fe877e9d5f 0x1e3c3288e2b0e6e 0x26d20fec1310ca6))))) (q (q (q (q (w 0x7f60fe835b015e 0xd6e32980371519 0x16a39bc491175d 0x14a4213435b86b6) (w 0x1e2671588cc8eff 0x33ac1ad8ddb1ab9 0x14ea3c4c35b0f12 0x2336329805b006e)) (q (w 0x2bc160827312d1 0x35763c787b90e4a 0x1d1a0fec1fd1199 0xd6c0fe8de71aba) (w 0x194c7158651119a 0x35763c4805b006e 0x9fc0cc8ec310f1 0xb1416081ab1daa))) (q (q (w 0x20d441d8839015e 0x664761826e90f3 0xb1416081ab04fe 0x357443c8533015e) (w 0xd6c0fe88350f1e 0x194c7158651119a 0x7f63c4805b006e 0x6d41c78d030abd)) (q (w 0x38ac46681fd175e 0x2aaa0fec65100b6 0xa0c51c83571c7a 0x9f448d426f9dae) (w 0xd6e0d882bf1806 0xd5c69d81ed1bd5 0xa542a1835b06b2 0x9be0fe865104de)))) (q (q (q (w 0x6642b289a30dc5 0x9fc5a08d5b1d02 0x96412f82530476 0x7f43288ed71b3e) (w 0x14ea1abc1fd08d6 0x11ca1abc3570ca6 0x2bc00a8ea319ea 0x194c5cf8b591a8a)) (q (w 0x246c13f825f04de 0xafc6018c110a86 0x19440fe81b1052a 0x246c13f8a8d06ae) (w 0xafc14a8c030a86 0x194c32883570362 0x3a8c6fc426f83fa 0x12342488db686af))) (q (q (w 0x44568865306ae 0x18c609805f1d46 0xd640d7823700aa 0x9bc175865103fa) (w 0x178c5a6867085d7 0x7bc29c8ad1058e 0xd640d882311a76 0xba40fe82eb1cf6)) (q (w 0x219a1abc65104de 0xd5c43a886d12d6 0x14a469d81df03de 0xbac0d88e7b0462) (w 0xba41ac81fd0ca2 0x194c29d82eb84de 0x7bc4b5883886af 0x39ec118852903be)))))) (q (q (q (q (q (w 0x20ec6e683570362 0xd6417482eb1082 0x194c0fe826f05c6 0xb7c46041fd8ca2) (w 0x39cc73a873c84df 0xba60aa86d485c7 0xbae3d781570df1 0x28a21abc3231a59)) (q (w 0x117c18c435980b2 0x117e18d8a4886b7 0xca174c2e90df5 0x11ce24884970916) (w 0xc2a371ce490e79 0x281c3d9430b84e6 0x1e3e72587d08f13 0x21e60a881450e25))) (q (q (w 0x5143a046e38dc6 0x5143a648cd8f9a 0x2b9c3e6491b8fae 0x246a4d1c7d90fa2) (w 0x190443a4a078c0a 0x292671183089453 0x16f2546c15b1a95 0x2d062718aab8646)) (q (w 0x34ee12e81a30461 0x29943128a4d0c89 0xc8c36280e1069e 0x2aac4314625893e) (w 0x357676c86050fae 0x1c6a6cfc99107fd 0x209a6dbc7e109e2 0x35763028d5d1c62)))) (q (q (q (w 0x376e0ac81570d8d 0x379e3a78bef0e81 0x1b526f5ca030a01 0x53e717871b029e) (w 0x37e63a581450fa9 0xfe2715c3230d2d 0x22ac1834e2f8762 0x5ac56448ab869e)) (q (w 0x39260b0812c9c63 0x2352725c2a30579 0x6bc0db4ec18506 0x2ea61df8ba89d97) (w 0xa2276ac56517f5 0x63c0c682c31b4e 0x369e2a285831a06 0x277a76fce590449))) (q (q (w 0x1b72771cc1b08aa 0x6547334ee7910a 0x340c1614e678a86 0xb0e61285e30abe) (w 0x17aa700ce010f65 0x11b406545eb84fe 0x28b67748a2c9de7 0x3ba624085391159)) (q (w 0x240277bc2470b85 0x112c5714ef98892 0x34663518d189df7 0xe0c77eca6b16b5) (w 0x3c061dd89dc9dff 0x29ca781c3b114f9 0xf6c5f24f058896 0x279c57f4f0791fe))))) (q (q (q (q (w 0x1e42784ca03158e 0x3c2e3d686d1181e 0xd62786c14d0d8d 0x11345094f0f8142) (w 0x54c3644f1186e2 0x3c343784f138292 0x1ba40a9870a9e1b 0x3c5e54983529e2b)) (q (w 0x2e4a78ccc2910ed 0x2fec3d34f1b8716 0x1f2278ec7970da2 0x1c643e087c31afe) (w 0x1e340088b0c9e3f 0xf1c2034f218142 0x3c960558be69e47 0x1962793c24f0da5))) (q (q (w 0x39c2d34f298646 0x34415280948b4f 0x2740944f2b8196 0x3c367898f0c9e5b) (w 0x1f02789c6090f49 0x26343c94f2f97de 0x202c5f78830931b 0x34744184f3190d2)) (q (w 0x339667288289a3b 0x2252799cf310996 0x347479848958022 0x1f0425e87189a3b) (w 0xd3a79ac7b70f66 0x370c4184f379526 0x3ce63ab88691016 0x3cee0a081370d91)))) (q (q (q (w 0x1c2279ec4431549 0x20e43ec886706ae 0x3d0630987d69e7f 0x225433d4f438f26) (w 0x21045c287e09e8b 0x370450b8746970b 0xd5c3794f479072 0x3d263a3873d0eaa)) (q (w 0x1d1a7a5c6c50e79 0x372e75187031b96 0x1f62466c8cd0ff5 0x1f42751c839028a) (w 0xd5c3804f4d828a 0xd5e410882f0fa2 0x3d3e3e683231d71 0x1fec3e681590db1))) (q (q (w 0x20ec79488389ea3 0x5643e84f538fa6 0x5643734f558dba 0x3d1e7a388209eaf) (w 0x1d127accdc30ea1 0x3a8c3a74f4d9e9a 0x3d7606a8bee9eb7 0x1c8a7afc24711ad)) (q (w 0x1cf27b0c745026e 0x4ce38d86fb0266 0x1b9a7b1c13d0de1 0x235c3ec815918c2) (w 0x4b4022805f00b6 0x3d0a7b2c1310142 0x1f427b3ce7902ae 0xc8c6724c17982e))))))) (q (q (q (q (q (q (w 0x3d3c4054f698fa2 0x3c4e78988669ed7 0x1b4a7accf591055 0x1ebc175815918c2) (w 0x3dbe0a28b829edb 0x141a7b8c94b14e5 0x2d9c29983e71406 0x3dd60f2877a9ee7)) (q (w 0x14027bbca9311dd 0x2f9a7bcc36b06da 0x3df60ad8f7b8142 0x19244048d2d0dfa) (w 0x140c3fd87cd0646 0x3d5c41c4f7f8c9e 0x55c63087089eaf 0x3fc64b4f819eae))) (q (q (w 0x31dc63a8f769f07 0x31da63ac5031f06 0x31d27c1c50302b6 0x1bb263ac6490c9e) (w 0x1b3437086d70ad2 0x2a4a2b4c3230dbe 0x35447781290142 0x3cfa366c3b3099a)) (q (w 0x5746d286cd18c2 0x914120823d0ad2 0x137463a805b0d8a 0x19247bf864f0a06) (w 0x144c312805a8ad3 0x1d8c41783571f06 0x15a441087e71046 0x15a6324864f09ba)))) (q (q (q (w 0x376c38181530dbd 0x1b360988f7b0c4b 0x219a370c13115a5 0xd5a3b1c60917de) (w 0x1b8406a876318c2 0x4c43668da50242 0x3dfc32784dd0ad2 0x2ebc6ae43578c92)) (q (w 0x1f7c3e983031262 0x1bec7c1805a8ad3 0x5a63e9815502d2 0x1b3636a8da51261) (w 0xecc2b4813102d2 0x19241ab87d10fb2 0x29a20b4c64f1efe 0xf9c1ed85950bc6))) (q (q (w 0x122c24684690a02 0x3df47bb4357815a 0x193c32483570a06 0x4c4792456982d2) (w 0xd5c49845698ad2 0x193c0b485690c92 0x184c43141698ca2 0x34e45c286ee86af)) (q (w 0x2e341ab45699082 0x15a40ae8da50f5a 0x5a4327850309ba 0x16f440441698ca2) (w 0x1cf46e187d88ad3 0x2a2a5c2c7cd14d3 0x3a8a545c51316ea 0x3d344104b759b86))))) (q (q (q (q (w 0x14cc1f38dea98eb 0x240c2f44d3996ce 0x37ae79e8a729bb7 0x3a8e3a38b410ea9) (w 0x38ac792cdc31071 0x15a61918ea30ad2 0x29c751cb270915 0x1d3c7a483b3124e)) (q (w 0x2dd426e8569119a 0x2e1426e8569119a 0x38fa2b4c64909ba 0x29cc2218b75954a) (w 0x5a426e85691a72 0x2a2a2b4c6490c9e 0x3d344178b858646 0x15a441087450fa2))) (q (q (w 0x5a432784dd0c92 0x3aee2948eba8ad3 0x1e6a2b4c6510ad1 0x137479c4f3f8c26) (w 0x181432488749e73 0x193c79c8d3910c6 0x1b9a0b4c56902d2 0x25545aa456997de)) (q (w 0x13f427f8c2896ab 0x110c70289550912 0x3c4c2cf86bf15da 0x3d3a576c4dd1cee) (w 0x2ebc5764c2989ba 0x3d12576c1691852 0x5845f34c2981e2 0x1912614c0ad1852)))) (q (q (q (w 0x1f7a298c3070a62 0x30a45ba4f3993c2 0x280c563844311a6 0xc0c26e8aed0a6a) (w 0x2bb60b484dd1ed2 0x3d2673b86591e25 0x3c4a5f3c0ff17cd 0x19527b4c9271b86)) (q (w 0x194c576c16915da 0x3dee0fe89069eef 0x70c310876d0d59 0x14442e089bd0736) (w 0xc9c207854b0b3e 0x234c73b8f13064a 0x3dec0fe8f491266 0x2bb40b484dd1eee))) (q (q (w 0x18862218aa68b83 0x3dcc539894b0e51 0x252e2e0860509ba 0x2cec310c6211601) (w 0x2a9e26e884d10ba 0x188626e862116a9 0x1d943f588430be5 0x211451783930fae)) (q (w 0x13fc55384dd0c42 0x1704302894b09fa 0xaec6984aa782d2 0x16e45ad848d0326) (w 0x28bc5b385330706 0xc8c3ea89310fae 0x18144a584ff154e 0x1cc24a5c1690b82)))))) (q (q (q (q (q (w 0x2a9e4a584dd1ee2 0x17bc79e80e31bb5 0x137432284dd0646 0x234c61487550646) (w 0x2a9c27e84ff0c42 0x5a4181894b0fbe 0x369437246218b82 0x35740ac81311236)) (q (w 0x234c30288370fae 0x2b45f3494b8606 0x38ac3aa4aa79e8a 0x1f7c4698aa715db) (w 0x140c69c894b107e 0x34c2310c5c10c42 0x18824a5c1970a86 0x7f44694be78ca6))) (q (q (w 0x18845f38d391853 0x265c5b346218b82 0x13741918605104e 0x194c69c4997905e) (w 0x2f9e302882696cf 0x20bc4cb87d116ce 0x192c2e0c5c10c42 0x1f6c32c87d88c43)) (q (w 0x2d9e1cd86ac932f 0x219441c8f811705 0x10342234d5d97de 0x15bc0df86b6888f) (w 0x144c22e88ef0d8a 0x117632386450b46 0x111e22c840b088d 0x117409888f91ce1)))) (q (q (q (w 0x196441d87691096 0x17c52c445d8bae 0x91c127805b0dce 0x55c7b287088b47) (w 0x219441c85a30d8a 0x265c6ae80d508ba 0x70c5b3445d9e9e 0x103c4de8511176e)) (q (w 0x1f343ed87d90fa6 0xc8c19283270eba 0x18642a5845d0387 0xc9e32c8f58864b) (w 0x21943ec8f6f0e9d 0x3d1c7b58327864e 0x140c69c81c3064a 0x5a426e854b0c42))) (q (q (w 0x1e5a192c5c10c32 0x1e9222ec8010c26 0x1b922d1c85b0c26 0x4c40ae86c5049e) (w 0x265e51d8ad291f3 0x184c42e87d711f2 0x110c0b484dd0242 0x18842818aa714e6)) (q (w 0x38ac3a04325864a 0x3d1a47cc7fb0f9a 0xbcc6af4327864e 0x29641718b8294b3) (w 0x2a9469287510e8e 0xf9c1ed85950bc6 0x29cc22184690a02 0x23e42e084dd064e))))) (q (q (q (q (w 0xc9e0b48621064a 0xc9c1918deb0e79 0x2e0a192c4dd064a 0x33a43a84327827e) (w 0x217430987a691f3 0x2d9e30986d094b3 0xc962e0864d0649 0x305c55dc8951575)) (q (w 0xfa428a81311eaa 0x29cc234850107c2 0x1884410840f09ba 0x5a4192882b0ff2) (w 0x34720b4c5c10c9a 0xc960b484dd1ee6 0x2b42e0caa50ead 0x18843258e5a8c43))) (q (q (w 0x2d541c18443091a 0xc9427e84ff145e 0x5a4418885909ba 0x285c5c68756864b) (w 0xc9469c88690766 0x5a4418880b09ba 0x218c3028874864b 0x305e30987ac8c43)) (q (w 0x5a4192864b0c41 0x218c5538c1699d3 0x140c53984430b82 0x5a441884dd19d2) (w 0x1afc4244169864a 0x170609b8f62864b 0x3d42553c51b02d1 0x28409685bd00a6)))) (q (q (q (w 0x305e3e6832302b6 0x305c3a088cd1515 0x20243e683230ff6 0x33a62f182c6982f) (w 0x34766688c43001e 0x35468e87630241 0x56c0508129025a 0x357679287468ec7)) (q (w 0x16a149c2931265 0xb14608819b12fa 0x1fc0418045018e 0x35740a2874f19f2) (w 0xee414980a71c52 0x182432a8aab0262 0x2bb441f429394d2 0x1d8c149897d8fbe))) (q (q (w 0xf8428184dd182e 0x131469c850107d2 0x5a45538f7908de 0x4b468e8e548527) (w 0x2a2a3b1c15b0142 0xc8c3b187451e9a 0xa4c41787d11042 0x3de428184dd098a)) (q (w 0xa4e553816908de 0x39c236dc6db1075 0x21923b1c5130cb2 0x70c7a98763155a) (w 0x186425b86491e9e 0x13742a58d390526 0x70e55381690922 0xa4e0ad8a3b0251))))))))) (q (q (q (q (q (q (q (q (w 0x2dd23b1c60510b9 0x35409242938526 0x4c47a68f550a62 0x1f4441083230a26) (w 0x2b1c2218d2b0526 0x49626284910a6a 0x7d406482c712e1 0x178c02f8005001e)) (q (w 0x4a40968105163a 0x2840ad85950b32 0x11bc26283030527 0x38b45038a508a63) (w 0xf9c248853112fa 0x3d34289453187b6 0x49429888210526 0x124418184dd098a))) (q (q (w 0xf6c1f38f790a06 0x2a9c0b4846f0a02 0x29dc37e41258386 0x3d9a4bec7cd0a63) (w 0xb8c2894a079b4a 0x184c6a7812094d3 0x190402d4aad8c72 0x2ab641b8aad15db)) (q (w 0xd341648d0b1229 0x1894587805b048e 0x192441d8aad0262 0x2ab625b87d30646) (w 0x144c0988a070c49 0x2dd625b849109ba 0x2b433d80ff0259 0x5a42488782982f)))) (q (q (q (w 0x55450386d49abb 0x2dd437d8d5d0262 0x70c09284b7155a 0x16a0e1c169154e) (w 0x20ec1238a0788d6 0x23bc11d82c90c92 0x4f46ef879d0d8a 0x1f4c3a387030646)) (q (w 0x12dc0e18a69096e 0x2a9c24884dd024a 0x7f4499412582d2 0x2ab65968cd08387) (w 0x3952596c44319a1 0x28409480d5155a 0x5c60b881fd11ee 0x7f47b48f7b0249))) (q (q (w 0x3de423784c502e2 0x5a45538503024a 0x4940fe8e5509ba 0x20aa0b8c1250c9a) (w 0x30a2556c7f9081e 0x2a9c0b88d390c9a 0x4fc3a84125824a 0x2dd679f882682e3)) (q (w 0x28409480d51e61 0xecc50b875702b6 0x285e418880b10d2 0x144c0a282930ead) (w 0xc0c26e84c5142e 0x2f7442085030922 0x14041f388591ef2 0x4943f0816908de))))) (q (q (q (q (w 0x29dc3884293954e 0x13743f08293096e 0x2a9c09288410922 0x7f472d416982d2) (w 0x5a43268169024a 0xc843028730824b 0x347c42d41699292 0x1d040a086d88527)) (q (w 0xe1450046d98f9a 0x252635f8f1290b7 0x285e4108cc10a25 0x29862a1854514c1) (w 0x1f4c39281370e8d 0x2d846084a778dc6 0x1d8e3b1886c954f 0x1d420b4c30302d1))) (q (q (w 0x215268fc741081e 0x2bc5cb4d5d9d3a 0x189417487d2972f 0x376e309879c85d3) (w 0xc1a6f5c5331dfd 0x230c3ed4e9d9b92 0x3c962078e709187 0x168c22e8b210bc9)) (q (w 0xa0c5b145e58a6a 0x12f439e4b219462 0x2d8e3e687d90e36 0x1eba798c64f0a05) (w 0x3cdc4984f1f9e3e 0x2bbc6c28e109e6f 0x12f43ab4e119bee 0x5243894f3d90d2)))) (q (q (q (w 0x14c7864f458de6 0x3d127a3c0ab025a 0x202a099c1330b82 0xcbc79e45c196e6) (w 0x1cac1d98c3c96e7 0x77c2e08b730e66 0x37dc11d805b17d6 0x2d8c79b8f171c22)) (q (w 0x2e345d78c3d89ba 0x140c28d8f310a0e 0x265c6fe8c3c9c23 0x384429a8a730886) (w 0x4947988f1f0a0e 0x140c28d851f09ba 0x1c6c0a386cc932f 0x265c0998f470df6))) (q (q (w 0x140a366c5030a3e 0x3d2472d451f8a3e 0x9340c38586932f 0xcb44ce83b312ea) (w 0x2dcc39987310e56 0x265c5778df70b82 0x61e28184dd16c6 0x25d624685571a19)) (q (w 0x61c14180a7058e 0x140c79084b10a96 0x234c6b08e64830f 0x141c28f81870a6a) (w 0x49478f86cd0962 0x61e26e85031e62 0x1d5c3a78d7f0ea1 0x265e5b18e05026e)))))) (q (q (q (q (q (w 0x265c14180a71521 0x1b342588f21030e 0x140c09284dd1e3e 0x2bac3e141879e62) (w 0x1b363d987c10f92 0x61c4cbc469159d 0x49476c41878a06 0x27d24cec1871ee6)) (q (w 0x126c09649d593aa 0x89224dc8d3015a 0x22540e98c5910fa 0x193c2cc8c0703be) (w 0x147c34e83e907c2 0xf9c1ed899d125a 0x338c28189970a0e 0x267424d851b030e))) (q (q (w 0x147c28181871ee6 0x1ccc09b87e0830f 0x2844c081288937 0x5343a28701161a) (w 0x339228fc1370292 0x1c8c19784dd1e62 0x26060c387d11062 0x14624cec1310a31)) (q (w 0x24b434e899d0a3e 0x20ac28383e707b6 0xcbc4c0864f132e 0x20c43db87230fa2) (w 0x140c6718125030e 0x1eb20c3c5030ca6 0xb3c3d3435786ae 0x1444c945078e16)))) (q (q (q (w 0x1f5c4c987928a3f 0x192c0c3469d98de 0x32643dc41878a06 0x13124c0c7b30da6) (w 0x264e7bc846f0c92 0x61c327815b171a 0x26761408c86932f 0x2da2548c88302f9)) (q (w 0x2a441308acf95a2 0x662577c9970c9e 0x7b4140838f1276 0x25f2586c317062a) (w 0x2a424bec7fb1d06 0x2522548c9970c9e 0xa0c539897d0886 0x2a440b78a4f062a))) (q (q (w 0x42c098812509ba 0x61c327864901fe 0xb440b78ee69293 0x20bc5d9879b142e) (w 0x16c4a487b70fa2 0x49426e864915de 0x193c07f810b0262 0x2c347344949830e)) (q (w 0x192407f810b024a 0x2ec0628c1106e6 0x193c23785011326 0x208205dc949030e) (w 0x294436f497d8a26 0xc5c0ef8225048a 0x13744c08bb31262 0x25f402d86490922))))) (q (q (q (q (w 0x5bc05d805b18b2 0x13744a484911326 0x3fc0858131024a 0x2ee4cb81870c9e) (w 0x1f245d986491cb5 0x49408580ff0176 0x2c3c36940bb830e 0x9842d549499932)) (q (w 0x182432487c68b57 0x16ae36985ab0f22 0x13744a4873b1482 0x1f041d9864f0f72) (w 0x1cec78786d29293 0x2524175814502b2 0x2ec3d987af0f72 0x1b2a175c1250c9e))) (q (q (w 0xecc78949499932 0x1824368497d9482 0x241c4a4897d0dda 0x267418a49499266) (w 0x13744a4497d862e 0x193c05d82eb15aa 0xa0c6354993830e 0x19241758993132f)) (q (w 0x2676130852a9327 0x26741dc49939326 0x2ec1758ad51326 0x3952175c1870c9e) (w 0x4943db8649132e 0x193c4c042eb85d6 0x3d741ad498189ba 0x1b7c4a482450506)))) (q (q (q (w 0x31643fd88390fa6 0x29c4ba89f486b7 0xa0c28984911d32 0x15a664c856892eb) (w 0x16c1ad89751291 0x2604327864915aa 0x2ec0c3812509ba 0x3694734435b85d6)) (q (w 0x31cc17785cc9293 0xc122e6ce290f7a 0x11dc28083e11a3a 0x29c2e680390226) (w 0xc6c3c88bef01aa 0x1cec5278a8b0c12 0x2ec26e87c71292 0x1f243d987c106b6))) (q (q (w 0x61c32787b90f5e 0x7da182c649024a 0xf8451045cd8072 0x173408984770a02) (w 0xc5418b82811ae2 0x2fbc06a8a8b0636 0x144a2e6c4dd1e26 0x214c26483f5088e)) (q (w 0xecc5f780df0b9a 0x241c49380511e26 0x24cc53085d708f6 0x2ec1ad8ad500b6) (w 0x61c17583050c9e 0x33ac72d893109ba 0x395206fc649060a 0x1924175c7b719d6))))))) (q (q (q (q (q (q (w 0x1cea06fc12501be 0x1ebc3dc81451eda 0xd6e3278932860b 0x2ee0c380bb15a9) (w 0x2ec4988145124d 0x494327830506b6 0x37c1828ceb01be 0x2ee32481250c9e)) (q (w 0x49476c8dfd11a6 0x234a05dc0bb0a6a 0x49476c85351642 0x20da06fc5351406) (w 0x221436f435b9bb6 0x1e5c60a86fc888f 0x252630987928b9b 0x2ea4bacd2b14d9))) (q (q (w 0x181441740bb8c92 0x3944b74981904e 0x2ee32880ba92df 0x13f427f8d6716a9) (w 0x110c75d8aea9327 0x1f043e487c30d7e 0x3ae250bc4dd0f66 0x22342f946c38d86)) (q (w 0x219c3ec88650996 0x1afc3f68767108e 0x28bc1c986c31cb6 0x110c26e85430bc6) (w 0x146c77f8a2e8727 0xe4a192c907064a 0xe4e2a1899319d6 0x2b1c22184dd0649)))) (q (q (q (w 0x195467584fd0726 0x4940c380bb142e 0x1a945e589bc864b 0x103c19585870a5e) (w 0x1f0c3dc83b30cb2 0x1f043dd87c90f5e 0xe4e2a5875b0f66 0x210441c8aeb1075)) (q (w 0x15ec1568d6c8a5f 0x237408281ed0c6e 0x178c18a8313071e 0x15ec6cc41058bba) (w 0xce419d81990366 0xe4c5398543020a 0x41626e85d70c96 0x18d41c9c38f11b9))) (q (q (w 0xcec6b64105820a 0x17ce0d38c268bbb 0x19661c781b30ac1 0xc9405d8125020a) (w 0x55c6174105830e 0x1f3440287970dfa 0x144c29746a58ff6 0x14ba361cebd0262)) (q (w 0x3fc03d83b90ad2 0x1a9436184dd01aa 0x123c055800700b6 0xfa41c78ceb19a2) (w 0x124425b8ba71102 0x1b342a1858f14e6 0xc9432581050a52 0x137409280bb030e))))) (q (q (q (q (w 0x15a626e8a3a8a5f 0x1b6c42046c3862a 0x110c2f186c28db7 0x2ec29486cd0a5e) (w 0x6ac15f452f824a 0x157a361c2831b6a 0x35b42bd838f035a 0x1b3429783390676)) (q (w 0xc9405d81250a52 0x91c72b452f830e 0x1f0c3dc805b0d9b 0x1ecc3e087c90f5e) (w 0x22361c78bc08ecf 0x1f4c41d89151181 0x1f4c3a38703027a 0x12440728a69122b))) (q (q (w 0x21f4626812e9327 0x285e0ae80ab062e 0x4c450b85131229 0x33ac02d89931d7a) (w 0x2f8c1f4864b09ba 0x28321f4c4b70922 0x15724bac28312ea 0xe3c0cc857b035a)) (q (w 0x2f8c44683e90676 0x280c28083730ece 0xc9432581050a5e 0x41605d8187024a) (w 0xe3c0d98a9b0abd 0xc9641588290b3e 0x20841928a470ef9 0x20ac2cf82eb0c96)))) (q (q (q (w 0x1fe441887d11052 0x41605d8125020a 0xecc2c385290cb1 0x1ecc3e087c90f86) (w 0xc542f18cd085d7 0x349c0ec835f01fe 0x19642af858304b2 0xbac19b838f0366)) (q (w 0x16c01b8e6881ff 0x29426242eb8f72 0xc96539848f08de 0xe3c19284430ad1) (w 0x178c45643e99ef2 0xbac19b83e9062a 0x3de41c78325024a 0xc94234850106e6))) (q (q (w 0x61c3298f7901fe 0xe3c09280bb020a 0x9640ef8bea81ff 0x366429485830b12) (w 0x3952175c1b30cb2 0x2084175877d006e 0x20ac2cf86531ef2 0x2ec07f88311052)) (q (w 0x3fe082864d020a 0x37a082c0e50de9 0x184c3c840df81fe 0xc9602f8c1685d7) (w 0xbac1928f6f0e75 0x1ecc26e87af0ece 0x192c32687b90f86 0x29c42f243258f7e)))))) (q (q (q (q (q (w 0x168c1ab8a590b3e 0xfa626e80bb01fe 0xfa44ba80af13a9 0x61c05d80df064a) (w 0xc9607f8535024a 0x1edc41389971e7d 0x3fe07f8125064a 0x1f443258a471041)) (q (w 0x1934418859f0ff2 0x20a441580ff0efa 0x2ee05d80df064a 0x39a206fcd391db1) (w 0x61c6b38a2f172e 0x2ec06f81250f7a 0x8ec5f540df824a 0xf9c1ed892c81ff))) (q (q (w 0xfa62348ade864b 0x29847848d671bd5 0x2ec32788d30a66 0x2e5c517452f830e) (w 0x14bc141894b1ace 0x234a297c0df030e 0x15a605d852f1a72 0x13140d48e291ad9)) (q (w 0x301c05789d513ea 0xfa42808b2107b6 0x14bc2b480bb1ef2 0x14be32580df81be) (w 0x494175c2eb0f7d 0x15a629780bb1a72 0x39418b810b1841 0x77c4d381048217)))) (q (q (q (w 0x3d0c02d82470216 0x147c3a8410b94b2 0x349228fc85d0f4e 0x117428f82470246) (w 0x16c44a81050d3a 0x39d45c1410583be 0x42c28f869d122a 0x137408284b70d4a)) (q (w 0x19242cc81df00b6 0x37c0c38569064a 0xfa428083db07ce 0x193429780bb1a72) (w 0x2e0c3e1410581be 0x13743d987b9060a 0x14bc06f8649024a 0x36d405788b88217))) (q (q (w 0xf6c2ca810b180e 0x37c1f4850107ce 0x193408280bb0a5e 0x12f43ec40bb81be) (w 0x93c1a940df8e36 0x1b5443e8c36820b 0x1c4c0a686ca8217 0x3fe07f83528247)) (q (w 0x49639681511075 0x61e41f81450ea9 0xc163ce81450e71 0x21c2091cf3b0245) (w 0x1eaa192c6090c1e 0xc943d483e78c06 0xaec006823887d3 0x12f60068cb88577))))) (q (q (q (q (w 0x16a280c0d5099d 0x58438d452f846a 0x17962738a788ad3 0x8dc02d469d8766) (w 0x1d9e30a87968d4b 0x23fa3bec0451bdd 0x1934192485d8776 0x22e60068c00911b)) (q (w 0x2e9c29c8a6b1849 0xe2442883bb0782 0x8ce119805a922b 0x21ac1a9823b048e) (w 0xb3c29c85930ae6 0x1c342b0855f027a 0x3400987dd1c9e 0x3b8c44680ab014a))) (q (q (w 0x378c1c48325122a 0x1f72446c2af1b8a 0x192c22049158c9a 0x21ac46486ea925b) (w 0x20f46cf870d0842 0x12bc25484b7174e 0xe2419288510922 0xabc6e2888d11fe)) (q (w 0x22344e088951bc6 0x10861578dc51bc6 0x223612383b71181 0x14524bac64910d5) (w 0x12dc5b4499389ba 0xc946e28de3132f 0x269e6f180a5055e 0x2c424eac64b1079)))) (q (q (q (w 0x12843464a0386ee 0x2bcc1e78a17893a 0xfd46ef85171706 0xb3c2078353049a) (w 0x2bcc5918a16949f 0x103c6ef85171706 0x19343ee82e3049a 0x20f4324886b10e6)) (q (w 0x269c38683250c96 0x201c42787f10ed6 0xd4c1578e4f0842 0xb8c52782cf07e2) (w 0x21ac439864d0fba 0xc94325883d0c92 0x1fc43b589a70e1a 0x393c2108807109e))) (q (q (w 0x1a4459c43f1855e 0x127425084ed0cce 0x103c1f885171706 0x20f4435887305c6) (w 0x213c32586490c9a 0x185419286130fe2 0x269c3868421100e 0x39c5bc8b3887e3)) (q (w 0x199c397882d0d22 0x137427884ed09c6 0x145c5c1849d0942 0x185430987f1109e) (w 0x103c1f889a70e1a 0x27544398421100e 0x138c64c43f1864a 0x24540ab89d48843)))))))) (q (q (q (q (q (q (q (w 0x269c386832507e2 0x16a192c32512ea 0xb2411d83f19806 0x8ec12483f08d23) (w 0x1464348834e8493 0xa4448b469186a2 0xd441a982070376 0x81e12385c3044e)) (q (w 0x21aa4bac6c510e5 0x1f7412789a78c9e 0x192c19287a903fa 0x1e2c12389a693ab) (w 0x1f744ea86eb11c2 0xc943d480ad03fa 0x3692470c64b0d42 0x33545ce49a782d6))) (q (q (w 0x2b476b812d0252 0xc943d4864b0d42 0x293e44e870c93ab 0x23844ea813102ce) (w 0x192c0fe87dd10e2 0x14e2470c3250f52 0x35bc0e886a31256 0x6c460882c713c6)) (q (w 0x315402d80af0d47 0x21c4428870d05be 0x1a840fe87dd1dae 0x1d4c19287a90c96) (w 0x12c45b4492b91c2 0xc943d489d5814e 0x29a632586a11dae 0x1d4c0a088ef10e5)))) (q (q (q (w 0x1c3416f87c511c2 0xc943d481fd0fba 0x3b74495864b10e2 0x1a8476b89d50c96) (w 0x24ae19287a90c96 0x8ec4eac52b00b5 0x24ac76b83531182 0xb7c4708753027a)) (q (w 0x7f43ee8a690e1a 0x192c43883250f52 0x1f72470c64f10d6 0xc943d48037048e) (w 0x1a8201bc8e1107a 0x71c583492b8c92 0x171c034851507aa 0x71e20c81430b8a))) (q (q (w 0x29a602d80a31821 0x1bac12481c7008e 0x238441e87f1109e 0x1ea4179864910d6) (w 0x29a20e3ccb5064a 0xc943d4880700a2 0x32743d44249996a 0x124c0e38cb5064a)) (q (w 0x20f424a88eb1a2e 0x11ec308860711c2 0x51448a4a698ea6 0x1f12536c8e1107a) (w 0x95412d8d6f12ea 0x6c460182bf0476 0x1ea432687dd05e6 0x81a4bac851064a))))) (q (q (q (q (w 0x1e2c01b8227037a 0x21ac3b5884f12ea 0x19343ee8a6d0c92 0x29a412441bd864a) (w 0x18443a981c7037a 0x124c24c84950c0e 0xbcc23d8cb5107a 0xc943d488e11a2e)) (q (w 0xf542e241bd91d6 0x2f5a0e3c4150a2a 0x1441fb4207815e 0x102c27085148493) (w 0x122c15085fe87ab 0x7f43ee42a18582 0x17fe48a83250f52 0x1ea460180af1969))) (q (q (w 0xf6421c48eb864a 0x1ea447588ba8873 0x22ec3d448eb864a 0xc943d480a9064a) (w 0x164c45e8400922b 0xe3425e85610a72 0x32d40de81b11a8a 0xc943d480af1036)) (q (w 0x17fc48a8753028a 0x21aa48ac8e1107a 0x250c2b1857304a2 0x1ea40578cb5002a) (w 0x20f4475823b064a 0x22ec48a880711c2 0xa128c3250f52 0x298c3e240038132)))) (q (q (q (w 0x17fc470883d03da 0xbc41738c710592 0xc943d482f30e1a 0x360a3e2c87304a2) (w 0x1f1407f48eb81d2 0xb24179870d02ae 0x17fc470883d04a2 0x293a128c3250f52)) (q (w 0x30446d580a705c6 0x17fc1a388e1107a 0x8c411d88710d42 0x1ea41288ed70362) (w 0xb8c1a947c5864a 0xc943d480ad014e 0x17fc1a388e1107a 0x1bac0ac8352922b))) (q (q (w 0x74414d8c7104aa 0x1f141648915058e 0x238441e82310476 0x3b5c0d886a10bfe) (w 0x1f1619287a904a2 0x214417786a31735 0x3b5c0d882c5068e 0x17fc19287a904a2)) (q (w 0x31c40f68b9a8d47 0xb1c14d87c50d46 0x94476b81b1058a 0x1a8405783250f52) (w 0x94619287a904a2 0x1c32351c6491dad 0x5140ab8753013e 0x238441e83250f52)))))) (q (q (q (q (q (w 0x2a43a947c58bfe 0x88a48ac3250f52 0x1144b242238376 0x47c0de8b5f100e) (w 0x1f14470883d122a 0x21ec0f2833092eb 0x1abc2e18a4d1bf6 0x1ab40c5865d0cfe)) (q (w 0x6ec0ff86650cc6 0xa444ba8227044a 0x105c20a835306a2 0x1fc442785170a26) (w 0x17fc470883d0ed6 0x47c0de86070f8a 0x9443c58037122a 0x6f4495886b117a))) (q (q (w 0x20f440d8957196a 0x245408f87c511c2 0x7404680b28663 0x1ea40578330803b) (w 0x1924438408d864a 0xb844788dba8167 0x19f404d80991036 0x214432d86610cae)) (q (w 0xc943b587f1109e 0x7fc7234099811a 0x9443c583250f52 0x23c4495409b811a) (w 0xb8604688510d46 0xcc647085171079 0x1aac16b85f506a9 0x21cc70c8a4d0cba)))) (q (q (q (w 0x213c76b88710a96 0x238441e876b0fe2 0x1e2c11e82410b76 0x144c32485ff04a2) (w 0x20f41988807081a 0xb7405942d791c2 0xd443b5884f15e6 0x21cc70c85ff06a6)) (q (w 0x238441e87f1109e 0x20f41988807081a 0x20f428982d711c2 0x144c41e42d791c2) (w 0x138c439435591c2 0x1c3444d83bb105a 0x23fc1c482df091a 0x214432486a110e2))) (q (q (w 0x102404688e1107a 0xd4c1aa82d70662 0x1baa198c6a30bfe 0xcc412282e100ae) (w 0x9443c585ff05ae 0x12440468b6885af 0xb5c0de881b0d46 0x15dc1778b56837b)) (q (w 0x2e7c3d442d78356 0xb860de86a3064a 0xcc6072815d0251 0xcbc27885bd0165) (w 0x2ce2ff88e1107a 0x25bc386889d10e1 0x1cbc19886eb048a 0x6f417088730166))))) (q (q (q (q (w 0x17fc128878b011a 0x1ab2059c92b0c92 0xb244da41bd838a 0xb8619287a9011a) (w 0x2302198c63f10e5 0x9443c585ff05c2 0x7aa170c0b310d6 0x124410341eb8446)) (q (w 0xb8465a83250f52 0xc9410387a88447 0x1a321aac2e1196a 0x197c28b8417003a) (w 0x25fc32e818b0132 0xb6c162819b0136 0xd4c1a882c905aa 0x1ea43b587f1109e))) (q (q (w 0xf2c04685ff064a 0x88c38688c9009a 0x1e2c059886b006e 0x2e9c470883d04a2) (w 0x11476b885106aa 0x2fe200ec2e1196a 0x1cbc272882d0776 0x141420486eb02ba)) (q (w 0x238441e85170a26 0xb8465a80b310d6 0x743a9812d0446 0xd545d3808d008a) (w 0xb8476b8cb510a2 0xcc42a785c2803b 0xdc2ff822706a2 0x9443c580b310d6)))) (q (q (q (w 0x88c28982e110be 0x2f6400e88e1107a 0x3b5c65a83250f52 0xa8431e401d85c2) (w 0xe8455e82c4806f 0x17fc623848d006e 0x32d476b886b0f16 0x94404680b305c2)) (q (w 0x103c5d083250f52 0x2cc435801d100e 0x1baa00ec8e1107a 0x5643a9870d18c2) (w 0x17fc00e814502ae 0x20a00ec8e1107a 0x472026c0cb1102 0x304041408d80e2))) (q (q (w 0x1441fc4099822a 0x2ce19785188137 0x22f2060c1650251 0x1141fc41158922) (w 0x9460b08c628447 0x3332150c7790df5 0x1f6a170cc4f1472 0x2e0420343258a0a)) (q (w 0xd5620983f68663 0x29fa1d0c41316f9 0x19243ef43f989ce 0x1f4c27385688aef) (w 0x1e143e9456989c6 0x17fe20983f48beb 0x158231fc49916bd 0xc9436a465b8362))))))) (q (q (q (q (w 0x197e32787da864b 0x1d1a330c4431345 0x198e36f88391ba6 0xbf617e82f70331) (w 0x1b5233eca931319 0x38c26745ff8bfe 0x1e746ef87028cff 0x95c63c46a38fa6)) (q (w 0x1abe09e8ae48d5b 0x221402d81f301fd 0x15400f808081ff 0x1c3627f8e1a8dd7) (w 0x23ea3b5c4dd0a25 0x2902012c0250146 0x10c404147798766 0x17ec15644318076))) (q (q (w 0x18a631488188f17 0x1e923d4ccc91e69 0x9b23e2c8170c2a 0x2faa3f8c18f0326) (w 0xdfa129c1ed04a6 0x22cc20184050776 0x201e0d98d8e86ff 0x1e4a40dc1f70625)) (q (w 0x23143e8482d9e3a 0xf0426687d0907b 0x274c20144cd8762 0x133406a8a32909f) (w 0x213c1e087d109ce 0x4b2427c71b0fc2 0x100c20480a91656 0x36dc51980d5099a)))) (q (q (q (w 0x1f4a201c84f0fa6 0x5840ad85690542 0x2c4c09687cf0262 0x1f5407387d10152) (w 0xa863f084031466 0x100e24984950d19 0xc22266ca570f59 0x139453c45698646)) (q (w 0x329c1098e80909f 0x7f2428c2a30462 0x29140fe485f8c9a 0x27d477041fd835e) (w 0x310c4a24873835e 0x27d429c8eeb10f7 0x21cc1788e8103da 0x22160d7827d1176))) (q (q (w 0x2f3c3748f1501fd 0xb2443982f3110a 0x6bc0fe87db1176 0x3aca0fec1af058e) (w 0x21ce0fe82b718d6 0x21cc17382f11d01 0x7b4428831290e7 0x7f415c82b710e6)) (q (w 0x6c455842b79472 0x206630688188573 0xadc43581fd015e 0xade7b087d083fb) (w 0x1012428c4b90a4d 0xf7c02b842b178e 0x86b8972 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123615100178952994213257226),(14,1982578),(18,824251651280019604),(22,119309427933321),(23,90068884532268669761585190),(24,17614299407965097948433072918719152194),(25,1753174),(26,12175328513094859710491),(27,616567288136468207895427080342),(38,37887480728195765903539943364824760456),(45,1425454),(66,2312442300960211771139970346336296),(67,282280555164973319511150526504),(70,544756790596415182150296567953),(76,36558171682005433899783182154179158156),(77,355825057190502431),(89,4612194960922563051549),(93,1094496220117393614),(96,869282149592932502),(110,15089733922307694649371),(111,579413972580698003049355411487),(112,563016478237302816),(127,8670811923511693803537),(130,508942495779127313),(133,72542633375163836296192038),(138,119311038160928),(144,12215115830),(145,711654512695713825),(146,8855446047466539458593),(149,1013397337870123150),(153,864778000343957537),(167,864776900026572833),(175,1067478468093370536),(180,9150620974240502358075),(182,1013416029701980302),(184,8855148785700870299673),(194,264949999373044715355489165326),(195,9150593953745940783137),(197,14905419600110310195234),(208,252569993152190513141984321570),(219,1053956124741853350),(220,4464621029225755172881),(222,297137347494716231541116469282),(225,136354475810912),(227,508960089374588960),(230,8855401009271242760281),(231,9150666051479267893455),(233,4868293345967603203088656224075916),(243,307042076882487431396084695084),(244,16108069005),(245,16949685328359529442341665865445228578),(254,1080966727188471920),(257,9135411188751258165245873797788206449078548275226),(259,118761685901495),(264,8560262142083443261511),(273,78620383592518),(279,792729753094504593),(281,792727004046802990),(287,914281307998478367),(292,360331405596942367),(296,1013412731167154326),(297,106115422871725),(311,4464621008332886638617),(315,517946946456313882),(317,282280554095039643588122443794),(327,9150593984536695742522),(329,136355147202666),(330,9150666051479267631279),(332,20771621605574722358532351492748804162),(336,71032029719197724208906304),(344,2398346977999168208922),(346,136353804320784),(347,8043645194137707954209),(348,1040455772629557423),(349,824257149844930711),(353,330794342172799683370721218246018749218966),(363,72846303851798961763590289),(364,526974488891007008),(368,7932942225992777457819),(369,864778000075071521),(372,1008911879848984609),(373,126456320933946),(374,1117010367413059752),(382,1121521663957368985),(386,8264961087019841667105),(389,98410250453018),(402,72542633375173733511594016),(403,4169401060405050335257),(408,1053962173465280654),(417,391232578355881277534075486238),(421,113811735838895),(426,508950193299922958),(427,15436529788),(428,788217356233130129),(429,126458871070816),(436,14794739153262386675778),(444,2535581004225035443403865492676622),(446,1468229559387750471),(447,69823878784447326914224270),(457,127558852731055),(462,1094495120404390089),(464,4169446095851568111630),(466,1094502817254269082),(474,824246703410585742),(475,2914842299064660647967),(476,1008911880251637793),(486,1080993118353580239),(488,9150666051476381884515),(489,7933045790086737297440),(490,436899196936232992),(494,129207784546474),(499,136351656599606),(500,16644980918),(501,355810761995763743),(504,1040432681274703918),(508,73448811145478948190920730),(513,123314123386405015691821122),(525,563013732679901244),(528,4612122917624323768337),(531,94015492808802),(536,72845344589573134576918664),(540,8855446076609906958536),(542,1080987069898670224),(543,1053944579802652841),(547,67705158993093764248363040),(553,1117024664621359281),(558,126457663111246),(559,851233660249505817),(560,277331515939561726010775109666),(565,101167352119471),(568,133605831155925),(569,945838393240854617),(570,111611974123661),(589,864776898683871263),(594,2434136767347830231678982132613144),(604,1026944424662892697),(605,1121521666105114777),(606,100617059385495),(607,123709622239385),(608,508942496047562769),(614,6715051740376267489309),(621,1053962723422486682),(640,85218258731082),(641,123160135155868),(642,508960090112655377),(643,8855256894083166642233),(647,69823878775441777262977166),(652,508942496047685664),(655,594280738806936846278479700010),(661,127005405601937),(662,106115422740637),(663,96768432914478),(664,62265287957251557497094209),(666,15705358563),(667,16242229475),(668,16242262243),(669,136354878718048),(678,127558852821175),(692,562985691508981786),(693,914292853273387022),(694,132506654990481),(695,563000535318700064),(696,13282196222757367775272),(699,132504037032000),(702,1117024664621465800),(703,1080992019110232232),(704,1117020816129196200),(705,1117024664621220008),(707,563012083009732682),(709,486447588594638895),(711,1121529911972421813),(721,128658296979562),(722,8855364996965891448886),(723,123709756268701),(724,292766964282286097),(725,8892371077308252373008),(728,1058458625931321514),(730,8855504637145870639246),(731,131957302050988),(732,131957301805228),(734,4612231004564197179424),(735,4612194960923368349713),(736,927827290380312637),(742,62266395009596707683442736),(748,74962256293718159898493070),(750,8375673092610127626397),(754,562999986166915101),(757,8966135550450710536373),(760,127008761307311),(761,1121523314097250473),(762,67706929840000690592940057),(763,13724918087124272185396),(766,486447589735653418),(767,58033752512745622305505294),(768,103908211359792),(779,15053083658781287170102),(781,1094498968896454834),(784,16644882556),(785,4612230989720387510304),(786,1008889889078911009),(787,36574175444396339576045600),(788,72543445311136153897451552),(789,544971293066526745),(792,1094503917570736158),(799,4169401057656271274009),(800,4612194960923368480800),(811,1751936541212688394),(812,127008761372847),(813,1040455772025577647),(814,15089887040847405711394),(815,123707943944256),(816,70730204178244728043077658),(817,579423644061276086305651294255),(818,14794739135668052885538),(819,14499591248083033849922),(820,14757935753601934344246),(821,133606032556210),(822,6825858310556631916575),(823,981871590654828571),(824,1753209),(825,127005875183673),(826,37783101309053013278023727),(827,37781330205429361757511722),(828,614091710584585833374241325254),(829,968374535870169230),(830,1116998272919207993),(831,409872651033993247),(832,436897547668414481),(833,1040455771018895529),(834,106113476124702),(835,14647165200672710262850),(836,14905509706191610757174),(837,14942313105852063088706),(838,15052993570294320398402),(839,3187015),(840,8523219982912391184416),(841,7121262966551994310710),(843,73446855664506345412321311),(844,53199119357155448965939336),(845,129206173704365),(846,4612167953620597694493),(847,1085492868750647441),(848,16644980950),(849,67706930267882239759450143),(850,96768164479022),(851,9150512881256066572303),(854,132503701938349),(855,292764215570325529),(856,1013423729169260689),(858,995357646566055968),(859,2434178864865468816020628893401122),(860,1040451374918820039),(861,102266997989527),(862,100617260548239),(863,481935743771099215),(864,1053945129088696474),(865,616567590331079147607972741289),(866,562985691509030944),(870,37783101309056311812956207),(871,8375664079363223412878),(876,7600923336367873310753),(877,1080992568462647392),(880,10671570977),(881,864778000343506977),(885,7674638264415596781713),(890,118208171557006),(902,68009641239055374371422353),(912,7895909108658951888924),(923,127008022913113),(944,103916131229862),(945,136355549855856),(947,113261912186958),(949,121502545149984),(953,127008023134358),(956,3948040130970779901969),(957,355820107844632593),(958,644071377401937999),(959,124806046253163),(960,72542264228613178947534877),(961,8043645160598039691296),(962,436896997979717657),(963,136353335009462),(964,62266542601553249636319264),(965,75264598235408386131116180),(966,1013428126947156118),(967,8043645193034236928064),(972,15436791990),(980,579423646275164647812227350559),(986,3947959048583220944913),(994,128657223237738),(1016,1080969475833340078),(1019,9150593986187239162008),(1027,127007485976746),(1030,4612194978517702271008),(1032,9150404801458388541468),(1036,131955757572208),(1037,8633923006042299809964),(1038,128658095661223),(1046,72543150100227312495427638),(1054,65893541421332618342236192),(1063,436899196600541213),(1064,68917073743773313178796185),(1069,1026938926232314009),(1070,8523382168583667310797),(1071,1581239),(1077,564568667998306012969057853585),(1083,1094495120471548102),(1084,711654509541597217),(1085,1040455771018879146),(1086,1080969473349263407),(1087,508960089509019718),(1088,125359158403281),(1089,127008090284185),(1091,9150621011629736509529),(1092,810742502202245148),(1093,1058459725644046478),(1094,34155069282441135797829663),(1095,8264979067335235330075),(1096,136355548913776),(1097,1094503917638443206),(1098,14497276047),(1099,118761685909711),(1100,118211594469529),(1101,1026940026482163865),(1103,436897547735801887),(1104,8855473062466563088465),(1105,8855148803293056737310),(1106,114363102445735),(1107,1058466323385434319),(1108,136350045986846),(1109,55313890563358362695893018),(1110,74962256293719262832951494),(1111,1026940026280878283),(1112,8412692695292820635790),(1113,1026937277300465809),(1114,13960339658),(1115,1058448728514674830),(1116,133055538454671),(1117,101167352111254),(1118,114905475383328),(1119,114906549256240),(1120,508942495779250208),(1121,8855301932278463569979),(1123,8670739917045080899614),(1125,16644882646),(1126,8265069192108837552161),(1127,15100985431),(1128,16644751542),(1129,16644882614),(1130,1040440377856114857),(1131,481917598943272974),(1132,270248416590946333),(1133,544988887064903712),(1134,127558852591791),(1135,1013423728900579470),(1137,1094498968695120022),(1138,562985691509096496),(1139,72543592605865566408417312),(1140,508942495175229478),(1141,68916852234211894783967389),(1142,102266998014131),(1143,562985691509096480),(1144,8523422700980246069390),(1145,1044962122311065775),(1146,1026926830329102489),(1147,968380033428299918),(1148,8855491084563197567006),(1150,594245071879327059109264850984),(1151,1040449725382910154),(1152,1026944424327389391),(1153,98410317701146),(1154,16644751484),(1155,136353267761230),(1156,117660630564928),(1157,117659959279646),(1158,1117012562409168989),(1159,12214829143),(1160,1040432131183337622),(1161,9150593984536427307062),(1163,2434136757675242939008448914014232),(1164,136354475982944),(1165,8486367051903113371681),(1166,4612194984014454841361),(1167,14315123807345938333762),(1168,98967590600828),(1169,136353804664890),(1170,136353804435486),(1171,136351656951838),(1172,16309330098),(1174,9187559527530582573200),(1175,136355683762240),(1176,136352328237120),(1177,136354475720800),(1178,133055269830720),(1179,1094504467595583658),(1180,1121524408642306150),(1181,1085494517078286505),(1182,14832607381),(1183,16644874454),(1184,1058448728716075162),(1185,1044962120432017583),(1186,1040432130981970062),(1187,85766269542459),(1188,105565330923584),(1189,136355751174322),(1190,614054529363309102598229131288),(1191,8929278060856559296542),(1192,116560246309013),(1193,66196252509633430609363084),(1194,16309330130),(1196,9150566911255912316960),(1197,8855446076609705607312),(1198,72543814295617704243101838),(1199,74962256302714915336290446),(1200,123159933321309),(1201,1080987070167130256),(1202,127007553347726),(1203,562985691307573277),(1204,562982392370028573),(1205,563012083009732650),(1206,716158662750707862),(1207,968376734893449369),(1208,1116998273120780461),(1209,7933032294136094572686),(1211,65289669010057027776749704),(1212,7637843837313809580064),(1213,102816753819802),(1214,73450656103665879947215002),(1216,136354878668890),(1217,1116979576859156510),(1218,828762947891413043),(1219,114363102060686),(1220,1053944579131490446),(1221,103908211359776),(1223,9150422825756194070571),(1224,1085492868750647503),(1225,121502545084448),(1226,9003105606939157643476),(1227,1121523315237920918),(1228,113810192195734),(1229,1058466322848465038),(1230,132506654728337),(1231,96218408665131),(1232,292766415130460189),(1234,7084261359569871495198),(1235,1013428125940572305),(1236,130299711848496),(1237,463901001410535438),(1238,842269349196808334),(1239,96218677321870),(1240,1080959577744744497),(1241,1080943079768596527),(1243,65892065542198983366279192),(1244,113810661957786),(1245,101167352037529),(1246,563012083009585200),(1247,8671010157771131052174),(1248,1040449725315760270),(1249,1058469622188712090),(1250,8412728729038447386839),(1251,8966176091094701007063),(1252,7084252354570109820987),(1253,968389380955103382),(1254,14430126247),(1255,1026942225639637192),(1256,864778549226750016),(1258,127005405356078),(1259,118211594494102),(1260,8855301946026721869968),(1261,1013428127954157718),(1262,1026944424662982860),(1263,118211594543254),(1264,126456723087424),(1265,1116998273120706712),(1266,8966144560948835467414),(1267,1026942225236975816),(1268,1026944424931451080),(1269,123707944009792),(1270,65893172346843405939556384),(1271,124801818386506),(1272,563012083009781840),(1273,8634058125027579388063),(1274,1094477526070509718),(1275,544997684231667760),(1276,1094477526070542490),(1277,74962256293718160435363999),(1278,127005875388566),(1279,1094495120471548054),(1280,1026938926232289433),(1281,896275155826376783),(1282,1094498968963555482),(1283,101167352119342),(1284,1094495670428688586),(1285,6715263390866586460175),(1286,1094498968359362743),(1287,562985691509047322),(1288,127007620407462),(1289,8634067138824709456076),(1290,508960089509019662),(1291,123314123386405014953541657),(1292,481939042305957930),(1293,8265123215509063139360),(1294,436897547668422673),(1295,68916704768358342830153928),(1296,936845490254913676),(1297,1040449725517127830),(1298,4612167956919938048026),(1299,544988886527975456),(1300,74957828543627195104747552),(1301,133055538471123),(1302,9150666051479267909830),(1303,1026944424931295389),(1304,1099011914909311159),(1305,100615985512590),(1306,292766414929133593),(1307,986376289995956366),(1308,133603213639863),(1309,85218325913682),(1310,508966138500882511),(1311,8117553796211801309340),(1313,102815746965565),(1315,4169450602749730758703),(1316,614088988508968559886526275610),(1317,1085494518957400233),(1318,122408351372412926619615298),(1320,563003285842886688),(1321,103916332564659),(1322,3579060207453001220110),(1323,563003285641101341),(1324,131956831862896),(1325,12282306713),(1326,6789122479188201341073),(1327,7121285486749087408281),(1328,1892581),(1330,122105197422654854925770786),(1331,114905475416096),(1333,118761685827751),(1335,127008761307319),(1337,14497276114),(1338,360331405865246737),(1339,1008911880251736097),(1341,4612095881731566354463),(1342,1022385842474016842),(1343,73448811145479500027363354),(1344,127558852665527),(1345,1121523315976560841),(1346,4612231007314720849945),(1347,102816485294234),(1348,4612194984015662809105),(1349,309521583406471128460841713695),(1350,824246153520562329),(1351,563003285842837578),(1353,1116992773347090489),(1354,7084391996402779259034),(1355,13356171447),(1356,9187573052624927908041),(1358,119303521927200),(1359,101167352135847),(1360,12349530290),(1361,36574175444396339576037408),(1362,414381199000559647),(1363,69822218379288215059660832),(1364,824256049930616982),(1365,4612231004564197171232),(1366,8855419053355559501905),(1367,103915862737067),(1369,563003285842821152),(1370,292759817121046542),(1371,1121523315976364201),(1372,1121529913046130869),(1373,65289927295978364233457804),(1375,136901480038553),(1376,75264598370534519108722869),(1377,614085967264501865862003212471),(1378,1058466873409683661),(1379,1117026313418997970),(1380,100616052662417),(1381,118208238706833),(1382,6714907609245273161760),(1383,1040450275608232111),(1384,11812593815),(1385,10738720922),(1386,102815075917981),(1387,100616052662414),(1388,113811735707807),(1389,113810192195737),(1390,8707921672962785788108),(1392,65289927075298683755561039),(1393,1040450275608510671),(1394,292764215570333721),(1395,481935193411280922),(1396,127007485984943),(1397,4612194984015730270287),(1398,6420029949731114803232),(1400,8375384821547146109007),(1401,123617277192009961460531234),(1402,4612167953620597465117),(1403,1094503917571096746),(1404,563013731270271005),(1405,136901412388918),(1406,114363102445743),(1407,1080993118353596618),(1408,8966198612941531087050),(1409,8855495625552529318092),(1410,15101247670),(1412,101709188038688),(1413,70730204169238078947467406),(1416,481935193277063238),(1417,1026938926433222798),(1418,29319845736439718850330655),(1419,118207567044691),(1420,562999986703556637),(1421,544757697290793403921059741836),(1422,118211594076303),(1423,4611978784841914384401),(1426,972895731106177177),(1427,116004651491402),(1428,118761684885575),(1430,14429577299),(1431,1094504467595583690),(1432,4612122903329330552849),(1433,824258249557745814),(1434,127008761372855),(1435,972895730301067417),(1437,74962366992199753001500882),(1438,1044962121573015718),(1439,8966176092744169758924),(1440,37783396411922195417620512),(1441,1085463728604979342),(1442,12214255646),(1443,1085496717980950733),(1444,127008023134361),(1445,62871706699349633019265160),(1446,127008023134391),(1447,131956832125040),(1448,133605361385687),(1449,128654740144299),(1452,127005942538393),(1453,127008761258150),(1454,127008761258167),(1455,508960090113040416),(1456,101709188136992),(1458,136355885252797),(1459,100065222647824),(1460,127008090284182),(1461,1089973926376063130),(1462,563013731606028348),(1463,98416693051451),(1464,73753441105024531137265723),(1466,126458468417626),(1467,8855495625551522644155),(1469,1094477526137757862),(1470,481935193277063182),(1471,563003285104230429),(1472,8634058125027915120782),(1473,508960090381475872),(1474,309521583406471128460774604831),(1475,1026942225773822109),(1476,120407261962397),(1477,2150183021712667094620374800023562),(1478,127008090284191),(1479,1044962122311327951),(1480,1121523315372507302),(1481,118761685827743),(1482,8929070911221921120426),(1483,118761685852343),(1484,87971601793039),(1485,1089973376687325334),(1487,1089998115900416159),(1488,119303521828896),(1489,1094478076094881962),(1490,8412701700842472407194),(1491,1121521666105204940),(1492,8670987648569557074094),(1493,7600878300365559554063),(1494,8670987648019868508330),(1495,127008090284215),(1496,8670987648019868377263),(1497,1094478076094898330),(1498,65288746528717261354746001),(1499,4612194984016132972623),(1500,1058466323519676623),(1501,133606435258599),(1502,9150634522432981614804),(1503,1058470170803519662),(1505,819754099772031030),(1506,1121529913046393045),(1507,7674741838959682371724),(1508,8412701696994047139994),(1509,123616834470152191827386402),(1510,563016481593065532),(1511,1058448728514674833),(1512,118211460325521),(1513,127007553347729),(1514,113810125045910),(1516,1121514518608273561),(1517,7121294492848293650486),(1518,1026942225639629000),(1519,5030631860632360854333536393240608),(1520,1058460275534569670),(1521,1121529913046163637),(1522,70730683825120790760251596),(1523,126458467917914),(1524,1040428282691272873),(1525,11812593834),(1526,1026938926433222801),(1527,481935743771074586),(1528,869296444452053046),(1529,9187446931491174793366),(1530,711654512695975969),(1531,486447590205251631),(1532,968388282987135121),(1533,508963937799643153),(1534,8265082710607321956496),(1535,864795044317855900),(1537,1040432681274704047),(1538,1094498968359354550),(1540,1094498968963571890),(1541,1094498968963571893),(1542,8966135553749580988598),(1543,4612194960923368357905),(1544,1040432681274695830),(1545,1080977169931051089),(1546,436884901674221593),(1548,292766414593564689),(1549,118211795869846),(1550,67707557569739948162424879),(1551,111607611670570),(1553,1040450824424702118),(1554,1040455773166624934),(1556,16644882625),(1557,981886981669904411),(1558,11031603344631304355874),(1559,4169256924873861890073),(1560,125908511481958),(1561,128107534688406),(1562,797205857883873312),(1564,4169256927072885145629),(1565,481918149437308975),(1567,8855495625550381531290),(1568,8892389092256384262289),(1569,15503999119),(1570,508942495175229454),(1571,833228057832972320),(1572,127008760971415),(1573,136355683434520),(1574,94017841135663),(1575,101167352037535),(1576,98410317701162),(1577,127007553347743),(1578,292764765259030545),(1579,56524034363536096271450254),(1580,927828394320977935),(1581,508963937799495697),(1582,65893541281724880130670624),(1583,62871706577752443885592712),(1584,10671562897),(1586,8855274911783164182555),(1587,1085496717980573866),(1588,119861130215514),(1589,118209782366383),(1590,1121530461661241528),(1591,7600923336362504347663),(1593,837768498281513018),(1594,8265123235304366096417),(1595,96218006151321),(1596,102816149790893),(1597,56523923687580202316316702),(1598,133055739805907),(1599,810742502202261534),(1600,4612194984014454849553),(1601,4612194984015260254237),(1602,4612194984015260295197),(1604,58035339234529919429312576),(1605,864790096045736000),(1606,100617260753049),(1607,1117026313418776754),(1608,96768768655519),(1609,4612194984015663161404),(1610,1085463729074913439),(1611,118209245339802),(1612,436899746691678225),(1613,1116998273120755879),(1614,1040445325658235025),(1615,127007083249801),(1616,1094503917571063974),(1617,1094503917638443174),(1618,102816753819818),(1619,101716571013289),(1620,563003285641371677),(1621,1053944579131490463),(1622,121510666354899),(1623,7969898751338826875028),(1624,837765749569536142),(1625,833262149740863630),(1626,16242229462),(1627,7600567523956274872380),(1629,1013397337601654926),(1630,4401815256244570643064535781703824),(1631,9150593952648576835612),(1632,9150566928848098377817),(1633,9150634525731381903510),(1634,833266548525547670),(1635,75264598406562216347639958),(1637,508966138030923808),(1639,986406528444915871),(1640,14430126223),(1641,968376735967207581),(1643,3800466176182080364561),(1644,53199082463666751791022216),(1645,8265010643666361106462),(1646,4612194978517701885969),(1647,792729752423358606),(1648,9002956969457071571008),(1651,124801818386474),(1652,8966140052949014200470),(1653,1094501717473976503),(1654,127008761053359),(1655,96768768680081),(1656,56523923687580201645121566),(1657,1026944424327389329),(1658,1117015867252736089),(1659,1085496717980590253),(1660,8892141388778314014750),(1661,914289554805448751),(1662,842269349196734606),(1663,990912328639144093),(1664,1117024664621359272),(1665,131957033476281),(1666,981871586695684126),(1667,1094503917571219657),(1668,128105386942614),(1669,968375087236645023),(1671,132501755133982),(1672,1053910488633172043),(1673,1121524412602171542),(1674,7896134288640320413774),(1676,8929264587446643253417),(1677,127005942538399),(1679,8855364983771751915550),(1680,7121294485151041167390),(1681,1058472916629209118),(1683,128104850071694),(1684,508966136890007569),(1686,544988885588344857),(1687,1008893188419584033),(1688,1117026313418735794),(1689,1089973376687399062),(1690,123707541356602),(1691,127558852329623),(1693,1085468127255675049),(1694,119860794867915),(1695,824254950418817166),(1696,7084252339176946802713),(1697,9150666051479267508390),(1698,12349530255),(1699,1117019159747502185),(1700,106113476067358),(1701,824246703410593945),(1702,8707921672960638042284),(1703,101167352111263),(1704,8265069165717538734161),(1705,114363102257303),(1706,126458199769116),(1707,1094475876803190950),(1708,127008761258153),(1709,1116991675178483832),(1710,16644882661),(1711,968375087236792473),(1712,9150679559526753444023),(1713,7896044216647773003834),(1714,74962366987671961165291689),(1715,8412728729038313152669),(1716,1040455772025438313),(1717,563012083009781808),(1718,124806650757288),(1719,8412557571359201657000),(1720,1085492866602901649),(1721,113811266068646),(1722,129205167063215),(1723,1058452027854938273),(1724,1099011914909573335),(1725,4612194978516896579613),(1726,990912328102273181),(1728,120409073909919),(1730,4464621008333423632416),(1731,1099011915513651410),(1732,1094478076094898346),(1733,101167351988383),(1734,8412557571909225906343),(1735,113811198918822),(1736,8412710711340798935190),(1737,1049400840886288401),(1738,136899801776158),(1739,127558852731046),(1740,1053969871388991654),(1741,1080993118353236138),(1742,131954348261472),(1743,8892357580805170086086),(1744,1040432681274720431),(1745,4612231017211802509372),(1746,968374535937319057),(1747,41210976806738123073608851340905463958),(1748,118209849516198),(1750,126454440845342),(1751,126456052301854),(1752,1040418382992457758),(1753,8375664084311025746090),(1754,1121521114201645228),(1755,864776896872423488),(1756,810742502202212376),(1758,927840490828922958),(1759,981870484633411611),(1760,8265123242997524987979),(1761,3948017612972643278879),(1763,67706967192906584519057504),(1764,711654509138894875),(1765,1008893188151312417),(1766,1008905284121591904),(1767,360331405865377809),(1768,1035926881885814886),(1770,1094502817254269129),(1771,1094498966815842487),(1772,8966176069101918019757),(1774,8966176086146227331247),(1775,292766964819157017),(1776,37222805972214643538891600549358239889),(1778,8855301948225745174700),(1779,70729761217633499822145562),(1780,8486213926217247629345),(1782,1099011913835569335),(1783,463918595744325646),(1784,7600923328665922953231),(1785,981863890114289680),(1786,614087780320883600220469518383),(1787,1080949679992610877),(1788,1031429878388105249),(1790,1117026313418793143),(1791,5829463893706811899934),(1792,7600896270784342130720),(1793,136349911277596),(1794,136351656935452),(1795,8966158054153451397289),(1796,66497856833787026402918545),(1797,4612231007314721300512),(1798,8855139752660340957216),(1799,20771215915288153484462613428554760226),(1801,8707655931444491026493),(1802,563016481123041337),(1803,6863008500583537827867),(1804,123315045737123898500644930),(1806,55617266144289887205113992),(1807,3947895998188370518033),(1808,37782510941182860168790047),(1809,9150639005139001606187),(1810,23878683261842879380979743),(1811,136355683876942),(1813,73446855664506345747865631),(1814,126458870571104),(1815,111605732392974),(1816,123707340349585),(1817,720663361889706129),(1818,6973711525362110013470),(1819,8855491110951476633678),(1820,65289853400915678606860424),(1821,14362787964),(1822,614091710215439258525422248109),(1823,136354878177310),(1824,539769061058762446553242501160),(1825,1053962166686457949),(1826,4462605538907061055616509398958228),(1828,1013397337870090382),(1829,6973693518111768363158),(1830,1026919682966642856),(1831,133053122068510),(1832,15436529779),(1833,9150639005135377129515),(1834,136354073067610),(1835,4612194984015663063088),(1836,8855491099955487432747),(1837,16644489340),(1838,9150593986731289804832),(1839,7600896314764337471503),(1840,133605361377423),(1841,128658296430698),(1843,129207985717422),(1844,136351925583930),(1845,136353804828750),(1846,136350045888542),(1847,4612122917624927739921),(1848,8855301930079440609313),(1849,864774697848676383),(1850,711652310518341665),(1851,136355549462640),(1852,126456052252696),(1853,74962256293718160435437736),(1854,8043428996612623147089),(1855,711654513232846881),(1858,460557220555862567430465732640),(1859,981883686357368922),(1860,9150422813660022513722),(1861,136354878062608),(1862,810742502202146832),(1863,1094503917571096749),(1864,1116976278793887833),(1865,1116978477548707933),(1866,8043649714780571410522),(1867,927827291655610446),(1869,1080949679992873053),(1870,5829873738865894187058),(1871,963853891463290969),(1872,3947959048583220944927),(1873,7969961796231957798986),(1874,126458468679770),(1875,15436791932),(1876,8486186877131357364311),(1877,136354073329754),(1878,136353804419100),(1879,264949999373134790097285537823),(1880,136355548889175),(1881,136355549724784),(1882,8855139800492855271457),(1883,136354878570574),(1886,56826155070416369027842188),(1887,8523328085248514392096),(1888,8966158060200966676649),(1889,869295894763380881),(1890,8670987648569691291822),(1891,1094477526070509711),(1892,127007485730897),(1893,1053956124741918895),(1894,8523418197380820164758),(1895,1117026313419038930),(1896,131956831314032),(1897,539796265136745092988350955552),(1898,4464621029225755320337),(1899,16644980966),(1900,136354878406714),(1901,136349106462736),(1903,72544183090835353116205070),(1905,1089990971021189270),(1906,1053944575707963435),(1908,41210976806738425305113303942096904392),(1910,133056343687246),(1911,126454038732824),(1912,1040450275608486038),(1913,65289853522512868277403784),(1914,136354878128152),(1915,508966138500620335),(1916,68917073739273562312286415),(1917,8966158070098450620623),(1918,8523413694331284431046),(1920,68917073739274662092333259),(1921,1022428724232855659),(1922,133605160050901),(1923,70730683838633239379574991),(1925,56221765875503560011464736),(1926,702645114417717281),(1928,8966171583096624423118),(1929,136355146809450),(1930,8855121781696299016225),(1931,9150404799259365212192),(1932,601708682971479263127449272524),(1933,118761685901471),(1937,8634058125027982229646),(1938,72542633411202530060918817),(1939,6862837375893064073265),(1940,4612194984015327404091),(1941,65289816399338940839149704),(1942,87971601793177),(1943,70729023050632425472737306),(1945,594281949061138196001941061658),(1948,136354878455872),(1952,126456722620471),(1953,126456723587136),(1955,64985666478548018056929313),(1957,58034269075611884840026142),(1960,8265069192107898028065),(1963,8634085111984552419361),(1965,8634085138376321482785),(1967,4169446081556575019022),(1971,8486367065100608348193),(1978,3947959051882494025745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0410a8a2f0085 0x15c00f840500f6 0xadc41e48738856 0xf6c43942b78f6e) (w 0xf6e215886b0a4e 0xf6e1ed842b1169 0x20f63ef81370e61 0x2fa2435ce730fa5)) (q (w 0x182c00e487384ba 0x227618e8bca910b 0x144a462c443099d 0x26a42ca48c9892e) (w 0x23ee1ec8b4a91c3 0x29ca48ac027019d 0x91c2e2492b89a6 0x25d600f80ca92af))) (q (q (w 0x22da4bfc2470b8d 0x26360f982350392 0x32406683ab139d 0xeae2048964819b) (w 0xb02046c0770119 0x2d7a4d1c2e504fa 0x91c35249a98922 0x285440549b58476)) (q (w 0x221441b49cf9082 0x290612b819893a7 0x291613e8d3b0462 0x1c0c3a3813d10d5) (w 0x91c4de486b85c6 0x298e306801c949f 0x2bc1418a698066 0x10e1ef804294db)))) (q (q (q (w 0xd420e6c1cd1075 0x1f82538c7db1bee 0x1d1a53cc86f048e 0x37e441a4a919a0a) (w 0x304c6a8883a9537 0x10e61d384389563 0x1b9255ec3e50801 0x2b7e3eb874d0b52)) (q (w 0x3832577c2471ad5 0x3a143db4b078262 0x2082586c7c30f92 0x2eca587c7b91d3a) (w 0x1a446ca4b2181de 0x1d62591c47b1216 0x1acc33287690d22 0x11942a085f70c92))) (q (q (w 0x2be42b786470412 0x2c8c06c80f901ee 0x139c303860d0c2a 0x259c1978351037e) (w 0x119623286b68a83 0x3dc57c856f047a 0x1db406c8c0300b6 0x15043aa87ab10a6)) (q (w 0x139c303860d0c2a 0xd440df823b0592 0x11922a0c967065e 0x2be42b786470412) (w 0x210c06c80f901ee 0x6fc2a087650e9a 0x1834197896706a2 0x3de27386070c22))))) (q (q (q (q (w 0xec451885e50f5d 0x1f6a104cb2f0a66 0x1f64232c59f0c92 0x19142ce85ef0412) (w 0x8263ef84e70c8e 0xc6c1948b210f5d 0x3dc3c987d70412 0x1844531861501ea)) (q (w 0x46a07ac4c70c0e 0x2654236846901e6 0x19fa07bc5331b0e 0xec439e82098886) (w 0xca418585ec8653 0xca60f887af01c6 0x77c55b8ab90332 0x1f6449b8b2f0a66))) (q (q (w 0x1f7c531859d08ca 0x1f5430a87930c0e 0x119630887d70e7a 0x3a3c39e81df0651) (w 0x2ae455b87d50332 0x1e4c30387df0a66 0x298c30887d70c2a 0x150604d805a8653)) (q (w 0x224c47987cd06ee 0x17e41ba85791506 0x87410d8dd901ee 0xec4194859707ba) (w 0x2adc55c81991d1e 0x131c531847b0a66 0x18543c986070fbe 0x18443eb873d0faa)))) (q (q (q (w 0x1f4c30389ea843b 0xcec6c443299c42 0xbc417381991912 0x17963ea81b116f6) (w 0x36240ef8ce70c35 0x17de531828308f6 0x322a332c2f11c0d 0x17da359c81b0672)) (q (w 0x179433286b30676 0x1f6419487af0506 0x1cf43eb8465043a 0x18543ef871b0f26) (w 0x131c303861114c6 0x101c402421d81ea 0x16344b58a190762 0x342948d8903be))) (q (q (w 0x186c0da89f5002a 0x298c263828308f6 0xca446088648653 0x16c3248a390592) (w 0xcec6ec8d8903da 0x3bc54a432994c6 0x64c10e84c70652 0x186a194ca630506)) (q (w 0x355419d8dd90a6a 0x1196531828308f6 0x6d418080a313e9 0x131c23283291472) (w 0x6340c98a6301ea 0x167c34a80348653 0xa6434384c90996 0x105420b849308fa)))))) (q (q (q (q (q (w 0x183428a85131706 0x18543cf87950c0e 0x19243d3803589c6 0xca43ce86070f56) (w 0xe5c0de44658c2a 0x6ec0d043978b86 0x230428c82270656 0x192c23241a1848e)) (q (w 0x181c30a83290f56 0x233c01a879c8653 0x181c3d58afb0c2a 0xa0c30d40358c2a) (w 0x11f65b08b7a88cb 0x21822f2ca3914c5 0x18442f28db5036a 0x11ec53184650c0e))) (q (q (w 0x8ec56881f68bcb 0x21841a98d890a66 0x11f41648db50636 0x18442f28b7b13ea) (w 0x11ec53184650c0e 0x72c4bd819888fb 0xca423e80348bcb 0x18f201ac21d098e)) (q (w 0x154c6b685fb1582 0x34da0d5cdb50356 0x355c0cc82c50af6 0x6ae0d58db50f7a) (w 0xca630a82bf0f21 0x16c601820b0979 0x18f42b18d1315de 0x14cc3e086150f22)))) (q (q (q (w 0x298c2ef86490f86 0x18443df86070f8e 0x192c52887b888fb 0x11f424886070f8e) (w 0x358c28943298652 0x192c3dc447d89c6 0x87419482f308fa 0x1efc30387c70356)) (q (w 0xd430a87910c22 0xca623d8a63098e 0x1142028409149d 0x1d6c30886150342) (w 0x1eca23ec05b0f76 0x1f04294847d15d6 0x18443df8a630a66 0x17de32487c288fb))) (q (q (w 0xca40d8855708fa 0x298c23d81ab03f6 0x18543c8821d098e 0x181c3e386110f7e) (w 0x15343c841ab806a 0xca630887bf0c2a 0x1efc30a82b90f21 0x3bdc3e142b98c22)) (q (w 0xdd42fc80f688fb 0x165c1de820f041a 0x16742cf87c11d1e 0xae402d40f78f7a) (w 0x19243e180f708fa 0x31cc2bc856308f6 0x18443df83290af6 0x1e4430387c71572))))) (q (q (q (q (w 0x3de53184c70c2a 0xae60d88c431961 0xae402d8e5f0341 0x15ec63981fb01ee) (w 0x19243e18ab90652 0x1d6c3e387bb0356 0xd43c887bf0e32 0x181c3088a630c2a)) (q (w 0x20da01ac21d01ea 0x232c3088e210c96 0x3d6308874d08f6 0x218a07bc35d046d) (w 0x3d63088ea501ea 0x68620383d90809 0x2db20d5c0171149 0x38c1838aa50bb6))) (q (q (w 0x29b416241fb89c6 0x1c7c19d8e3c843b 0xb1c6548d6d036a 0x296c51c80a305ca) (w 0x217c3e682831bfa 0x192473543299016 0xca4271853088fb 0x29ac22784910ff2)) (q (w 0x2bc1638017139a 0x193c3fd86490506 0x11f4405885f0f9a 0x1f7c164845e8653) (w 0x3fc376445f9472 0x36242c988b5085a 0x28e41648dfd08be 0x2c4c46540ff8fbe)))) (q (q (q (w 0x3fc38780a30d7a 0x37f4141894b0a6a 0x342e7896481ff 0x6d41c689f50abe) (w 0x61c56486ec88bf 0x1f7c07f813102b2 0x296c71a8d8881ff 0x22d473a88790b26)) (q (w 0x514098842d1592 0x1b1c56d83b888fb 0x4c40ac815708fa 0x4c456c83b888fb) (w 0xb946208c8a8a63 0x2b2417186e314b6 0x28e4098847d0a62 0x5c00a89f485c7))) (q (q (w 0x3467a897888fb 0x153623e80a3015e 0x10242edc8db0065 0xb1c00781ab1626) (w 0x252c07f82e30a9a 0x37f422f85350506 0x18046c440ff8c92 0x16c2038c1d0b26)) (q (w 0xb240d7800f0356 0xb8e23e85351472 0x4f4216844700b5 0x1c0c3a38405116e) (w 0x27d405180a9001a 0x11f407f87d305c6 0x37f4164845f0a6a 0x193c32483291472))))))) (q (q (q (q (q (q (w 0x18dc2c140ff90be 0xb8e46a855f1422 0xca651c85351bad 0x3bc19d8db50ca9) (w 0x186c2c98d890632 0x101c17183291336 0x2bc054800d080a 0x11f451c82830026)) (q (w 0x266458382a0888f 0x32946b6833b01de 0xb242c98d890632 0x6bc02d81a91472) (w 0xa0c163800f1336 0x101c1948dd708fa 0x111c163800f036a 0xa8623e8a390506))) (q (q (w 0x26640d485dd01dd 0xd32223c283058e 0x1f6a22fc05b10fa 0x2b7c22f87df13ee) (w 0x2a425e805b10fa 0xc64652831b088e 0x266c29985931b12 0x28e4164847d0506)) (q (w 0xca40da82e2888f 0x237c2048525088e 0x11f41418405080e 0x28e41508dd70c96) (w 0xb8e0078ec68543 0x14d42af86371cd5 0x230402d43299bae 0x1d0409e8329116e)))) (q (q (q (w 0x28c05780a90dfa 0x28e4164847d13ea 0x217c3e6880505c6 0x32940ef88e88653) (w 0x36f43008e3c888f 0x1f3412382c9088e 0xcec38f444790be 0x202c68a8ca91bb2)) (q (w 0xbcc3fd8dbd14d6 0x111c32582e70c72 0x1f344028a3908fa 0x6bc02d81a90336) (w 0xb8c1508329036a 0x3ada223c0ff10be 0x111c29a85e70c5e 0xb8c1508329036a))) (q (q (w 0x3fc141885f1472 0xca66b6866a8543 0xa0c4fc820d0bca 0xb1c5d982a30396) (w 0x32a2223c2830582 0x1b1c37786c90932 0x202222fc6df0daa 0x12ec48a452584de)) (q (w 0xc3c5f5454d85e6 0xe2c1dd8406861f 0x87415f45dd80c6 0xdd45d38b96843b) (w 0x6a4178821c8bcb 0x57e2a3815e8c03 0x14d2194c3290331 0x186e604844f1d9a))))) (q (q (q (q (w 0x18be13382f906bd 0x1c6c39e81350da9 0x5e431741238246 0x5e613482d6826b) (w 0x216a16bc1770e19 0x5ec1ed462f86d6 0xf6e0988f4682f7 0xaea335c1831715)) (q (w 0xb0c51142bb8622 0xdbe1b7862e8587 0x1532317c6c3156d 0xe24161454d8146) (w 0xea61d48da68587 0x2102343c4b716a1 0x39c4b646958ca6 0x754031895e8d67))) (q (q (w 0x1ade1c688dd15d2 0x1ce204ac0fb0129 0x2d4401940fb934a 0x1b8e22787728d87) (w 0x22cc5e8470d8156 0x1dce44c84c48eb7 0x310c1c4850f14d5 0x12c37447bb984a)) (q (w 0x1d3430887429037 0x1f4452887d290b7 0x1aec2f448798fc2 0x1f343c780de9133) (w 0x1d5206fc7d10fa6 0x1d143a38757150a 0x391408b48b58de6 0x20c475787c891ab)))) (q (q (q (w 0x237e405875710d2 0x245637c82df0f8d 0x20843fd8ae71071 0x1b5436286ee9297) (w 0x3d2c3ab495f8da6 0x38c573496d8e76 0x26667448b5e932b 0x1b924d2cb830e3d)) (q (w 0x72455449eb96ce 0x2a565c187cc93ef 0x379a552cd111061 0x273a554c7451522) (w 0x273e405886f154a 0x3a82560c80d16e9 0x61c3ef4adf848e 0x3ee07d8754830f))) (q (q (w 0x20ec36f8d5114e9 0x20e41d987470ff6 0x3c4a53ac8210ff6 0x2b9e72a89071432) (w 0x377a577c8bd07d9 0x18243874af98646 0x2c863628840960f 0x18643db8e8914a1)) (q (w 0x1d4412786ca9647 0x25b64b68b2b8e7a 0x1bf259ccb8306b5 0x1bf2292c8050a4a) (w 0x138c4054b4b985e 0x2d2e5a5879696ab 0x29425abcaf90fa5 0x128c37d4b638922)))))) (q (q (q (q (q (w 0x1c6419787c896cf 0x3cc08b4947928e 0x2d565aa87f896db 0x8da520c25d1481) (w 0x195452081af19a2 0x193c4aa85e904fe 0x4622efc85f0bbe 0x2b224aac16f0076)) (q (w 0x57c2cd4b7382ba 0x2acc3e8415f8b2a 0x145c24b85768b37 0x2e2e6db851496f3) (w 0x138c3f04b978fa6 0x2f06123805a973b 0x2f5e2898f250a21 0x1c943e9814d0dbd))) (q (q (w 0x103c3e6414d829e 0x15c369414f8fb6 0x301e20787c29803 0xbcc013809501a1) (w 0xc2013c54d0146 0xc61f983cf06c6 0x386204acab10a2d 0xf3e2898517081a)) (q (w 0x613d80010cd5 0x9ee37982df0ea9 0xb241608d5f015a 0x80e1ca820287e7) (w 0x1b0a1cac1f71b11 0x31fa2a6c491092e 0x33bc335c25504b6 0x304e3358cf08d87)))) (q (q (q (w 0x305e3298cdb0269 0x1d1c43583371cfd 0x309e32589249843 0x194c09983391825) (w 0x63c3614c219842 0x30de3258e3e8d87 0x1d3461b868510d5 0xa0472746858a56)) (q (w 0x1a143358c3d84fa 0x31c647c875698c7 0x253c2b1855b0e99 0x1d3c29c85890b86) (w 0x1d042048bd0990f 0x1d5c49285fd137a 0x25f407487450c96 0x77c1158c71190e))) (q (q (w 0x1d444358c630626 0x1a1411d826104be 0x3084361874b0e9e 0x1b0e61e83128d0b) (w 0x318e4638d750cd6 0x308418182210d0a 0x4cc73f8d488d0b 0xbd463d46858d0a)) (q (w 0xcd463f4c2186be 0x97c60b8c210666 0x33f4021807e866b 0x10e21586b100ba) (w 0x1d4c32589830835 0x10cc3a789e91e22 0x10dc3a8874b19e6 0x320c3a2441b8eae))))) (q (q (q (q (w 0x1d443ab832f0836 0x1d3c19a873d086e 0x10c38986eb1aea 0x4c4342833514ee) (w 0x106e0c78c128087 0xa042f3877f0625 0x190c2f789830ea6 0x1d3c47c87570c96)) (q (w 0xcd439e8757065e 0x1ac446386c28d63 0x19ac13083030442 0x1d8407d834c8d63) (w 0x8ec39e822b0c96 0x6cc11c40fb8636 0x1d4c2f380550a6a 0x1d5c32586431306))) (q (q (w 0xa7418d833501f6 0x19ac3ab88f90556 0x4c06440fb84c2 0xa8c07d8bcf003e) (w 0x10c33586b10552 0x1a1419a871314ee 0x88463140438262 0x17c43a640fb8606)) (q (w 0x17f43a08589129e 0x1e2a14ec74f0a72 0xa74646892705fa 0xc540ef80e90e8a) (w 0x1d2c47c8c3d0626 0x106c71a80fb0eae 0x1a14021808f0326 0x10dc2168aa8853b)))) (q (q (q (w 0x98406a80e90dd6 0xec56880cc85fb 0xbf4089897b022e 0x4c4047829d04c2) (w 0x38d407d86850e96 0x16d2066c41b0086 0xe410f86ad00aa 0x3343358c7f03da)) (q (w 0x106c71a80fb0262 0x7c34c40438086 0x2ad207dc055019b 0x15c02d86cb03ca) (w 0x30da08bc04500c6 0x45c39d421f8c62 0xfbc42f82a10e7a 0x12bc44a41178e9e))) (q (q (w 0x87c08b8927053b 0x22044f38ae2822f 0xe244e084050846 0x45c3a5864b1c7e) (w 0x12b478c8c36822f 0x2ec4f484f509e6 0x45e613874b022e 0xbcc24685550589)) (q (w 0x31641fb421f814e 0x158c00d821085fb 0x104c5fd806906aa 0xa94065401b849e) (w 0x372438c406981a2 0x3666df87b701b2 0x8463c981410da1 0x232a152ce170f35)))))))) (q (q (q (q (q (q (q (w 0x1cb219ac8d11496 0x34a220dc751026e 0x217c38d44238826 0xb4e16982df0e2e) (w 0x362221bc2f316b1 0x144a10cc219041e 0xd441a785150406 0x56437645898642)) (q (w 0xb4c37845e7907e 0x642f18c4285a7 0x3cc627802d058e 0x6d41c78b4d089e) (w 0x2442016cbaf015e 0x974176827f0152 0x6c43508c951922 0x232a318c8cb11a2))) (q (q (w 0x2342335c8d113fa 0xc2c33546858152 0x248c06a8e230d0a 0xc2e31880330c0e) (w 0x4c40ad8e931931 0x32ec09682b51232 0xe341808e6b18c2 0x310c163856104fe)) (q (w 0xcd468d80a9036a 0x1a84465830b0a66 0x2344019860710be 0xc2e46588d113f6) (w 0x546518d091a85 0x14cc46881b50ac2 0x1502318c8cb0d42 0x6640af8cf70762)))) (q (q (q (w 0x2d1c1ba844d0bd6 0x24940798631066a 0x11f41c68e6b0616 0x6d45ad856106ee) (w 0x1a8446588d10a66 0x12ac245430b927e 0x341c77e43358896 0x19da2a0c5330706)) (q (w 0x54437d45eb83ca 0x1c92318c6f10e06 0x175c45c466b8292 0x1ab609784c70d0b) (w 0x1f7a358c00f0cf5 0x1bae17886c38c06 0x1d4e4758cbd1129 0x14c13e88b90dd6))) (q (q (w 0x1f5435882c7058a 0x111c3ee81290cf6 0x7c43a946b1815a 0x1d4e13e87d51ade) (w 0x1d4c05686eb0589 0xb1c22387dd0252 0x19ec0568053058a 0x2b4223867b1172)) (q (w 0x46a375c67b001e 0x278c04985e509f6 0x35140628cbd08ce 0x83c029889519a2) (w 0x7dc13e830d031a 0x1ab43e88ccf0d82 0x4a43ee86eb0d62 0x1f54056867b088e))))) (q (q (q (q (w 0xdec1aa865e84fb 0x1ab630887ce8cbf 0x443568ca10fad 0x335c3e946b1801e) (w 0x3ce232fc6d50cbe 0x5545af46eb8c92 0x12bc25b87d30df6 0x1bac3ed89e10fbe)) (q (w 0x3284006848d0922 0x1b544e8800f0022 0x197c3e746eb80a6 0x14c4e8805b0dd6) (w 0x32843eb804500be 0x3ce232fc00f0022 0x1ac4006848d095e 0x1bae00780111942))) (q (q (w 0x32843eb82e31291 0x132a3a9c00f0022 0x1d4c3d780e3173a 0x110c3e8865f0e7a) (w 0x1bac3e986b119a2 0x197c73086ac8cbf 0x3c0088ca10fae 0x10ac214887c8d5b)) (q (w 0x53451b83b88d63 0xccc5d146eb8262 0x1ba40a087508667 0xbcc4dd47538fb6) (w 0x84610887388eff 0x15662ac86351459 0x10ec5fe83e109a9 0x145a1cec39d089e)))) (q (q (q (w 0x13541fe86eb0a9a 0x2dfa1fec7d30812 0xff45c3871b029a 0x1f843e984090faa) (w 0x192432787df089a 0x109421687d51322 0xfec44943fd8f9a 0x236c3ef43fb965e)) (q (w 0x1f4c20483b9084b 0x2de221dc6490c9e 0x153632787d30812 0x4c40aa8c770df5) (w 0x10ec2a686d50fa6 0x4c466f443b8c9e 0x10ec2e980590a9a 0x119c3018ce080b3))) (q (q (w 0x32c0cc8c9b054e 0x3ec1c880c90032 0x7c6778ad100aa 0x2443ef87d50a56) (w 0x174c0988a7710d6 0x10b4327864908f6 0x1f5421d869f086a 0x1f4c324842500b2)) (q (w 0x3ce202cc4090c9e 0x1f3c2e786490726 0x128c28b405980b2 0x12ac052897481f7) (w 0x181c3e743918122 0x29dc4358391086b 0x2ac21a43918262 0x1a7c1c88053025a)))))) (q (q (q (q (q (w 0x19243ef864f0faa 0x157c79c43918262 0x274096800f0022 0x1b541dc81550df6) (w 0x1f4c2e781310722 0x24ba0aac6490c9e 0x1f3c79c8931005a 0xb63ef80e50c0e)) (q (w 0x56c07dc0fb0df5 0x1f4c204802d15a6 0x554324864f0fbe 0xe4627186be805b) (w 0x1f4221dc8db0f9d 0x1f3c497839d0842 0x1f4c20487cd11b6 0x1f8432487df0c9e))) (q (q (w 0x1f621cec6d502aa 0xfec3d787d1030a 0x182449780ff07fa 0x172c79c89310c0a) (w 0x16c32487df0b9e 0x11c1ce83ef00b2 0x16636a805900b6 0x16439e802d1715)) (q (w 0x55432787d30812 0xf4c05380fa805b 0x1f7c498892f0896 0x554016869f0876) (w 0x193c32487d30fbe 0x462016c4090faa 0x344c54040598552 0x68449640fb836a)))) (q (q (q (w 0xe3407d800d12ca 0x1f5c54085730af2 0x217c30387df0c22 0x262467d805a81f7) (w 0xfbc15084070f5e 0x1f6402b85610a52 0x217c1c681b51942 0x24d430887d701f6)) (q (w 0x21aa07dc85f0f9e 0x3fe42f813115b2 0x5563ed887d1379 0xbcc06784790c79) (w 0x32a154c0a3003e 0xa84534439d88ce 0x18dc10e43d387de 0xff642f853087f7))) (q (q (w 0x205443088db106d 0xb1c0ec8d6e8877 0x1d52233c545058a 0xaa223cc70f027a) (w 0x6ac0d088b30976 0x19242bf42a980ae 0x33c0b7895106da 0x3b4c490453181a2)) (q (w 0xdcc24c86491606 0x6646e68db91ada 0xf4c4c48cb10066 0x153607f8063035e) (w 0x25844a38513161d 0x11d40f485948aff 0x15fc26081cc83d3 0x117e019845f128e))))) (q (q (q (q (w 0x3af423a8abd0081 0x266c1a080f308be 0xafc54b817d04e6 0x74412e8d3f1a9e) (w 0x32c407d885f0a9a 0x6bc11b83d31312 0x44a020c0ff00c6 0x9c46a9807700e2)) (q (w 0x63c031823710be 0xafc14f82c50ec2 0x32c432481af05ce 0x262454b899b01e6) (w 0xb9c6a78063035e 0x1bca03bc3d30082 0x1c8424c8d6312d2 0x251c2bf8b0f1d3e))) (q (q (w 0x3fc01980fb00ee 0x266c15f82731a9e 0x262402082e7152e 0x1dfc03181af07a6) (w 0x4242844041835e 0x12ec06780d108ee 0x212203bc2f30146 0x165c42688591e52)) (q (w 0x151c3de81f50c92 0x137403b8543032a 0x68400483d301f6 0x1043bf8017001e) (w 0xcc308884480ef 0x28c29882a88213 0x5c0d481b505e6 0x18443df41138012)))) (q (q (q (w 0x31b42f084d701ea 0x11044a88027151a 0xa7c144811312c6 0x6ac01986491542) (w 0x34409880cf00ee 0xf4c0da81090976 0x2400b800f0342 0x9e17980a30efe)) (q (w 0x18443df864110c5 0x210203bc033169e 0x33e3dc883b0c82 0x171a07ac5731501) (w 0x91c54085630756 0x16c1918c3a8213 0xafc0db886f04e6 0x21943e18a810c6e))) (q (q (w 0x3d41c681b51942 0x259407d840912fe 0x6dc00680af00b6 0xfbc1508ca11a26) (w 0x2a042b1838d036a 0x6d40068d128227 0x14e4540838d1336 0x3b8a0beca6f0226)) (q (w 0x6d40578b690586 0xcc0898a62836f 0x3d607a817d036e 0x3aa2089c00d130d) (w 0x12441038033004e 0x228428b864b01ea 0x81a0bec0f50c92 0x5f430880331742))))))) (q (q (q (q (q (q (w 0x19244d88b08836f 0x7d40d582c483eb 0xcc05781b70812 0x5f60be82210c22) (w 0x3d432488c1169d 0x8ec70941ab8592 0x81a0dbc353069e 0x2fb20d5c1ab0c72)) (q (w 0x2a5c4bc41f5815e 0x15242a2863d0922 0x6ae0be81ab00ae 0x1da144c1f507a5) (w 0x5f40d5828903ea 0x101203bc64901ea 0xe2c4ae801900ea 0x8dc0208207015e))) (q (q (w 0x19243258063035e 0x1dc41a81f48083 0x5f6325804100b6 0x81c1c5864912b9) (w 0x2fca0bec17d0c96 0x2bc1c5817d001e 0x5f4308880e82fb 0x16c3258077106e)) (q (w 0x1b5203bc0f50082 0x306c248875b0a0a 0x1f6c3e98207015e 0x217c03b87d501f6) (w 0x9a03bc6490c96 0x192c03b80ff17b2 0x22cc47d8bf8804f 0x7c02b838b1402)))) (q (q (q (w 0x4c442f8ac91536 0x387203bc0a31836 0x11bc04640f585ca 0x1ec45980910196) (w 0x5f634c80390426 0x6404883810985 0x6640d48025176a 0x29dc54d80f502fa)) (q (w 0x15c00f807715b2 0x9c42f813107fa 0xc943e940258146 0x5f6236839c80ef) (w 0x3fa0d5c0af13bd 0x95c1184025804a 0x1c9a07fc1af03da 0x7d63ea874b026e))) (q (q (w 0x10bc1ba800b02f9 0x122c091878d0866 0x29dc2588131014e 0xa2642f81f50266) (w 0x29c4f48c7d0915 0x12c414481f50a4e 0x217c53b81310266 0xa7c44b80ba853f)) (q (w 0xa2429381f513d2 0x29dc09881330962 0xe8c79541f590be 0x149c245846903ea) (w 0xa24053878d0962 0x217c0998a770262 0x16c11d8c7883eb 0xd3c7068353128e))))) (q (q (q (q (w 0xaa60da821c853f 0xa0c15488850e51 0xb02154c21d153e 0x193438d89471206) (w 0xc9606a82a90e32 0xaa419280a901d9 0x55c6a58630864b 0x11aa1c0c13114ee)) (q (w 0xe04320805b186a 0x1c941548719064a 0x1ccc324872d0c96 0x1cca154c64d0e36) (w 0xc96326871b0d8a 0x14ac1c0c6130e51 0x91c127805b0d92 0x192439683250476))) (q (q (w 0x193438d82a90e2e 0x5346308630864b 0xc941ceca7702ae 0x193438d864b0e4a) (w 0x21dc4e68b90864b 0x29ca1d1c38f089e 0xff61c789cd1722 0x237444985e30d81)) (q (w 0x10be32486350ab2 0x29ac65083311349 0x29dc077842f112a 0x192439687250c9a) (w 0x192c1d18961071e 0x28ec217443387fa 0xff42218433171a 0xe3c1d1872312c2)))) (q (q (q (w 0x184c019872f0e52 0x1c5c32586150c1e 0xaa419287190747 0x8ec123852e8553) (w 0x22240ab829e864b 0xbcc17382f10de2 0x1c6c324864b0e4a 0xe8c15482c90c9a)) (q (w 0x251c5b082a8853f 0xe7414f864d0e36 0x193438d864b0e4a 0x167c70a834c853f) (w 0xe8e0c789d88553 0x8dc1fec5d10ab5 0x1cc2217c1b31886 0xe02219c29f0c0e))) (q (q (w 0x124465f80a516d2 0x3b3c5394381853e 0x1c5c1c085128883 0x1c941ce89471bfa) (w 0x193c4b086510e36 0xcc14f8441089e 0x113c4b085bd0866 0xe7421980330882)) (q (w 0x194439287330e36 0xe0614f87310c9e 0x20445ac86050e51 0xa7c39882c905a6) (w 0xe760098c4885a7 0x1b2403c820f19b1 0x4c411d824f064a 0x3c004834f069a)))))) (q (q (q (q (q (w 0x83e1c0872d05a6 0x91c36480550e29 0x83c1a689b5049e 0x83e16983810e5a) (w 0x83c14f8dfd128d 0x310c0d985d8841f 0xa7c1078e0485a7 0x156c0ec8d42841f)) (q (w 0x1c5c14f8e0283b3 0x83e107871b10be 0x76e1d681db0b05 0x2bc5a681b519d1) (w 0x1cc43028ead0e52 0xa7c702820f053e 0xd364b084ca841f 0x17c0d78c57025d))) (q (q (w 0x1cba1d6c0a90703 0xa7c398820f0c06 0x7438688d2841f 0xabc30a80330c1e) (w 0x10ce2628b8c853f 0x183c00e85331885 0x10ca22fc2af11a6 0x3c42a0816102b6)) (q (w 0x112c055812d025e 0x14cc22f829f180a 0xcc307801d11a6 0xca0adc2af0c2a) (w 0xd32219c6150156 0xe3c291848f0886 0x4bc06a80e5171a 0x117c0ad8433025a)))) (q (q (q (w 0x395446986150066 0x123a0adc2af053e 0x1854019838f118a 0xabc14f8e5511a6) (w 0x20241d9812f01aa 0x234c30a803311e2 0x18240ad886710aa 0xd36157829f1caa)) (q (w 0xd32219c67d12cd 0xd3630a80330156 0x25621d0c3a10dd9 0x193c3ef893302b2) (w 0x14c24886ed0ca2 0x1854019834d171a 0xabc469829f0c12 0x30605080c088bf))) (q (q (w 0x21b41d080530699 0x114030880908be 0x39540ad8867069a 0xabc3048755053e) (w 0xa7e3168d8682b7 0xac21a6c64908bd 0x194449842b18646 0x1d5472a80e30562)) (q (w 0xabc72d834d0c12 0x19440c343a18c92 0xe84304845f8c9e 0xac21d0c34d0c92) (w 0x1f7c3aa80e3030e 0x396c328864f0c12 0x4c589446b9caa 0xe82236cc25001e))))) (q (q (q (q (w 0xabc30a8033181a 0xe86181860f003a 0x11be788864f0989 0x10b44998dcb0a2d) (w 0x11bc089864f0812 0x123c2488dd5014a 0xe3c5a889cd0abe 0xabc30a8033089e)) (q (w 0x11ac307801d0a66 0xabc1a686490742 0x3c1c6838bdc8743 0x2ec1c483ff112e) (w 0x26444408efa87ff 0x24ca1ffc0bb07fe 0x1374248864f0a26 0x11ae15786490742))) (q (q (w 0x24cc3ef80d70b11 0x2e1c4f486511c0a 0x1d5423588770706 0x1db43f98853069a) (w 0x21541d083ff09ba 0x185401986090c92 0x117c307801d055e 0xd36304834d0c92)) (q (w 0x1d3473c84b71649 0xcc30981390296 0x52e15788d30c2a 0xd341c1c64911a5) (w 0x19347b3434d855e 0x117e2548f048743 0xefc50484dd0a21 0x103c4228491174e)))) (q (q (q (w 0xd3452c86131002 0x234c2278c050a6a 0xcc307801d0606 0xcc5a882af0c2a) (w 0x20dc307801d0c2a 0x52c52b446b8c26 0x218c5048b870e52 0x12442598ba70776)) (q (w 0x2114469846b16a2 0xabc30a8033089e 0x184c41b860f003a 0x52e15788d30c96) (w 0xabc235c64b11a5 0x56463086e488df 0x19343eb891b1ece 0xabc469846f106e))) (q (q (w 0x20dc2718b830c26 0xd3452c886308de 0x52c309880116ea 0xe8441b446f855e) (w 0x234c25b8613095e 0xe8615786150066 0x183c00e86970e99 0xc8c157814b16ea)) (q (w 0x3c6c30988630fae 0x184c32588370c9a 0x185401988d308de 0xe84289446f855e) (w 0x20dc271846f0922 0x52c5ba88d30c96 0x52e3098863055e 0x286a1d0c64d02b5))))))))) (q (q (q (q (q (q (q (q (w 0x47c0ad84af0922 0x143a237c6150066 0x25223ac54300c2 0x16d45774477869a) (w 0x11dc0ae803b00a6 0x11bc2578491069a 0x12a423a83c90176 0x150c5d3870d0a66)) (q (w 0x740a5811f02b6 0x11be30a80330c1e 0xa7e14f84810ab1 0x286c23bc15d1595) (w 0x47c0ad84af0922 0x1eea259c6150066 0x303425944c19862 0x183c00e830308de))) (q (q (w 0x25415786150066 0xd34309846f0982 0x12a425784910296 0x1854019811f02b6) (w 0x1fec33a8840812b 0x12a4309805b0982 0x208441c834d1076 0x74181814b181a)) (q (w 0x56c25780950c1e 0xabc30a8033023e 0x1854019814b0cb2 0xd3453e883a88df) (w 0x20e425484751b82 0x52c420846f0e1a 0x56c257860f003a 0x25430a8033023e)))) (q (q (q (w 0x254299829e812b 0x183c00e86150066 0x47c0ad814b069a 0xa7e40687d0812b) (w 0x52a237c8990c79 0x18540198095171a 0x27dc14d8e4c812b 0x8ae1158d4f058e)) (q (w 0x12ce41f890d17dd 0x20242218995105d 0x334473087550f8e 0x21c402f82e300c6) (w 0x263c11d823510ce 0x219c184835103be 0x8d6181885f0fbe 0x130e0f98d9b1ae9))) (q (q (w 0x34a1a4c3490109 0x5bc04c4509821e 0xec44c984d48133 0x3445b44d587ea) (w 0xb441a4450f8026 0x23c17b82ac8693 0xbde17982c0855b 0x285a297c29b1221)) (q (w 0x7242af40038006 0x270c77441c983aa 0x12bc25680e919fe 0x15361098db28a63) (w 0x95c6d08ca51915 0x217c3ea8a4510e6 0xc4a2b9c1b10462 0x6c41188da10a9a))))) (q (q (q (q (w 0x9541d885fe8a9b 0x1f540e88d6f0d36 0x1f3411888b7008a 0x15cc3ed81b11b1e) (w 0x22dc6a2885f03e6 0x12f448845738362 0x24d225ec1f30ae6 0x244400a8c6b1942)) (q (w 0x24d22b9c1b110be 0x85c49b457f90be 0x33b40ea8e4d1916 0x1f54651853304fe) (w 0x85e2b981b110be 0x12f40d880af1735 0x1dd410b857f042e 0x14e4621421790be))) (q (q (w 0x85c0d88989042e 0x2b4225ec85f0eea 0x7b46b784670d06 0x23cc0d887d5097a) (w 0x217c3ba82170a72 0x12f400a8910897b 0x1dd410b85390cb6 0x14e443d44bd90be)) (q (w 0x217c3ba84bd042e 0x217c0318774897b 0x178c2ef84348ae7 0x244414d8a4119da) (w 0x1dd425e87d5001a 0x29022bfc85f0fbe 0x16566d08c0304fe 0x1f542ca86490afd)))) (q (q (q (w 0x15fe42f84bd0eea 0x33b4294896b0fc1 0x1dd40d8823103be 0x217c3ed82170fb2) (w 0x1b546c987da8b2f 0x250c1bb83548b97 0x1f6c3ba823b0b96 0x1b542b987cd0afe)) (q (w 0xd562bf859710be 0x7540e88a971285 0x8dc4a2820b04e2 0x217c3ba81b106aa) (w 0x1f7c63584348ae7 0x974645827f0c92 0x251411b820b0ae6 0x12f43ba81b106aa))) (q (q (w 0x1243e6435590be 0x2a439e80fb0ae7 0x11442f898913ea 0xd5436a84bd042e) (w 0x15fe42f87750362 0x250c39e83890ae5 0x217c4fb81d5015a 0x7560d88045046e)) (q (w 0x754645827f18d5 0x251411b820b0afe 0x6c436a8355008a 0x75625e885f0eea) (w 0x12f413f80af1221 0x1dd412a825b1916 0x1f7c21a81d510be 0x322c13f8da105ce)))))) (q (q (q (q (q (w 0x217c3ba825504b6 0x75429581d5097a 0x1f420eac85f0eea 0x8840fb420b96fa) (w 0x181c05787ce83ef 0x1f6a1aac85f0fbe 0x1f84294864912d6 0x2adc29987d903ca)) (q (w 0x6341aa862f0f5e 0x3bba1aac1d510be 0x1c144ee83bd11fe 0xef637e84af0e1e) (w 0x73a21ac4af1de9 0x12bc2eb85390c9e 0x1b1a25ec6fd086a 0x1d6c02d86f31c3e))) (q (q (w 0x1bec37c8ecb18a6 0x1c24382885f0542 0x182437b45738dfa 0x10d425e801d0ae6) (w 0x1bf448084af0e1e 0x24041de84a70e0a 0xef625387050dfa 0x2cea25ec4af1895)) (q (w 0x1c1425e86790902 0x10d425384ad095e 0x104c6e744818c9e 0x104c50188ac897b) (w 0x2f1a2b9caf10b76 0x14a42ac83770446 0x1c2c01d83b315d6 0x15cc363457f8e22)))) (q (q (q (w 0x12b464286f10afe 0xef4257870513ba 0x194c37d85230a42 0x1c24388864f0e16) (w 0x113c29843bd8902 0x262402d44ad99fe 0x2734730858b0a63 0x1c24504844f0762)) (q (w 0x368c00e45738df2 0x12b437c83230ae6 0x12bc387870513ba 0x167c32986fb0a36) (w 0x1c24388864f0e16 0x12b61de87010902 0x113c1d889ef158d 0xcbc6d1801d1412))) (q (q (w 0xef438084ad041e 0x1bec388870b0b3e 0x129c329864f0a36 0x120438484af0e1e) (w 0x9cc6d043bd886a 0xe060568380886b 0x1c1a240c0ad15c1 0x182437b8605175e)) (q (w 0xef61de864b0e1e 0x16a256c45514e5 0x328400e457398d6 0x137c270891e8aff) (w 0x2b2c30a86fe8b2f 0x39d40988ac90dee 0x3c622e5c6250e06 0x13e627d84f9174e))))) (q (q (q (q (w 0x2d422eccc090039 0x1a5c00e45df967e 0x1bb402488088bc3 0x189628286d08bff) (w 0x1d543768143107d 0x18be58e812e8c5b 0x27a22f6c5ed0039 0x20fa318c0bb1baa)) (q (w 0x192c41e4675921a 0x1cf40fa80330c0e 0x192c49841f594ee 0x149a0fac1f50d07) (w 0x249c08b84b10512 0x45e3258131124a 0x4cc08b8137041d 0x45e53b81f514ee))) (q (q (w 0x2c6a0fac5cb0df5 0x1b1a10ac2150426 0x1bca144c6cb027a 0xa2614481530282) (w 0x15a22e5c3391ad9 0xc8c0fd456981c6 0x1a5e40d880483f7 0x72375c9370039)) (q (w 0x9fc00e444f889e 0xa06140801c84ff 0x722fdc5fb0039 0x14cc00e45e98bd2) (w 0x14e62eb85388a67 0xa1a2f1c5e30039 0x175c22a42878bae 0x112e225801c88ab)))) (q (q (q (w 0x115a226c44d0039 0xa0c00e44578bae 0x17e62fc801c8507 0x24d2378c8e30039) (w 0x175c29b46ff8bae 0x1c56506801c8a6f 0x72390ca050039 0x27d400e4725958e)) (q (w 0x1cbe59d801c8e53 0x723a5c8930039 0x2a6400e4761978a 0x1e2e597801c8eff) (w 0x2e7a3eac8770039 0x2dc400e47dd8bae 0x205651c801c9023 0x7233cc6790039))) (q (q (w 0x303400e447188e2 0x20f6605801c9037 0x72438c5d71735 0x2f8c00e48739602) (w 0x21ee59f801c90ef 0x72442ccc70039 0x358400e4889991e 0x2266698801c9127)) (q (w 0x72450cbbb0039 0x35e400e48ad96a2 0x2316518801c9173 0x72463cd890039) (w 0x359400e48e396f6 0x24b66f6801c9207 0x722c7c58f0039 0x376400e492f9bba))))))) (q (q (q (q (q (q (w 0x24de4ff801c926b 0x721d2c3a50039 0x375c00e493f93ca 0x253e55c801c9293) (w 0x724a8ca7f0039 0x175c350495995ee 0x25762eb8cb48d43 0x3bb24b1c5d71dad)) (q (w 0x175c713496b8bae 0x25e64e3801c92eb 0x724c1c5d71dc5 0x175c1d442c38586) (w 0x261e6fe801c8753 0xfa24c7c5d71a31 0x2ec00e43e98bae 0x2646675801c8177))) (q (q (w 0x724c9cf110039 0x25f400e49a59412 0x26c678c801c92fb 0xda4ddc9f90039) (w 0x175c5ca40378bae 0x2766651801c938f 0x274a4efcbb30039 0xa8400e49d38bae)) (q (w 0x1996332801c8543 0x721fcc3f90039 0x111c00e43298652 0x27862eb8b6a888f) (w 0x724f2c5d71455 0x1a1c00e461b8c36 0xb8e171801c8d0f 0x72494c9290039)))) (q (q (q (w 0x3b0400e447d88fa 0xe561ca801c93cf 0x7210cc2190039 0xffc00e49ef9c56) (w 0x15062a0801c87ff 0x72199c3330039 0x1ab400e46e38dc6 0x197e32f801c8d5b)) (q (w 0x724fac5d71a65 0xcd400e446f88de 0x1106220801c866b 0x7222fc45f0039) (w 0x119400e470d8e1a 0x27e6730801c88cb 0x722cac5950039 0x175c256435586aa))) (q (q (w 0x13e627c801c895b 0x722ebc5df0039 0x45c00e45df8c62 0x33e06787d2803b) (w 0x45e07580d51295 0x14d472888770651 0x9c40398019071e 0x3944378837480e7)) (q (w 0x36641e4836f07da 0x10f40bf803f0726 0x64412d8d2712e6 0x7b418885b700e6) (w 0x4b411c8237116e 0x334c28186490156 0x3ac1c0805f0c96 0x144c41b4073992e))))) (q (q (q (q (w 0x124409081310c26 0x1cc0d9801714d6 0x3ac669864b12c2 0xe04055812d192e) (w 0xe2c4f9407380be 0x484039815a8653 0x1944039c381023e 0x45e5ef81168703)) (q (w 0x3ac5c989e51399 0x110c08b4503802e 0x2fac18885030bda 0x14d466988f70262) (w 0x4b41c0864d0366 0x5b464b80eb0652 0xd7402f80ab00e6 0x17c055812d00e6))) (q (q (w 0x2ac096807301ee 0x4b40398d7700be 0x136a039c05f0156 0x1a7438d40f7889e) (w 0x46208bc7d90f9a 0xe5c2e2416d81e6 0xca65af87968623 0x1e4a1aec5130f39)) (q (w 0xdac3fb43818ca6 0x140e3068032872f 0x18c630187ab095e 0x2d12378cb5f15f5) (w 0x50c5a247f7827e 0x27409348f78f3a 0x1e7409c8738824f 0x252e38b86530242)))) (q (q (q (w 0x252c3c981371689 0x142429341378e2e 0x2eac1bc45098972 0x1e9c3b881130f2e) (w 0xc143c9826b04be 0x124444d809d0066 0x4c43d080d30192 0xde63ce823b0f5a)) (q (w 0x1a4c09383050f25 0x14241bc808f0202 0x1e8403d80810076 0xc12093c1370262) (w 0x4041af87931c66 0xde609b8131021a 0x12ec01986070f55 0x1e841bc80d31136))) (q (q (w 0x1c603883e50262 0x1c425c8e3919e5 0x4dc09887a107ca 0x33cc2908e3880e3) (w 0x25ce19e86929297 0x1e4c4f9c09d0609 0x324440808d12e6 0x4dc09887a101a6)) (q (w 0x1e4c630830481a7 0x252c069808f0d26 0x1e84093807100f2 0x1e92038c1370262) (w 0x19e43cd84430722 0xfa42be89a5091e 0x3441d38439177a 0x3c008800d03ba)))))) (q (q (q (q (q (w 0x1e5c3ce87ad0f42 0x1e4c1af813717b6 0x19340888131060a 0x14c182879306be) (w 0x1b404888b30d3e 0x4c409b894b00e2 0x34064406d8f42 0x1c4098806d01a7)) (q (w 0x1c409880d280db 0x446006807081a7 0x20c01d850906f1 0x1b409b81310f42) (w 0x12fc182406d81a6 0x4dc04786930f26 0x14c08880d100da 0x1b6098807101a6))) (q (q (w 0x1a4c5ed804d0239 0x4c43d082f505f2 0x13606180bd026e 0x1e403d869f1bc9) (w 0xc141ac805300e3 0xec026879312e2 0x12c425584b71136 0x2f409b81310f42)) (q (w 0xa8c5e140d380da 0x25c4041811d03a2 0x1e843258cf309fe 0x4461b881370262) (w 0x1c444082130119 0xd64029807900f6 0x1e841b88111060a 0x30c05e81370262)))) (q (q (q (w 0x2342038c79300da 0x1e84038808d8976 0xec046407181a6 0x34c09b87a100e2) (w 0x2fc401c804c80e3 0x136036813700e2 0x27406581011c65 0x1c609b804d0262)) (q (w 0x2440878cf30a4d 0x32c05288d0811b 0x4c43d08137011a 0x1e4c03883050c96) (w 0x1b409b803917e2 0x3403c4071809a 0xa8c5e181d1011b 0x192c27e8971023a))) (q (q (w 0xd1c4f981370262 0x2e603680b900e2 0x4c417a86930119 0x1ec67989f2811b) (w 0x2343c980b9001a 0x1c403681310f42 0x33cc0968304811b 0x24403887a100f6)) (q (w 0x134098808d0196 0x74404140b9826e 0xc143258cf305fe 0x1e841a380b900a6) (w 0x244034807100da 0x134098808d0196 0x225446840b9826e 0x1e403682fb017b))))) (q (q (q (q (w 0x1a405c87930d26 0x134098808d00e2 0xa8c17f404d803e 0xec037885080db) (w 0x23da037c02b145e 0x1c602686d10ca6 0x13403881210421 0x1ce409e8380809b)) (q (w 0x1c602686f70242 0x1bdc03887f70f39 0x19f4477404d809a 0x2402038c04d0f26) (w 0x23624488970896 0x2ea05cc64b07cd 0xec03f40d389ee 0x1b4411d877100ba))) (q (q (w 0x12e42df86c50c82 0x1ce402687a10a42 0x194c3c987ad0242 0x2f4040410182e6) (w 0x5ec2938a2f0056 0x1b42015c1730856 0x1e84080802b0b7e 0x1e9c3c881210e72)) (q (w 0x194c3c987ad0c9e 0x1e4432980710c96 0xc92015c64b0f5a 0xd244a581df00d6) (w 0x1e9c127824b0da2 0x34c258864f0a4e 0xb740b988cf0066 0x23bc36280710592)))) (q (q (q (w 0x1343d0879f0f26 0xac32587ab0172 0xae3d686530f22 0x93c325804d1e2d) (w 0x193c3d386530f26 0x1e2c4568d3c80d7 0x15942ce87a50f46 0x149c4168423137a)) (q (w 0x1eac3d680b90962 0x1e4c12780670c96 0x1e9c20983ef0ca6 0x234403581730c9e) (w 0x147400d40678c96 0x1240338a2f0a36 0x48439c804d0f42 0x193c3d386530f26))) (q (q (w 0x19e29984c28037 0x14a41d885870f49 0x277451688ff17c2 0x23443c3808d0a42) (w 0x6c3cb86050f46 0x1eac3d387ad0f42 0x6e05c864f0c96 0x91c2e1861d06a5)) (q (w 0xe3c33c406b809a 0x1e842cf87a50a82 0x1ac3c940718f4e 0x1c43d587a70ca6) (w 0x192c3d687a311a2 0x8e2035c0b90c9e 0x196429481b3084e 0x192c3d688d100e2)))))))) (q (q (q (q (q (q (w 0xac32780670f4a 0x1ac3b880550172 0x18143d1801b0da2 0x39a200dc64b0f56) (w 0x179c3ef402b869a 0x1c6308803280d7 0x23639880db105d 0x2e613280390105)) (q (w 0x20da069c39f1845 0x4c456541018fba 0x49e0ab866a8223 0x7d40938d410fa5) (w 0x9f40758684824f 0x3400787290dfe 0x178c6b485c6826f 0xfbc07584db0d82))) (q (q (w 0x1b54209800f0022 0x26ac3eb86ad13a2 0x14c43e80450f26 0x82c02f87750b76) (w 0x104c02286ad0fb2 0x183c4e880530daa 0x1f209bc1370f26 0x10443d386d11ae2)) (q (w 0x1c920b9c7a1081e 0x776238844f095e 0x13467f84cd0e2d 0x8463ce8491089e) (w 0x99640d87d503ba 0x22b424881dd06b9 0x145a13ec4dd009a 0x1e5c3ce83df02e6)))) (q (q (q (w 0x11c40ee88af06ea 0xe141c5800b0922 0x269413289f9115a 0x1e84026883d04fa) (w 0x9966bd87a682e7 0x142c26286490f01 0x10cc3c9427d809a 0x1342c387a70ca2)) (q (w 0x9f43ce84af0f5a 0x14d41c7848f014a 0xeec1df87970f4a 0x5cc294836b06e2) (w 0x1c5c45689a50762 0x284a13ec44f19fe 0x84217fc5331d7e 0x22b43d0827d13ba))) (q (q (w 0xefc5d388d28423 0x123c1c7853504fb 0x26940b9844f0f42 0x15fc13e4305915a) (w 0x22b44e689a50f42 0x9f62278305002a 0x25941cb86f10f2d 0x102413e853505fe)) (q (w 0x28fc00d879d0a2e 0x84418280a50156 0x1344fc88ad0922 0xd720b9c44f02e6) (w 0x124402687a1138a 0x5ce456817309ba 0x1e9c108c64907d1 0xfa45d3803284fb))))) (q (q (q (q (w 0x394217fc7a10c1a 0x14e2182c60b0982 0x22cc182838917c2 0x12443128e5106e2) (w 0x18c43ce87a1009a 0x9f4306803305fe 0x134248827d0652 0x1f8213ec6310f3a)) (q (w 0x215217fc9471392 0x231432583058c06 0x2162192c5430a92 0xaa442443298646) (w 0x192c6a6892110aa 0x151c2a2854311e6 0x64464587bd0652 0x21341928195032e))) (q (q (w 0x357473d8bc10c9e 0x150c327884d0c96 0x6540cb81911916 0xc9653088448553) (w 0x1e84194c60910a9 0x9da154c2a90c96 0x12c4592427781c6 0xc1632483048693)) (q (w 0x1e84479860b1ba1 0x6442a285430c1e 0xca21acc197032a 0xc1446287a10c92) (w 0x2152182c5490a86 0x24a2194c6490c0a 0x21240f2860318a2 0xc8c2a3805b1a9a)))) (q (q (q (w 0x248464583050f7a 0x21540cb81950322 0x24a21aec5430c92 0x183c142c197050a) (w 0x21141ae88f30f42 0xc142a285430652 0xca605789f4860b 0x10440988b915b9)) (q (w 0x23cc6e88d5d0c22 0x65c7338359050a 0x6542a481910a86 0x1062a3854506e6) (w 0x204c45c8c931049 0x15242a18dd10c22 0xc1442682a9106a 0x64464589210646))) (q (q (w 0x21243de8195032e 0xa121aec3590082 0x150c1ac835d11e6 0x2b2474642858a8a) (w 0x4c40ac8a9b0f42 0x16c12386410bd6 0x24840208849050a 0x65c0c88c8b0f7a)) (q (w 0x21341548835032a 0x25bc3934041860a 0x55c0a88a9b0e0a 0x6540cb81911916) (w 0xa1602082a9106a 0x29c17984b7006d 0x1524623863c86bb 0x65c0c88c8b0a8a)))))) (q (q (q (q (q (w 0x26a4182884d032a 0x21145c787ff050a 0x183430588551026 0x15242a188c50c06) (w 0x10415488350a8a 0xc920c8c305109a 0x16c0c887a10c26 0x204c32c88448323)) (q (w 0x23143d086150c26 0x15242a1819106b2 0x193442a40418082 0x10442f87a10c12) (w 0x64624182068083 0x6560c880271195 0x115c1b8857f1e45 0x11341ba419788a2))) (q (q (w 0x44c0d085391422 0x10400685611336 0x6540068197040f 0x248a0c8c0130322) (w 0x540c841959492 0x65e21287d28323 0xa1617f89470f5d 0x4c10381910f31)) (q (w 0x15fc3cc4207802a 0xdc40068407078e 0x81c22b801308a2 0x44a103c191002a) (w 0x112c3ad42a994ce 0x81a17fc041040e 0x138c1544305814a 0xd6c5ba83570553)))) (q (q (q (w 0x4c2bf82ff1b96 0x6441828207090e 0x1f841228ae485ff 0xc1638887ad0dde) (w 0xaa4192c60f0f59 0xd66307879c8553 0x183c3cd42a98552 0x64417f82a906e7)) (q (w 0xde6307804c8553 0xaa617f81910552 0x121c154800d1335 0x309472842a9840e) (w 0x113c29c81910026 0x1f2217fc2070552 0xbaa1c0c8310cfe 0x3419843918296))) (q (q (w 0x81c15482ff090e 0xcc477c84048553 0xaa41038487001a 0x394422542ff8082) (w 0x101c4df80411202 0x31543ed4331880a 0x19f42e387510dd2 0x10a421584090d62)) (q (w 0x157c2b186530c96 0x294198805b1ca2 0x3420289010896 0x121c0c8801305fe) (w 0x64602082a9040e 0x482154c6150241 0x18543ce42ff8c1e 0xe7e30a80328663))))) (q (q (q (q (w 0x6460c880ab040d 0x10424284ab1161 0x1e6c55987ac840f 0x2ea1e3c04d0f3a) (w 0x9ac21843e788aa 0x13ec1f3417582ea 0x27b43d6426b86e2 0x1041ba44138f3a)) (q (w 0x109e020889a86eb 0x2802214c0411201 0x1044ee44338082 0x115e0208a1e8873) (w 0x1cba241c0411161 0x1040cc44858082 0x121e0208ba68333 0x2e1a25cc0411101))) (q (q (w 0x10433c44bb8082 0x13360208b128983 0x2e9226dc04111e1 0x10443d44ff8082) (w 0x142e0208cf28a13 0x363228dc0411add 0x1046c8451d8082 0x150e020893e8a43)) (q (w 0x2f222a2c04112f1 0x1046cf45478082 0x15f60208f008a93 0x35c22ddc04112f9) (w 0x1044d845bf8082 0x187602089e88bcf 0x28ba318c0411acd 0x10434f463d8082)))) (w 0x19e602088ea8cd7 0x39320bdc04102f5 0x10445946938082 0x1ac60208bec8d3f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,16617317561419301641822435184342130698),(13,123707273224246),(14,864778000343646241),(18,123159195344929),(19,16711803063),(21,1117025211222769719),(22,132505178472512),(23,90068884532268669761585190),(24,2150183034105780239313138958794822),(25,1753174),(26,58034269075629479643529248),(27,616564265231618840321659682931),(32,229),(33,6899870500373311791134),(38,12214255649),(44,66497598520821549844570252),(45,1425454),(51,8855495628299160641650),(52,7969808679346279465096),(53,9150593972439249518625),(54,9150449855604658192552),(55,564568665895151981096003018889),(56,1753191),(57,118210050777247),(59,72543814182993071559933984),(66,2312442300960211771139970346336296),(67,282280555164973319511150526504),(70,9150566931048664883227),(74,87415134281760),(76,4462667441651053929332178511077516),(77,355825057190502431),(89,4612194960922563051549),(92,72845455256526777952116872),(93,995415378846400626),(94,136353938849935),(96,968380033428308121),(102,53199119357155449502834830),(103,72543814183016161840848928),(105,127008157278374),(108,8043618172539943247899),(110,15089733922307694649371),(111,579423646275164651110762283039),(112,563016478237302816),(122,55315034689386229911437448),(123,8634062633025789968498),(125,117661637206080),(127,1085470326815842477),(128,67706708911460804438311008),(130,508942495779127313),(132,69823103859028155311857711),(133,72542633375163836296192038),(136,118208171483169),(137,13960339607),(138,119311038160928),(139,579418205149520476627209289787),(144,12215115830),(145,864778000343892001),(146,8855446047466539458593),(147,1008911880117485601),(149,1013397337870123150),(153,864778000343957537),(154,869298093518168209),(155,7084391984855558004800),(165,15435522103),(166,1008911880117420065),(167,8855365002463449587776),(170,594269252609549336162979020847),(173,16643448862),(175,1058470170803470504),(180,9150620974240502358075),(182,544759510679549847462653173900),(184,8855148785700870299673),(185,986406528108871734),(186,8892253987565024190600),(188,8892371075658583056529),(189,1013423727491358865),(190,7859263322892843270280),(194,264949999373044715355489165326),(195,9150593972440189042721),(197,14905419600110310195234),(200,14161666199),(202,614088989542040300900630102042),(203,74961665822190993291083808),(204,12081004712),(208,113813212414094),(213,118211594543287),(219,71333006696401531641987104),(220,4464621029225755172881),(222,297137347494716231541116469282),(225,136354475810912),(227,508960089374588960),(228,127006882013353),(230,8855446079355061403737),(231,9150666051479267893455),(233,4868293345967603203088656224075916),(234,127005874454574),(236,9150666051479267647654),(237,136355549880457),(238,8338941751643963318386),(243,307042076882487431396084695084),(244,8855495625549374685325),(245,16949685328359529442341665865445228578),(250,1008911879848075288),(251,128654404575279),(253,37783175050993310903001119),(254,1080966727188471920),(257,1115162498626862554142646482961081441754259482),(259,8006855315719552426126),(260,950309554120777759),(261,65893541200650740385185806),(263,1277980),(264,16174727283),(266,544757696995631995089851752600),(267,1058472918306521134),(268,842273747243212914),(270,102816686727334),(271,75264229494199290384801945),(273,78620383592518),(277,68915524023598193443070102),(279,792729753094504593),(281,792727004046802990),(282,41210814485549176227590131053978976282),(287,914281307998478367),(292,360331405596942367),(296,1013412731167154326),(297,106115422871725),(306,594266229593897908604605038621),(309,8154429270511809306781),(311,4464621008332886638617),(315,4243160997508596293663),(317,9150296712868308394014),(318,119309226369078),(319,100617462112370),(320,102816485367922),(321,102816619585650),(322,105565599793213),(323,100067639189619),(324,711652313672458273),(327,9150593984536695742522),(329,136355147202666),(330,9150666051479267631279),(332,20771621605574722358532351492748804162),(334,136904298913935),(335,539799890179962280573300899872),(336,102816619053134),(338,8043618185727237677083),(340,12215115863),(342,75264635128894884081279129),(344,4611978784842451255322),(346,136353804320784),(347,65893541556477997068533816),(348,8523413677836462317741),(349,6899906540717217112215),(353,4868350298766709493825410859974770),(361,1117024664487215279),(363,8301958157414907936913),(364,526974488891007008),(368,7932942225992777457819),(369,102816619290738),(372,1008911879848984609),(373,126456320933946),(374,1117010367413059752),(379,1121496924475826326),(382,62265509529843026824314927),(383,12215115891),(386,58035154640971347182084128),(389,136355214180507),(391,851283145722814619),(392,2434168959531839468935591106019362),(402,12214829171),(403,4169401060405050335257),(404,968376186748395635),(408,123157516910679),(409,869297544567799922),(410,968391028141899890),(417,391232578355881277534075486238),(420,1013428127752511641),(421,113811735838895),(422,16173719607),(426,8523220013704488566848),(427,15436529788),(428,123157517066336),(429,126458871070816),(430,9187523502030688821363),(436,14794739153262386675778),(439,14430052505),(441,119858982183002),(442,14228750536),(444,12214755361),(446,1468229559387750471),(447,69823878784447326914224270),(448,8043618153843279872031),(449,16175120566),(456,126456320933943),(457,127558852731055),(458,70729097265501268822294642),(459,1117015867454496920),(462,15503999127),(463,1753143),(464,12952461342),(465,1080969475833340048),(466,1049459124130234482),(468,5030631863352923613366808732680307),(469,127007485706321),(470,102816619552927),(474,824246703410585742),(475,2914842299064660647967),(476,1008911880251637793),(478,123709487775768),(483,1008926175512887350),(486,1080993118353580239),(487,1010196854678518973768973959200),(488,9150666051476381884515),(489,117661637238967),(490,436899196936232992),(493,7932816109807967150113),(494,129207784546474),(499,8154442783510117376206),(500,16644489331),(501,355810761995763743),(504,1040432681274703918),(505,74961333740315296645193758),(508,53801811172329814988398618),(509,1121524412870746278),(510,1085494518957351078),(511,72846304054485687295729778),(513,123314123386405015691821122),(521,8265123229802110042144),(525,8855148809891133005857),(528,4612122917624323768337),(529,508966136822898705),(530,74960484802728311279583264),(531,119311441690777),(532,123709286916303),(535,132506655146159),(536,72845344589573134576918664),(537,118211191816345),(538,1040432681274695731),(539,136904701304985),(540,123709622509772),(541,74961887327304886346448928),(542,1080987069898670224),(543,1053944579802652841),(544,1117016966831947890),(547,842273745968218226),(549,118211795902578),(550,120410819158130),(551,120410953375858),(553,1117024664621359281),(554,119860996235379),(555,7933050324479871901896),(558,126457663111246),(559,136903627808882),(560,277331515939561726010775109666),(562,8338910223695779127410),(563,8597025012095827361942),(565,15436882102),(566,1040456873416515791),(567,616567892599378012461369319538),(568,124259378307186),(569,945838393240854617),(570,69823841881953629843873951),(571,118208171581585),(572,9150296712871999447073),(574,109413957820530),(576,65289927183387823859957839),(577,977397681265098894),(578,9150643533480191475826),(579,136903762043084),(589,864776898683871263),(594,2434136767347830231678982132613144),(598,981903480452710515),(601,614085967374767942506377764890),(604,14832836817),(605,121510733349021),(606,508950193568604177),(607,123709622239385),(608,74962256311735308865028210),(609,1080993118353318063),(614,118211392749710),(618,66196436693305054948753422),(621,1040449725315334286),(636,616563963442912835274760495218),(639,986403230916870298),(640,85218258731082),(641,1753203),(642,508960090112655377),(643,8855256894083166642233),(644,1058472920589369458),(645,123709286916241),(647,129205167054999),(652,508942496047685664),(653,842273747646120104),(654,842274297670369447),(655,594280738806936846278479700010),(656,995413729243398294),(658,614090802635468642497459511328),(661,127005405601937),(662,106115422740637),(663,8523229028602338467990),(664,1053944578527313966),(665,129208120270962),(666,15705358563),(667,15436898419),(668,15705333875),(669,136354878718048),(672,1058472920455127154),(673,986406526230118514),(674,1058469622188793970),(675,986399382491603098),(676,1085484072322023622),(678,69823841746828046554751146),(684,1080990919330308294),(692,4612095881731566288927),(693,914292853273387022),(694,132506654990481),(695,563000535318700064),(696,13282196222757367775272),(697,118209782366254),(699,132504037032000),(702,8302021240799134081227),(703,1058472919313989746),(704,1117020816129196200),(705,1117024664621220008),(707,563012083009732682),(708,16617317568843919526204783753802522650),(709,486447588594638895),(711,1121511768487010418),(714,72846304054465343981478002),(715,117269494288334069109948482),(717,65893541281724879593799712),(721,128658296979562),(722,8855364996965891448886),(723,123709756268701),(724,292766964282286097),(725,8892371077308252373008),(728,1058458625931321514),(730,8855504637145870639246),(731,131957302050988),(732,131957301805228),(733,6936818041063652671602),(734,4612231004564197179424),(735,132503232192657),(736,927827290380312637),(741,8375673092609590755485),(742,62266395009596707683442736),(747,71032915325062643820626034),(748,1017933926738837618),(749,963836847220981792),(750,986406529787338927),(751,70428341721281187605495922),(752,37783138157505163148353567),(753,124808731189362),(754,9187505487634125914295),(755,69823546729544850863652978),(756,134154512908402),(757,37782879758955350617096239),(758,124258908258418),(760,127008761307311),(761,1121523314097250473),(762,67706929840000690592940057),(763,136901680824378),(764,136905641074802),(765,136905640812658),(766,486447589735653418),(767,9150512881256066441231),(768,136901748514985),(779,15053083658781287170102),(781,70730241089731879131857010),(782,123709890977992),(784,16644882556),(785,4612230989720387510304),(786,55011437963718945912832032),(787,36574175444396339576045600),(788,72543445311136153897451552),(789,544971293066526745),(790,9150593953747551846433),(791,968389379277144214),(792,1013431426757615773),(798,123709890822301),(799,4169401057656271274009),(800,4612194960923368480800),(811,1751936541212688394),(812,127008761372847),(813,1040455772025577647),(814,15089887040847405711394),(815,8670951604924969795648),(816,70730204178244728043077658),(817,579423644061276086305651294255),(818,9187518983037898793074),(819,14499591248083033849922),(820,14757935753601934344246),(821,132505379938449),(822,6825858310556631916575),(823,981871590654828571),(824,1753209),(825,127005875183673),(826,1117015867520909405),(827,37781330205429361757511722),(828,8080516178031825715357),(829,968374535870169230),(830,1116998272919207993),(831,409872651033993247),(832,436897547668414481),(833,123707944517696),(834,119861197004915),(835,1121516718168154226),(836,14905509706191610757174),(837,14942313105852063088706),(838,15052993570294320398402),(839,3187015),(840,8523219982912391184416),(841,98967926169768),(842,12953026656),(843,8855364976076176875535),(844,53199119357155448965939336),(845,129206173704365),(846,4612167953620597694493),(847,116562259992721),(848,16644751475),(849,67706930267882239759450143),(850,96768164479022),(851,9150512881256066572303),(854,1058451475145834560),(855,292764215570325529),(856,118211392749713),(857,986375740105891990),(858,995357646566055968),(859,1117024664487059631),(860,1040451374918820039),(861,102266997989527),(862,100617260548239),(863,481935743771099215),(864,1053945129088696474),(865,136352327688256),(866,562985691509030944),(870,37783101309056311812956207),(871,8375664079363223412878),(876,7600923336367873310753),(877,1080992568462647392),(880,10671570977),(881,1040451924875460722),(885,1062978720179241074),(890,118208171557006),(895,117660630016064),(902,1040451924875534450),(906,1017928977057505394),(912,1017933926604423282),(914,1117016966630621298),(916,842273746773524594),(923,127008022913113),(933,1058473471284658290),(937,8855301933380123099169),(944,1121520566459342962),(945,136355549855856),(947,113261912186958),(949,121502545149984),(953,614085967338302354055906263238),(956,3948040130970779901969),(957,355820107844632593),(958,644071377401937999),(959,9187537021627811831922),(961,8043645160598039691296),(962,436896997979717657),(963,136353335009462),(964,62266542601553249636319264),(965,1062978720179503218),(966,1013428126947156118),(967,8043645193034236928064),(972,15436791990),(980,579423646275164647812227350559),(986,3947959048583220944913),(989,8523422707028097401039),(994,128657223237738),(1002,986407080079966322),(1006,1040433780786192499),(1016,1080969475833340078),(1027,127007485976746),(1030,4612194978517702271008),(1032,73752592550288586625744955),(1034,102816686727282),(1036,131955757572208),(1037,8338914727845095194738),(1038,128658095661223),(1054,1017933926738862194),(1063,436899196600541213),(1069,126458199785502),(1070,8523382168583667310797),(1071,1581239),(1077,1008911880251703329),(1080,837770147146154099),(1081,8855495628300301713522),(1083,1121520564580032626),(1084,8265123235299668262944),(1086,1080969473349263407),(1087,508960089509019718),(1089,127008090284185),(1090,75263971167721363864731762),(1091,9150621011629736509529),(1092,1117016964818419826),(1093,1058459725644046478),(1094,34155069282441135797829663),(1095,8264979067335235330075),(1096,136355548913776),(1097,9150602976892477169778),(1098,14497276047),(1099,118761685909711),(1100,1117016964482875506),(1102,1012669107979486760398422941730),(1103,436897547735801887),(1104,129208187412594),(1105,8855148803293056737310),(1106,114363102445735),(1107,1058466323385434319),(1108,136350045986846),(1109,55313890563358362695893018),(1110,120411020517490),(1114,74961665939323621097078814),(1115,1058448728514674830),(1117,101167352111254),(1118,114905475383328),(1119,114906549256240),(1120,508942495779250208),(1121,8855301932278463569979),(1122,1099002566443196530),(1123,846779546565165170),(1124,544988887400505376),(1125,16644882646),(1126,8265069192108837552161),(1128,16644751542),(1129,16644882614),(1130,544751652587908354480348020884),(1131,481917598943272974),(1132,270248416590946333),(1133,544988887064903712),(1134,127558852591791),(1135,4746623651378161915589252960665647),(1136,8670987639217533354032),(1137,842274297670320242),(1138,562985691509096496),(1139,72543592605865566408417312),(1140,508942495175229478),(1142,102266998014131),(1143,562985691509096480),(1145,1044962122311065775),(1146,1026926830329102489),(1148,8855491084563197567006),(1149,7564079388915934544008),(1150,594245071879327059109264850984),(1151,1040449725382910154),(1153,74962034734607802572284018),(1154,16644751484),(1155,136353267761230),(1156,117660630564928),(1157,117659959279646),(1158,1117012562409168989),(1159,12214829143),(1160,1040432131183337622),(1161,9150593984536427307062),(1162,9150422813657874776121),(1163,2434136757675242939008448914014232),(1164,136354475982944),(1165,8486367051903113371681),(1166,4612194984014454841361),(1167,14315123807345938333762),(1168,98967590600828),(1169,136353804664890),(1170,136353804435486),(1171,136351656951838),(1173,986407080080007323),(1174,1098993770350174322),(1175,8670956121171934175346),(1176,136352328237120),(1177,136354475720800),(1178,8670816494190054449266),(1179,986407080079573106),(1180,1121524408642306150),(1181,1085494517078286505),(1182,14832607381),(1184,1058448728716075162),(1185,1044962120432017583),(1186,1040432130981970062),(1188,1017916332539568242),(1190,614054529363309102598229131288),(1191,1121520564311597170),(1192,53801811172330366824841242),(1193,66196252509633430609363084),(1194,66498484090637877469454481),(1195,508966136890007599),(1196,1058472919582457970),(1197,8855446076609705607312),(1198,15436791923),(1199,7084387473003217420304),(1200,123159933321309),(1201,16644882547),(1202,127007553347726),(1203,562985691307573277),(1204,562982392370028573),(1205,126457662562382),(1206,72542633564358456723636254),(1207,968376734893449369),(1210,136353267212366),(1211,65289669010057027776749704),(1213,102816753819802),(1215,508963937866752047),(1216,136354878668890),(1217,981902930159517811),(1218,828762947891413043),(1219,1117016964952678514),(1220,1053944579131490446),(1221,103908211359776),(1222,1058448728514699406),(1223,8523413677836462268531),(1224,1040449723973427314),(1225,8634067138824910782578),(1226,3948013104425213583391),(1227,1121523315237920918),(1228,614074480144479855103802032160),(1229,1058466322848465038),(1230,132506654728337),(1231,96218408665131),(1232,292766415130460189),(1233,842273747780182166),(1234,990912328974811250),(1235,1013428125940572305),(1236,977343248056573984),(1238,842269349196808334),(1239,96218677321870),(1241,1080943079768596527),(1242,747675611052908593),(1243,65892065542198983366279192),(1244,113810661957786),(1245,842273747041992818),(1246,563012083009585200),(1248,1040449725315760270),(1249,1058469622188712090),(1250,8412728729038447386839),(1251,6936818044912748806259),(1253,968389380955103382),(1254,14430126247),(1255,72544183262030423676387342),(1257,126458870521952),(1258,127005405356078),(1259,118211594494102),(1260,1058473471284396146),(1261,1013428127954157718),(1263,846779546565034098),(1264,842273197286178931),(1265,1116998273120706712),(1266,119861331779699),(1267,8523287577596651708530),(1269,126456052187152),(1271,37783138157505163483897887),(1272,563012083009781840),(1274,837770147750133875),(1275,100617193595030),(1276,120410952818802),(1283,101167352119342),(1285,6715263390866586460175),(1287,562985691509047322),(1289,8634067138824709456076),(1290,508960089509019662),(1291,123314123386405014953541657),(1292,481939042305957930),(1294,436897547668422673),(1296,936845490254913676),(1297,1040449725517127830),(1298,4612167956919938048026),(1299,544988886527975456),(1300,74957828543627195104747552),(1302,9150666051479267909830),(1305,100615985512590),(1306,292766414929133593),(1310,508966138500882511),(1311,8117553796211801309340),(1312,1085492866602901679),(1313,102815746965565),(1314,596756014607177867081553363110),(1315,4169450602749730758703),(1317,1085494518957400233),(1318,122408351372412926619615298),(1319,4612194984014522097711),(1320,563003285842886688),(1321,103916332564659),(1322,3579060207453001220110),(1323,563003285641101341),(1324,131956831862896),(1325,12282306713),(1326,6789122479188201341073),(1327,7121285486749087408281),(1330,122105197422654854925770786),(1331,114905475416096),(1333,118761685827751),(1334,102816619585687),(1335,127008761307319),(1336,8855301932278463463456),(1337,14497276114),(1338,594281949282553230759247872096),(1339,1008911880251736097),(1340,1080969472007086127),(1341,4612095881731566354463),(1344,127558852665527),(1345,1121523315976560841),(1346,4612231007314720849945),(1347,102816485294234),(1348,4612194984015662809105),(1349,309521583406471128460841713695),(1350,824246153520562329),(1351,563003285842837578),(1352,1008926173902381086),(1353,1116992773347090489),(1354,62266763768837797346541600),(1358,119303521927200),(1361,36574175444396339576037408),(1362,1053962167894270027),(1363,69822218379288215059660832),(1365,4612231004564197171232),(1366,8855419053355559501905),(1367,103915862737067),(1368,1080987069696835665),(1369,563003285842821152),(1371,1121523315976364201),(1373,65289927295978364233457804),(1375,136901480038553),(1376,569518311243621778656233906208),(1377,614085967264501865862003212471),(1378,1058466873409683661),(1380,100616052662417),(1381,118208238706833),(1382,6714907609245273161760),(1383,1040450275608232111),(1384,11812593815),(1386,102815075917981),(1387,100616052662414),(1389,113810192195737),(1390,8707921672962785788108),(1391,34156102363165156679475231),(1392,65289927075298683755561039),(1393,1040450275608510671),(1395,74962034874231485580984362),(1396,127007485984943),(1398,6420029949731114803232),(1401,123617277192009961460531234),(1402,4612167953620597465117),(1404,4611978784842451247129),(1405,136901412388918),(1406,114363102445743),(1407,1080993118353596618),(1410,15101247670),(1411,136349642842136),(1412,101709188038688),(1413,70730204169238078947467406),(1414,72543592795042589885022240),(1416,481935193277063238),(1418,29319845736439718850330655),(1419,118207567044691),(1420,562999986703556637),(1421,544757697290793403921059741836),(1422,118211594076303),(1423,4611978784841914384401),(1424,8264573726324194410528),(1425,539798077787411095000730517536),(1427,116004651491402),(1428,118761684885575),(1429,8855301933380122583070),(1430,14429577299),(1432,4612122903329330552849),(1433,824258249557745814),(1434,127008761372855),(1435,972895730301067417),(1436,69521499588903460187791392),(1438,1044962121573015718),(1440,37783396411922195417620512),(1441,1085463728604979342),(1442,12214255646),(1443,1085496717980950733),(1444,127008023134361),(1445,510086307918688286936800813088),(1446,127008023134391),(1447,131956832125040),(1449,128654740144299),(1450,981897974974750798),(1451,554655170651310261786093281305),(1453,127008761258150),(1454,127008761258167),(1455,508960090113040416),(1456,101709188136992),(1457,977349845126438944),(1458,136355885252797),(1459,7084234337974791905344),(1460,127008090284182),(1462,544759510679549847462653173908),(1463,98416693051451),(1465,100615985537169),(1466,126458468417626),(1467,8855495625551522644155),(1470,481935193277063182),(1472,8634058125027915120782),(1473,508960090381475872),(1474,309521583406471128460774604831),(1476,120407261962397),(1478,127008090284191),(1481,118761685827743),(1483,8265006121917610459168),(1484,87971601793039),(1488,119303521828896),(1492,8670987648569557074094),(1493,7600878300365559554063),(1494,8670987648019868508330),(1495,127008090284215),(1496,8670987648019868377263),(1499,4612194984016132972623),(1500,1058466323519676623),(1503,1058470170803519662),(1509,123616834470152191827386402),(1510,563016481593065532),(1512,118211460325521),(1513,127007553347729),(1514,113810125045910),(1515,72542633411202530799190095),(1522,70730683825120790760251596),(1523,126458467917914),(1524,1040428282691272873),(1525,11812593834),(1527,481935743771074586),(1529,9187446931491174793366),(1530,711654512695975969),(1531,486447590205251631),(1535,864795044317855900),(1536,932347387044118544),(1537,1040432681274704047),(1539,8855274878243026100282),(1543,4612194960923368357905),(1544,1040432681274695830),(1546,436884901674221593),(1548,292766414593564689),(1550,67707557569739948162424879),(1551,111607611670570),(1556,16644882625),(1557,981886981669904411),(1558,11031603344631304355874),(1559,4169256924873861890073),(1561,128107534688406),(1564,4169256927072885145629),(1567,8855495625550381531290),(1568,8892389092256384262289),(1569,15503999119),(1570,508942495175229454),(1571,833228057832972320),(1574,94017841135663),(1577,127007553347743),(1578,292764765259030545),(1581,508963937799495697),(1582,65893541281724880130670624),(1583,62871706577752443885592712),(1584,10671562897),(1586,8855274911783164182555),(1587,1085496717980573866),(1588,119861130215514),(1589,118209782366383),(1591,7600923336362504347663),(1593,837768498281513018),(1594,8265123235304366096417),(1595,96218006151321),(1599,810742502202261534),(1600,4612194984014454849553),(1606,100617260753049),(1609,4612194984015663161404),(1611,118209245339802),(1614,1040445325658235025),(1615,127007083249801),(1618,102816753819818),(1619,101716571013289),(1620,563003285641371677),(1621,1053944579131490463),(1622,121510666354899),(1623,7969898751338826875028),(1624,837765749569536142),(1625,833262149740863630),(1627,7600567523956274872380),(1629,1013397337601654926),(1632,9150566928848098377817),(1633,9150634525731381903510),(1634,833266548525547670),(1637,508966138030923808),(1640,14430126223),(1646,4612194978517701885969),(1655,96768768680081),(1658,1117015867252736089),(1660,8892141388778314014750),(1663,990912328639144093),(1664,1117024664621359272),(1665,131957033476281),(1666,981871586695684126),(1669,968375087236645023),(1671,132501755133982),(1673,1121524412602171542),(1679,8855364983771751915550),(1680,7121294485151041167390),(1681,1058472916629209118),(1683,128104850071694),(1686,544988885588344857),(1687,1008893188419584033),(1690,123707541356602),(1693,1085468127255675049),(1697,9150666051479267508390),(1698,12349530255),(1699,1117019159747502185),(1702,8707921672960638042284),(1703,101167352111263),(1708,127008761258153),(1709,1116991675178483832),(1711,968375087236792473),(1718,124806650757288),(1721,113811266068646),(1726,990912328102273181),(1728,120409073909919),(1730,4464621008333423632416),(1733,101167351988383),(1735,113811198918822),(1739,127558852731046),(1742,131954348261472),(1744,1040432681274720431),(1746,968374535937319057),(1748,118209849516198),(1750,126454440845342),(1751,126456052301854),(1752,1040418382992457758),(1753,8375664084311025746090),(1755,864776896872423488),(1760,8265123242997524987979),(1761,3948017612972643278879),(1763,67706967192906584519057504),(1766,1008905284121591904),(1775,292766964819157017),(1776,37222805972214643538891600549358239889),(1778,8855301948225745174700),(1780,8486213926217247629345),(1783,463918595744325646),(1784,7600923328665922953231),(1785,981863890114289680),(1786,614087780320883600220469518383),(1787,1080949679992610877),(1791,5829463893706811899934),(1792,7600896270784342130720),(1794,136351656935452),(1796,66497856833787026402918545),(1797,4612231007314721300512),(1798,8855139752660340957216),(1799,20771215915288153484462613428554760226),(1802,563016481123041337),(1806,55617266144289887205113992),(1808,37782510941182860168790047),(1809,9150639005139001606187),(1810,23878683261842879380979743),(1814,126458870571104),(1815,111605732392974),(1816,123707340349585),(1818,6973711525362110013470),(1819,8855491110951476633678),(1821,14362787964),(1823,136354878177310),(1824,539769061058762446553242501160),(1825,1053962166686457949),(1828,1013397337870090382),(1829,6973693518111768363158),(1832,15436529779),(1833,9150639005135377129515),(1834,136354073067610),(1835,4612194984015663063088),(1836,8855491099955487432747),(1837,16644489340),(1838,9150593986731289804832),(1839,7600896314764337471503),(1841,128658296430698),(1844,136351925583930),(1845,136353804828750),(1846,136350045888542),(1847,4612122917624927739921),(1848,8855301930079440609313),(1851,136355549462640),(1852,126456052252696),(1853,74962256293718160435437736),(1854,8043428996612623147089),(1859,981883686357368922),(1861,136354878062608),(1864,1116976278793887833),(1865,1116978477548707933),(1866,8043649714780571410522),(1867,927827291655610446),(1869,1080949679992873053),(1871,963853891463290969),(1873,7969961796231957798986),(1874,126458468679770),(1875,15436791932),(1877,136354073329754),(1878,136353804419100),(1879,264949999373134790097285537823),(1880,136355548889175),(1881,136355549724784),(1882,8855139800492855271457),(1883,136354878570574),(1889,869295894763380881),(1890,8670987648569691291822),(1892,127007485730897),(1893,1053956124741918895),(1896,131956831314032),(1898,4464621029225755320337),(1900,136354878406714),(1901,136349106462736),(1903,72544183090835353116205070),(1906,1053944575707963435),(1912,1040450275608486038),(1913,65289853522512868277403784),(1915,508966138500620335),(1921,1022428724232855659),(1925,56221765875503560011464736),(1926,702645114417717281),(1929,136355146809450),(1930,8855121781696299016225),(1939,6862837375893064073265),(1941,65289816399338940839149704),(1942,87971601793177),(1943,70729023050632425472737306),(1945,594281949061138196001941061658),(1948,136354878455872),(1952,126456722620471),(1953,126456723587136),(1960,8265069192107898028065),(1963,8634085111984552419361),(1965,8634085138376321482785),(1967,4169446081556575019022),(1978,3947959051882494025745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eea378c0411489 0x10447a47058082 0x179602085e48e4f 0xdfa397c0411481) (w 0x1041ff437f8082 0x11b6020846c87ff 0x177a115c0410455 0x1042eb45df8082)) (q (w 0x13e602084f88baf 0x1ba2cac0410b29 0x1044e2406f8082 0x217c32689328083) (w 0xb9c28e821c8eb7 0x180c3f9451d8326 0xd8c2c387f48ee3 0x644778477586ce))) (q (q (w 0x19243f9478195c6 0x1e023ddc6090f43 0x174c4b247bd890e 0x15222e9c06315d2) (w 0xd8c33f45499772 0x2d1c2eb47f786ca 0xe242a445d78a66 0x1f922a4c3c10f02)) (q (w 0x2a3c3fa47ff8c2a 0xd941b1864f0fd2 0xd8c54748138fce 0x113c220482586ca) (w 0x20b630987ea8883 0x1f9a41ac7f70e7d 0x18143f947f78fee 0x212632587e8908b)))) (q (q (q (w 0x1fbc1b383630b0d 0x15fa426c7f50f76 0x7c40cc838f035a 0x1dfc3b0837507ba) (w 0x18543f987e510ee 0x20b43f685330c12 0x1fb20d6c84d0c1e 0x19343f9482d8b0e)) (q (w 0xd8443f484d8c12 0x21fc3f4485186c6 0x1ec42f587f490ab 0x1fbc3bb8247035a) (w 0x77c1ee48598f76 0x1fd43b0867706ea 0x21643f6877f0a66 0x1fcc42687cb048e))) (q (q (w 0xabc1c8860f0c12 0x1ec43bb87bb0fde 0x1e020d6c7ff035a 0x11c43824677895e) (w 0x120a238c5330f02 0x13323bbc0630716 0x192c422477f80c6 0x36c095871c8fff)) (q (w 0x20943fa412b81aa 0x14cc033881a904b 0x20943f387f5105a 0x1fbc157836706c6) (w 0x18543f2860f0f76 0x21240d686130fd6 0x1fd20d6c6090fe6 0x1ec413980d5141e))))) (q (q (q (q (w 0x1f2c38a85ed09ae 0x6b43ca853310be 0x11f45d483748f77 0x14cc0da857f16b6) (w 0x1134412c1ad0f2a 0x13cc41247bb8f76 0x1dd43f647bb8f76 0x193c3f747758f76)) (q (w 0x14cc41647758eea 0x1fbc32587f5052a 0xd9c1b187750c9e 0x1faa1b3c1ad0f2a) (w 0x1f8a1b3c3670ffe 0x1fcc0d68795004e 0x21523bac7e50c0e 0x1eee1b0836306ce))) (q (q (w 0x1fa23f6c7ef0eea 0x1eec3f747ff90a2 0x209622788a68f77 0x113c3dd81ab0fc5) (w 0x1eee0d687950fda 0xefc3f584871089 0x26943dd85d7115a 0x1b5c2df807c8fd7)) (q (w 0x1a0400583d907be 0x123c3f183c5107a 0x2bc0d585350922 0x1e544fc8b4d115a) (w 0x1cfc1b387e9035a 0x1fac22789a50f76 0x148427d80ec80fb 0x273405785430e52)))) (q (q (q (w 0x1f422781ad0f2a 0x1c7465487f480fb 0x150c49b80e70922 0x217c3e5807d015a) (w 0xd9c3f481ad0f2a 0x1eec30387a080fb 0x8da03ec07d0fca 0x138c545425d84ba)) (q (w 0xf1603e881286cf 0x21521efcdb31125 0xd8c1b082a10c96 0x6b43ca83c50fde) (w 0x16fe28084468a43 0x148629086070fe5 0x1e541b283630b7d 0x2bc03e87e7035a))) (q (q (w 0x6b43ca85210fca 0x1ec403e87f68a43 0x18439f45bf8a42 0x19ea36bc7e30b7e) (w 0x1e541b283630a02 0x1dd403e87e7035a 0x1f43f388350dae 0x1ffc280c5210f62)) (q (w 0x1f9a1e2c3c50fde 0x14843d8807d0256 0x133c1e285bf0e7e 0x1f43f3836506c6) (w 0xd8c1b085010446 0x145c248848080fb 0x192443f87ee8257 0x1fcc3f1836306c2)))))) (q (q (q (q (q (w 0x9c03e87e90c06 0x1e5403e86030fe6 0xc8446c41ad835a 0xefc22b84d68447) (w 0x1e04253848286c3 0x192c0d643638712 0x66203ec07d0ee2 0xd9628e81ad8c02)) (q (w 0x14cc3c583e316ed 0xdb42288484878b 0x192c2ac84c114d6 0xf8e2bf85330c9e) (w 0x16e40c680171a85 0x1bac32784578a66 0x192c29983e307ba 0x192c35c84848903))) (q (q (w 0xe3456e448587c6 0xf8c299848506e2 0xdc4327887287c7 0x121424083e30b22) (w 0x69e0d3825c87c7 0x1f8212ec5cb0b75 0x45e1f78585022e 0x1206510821304d9)) (q (w 0x20c229855f11a5 0x3c002801105c6 0xd040e980e90d0a 0x884240818f031a) (w 0x193c0bb84af0076 0x2c6c3f88a2083a7 0x8840bb864f03a6 0x232a0bbc03b06e2)))) (q (q (q (w 0x6a42998729015e 0x20540d681991126 0x24942d482b483a7 0x1ca403c899106aa) (w 0x7440eb805b0a6a 0x74c1ef88930352 0xb8c40a81ad0332 0x3f408383390676)) (q (w 0x3f607288c70636 0x290a083c255045d 0xafc16283510576 0x8c411d83530592) (w 0x6c411081d503e6 0x6b672583128353 0x11242a383bf06e9 0x2ebc5a681b501a6))) (q (q (w 0x75e285852683a7 0x1bd2117c6950fc1 0x14c09742bf81d6 0xd562398b5e8683) (w 0x6620edc1db0031 0x7cc4c689ad150e 0x12060ae8da488e7 0x1bec36a813b0e79)) (q (w 0x25845c1413b8512 0x1216528879c8513 0x1d5c09f813d045d 0x144c2718e5a845f) (w 0x14064998e55099f 0x4c447d812d0771 0x16b43c586510a02 0x113c31a83e30982))))) (q (q (q (q (w 0x15fc24781b50012 0x150424885090e96 0x14cc5b4838f1886 0x14265af89068a03) (w 0xe3c2ac85e3091d 0x14cc40e452196d2 0x150605184650e52 0x15fa2accc331679)) (q (w 0x16462808013071e 0x29ca2d4cb811381 0x20ec31a84e3164e 0x39dc1c7864b0abe) (w 0x16a440283b310de 0x2644415800d0026 0x16b62c88865071e 0x3ad4385852d02e1))) (q (q (w 0x39dc28984b71ce2 0x39da0b8c49109c6 0x16e641d852d895e 0x16e4415817110dd) (w 0x5c62d68b691322 0x191a2d6ca5110dd 0x11822dcc86f1bee 0x16e407c856f07ae)) (q (w 0x259c0df8df70ed2 0xd1c538872d10de 0xd1c53885b9040a 0x4e46ce87da81f3) (w 0x6fe39687510836 0x6fc09f84f71075 0x7345eb43d78ea2 0x319407c441b9076)))) (q (q (q (w 0x16e6258848a88c3 0x5ec040806f00fd 0x2be43e1406f8856 0x5ee30a87a680ff) (w 0x1a2a1b4c07d06d1 0x1f448f45bf80fa 0x1a2e03e868c8b97 0x195a333c07d0ccd)) (q (w 0x1f414c465780fa 0x37603e80dc8533 0x79a346c07d1499 0x1f450b41e780fa) (w 0x129603e84a48d2b 0x80a201c07d0805 0x1f41e7420380fa 0x162603e8588879f))) (q (q (w 0x165a35cc07d1c1d 0x1f4001459780fa 0x1f607e89ba8007 0x194c41d8a5710dd) (w 0x3bc45681bf0922 0x296207ec11f0e5a 0x3f407481bf82e2 0x3ac0df40fd90be)) (q (w 0x3f642f80fd0ea2 0x144a36bc85f037d 0x104385883b07ae 0x124405280ab09ba) (w 0x113c456854309ae 0x135a07ec0fd0dae 0x22b4248844f0ed6 0x2bc16343d7828a))))))) (q (q (q (q (q (q (w 0x32a443746d78506 0x1f6c1eb80e90e5a 0x22b4248883b01fa 0xf5c15f875087af) (w 0x2bc29642bf93f2 0x14d21ebc2bf115a 0x123c0ee838f0a8a 0x113c15f83d7126e)) (q (w 0x7740b8876283bb 0x11f452c42bf895e 0x5c624681dd02e2 0x25bc3a842bf857e) (w 0x1f6c0928e71028a 0x12442d641259076 0x20ec0ee882b02e2 0x3f607e82bf024a))) (q (q (w 0x6fa0b8c77700b5 0x3f607e80af03ba 0xb20dfcab310dd 0xabc1c8402d8ca2) (w 0x36608f80d883bb 0x32b2015c2af0055 0x64c10a42bf87ce 0xe4609f8784842b)) (q (w 0x16a1ebc1b510e1 0x193c1dc43e78a32 0x1e9c78587928a5b 0x394440d87988b5b) (w 0x1c765af886e8deb 0x218a39fc44f09ad 0x7c47d47718c16 0x12ec37789a50eeb)))) (q (q (q (w 0x12c44208d2f0286 0x27e449b89d7084e 0x1c443ab8131089e 0x1c9c70e4777845e) (w 0x1e413382631242 0x1bbc3f0801f0076 0x21046978143028a 0x1bba3c2c7570262)) (q (w 0x1f8429381410a16 0x29cc1c58653057e 0xdd43c284b10f1a 0xcd43ab813106de) (w 0x1e163bb822f0e22 0x273c2c8860510c5 0x1bbc3f0805702ea 0x34bc43a8143028a))) (q (q (w 0x109c25884b71082 0x1e140228895000a 0x1d5c11787110eee 0x18f40eb86ee8287) (w 0x194c3f0849b0282 0x4c411787110962 0x5d61b8836b0eae 0x19340a1860310e9)) (q (w 0x5d442081450fc2 0xe141ba41438eae 0x2c06541758122 0x34bc246817582ea) (w 0x194c0a184270262 0x21040ba878c83af 0x75c3f0849b028a 0x1c4421387570262))))) (q (q (q (q (w 0xe020a1c143045e 0x32ac24787570886 0x5d61ab838f0366 0x75e29a85e31699) (w 0x21d44c486391129 0xb1432c88630c0a 0x8be63581af03ae 0x123c2278aa502e9)) (q (w 0x202c1178357071e 0x4c4c441758efe 0x6620bac175001a 0xb1400882f11962) (w 0x6bc43a8bf304fe 0xd5c30280af18d6 0x5d60ba859110c6 0x8be2e3854f044d))) (q (q (w 0x1ca21c0c0af1209 0x18144318381036a 0xd4c53c864910ea 0x1f2442f87e10592) (w 0x15021c0c7c9102a 0x14d44ef80e91322 0x226449081f1041a 0x205417982e505de)) (q (w 0x4f400e871100fa 0x217c3f08283023e 0x15061c0805a8937 0xa0c2a081ed0a99) (w 0x153e3e488930a6a 0x18e61418c6b1209 0x248448281cb0dad 0x153c31c83950546)))) (q (q (q (w 0x84c18742a38f92 0x7cc189894107be 0x1f24141838100b6 0x14402d42a38546) (w 0xf7e18185408703 0x24840f6898b0625 0xb2415182e705e2 0x1f841418303102a)) (q (w 0x111a151c3df10be 0xa8c24d87570152 0x1c4465d884087bf 0x5240a882e30152) (w 0x1d5c1ef80e50e66 0x217c3f082a30936 0x54663b805a8293 0xa8e2b885bf0d55))) (q (q (w 0x1f7a1efcadf00b5 0x1545a1449b8c0e 0x160c1b583c28a83 0x27dc233864b0d36) (w 0x8c429b855f0c9e 0x6bc5d881f305c6 0x153e031800d0022 0x27d21ebc3d707c5)) (q (w 0x83a31cc00d0a9e 0x112c049852311aa 0x1e3424680bb12d2 0x3b6471f8175091e) (w 0x192c139827f1196 0x3cc1eb8639058e 0x440d7885f0a9e 0xf5e031805f001a)))))) (q (q (q (q (q (w 0x15fc291c64b1195 0x440d789f90a9f 0x340d7887107ae 0x1bc40d681988c73) (w 0x3fe0d780ff1a76 0x48c26181a90a6d 0xb8c02f8ca70cf2 0x217c00683d701fe)) (q (w 0x351431c81f300aa 0xb140e88198801b 0x6bc6588cc5046e 0x6bc00688b7058a) (w 0x340578502801b 0x3405780150a9e 0x2bc266400d835e 0x6a634a8a5081ff))) (q (q (w 0x70427084df11f9 0xa5c1a985130402 0x2d428b834f0732 0x128c3a8813f016e) (w 0x2b6a05bc85f0fb6 0x51439d41ad8262 0x103c26a41c18f5e 0x160a14bc0510403)) (q (w 0xe661b780a5132e 0x114a12fc25f0a55 0xe6c0de43d78c6a 0xd441a98b5f0522) (w 0x114e2978c10837b 0xf542e5868f06f9 0x103c250849d07ee 0x2c440f385c48a57)))) (q (q (q (w 0x6242b885c683cf 0x1a3c354837d03ce 0x138c27085970cce 0x62620784a1093a) (w 0x191a044c08b0111 0x2bcc0c58351040a 0x29941f8408b8ade 0x38c3d741e78476)) (q (w 0x66c11342058fa2 0x29400f806886fb 0x14be0ad804c87e3 0x4fe326885f027e) (w 0x17a22a7c5ef0c85 0x13214dc2a70536 0x4fc326885f160e 0xa9e35b805a827f))) (q (q (w 0x1c0a2e5c11f0741 0x1a142c845ef877a 0x190e30187c68c73 0x191e37481470e59) (w 0x4fc333c6530eb5 0xd7c7618dc6827f 0x20fc48685108d1f 0x10241ec84ff0c12)) (q (w 0x124425b84b5084e 0x34449e810d0132 0xbe405280c90206 0x194c13381350052) (w 0x4c442f804d027e 0xbd401c89208053 0x248204cc35f0232 0x262064c33d067e))))) (q (q (q (q (w 0x4fc01480c901e6 0xe40b640998262 0xd7c17a8e870207 0xcfc081410d9d2a) (w 0x138c34782f51b9a 0x4fc3298099021a 0x26626e80290262 0xe408e80c31129)) (q (w 0x4361af87270207 0x4340668727027d 0x4fc098835f09ba 0x19343018d5a821b) (w 0xcf419f8d6d1036 0xa442f8099021a 0x19345e68d5a8133 0xcfc0648d6d1036))) (q (q (w 0xa442f831b067a 0xa40cc410d8132 0x4c4086835f05ea 0x12ec0814135827e) (w 0x5b600f836f0d32 0x4341af813f026a 0x11a46f0410d8262 0x317a09acb6d0916)) (q (w 0x4d421380c70972 0x1a7c04140c796da 0x35b209ac10f057e 0x4d444c80f31c12) (w 0x30c05f848b08aa 0x23b417d80c70122 0x29442f835f05ea 0xa4098813f0ca6)))) (q (q (q (w 0x9dc4a840bf821a 0x294c0648c7301c6 0xcf419f8d211d2a 0x26408680bf0636) (w 0x266014885f009a 0x2fe00f86850d31 0x1ac434c80bb0205 0x297c05f80a5003e)) (q (w 0xbd40cc816d066e 0x4fc04c8a5f066e 0x297204cc0290262 0xbd404780bf814a) (w 0x98c01481310332 0x122a014c13f0132 0x13204ccf2b1de6 0x83a063c85f0742))) (q (q (w 0x31c01486670272 0x136c10387808053 0x12d40528cae818f 0x1934304862c8193) (w 0xa4081c85f009a 0x182402640298ca6 0x217c2e5804c821b 0x5f422a40298052)) (q (w 0x4fe25b8894826b 0x1b720b6c8d71db1 0x91436f8df30d7e 0x319c0168f5702da) (w 0x330c109820d0baa 0xf42d98c43023a 0xb140cc85e30186 0x4c452d80f5058e)))))))) (q (q (q (q (q (q (q (w 0x10cc0078005008a 0x1a146688443029a 0x443c6813f0caa 0x1acc4b7852f0052) (w 0x33447a8814d04d6 0xa43c68b930866 0x31dc02d80ab023e 0x18400880530262)) (q (w 0x2794247403d827e 0x56441b40c3891a 0x1e209fc7d70dca 0x4b203cc08107ca) (w 0xf60558131007a 0x30c1bc8d810fb9 0x2061c780ab0262 0x193c1ed81370c8d))) (q (q (w 0x4a417480e5077a 0xa40988acb025a 0x1f6209bc03d0156 0x21f402287af11ae) (w 0x1b4c46b86e682b3 0x16c43e815902a6 0x11402f83bd0c9e 0x4c4565812d05d2)) (q (w 0x4dc01e80ab0052 0x2040558501026f 0x2e4c25789628103 0xf402982e90022) (w 0x1c6a029c0810052 0x51e78686d5028e 0x2ac09880530259 0x197c0a98e8a80a7)))) (q (q (q (w 0x204096864b026e 0xba40558053077a 0x4c4014803d0222 0x129c29a8724826f) (w 0x24dc2278545095e 0x14c08882e9026e 0xa4055803d0102 0x4ec0bb8530807b)) (q (w 0x22b425884390a8a 0x33fc39f89cd13f2 0x113c01e8029003a 0xee43ba842680a7) (w 0x4c44d2805310d6 0x27e4456803d0052 0x12ec25a886a80a7 0x7445680530c62))) (q (q (w 0x12ea029c03d0052 0xa44358a7706de 0x2943c64081807a 0x13dc30e8133070a) (w 0x20601e80290102 0x16c049817712a5 0x1ec04180550fe2 0x10e401d84a70c9e)) (q (w 0x149c25881330276 0xf401481310102 0xec02c82d68223 0x1c438837880b3) (w 0x8540cc805901d2 0x44401080091442 0x10e4099813b0076 0x4c429384b1094e))))) (q (q (q (q (w 0x204029803d0052 0x12dc30181868103 0xf4040886b00a6 0x84c0cc40538052) (w 0x446041811903a2 0xdd40cc838512ed 0x1ea01cc03b0072 0x24401c8137912a)) (q (w 0x14c1f880cb01a2 0x29dc1dc80a5003e 0xa4098808110d6 0x4c455d4053807a) (w 0x149c1b7863c8103 0xa409880810772 0x8c09b4081807a 0x21ac09d85270c7a))) (q (q (w 0xf401481310102 0x225c25685de8103 0x18f41c28023075e 0x21ac09d852709fa) (w 0x14c01e80290262 0x18f408780c88047 0x24401c40c98a4e 0x7c1f880d10196)) (q (w 0x8c05280c90772 0xf401481310102 0x29400f80988047 0x4c401181330246) (w 0x20da011c03d0052 0x1b408e40399236 0x66404780f5017e 0x12dc05280b904d2)))) (q (q (q (w 0xec098801f0106 0x12c41dc8a77084e 0x1b6014803d0046 0xb8c07981111a89) (w 0x1ec02a80830fe2 0xee453b803b0262 0x23e0e087b88103 0x9ac03680810219)) (q (w 0x61c0298cd10d0a 0x7c03d8057096e 0x29dc213803b0262 0x8c25880290772) (w 0x24c16b406d807a 0x15402d87f102ee 0x18c4253807b0106 0x10e4327813b0076))) (q (q (w 0x4cc098886b0046 0x1ee01e802900da 0x22dc1e485b507d9 0x9b40cc805901e6) (w 0x240028a21042a 0x193c5e8807b0042 0x129c21c86310076 0x1b443581330276)) (q (w 0xa409880530046 0x1e341dc4009807a 0x2c01e80290276 0x276c2854021800e) (w 0x1c010801f10d6 0x2401e80290016 0x2e5b48962800f 0x112c00580af07d1)))))) (q (q (q (q (q (w 0x192c28584a714e6 0x2401e80290276 0x8e40e886928017 0xbf402d4021846e) (w 0x22541bb80170042 0x1a406884090f1a 0x24428584290db2 0x4c425880a50196)) (q (w 0xf40058009000e 0x29425880990052 0x2e00381310016 0x26f40928e590a3d) (w 0x3d6c32a814305e6 0x16c6f286930b62 0x1e4010823b03a2 0x12341ba88fb002e))) (q (q (w 0x1a7c466836f112a 0x34406580910cd6 0x102409883f116d2 0xee453b80070012) (w 0xf4005886b014a 0x12dc32a40078052 0x1c1dc84ab0cd6 0xa401e800b10d6)) (q (w 0x275c1ba40078012 0x2e02e805a8013 0xda011c4790fbd 0x29c014c2f3043e) (w 0x2f4c1c68b0a806f 0x217c3268f12807b 0x166307870c80a7 0x16a034c25700b5)))) (q (q (q (w 0x7b402d406d84a6 0x1ee4d6805a80f3 0x20c2040c5f300b5 0xc7c1a8409191de) (w 0x79c23185be8133 0xd4c05a851307aa 0xb4c02d40b5946a 0x28d432e83ce817f)) (q (w 0xc8c1a8823d0482 0x32e21f83008193 0x16ea068c47300b5 0x16a079c25d0676) (w 0xc8c348406780ce 0x322087c82b021b 0x2d7c3e187691096 0x47c71080348223))) (q (q (w 0x48e086883a823b 0x2082092caf50e2d 0x263c73d4133911e 0x60c0c08228826f) (w 0x50e54486d08277 0x20bc39884e51629 0xcc30389190f8e 0x5b60108c1082b3)) (q (w 0x1c5a0bbc9ef10e9 0x20220bec79704ca 0x29520e0cb831192 0xe2024c4110092) (w 0x12436840398c22 0x74630a87970c2a 0x16220f6caa700b5 0x1f1c398820789ca))))) (q (q (q (q (w 0x214c3b6882f107e 0x47c53b86030d86 0x114c0b6420d81b2 0x2d842ca416d8362) (w 0x87e11081d5042b 0x24c43d68a8b0f55 0x2584142821f1266 0x834015811f14ee)) (q (w 0x1cac1038838843f 0x1ea406f8185108e 0x47c53b813b01b2 0x37e02d854b0b22) (w 0x13bc2df81e706a1 0xc8411182c9051a 0xadc2c48a2709d6 0x1f44417879b0e46))) (q (q (w 0x37c41188210f6e 0x87c02d80510276 0x29dc1f781590056 0x36610680d9023e) (w 0x20fc3e381fb10e9 0x180c361882f01bf 0x140435d888882b3 0x1de42d541e78a66)) (q (w 0x248c2ca81e70f82 0xac09980e3054a 0x138c0f38f2e840f 0x248c73487c90b2a) (w 0x14cc217420d8f72 0x24cc27185bc843f 0x24c43d58e5b0646 0x8de25988668447)))) (q (q (q (w 0xcc16488ef02e9 0x165410f82370c0e 0x81c106822303aa 0x81e01581590442) (w 0x3a8c3698955084d 0x14043e083b30ef2 0x2c8c05d831b014e 0x1f1c49184e30b7a)) (q (w 0x81407182a51856 0x8161f780d50266 0x1f2428080a71645 0x1ee43e389231cd2) (w 0x5de0bb87de841b 0x3a4438882df0169 0x2d651389ef10ae 0x2d437d8a850fc1))) (q (q (w 0x14040f38097014e 0x2d60bb86070066 0x23bc05382df0bdd 0x246441f88410a02) (w 0x83411180b50fa6 0x1ee451287c0816b 0x219c7218b8482ef 0x5dc75788390fb2)) (q (w 0x81409d80b511be 0xac103805b00a2 0x3641f7854b023e 0x181c0c340b582b2) (w 0x47c05a80070066 0x1edc1918214816b 0x34b438040d99062 0x3847204177814e))))))) (q (q (q (q (q (q (w 0x894120823d144e 0x5dc280882903ca 0x13b406c805b00a2 0x20c419185bd09d2) (w 0x20bc3db8eab1caa 0x2d44108c750fa2 0x2d6327811f02b2 0x23bc53d82c90869)) (q (w 0x20bc315870081b3 0x180c06f86c281c3 0x145c41f40df8c9e 0xa3c52841598922) (w 0x288a0bbc64f0f72 0x2d542de41e7815e 0x193c3fd42059016 0x202c1918809040a))) (q (q (w 0x81e05a87b30f9a 0x1ee2106c53314dd 0x8562488a510c9e 0x87e10387c90f02) (w 0x87c0bbc1770f91 0xec41048ac2843f 0x2f9447f836b06e2 0x307433142098712)) (q (w 0x824204842d0a2e 0x88e3c08491023e 0x1f8436a8e6f0fa5 0x193c1048223085a) (w 0x1e042488ecb00b6 0x87c06f8207041a 0x75406c89048447 0x181c43342378442)))) (q (q (q (w 0x7942b4890484a7 0x8dc02d82530936 0x83410f82230066 0x1f2206fc0df040e) (w 0xe2457e4215842a 0x145c4778840843f 0x102420f84270cfa 0x193c3c08491043e)) (q (w 0x87c2718a668447 0x88c32787e10fa6 0x37c1038781042a 0x88e710883e843f) (w 0x88c31189130909 0x382c3e94223921e 0x193c11187e10fbe 0x87c0bb80df0066))) (q (q (w 0xec4596867e82ef 0x87e1c488ff080a 0xc144778ab30fa5 0x10b420f84270cfa) (w 0x1e0402d821f0812 0x81c3c082150c9e 0x37c46880df02ee 0x5de5b08c0281bf)) (q (w 0x3841918673069d 0x1f4441887b70646 0x2443db40e181be 0x20bc070879b05a2) (w 0x2332048c0df0fa2 0x14b206fc11f0c9e 0x2d406f811f0ada 0x2bc43840918122))))) (q (q (q (q (w 0x20fa05ac6a10362 0x6c443840df8c06 0x81e086887481c3 0x190c301821590da) (w 0x16a111c3e90122 0x1414376400d801a 0xca11bc491107e 0x327438542538f02)) (q (w 0x1c35042578ea6 0x31a111c22304bb 0x88c3614263808a 0x304422980ca8447) (w 0x14044328eaf00b6 0x1c2c16f80b7012e 0x1f0c111854b023e 0x3acc73b883b1056))) (q (q (w 0x25e048886d0c12 0x304448881d703b1 0x3abc02d81b1016f 0x25c053850110ca) (w 0x152c73b8eb30c12 0x21b441587c3100a 0x21ba04bc2230122 0x1824757805b01b2)) (q (w 0x2194436854b1cee 0x1f0c415809707c6 0x25e1118091100a 0x24440ec85e306a9) (w 0x32e0d887c71822 0x16c06580a71331 0x1ee4491840f1546 0x171a065c7b30f8e)))) (q (q (q (w 0x185a0dec40f037a 0xc740de8bcb0806 0x145c2708691063e 0x103c157854b0a2a) (w 0x5b60b6805a84cb 0x1db44048265107d 0x1cdc5af426790a6 0x9ae303803304d3)) (q (w 0x20e44ca84431699 0x17ba136c2950a66 0x20e416f8501014e 0x9b402d8eaf1182) (w 0xcc157854b04d6 0x9ae06582670c0e 0x14cc05781d71221 0x137c2df426d852a))) (q (q (w 0x187c16e85130316 0x2a8c4608415082e 0xc7c18e826d00b6 0x1fec3af87fd0d22) (w 0x99c303803304d6 0x2ca458840cb8196 0x12442c88867132a 0x39a446889330a2e)) (q (w 0x62e4838933081e 0x189c1a7889d0d15 0x137c270861f093e 0x1e7c3ac85150a2e) (w 0x39a4207818b0c12 0x32e0658933120e 0x2d7a0c5c5330529 0x29c05b42679982)))))) (q (q (q (q (q (w 0x16c0c581b104ce 0x3aac72a8aad1546 0x32c3fc882f1042 0x2de04b82230122) (w 0x32e1d983d10b0d 0x25c3e483e30f82 0x99e11180b70122 0xddc48a80a70f19)) (q (w 0x16c123809b06a6 0x1f041d9809704ce 0x99e11180b707c6 0x10fc2f185b90601) (w 0x3044229891103b2 0x99c49141d98362 0x3640ba890484cf 0x892135c2670446))) (q (q (w 0x91c02886c51dca 0xf8c04b826b00b6 0x99e1338223016e 0x9ae34883231015) (w 0x25c133826d8f66 0xf8c05781d884cf 0x1edc4148eab07be 0x24404b82670ff2)) (q (w 0x25e11180b707c6 0x7663d582b11cb5 0x139c72d426781c6 0x182400d87171b86) (w 0x39544838e6904ce 0x2dc1f180971e26 0x22f410440978446 0xe242488a2d0a66)))) (q (q (q (w 0x1f0c759883b0f02 0x10646008404816f 0x3b2c02d8aa30812 0x1e041c48a2d0a66) (w 0x99e3e387b91246 0xc440ef859d0dd5 0x230418f831d03d6 0x91c157854b0d22)) (q (w 0x214c3b6818b00b6 0x88c04b80b704ce 0x73c01942778122 0x24429982770c0e) (w 0x230213bc0970446 0x16c711824703d6 0x1a4418f831d1d96 0x1db442982af0a96))) (q (q (w 0x88c04b80b704ce 0x16a20f5c2770122 0x2a8c41c8185008a 0x3b2c104805b0812) (w 0x7ac30380330712 0x152c05b826704ee 0x25c15782230122 0x1140c2805a816f)) (q (w 0x3acc43283631d96 0xf8c157854b0f86 0x16c48a88c083d7 0x248c3c08ecb0962) (w 0x9bc1de420987c6 0x1e0476584b100b6 0x82410386070066 0x24405b83e303d6))))) (q (q (q (q (w 0x1b7205bc0970446 0x102420c840500ae 0x23fa0f5c05b1546 0x20842538429183e) (w 0x3b2c02d81e503d6 0x28b429485331052 0x20ac75587810712 0x24405b87b7105e)) (q (w 0xf205bc0970446 0x182431241eb80ba 0x24cc2488e77046e 0x10245518158840f) (w 0x81c0f5805b043e 0x23443c08e771266 0x23bc72d41599caa 0x14cc0ac84bf0cfa))) (q (q (w 0x39a43c38781145a 0x25c111809111a2 0x29c5b34097816e 0xf8c28087d316be) (w 0x3abc30387d90066 0x1f442a582af03aa 0x88c3e689310f5e 0x24404b87db0fbe)) (q (w 0x101445e87d2816f 0x1f640c2804506c6 0xe240e784910a66 0x754157854b0f02) (w 0x1ebc3e882230ce2 0x2dc04880970fbe 0x248a04bc0971262 0x246205bc097000e)))) (q (q (q (w 0x5140acc00707c6 0x162c065805a830b 0x219c1d988750b3e 0xcc73586071d66) (w 0x6c44c440cb800e 0x2dc0c280ca839f 0x3aac04b82230122 0x234205bc097000e)) (q (w 0x2dc46840cb800e 0x56205bc097000e 0x56604b81450446 0x24620c2c05d039d) (w 0x25c0a2c145000e 0x1147af805a840f 0x8c433806f030a 0x4c430382b51246))) (q (q (w 0x5640a080070066 0x88c00e820704ae 0x24404b80b7027a 0x25c00388d1023e) (w 0x25c00380330936 0x2ebc248868080df 0x1a844ba8edb107e 0x19b443a40918c06)) (q (w 0x145204bc2611806 0xf3a05bc40b09da 0xb5432e81598d2a 0x74c3984185816e) (w 0x180c35080d501ae 0x81e0c2894c83a7 0xc1c120823d04ea 0x21d419186c511de))))))))) (q (q (q (q (q (q (q (q (w 0x214c4ba82af03a6 0x180c04b805b0eda 0x1bc30187c7107e 0x8ec0bb40918122) (w 0x25e43a832306a2 0x151a048c09107d1 0xc7c0de417786c2 0x1a44436876d0a96)) (q (w 0x2d402d41d390da 0x180c43681d3048e 0x25d41f486430122 0x15ac470409181be) (w 0x103c08f8e5f048e 0x1c845ae8374816b 0xc2c06fc533168e 0x24403781d38bae))) (q (q (w 0x24403785d711a2 0x2640de40918caa 0x1e0408a88fe8133 0x20fc35081158782) (w 0x6f6301809100de 0x6f429985f11d89 0x1b0c048c06f0122 0x6f42eb8670837b)) (q (w 0x82604887df00de 0x16440cbc1970065 0x24410487d3029e 0x45407d41bd837a) (w 0x24403781bd0fa6 0x1e4c08a839e8413 0x6f404887d30412 0x193c10a409180de)))) (q (q (q (w 0x45630180910f8e 0xfa2048c64f0121 0x6346a64115822a 0x6d42bf8d4308ae) (w 0x62c2998bbf077e 0x45403780910317 0x14cc40d88d08123 0x24603781150122)) (q (w 0x164433841158d86 0x24608a80910fbe 0x9740484115828a 0x193c0c580ca828b) (w 0x5140378091022a 0x1f7c0038670822b 0xca048c091022a 0x196c02d41158936))) (q (q (w 0x23240e0886c828b 0x14e459a86a0831b 0x7061f481bd8122 0x21b4104c2470131) (w 0x1db440487c7107e 0x14fc51e421580b6 0x14e4537421f8a7a 0x17fc20884d48447)) (q (w 0xda211bc8090dda 0x1a24346864505b2 0x1354206840b0cd2 0x8dc4ce805b00a2) (w 0xcc22788750646 0x20fc3e388530a96 0x65212bc809055e 0x35e3e380d70642))))) (q (q (q (q (w 0xfb204bc0970f8d 0x12ec4c983750076 0x16741d885d50aea 0x29545fb858d0812) (w 0x89415a87310476 0x388c028877b01ae 0x20fc3e3809700b6 0x95c23d880910ce)) (q (w 0x70408f81870a52 0x22a0cac06f0122 0x124c28684030b7e 0xbb400f80b88117) (w 0x1c3c32e816f0516 0x103404580c9079e 0x90452a80b70812 0x35c1128731047a))) (q (q (w 0x388c3bd8051056a 0x214c43a809700b6 0x11ec40487c70eda 0x70412b81951496) (w 0x20fc08f818700de 0x113c5a640978122 0x35e02a81ce8193 0x3240198049056a)) (q (w 0x152c4048097042a 0x47c0c381c100de 0x79a024c091107e 0x15b415a4097889e) (w 0x25c3e38875163e 0x2440378ecb00b6 0x4240228c44832b 0x21b4765805b1c46)))) (q (q (q (w 0x61c0e08049032a 0x1eaa024c091023e 0x29ca084c0490056 0x284c1b5838f0ee6) (w 0x234435a844f1326 0x4244368809107e 0x47c0c381c100de 0xeaa084c0490122)) (q (w 0x1e04248851713f2 0x12408488d1032b 0x70408f8187107e 0x324037404980de) (w 0x267402d41098382 0x4260848670830f 0x32433841cf8092 0x28fc26e858883cf))) (q (q (w 0x1da4425872d18ca 0x47c02884d5081e 0x95e3048172842b 0x1bc12b81cf11a1) (w 0x1260e780490382 0x73e0c088e90ed1 0x1f7a12bc25711a1 0x12449880490212)) (q (w 0x388c0288c448093 0x193c436813700b6 0x42629c860312ea 0x12209bc6411015) (w 0x42636180910212 0x179a12ec64f0091 0x10627984f50082 0x248c759810d1209)))))) (q (q (q (q (q (w 0x42412e80c904c3 0x79c3ef426780de 0x426037810904ce 0xad443380d707bd) (w 0x181c73589231d66 0x193c00380330282 0x126c04881090092 0x24608480070066)) (q (w 0x6f412e809704c1 0x25c07d806f0122 0x35e03781bd0122 0x25c15a842b17a5) (w 0x25c06b80fb0282 0x1240378091037a 0x1cfc06a81d88123 0x234473482570082))) (q (q (w 0x1bc0e080910092 0xdfa024c0911262 0x15f44d2405d80ba 0x35e0b988d080df) (w 0x1063c0804100dd 0x12604880cb0091 0xca402d406f92c6 0x3ee765805a8123)) (q (w 0x2602084c0491db1 0xec404d414181c6 0x6f605785428137 0x31ac162827f0041) (w 0x16c0e0c0af035e 0x79e0b4851883b3 0x16a12ec27f1665 0x12431042618efe)))) (q (q (q (w 0x9be4fc81c084cf 0x12ec1bb8e2f1349 0x2bc07689d7091e 0x3b6227811f037a) (w 0x9d64368201107d 0x2d7c13bc4911159 0x92c12680008517 0x29ec3628519051a)) (q (w 0x38c19188ef0612 0x20fa125c86d0003 0x20bc19185e10c9e 0x1bc2c2824b0f8e) (w 0x20bc46982af10a6 0x92e02482670f8e 0xa3e19183671c59 0x2f9a152c05500b5))) (q (q (w 0xade76c864f051e 0x1d8c30288430001 0x181441382af0b0a 0x99c1258ed9056e) (w 0x124469804900de 0xade1a5805a8497 0x23ba11ac3230469 0x1d8c2cf83231c2a)) (q (w 0x1814413828f0c9e 0x4240a08293046a 0x1bc12582670092 0x12446980491196) (w 0x50606a81bc8213 0x3adc07681c10701 0x232c22789f90356 0x234c084806f0092))))) (q (q (q (q (w 0x2c5c528406f8092 0x3fa076c4e30996 0x27bc3cd410980c6 0x1240378f388357) (w 0x12400388ca80df 0x1be324804980de 0x16920dec1bf1055 0x261418341bf8c1e)) (q (w 0x111413c8088846b 0x1a2c00186571796 0x14540c484e10b2e 0x1284295849d009e) (w 0x13e0f781988007 0x103c43781fb0f85 0x62613688048113 0x2102044caad0112))) (q (q (w 0x7be3dc81238246 0x13a0fdc24d06a5 0x1f04601823105ce 0x15ec2e389f10476) (w 0x1f22027c1b10ac6 0x99e3db824b9566 0x124400180370e21 0x36442b876f0a2e)) (q (w 0x38c23d854b0c32 0x1b143b780988007 0x1864001805b048e 0x43441840038a96) (w 0x140c13381bd0006 0xe0f780890312 0x6fc1928ab306e5 0x1bc024800306b2)))) (q (q (q (w 0xde60387b28007 0x21ba044cddf0df9 0x103c135410d93de 0x6265568037021a) (w 0x99206cc0d915d9 0x36440588570ede 0x12430c824b021a 0x1edc087883081b3)) (q (w 0xc0f7818901b2 0xac443740d980de 0xac2086c0e3081e 0xdc086880b01c6) (w 0x7ea071c5a5155a 0x5d402d410d859a 0x2acc71d8ab3111a 0xf1c559886f1016))) (q (q (w 0x332c252410f81c6 0x13a444f83231bbe 0x20a42cf851509da 0x208c02486190b22) (w 0x1e6c23d87b71056 0x38c087883118d2 0xe06c806f0006 0x4cc42082b10f39)) (q (w 0xe06c80030f72 0x3b4206cc60b0f7d 0x25ac3b884e31706 0x209a071c06f0006) (w 0x38e00180e30c16 0x1ecc3e1880d0f91 0x5d64f78174821f 0x103c123822f0131))))))) (q (q (q (q (q (q (w 0x1444f7813b10de 0x4dc40241898c32 0x5d60ba805b0312 0x5d40198e211d4d) (w 0x1bc0018049021e 0x2bc455410f81c6 0x7040088bf282eb 0x8ba0c4c0af035e)) (q (w 0x6fe02881bd848e 0x6fc02d81891d49 0x209c55687f91056 0x1bc071810f0092) (w 0x442040e38006 0x1614037883b0c16 0xc41b87b9055e 0x43e07188211066))) (q (q (w 0xd4453d824d010d 0x23bc184867f03c6 0x20cc4208323055e 0x1bc41d8dc11042) (w 0x4cc087883913a6 0x21e00180e30f72 0x38e04380031ca1 0x2dd417589ef06ad)) (q (w 0xd6c043800301c6 0x365a001c003010e 0x1cdc44f4087836a 0x23ca071c06f006e) (w 0x293c02d404f809e 0x38e0718502821f 0x253c02d82b918e5 0x1ecc2998ab7016a)))) (q (q (q (w 0x18dc00a8942816b 0x8042f18da11222 0x1144c4404f809e 0x1f243d981b1009e) (w 0x1f0c0248037016a 0x1f043e4810f00de 0x1f0c01b80e3016a 0x13e001804900de)) (q (w 0x319405ac5890e59 0x137425d846081c7 0x319474d80f8821f 0x2ebc31d823481f3) (w 0x3e40bb80af01aa 0x15e42c2811f021e 0x154c2a589390646 0x43e57f84d881f3))) (q (q (w 0x24207cc0f91669 0x158c07c840f12fe 0x11426a40f98092 0x13c07c80868267) (w 0x38a07cc00300de 0x1da408f84dd0976 0x3a6c05a40e39096 0x212c3b4811f18ca)) (q (w 0x5de29c8b34816b 0x201207cc50301f2 0x1bc07c818984d6 0x5468940f9809e) (w 0x6fe0da89d90afe 0x25142f18ab10265 0x66434982b904aa 0x18dc6018da104fe))))) (q (q (q (q (w 0x444c441338af6 0x6fc0d881331286 0x1ad407141338c92 0x5bc00f808281c7) (w 0x103404581110e16 0x90401d8a550812 0x1dec11286e90476 0x212c4378e59016a)) (q (w 0xf2c02d80510ed2 0x2d62078a548107 0x38c4c983750106 0xcc099805b00a2) (w 0x3240248649037e 0x20e001804f01f2 0x38e2bc83871285 0xd3a045c08b0a25))) (q (q (w 0x894120823d010a 0x212c4378e590646 0x16c02880b500a2 0x6fc324808301c6) (w 0x32401982af0092 0x20e001804f01f2 0x13c04186490311 0x82402d404f8092)) (q (w 0x182c76887650652 0x1bc06c80490c32 0x25ac027895d009e 0x9dc28b4083809e) (w 0xdc3088033010b 0x2d602486490f7e 0x366001808304dd 0x38e2f68b6f09ad)))) (q (q (q (w 0x37606e84030a2d 0x100c5e5828d060d 0x13b406e8517069e 0xc8c06ecb8306a2) (w 0x103c42187651d4e 0x3640198b4f0c22 0x20c324804f016a 0x17da05ac0490006)) (q (w 0x1efc038844f0402 0x26c4d240d980a2 0x179424784fb06ee 0x117c3248215015e) (w 0x2d3a04dc0d9089e 0x14452a840f0c92 0x2d402d809b0066 0xc041804f0092))) (q (q (w 0xc8c0a081748137 0x200403887b31016 0xc02780830136 0x1ee40378122809f) (w 0x20e02789d3009e 0x26e3dc86490245 0x2104191826f07cd 0x1bc038883b0f72)) (q (w 0x13c041809b106e 0x1bd2027c0030092 0x93c04c40718a6e 0xdd42bc83928107) (w 0x2d635a87968137 0x4c02a899f0611 0x2d426c80d516d2 0x29cc224809b077e)))))) (q (q (q (q (q (w 0x20c36887ad0646 0x1e5c3ac827d0f4e 0x14e430c854b0f22 0x1e9c320805b0cb2) (w 0x1bc00187910f5a 0x140c3078049009e 0x4e027800300e2 0x1c2a01bc0370109)) (q (w 0xc8c45684b71bbe 0x11ba02ac28b10de 0x24dc3ea85510a9e 0x222038c323089e) (w 0xc8c71b8071096e 0x192401b80551016 0xc0b9881b0a66 0xde0248013009e))) (q (q (w 0xc8c3ac879f01b9 0xcc3c887a70f5a 0x1bc30a87970b4a 0xde02780370066) (w 0x2ab202ac1730f31 0x1452041c51714a2 0x39dc0e1840f0cea 0x217c0158609120e)) (q (w 0x1692015c64d0ca6 0x217c3ce83c70ca2 0x8da015c6530056 0x95c468844f04be) (w 0x194c015875b10be 0x234422782748113 0x14412b8e69069a 0x194c42f808900b6)))) (q (q (q (w 0x217c483802b0c1e 0x217c1f440898c9a 0x22406b809b8c9a 0xae326885f0056) (w 0x9f4044c7810a05 0xac42f860f016b 0x124442f84ce81b3 0x194c0e140dd8f02)) (q (w 0x44642f88d081f3 0x44402081950385 0x395206cc0d90056 0x44407c885f01ba) (w 0xae326802b01b2 0x1e02052c0a51445 0x1c1cf40d996c6 0xac07cc04d01bb))) (q (q (w 0x1934469402b90be 0x2942015c85f0056 0x48e20b84150532 0x2692099ccdd10c5) (w 0x50642e83bb07c2 0x2e0c1bd821f0061 0xc624a8493081e 0x19d424b80830e39)) (q (w 0x5d6019818d16aa 0xc614580310065 0x14cc1ce8c430259 0x1934015815a8313) (w 0x706406879a831b 0xac42f818d1689 0x12443c088868057 0x68c02d418d99ea))))) (q (q (q (q (w 0x78e0f9805a8347 0x16a0d7c1af00b5 0x6cc02d406380c6 0x6960d2805a8367) (w 0x16a0f7c8dd00b5 0x8c402d405f80be 0x7ee11c805a83e7 0x16a0d8c1b100b5)) (q (w 0x8b402d421584b2 0x196032805a845b 0x16a118c25b00b5 0x26bc02d423584aa) (w 0x8e61108aae846f 0x16a125c93b00b5 0x2fa402d424d8d9e 0x9565f5805a849f))) (q (q (w 0x16a12ccbb100b5 0x22dc02d425b991a 0x996659805a84bf 0x16a133cd4f00b5) (w 0x349c02d426b95a2 0x9be497805a84db 0x16a13acdb300b5 0x363c02d4277852a)) (q (w 0xa3669d805a84f3 0x1b02147c5bb00b5 0x196402d42938442 0xac6567805a852b) (w 0x16a15cc39300b5 0x250402d42bf9176 0xb46488805a859b 0x16a0fec1fd00b5)))) (q (q (q (w 0x8845a942bb8576 0xb56403805a85a7 0x16a16bc30f00b5 0x1bc402d42d99b42) (w 0xbb62ee805a85bb 0xe52021c04300b5 0x1cbc02d42218442 0xbe6677805a85eb)) (q (w 0x16a115c22b00b5 0xeb402d42fb8986 0xc16217805a85fb 0x16a183cd7300b5) (w 0x325c02d430b8a1e 0xc762a6805a861f 0x16a18fc59500b5 0x174c02d407380e6))) (q (q (w 0x69e0d3805a864b 0x16a079c0f300b5 0x8402d4107820e 0xca62a0805a8043) (w 0x16a070c0e100b5 0x42402d41eb83d6 0x16e02e805a8213 0x2e2202ec0070065)) (q (w 0x126412943378262 0xc45af42538922 0xcee01586548063 0x1d5a19ec2030a29) (w 0x17219fc7510c82 0xe2c219434b8c1a 0xd564778756869b 0x6621accbad12b1)))))))) (q (q (q (q (q (q (w 0x4c39d41cb8396 0xd7e01587af0f72 0x220a047c02b011e 0x291c3d94361896e) (w 0xd9e015896c86c7 0x1ee21b4c59d0621 0xdae01587af006e 0x183c0ee8591073d)) (q (w 0x644243848886df 0xbb6130838b05da 0xc421b9c64b0091 0x552188c59f065a) (w 0x5563ed86d50832 0x1aba1bcc4230da5 0x120c37c800b1e4e 0x1e041c484b70952))) (q (q (w 0x1f0c01587af06d6 0xbac30a80331cd2 0x6843de437f855e 0xe0603281a18712) (w 0x1edc38c80e70e7d 0x2e0c64984dd09e2 0xa1423b8378870b 0x1cec1c087b3070a)) (q (w 0x1ebc30787b906fe 0x1f0c3e4859f0056 0xcc734836f0f82 0x192c15782eb0c2a) (w 0x1e021bcc2af1cd2 0x29443db437f88ea 0x1ef43c081410922 0x7741b586150066)))) (q (q (q (w 0x1f1c3e487b90c1e 0x1ebc3e183791b0a 0xa64289436b8056 0xdc423a87048533) (w 0xd8c1b8c7bd0f02 0x1cec30a82eb0066 0x36142cf87c706d6 0x1f0415787b90f92)) (q (w 0x1f0c01587af06de 0x361469a42eb86f2 0xac3d7837905d6 0x56a175c0dd0f86) (w 0xda1b1c02b0092 0x12dc3c0436b8056 0xe06003890886f3 0x1e040a0849118b9))) (q (q (w 0x2142cd43858f7a 0x7744848385029e 0x183c1b187e10fa6 0xac1c0802b055e) (w 0x1fc3854085855e 0xb3c08286ee8703 0x1ef4388814103d6 0xac3ab803706f2)) (q (w 0x8fc36e438586de 0x102420c8e7d11fe 0x5040f584910a2e 0xac01b87bd0f02) (w 0x774042860f06de 0xbac1b186150066 0x5040f58366847f 0x774307836f0f7a))))) (q (q (q (q (w 0x2541b186150066 0x3c0c4d241eb85d6 0x2e0c26e8a911036 0x8fc6d881eb0e82) (w 0x2141b1860f070a 0xcc175809503ba 0xe020f5c2af0c2a 0x21bc3a8803706f2)) (q (w 0x25430a803303d6 0xd8c175802b03ba 0x2d5c38141eb810a 0xbac0158379047f) (w 0x8fa1b3c84106c6 0xc40d8071096e 0x2540a5874706ce 0x1b6c42083310066))) (q (q (w 0x183c157802b03d6 0x2141b1836f05d6 0x1c44357875680e3 0x202a04ac37906e2) (w 0xbac3b780950132 0x7742a583630c32 0xcc0388085048e 0xbac12386c50c2a)) (q (w 0x1d420a5c071010a 0xde41b8870b00fe 0x1fe437808506c6 0x1cb434e80591055) (w 0x20141b5875108ee 0x26cc30a803300fe 0x52c43788650bd6 0x1c404282eb03ba)))) (q (q (q (w 0xac03880cf06de 0x192c1b1405981ba 0x54478a405980b2 0x19241b140718262) (w 0x8ac13c405980b2 0x1fe05481af056e 0xcea042c0590241 0x52e72880cf804e)) (q (w 0x52c3cc81730355 0x1e443d687390f3a 0x9c02c802b0f26 0xcec01380850676) (w 0x52c02c80b48297 0x204205ac33b004e 0x9cc4b487170976 0xdb42fc844d0bd2))) (q (q (w 0x16401585ac82a3 0x1e6c0a8805a8357 0x2c0d08033023a 0x1e4c3d683230356) (w 0x2d43ce87910056 0x2d1402c833b0296 0x2b5a005c0cf00b2 0x94026405b80be)) (q (w 0x1eb2005c0590016 0x16140b9879b0002 0x182c3cc87a70f3e 0x1e8c3c8802b0f26) (w 0x602c8b4500b2 0x192c05ac0491c7d 0x208ec02b019f 0x2b5a000c00b001a)))))) (q (q (q (q (q (w 0x4c402680cf00ca 0x2c02c802b0002 0x2c01583728003 0x407d8059168a) (w 0x2c32582a68003 0x1bc39c40018002 0x48402c80010056 0x8ec6ff400b80b2)) (q (w 0x1cec39e800b056e 0x4324802b0092 0x92005c00b00fe 0x2c02680010c9e) (w 0x2dcc078400180b2 0x2d2005c0a90682 0x3fc46540258056 0x19601288d300c2))) (q (q (w 0x2a8c2048bd31145 0x44c161406f8ea2 0x1d1c21c841d114a 0x24941c4878100de) (w 0x1be39c87550c06 0x25c3ab8d051555 0x1d5439c8603124a 0x124032873b0e7a)) (q (w 0x1bc68780590056 0x1cf402c80650002 0x2492037c02b0092 0x124037807f800e) (w 0x834032406f8056 0x164090806e812f 0x2d43ee806e816b 0x25e05a809700ca)))) (q (q (q (w 0x33e54085cf18a5 0x2a041c6806103b5 0x2d453780a9103a 0x33c032806f012e) (w 0x1960378065016a 0x1be3c886410f59 0xac3c987a7009a 0x192000c00100b2)) (q (w 0x1f5a000c0010c92 0x9c00040978c16 0xac04b400180ca 0x159c0e3829880cb) (w 0x2d62cf84e30b86 0x1462067c2910621 0x2ac26640fb850a 0x30e438b40ff80c2))) (q (q (w 0x1e443d381138036 0x52e02c802b0f26 0x1e4c39c80130f39 0x4e00080590056) (w 0x196009821700c9 0xc8c30586910e99 0x54602787510eae 0x4c000802b06be)) (q (w 0xdc02a406580ca 0x1e4c39c879d0006 0xe00080590056 0x1f6c26385850061) (w 0x1f5c3e980010f9a 0xac0328003042e 0x1f4c3f0814f0b36 0x281a018c0010056))))) (q (q (q (q (w 0x1b14477823b0592 0x4027873b0eae 0xc401580650006 0xde6db8b828063) (w 0x1bfc3eb8ba1175d 0xac3e9814f0c16 0xcfa032c0010026 0x23c0098065009e)) (q (w 0x23e00080310056 0x1f440d0c44f0401 0x295401987e11566 0x1f343e9814f18de) (w 0x4018802b0fb6 0xcfc39d41db811e 0x23c00181db009e 0xc6000802b0062))) (q (q (w 0xac000820b0f99 0xd7c0a88064811f 0x4e000802b0026 0x2bc0d788850589) (w 0xa7c0158049089e 0x14d43f086110066 0x1f343e981d50fae 0xc4015804f0fb6)) (q (w 0x19600980030002 0x38c05781ed0a69 0x1a92071c323089e 0xa94071885b0362) (w 0x1b2c26e8a910476 0xc8c6078b8306a2 0x1d043a887470eae 0xac032873b0e7a)))) (q (w 0x4c00180010062 0x23c0d0803280cb 0x1f640a78c6f14aa 0x13c3ed87cd0fa6) (w 0xc00080310056 0x1c0650026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695930),(1,8855446063962300612639),(3,1761313),(4,968390482211733654),(5,981886985630376081),(6,129207717257262),(13,123707273224246),(14,864778000343646241),(16,833264898251276334),(17,9150449838560012861473),(18,136354878406814),(19,16711803063),(20,616563963000163936112596926579),(21,1581242),(22,16174948416),(23,90068884532268669761585190),(25,1753174),(26,58034269075629479643529248),(27,58034195234613287274938400),(28,8486511185786644914209),(30,8634116677870652891278),(32,8523409192380924551282),(33,6899793932026177134622),(36,136352328269855),(38,12214255649),(41,15705055338),(42,1035948323033202742),(44,1523767),(45,100616052662318),(46,704545),(47,10671480878),(49,13892706350),(50,8855446063962300727328),(51,8855495628299160141870),(52,132503030833198),(53,9150593972439249518625),(54,106115422855214),(55,56221765735865582545657888),(56,72541415890073113474744353),(57,118210050646062),(59,72543814182993071559933984),(60,102815948431406),(61,842268248410013742),(62,842273747042017394),(63,136350045315102),(64,1121523314097201198),(65,72543592885104137072214048),(66,12483739807),(67,127558852731063),(68,127008090218611),(69,1393932703973687967733059042253917241496322080),(70,9150566931048664883227),(72,968376186747904046),(74,616563962963234386726659481648),(75,126456723038272),(76,19940712101628038112536572841211215904),(77,1581171),(82,1040449725517127833),(89,4612194960922563051549),(90,170161124192880507077515939477711908896800),(91,563003285037490208),(92,72845455256526777952116872),(93,995415378846400626),(94,136353938849935),(95,1117024664487215150),(96,968380033428308121),(97,981902929555538035),(99,1040449725315358862),(100,1040451924875731058),(101,16644489249),(102,53199119357155449502834830),(103,20771621603098540122172050996118028322),(104,1058448727105191982),(105,127008157278374),(107,1117013116325871670),(108,69823399115010378799210528),(110,450593),(111,72846451641947973993316466),(112,8523233532199884972078),(118,64985297390511716848369690),(121,68613440102104832433602606),(122,55315034689386229911437448),(123,8634062633025789968498),(124,1490977),(125,58035302232921288978325536),(126,1080982120619196528),(127,14430101663),(128,67706708911460804438311008),(129,1008912430007451681),(130,508942495779127313),(131,779216205164716078),(132,118211393019950),(133,72542633375163836296192038),(134,508942495712092192),(135,8855495625552529277082),(136,16644751553),(137,557128027972470516405410062368),(138,136353804714048),(139,58034195207588390975832123),(142,126458938212510),(144,12215115830),(145,170161124192880507379636700403379284353056),(146,450657327019011344221692411935),(147,1008911880117485601),(149,532369531115719110605301997600),(153,69517404051422330317176849),(154,65894242415656458538516595),(155,62263849025630569878642720),(157,3154403342),(159,8486511185785705512993),(160,8523382168583600185458),(161,450653700241579530729233498160),(162,1040455772025577518),(163,7084252369418885275673),(164,102816619135090),(165,8855450567563538718752),(166,1008911880117420065),(167,8855365002463449587776),(170,594269252609549336164119871535),(172,1010196854678518968820970029081),(173,16643448862),(175,1058470170803470504),(180,9150620974240502358075),(182,1040432129304018990),(184,977399330868158510),(185,986406528108871734),(186,614090803299848741502663270432),(187,1053969320827609203),(188,8892371075658583056529),(189,131953610063959),(190,594273485252010158452210319392),(194,170157800778005888907665418252958143086617),(195,132506654482478),(196,1058472916763795570),(197,614090803705735660666866819186),(198,9150593980686123450457),(200,14161666199),(202,69823546725036846612226080),(203,74961665921327909453692960),(204,12081004712),(208,542282721176167455619243311118),(209,100616656707630),(210,11342766126),(211,1085494515131858990),(212,1010196854678518975418039795737),(213,1080966177365295136),(214,113810125037601),(215,12282290222),(216,127005875298350),(217,15503515694),(219,71333006696401531641987104),(220,4464621029225755172881),(222,4169428075404805398542),(223,1121525515335164018),(224,539796867865413244000364052512),(225,136354475810912),(227,508960089374588960),(228,127006882013353),(229,101716906573991),(230,8855446079355061403737),(231,1080899647851282467),(232,62266394973567911268188191),(233,74962293205223457559076978),(234,127005874454574),(235,8634098661821265633394),(236,968374534728990766),(241,129205167022126),(243,614087778476069551020871901216),(244,8855495625549374685325),(247,127558852591662),(249,96768433111086),(250,1008911879848075288),(251,128654404575279),(253,93469629595694),(254,1080966727187955758),(257,136128234695661931065241579828655627149338),(258,539804121272684911145398009888),(259,185587051221451217597977235684494528300465124765089824),(260,19940712101628038112536572841144107040),(263,1277980),(264,16174727283),(266,106114751733806),(268,842273747243212914),(270,102816686727334),(271,62129185759311),(272,70729097265501268687601711),(273,1053969320290738291),(278,94019452526638),(279,4169428075403664547854),(280,97318121644078),(281,792727004046802990),(282,97318390079534),(283,93469830922286),(284,103915862712367),(292,360331405596942367),(293,1085494517078237230),(294,8375664079362954739758),(295,1040428282355720238),(296,1013412731167154326),(297,1040445319886348313),(298,11812552750),(299,1117013116325929074),(300,8670987648019868377134),(301,100617260572718),(302,824258247879999602),(303,1058448727910498350),(304,118211392749614),(305,1040449725315358735),(306,833259400894464046),(307,101167351980078),(308,69823399006917390672453664),(309,11812397102),(310,128104447197230),(311,8670956121171933675566),(314,8375664084310824402990),(315,9150666051479267631150),(317,9150296712868308394014),(318,119309226369078),(319,100617462112370),(320,102816485367922),(321,102816619585650),(323,100067639189619),(324,67707889381459041935024160),(325,66196621237325128859770912),(326,1085468126920122414),(327,6936818037214422122542),(329,1053945129088532527),(330,127008761372718),(331,542281209981927381693565763615),(332,20771621605574722358554871140153098272),(333,115461137539186),(334,136904298913935),(335,539799890179962280573300899872),(336,102816619053134),(337,297137347494842347175700660264),(338,9731956782),(339,1117024664487059502),(340,12215115863),(342,75264635128894884081279129),(344,1040450275608231982),(346,136353804320784),(348,127558852730926),(349,6899906540715874902062),(351,101167351906350),(358,1058448728715903022),(360,1040432131183132718),(361,128654740119599),(362,127007485935662),(363,851283145722650670),(364,1040432681274720302),(366,72844680538322124657705006),(368,7932942225992777457819),(369,102816619290738),(372,1008911879848984609),(374,1121516718168596526),(378,132503232192558),(379,1121496924475826326),(380,96768365830190),(381,1080993118353317934),(382,102816619421742),(383,12215115891),(386,132506655146030),(387,113811265994798),(389,129205166858286),(391,118208171556910),(398,69823841746828046554710062),(399,8892371076209278074926),(402,132506654990382),(403,4169401060405050335257),(404,132502292406318),(408,123157516910679),(409,869297544567799922),(410,968391028141899890),(411,120407194837025),(413,136355549806778),(414,136129065524026332489245722064308442210330),(415,72541378640771457227161630),(416,87421510402193),(417,391232578355881277534075486238),(420,1013428127752511641),(421,942113),(422,118211393192089),(426,5829463893707348770846),(427,15436529788),(428,71032915316054894205812850),(429,126458871070816),(430,9187523502030688821363),(432,136904701567129),(434,136901748514988),(436,4807228215830792178379554562605090),(440,1121523315238363295),(442,14228750536),(444,1121523315238363289),(446,91812442529806),(447,8523418197380954710175),(449,16175120566),(456,436896997979709465),(459,1117015867454496920),(460,8855486621101784891545),(463,1753143),(465,1080969475833340048),(466,1049459124130234482),(468,5030631863352923613366808732680307),(474,824246703410585742),(475,2914842299064660647967),(476,1008911880251637793),(482,72544220187038820416839794),(486,1080993118353580239),(487,123315045737123898165157920),(489,117661637238967),(491,131957033476273),(494,129207784546474),(497,1058472921126355058),(500,16644489331),(501,355810761995763743),(505,74961333740315296645193758),(508,53801811172329814988398618),(509,1121524412870746278),(510,1085494518957351078),(511,8892371096552592826482),(521,8265123229802110042144),(525,594278926598952189431907057743),(528,4612122917624323768337),(530,74960484802728311279583264),(531,119311441690777),(536,72845344589573134576918664),(537,118211191816345),(539,136904701304985),(540,123709622509772),(541,74961887327304886346448928),(542,1080987069898670224),(544,1117016967100424306),(547,842273745968218226),(549,118211795902578),(550,120410819158130),(551,120410953375858),(558,126457663111246),(559,136903627808882),(562,8338910223695779127410),(563,8597025012095827361942),(565,15436882102),(566,127008761372879),(568,1058472920455176306),(571,118208171581585),(574,109413957820530),(576,968374535870193809),(579,136903762043084),(589,136352327458880),(594,297135835857889432578000748568),(604,14832836817),(606,508950193568604177),(608,74962256311735308865028210),(618,66196436693305054948753422),(636,75264155662188648540119154),(640,1058472920454709362),(641,1753203),(642,508960090112655377),(643,8855256894083166642233),(644,74961001694382638265729056),(652,508942496047685664),(653,842273747646120104),(654,136901748514997),(656,8855477605104021061746),(657,15436882134),(658,614090802635468642497459511328),(665,129208120270962),(666,15705358563),(667,15436898419),(668,15705333875),(669,136354878718048),(673,986406526230118514),(674,1058469622188793970),(676,8892389116448727556303),(684,1040449724912812182),(695,563000535318700064),(696,13282196222757367775272),(697,118209782366254),(699,132504037032000),(703,1058472919313989746),(704,1117020816129196200),(705,1117024664621220008),(711,1121511768487010418),(712,129208120172658),(721,128658296979562),(722,8855364996965891448886),(723,123709756268701),(731,131957302050988),(734,4612231004564197179424),(736,927827290380312637),(742,62266395009596707683442736),(748,1017933926738837618),(749,963836847220981792),(753,124808731189362),(756,134154512908402),(762,67706929840000690592940057),(765,136905640812658),(766,486447589735653418),(768,136901748514985),(779,15053083658781287170102),(781,70730241089731879131857010),(788,72543445311136153897451552),(791,968389379277144214),(796,1058472920656568463),(799,4169401057656271274009),(800,4612194960923368480800),(816,70730204178244728043077658),(818,9187518983037898793074),(823,981871590654828571),(827,1121523315909517519),(828,8080516178031825715357),(829,968374535870169230),(830,1116998272919207993),(833,123707944517696),(835,1121516718168154226),(838,14942425704640249831496),(840,8523219982912391184416),(842,15052993577442018426905),(843,8855364976076176875535),(844,53199119357155448965939336),(848,16644751475),(849,67706930267882239759450143),(851,9150512881256066572303),(854,1058451475145834560),(855,292764215570325529),(858,995357646566055968),(860,2535548817784198423395765091368994),(862,100617260548239),(865,136352327688256),(866,562985691509030944),(870,37783101309056311812956207),(880,10671570977),(881,1040451924875460722),(885,1062978720179241074),(895,117660630016064),(906,1017928977057505394),(912,1017933926604423282),(916,842273746773524594),(927,990912328974418034),(933,1058473471284658290),(941,15033966688),(944,1121520566459342962),(945,136355549855856),(947,113261912186958),(949,121502545149984),(956,3948040130970779901969),(957,355820107844632593),(958,644071377401937999),(960,127008090284239),(961,8043645160598039691296),(964,62266542601553249636319264),(967,8043645193034236928064),(972,15436791990),(986,3947959048583220944913),(990,1121523315238363340),(994,128657223237738),(1002,986407080079966322),(1006,1040433780786192499),(1030,4612194978517702271008),(1034,102816686727282),(1036,131955757572208),(1038,128658095661223),(1042,1058466323385409650),(1063,436899196600541213),(1071,1581239),(1077,1008911880251703329),(1083,1121520564580032626),(1084,8265123235299668262944),(1086,1080969473349263407),(1089,127008090284185),(1090,75263971167721363864731762),(1092,1117016964818419826),(1093,1058459725644046478),(1094,34155069282441135797829663),(1096,136355548913776),(1097,9150602976892477169778),(1098,14497276047),(1104,129208187412594),(1108,136350045986846),(1109,55313890563358362695893018),(1110,120411020517490),(1114,74961665939323621097078814),(1119,114906549256240),(1120,508942495779250208),(1121,8855301932278463569979),(1122,1099002566443196530),(1123,846779546565165170),(1124,544988887400505376),(1125,16644882646),(1128,16644751542),(1129,16644882614),(1131,481917598943272974),(1133,544988887064903712),(1137,842274297670320242),(1138,562985691509096496),(1139,72543592605865566408417312),(1140,508942495175229478),(1143,562985691509096480),(1148,8855491084563197567006),(1153,74962034734607802572284018),(1154,16644751484),(1155,136353267761230),(1156,117660630564928),(1157,117659959279646),(1158,1117012562409168989),(1163,2434136757675242939008448914014232),(1164,136354475982944),(1166,4612194984014454841361),(1169,136353804664890),(1170,136353804435486),(1171,136351656951838),(1173,986407080080007323),(1174,1098993770350174322),(1176,136352328237120),(1177,136354475720800),(1178,8670816494190054449266),(1179,986407080079573106),(1188,1017916332539568242),(1190,614054529363309102598229131288),(1191,1121520564311597170),(1195,508966136890007599),(1197,8855446076609705607312),(1198,15436791923),(1199,7084387473003217420304),(1200,123159933321309),(1201,16644882547),(1202,127007553347726),(1203,562985691307573277),(1205,126457662562382),(1207,968376734893449369),(1210,136353267212366),(1213,102816753819802),(1215,508963937866752047),(1217,981902930159517811),(1219,1117016964952678514),(1224,1040449723973427314),(1229,1058466322848465038),(1232,292766415130460189),(1233,842273747780182166),(1234,990912328974811250),(1235,1013428125940572305),(1236,977343248056573984),(1242,747675611052908593),(1243,65892065542198983366279192),(1244,113810661957786),(1245,842273747041992818),(1246,563012083009585200),(1249,1058469622188712090),(1251,6936818044912748806259),(1253,968389380955103382),(1255,72544183262030423676387342),(1257,126458870521952),(1258,127005405356078),(1264,842273197286178931),(1265,1116998273120706712),(1267,8523287577596651708530),(1269,126456052187152),(1276,120410952818802),(1285,6715263390866586460175),(1290,508960089509019662),(1292,481939042305957930),(1294,436897547668422673),(1300,74957828543627195104747552),(1305,100615985512590),(1315,4169450602749730758703),(1319,4612194984014522097711),(1320,563003285842886688),(1322,3579060207453001220110),(1323,563003285641101341),(1324,131956831862896),(1325,12282306713),(1333,118761685827751),(1334,102816619585687),(1336,8855301932278463463456),(1337,14497276114),(1338,594281949282553230759247872096),(1339,1008911880251736097),(1345,1121523315976560841),(1346,4612231007314720849945),(1347,102816485294234),(1349,309521583406471128460841713695),(1350,824246153520562329),(1353,1116992773347090489),(1354,62266763768837797346541600),(1358,119303521927200),(1361,36574175444396339576037408),(1368,1080987069696835665),(1375,136901480038553),(1376,569518311243621778656233906208),(1378,1058466873409683661),(1380,100616052662417),(1382,6714907609245273161760),(1386,102815075917981),(1389,113810192195737),(1392,65289927075298683755561039),(1395,74962034874231485580984362),(1401,123617277192009961460531234),(1402,4612167953620597465117),(1405,136901412388918),(1410,15101247670),(1412,101709188038688),(1414,72543592795042589885022240),(1420,562999986703556637),(1422,118211594076303),(1424,8264573726324194410528),(1429,8855301933380122583070),(1432,4612122903329330552849),(1435,972895730301067417),(1436,69521499588903460187791392),(1440,37783396411922195417620512),(1444,127008023134361),(1445,510086307918688286936800813088),(1446,127008023134391),(1447,131956832125040),(1455,508960090113040416),(1456,101709188136992),(1458,136355885252797),(1459,7084234337974791905344),(1465,100615985537169),(1466,126458468417626),(1470,481935193277063182),(1473,508960090381475872),(1478,127008090284191),(1483,8265006121917610459168),(1484,87971601793039),(1488,119303521828896),(1493,7600878300365559554063),(1495,127008090284215),(1499,4612194984016132972623),(1514,113810125045910),(1522,70730683825120790760251596),(1527,481935743771074586),(1530,711654512695975969),(1535,864795044317855900),(1546,436884901674221593),(1548,292766414593564689),(1556,16644882625),(1558,11031603344631304355874),(1559,4169256924873861890073),(1567,8855495625550381531290),(1568,8892389092256384262289),(1569,15503999119),(1570,508942495175229454),(1571,833228057832972320),(1574,94017841135663),(1577,127007553347743),(1578,292764765259030545),(1581,508963937799495697),(1584,10671562897),(1588,119861130215514),(1591,7600923336362504347663),(1599,810742502202261534),(1600,4612194984014454849553),(1615,127007083249801),(1618,102816753819818),(1620,563003285641371677),(1627,7600567523956274872380),(1629,1013397337601654926),(1637,508966138030923808),(1640,14430126223),(1658,1117015867252736089),(1660,8892141388778314014750),(1664,1117024664621359272),(1665,131957033476281),(1669,968375087236645023),(1671,132501755133982),(1679,8855364983771751915550),(1681,1058472916629209118),(1698,12349530255),(1699,1117019159747502185),(1708,127008761258153),(1709,1116991675178483832),(1711,968375087236792473),(1718,124806650757288),(1726,990912328102273181),(1733,101167351988383),(1748,118209849516198),(1750,126454440845342),(1751,126456052301854),(1752,1040418382992457758),(1755,864776896872423488),(1780,8486213926217247629345),(1783,463918595744325646),(1784,7600923328665922953231),(1785,981863890114289680),(1786,614087780320883600220469518383),(1787,1080949679992610877),(1792,7600896270784342130720),(1794,136351656935452),(1798,8855139752660340957216),(1810,23878683261842879380979743),(1816,123707340349585),(1818,6973711525362110013470),(1821,14362787964),(1823,136354878177310),(1825,1053962166686457949),(1828,1013397337870090382),(1832,15436529779),(1833,9150639005135377129515),(1834,136354073067610),(1835,4612194984015663063088),(1836,8855491099955487432747),(1837,16644489340),(1838,9150593986731289804832),(1841,128658296430698),(1845,136353804828750),(1846,136350045888542),(1851,136355549462640),(1852,126456052252696),(1854,8043428996612623147089),(1865,1116978477548707933),(1867,927827291655610446),(1869,1080949679992873053),(1871,963853891463290969),(1877,136354073329754),(1878,136353804419100),(1880,136355548889175),(1881,136355549724784),(1883,136354878570574),(1892,127007485730897),(1896,131956831314032),(1898,4464621029225755320337),(1900,136354878406714),(1901,136349106462736),(1903,72544183090835353116205070),(1915,508966138500620335),(1926,702645114417717281),(1929,136355146809450),(1930,8855121781696299016225),(1942,87971601793177),(1945,594281949061138196001941061658),(1948,136354878455872),(1952,126456722620471),(1953,126456723587136),(1960,8265069192107898028065),(1978,3947959051882494025745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc39d833f0e79 0x5f2001c02b00ca 0x1643d681ab08ee 0xa009c0030002) (w 0x244018c0590242 0x1db4104404f8a06 0x180c361860b0f8e 0x4027802b12ea)) (q (w 0x24745b986d480cb 0x1f743eb408f972e 0x182c01880030056 0x1efc3b280988123) (w 0x182c000896b01c7 0x43c44151848e 0x6ae4d48ae082fb 0x54207dc02b01f5))) (q (q (w 0x19430c80910fba 0x3b440018031009e 0x13e01880030fba 0x1643ce860b0201) (w 0x2e0a027c04f0006 0x7e413240658f1e 0x762048c9e30602 0x17c0b6410180be)) (q (w 0xb1c13f802082a3 0x6bc054805f04ce 0x13c018800300bf 0x5b605481508063) (w 0x164015806f0f25 0x7660158f3880df 0x2b42278c471395 0x19ec24080f083b7)))) (q (q (q (w 0x218411780450d4e 0x76c75b840f1546 0x13c03781d9048e 0x76600080310006) (w 0x1f3405689a9126d 0x1f820edc02b0002 0x1f340ed87d1101a 0x1bc00080030056)) (q (w 0x2b120edc04f0062 0x2424885350ed6 0x113c49b89cb110a 0x3802004c45f015a) (w 0x4cc41341dd8002 0x257c0ee804b045e 0x2407d84811562 0x1bc0ec81db048e))) (q (q (w 0xc402780030056 0x53c212406f8002 0x25fa099c0010056 0x20042b28c611562) (w 0x1a9a0ecc8090a4a 0x145c24b8cf518c2 0x10ec207837b07ee 0xc409981d9081e)) (q (w 0xc03780330002 0xac30887d68267 0x20020ecc06f0066 0x38a0edc0010c22) (w 0x76412381db0c22 0x1bc01981330c32 0x1db404c406f8062 0x21f46f888d68133))))) (q (q (q (q (w 0x1f44071c11716e6 0x2b428087d90192 0xac3d787cd0f26 0x1eca08bc00100b2) (w 0x2c32099c001026e 0x257c02589cf0d8a 0x140409980fb0902 0x91c00980ad0192)) (q (w 0xc4001802b022e 0x4e027806f0002 0xac000814f032e 0x1f6404787e081f7) (w 0xc40278003037e 0x1643c987cd00de 0x3ec0158001029e 0x1f3407187ae811f))) (q (q (w 0x16401587930002 0x3ee0008e6a81c7 0x103c01988db0f8d 0x26208bc01301f6) (w 0x152c207824711b6 0x4c04780fb0066 0x26608b803100de 0x91c02c8acd0f21)) (q (w 0x23a07dc031011e 0x1f0208bc0310266 0x103c3e481bf149e 0x4de3208e9e8267) (w 0xc099809f16be 0x23c04c80fb022e 0x13c018806f0026 0x4b40b1895e832f)))) (q (q (q (w 0x4dc1fb80450096 0x103c123802b08fe 0x3ec08b80030266 0x4c019808f0132) (w 0x65c027803100de 0x17a009c11716be 0x16400987a7009e 0x4c3b1405f8006)) (q (w 0x21f434b88d680df 0xecc427872d0902 0x324280882b10ca 0xac02c87a7015a) (w 0x23e00088050f86 0x13c02f806f1d66 0xa037c0130006 0x16400987a70012))) (q (q (w 0x1b12004c06f009e 0x1f0c01587db10fa 0x22aa04cc05f0026 0x264240872d01b6) (w 0x21bc19180ad1056 0x1f0c02c87a70006 0x2401580130fb6 0x2952004c013169e)) (q (w 0x44028ab10d2e 0x17c004808f0066 0x23e001804f0026 0x2dcc06a88c30611) (w 0x13c0df8e590682 0x4c3d387c30056 0x1bc02f800300b2 0x1e9c054808f0012)))))) (q (q (q (q (q (w 0xe00180590026 0xc41238b210f71 0xac00187d31076 0x1efc76a86d28007) (w 0x2600087c70f66 0x4e4b1864b0005 0x242018c11d0005 0x272c58e85450536)) (q (w 0x5cc22780ad0692 0xc46580590056 0xc32580310026 0x13e0b0805a8027) (w 0x232c02780f1061d 0x4c018800311a6 0xa009c0030c96 0x1b5202fc0130296))) (q (q (w 0x1f7c2b28e3118b6 0xac3ed87cd0fae 0x2c24685406f8002 0x17c465800302c2) (w 0x4c3b182470062 0x3b640f3802b1e72 0x4c0158f390ec6 0x1d5a009c0030c96)) (q (w 0x1cf439d86910646 0x12402c87390ea2 0x212018c0130056 0x17e009803102da) (w 0x4c001818b07c5 0x1ecc25e86d2811f 0x44c3c840918002 0x26602c802b0f26)))) (q (q (q (w 0x1f441f180e30fb1 0x1f7c30380330192 0xc404c802b0d86 0x36e001801300be) (w 0x38e3018a290f8d 0x1f041d989a70121 0x248c06487b707c6 0x24604c80010f66)) (q (w 0x36c071808f0131 0x2412047c00300be 0x24404c89a70c82 0x17c01880db01c6) (w 0x1b9a078c0030026 0x1b2207dc72b1832 0x3ec28c83210f6a 0x157207dc24702fa))) (q (q (w 0x2d3468182c70bc6 0x342c44a8011001e 0x2b407d81611c92 0x219a07dc0130006) (w 0xad4303804b11ae 0x3c407d80331cd6 0x91c0718091011e 0xc000809901b6)) (q (w 0x12e018805f0026 0xf8c43e86971dbd 0x224475980c9134e 0x17c018804b0f4e) (w 0xc00080590056 0xe001864b0026 0x1b543ec891d0fc1 0x4e000802b0f9a))))) (q (q (q (q (w 0xc015804900fd 0x12e0988ac88063 0x164001804d0062 0x2ac43be83b480bf) (w 0xac7a882e9027e 0x13402e81310002 0xc402f80590006 0x164037804c811f)) (q (w 0x4c402d406f8006 0xc0188059009a 0x1b1c0dc86fc80b7 0x1bba048c2df0e0e) (w 0x23946a3880b18b6 0xb24004c0010012 0x13409883b51a8a 0x2446fa409980b2))) (q (q (w 0x402e80990012 0xac02f887d0006 0xc4047805b00de 0x16e303806a8013) (w 0x13c786809f02a1 0x3204433404f83aa 0x181c15a8e6b120a 0x1f740da80110afe)) (q (w 0x1740038131076a 0xcec027887d0002 0x16402680310012 0x1ae015805f0006) (w 0xf8a037c34b0005 0x1bec0a380130b4e 0x1c3a009c0030056 0x4c30382b502a6)))) (q (q (q (w 0xcec027806b00de 0x1c018800900be 0x164001804d00ba 0x12402587508013) (w 0x164001804d0056 0xb24472886e8027 0x27c1da800f058a 0x4c0388f1510fa)) (q (w 0x1d443e187db0262 0xc026802b0092 0x172004c00900b2 0xc01580138072) (w 0xe605182be8063 0xc6004864b0061 0x21aa01cc2f30071 0x1340158031086e))) (q (q (w 0x192c00480590006 0xbcc6c540318012 0x4c4015804b05d2 0xc43258059009a) (w 0x1bea001c0030012 0x176a004cf0d028e 0x2e400884090866 0x33e463f84310d32)) (q (w 0x5e4051801f01ea 0xc3278747004a 0x12402c87390eaa 0xd5439d401f8056) (w 0x12439e803184f6 0x7e00f804b8056 0x7e00f816f0095 0x38469181d70529))))))) (q (q (q (q (q (q (w 0x16439c80a705a2 0x1d1c025c4110bb6 0x43a087550c9e 0x124001801f0d96) (w 0x1cf401880250056 0x36c2018c02b0092 0x1cec3aa86031eea 0xc40008741004a)) (q (w 0x12400f86cb0e7a 0x61c001401f8056 0xc402586ca8063 0x9400087410eaa) (w 0xc687802b0092 0x2682018c02b0092 0x1cec018804b84f6 0x12400f87130e7a))) (q (q (w 0x150c33740318056 0x29c0f2830901aa 0x1d5430189251b62 0x1c4c19080590e72) (w 0xac024873b0e7a 0x1c4c01880250096 0x12439e873b003e 0xac024807f0056)) (q (w 0x56200fc0030c92 0x1f7400f4025816e 0xc64b1801f010a 0xba2024c337003d) (w 0x202a025c1311592 0x13e3fd871f14ae 0xc600186490061 0x150a02fc085003d)))) (q (q (q (w 0x17c07388cb015a 0x272a035c01f0062 0x5a4056844f16c2 0x1ac79c8ed91196) (w 0x7c02f80310056 0x2e005801e80d7 0x1be00f80310201 0x18144318b41104d)) (q (w 0x1bb4598887480e3 0x3b640158f3900e2 0x1ac465806f08ee 0x22aa03fc05f003e) (w 0x1fc0b48071011a 0x3b6446580ad0a76 0x17c015806b1e72 0x1ae001864f003e))) (q (q (w 0x1bb2038c16d003d 0xc0358187143a 0x1dec06f8e5280ff 0x33d403f8b730dda) (w 0x39ac48c80e7151a 0xcc30387df0002 0x1ac01880c90056 0x1fe00f805f0006)) (q (w 0xad46308cf514ad 0x3ab40e98e530ef6 0x181c3ef807f00e2 0xcc48c8e6b120a) (w 0xc4000802b0192 0x7c02f800300d6 0x2414477892280e3 0xc7c03781d50592))))) (q (q (q (q (w 0x17c001806b0062 0x1f8421086d480df 0xac3e687d30fa2 0x17c038800b0002) (w 0x216056850080ff 0xad448c8b311245 0xc8c102408d920a 0x43d988091016)) (q (w 0x1f2421086d2811f 0x3dd437740918f6e 0x3dd46f9409990d2 0x2cc437640b99c86) (w 0x26419180b90b7a 0x20e2047c08f0122 0x1ee43fd86df1eea 0x1fc0468085011e))) (q (q (w 0xc4000800b00de 0x1c400f805f00d6 0x124000c0030c9e 0x53463081268063) (w 0x400f802b0062 0x16a00fc0030c9e 0x7c02e802b0016 0x193c0008059009a)) (q (w 0x600186490006 0x14dc17d40038606 0x6940f9400b8002 0x1b41998d6d042a) (w 0x7e00082fb03c6 0x29dc6db899b1529 0x3440fd80e9002e 0x7c3ed87d30d5a)))) (q (q (q (w 0x5e00081e30016 0x5e00b83470ca9 0x4005826f0f31 0xb5c10983648017) (w 0xbec29b88c71376 0x40f180170016 0x2fd409c80428017 0x278400040178002)) (q (w 0xae1408000803f 0x2018c3390001 0x78c000404383e2 0x13607480008093) (w 0x202cc0eb0001 0xc4c000405b81ca 0x1ae18b800080bf 0x2036c3150001))) (q (q (w 0xa0c000406f8632 0x1e603c800080e3 0x203fc30d0001 0x1ca400040858e2a) (w 0x23e40a8000811b 0x2048c24d0001 0x21dc0004099987e 0x32612c80008173)) (q (w 0x2068c25f0001 0x25ec000407b80f6 0x37e652800081b7 0x2070c8930001) (w 0x231400040e38a36 0x39e463800081cb 0x2074c8e30001 0xc01740eb9206)))))) (q (q (q (q (q (w 0x3c64968000805f 0x207ac58f0001 0x252400040fb926a 0x44e13a80008203) (w 0x208bcc410001 0x261c000411d9c6a 0x4de4c880008267 0x209cc28f0001)) (q (w 0x25bc000414795aa 0x54614980008297 0x20a9cd7d0001 0x271c00041599376) (w 0x5a6166800082c3 0x20b6c6790001 0x7f4000417d85c2 0x62e15d8000830f))) (q (q (w 0x2001c0030069 0x199400040358542 0x6963008000832f 0x20dcc21d0001) (w 0xb7400041bf94da 0x75e223800083a7 0x20ecc9a30001 0x11f400041db85c6)) (q (w 0x78e4f3800083bb 0x20f2c2210001 0x119c00041e78432 0x7b61fd800083d7) (w 0x20f8c2fd0001 0xf4c00041f988ca 0x806185800083fb 0x2102c31d0001)))) (q (q (q (w 0x1cc0004209950e 0x82e128800080e7 0x2106c51d0001 0xd94000406780ce) (w 0x85e1e28000842b 0x2079c0f30001 0x524000407d80fa 0x607e80008293)) (q (w 0x1ee03d82370331 0x3f646982ed0f31 0x13a10cc23105f1 0x22b4248835b16be) (w 0x2c00080f7009a 0x13e3cc80fd1ca2 0x13c07ec0070f31 0x42608481fc809f))) (q (q (w 0x258c03885d91195 0x7f6005804f0a6a 0x68e17881a30371 0x7f410ec0790429) (w 0x15cc4ae4221809e 0x414372422b809e 0xafc0d781070592 0x6fc071860b0fae)) (q (w 0x68c0c3885f0456 0x41602781fd0442 0x84c0d781db0465 0x414073894f068a) (w 0x7f40d1822102da 0x13c42f800b0a6a 0x21ac01c81fc8017 0x2e027885f0016))))) (q (q (q (q (w 0xd4201cc8d30c92 0x6bc15e404f865e 0x17c1a280df0402 0x5b412a806901c6) (w 0x37e42f8049051a 0x4cc005864912c5 0xe432480df0a6a 0x18c03d400b8016)) (q (w 0x87c3fe40398412 0xd5c0768b7481bf 0xe410080d50f32 0x29ca01cc00b0092) (w 0x1d84130819102e2 0x394401c85350f32 0x2b041ab403991a6 0x2c01c8a5908ba))) (q (q (w 0xe61c1835b01fa 0x14dc06481058212 0x1f407740c98016 0x124064810782b2) (w 0x7e2064c0390016 0x258c03881098ae6 0xe400580c90a6a 0x66417381b88193)) (q (w 0x5b60d18079045a 0x25ac413880d10c5 0x41400581870c16 0x41606486490072) (w 0x274a0b8c00712b9 0xa22082c171020a 0x61c01a804900fa 0x258479941718c92)))) (q (q (q (w 0x39c03e80d50636 0x214221821d02b2 0xfbc00581710a6a 0x3240828649006a) (w 0xc6c1fc40858072 0x1f40a4820f01aa 0x1c4024816901ce 0x32429a81088193)) (q (w 0x1c400580851042 0x21aa005c039020a 0x414038800b04b6 0x232a005c03910be) (w 0x1e6201cc00b00e6 0x2572042c00b00e6 0x84c12a40c980e6 0xb9c06480e70332))) (q (q (w 0x2140d18267043a 0x1ea005c00b0072 0x13c3d640398412 0x1ee3c9801b0e2e) (w 0x21603c82190331 0x2a064c46b0015 0x38a082c0c9001a 0x4ca071c231046a)) (q (w 0x41429a80c912c6 0xa9c005c00b0c96 0x167c2fe8e548193 0x396c789890701ee) (w 0xfa40b488d11cee 0x41603781df0192 0x14841c781c904d5 0x1fc1f4813911a2)))))))) (q (q (q (q (q (q (q (w 0x236a084c1050016 0x7a0acc49711ce 0x6cc0f941698212 0x424035821302e3) (w 0x440e441a38016 0x68c0cc8039049e 0x2c0b481050056 0x14e418241058212)) (q (w 0x7c024800b020a 0x414192800a8213 0x69c008824a82d3 0x5a407b88d08347) (w 0xdd20d3c1090092 0x17242e7803f07da 0x6cc15c83290aea 0xc415585e90896))) (q (q (w 0x6620d7c0790016 0x2c05d81af0346 0x4240368079020a 0x69c46880490792) (w 0x68c09c406d82d2 0x424036800b00fe 0xbd40b8406d820a 0x2c082806d0412)) (q (w 0x2c19280c880db 0xae41368d0080ff 0x2c46888ad13f2 0x14a457340c987d2) (w 0x1fc02481df017e 0x24203fc0c90016 0xc144fc82b90ba2 0x2c1f4807f11a2)))) (q (q (q (w 0x39540768932817f 0xae42e8826b1cb6 0x1fc327806d01aa 0x1b646880bf0016) (w 0x83c32980170eb5 0x2fe0268017803a 0x194432783290771 0x2c03681b300fe)) (q (w 0x1fe16a800a80db 0x44064c5d103dd 0x3b612a81b303f6 0x442af83d70179) (w 0x1b40d9825503f6 0x3b400540bd8016 0x3512036c06d017a 0x7cc03582130226))) (q (q (w 0x9dc29c80d10092 0x2f6005806d0362 0x3416483b906a5 0x38c05e818b058a) (w 0x1240f982050476 0x6c40ea885f0a72 0x36005806d04ee 0x3a406d81db0041)) (q (w 0x2fc1a940bd8362 0xa6c2c1836d08a2 0x844da81e30abe 0x15cc05e81db03ba) (w 0x3403880e90592 0x1b40d881d5030e 0x540f5400d8016 0x1e429c855b028a))))) (q (q (q (q (w 0x2c03681b10092 0xb6408983fc802b 0x540f981d300d2 0x2c036800d0362) (w 0x774064826a802b 0x6c40068015011a 0x140a006c00b00da 0x12429c800b052a)) (q (w 0x1d1c1a1874e802b 0x1263a887571656 0x9c41d1821302c1 0xa9400880810c9a) (w 0x540d981fb03e6 0x31a200ac00b001a 0x1e72034ce3b0006 0x192c036c61503a2))) (q (q (w 0x8641c780331216 0x1e40cc8081071a 0x35b203cc00b001a 0x310c0f980810426) (w 0x1ac01c81b30022 0xe6005800d00f2 0x29d203fc07900fd 0x29c2024c04903a2)) (q (w 0xcc024804d0b8e 0x2ac42b18635112a 0x8ec00882a503de 0x1fc0d9825503f6) (w 0x1934325803900f2 0x2c00a8067001a 0xa9404281fa8073 0xe41dc800b0366)))) (q (q (q (w 0xe6006864d0c96 0xe8a024c0690065 0x25940c8801900ea 0x6cc1c68063060e) (w 0x1fe458c880a8033 0x18e4b086a31706 0x36c43a28a190e81 0xae41cc80f700c6)) (q (w 0x4e418d80670002 0xd444844063841e 0x18e09c831b00c6 0x18d444a806d0065) (w 0x27540088b2b03de 0x64031823b0122 0x192c10480f303be 0x14a4005818f0c9a))) (q (q (w 0xe407a84430172 0xfb2031c015001a 0x15e41ba803b117e 0xae422580bb0ac6) (w 0x8ec1e4800d0002 0xac2034c00b13aa 0xae403486350746 0x64c2db804d0092)) (q (w 0x3d403380630032 0x2c006864d0072 0x13c4844069802a 0x34c1d7404f9c76) (w 0xdd42bc8387193e 0x275421e803f07da 0x134c268804f0476 0x83c077844f089a)))))) (q (q (q (q (q (w 0x18c0d9801900d2 0x16dc07a864d0c96 0x19c00680390326 0xab200cc00b002a) (w 0x6400b886b0062 0x193401c802b0bf6 0x192400680150c96 0x192c4354015801a)) (q (w 0xb240ea885f06a6 0x5b40f9823b05e6 0x340dc82e70042 0x2e00580150362) (w 0x2c03982a90065 0xba005c00b03e2 0x23a428c81ff185a 0x361658247021a))) (q (q (w 0x560c181cf0eb9 0x1d5200bc4271105 0x54c38b40198c92 0x2e0c27883b109ba) (w 0x1ec3ce4021942a 0x91c3d68021005f 0x203401740218f26 0x1e4c12380210f36)) (q (w 0x19341f440218f5a 0x2c3cb87a70042 0x183c0058bab0422 0x3944307827d0112) (w 0x2ebc1d480868043 0x21a017c1b5015e 0x195428181b503da 0x6e2018c02110be)))) (q (q (q (w 0xe646082c906fa 0x192c350864b005d 0xf0a017c0210062 0x2641ee84871256) (w 0x83410a815f0086 0x840178537034a 0xbc4ae802f12c6 0x7141cd82a28063)) (q (w 0x255c2e3845b0b42 0x103c46085170a2a 0x180c4338853107e 0xfe4ba854b048e) (w 0x13e42f82690fa5 0xe612380510071 0x91c1a880cf1181 0x19e579834e80c7))) (q (q (w 0x207a027c039009d 0x183440b880f1cae 0x217c02786ff048e 0x1f340318802809f) (w 0x152c3af880b10be 0x84027800b0c32 0x218a027c0310016 0x398c305876500c6)) (q (w 0x217c30c804f012e 0x13e018800b0042 0x258c42f803f0d85 0xc40058021009e) (w 0x1244014870a807f 0x20ec42583cf0d2a 0x217c1a787da8053 0xa4053870a809f))))) (q (q (q (q (w 0x2dc42583cf0d2a 0x2bcc02740299076 0x21bc3b4884b0052 0x2c42f87db0482) (w 0x1554246404f900a 0x1a625b835d014e 0x6e403481850e15 0x8f4120804f0592)) (q (w 0x20143b4884b0016 0x20ec42f87db10de 0x6e4034870a809f 0xd4c57982c905b6) (w 0x212c027802906a2 0x1f6c43788050ed2 0x20644488ed110be 0x192c014c021007e))) (q (q (w 0x8442f86c2807f 0x18c43a404f807e 0x13c30188670eda 0xfc018800b0a96) (w 0x224201fc03f12c6 0xa6014803f0c96 0x1d1c68f8a4f0ead 0x217c39e80310e9e)) (q (w 0x2c01487510042 0xa601488a90c96 0x77c02f40318c92 0x6fc1a882250636) (w 0x9040c28066807f 0x1292012c025047a 0x25344b3404f881a 0x45c74987310ade)))) (q (q (q (w 0x5e405381d91ab6 0x9040128edb0e1e 0x1a84157823d048a 0x214c3b6885f0d86) (w 0x81a02fc60310ea 0x89c148832d0376 0xabc02f835306a2 0x214c3b6885f0d86)) (q (w 0x2c028860310ea 0xa40bb8603107e 0x193c01080310d42 0xc44ba40298052) (w 0xa601889630052 0xa601480311151 0x212a018c021004e 0x17e29e853f1dee))) (q (q (w 0xbe018802f12c5 0x1e042a484911cb9 0x88c32786030d42 0xa401780310042) (w 0x861a5803112c6 0x1f4a014c0570079 0x30a017c7cd00ca 0x5740a34031871e)) (q (w 0xe3c05580c2807b 0xbc3ed406380b2 0x19617f8020805f 0x7c143819303ed) (w 0x18c728406782a2 0x440f6855e80d3 0x19401081b51466 0x20dc207812a80db))))))) (q (q (q (q (q (q (w 0x1b44b5895d1da2 0x1b603280210c16 0x2a40188629101d 0x20da018c60d0042) (w 0xc44b58ed11706 0x16402d89610c16 0xc6010806500da 0x158429c8593003d)) (q (w 0xe344dc8061080e 0x7e72880310042 0xc428180ab1305 0x9c010801f00b2) (w 0x2d9a00fc34b0062 0xbc3ef8b5f0296 0x9e3e687db0fa6 0x6aa017c01f07d1))) (q (q (w 0x180c4ba883f081e 0x2a45ea86a1015a 0xbc00f80211122 0x1a84584817c8063) (w 0xbc005824700c3 0x7c01080310d86 0x7e1a5801f1122 0x258a017c3e90c92)) (q (w 0x3141cb83750ab2 0x3c66888950892 0x2b433d81291a8a 0xbc00f80210c92) (w 0xc600f86490d42 0x4bc00880c30d41 0x8432480310152 0x1aa017c02f003e)))) (q (q (q (w 0x18c281403183ee 0xbc00f864912c6 0x1124262401f8042 0x2e342ac863919a2) (w 0x394400780ab0c9a 0x3040558067025e 0x7c42f80210016 0x217c034402f8a06)) (q (w 0x140c010802f003e 0xbe0b28ada803f 0xfa2031c64b003d 0x84055812f053a) (w 0x10e2032c503003e 0x7c44a80c31386 0x443508021025e 0x19432580a9025e))) (q (q (w 0xc2008c021003e 0x36a416389e317fe 0x2a4097800f0416 0x19432580110d42) (w 0x3e00f80210016 0x8400781671e59 0xfa2007c09b003e 0x8400f816b1592)) (q (w 0xd4c498401180c6 0x19f402d800910fa 0x18436140318c9e 0x193c02d800910fa) (w 0x2c00880630062 0x26010800f003e 0x1a82008c2c91c19 0x32ec002813519a2))))) (q (q (q (q (w 0x3c02c8063013a 0x7c010800902ce 0x23a002c01f0ca6 0x230400540098592) (w 0x1bec0a78390801f 0x941a9401f8fa6 0x1c2c425876910de 0x86460883b100a)) (q (w 0x7fc14883690dd5 0x8941a8818103be 0x152c002805107d6 0x1e5a018c00b048e) (w 0x141a030c6fd059e 0x7c01080610062 0x16440198d230016 0x1864324886b000a))) (q (q (w 0x2c14002859111a2 0x3d0a010c0050b22 0x21ac00580211182 0x1cfa031c0050002) (w 0x16941174065809a 0x1441db835b0f46 0x2c0028001048e 0xb3c39c406180c2)) (q (w 0x18c7a180610de6 0x1e6401083830042 0x193c52c40618042 0x1847a1800b1182) (w 0x192c54940638042 0x1840108f4300c6 0x23a010c02101fa 0x18600285330202)))) (q (q (q (w 0x113c05781dd091d 0x4145829e80c7 0x3ce430886490f9e 0x52401a87d30fae) (w 0x21ac0108061000a 0x1a6002808e80cf 0x23405782151195 0x3ec0ef82290336)) (q (w 0xb241a7831b01ce 0x1401a805100d2 0x22d2035c0610016 0x3c3a8864900c6) (w 0x643a84063800a 0x6600588c10c0e 0x1d0a036c8c10001 0x1ac004801900c6))) (q (q (w 0x84002886b00ce 0x1843258f388033 0x148a031c0210032 0x1a416488c10002) (w 0x1d42033c0050016 0x18a007c64f001e 0x64327806100ce 0x311438540678042)) (q (w 0x2c01a8051027a 0x39b4002807d03be 0x7432580631bd2 0x18400c864f00ce) (w 0x1f4200cc0050042 0x2df41bb84910faa 0x1400582490a2e 0x18e324814e8043)))))) (q (q (q (q (q (w 0x1f4c49889090042 0x1cf463780190fb2 0x19e435800b0f9a 0x24cc3d585a51545) (w 0x1ce2e687fa80d7 0x1eb43ce85a51379 0x4123888d0f4a 0x9203ac00b000a)) (q (w 0x3894429870f0eda 0x2a143cd40798c12 0x1e437b81730f56 0x1d432489331cb6) (w 0x203ac00b000a 0x21ac002800b185e 0x19243cb86fd00ce 0x21ac00c8075120e))) (q (q (w 0x7840c2407580ce 0x941a9822505b6 0x2eac3cb86f70f3a 0x1f1430a87590f3e) (w 0x6403a80331c76 0x1d6033886b0016 0x1cd43ab80251829 0x291c00040798e92)) (q (w 0x1fe002800b11f2 0x1d043a380790e71 0x21ac03380750de6 0x193c00040678016) (w 0x1d6002800b111a 0x5cc00d81250f35 0x1403a87a50f5a 0x1d4325890680eb)))) (q (q (q (w 0x1d603380190d06 0x1c5c71d80b315f5 0x242446886150036 0x19c00580750066) (w 0xb3c007407581f2 0x1ce406e87390de6 0x3e03380750e7a 0x89c164819b01d1)) (q (w 0x1400582471182 0x1f4426e806480cf 0x295c52885130e36 0x53c32487df0946) (w 0x1f4c37d87d90042 0x2c02881490032 0x3c4358005006a 0x19600281368043))) (q (q (w 0x19429a888900d1 0x19c000864900cb 0x14403880190042 0x21ac00280350016) (w 0x15dc00f4021801e 0x7e01087cf0c0e 0x3a6c01f804d03ad 0x212c20d8083004a)) (q (w 0x52438581cd1076 0x7c03380210276 0x21ac002803500a2 0x7e324800b001e) (w 0x83c755804d02a1 0x33d448c8a5714a2 0x2c00c8021003e 0x3c0a4886b00e2))))) (q (q (q (q (w 0x1fc01a401f800a 0x5243a38649000a 0x4dc71f4021800a 0x1d42010c0050042) (w 0x249432488f9148e 0x7c39e87470042 0xd400c800b0292 0x3ce200cc005001e)) (q (w 0x64002864b026e 0xe4005401f801e 0x2302010c005006a 0x7c010864b07e6) (w 0x2c003864f0002 0x64007800500e2 0x963258018803f 0xe600f87cf0936))) (q (q (w 0xfe010864f1d65 0xfc02e86070045 0x3c00f8019004a 0x94492400f8072) (w 0x1642007c01f001e 0x2ac2a14019800a 0x1ad439f401f80b2 0x1f8414f800700b2)) (q (w 0x1c3e680050002 0x7c3c140238c92 0x1f7c2518007000a 0x1f4c37d800f0046) (w 0x962fa86fa8047 0xe6093805b0dc1 0x3c01c80630049 0x963e980230066)))) (q (q (q (w 0x24c432580231211 0x16405481d68047 0x49c3c1403f800a 0xfc05481d700b6) (w 0x128c0028023001e 0x1bec3e980250fbe 0x66c0b5810a804b 0x2a404686bd025a)) (q (w 0x1c43e6800b0c9e 0x3c0118025000a 0x4bc626806e8047 0x7a408d40258016) (w 0xd04021823902fe 0x178c01580930132 0x117c094862f004a 0x2c0118001048e))) (q (q (w 0x14007801f0176 0x16c4b08b38804b 0x400380ab004a 0x14007801f0032) (w 0x8c000824700e6 0x662012c0050016 0xefc02183751ab2 0x43c04c80b90e42)) (q (w 0x7d2015c0050a66 0x30bc3ce403f82ae 0xac3cc40638e06 0x19e007802500b2) (w 0x10c0cc857b1141 0x14cc1ac85330172 0x94033879900df 0x1c0364025800a))))))))) (q (q (q (q (q (q (q (w 0x19f40058023000a 0x3ac2039c02500cf 0x24cc01f800b1182 0xcc012867d0046) (w 0x1c460402580e6 0x185c5798518807f 0xb6c3ac879f0f5a 0x1c23d800b059e)) (q (w 0x1c22039c0050002 0xfc03987110d9a 0x1400086190016 0x1c00580630a96) (w 0x8c01280050002 0x1400080071696 0x39e2012c00b0046 0x94090803f059e))) (q (q (w 0x2c011800f0002 0x185437b4025800a 0x5ec19887670c7e 0x94019800f0072) (w 0x944688067004b 0x56c09040258c92 0x3c0128039823e 0x47c0ad40258c96)) (q (w 0x3c0908025001e 0xb0402d8010804b 0x14038800b03ae 0x2a40078023004a) (w 0x12c008c025001e 0x83a01fc025001e 0xfcc0eb805b12ce 0x524038811f015a)))) (q (q (q (w 0x18432488cb000a 0x22243198a6a80c7 0xb0440e81dd01ca 0x1403880ad011a) (w 0x83c654891880cf 0x1ce03380050292 0x2dcc0ef877b0569 0x192467a807300fa)) (q (w 0x8c007806300ce 0x9401f800b006a 0x94007804b000a 0x76c09640238c9e) (w 0x4409880050152 0x3e00780250046 0x3c1f780351e85 0x26dc3814011800a))) (q (q (w 0x50433b80950d5e 0x1e0424880050f7a 0x19dc1f780350826 0x124400287bd0282) (w 0x30bc39c40238f02 0x21e412380230de6 0x1e0400081410922 0xd400586770f7a)) (q (w 0x8e002800f07de 0x293a012c5330799 0x94c28286d11d92 0x1e9c3ce87a50f5a) (w 0xfbc01a839f0dee 0x24240058005004a 0x3c1f780350046 0x2cc38b403f800a))))) (q (q (q (q (w 0x18543d3801b0f5a 0x2c00283ef006a 0x8c019803f1212 0x1400783ef006a) (w 0xfbc01a80230092 0x8e3248005001e 0xeec20084b91349 0x29cc243838b13f2)) (q (w 0xd43cc8005089e 0x8c002800f07de 0x460118010807f 0xd4457981c70351) (w 0x30bc005404b848e 0xb6c025879c80c7 0x2c123835300f6 0x2dd4031879f0eb2))) (q (q (w 0xfbc01a83571cf2 0x1e640008005001e 0x3c1f780350022 0x192401f8023000a) (w 0xfbc01a89310023 0x20fa011c005001e 0x234412b8041032a 0xfe00283ef006a)) (q (w 0x8c008867d00d9 0x2c00283ef006a 0x193c1cb4041801e 0x1bb4025c42d17ca) (w 0x1b42031c7810c12 0x315402080630096 0x2c23880230cfa 0xfbc01a88d10f02)))) (q (q (q (w 0x3c008803f000a 0xfbc01a8011124e 0x2092011c005001e 0x8c4694041800a) (w 0x3c1f780350022 0x2c144354011800a 0xfbc01a8011000e 0xe7a003c005001e)) (q (w 0xd4003812106e2 0x46002800f07de 0x141f780350071 0x4600780070022) (w 0x3d0473c8c2f14b1 0xd400586490242 0x44003800f07de 0xd400888d3000a))) (q (q (w 0x1e007800507de 0x141f7803501f1 0x2342003c00f000e 0x217c002864d0b22) (w 0x1934003400f800e 0x217c011c8d30023 0x1a007c00f000e 0x90c2b8404b8ca6)) (q (w 0x332c34685c50d56 0xc9c06f840f176e 0x68438040638b3e 0x2c0288005101a) (w 0xcc0b981c080cf 0x1b6002840f0722 0x70c72d860900c5 0x19c381406390be)))))) (q (q (q (q (q (w 0x152c00080630e22 0x1c02980050ca2 0x3c42f88d10016 0x217c48380070022) (w 0x12e0258011000e 0x1c5c57a82570f35 0x1e9c036879d0036 0x1bdc3d587ad0f4a)) (q (w 0x3c42f804b0f2e 0x1400386510022 0x44003885f124e 0x1c42f801111a6) (w 0x13041d38404801f 0x14cc1c68c430e96 0x6e002864d0ca2 0x396c01f8a511ca9))) (q (q (w 0x152c0c6885f0386 0x1c00786530c9a 0x138c0918514801f 0x217c0078022807f) (w 0x440ad400f800e 0x3c090800f023e 0x217c07c800710be 0x140c44007800e)) (q (w 0x4601b87cc801f 0x8e0028687000d 0x295a008c0110fb5 0x29c474d8df7067a) (w 0xc4405403790de 0x383402f80370166 0x2102018c00b0022 0xc43e9883b0166)))) (q (q (q (w 0x134107800b002a 0x14691802b01aa 0x8c3cc40158c32 0x5632a80150047) (w 0x1402080250f31 0x644684015802a 0x234c00a8649004b 0x1a00ac0150c92)) (q (w 0xc60028071157e 0x6dc01640378caa 0x2d941b685810baa 0x166410984d301e2) (w 0x79c02185af01f6 0xb2417281d71ada 0x23c0518a5b0266 0x5401b864900c2))) (q (q (w 0x117200ac007000a 0x40058f41111a 0x16940de402d800a 0xb43c98bab0f46) (w 0x2c002800106b6 0x67c006402d9b5e 0x1ce43a687511182 0x3639a87490e7a)) (q (w 0x6600a80190091 0x12e11382b306a5 0x27ac029c88b0699 0x1c0258045008e) (w 0x2c52c82470f32 0xcac1968916808f 0x89c1a88353033a 0x17e00380b10016))))) (q (q (q (q (w 0x17c02280531415 0x1d640058619000e 0x91c02387a30f3e 0xd5c52c802d1e86) (w 0x3400c800b0f32 0x362c2800b0032 0xdc00688d3004a 0x64469400d8c92)) (q (w 0x10c083400d801a 0xbbc17281011ada 0x1400a800700d2 0x94006c64b001a) (w 0x3ce2006c00d11a6 0x10c07d821b036e 0xb940708d6d03ce 0x1c03482c905de))) (q (q (w 0x340188061000a 0x1a00ac0f9001b 0x9740e540198146 0x10c00c808d0582) (w 0x1c002807100fa 0x14006801d002a 0x441bc8908801b 0x1cfa008c649000e)) (q (w 0x56026800509f2 0x3d0c3e980111212 0x9614b800a8023 0x200c2e08e97196d) (w 0xde42278001004a 0x961cf8007000a 0x389401983790ff5 0x9441d82470662)))) (q (q (q (w 0x9632480070016 0x8c0128015073d 0xd4a008c00d0022 0x1d6430c8351019e) (w 0x1eb400582470a96 0x1e4c32487a50f4e 0x540028054802b 0x1a008c00d0022)) (q (w 0x44024801586c2 0x1401f80008047 0xd5c309859f1086 0x42d1835b16ea) (w 0x8c0248619000a 0x8e324800d0022 0x291c02483790f2d 0x1c3d387ad0b3e))) (q (q (w 0x2c00687a50f26 0x2d43d640258c92 0x186400287a7048e 0x1e8c005879b0f3e) (w 0x1e743d280250c92 0x3400880230f26 0xde452387408023 0x1d443ab88f91216)) (q (w 0x1d1c39e800b000e 0x36b4324800d0022 0x24c4008c0110e72 0x241c131804a8047) (w 0x234473b888d048e 0x2c00880070046 0x1c02b80c68047 0x169420c86d111a2))))))) (q (q (q (q (q (q (w 0x1e743d587a71546 0x2c00880230f26 0x13742ce82988047 0x961d2873f0baa) (w 0xcbc52b820312cd 0x3540268e051d26 0x1db44298e5b004a 0x1034204823b04ae)) (q (w 0x389402884d50816 0x2c4988933120e 0x1422780110046 0x1e040a08426804b) (w 0x23440038005004a 0x4400280d70022 0x2dc22c804e804b 0x138c26483f51cba))) (q (q (w 0x2c02883b310a6 0x182423d80070162 0xde54e8780805b 0x396c271802d120e) (w 0x444998f131caa 0x44468800d004a 0x46401d8016805b 0x2fbc36880d502de)) (q (w 0x138c00387970ef2 0x1e6c00283ff01b2 0xc6c197871711a2 0x1eb43cd84e31516) (w 0x1e4c3ce87a50f56 0x340118025005a 0x249c00888d30022 0x186c04640118022)))) (q (q (q (w 0x140388007014e 0x90435c808a802f 0x10340048353069e 0xcc3038a5510a6) (w 0x5c48c80b7022a 0xd4028813b0062 0xca004c00b000a 0xc400840038006)) (q (w 0x1403880648047 0x940018eaa804b 0x340a480090046 0x2492001c0050022) (w 0x943a14009802e 0x1d143aa8a51092e 0xc400280090292 0x3400880030e8e))) (q (q (w 0x232004c0f90007 0x2c114819b0032 0x3aa008c1df000a 0x1c002819705de) (w 0x79416980cc8033 0x1403e80070016 0x2400c80128047 0x8a009c003001a)) (q (w 0x440228051023a 0x2401a807d0026 0xc098801d0772 0xe00680050016) (w 0x12c444140098c96 0xc009c8d1000e 0x2446940198012 0x8475940098032))))) (q (q (q (q (w 0x24001864b022a 0x8406a86608033 0x5c00081d70916 0x1c00c84b1014e) (w 0xd41f7800d0006 0x22006c0050012 0x3400e807d0022 0x2c02880030c9e)) (q (w 0x360028009006a 0x2cdc046855701c1 0x1c25880a71abe 0x2494325800500e2) (w 0x3400180090c96 0xc325800d1c7e 0x192402c802a8007 0x1405086e28013))) (q (q (w 0x256c10b400d800e 0x1bc0b18a8318a6 0x142998009001e 0x552004c003000e) (w 0x1f4c3ec87e118c2 0x3e0058003000e 0x38ea008cc61000d 0x4430a87c50286)) (q (w 0x91c00a80330662 0x2c0048003001e 0x1e9c000839e8013 0x2342004c0050012) (w 0x360048003001a 0xcd4007c37f08d9 0x1c00280a1004e 0x1e3a00ac0090006)))) (q (q (q (w 0x125c4648077007a 0x1f4c3ef80150066 0x3600680090006 0xcd4007815b00d5) (w 0x1400580a10002 0x24001811f000e 0x26004800d11a2 0x2400186490071)) (q (w 0x51c630814c8013 0xc00380090262 0x2e00880028013 0x7c4b0851506b5) (w 0x1400180070296 0x2c55887990012 0x3fc001400d8012 0x360048799001a))) (q (q (w 0x2ac46f7805b1731 0x2c09f814d1ea2 0x34098805d035a 0xe0c0048003000e) (w 0x2e32580098012 0x2c009400d91a6 0x232a004c00d0012 0x6d41da80c5166e)) (q (w 0xb0417b81db03ba 0x24038809f011a 0xe00380050006 0x113c5a440098c9a) (w 0x2342005c007000a 0xc42f800b0012 0x2461480028017 0xa005c00b001b)))))) (q (q (q (w 0x1244284400f8ca2 0x217c00380011106 0x240ba80050006 0xc00481c30016) (w 0x24001885f11a6 0xc42f800f0196 0x29429a400b8012 0x113c02080090882)) (q (w 0x3e0058007000a 0x2400781110005 0x2c00d80288013 0x3e00680090006) (w 0x43c08e7d1741 0xca000c00b000a 0x6486800102b2 0x234400080370015))) (q (w 0x3c0e1800310be 0x3400480030c9a 0x1944001800f0206 0x1c005802f0006) (w 0x186530006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h67 h95 h126 h128 h143
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4108,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1087 18),(R Z2006 u111 111),(R Z3017 u126 126)⟩,⟨Z404,Z1268,Z2198,Z3613⟩,⟨Z702,Z1446,(R Z2376 u126 126),Z3930⟩,⟨(R u18 (R u1 Z833 1) 18),(R u67 Z1779 67),Z2697,Z4026⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4124,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1129,Z2041,Z3085⟩,⟨Z545,(R u82 Z1323 82),Z2241,Z3767⟩,⟨Z751,Z1503,(R u128 Z2478 128),Z3950⟩,⟨(R Z941 u3 3),(R u98 Z1828 98),Z2756,Z4043⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4140 u126 126),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1187,Z2063,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z606,(R (R Z1390 u95 95) u123 123),Z2269,Z3857⟩,⟨Z785,(R Z1548 u126 126),(R u34 (R u18 Z2561 18) 34),Z3969⟩,⟨(R u18 Z982 18),Z1892,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4060⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4156,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1218,(R u34 Z2134 34),Z3488⟩,⟨Z632,Z1418,Z2331,Z3910⟩,⟨Z807,(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),Z3995⟩,⟨Z1027,(R u98 Z1942 98),Z2948,(R Z4078 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4112,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u18 Z1095 18),Z2011,(R u63 (R u59 Z3025 59) 63)⟩,⟨(R Z429 u137 137),(R (R Z1286 u73 73) u81 81),(R (R Z2217 u111 111) u123 123),Z3637⟩,⟨Z710,(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2381 u126 126),Z3935⟩,⟨(R u18 Z890 18),Z1789,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4030⟩⟩,⟨⟨⟨Z184,Z4128,Z184,Z184⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2045,(R (R Z3097 u64 64) u188 188)⟩,⟨(R u67 Z555 67),(R u82 Z1331 82),Z2252,Z3794⟩,⟨(R (R Z773 u95 95) u111 111),Z1510,Z2488,Z3955⟩,⟨(R u67 Z951 67),(R u98 Z1839 98),Z2776,Z4047⟩⟩,⟨⟨⟨Z309,Z4144,Z309,Z309⟩,Z1192,Z2091,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z612,Z1394,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3896⟩,⟨Z789,Z1617,(R u98 (R u82 Z2587 82) 98),Z3973⟩,⟨(R u82 Z997 82),(R (R Z1904 u69 69) u97 97),(R u128 Z2896 128),(R Z4064 u126 126)⟩⟩,⟨⟨⟨(R Z378 u136 136),(R Z4161 u126 126),(R Z378 u136 136),(R Z378 u136 136)⟩,Z1227,(R u98 Z2148 98),Z3495⟩,⟨Z654,Z1425,Z2341,Z3914⟩,⟨Z811,(R u34 (R Z1729 u2 2) 34),Z2654,Z4009⟩,⟨Z1046,(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4116,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u82 Z1109 82),Z2020,(R u63 (R u59 Z3035 59) 63)⟩,⟨Z498,(R u18 Z1299 18),Z2223,Z3644⟩,⟨Z716,Z1490,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3939 u126 126)⟩,⟨(R u82 Z909 82),(R Z1793 u97 97),Z2736,Z4034⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4132 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1177 u95 95) u119 119),Z2053,Z3111⟩,⟨Z565,(R u59 Z1345 59),Z2256,Z3823⟩,⟨Z777,Z1525,Z2513,Z3959⟩,⟨Z961,Z1852,Z2789,Z4051⟩⟩,⟨⟨⟨Z320,Z4148,Z320,Z320⟩,Z1203,(R (R Z2112 u73 73) u97 97),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z616,Z1401,Z2309,Z3901⟩,⟨Z793,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2623,Z3977⟩,⟨(R u82 Z1007 82),(R u34 Z1916 34),(R u128 Z2903 128),Z4069⟩⟩,⟨⟨⟨Z395,Z4165,Z395,Z395⟩,Z1234,(R u98 Z2157 98),Z3506⟩,⟨(R (R Z669 u69 69) u73 73),Z1429,Z2345,Z3918⟩,⟨Z815,(R u98 Z1739 98),Z2671,Z4017⟩,⟨Z1058,Z1971,Z2966,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4120,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u82 Z1119 82),Z2031,Z3071⟩,⟨Z513,(R u18 Z1306 18),Z2230,Z3697⟩,⟨Z721,(R (R Z1499 u95 95) u125 125),(R (R Z2461 u64 64) u176 176),Z3945⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1812 34),(R (R Z2750 u119 119) u125 125),Z4039⟩⟩,⟨⟨⟨Z287,Z4136,Z287,Z287⟩,(R (R Z1181 u95 95) u119 119),Z2058,(R u128 Z3116 128)⟩,⟨Z594,Z1375,Z2262,Z3852⟩,⟨Z781,Z1532,(R (R Z2539 u81 81) u97 97),Z3964⟩,⟨(R u18 Z971 18),Z1877,(R Z2805 u126 126),Z4056⟩⟩,⟨⟨⟨Z334,(R Z4152 u126 126),Z334,Z334⟩,Z1213,(R u34 Z2119 34),Z3318⟩,⟨Z622,Z1410,(R (R Z2326 u111 111) u125 125),Z3906⟩,⟨Z797,(R u128 Z1650 128),(R (R Z2641 u119 119) u123 123),Z3983⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),(R u59 Z2914 59),Z4074⟩⟩,⟨⟨Z400,Z1254,(R u98 Z2163 98),Z3551⟩,⟨(R Z695 u142 142),Z1437,Z2362,Z3924⟩,⟨Z820,Z1751,Z2681,Z4022⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R (R Z1984 u47 47) u55 55) u167 167),Z2994,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4109,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u18 Z1088 18),(R (R Z2008 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63)⟩,⟨Z405,Z1274,Z2200,Z3632⟩,⟨Z703,Z1447,(R Z2378 u126 126),Z3931⟩,⟨(R u18 (R u1 Z836 1) 18),Z1780,Z2699,Z4027⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4125,(R u67 Z174 67),(R u67 Z174 67)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2042,Z3086⟩,⟨(R u67 Z546 67),(R u82 Z1325 82),Z2242,Z3773⟩,⟨Z752,Z1504,(R u128 Z2480 128),Z3951⟩,⟨Z948,(R u98 Z1829 98),Z2762,Z4044⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4141,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1189,Z2064,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z607,(R Z1391 u123 123),Z2270,Z3866⟩,⟨Z786,(R Z1551 u126 126),(R u98 (R u82 Z2577 82) 98),Z3970⟩,⟨(R u18 Z983 18),(R (R Z1900 u69 69) u97 97),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4061⟩⟩,⟨⟨⟨(R u67 Z345 67),(R Z4157 u126 126),(R u67 Z345 67),(R u67 Z345 67)⟩,Z1222,(R u34 Z2135 34),Z3489⟩,⟨Z634,Z1421,Z2332,Z3911⟩,⟨Z808,(R u34 (R u1 Z1666 1) 34),Z2647,Z3997⟩,⟨Z1032,(R u98 Z1943 98),Z2958,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z4113 u126 126),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u82 Z1103 82),Z2013,(R u63 (R u59 Z3029 59) 63)⟩,⟨Z462,Z1288,(R (R Z2219 u111 111) u123 123),Z3639⟩,⟨Z713,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2435,Z3936⟩,⟨(R u18 (R Z900 u2 2) 18),(R u67 Z1790 67),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4031⟩⟩,⟨⟨⟨Z185,Z4129,Z185,Z185⟩,Z1156,Z2046,(R u128 Z3108 128)⟩,⟨(R u67 Z556 67),(R u82 Z1332 82),Z2253,Z3799⟩,⟨(R (R Z774 u95 95) u111 111),Z1513,Z2499,Z3956⟩,⟨Z952,(R u98 Z1840 98),Z2778,Z4048⟩⟩,⟨⟨⟨Z310,Z4145,Z310,Z310⟩,Z1197,Z2093,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z613,Z1395,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3897⟩,⟨Z790,Z1623,Z2594,Z3974⟩,⟨(R u82 Z998 82),Z1905,(R u128 Z2899 128),Z4065⟩⟩,⟨⟨⟨Z386,Z4162,Z386,Z386⟩,Z1228,(R u98 Z2151 98),Z3496⟩,⟨Z660,Z1426,Z2342,Z3915⟩,⟨Z812,(R u98 Z1735 98),Z2664,Z4011⟩,⟨Z1048,(R u98 Z1950 98),(R Z2962 u123 123),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4117,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u82 Z1113 82),Z2021,(R u63 (R u59 Z3036 59) 63)⟩,⟨(R (R Z509 u66 66) u73 73),(R u18 Z1302 18),Z2224,Z3661⟩,⟨Z718,(R (R Z1495 u95 95) u125 125),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3940⟩,⟨(R u82 Z910 82),Z1799,Z2745,Z4035⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4133,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1178 u119 119),Z2055,Z3113⟩,⟨(R Z587 u140 140),(R u59 Z1350 59),Z2257,Z3847⟩,⟨Z778,Z1527,Z2525,(R Z3960 u126 126)⟩,⟨(R u67 Z962 67),Z1866,Z2795,Z4053⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4149,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1210,(R (R Z2114 u73 73) u97 97),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z617,Z1404,Z2320,Z3902⟩,⟨Z794,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2624,Z3978⟩,⟨(R u82 Z1008 82),(R u34 Z1918 34),(R u128 Z2905 128),Z4070⟩⟩,⟨⟨⟨Z396,(R Z4166 u126 126),Z396,Z396⟩,Z1235,(R u98 Z2158 98),Z3517⟩,⟨(R (R Z670 u69 69) u73 73),Z1430,Z2356,Z3919⟩,⟨Z816,(R u98 Z1740 98),Z2678,Z4018⟩,⟨Z1064,(R (R (R Z1979 u47 47) u55 55) u167 167),Z2977,Z4099⟩⟩⟩,⟨⟨⟨⟨Z141,Z4121,Z141,Z141⟩,(R u82 Z1120 82),Z2033,(R u59 Z3075 59)⟩,⟨Z525,(R u82 Z1316 82),Z2233,Z3726⟩,⟨Z722,Z1500,(R u128 Z2473 128),Z3946⟩,⟨Z917,(R u34 Z1813 34),(R (R Z2752 u119 119) u125 125),Z4040⟩⟩,⟨⟨⟨Z288,Z4137,Z288,Z288⟩,Z1182,Z2059,Z3117⟩,⟨Z598,Z1381,Z2265,Z3854⟩,⟨Z782,Z1534,(R u34 (R u18 Z2551 18) 34),Z3965⟩,⟨(R u18 Z972 18),Z1880,Z2859,Z4057⟩⟩,⟨⟨⟨Z335,Z4153,Z335,Z335⟩,Z1214,(R u34 Z2128 34),Z3327⟩,⟨Z628,Z1411,(R (R Z2328 u111 111) u125 125),Z3907⟩,⟨Z804,(R u128 Z1651 128),(R (R Z2642 u119 119) u123 123),Z3985⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),Z2922,Z4075⟩⟩,⟨⟨Z401,Z1259,Z2170,Z3553⟩,⟨Z698,Z1439,Z2364,Z3925⟩,⟨Z821,Z1763,Z2682,Z4023⟩,⟨Z1076,Z1985,Z2995,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4110,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3023 59) 63)⟩,⟨(R u1 Z423 1),(R (R Z1282 u73 73) u81 81),Z2205,Z3633⟩,⟨Z704,(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2379 u126 126),Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),(R u67 Z1781 67),Z2700,Z4028⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4126,(R u67 Z175 67),(R u67 Z175 67)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2043,Z3087⟩,⟨(R u67 Z547 67),(R u82 Z1328 82),Z2247,Z3774⟩,⟨(R Z771 u95 95),Z1507,(R u128 Z2481 128),Z3952⟩,⟨(R u67 Z949 67),(R u98 Z1836 98),Z2767,Z4045⟩⟩,⟨⟨⟨Z300,Z4142,Z300,Z300⟩,Z1190,Z2083,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z610,(R (R Z1392 u95 95) u123 123),Z2275,Z3868⟩,⟨Z787,(R Z1552 u126 126),(R u98 (R u82 Z2583 82) 98),Z3971⟩,⟨(R u18 Z985 18),(R (R Z1901 u69 69) u97 97),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4062⟩⟩,⟨⟨⟨Z346,Z4158,Z346,Z346⟩,Z1224,(R u34 Z2137 34),Z3491⟩,⟨Z647,Z1423,Z2333,Z3912⟩,⟨Z809,(R u34 (R u1 Z1668 1) 34),Z2652,Z4005⟩,⟨Z1038,(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4114,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u82 Z1107 82),Z2016,(R u63 (R u59 Z3030 59) 63)⟩,⟨Z463,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3641⟩,⟨Z714,Z1478,Z2446,Z3937⟩,⟨(R u82 Z906 82),(R u67 Z1791 67),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4032⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4130,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1167,Z2047,(R u128 Z3109 128)⟩,⟨Z557,Z1337,Z2254,Z3800⟩,⟨(R (R Z775 u95 95) u111 111),Z1515,Z2511,Z3957⟩,⟨(R u67 Z953 67),(R u98 Z1841 98),Z2782,(R Z4049 u126 126)⟩⟩,⟨⟨⟨Z314,Z4146,Z314,Z314⟩,Z1200,Z2096,(R u128 (R u127 Z3297 127) 128)⟩,⟨Z614,Z1399,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3898⟩,⟨Z791,(R (R (R Z1628 u31 31) u64 64) u160 160),(R u59 Z2596 59),Z3975⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),(R u128 Z2900 128),Z4067⟩⟩,⟨⟨⟨Z389,Z4163,Z389,Z389⟩,Z1230,(R u98 Z2152 98),Z3498⟩,⟨(R (R Z665 u69 69) u73 73),Z1427,Z2343,Z3916⟩,⟨Z813,(R u98 Z1736 98),Z2665,Z4013⟩,⟨Z1051,Z1955,(R (R Z2964 u123 123) u125 125),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4118,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u82 Z1114 82),Z2025,(R u63 (R u59 Z3037 59) 63)⟩,⟨(R (R Z510 u66 66) u73 73),(R u18 Z1303 18),Z2228,Z3665⟩,⟨Z719,(R (R Z1496 u95 95) u125 125),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3943⟩,⟨(R u82 Z912 82),(R u34 Z1810 34),(R (R Z2747 u119 119) u125 125),Z4036⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4134,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1179 u95 95) u119 119),Z2056,(R u128 Z3114 128)⟩,⟨(R Z588 u140 140),Z1369,Z2258,Z3848⟩,⟨Z779,Z1528,(R (R Z2537 u81 81) u97 97),Z3961⟩,⟨(R u67 Z963 67),Z1874,(R Z2800 u126 126),Z4054⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4150,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1211,(R (R Z2115 u73 73) u97 97),(R u128 (R Z3316 u126 126) 128)⟩,⟨Z618,Z1406,(R (R Z2323 u111 111) u125 125),Z3903⟩,⟨Z795,(R (R Z1632 u64 64) u160 160),Z2630,Z3979⟩,⟨(R u82 Z1009 82),(R u34 Z1922 34),(R Z2908 u119 119),Z4072⟩⟩,⟨⟨⟨Z398,(R Z4167 u126 126),Z398,Z398⟩,Z1242,(R u98 Z2160 98),Z3521⟩,⟨Z671,Z1432,Z2357,Z3922⟩,⟨Z817,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679,Z4019⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z1982 u47 47) u55 55) u167 167),Z2978,(R Z4101 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4122,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u82 Z1121 82),Z2039,(R u59 Z3080 59)⟩,⟨(R u67 Z543 67),(R u82 Z1319 82),Z2236,Z3756⟩,⟨Z723,Z1501,(R u128 Z2475 128),Z3947⟩,⟨Z924,(R u98 Z1826 98),Z2753,Z4041⟩⟩,⟨⟨⟨Z293,Z4138,Z293,Z293⟩,Z1184,Z2061,(R Z3121 u123 123)⟩,⟨Z601,(R Z1388 u95 95),Z2267,Z3855⟩,⟨Z783,Z1538,(R u34 (R u18 Z2557 18) 34),Z3966⟩,⟨(R u18 Z974 18),Z1881,Z2872,Z4058⟩⟩,⟨⟨⟨Z336,Z4154,Z336,Z336⟩,Z1215,(R u34 Z2131 34),Z3328⟩,⟨Z630,Z1412,Z2329,Z3908⟩,⟨Z805,(R u128 Z1652 128),(R Z2644 u123 123),Z3987⟩,⟨Z1021,(R u98 Z1937 98),Z2946,Z4076⟩⟩,⟨⟨Z402,Z1262,(R u59 Z2173 59),Z3582⟩,⟨Z700,Z1440,Z2368,Z3928⟩,⟨Z828,(R Z1770 u3 3),Z2694,Z4024⟩,⟨(R u18 Z1077 18),Z1988,Z3001,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4111,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3024 59) 63)⟩,⟨(R u1 Z426 1),(R (R Z1285 u73 73) u81 81),Z2211,Z3635⟩,⟨Z705,(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2380 u126 126),Z3934⟩,⟨(R u18 (R u1 Z840 1) 18),(R u67 Z1782 67),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4029⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4127,(R u67 Z176 67),(R u67 Z176 67)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2044,Z3091⟩,⟨Z548,(R u82 Z1329 82),Z2250,Z3793⟩,⟨(R Z772 u111 111),Z1509,(R Z2483 u111 111),Z3954⟩,⟨Z950,(R u98 Z1837 98),Z2768,Z4046⟩⟩,⟨⟨⟨Z308,Z4143,Z308,Z308⟩,Z1191,Z2088,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z611,(R (R Z1393 u95 95) u123 123),Z2276,Z3895⟩,⟨Z788,Z1606,(R u98 (R u82 Z2586 82) 98),Z3972⟩,⟨(R u18 Z986 18),(R (R Z1903 u69 69) u97 97),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4063⟩⟩,⟨⟨⟨Z353,Z4160,Z353,Z353⟩,Z1225,(R u98 Z2145 98),Z3493⟩,⟨Z648,Z1424,Z2339,Z3913⟩,⟨Z810,(R u34 (R u1 Z1669 1) 34),Z2653,Z4007⟩,⟨Z1044,(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4115,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u82 Z1108 82),Z2019,(R u63 (R u59 Z3031 59) 63)⟩,⟨Z497,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3642⟩,⟨Z715,Z1481,Z2450,Z3938⟩,⟨(R u82 Z907 82),(R u67 Z1792 67),Z2733,(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4131,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1176 u95 95),Z2052,(R u128 Z3110 128)⟩,⟨(R u67 Z558 67),Z1341,Z2255,Z3813⟩,⟨(R (R Z776 u95 95) u111 111),Z1516,Z2512,Z3958⟩,⟨(R u67 Z960 67),Z1850,Z2783,Z4050⟩⟩,⟨⟨⟨Z315,Z4147,Z315,Z315⟩,Z1202,Z2102,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z615,Z1400,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3900⟩,⟨Z792,(R (R (R Z1629 u31 31) u64 64) u160 160),(R u59 Z2603 59),Z3976⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R u128 Z2902 128),Z4068⟩⟩,⟨⟨⟨Z392,(R Z4164 u126 126),Z392,Z392⟩,Z1231,(R u98 Z2154 98),Z3500⟩,⟨(R (R Z666 u69 69) u73 73),Z1428,Z2344,(R Z3917 u126 126)⟩,⟨Z814,(R u98 Z1737 98),Z2670,(R Z4015 u126 126)⟩,⟨Z1053,Z1958,Z2965,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4119,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u82 Z1115 82),Z2028,(R u59 Z3042 59)⟩,⟨Z512,(R u18 Z1305 18),Z2229,Z3691⟩,⟨Z720,(R (R Z1497 u95 95) u125 125),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3944⟩,⟨(R u82 Z914 82),(R u34 Z1811 34),(R (R Z2748 u119 119) u125 125),Z4038⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4135,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1180 u95 95) u119 119),Z2057,(R u128 Z3115 128)⟩,⟨(R Z590 u140 140),Z1370,Z2259,Z3849⟩,⟨Z780,Z1529,(R (R Z2538 u81 81) u97 97),Z3963⟩,⟨Z970,Z1875,(R Z2801 u126 126),Z4055⟩⟩,⟨⟨⟨(R u67 Z333 67),(R Z4151 u126 126),(R u67 Z333 67),(R u67 Z333 67)⟩,Z1212,(R (R Z2116 u73 73) u97 97),Z3317⟩,⟨Z621,Z1407,(R (R Z2325 u111 111) u125 125),Z3904⟩,⟨Z796,(R u128 Z1645 128),Z2636,(R Z3980 u126 126)⟩,⟨(R u82 Z1010 82),(R u34 Z1924 34),Z2912,Z4073⟩⟩,⟨⟨Z399,Z1248,(R u98 Z2161 98),Z3525⟩,⟨(R Z694 u142 142),Z1436,Z2359,Z3923⟩,⟨Z818,Z1746,Z2680,Z4020⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z1983 u47 47) u55 55) u167 167),Z2989,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z4123 u126 126),(R u67 Z172 67),(R u67 Z172 67)⟩,Z1126,Z2040,(R u59 Z3081 59)⟩,⟨Z544,(R u82 Z1322 82),Z2240,Z3765⟩,⟨Z724,Z1502,(R u128 Z2477 128),Z3949⟩,⟨Z935,(R u98 Z1827 98),Z2755,Z4042⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4139,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1186,Z2062,Z3197⟩,⟨Z605,(R (R Z1389 u95 95) u123 123),Z2268,Z3856⟩,⟨Z784,Z1540,(R u34 (R u18 Z2560 18) 34),Z3967⟩,⟨(R u18 Z981 18),Z1886,Z2878,Z4059⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4155,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1216,(R u34 Z2132 34),Z3357⟩,⟨Z631,Z1413,Z2330,Z3909⟩,⟨Z806,(R Z1653 u95 95),(R (R Z2645 u119 119) u123 123),Z3993⟩,⟨Z1023,(R u98 Z1938 98),Z2947,Z4077⟩⟩,⟨⟨Z403,Z1265,(R u59 Z2178 59),Z3602⟩,⟨Z701,Z1442,Z2370,Z3929⟩,⟨Z829,Z1778,Z2696,Z4025⟩,⟨(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),(R Z3016 u126 126),Z4107⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
